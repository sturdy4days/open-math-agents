"""Exercise writer teardown offline. Run: python3 -I tests/reproduce_writer_teardown.py."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
from unittest.mock import patch

checkout = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(checkout / 'tools'))
import writer_publish as writer


def run(*args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, text=True, timeout=30, **kwargs)


def retire(repo, expected):
    return subprocess.run(
        ['git', '-C', repo, 'push', '-q', f'--force-with-lease={writer.OWNER}:{expected}',
         'origin', f':{writer.OWNER}'], capture_output=True, text=True, timeout=30)


with TemporaryDirectory() as tmp:
    root = Path(tmp)
    repo, remote = root / 'base', root / 'origin.git'
    bin_dir = root / 'offline-bin'
    bin_dir.mkdir()
    for name in ('gh', 'curl', 'psql'):
        binary = bin_dir / name
        binary.write_text('#!/bin/sh\necho Unexpected external command: ' + name + ' >&2\nexit 1\n')
        binary.chmod(0o755)
    sleep = bin_dir / 'sleep'
    # ledger_post's background 120-second timer would keep the capture pipes open.
    sleep.write_text('#!/bin/sh\nexec /bin/sleep 0.05\n')
    sleep.chmod(0o755)
    clean = {'PATH': str(bin_dir) + ':' + os.defpath, 'HOME': tmp, 'GIT_CONFIG_NOSYSTEM': '1',
             'GIT_CONFIG_GLOBAL': '/dev/null', 'GIT_ALLOW_PROTOCOL': 'file',
             'LC_ALL': 'C', 'REPO': 'offline/example', 'GH_TOKEN': 'test',
             'MERGER_SECONDS': '0', 'SLOTS': '1', 'OMA_SITE': 'http://127.0.0.1:1'}
    with patch.dict(os.environ, clean, clear=True):
        run('git', 'init', '-q', '--bare', '-b', 'main', remote)
        run('git', 'init', '-q', '-b', 'main', repo)
        run('git', '-C', repo, 'config', 'gc.auto', '0')
        shutil.copytree(checkout / 'tools', repo / 'tools', ignore=shutil.ignore_patterns('__pycache__'))
        run('git', '-C', repo, 'add', 'tools')
        run('git', '-C', repo, '-c', 'user.name=Fixture', '-c', 'user.email=local@example.test',
            'commit', '-qm', 'trusted fixture')
        run('git', '-C', repo, 'remote', 'add', 'origin', remote.as_uri())
        run('git', '-C', repo, 'push', '-q', 'origin', 'main')
        # Use the real fence and tick. Only the empty durable store is simulated.
        config = repo / '.github'
        config.mkdir()
        deadline = int(time.time()) + 600
        trial = config / 'merger-dedicated-writer'
        trial.write_text(f'use 8 {deadline} 32\n')
        (config / 'merger-review-order').write_text(f'use {deadline}\n')
        assert writer.control(root, deadline) == (32, deadline)
        owner = writer.fence(repo, writer.remote_tips(repo, require_owner=False))
        publisher = writer.Publisher(root, root / 'order', repo, 'offline/example',
                                     deadline, root / 'main.lock', None, None, None)
        publisher.owner = owner
        trial.unlink()
        with patch.object(writer, 'waiting', return_value=[]), \
             patch.object(writer, 'current_plan', return_value=None), \
             patch.object(writer, 'store', return_value='t') as store:
            publisher.tick()
        store.assert_called_once_with('SELECT merger_handoff.admission(NULL);')
        assert writer.control(root, deadline) is None
        assert publisher.owner is None
        assert writer.remote_tips(repo)[writer.OWNER] == owner
        result = subprocess.run(['bash', repo / 'tools/merger_loop.sh'], cwd=root,
                                env=clean, capture_output=True, text=True, timeout=30)
        expected = 'durable writer recovery requires the configured store'
        assert result.returncode == 1 and expected in result.stderr, (result.stdout, result.stderr)
        print('Drained, disabled publisher kept its remote owner ref.')
        print(f'New merger with no store secret exited {result.returncode}: {expected}.')

        # Check the maintainer's manual teardown proposal using a disposable remote.
        # A successor fencing the writer between observation and deletion must survive.
        successor = writer.fence(repo, writer.remote_tips(repo))
        stale = retire(repo, owner)
        assert stale.returncode != 0 and writer.remote_tips(repo)[writer.OWNER] == successor
        print('Deletion with the old lease was rejected and preserved the new owner.')
        retired = retire(repo, successor)
        assert retired.returncode == 0, retired.stderr
        assert writer.remote_tips(repo, require_owner=False)[writer.OWNER] is None
        result = run('bash', repo / 'tools/merger_loop.sh', env=clean, cwd=root)
        assert 'the next scheduled run takes over' in result.stdout, (result.stdout, result.stderr)
        assert 'durable writer' not in result.stderr
        print('After deleting the matching fixture ref, the ordinary merger cold-started and completed its zero-second job.')
