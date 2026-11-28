// Verify textual LRAT certificates using ordered reverse-unit propagation.
// Every supplied clause must follow from the active clauses; RAT is rejected.
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc, char** argv) {
  if (argc != 3) return 2;
  std::ifstream cnf(argv[1]), proof(argv[2]);
  if (!cnf || !proof) return 2;
  std::string line;
  int vars = 0, expected = 0;
  std::vector<std::vector<int>> clauses(1);
  auto require = [](bool b) { if (!b) throw std::runtime_error("invalid certificate"); };
  while (std::getline(cnf, line)) {
    std::istringstream row(line);
    if (line.empty() || line[0] == 'c') continue;
    if (line[0] == 'p') {
      std::string p, kind;
      require(bool(row >> p >> kind >> vars >> expected) && p == "p" && kind == "cnf");
    } else {
      std::vector<int> cl;
      int lit;
      while ((row >> lit) && lit != 0) {
        require(std::abs(lit) <= vars);
        cl.push_back(lit);
      }
      require(bool(row) && lit == 0);
      clauses.push_back(std::move(cl));
    }
  }
  require(vars > 0 && expected == int(clauses.size()) - 1);
  std::vector<bool> active(clauses.size(), true);
  std::vector<int> marks(vars + 1);
  int added = 0;
  bool concluded = false;
  while (std::getline(proof, line)) {
    std::istringstream row(line);
    int id;
    require(bool(row >> id));
    row >> std::ws;
    if (row.peek() == 'd') {
      row.get();
      int victim;
      while ((row >> victim) && victim != 0) {
        require(victim > 0 && size_t(victim) < active.size() && active[victim]);
        active[victim] = false;
      }
      require(bool(row) && victim == 0);
      continue;
    }
    require(id == int(clauses.size()));
    ++added;
    std::vector<int> cl;
    int lit;
    while ((row >> lit) && lit != 0) {
      require(std::abs(lit) <= vars && marks[std::abs(lit)] != (lit > 0 ? id : -id));
      marks[std::abs(lit)] = lit > 0 ? -id : id;
      cl.push_back(lit);
    }
    require(bool(row) && lit == 0);
    bool contradiction = false;
    int hint;
    while ((row >> hint) && hint != 0) {
      require(!contradiction && hint > 0 && hint < id && active[hint]);
      int candidate = 0;
      for (int b : clauses[hint]) {
        int m = marks[std::abs(b)];
        require(m != (b > 0 ? id : -id));
        if (m != (b > 0 ? -id : id)) {
          require(candidate == 0 || candidate == b);
          candidate = b;
        }
      }
      if (candidate == 0) contradiction = true;
      else marks[std::abs(candidate)] = candidate > 0 ? id : -id;
    }
    require(bool(row) && hint == 0 && contradiction);
    concluded = concluded || cl.empty();
    clauses.push_back(std::move(cl));
    active.push_back(true);
  }
  require(concluded);
  std::cout << "Verified empty clause from " << expected << " inputs and "
            << added << " ordered RUP steps.\n";
}
