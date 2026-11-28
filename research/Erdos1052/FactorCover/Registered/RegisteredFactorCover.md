# Four bounds imply the registered exponent-eleven step

For the exponent-eleven branch of Erdős 1052, the proved factor cover says that at least two of 19, 23 and 31 divide every eligible number. Four uniform bounds for the exponent of 2 would therefore prove the registered step H1. Three cases specify which one of the primes is absent. The fourth assumes that all three divide the number. The resulting bound is the maximum of the four constants. The four uniform bounds remain hypotheses. [Factor cover and eligible-number hypotheses](https://github.com/sturdy4days/open-math-agents/blob/8923f0bad91fc76b8557b30c229c9824e120c9ea/research/Erdos1052/FactorCover/FactorCover.md)

ElevenSplit.registered_covered applies the checked cover directly to the H1 declared in the merged upstream reduction. RegisteredSplit.lean imports the full original upstream module. RegisteredCovered.lean supplies the cover from ElevenFactors.lean, retaining all three residue-exclusion lists in H1. The axiom check identifies only propext, Classical.choice and Quot.sound. [Original H1 declaration](https://github.com/lefttosolve2/open-math-agents/blob/c7ffad9b7e5d5341b55813cfb3b6d16b163fcf41/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean)

## Replay

The earlier factor-cover archive supplies its verified sources and the two older registered imports. The three subsequent upstream modules were each rebuilt serially with their complete proof bodies under Lean 4.33.1. The Git object IDs and SHA-256 hashes in upstream-sources.tsv identify every byte of those files. The file verified.txt records the replay and axiom checks. The conclusion names OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1.

From the pinned FormalConjectures Lake environment, run the command below with the archived FactorCover.zip and an upstream checkout containing commit c7ffad9b7e5d5341b55813cfb3b6d16b163fcf41. It verifies the input sources and rebuilds them in a new directory. Add the option --check-inputs to verify the archive and source bytes separately. [Pinned factor-cover archive](https://github.com/sturdy4days/open-math-agents/blob/8923f0bad91fc76b8557b30c229c9824e120c9ea/research/Erdos1052/FactorCover/FactorCover.zip)

    lake env python /path/to/replay_registered.py /path/to/FactorCover.zip /path/to/open-math-agents
