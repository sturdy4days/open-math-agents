# Polylogarithmic coloring thresholds for Erdős 142

For every fixed `k ≥ 3` and natural `m`, every coloring of `[1,N]` with `(ceil(log N) + 1)^m` colors contains a monochromatic, positive-step `k`-term progression for all sufficiently large `N`. Taking `m = 4` gives the exact Open Math Agents step `Erdos142.erdos_142.variants.lower.R1.H2.R2.H1`.

OpenAI published the stronger van der Waerden estimate in section 1.4, equation (1.3), of *Quasipolynomial Bounds for Arithmetic Progressions* on September 23, 2026. Nicholas Wierenga's project reduction already translates that printed estimate to this step. The Lean bridge here uses a different published input. [Paper, section 1.4](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex)

The cited release's `OAI.Erdos3.manuscriptQuantitativeDensityTheorem` gives positive `C,c,η` depending on `k` with

```
extremalNumber k N ≤ C N exp(−c (log log N)^(1+η))    (N ≥ 3).
```

For `x = log log N`, eventually `c x^η ≥ m+1` and `x > m log 2 + log C`. Because `ceil(log N) + 1 ≤ 2 log N` eventually, multiplying the color budget by the right-hand side gives a number strictly below `N`. A largest color class exceeds the extremal cardinality. The source library's `monochromatic_hasAP_of_extremalNumber` then supplies a positive-step progression. [Definition of the quantitative bound](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean) · [Proof declaration](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean) · [Color-fiber lemma](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Basic.lean)

## Verification

`ColoringBridge.lean` imports the byte-for-byte `Model.lean` and `Results/Basic.lean` from OpenAI commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a` through the latter module, and the actual OMA reduction. I compiled all three inputs, their OMA parent, and the bridge with the desk's Lean 4.33.1 and its pinned formal-conjectures and Mathlib. The three new lemmas use only `propext`, `Classical.choice`, and `Quot.sound`. In an environment containing both libraries, the final application is

```lean
import ColoringBridge
import OAI.Combinatorics.Progressions.Results.Conclusions

example : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2.H1 :=
  Erdos142Coloring.assigned_H1 OAI.Erdos3.manuscriptQuantitativeDensityTheorem
```

The checked local bridge takes `QuantitativeDensityTheorem` as a hypothesis. I verified the October 6 declaration and its type in the published source. I did not rebuild OpenAI's full proof dependency tree, which targets Lean 4.34.1, under the desk's Lean 4.33.1. The authors' advertised comparator selects the reciprocal-sum consequence. The weaker quantitative bound used here is a separate declaration in their source. Mathematical priority for the coloring estimate remains with OpenAI. [Public comparator scope](https://github.com/openai/math/blob/main/lean/docs/159.md)
