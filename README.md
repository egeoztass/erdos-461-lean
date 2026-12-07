# Two uniform lower bounds for distinct smooth components in consecutive integers

**Ege Öztaş** · Number theory · Lean 4 and Mathlib

This project formalizes two partial results related to [Erdős problem 461](https://www.erdosproblems.com/461). Neither theorem settles the original question. No claim of priority, improvement on the literature, peer review or registry acceptance is made.

## Statements

For a positive integer $m$, let $s_t(m)$ be the product of its prime factors strictly below $t$, counting multiplicities. The empty product is one. For natural numbers $n,t$, write

$$
f(n,t)=\#\{s_t(m)\mid n+1\le m\le n+t\}.
$$

| Declaration in the namespace `Erdos461` | Guarantee |
| --- | --- |
| `sqrt_le_f` | Every window, including $t=0$, satisfies $f(n,t)\ge\lfloor\sqrt t\rfloor$. |
| `eventually_rpow_one_sub_le_f` | For each fixed real $\varepsilon>0$ there is a threshold $T(\varepsilon)$ such that $f(n,t)\ge t^{1-\varepsilon}$ for every $t\ge T(\varepsilon)$ and every $n$. |

The second theorem gives no explicit numerical threshold. For example, the first theorem guarantees at least 1,000 distinct values in every window of one million integers. The second theorem alone does not give a numerical guarantee at that particular length.

**What remains open.** The question asks whether a single $c>0$ works in $f(n,t)\ge ct$ for all $n,t$. For fixed $\varepsilon>0$, the ratio $t^{1-\varepsilon}/t$ tends to zero. Choosing $\varepsilon$ as a function of $t$ without controlling the threshold cannot bridge this gap. Erdős and Graham report $f(n,t)\gg t/\log t$. That estimate is asymptotically stronger than either result here for each fixed positive $\varepsilon$. Neither proof invokes or establishes the reported estimate.

## Scope and provenance

The proof uses the prime-power truncation credited to Pr_Huang below. It gives two lower bounds for the original counting function. The novelty of the arguments is unknown. Both results hold without a conjectural hypothesis. Neither establishes the stronger estimate reported on page 92 of the 1980 book, which gives no proof at that location.

## Reproduction

[Challenge.lean](Challenge.lean) states the two claims using only Mathlib imports. Its two intentional `sorry` placeholders specify the proof obligations. [Solution.lean](Solution.lean) contains the definition bodies and complete proofs. Both modules use the same declaration names and must be examined separately. [comparator.json](comparator.json) lists both theorems. The definitions have concrete values in each module.

Use a clean checkout on a supported Linux machine with Lean's sandbox prerequisites, including Bubblewrap. The pinned toolchain is Lean 4.37.0-rc1. The committed manifest fixes Mathlib and its dependencies. Run Comparator from the project root before any manual build in that checkout.

```sh
lake comparator --config comparator.json --json
```

For a separate inspection of the statements and axioms, run the following in a trusted working copy.

```sh
lake build Challenge Solution
lake env lean --stdin <<'LEAN'
import Solution
#print Erdos461.smoothComponent
#print Erdos461.f
#check Erdos461.sqrt_le_f
#print axioms Erdos461.sqrt_le_f
#check Erdos461.eventually_rpow_one_sub_le_f
#print axioms Erdos461.eventually_rpow_one_sub_le_f
LEAN
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The mathematical interpretation of the statements and the research significance of the result require separate human judgment.

## Sources and attribution

- Paul Erdős and Ronald L. Graham, [*Old and New Problems and Results in Combinatorial Number Theory*](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), Monographies de L’Enseignement Mathématique 28, Geneva, 1980, pp. 91–92. Problem context and the reported stronger estimate.
- Thomas Bloom, editor, [Erdős Problems, no. 461](https://www.erdosproblems.com/461). Modern formulation of the uniform linear question.
- [Woett, 6 May 2026](https://www.erdosproblems.com/forum/thread/461#post-6287). Background on divisors up to half the window length. The pair count uses no matching assumption.
- [Pr_Huang, 25 July 2026](https://www.erdosproblems.com/forum/thread/461#post-8101). Source of the prime-power truncation used in both arguments.
- The Formal Conjectures Authors, [Lean statement of problem 461](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/461.lean#L31-L55). The definitions were introduced by veljjanoski in [PR 6962](https://github.com/google-deepmind/formal-conjectures/pull/6962). Both definitions are reproduced under Apache-2.0. The open conjecture is absent from the proof dependencies.
- Alastair Irving, Terry Tao and Ruben Van de Velde, listed authors of the Mathlib file [Chebyshev estimates](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/Chebyshev.lean#L880). In particular the proof uses `Chebyshev.pi_ge_of_four_le`.
- ProofFleet, [related formalization of a conditional logarithmic estimate](https://github.com/ProofFleet/prooffleet/blob/42a6ad8170c1b40e50713576ea1dd35e249e2b9a/Conjectures/C0004_erdos461_smooth/src/KnownBound.lean#L207-L219). Its separate hypothesis is not used here.

## Human direction, AI assistance and review

Ege Öztaş directed the investigation and requested checks against the original definitions, quantifiers and axiom restrictions. OpenAI Codex agents contributed mathematical reasoning and proof code, including the truncation and square-root arguments. Anthropic Claude Code contributed mathematical analysis, coordination and checking. The development record for the square-root bound credits Claude Opus 5.5. We could not verify the underlying Codex model versions for the proof work or the exact Claude version at every stage. Codex prepared the comparison modules, explanatory text and metadata. Separate Codex agents reviewed the files. The available records do not support assigning every line to a specific person or model. AI systems are credited as tools. No independent human mathematical review is claimed. The named maintainer is responsible for reviewing the material before submission.

[Structured record](formalization.yaml) · [Apache-2.0 licence](LICENSE) · [Attribution notice](NOTICE)
