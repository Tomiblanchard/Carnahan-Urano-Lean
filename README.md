# Counterexamples to the Carnahan–Urano conjecture

**Tomi Blanchard and Selim Chehimi**

Partial Lean 4.37.0 formalization accompanying the manuscript on [Carnahan and Urano, Conjecture 1.1](https://arxiv.org/abs/2111.09404). The paper studies elementary abelian subgroups of the Monster of orders eight and sixteen.

## What the checks establish

* [Tate](Tate.lean), [Flags](Flags.lean), [Permutation](Permutation.lean) and [Transfer](Transfer.lean) treat the characteristic-two quotient, its iteration, the count for permutation models and the transfer given a compatible link.
* [Finite](Finite.lean) checks finite combinatorial and arithmetic data. [Lines](Lines.lean), [SignedModes](SignedModes.lean), [Coordinates](Coordinates.lean) and [Paths](Paths.lean) check lemmas used in comparing integral forms and in the generation argument, under the hypotheses of each declaration.
* [Cusp](Cusp.lean), [PoleTrace](PoleTrace.lean), [Eta](Eta.lean) and [Group](Group.lean) concern asymptotics, the eta quotient and obstructions to cusp equivalence. Some checks support an alternative argument developed before the short proof in the paper.

**Scope.** Theorem 1.1 has no end-to-end Lean proof here. In particular the construction inside the Monster, the integral VOA comparison in all weights, and the identification of the resulting series still rely on the written argument. The [replay log](Verification.txt) records 13 compiled modules and 72 axiom reports for selected declarations. These checks concern the displayed formal statements and their dependencies. They do not certify that the informal argument is complete.

OpenAI Codex assisted with the arguments, code and checks. No part of the contribution was reported as checked and understood by a human at the time of preparation.

## Replay

With Python 3.10 or later, Git and elan installed, run the following from the repository root. The first command only checks file hashes. The replay uses a clean checkout of [Mathlib at v4.37.0](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) with its compiled dependencies available.

```sh
python3 -B replay.py --verify-only
git clone --depth 1 --branch v4.37.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4-v4.37.0
(cd ../mathlib4-v4.37.0 && lake exe cache get)
python3 -B replay.py --mathlib-env ../mathlib4-v4.37.0
```

An existing Lake environment containing the pinned Mathlib checkout also works. The script checks the toolchain and source hashes, compiles the modules in a temporary directory and rejects unexpected compiler messages or reported axioms outside the standard set. An alternative elan alias for the same release can be specified with `--toolchain`.
