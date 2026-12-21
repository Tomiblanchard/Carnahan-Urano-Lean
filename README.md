# Counterexamples to the Carnahan–Urano conjecture

**Tomi Blanchard and Selim Chehimi**

Partial Lean 4.37.0 formalization accompanying the manuscript on [Carnahan and Urano, Conjecture 1.1](https://arxiv.org/abs/2111.09404). The paper studies elementary abelian subgroups of the Monster of orders eight and sixteen.

[Manuscript on Hexagon](https://hexagonmath.org/2612.05364v1) · [Formalizations on Hexagon](https://hexagonmath.org/2612.05364v1#formalizations)

## The result submitted for comparison

[Challenge.lean](Challenge.lean) states **MoonshineEta.coincidence** independently using Mathlib. [Solution.lean](Solution.lean) proves the same statement from [Group.lean](Group.lean). The sole placeholder in the challenge is intentional. The solution imports no challenge declaration. The [configuration](comparator.json) compares just this theorem.

Consider the function

$$F(z)=\frac{\eta(4z)\eta(8z)^3}{\eta(2z)^2\eta(16z)\eta(32z)}.$$

Let $A$ be a subgroup of $\mathrm{SL}_2(\mathbb R)$ preserving $F$ on the upper half-plane. Assume $A$ contains the unit translation $T$ and a lower unipotent of positive parameter $x$. Suppose $A\cap H$ has finite index in $A$ for some subgroup $H$ with integer entries. Then there are $y,t>0$ with $F(iy)=F(it)$ for which no element of $A$ takes $iy$ to $it$.

This gives an obstruction to using the function as a coordinate on a modular curve. A Hauptmodul must separate points of the quotient. In particular, a group containing $\Gamma_0(N)$ contains both unipotents with $x=N$. For a discrete supergroup the finite index condition follows from the finite covolume of $\Gamma_0(N)$. These last geometric implications are context for the formal theorem.

### Proof

1. The transformation of the Dedekind eta function relates the two ends of the imaginary axis. The quotient is positive there and tends to infinity at both ends. Continuity supplies collisions with $y$ arbitrarily small and $t\ge 1$.
2. Suppose a symmetry $g$ has lower row $(c,0)$. Comparing exponential growth at the two ends forces $5c^2=256$. The trace of $TgTg^{-1}$ is then $2-256/5$. The determinant-one trace recurrence shows that no positive power can have integral trace. Finite index requires some positive power to lie in $H$, a contradiction.
3. For a lower row $(c,d)$ with $d\ne 0$, conjugate the lower unipotent by $g$. A power of exponent at most $m=[A:A\cap H]$ lies in $H$, so $mxd^2\ge 1$. But $g(iy)=it$ implies $y=t(c^2y^2+d^2)$. Choosing a collision with $mxy<1$ rules out every such $g$.

This is a separate analytic argument accompanying Sections 1–2 of *Counterexamples to the Carnahan–Urano conjecture*, submitted as **hexagon:2612.05364**. The manuscript gives a shorter obstruction at the cusp. The code here proves the two-point version for the explicit order-sixteen function. We make no priority claim for this criterion. The background problem is [Carnahan and Urano, Conjecture 1.1](https://arxiv.org/abs/2111.09404). Mathlib supplies the eta transformation and analytic and group-theoretic infrastructure. The proof needs no conjectural Moonshine identification.

With Lean 4.37.0 and elan, run `lake exe cache get`, then `lake build Challenge Solution Supplement`. The first target emits the expected placeholder warning. The independent comparison uses the pinned [Palomar workflow](.github/workflows/palomar.yml). A local build alone does not constitute registry verification. [formalization.yaml](formalization.yaml) describes scope, provenance and review status. The code is distributed under [Apache 2.0](LICENSE).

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

An existing Lake environment containing the pinned Mathlib checkout also works. This separate replay covers the 13 supporting files. The script checks the toolchain and source hashes, compiles the modules in a temporary directory and rejects unexpected compiler messages or reported axioms outside the standard set. An alternative elan alias for the same release can be specified with `--toolchain`.
