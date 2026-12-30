# Long finite pinwheel covers from capped repetitions

Research project initiated by Juan Camilo Osorio-Oviedo · 30 December 2026  
Research preprint with Lean proofs, elementary arguments and finite certificates. Human review is pending.

[Paper](paper/growth.pdf) · [LaTeX](paper/growth.tex) · [Lean entry point](lean/Growth.lean) · [Sources and contributions](PROVENANCE.md)

## How long can a failing team last?

An agent of period $p$ needs at least $p$ slots between any two of its visits. Exactly one agent works in each slot. With $k$ agents, let $f(k)$ be the first window length whose coverage guarantees a schedule on all of $\mathbb Z$. Thus $f(k)$ is one more than the longest finite lifetime of a failing team.

[Aarav Jalan's Problem 2](https://arxiv.org/pdf/2612.45509v1#page=9) asks for the growth of $f$. The five-agent example and the unbounded ratio to $2^k$ had already been settled in an [earlier note](https://github.com/blakestone-x/math/tree/3060808b7615d98d0bdb820f87117d25a4d5641e/Combinatorics/Jalan-PinwheelCovering-ExactTriplingCriticalHorizons-20261230). A [second note](https://github.com/blakestone-x/math/tree/ec5b920aef0a6ce4138ed5e9f51b2e38ed4f6081/Combinatorics/Jalan-PinwheelCovering-SuperexponentialCriticalHorizon-PotentialTensorProduct-20261230) gave a quadratic lower bound with coefficient $1/20$ for the base-two logarithm. We prove, for $k\ge12$ and $\ell=\lfloor\log_2 k\rfloor$,

$$
\log_2 f(k)\ \ge\
\left\lfloor\frac{(k-\ell-2)^2}{4}\right\rfloor+
\left\lfloor\frac{3\ell+8}{2}\right\rfloor.
$$

The bound has leading terms $k^2/4-(k/2)\log_2 k$. Theorem 6.2 proves optimality through these two terms **within a class** of iterations using exact partitions of the integers into residue classes and a fixed starting team. The unrestricted order of growth is open.

### How the construction works

Leave some slots empty in a schedule for a smaller team. The distances between empty slots are bounded by a basic length plus differences between auxiliary numbers called phases. Inserting a new agent at a carefully chosen period makes the phase increase each time the shortest allowable gap is used. A bounded number of consecutive uses of that gap is then possible. A block of $d+1$ agents uses this effect to multiply the number of phase choices by $2^d$. Remaining agents convert those choices into long schedules of exactly known finite lifetime.

- Sections 2–5 prove the lower bounds with distinct periods. A six-agent starting example gives both asymptotic terms by hand. An eight-agent starting example gives the displayed constants.
- Section 7 gives an exact finite-window reduction for any extra team and solves the maximization over up to three new periods.
- Section 8 gives lower bounds for the number of schedules needed in a universal library, for the number of minimal failures and for the worst shortest repeating period.
- Section 9 gives both order boundaries for every team size through nine and all ties at the top two lifetime levels for sizes six to nine. Section 10 and Appendix A give hand checks for five and six.

| Agents | First impossible length in the worst finite case | Longest finite cover | Worst shortest repeating period among feasible teams |
|---:|---:|---:|---:|
| 5 | 35 | 34 | 21 |
| 6 | 103 | 102 | 48 |
| 7 | 307 | 306 | 144 |
| 8 | 1,606 | 1,605 | 318 |
| 9 | 14,040 | 14,039 | 1,600 |

The first two horizon values above were known. At nine the unique sorted maximizer is $(3,4,6,8,13,16,18,56,826)$. Adding the period $14026$ gives first impossible length $238440$ for that particular ten-agent team. We make no claim of a maximum at ten.

### Reading a certificate

The letters are a schedule, one slot per letter. For example, the first row of Table 2 repeats the following 13 slots.

```text
Slot     1  2  3  4  5  6  7  8  9 10 11 12 13 | 14 15 16 …
Agent    E  A  B  C  D  A  B  C  A  D  B  A  C |  E  A  B …
```

Agent A returns after 4, 3, 3 and 3 slots, including the return across the join. B and C each have minimum gap 4, D has minimum gap 5, and E works every 13 slots. The sixth agent can remain unused. The row certifies every coordinatewise smaller set of requirements.

## Reproducing the proofs

### Lean 4

Use the pinned Lean 4.33.1 toolchain and Mathlib revision in the [manifest](lean/lake-manifest.json). From a fresh checkout with the Lean toolchain manager, Git and access to the dependencies, run

```sh
cd lean
lake exe cache get
lake build Growth
lake env leanchecker -v Growth
cd ..
```

The replay checks 82 local modules. The 25 axiom reports in the build use only `propext`, `Classical.choice` and `Quot.sound`. Check [definitions](lean/Growth/Basic.lean) before comparing the statements.

| Result | Formal source |
|---|---|
| Eight-agent certificate, exact amplification and nine-agent witness | [Base.lean](lean/Growth/Strong/Base.lean) |
| Parametric bound and distinctness | [Iteration.lean](lean/Growth/Strong/Iteration.lean) |
| Explicit quadratic bound and long periods | [Quadratic.lean](lean/Growth/Strong/Quadratic.lean) |
| Six-agent construction | [Main.lean](lean/Growth/Main.lean) |
| Compression for arbitrary additions | [Reduction.lean](lean/Growth/Reduction.lean) |

The formal statements construct teams and prove their exact finite lifetimes or a lower bound on every repeating period of a feasible team. The class upper bound, the optimization over at most three additions, and the boundary counts have separate mathematical proofs. The full small-team classification uses the two finite checks below.

### Certificates and explicit examples

Python 3.10 or newer suffices. The scripts use the standard library. Run from the repository root, without Python optimization flags.

```sh
python -B verification/run.py
python -B verification/hand_six.py
python -B verification/construct.py 64 --width 29
python -B verification/construct.py 10 --width 4
```

The first command checks the two starting certificates, regenerates 52 Lean data files in temporary directories and compares them with the sources. It also checks direct schedules and parameter choices. The second checks the hand tables. Its optional `--worksheet` flag regenerates [the worksheet](verification/hand_faces.txt). The constructor emits ordinary periods, exact lifetime and first impossible length. Very large integers are printed as hexadecimal strings.

### Both parts of the finite classification

The Python check verifies the cyclic schedules, order coverage, extremal levels and the small directed girths. The C++ check independently recomputes every finite lifetime used by those deductions. **Both checks are necessary.** Section 9 proves why the reductions cover all positive integer periods.

```sh
cd boundary
python3 -B check.py
g++ -std=c++17 -O3 finite.cpp -o finite
ulimit -s 65536
./finite 1 8
./finite 9 9
```

The stack command is for a Unix shell. A large stack is important because the verifier uses recursive paths. For a quick test, use `python3 -B check.py --through 6` and `./finite 1 6`. The full size-nine run is substantially heavier. To split it into five disjoint parts run `./finite 9 9 I 5` for each integer I from 0 through 4, with the stack setting in each shell. Compare completion counts against **63,256** minimal failures and **18** additional rows in total. No compiler or third-party binary is bundled.

The files in [boundary/data](boundary/data) have one team per line. A trailing zero period in a `live` file denotes an unused label. The final field of such a row is a circular word. The last field in `fail` and `next` is the first impossible length. The latter files check immediate increases of extremizers.

## Contributions

Juan Camilo Osorio-Oviedo initiated the project, defined its scope and verification requirements, and authorized release subject to review. OpenAI Codex developed the arguments, wrote the software and Lean proofs, and prepared the text. Separate AI reviewer contexts examined the proofs and calculations. Human mathematical review and journal peer review are pending.

