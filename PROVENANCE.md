# Sources, scope and contributions

**Research status.** This preprint concerns a lower bound, a restricted optimality result, an exact compression theorem and finite classifications. It leaves the general order of the critical horizon open. Publication of this version records the work and its provenance. It does not constitute journal peer review.

## Earlier results

- [Aarav Jalan, *Finite Horizons in Pinwheel Covering*, version 1, 24 December 2026](https://arxiv.org/abs/2612.45509v1). Section 8, Problem 2 asks for the growth of the critical horizon. The paper also asks for hand proofs of the five- and six-agent values. Lemma 2.3 gives the equivalence of arbitrary finite lengths and perpetual feasibility. Theorems 3.1 and 3.5 give the basic compression and finiteness results.
- [Blake Stone, *Pinwheel covering: A tripling family and critical horizons beyond the dyadic scale*, 30 December 2026](https://github.com/blakestone-x/math/tree/3060808b7615d98d0bdb820f87117d25a4d5641e/Combinatorics/Jalan-PinwheelCovering-ExactTriplingCriticalHorizons-20261230). The five-agent potential, its tripling family and the numerical critical horizons through six were publicly available before this project’s corresponding arguments. Section 10 gives separate proofs.
- [Research note in blakestone-x/math, *Superexponential lower and double-exponential upper bounds for pinwheel covering critical horizons*, 30 December 2026](https://github.com/blakestone-x/math/tree/ec5b920aef0a6ce4138ed5e9f51b2e38ed4f6081/Combinatorics/Jalan-PinwheelCovering-SuperexponentialCriticalHorizon-PotentialTensorProduct-20261230). The potential and template framework, ordinary product and single-agent amplification, and the earlier quadratic coefficient of 1/20 are due to that note. The present argument implements capped repetitions with ordinary periods and uses a dyadic block to produce many phases.
- [Š. Porubský, *Translated geometric progressions and covering systems*, Theorem 3](https://dml.cz/dmlcz/108625). Section 6 includes a proof of the special case on the least common multiple of the moduli of an exact covering system.
- [L. Gąsieniec, B. Smith and S. Wild, *Towards the 5/6-density conjecture of pinwheel scheduling*](https://arxiv.org/abs/2111.01784). Section 3 is the order-theoretic precedent in the maximum-gap setting. Here the inequalities on inter-visit gaps are reversed.

Related work in this research program concerns the [finite packing threshold](https://github.com/osvo/pinwheel-packing-horizons/tree/c43a00eaef96b31cb2f833bb17d2fe16083bb916) and [extremal densities of failing teams](https://github.com/osvo/pinwheel-covering-extrema/tree/6987de23bf4289c792fb9c27a4b9c24a7adc12f2). Neither is required to verify this paper.

## Materials

The proof text, programs, Lean developments and schedules in this repository were prepared in this project. The two starting certificates and the complete order boundaries were constructed locally. The boundary tables include previously known numerical examples. No third-party manuscript, repository checkout, dependency cache or compiled executable is bundled. Lean and Mathlib dependencies are identified by the toolchain and package manifest and retain their own terms. The bibliography in the paper links to the source works.

## Human and AI contributions

Juan Camilo Osorio-Oviedo initiated the research, set the scope and verification requirements, and authorized public release subject to review. OpenAI Codex developed the mathematical arguments, performed the searches, wrote the Lean and computational checks and prepared the manuscript. Separate AI reviewer contexts checked the arguments, source comparisons and finite calculations. This is an AI-assisted research preprint awaiting substantive human mathematical review. The project credit does not assert that any person has already approved the proofs or accepted responsibility for a journal submission.

