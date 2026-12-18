# Lean verification: four principal statements

For [*Fourier Cancellation, Pattern Frequencies, and Repetitions in Rational Bases*](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/c07e3cb6571e7c22e9f356fefa55e83a4413e707/works/rational-base-fourier-and-repetitions/paper/rational-base-fourier.pdf), by Chunqing Liu and Chuyu Liu. This supplement corresponds to the published manuscript at `c07e3cb6571e7c22e9f356fefa55e83a4413e707`; it does not revise the paper.

| Paper | Lean declaration | What is proved |
| --- | --- | --- |
| Theorem 1.1 | [`RationalBase.Base.rationalBaseFourier_theorem_1_1`](source/RBTheoremOne.lean#L12) | Uniform nonresonant Fourier cancellation for the actual digit sum in any coprime base $p/q$ with $p>q\ge2$, with the stated quadratic dependence on the phase gap, and exact resonance. |
| Corollary 4.1 | [`RationalBase.Base.gelfond_corollary_4_1`](source/RBGelfondReal.lean#L61) | For $g=\gcd(H,m,p-q)$ the count is zero unless $b\equiv qA\pmod g$. In the compatible case the main term is $gL/(Hm)$ with a power-saving error uniform in the interval start. |
| Theorem 5.1 | [`RationalBase.Base.rationalBaseJoint_theorem_5_1`](source/RBJointMain.lean#L12) | For arbitrary fixed nonnegative offsets, the patterns have rational joint digit-sum frequencies given by the finite carry process, with a power-saving error uniform in the interval start; occurring patterns have positive frequency. |
| Theorem 5.1 (dynamical part) | [`RationalBase.Base.rationalBaseJoint_dynamics_5_1`](source/RBJointDynamics.lean#L13) | The one-sided and bilateral language hulls are nonempty, minimal, and admit exactly one shift-invariant Borel probability measure. |
| Theorem 7.1 | [`RationalBase.shallit_critical_exponent_five`](source/RFCriticalExponent.lean#L167) | The normalized and unnormalized base-$3/2$ digit-sum parity words have critical exponent exactly 5, including fractional repetitions. The unnormalized word contains $(101)^5$ at zero-based positions $[18,33)$. |

Five declarations appear in the table because Theorem 5.1 has a frequency statement and a dynamical statement. The release does not claim a numerical calculator or a machine verification of every remark and literature comparison in the paper.

## Replaying the proof

- Lean 4.36.0, compiler revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` ([toolchain](lean-toolchain)).
- Mathlib revision [`fc4f59e`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842); use its locked dependencies and compatible prebuilt libraries.
- From this `verification/` directory, check `audit/source-sha256.txt` with `sha256sum -c audit/source-sha256.txt` (on macOS: `shasum -a 256 -c audit/source-sha256.txt`).
- Set `LEAN436` to the absolute path of the pinned Lean executable, `LEAN_DEPS_PATH` to the library search path of the pinned Mathlib checkout (on Unix, colon-separated directories), and `REPLAY_OUTPUT` to a fresh empty output directory. For example, in a checkout of the pinned Mathlib revision with its dependency cache installed, obtain the dependency path with `lake env printenv LEAN_PATH`. Resolve relative entries against that checkout before changing directories.
- Run `bash replay.sh`. It compiles the [95 modules in dependency order](audit/module-order.txt), serially, and then checks the three audit modules with `--trust=0`. No compiled objects are included.

**Verification record.** In the archived clean replay, 95/95 proof modules and all three kernel audit runs passed. The transitive axiom lists for the five endpoints contain only `propext`, `Classical.choice`, and `Quot.sound` ([endpoint lists](audit/endpoint-axioms.txt)). For this public supplement all 98 Lean files (95 proof modules and three audits) were matched byte-for-byte to the archived SHA-256 manifest. This source publication did not run a new compilation.

## Licensing

The original Lean sources and replay script are licensed under [Apache-2.0](LICENSE). Lean, Mathlib, and their dependencies are not bundled and keep their respective terms. The paper PDF and original LaTeX source remain [CC BY 4.0](../paper/LICENSE).
