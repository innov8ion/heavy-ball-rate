# The rate of heavy-ball momentum at four condition numbers, in Lean 4

A machine-checked Lean 4 proof of the four exact rates of Section 8.1 and Appendix C of Marcos Hernanz, [*The Optimal Rate Constant of Heavy-Ball Momentum on Smooth Strongly Convex Functions*](https://arxiv.org/abs/2611.12310) (arXiv:2611.12310, 2026).

Polyak's heavy-ball method,

> x(t+2) = x(t+1) − γ ∇f(x(t+1)) + β (x(t+1) − x(t)),

is the prototype of the momentum methods used to train neural networks. On quadratics it is much faster than gradient descent, but on the class of L-smooth μ-strongly convex functions no choice of (γ, β) reaches that accelerated rate. Hernanz determines how fast it can be: with κ = L/μ, the best rate over all tunings is 1 − c(κ)/κ with c(κ) → 8, against a constant below 2 for gradient descent. At four condition numbers the paper gives explicit rational tunings and proves their rates with a Lyapunov function checked in exact arithmetic by a computer algebra system. Those four results are proved here.

| κ | step size γL | momentum β | rate r | c = κ(1 − r) | best gradient descent, 2κ/(κ+1) |
|---:|---|---|---|---:|---:|
| 100 | 4958407/3125000 | 203195907/312500000 | 11871/12500 | **5.032** | 1.980 |
| 400 | 133279034566039/123070937500000 | 101480295257/125000000000 | 393827/400000 | **6.173** | 1.995 |
| 1,000 | 387381978567129/496633000000000 | 878213437313/1000000000000 | 496633/500000 | **6.734** | 1.998 |
| 10,000 | 74017896690099/249811300000000 | 960020029523/1000000000000 | 2498113/2500000 | **7.548** | 2.000 |

```lean
structure IsSmoothStronglyConvex (μ L : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  hasGradientAt : ∀ x, HasGradientAt f (g x) x
  strongConvexOn : StrongConvexOn Set.univ μ f
  lipschitz : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖

def IsHeavyBall (γ β : ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  ∀ t, x (t + 2) = x (t + 1) - γ • g (x (t + 1)) + β • (x (t + 1) - x t)

theorem heavyBall_rate_100 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 100) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (4958407 / 3125000 / L) (203195907 / 312500000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 21 * (11871 / 12500) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖)

theorem heavyBall_rate_100_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex (L / 100) L f g ∧ g 0 = 0 ∧
      IsHeavyBall (4958407 / 3125000 / L) (203195907 / 312500000) g x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (11871 / 12500) ^ t * ‖x 1 - 0‖
```

```lean
def IsGradientDescent (γ : ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  ∀ t, x (t + 1) = x t - γ • g (x t)

theorem gradientDescent_rate {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsGradientDescent (2 / (L + μ)) g x) (t : ℕ) :
    ‖x t - xs‖ ≤ ((L - μ) / (L + μ)) ^ t * ‖x 0 - xs‖

theorem gradientDescent_rate_sharp [Nontrivial E] {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (γ : ℝ) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex μ L f g ∧ g 0 = 0 ∧
      IsGradientDescent γ g x ∧ x 0 ≠ 0 ∧
      ∀ t, ((L - μ) / (L + μ)) ^ t * ‖x 0 - 0‖ ≤ ‖x t - 0‖
```

Here `E` is any real Hilbert space, so the statements hold in every dimension, and `x 0`, `x 1` are arbitrary starting points. The first theorem is the rate; the second says that it is attained on a quadratic of the class, so `r` is the exact rate of the tuning. The theorems for κ = 400, 1000 and 10000 have the same form, with the constants 40, 64 and 241 in place of 21. The last two theorems are the comparison: gradient descent with its best step size has the rate (κ − 1)/(κ + 1), and no step size does better, so its constant is exactly 2κ/(κ + 1). At κ = 100 that rate is 99/101 ≈ 0.9802, against 0.9497 for heavy-ball.

## What is new, and what is not

- **The tunings, the rates and the method of proof are Hernanz's.** The paper says its proofs "are not formalized in a proof assistant, so the trust base includes the correctness of the polynomial routines of SymPy".
- **This is a formal proof of the four fixed-κ results.** As far as we can find, they had none: the author's repository contains no Lean, and a search of GitHub found no formalization of a heavy-ball rate on this class.
- **The certificates were recomputed.** The tunings, the rates and three entries of each Lyapunov matrix are those of the paper's Table 4. The other three entries, the dissipation matrix and the decompositions into squares were derived again from the paper's description (`gen/certificates.py`) and are checked by Lean, so the generator is not trusted.
- **The analysis is proved from Mathlib's definitions:** the first-order inequality for strongly convex functions, the descent lemma, and the lower bound that convexity and smoothness give together. Nothing about the class is assumed.
- **The constants `M` are ours.** The paper gives its constant for the tuning of its Theorem B; the constants 21, 40, 64 and 241 here come from a cruder bound on the initial value of the Lyapunov function.
- **The comparison with gradient descent is proved too.** It is the classical result (Nesterov, Theorem 2.1.15), stated here with the same definitions: the rate (κ − 1)/(κ + 1) for the step size 2/(L + μ), and a quadratic of the class, for every step size, on which gradient descent is no faster.
- **Not included:** the paper's main theorems. Theorem A (no tuning is faster than 1 − 8/κ) and Theorem B (an explicit tuning with rate 1 − (8 − 64/√κ)/κ for every κ ≥ 400) are not formalized.
- **Scope of the conclusions.** Each theorem is about one tuning at one condition number. It does not say that the tuning is the best one at that κ.

## How the proof works

1. **Reduction** (`HeavyBall/Certificate.lean`). For a function of the class with minimiser `x⋆`, let `φ = f/L − (q/2) ‖· − x⋆‖²` with `q = 1/κ`, `p = ∇φ` and `u_t = x_t − x⋆`. The method reads `u_{t+1} = (1 + β − hq) u_t − β u_{t−1} − h p_t` with `h = γL`.
2. **Three inequalities** (`HeavyBall/Smooth.lean`). Strong convexity of `f` puts `φ` above its tangent planes, and the Lipschitz gradient puts it below them plus `(1−q)/2 ‖·‖²`. Together these give `φ(y) ≥ φ(x) + ⟨p(x), y − x⟩ + ‖p(y) − p(x)‖²/(2(1−q))`. The first two are proved along a segment, with one-variable calculus.
3. **The Lyapunov function.** `V_t = ξ_tᵀ (P ⊗ I) ξ_t + φ(x_{t−1}) − φ(x⋆)` with `ξ_t = (u_t, u_{t−1}, p_{t−1})` and a symmetric 3 × 3 matrix `P`. A *certificate* is `P` together with two decompositions into squares, which say, as identities between quadratic forms in the Gram matrix of four vectors, that `r² V_t − V_{t+1}` minus non-negative multiples of two instances of the inequality of step 2 is a sum of three squares, and that `V_t ≥ e₃ ‖u_t‖²`.
4. **From a certificate to a rate** (`Cert.Valid.rate`). `V_{t+1} ≤ r² V_t`, so `e₃ ‖u_t‖² ≤ r^{2t} V_0`, and `V_0` is bounded by the initial distances. This is proved once, for any valid certificate and any Hilbert space.
5. **The four certificates** (`HeavyBall/Certs.lean`, generated). Each validity proof is a few rational inequalities and two polynomial identities, checked by `norm_num` and `ring`.
6. **Sharpness** (`HeavyBall/Main.lean`). `r` is a root of `z² − (1 + β − hq) z + β`, so on the quadratic `(μ/2)‖x‖²` the sequence `x_t = rᵗ v` is generated by the method.
7. **Gradient descent** (`HeavyBall/GradientDescent.lean`). The inequality of step 2, used at a point and at the minimiser in both directions, gives `(L + μ)⟨∇f(x), x − x⋆⟩ ≥ ‖∇f(x)‖² + μL ‖x − x⋆‖²`, and the contraction follows by expanding a square. For the converse, one of the quadratics of curvature μ or L contracts by at least (L − μ)/(L + μ) in absolute value, whatever the step size.

Before the formalization, the certificates were re-derived and checked in exact rational arithmetic by a separate Python program written from the paper's description.

## Files

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The statements to audit: the three definitions and the ten theorems, Mathlib imports only |
| `Solution.lean` | Re-exports the proved theorems; `comparator.json` checks them against `Challenge.lean` |
| `HeavyBall/Defs.lean` | `IsSmoothStronglyConvex`, `IsHeavyBall`, `IsGradientDescent` |
| `HeavyBall/Smooth.lean` | The three inequalities for smooth strongly convex functions |
| `HeavyBall/Certificate.lean` | Certificates, and the theorem that a valid certificate gives a rate |
| `HeavyBall/Certs.lean` | Generated: the four certificates and their validity |
| `HeavyBall/GradientDescent.lean` | The exact rate of gradient descent |
| `HeavyBall/Main.lean` | The eight theorems on heavy-ball |
| `gen/certificates.py`, `gen/emit.py` | The generator of `Certs.lean` |
| `formalization.yaml` | Sources, authorship and AI use, in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format |
| `scripts/`, `.github/` | The [Palomar](https://palomar-registry.org/) template's source, metadata and Comparator checks |

## Building

Pinned to Lean v4.36.0 and Mathlib `fc4f59e`. Every Lean file is a module, as the Palomar registry requires.

```sh
lake exe cache get               # fetch prebuilt Mathlib
lake build
./scripts/verify-comparator.sh   # Linux with bubblewrap: check Solution against Challenge
```

On an Apple M4 the project's own modules build in under a minute.

To regenerate the generated module:

```sh
python3 gen/emit.py HeavyBall
```

## Credits and AI use

- **Results:** Marcos Hernanz (arXiv:2611.12310, CC BY 4.0).
- **Formalization:** David I. Goldstick ([ORCID 0009-0000-3722-2887](https://orcid.org/0009-0000-3722-2887)), 2026.

The formalization was produced with Claude (Anthropic) in Claude Code, using the model Claude Fable 5.2, under the direction of David I. Goldstick, who is responsible for this work.

## References

- M. Hernanz, *The Optimal Rate Constant of Heavy-Ball Momentum on Smooth Strongly Convex Functions*, arXiv:2611.12310 (2026). https://arxiv.org/abs/2611.12310
- B. T. Polyak, *Some methods of speeding up the convergence of iteration methods*, USSR Comput. Math. Math. Phys. 4 (1964), no. 5, 1–17.
- Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018 (Theorem 2.1.15, as cited by Hernanz).
- B. Goujaud, A. Taylor and A. Dieuleveut, *Provable non-accelerations of the heavy-ball method*, Math. Program. (2025), online first. https://doi.org/10.1007/s10107-025-02269-2
- A. B. Taylor, J. M. Hendrickx and F. Glineur, *Smooth strongly convex interpolation and exact worst-case performance of first-order methods*, Math. Program. 161 (2017), no. 1–2, 307–345.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
