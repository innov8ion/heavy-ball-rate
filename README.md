# The rate of heavy-ball momentum for every condition number κ ≥ 400, in Lean 4

A machine-checked Lean 4 proof of Theorem B of Marcos Hernanz, [*The Optimal Rate Constant of Heavy-Ball Momentum on Smooth Strongly Convex Functions*](https://arxiv.org/abs/2611.12310) (arXiv:2611.12310, 2026), and of the four exact rates of its Section 8.1 and Appendix C.

**Registered on Palomar** as [PALOMAR-2026-12-03-000095](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000095): version 1 is commit `a1f1212`. Release v1.1.0 has the same Lean sources as that commit and adds this notice and the version number. It was registered after Palomar's mechanical verification with `lake comparator` and its automated review of the statements.

Polyak's heavy-ball method,

> x(t+2) = x(t+1) − γ ∇f(x(t+1)) + β (x(t+1) − x(t)),

is the prototype of the momentum methods used to train neural networks. On quadratics it is much faster than gradient descent, but on the class of L-smooth μ-strongly convex functions no choice of (γ, β) reaches that accelerated rate. Hernanz determines how fast it can be: with κ = L/μ, the best rate over all tunings is 1 − c(κ)/κ with c(κ) → 8, against a constant below 2 for gradient descent.

**Theorem B** is the half of that result which says such a rate can be reached. For every κ ≥ 400, with s = κ^(−1/2), C = 8 − 64s and r = 1 − Cs², the tuning

> β = r (r − 4s),  γ = C s (4 + C s) / L

converges at the rate r = 1 − (8 − 64/√κ)/κ on every function of the class, in every dimension and from every pair of starting points, and the rate is attained on a quadratic of the class, already from rest. The paper proves it with a Lyapunov function whose positivity is checked by a computer algebra system. It is proved here, for all κ ≥ 400 at once:

```lean
theorem heavyBall_rate_of_le {μ L s : ℝ} (hμ : 0 < μ) (hκ : 400 * μ ≤ L) (hs : s = √(μ / L))
    {f : E → ℝ} {g : E → E} (hf : IsSmoothStronglyConvex μ L f g) {xs : E} (hxs : g xs = 0)
    {x : ℕ → E}
    (hx : IsHeavyBall ((8 - 64 * s) * s * (4 + (8 - 64 * s) * s) / L)
      ((1 - (8 - 64 * s) * s ^ 2) * (1 - (8 - 64 * s) * s ^ 2 - 4 * s)) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤
      L / μ * (1 - (8 - 64 * s) * s ^ 2) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖)

theorem heavyBall_rate_of_le_sharp_rest [Nontrivial E] {μ L s : ℝ} (hμ : 0 < μ)
    (hκ : 400 * μ ≤ L) (hs : s = √(μ / L)) :
    ∃ x : ℕ → E,
      IsSmoothStronglyConvex μ L (fun y : E => μ / 2 * ‖y‖ ^ 2) (fun y : E => μ • y) ∧
      IsHeavyBall ((8 - 64 * s) * s * (4 + (8 - 64 * s) * s) / L)
        ((1 - (8 - 64 * s) * s ^ 2) * (1 - (8 - 64 * s) * s ^ 2 - 4 * s))
        (fun y : E => μ • y) x ∧
      x 1 = x 0 ∧ x 0 ≠ 0 ∧
      ∀ t, (1 - (8 - 64 * s) * s ^ 2) ^ t * ‖x 0 - 0‖ ≤ ‖x t - 0‖

theorem rate_lt_gradientDescent {μ L s : ℝ} (hμ : 0 < μ) (hκ : 400 * μ ≤ L)
    (hs : s = √(μ / L)) : 1 - (8 - 64 * s) * s ^ 2 < (L - μ) / (L + μ)
```

The first theorem is the rate, with the constant κ. The second says that it is attained from rest, and names the function on which it is: the quadratic (μ/2)‖y‖², with gradient μy and minimiser 0, which the statement says belongs to the class (`heavyBall_rate_of_le_sharp` gives, on the same quadratic, a sequence with exactly ‖x(t+1)‖ = rᵗ‖x(1)‖). The third says that this rate beats the best rate of gradient descent, (κ − 1)/(κ + 1), which is proved below to be exact.

At four condition numbers the paper also gives explicit rational tunings, each with its own certificate; at κ = 400, 1000 and 10000 their rates are better than Theorem B's. Those four results are proved here too.

| κ | step size γL | momentum β | rate r | c = κ(1 − r) | best gradient descent, 2κ/(κ+1) |
|---:|---|---|---|---:|---:|
| 100 | 4958407/3125000 | 203195907/312500000 | 11871/12500 | **5.032** | 1.980 |
| 400 | 133279034566039/123070937500000 | 101480295257/125000000000 | 393827/400000 | **6.173** | 1.995 |
| 1,000 | 387381978567129/496633000000000 | 878213437313/1000000000000 | 496633/500000 | **6.734** | 1.998 |
| 10,000 | 74017896690099/249811300000000 | 960020029523/1000000000000 | 2498113/2500000 | **7.548** | 2.000 |

The definitions, and the statements at κ = 100:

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
    ∃ x : ℕ → E,
      IsSmoothStronglyConvex (L / 100) L (fun y : E => L / 100 / 2 * ‖y‖ ^ 2) (fun y : E => (L / 100) • y) ∧
      IsHeavyBall (4958407 / 3125000 / L) (203195907 / 312500000)
        (fun y : E => (L / 100) • y) x ∧ x 1 ≠ 0 ∧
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
    ∃ (c : ℝ) (x : ℕ → E), μ ≤ c ∧ c ≤ L ∧
      IsSmoothStronglyConvex μ L (fun y : E => c / 2 * ‖y‖ ^ 2) (fun y : E => c • y) ∧
      IsGradientDescent γ (fun y : E => c • y) x ∧ x 0 ≠ 0 ∧
      ∀ t, ((L - μ) / (L + μ)) ^ t * ‖x 0 - 0‖ ≤ ‖x t - 0‖
```

Here `E` is any real Hilbert space, so the statements hold in every dimension, and `x 0`, `x 1` are arbitrary starting points. The first theorem is the rate; the second says that it is attained on the quadratic (μ/2)‖y‖² with μ = L/100, which belongs to the class, so `r` is the exact rate of the tuning. The theorems for κ = 400, 1000 and 10000 have the same form, with the constants 40, 64 and 241 in place of 21. The last two theorems are the comparison: gradient descent with its best step size has the rate (κ − 1)/(κ + 1), and no step size does better: for every step size there is a quadratic (c/2)‖y‖² with μ ≤ c ≤ L on which it is no faster. So its constant is exactly 2κ/(κ + 1). At κ = 100 that rate is 99/101 ≈ 0.9802, against 0.9497 for heavy-ball.

## What is new, and what is not

- **The tunings, the rates and the method of proof are Hernanz's.** The paper says its proofs "are not formalized in a proof assistant, so the trust base includes the correctness of the polynomial routines of SymPy".
- **This is a formal proof of Theorem B and of the four fixed-κ results.** As far as we can find, they had none: the author's repository contains no Lean, and a search of GitHub found no formalization of a heavy-ball rate on this class.
- **The certificates were recomputed.** For Theorem B the tuning is the paper's (4) and the Lyapunov matrix is that of its Appendix A, as rational functions of s; for the fixed κ the tunings, the rates and three entries of each Lyapunov matrix are those of Table 4. The dissipation matrix and the decompositions into squares were derived again from the paper's description (`gen/theorem_b.py`, `gen/certificates.py`) and are checked by Lean, so the generators are not trusted.
- **Positivity for all κ ≥ 400 is proved without root counting.** The paper shows that six leading minors are positive on 0 < s ≤ 1/20 by exact Sturm sequences in SymPy. Here each of the 22 polynomials that has to be positive on that interval, of degree up to 28, is written as a combination with non-negative coefficients of the products sʲ(1 − 20s)ⁿ⁻ʲ; Lean checks the identity with `ring`, and positivity is then immediate.
- **The analysis is proved from Mathlib's definitions:** the first-order inequality for strongly convex functions, the descent lemma, and the lower bound that convexity and smoothness give together. Nothing about the class is assumed.
- **The constants `M` are ours.** For Theorem B the constant here is κ; the paper's is smaller (78 at κ = 400 and about 1.6·10⁴ at κ = 10⁶, by its Table 3). The constants 21, 40, 64 and 241 at the fixed κ come from a cruder bound on the initial value of the Lyapunov function.
- **The comparison with gradient descent is proved too.** It is the classical result (Nesterov, Theorem 2.1.15), stated here with the same definitions: the rate (κ − 1)/(κ + 1) for the step size 2/(L + μ), and a quadratic of the class, for every step size, on which gradient descent is no faster.
- **Not included: Theorem A**, the matching lower bound (no tuning is faster than 1 − 8/κ in dimension two or more), and with it Corollaries 1 and 2 on the optimal constant. Its proof constructs non-quadratic functions of the class from interpolation conditions (Taylor, Hendrickx and Glineur), which, as far as we know, Mathlib does not have. Also not included: the remark of Section 6.5 that the same certificate works down to κ ≈ 357.29.
- **Scope of the conclusions.** Theorem B is about one tuning for each κ ≥ 400, and each fixed-κ theorem about one tuning at one condition number. None of them says that its tuning is the best one at that κ; the fixed-κ tunings at 400, 1000 and 10000 are in fact faster than Theorem B's.

## How the proof works

1. **Reduction** (`HeavyBall/Certificate.lean`). For a function of the class with minimiser `x⋆`, let `φ = f/L − (q/2) ‖· − x⋆‖²` with `q = 1/κ`, `p = ∇φ` and `u_t = x_t − x⋆`. The method reads `u_{t+1} = (1 + β − hq) u_t − β u_{t−1} − h p_t` with `h = γL`.
2. **Three inequalities** (`HeavyBall/Smooth.lean`). Strong convexity of `f` puts `φ` above its tangent planes, and the Lipschitz gradient puts it below them plus `(1−q)/2 ‖·‖²`. Together these give `φ(y) ≥ φ(x) + ⟨p(x), y − x⟩ + ‖p(y) − p(x)‖²/(2(1−q))`. The first two are proved along a segment, with one-variable calculus.
3. **The Lyapunov function.** `V_t = ξ_tᵀ (P ⊗ I) ξ_t + φ(x_{t−1}) − φ(x⋆)` with `ξ_t = (u_t, u_{t−1}, p_{t−1})` and a symmetric 3 × 3 matrix `P`. A *certificate* is `P` together with two decompositions into squares, which say, as identities between quadratic forms in the Gram matrix of four vectors, that `r² V_t − V_{t+1}` minus non-negative multiples of two instances of the inequality of step 2 is a sum of three squares, and that `V_t ≥ e₃ ‖u_t‖²`.
4. **From a certificate to a rate** (`Cert.Valid.rate`). `V_{t+1} ≤ r² V_t`, so `e₃ ‖u_t‖² ≤ r^{2t} V_0`, and `V_0` is bounded by the initial distances. This is proved once, for any valid certificate and any Hilbert space.
5. **The certificate of Theorem B** (`HeavyBall/CertB.lean`, generated). Its entries are rational functions of s. The two identities between quadratic forms are linear in the Gram data, so each is split into ten identities between rational functions of s (`Cert.diss_eq_of_units`, `Cert.lower_eq_of_units`), which `field_simp` and `ring` check. The weights of the squares and the bounds for the constant are quotients of polynomials that are positive on (0, 1/20], each with the certificate described above.
6. **The four certificates at fixed κ** (`HeavyBall/Certs.lean`, generated). Each validity proof is a few rational inequalities and two polynomial identities, checked by `norm_num` and `ring`.
7. **Sharpness** (`HeavyBall/Main.lean`, `HeavyBall/TheoremB.lean`). `r` is a root of `z² − (1 + β − hq) z + β`, so on the quadratic `(μ/2)‖x‖²` the sequence `x_t = rᵗ v` is generated by the method. For Theorem B the other root is `r − 4s`, and the sequence started at rest is `(a rᵗ + b (r − 4s)ᵗ) v` with `a + b = 1` and `b ≤ 0`, which is at least `rᵗ v` in norm.
8. **Gradient descent** (`HeavyBall/GradientDescent.lean`). The inequality of step 2, used at a point and at the minimiser in both directions, gives `(L + μ)⟨∇f(x), x − x⋆⟩ ≥ ‖∇f(x)‖² + μL ‖x − x⋆‖²`, and the contraction follows by expanding a square. For the converse, one of the quadratics of curvature μ or L contracts by at least (L − μ)/(L + μ) in absolute value, whatever the step size.

Before the formalization, the certificates were re-derived and checked in exact rational arithmetic by separate Python programs written from the paper's description. For Theorem B that program confirmed that the dissipation matrix built from the paper's `P` has the null vector `(1, 1/r, 0, 0)` identically in s, and that none of the minors has a root in [0, 1/20], by Sturm sequences of its own.

## Files

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The statements to audit: the three definitions and the fourteen theorems, Mathlib imports only |
| `Solution.lean` | Re-exports the proved theorems; `comparator.json` checks them against `Challenge.lean` |
| `HeavyBall/Defs.lean` | `IsSmoothStronglyConvex`, `IsHeavyBall`, `IsGradientDescent` |
| `HeavyBall/Smooth.lean` | The three inequalities for smooth strongly convex functions |
| `HeavyBall/Certificate.lean` | Certificates, and the theorem that a valid certificate gives a rate |
| `HeavyBall/CertB.lean` | Generated: the certificate of Theorem B as functions of s, and its validity for 0 < s ≤ 1/20 |
| `HeavyBall/TheoremB.lean` | Theorem B, its sharpness and the comparison with gradient descent |
| `HeavyBall/Certs.lean` | Generated: the four certificates at fixed κ and their validity |
| `HeavyBall/GradientDescent.lean` | The exact rate of gradient descent |
| `HeavyBall/Main.lean` | The eight theorems on heavy-ball at fixed κ |
| `gen/ratfn.py`, `gen/theorem_b.py`, `gen/emit_b.py` | The generator of `CertB.lean`, with its own exact polynomial arithmetic |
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

On an Apple M4 the project's own modules build in about a minute; `CertB.lean` takes about 40 seconds of it.

To regenerate the generated modules:

```sh
python3 gen/emit.py HeavyBall
python3 gen/emit_b.py HeavyBall
```

## How to cite

Goldstick, D. I. (2026). *Lean 4 Verification of Hernanz's Achievability Theorem for the Rate of Heavy-Ball Momentum*. Zenodo. https://doi.org/10.5281/zenodo.24658667 (all versions; v1.1.0 is https://doi.org/10.5281/zenodo.24792400; v1.0.0, in which the statements that a rate is attained do not name the function, is https://doi.org/10.5281/zenodo.24658668). See also [`CITATION.cff`](CITATION.cff).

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
