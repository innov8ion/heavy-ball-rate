module

public import Mathlib

/-!
# Challenge: the rate of the heavy-ball method

Polyak's heavy-ball method, `x (t + 2) = x (t + 1) - γ ∇f (x (t + 1)) + β (x (t + 1) - x t)`, is the
prototype of the momentum methods of machine learning. On the class of `L`-smooth `μ`-strongly
convex functions it cannot reach the accelerated rate of quadratics, and M. Hernanz, *The Optimal
Rate Constant of Heavy-Ball Momentum on Smooth Strongly Convex Functions*, arXiv:2611.12310 (2026),
determines how fast it can be: the best rate is `1 - c(κ)/κ` with `c(κ) → 8`, where `κ = L/μ`.

**Theorem B of that paper** is the upper bound: for every `κ ≥ 400`, with `s = κ^(-1/2)`,
`C = 8 - 64 s`, `r = 1 - C s²`, the tuning `β = r (r - 4 s)`, `γ = C s (4 + C s)/L` has the rate
`r = 1 - (8 - 64/√κ)/κ` on the whole class, in every dimension and from every pair of initial
points, and the rate is attained on the quadratic `(μ/2) ‖y‖²` of the class, already from rest. The first four
statements below are this theorem, for every real Hilbert space, with the explicit constant `κ`,
and the fact that this rate is smaller than the best rate of gradient descent.

Section 8.1 and Appendix C of the paper give explicit rational tunings `(γ, β)` at
`κ = 100, 400, 1000, 10000` with the better rates `1 - c/κ`, `c = 5.032, 6.173, 6.734, 7.548`.
The next eight statements are these four rates, with explicit constants, and the fact that each
is attained on the quadratic `(μ/2) ‖y‖²` of the class, `μ = L/κ`.

For comparison, the last two statements are the classical exact rate of gradient descent on the
same class: `(κ - 1)/(κ + 1) = 1 - (2κ/(κ + 1))/κ` with the step size `2/(L + μ)`, and no better
with any step size. So the constant of gradient descent is `2κ/(κ + 1) < 2`.

Every statement that a rate is attained names its function: the quadratic `(c/2) ‖y‖²` with the
gradient `c • y`, where `c = μ` for the heavy-ball method and `μ ≤ c ≤ L` for gradient descent, and
says that it belongs to the class.

The definitions below are those of `HeavyBall.Defs`, restated verbatim.
-/

@[expose] public section

namespace HeavyBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `f` is `μ`-strongly convex and `L`-smooth, with gradient `g`. -/
structure IsSmoothStronglyConvex (μ L : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  /-- `g` is the gradient of `f`. -/
  hasGradientAt : ∀ x, HasGradientAt f (g x) x
  /-- `f` is `μ`-strongly convex. -/
  strongConvexOn : StrongConvexOn Set.univ μ f
  /-- The gradient is `L`-Lipschitz. -/
  lipschitz : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖

/-- The heavy-ball method with step size `γ` and momentum `β`, for the gradient `g`. -/
def IsHeavyBall (γ β : ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  ∀ t, x (t + 2) = x (t + 1) - γ • g (x (t + 1)) + β • (x (t + 1) - x t)

/-- Gradient descent with step size `γ`, for the gradient `g`. -/
def IsGradientDescent (γ : ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  ∀ t, x (t + 1) = x t - γ • g (x t)

/-- **Heavy-ball for every `κ ≥ 400`** (Hernanz, Theorem B): with `s = √(μ/L) = κ^(-1/2)` and the
tuning `γ = C s (4 + C s)/L`, `β = r (r - 4 s)`, where `C = 8 - 64 s` and `r = 1 - C s²`, the
method converges at the rate `r = 1 - (8 - 64/√κ)/κ` on every `L`-smooth `μ`-strongly convex
function. The constant is `κ = L/μ`. -/
theorem heavyBall_rate_of_le {μ L s : ℝ} (hμ : 0 < μ) (hκ : 400 * μ ≤ L) (hs : s = √(μ / L))
    {f : E → ℝ} {g : E → E} (hf : IsSmoothStronglyConvex μ L f g) {xs : E} (hxs : g xs = 0)
    {x : ℕ → E}
    (hx : IsHeavyBall ((8 - 64 * s) * s * (4 + (8 - 64 * s) * s) / L)
      ((1 - (8 - 64 * s) * s ^ 2) * (1 - (8 - 64 * s) * s ^ 2 - 4 * s)) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤
      L / μ * (1 - (8 - 64 * s) * s ^ 2) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  sorry

/-- The rate of Theorem B is attained on the quadratic `(μ/2) ‖y‖²`, which belongs to the class,
by a geometric sequence. The minimiser is `0`. -/
theorem heavyBall_rate_of_le_sharp [Nontrivial E] {μ L s : ℝ} (hμ : 0 < μ) (hκ : 400 * μ ≤ L)
    (hs : s = √(μ / L)) :
    ∃ x : ℕ → E,
      IsSmoothStronglyConvex μ L (fun y : E => μ / 2 * ‖y‖ ^ 2) (fun y : E => μ • y) ∧
      IsHeavyBall ((8 - 64 * s) * s * (4 + (8 - 64 * s) * s) / L)
        ((1 - (8 - 64 * s) * s ^ 2) * (1 - (8 - 64 * s) * s ^ 2 - 4 * s))
        (fun y : E => μ • y) x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (1 - (8 - 64 * s) * s ^ 2) ^ t * ‖x 1 - 0‖ := by
  sorry

/-- The rate of Theorem B is attained from rest: on the quadratic `(μ/2) ‖y‖²`, which belongs to
the class and has the minimiser `x⋆ = 0`, the heavy-ball sequence with `x 1 = x 0 ≠ 0` has
`‖x t - x⋆‖ ≥ rᵗ ‖x 0 - x⋆‖` for every `t`. -/
theorem heavyBall_rate_of_le_sharp_rest [Nontrivial E] {μ L s : ℝ} (hμ : 0 < μ)
    (hκ : 400 * μ ≤ L) (hs : s = √(μ / L)) :
    ∃ x : ℕ → E,
      IsSmoothStronglyConvex μ L (fun y : E => μ / 2 * ‖y‖ ^ 2) (fun y : E => μ • y) ∧
      IsHeavyBall ((8 - 64 * s) * s * (4 + (8 - 64 * s) * s) / L)
        ((1 - (8 - 64 * s) * s ^ 2) * (1 - (8 - 64 * s) * s ^ 2 - 4 * s))
        (fun y : E => μ • y) x ∧
      x 1 = x 0 ∧ x 0 ≠ 0 ∧
      ∀ t, (1 - (8 - 64 * s) * s ^ 2) ^ t * ‖x 0 - 0‖ ≤ ‖x t - 0‖ := by
  sorry

/-- For `κ ≥ 400` the rate of Theorem B is smaller than `(L - μ)/(L + μ) = (κ - 1)/(κ + 1)`, the
best rate of gradient descent on the class (`gradientDescent_rate`,
`gradientDescent_rate_sharp`). -/
theorem rate_lt_gradientDescent {μ L s : ℝ} (hμ : 0 < μ) (hκ : 400 * μ ≤ L)
    (hs : s = √(μ / L)) : 1 - (8 - 64 * s) * s ^ 2 < (L - μ) / (L + μ) := by
  sorry

/-- **Heavy-ball at `κ = 100`**: rate `1 - 5.032/κ`, on every `L`-smooth `L/100`-strongly
convex function. -/
theorem heavyBall_rate_100 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 100) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (4958407 / 3125000 / L) (203195907 / 312500000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 21 * (11871 / 12500) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  sorry

/-- The rate at `κ = 100` is attained on the quadratic `(μ/2) ‖y‖²` with `μ = L/100`, which
belongs to the class. The minimiser is `0`. -/
theorem heavyBall_rate_100_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ x : ℕ → E,
      IsSmoothStronglyConvex (L / 100) L (fun y : E => L / 100 / 2 * ‖y‖ ^ 2) (fun y : E => (L / 100) • y) ∧
      IsHeavyBall (4958407 / 3125000 / L) (203195907 / 312500000)
        (fun y : E => (L / 100) • y) x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (11871 / 12500) ^ t * ‖x 1 - 0‖ := by
  sorry

/-- **Heavy-ball at `κ = 400`**: rate `1 - 6.173/κ`, on every `L`-smooth `L/400`-strongly
convex function. -/
theorem heavyBall_rate_400 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 400) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (133279034566039 / 123070937500000 / L) (101480295257 / 125000000000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 40 * (393827 / 400000) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  sorry

/-- The rate at `κ = 400` is attained on the quadratic `(μ/2) ‖y‖²` with `μ = L/400`, which
belongs to the class. The minimiser is `0`. -/
theorem heavyBall_rate_400_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ x : ℕ → E,
      IsSmoothStronglyConvex (L / 400) L (fun y : E => L / 400 / 2 * ‖y‖ ^ 2) (fun y : E => (L / 400) • y) ∧
      IsHeavyBall (133279034566039 / 123070937500000 / L) (101480295257 / 125000000000)
        (fun y : E => (L / 400) • y) x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (393827 / 400000) ^ t * ‖x 1 - 0‖ := by
  sorry

/-- **Heavy-ball at `κ = 1000`**: rate `1 - 6.734/κ`, on every `L`-smooth `L/1000`-strongly
convex function. -/
theorem heavyBall_rate_1000 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 1000) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (387381978567129 / 496633000000000 / L) (878213437313 / 1000000000000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 64 * (496633 / 500000) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  sorry

/-- The rate at `κ = 1000` is attained on the quadratic `(μ/2) ‖y‖²` with `μ = L/1000`, which
belongs to the class. The minimiser is `0`. -/
theorem heavyBall_rate_1000_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ x : ℕ → E,
      IsSmoothStronglyConvex (L / 1000) L (fun y : E => L / 1000 / 2 * ‖y‖ ^ 2) (fun y : E => (L / 1000) • y) ∧
      IsHeavyBall (387381978567129 / 496633000000000 / L) (878213437313 / 1000000000000)
        (fun y : E => (L / 1000) • y) x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (496633 / 500000) ^ t * ‖x 1 - 0‖ := by
  sorry

/-- **Heavy-ball at `κ = 10000`**: rate `1 - 7.548/κ`, on every `L`-smooth `L/10000`-strongly
convex function. -/
theorem heavyBall_rate_10000 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 10000) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (74017896690099 / 249811300000000 / L) (960020029523 / 1000000000000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 241 * (2498113 / 2500000) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  sorry

/-- The rate at `κ = 10000` is attained on the quadratic `(μ/2) ‖y‖²` with `μ = L/10000`, which
belongs to the class. The minimiser is `0`. -/
theorem heavyBall_rate_10000_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ x : ℕ → E,
      IsSmoothStronglyConvex (L / 10000) L (fun y : E => L / 10000 / 2 * ‖y‖ ^ 2) (fun y : E => (L / 10000) • y) ∧
      IsHeavyBall (74017896690099 / 249811300000000 / L) (960020029523 / 1000000000000)
        (fun y : E => (L / 10000) • y) x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (2498113 / 2500000) ^ t * ‖x 1 - 0‖ := by
  sorry

/-- **Gradient descent with the step size `2/(L + μ)` has the rate `(L - μ)/(L + μ)`.** -/
theorem gradientDescent_rate {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsGradientDescent (2 / (L + μ)) g x) (t : ℕ) :
    ‖x t - xs‖ ≤ ((L - μ) / (L + μ)) ^ t * ‖x 0 - xs‖ := by
  sorry

/-- **No step size gives gradient descent a better rate than `(L - μ)/(L + μ)`**: for every `γ`
there are a quadratic `(c/2) ‖y‖²` with `μ ≤ c ≤ L`, which belongs to the class, and a sequence of
gradient descent on it, from a non-zero starting point, whose distance to the minimiser `0` decays
no faster. -/
theorem gradientDescent_rate_sharp [Nontrivial E] {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (γ : ℝ) :
    ∃ (c : ℝ) (x : ℕ → E), μ ≤ c ∧ c ≤ L ∧
      IsSmoothStronglyConvex μ L (fun y : E => c / 2 * ‖y‖ ^ 2) (fun y : E => c • y) ∧
      IsGradientDescent γ (fun y : E => c • y) x ∧ x 0 ≠ 0 ∧
      ∀ t, ((L - μ) / (L + μ)) ^ t * ‖x 0 - 0‖ ≤ ‖x t - 0‖ := by
  sorry

end HeavyBall

end
