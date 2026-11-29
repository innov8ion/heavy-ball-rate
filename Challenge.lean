module

public import Mathlib

/-!
# Challenge: the rate of the heavy-ball method at four condition numbers

Polyak's heavy-ball method, `x (t + 2) = x (t + 1) - γ ∇f (x (t + 1)) + β (x (t + 1) - x t)`, is the
prototype of the momentum methods of machine learning. On the class of `L`-smooth `μ`-strongly
convex functions it cannot reach the accelerated rate of quadratics, and M. Hernanz, *The Optimal
Rate Constant of Heavy-Ball Momentum on Smooth Strongly Convex Functions*, arXiv:2611.12310 (2026),
determines how fast it can be: the best rate is `1 - c(κ)/κ` with `c(κ) → 8`, where `κ = L/μ`.

Section 8.1 and Appendix C of that paper give explicit rational tunings `(γ, β)` at
`κ = 100, 400, 1000, 10000` and prove, with a Lyapunov function verified in exact arithmetic, that
they have the rates `1 - c/κ` with `c = 5.032, 6.173, 6.734, 7.548` on the whole class, in every
dimension. The statements below are these four rates, with explicit constants, for every real
Hilbert space, and the fact that each rate is attained on a quadratic of the class.

For comparison, the last two statements are the classical exact rate of gradient descent on the
same class: `(κ - 1)/(κ + 1) = 1 - (2κ/(κ + 1))/κ` with the step size `2/(L + μ)`, and no better
with any step size. So the constant of gradient descent is `2κ/(κ + 1) < 2`.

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

/-- **Heavy-ball at `κ = 100`**: rate `1 - 5.032/κ`, on every `L`-smooth `L/100`-strongly
convex function. -/
theorem heavyBall_rate_100 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 100) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (4958407 / 3125000 / L) (203195907 / 312500000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 21 * (11871 / 12500) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  sorry

/-- The rate at `κ = 100` is attained on a quadratic of the class. -/
theorem heavyBall_rate_100_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex (L / 100) L f g ∧ g 0 = 0 ∧
      IsHeavyBall (4958407 / 3125000 / L) (203195907 / 312500000) g x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (11871 / 12500) ^ t * ‖x 1 - 0‖ := by
  sorry

/-- **Heavy-ball at `κ = 400`**: rate `1 - 6.173/κ`, on every `L`-smooth `L/400`-strongly
convex function. -/
theorem heavyBall_rate_400 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 400) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (133279034566039 / 123070937500000 / L) (101480295257 / 125000000000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 40 * (393827 / 400000) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  sorry

/-- The rate at `κ = 400` is attained on a quadratic of the class. -/
theorem heavyBall_rate_400_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex (L / 400) L f g ∧ g 0 = 0 ∧
      IsHeavyBall (133279034566039 / 123070937500000 / L) (101480295257 / 125000000000) g x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (393827 / 400000) ^ t * ‖x 1 - 0‖ := by
  sorry

/-- **Heavy-ball at `κ = 1000`**: rate `1 - 6.734/κ`, on every `L`-smooth `L/1000`-strongly
convex function. -/
theorem heavyBall_rate_1000 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 1000) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (387381978567129 / 496633000000000 / L) (878213437313 / 1000000000000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 64 * (496633 / 500000) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  sorry

/-- The rate at `κ = 1000` is attained on a quadratic of the class. -/
theorem heavyBall_rate_1000_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex (L / 1000) L f g ∧ g 0 = 0 ∧
      IsHeavyBall (387381978567129 / 496633000000000 / L) (878213437313 / 1000000000000) g x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (496633 / 500000) ^ t * ‖x 1 - 0‖ := by
  sorry

/-- **Heavy-ball at `κ = 10000`**: rate `1 - 7.548/κ`, on every `L`-smooth `L/10000`-strongly
convex function. -/
theorem heavyBall_rate_10000 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 10000) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (74017896690099 / 249811300000000 / L) (960020029523 / 1000000000000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 241 * (2498113 / 2500000) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  sorry

/-- The rate at `κ = 10000` is attained on a quadratic of the class. -/
theorem heavyBall_rate_10000_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex (L / 10000) L f g ∧ g 0 = 0 ∧
      IsHeavyBall (74017896690099 / 249811300000000 / L) (960020029523 / 1000000000000) g x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (2498113 / 2500000) ^ t * ‖x 1 - 0‖ := by
  sorry

/-- **Gradient descent with the step size `2/(L + μ)` has the rate `(L - μ)/(L + μ)`.** -/
theorem gradientDescent_rate {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsGradientDescent (2 / (L + μ)) g x) (t : ℕ) :
    ‖x t - xs‖ ≤ ((L - μ) / (L + μ)) ^ t * ‖x 0 - xs‖ := by
  sorry

/-- **No step size gives gradient descent a better rate than `(L - μ)/(L + μ)`**: for every `γ`
there are a quadratic of the class and a sequence of gradient descent, from a non-zero starting
point, whose distance to the minimiser decays no faster. -/
theorem gradientDescent_rate_sharp [Nontrivial E] {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (γ : ℝ) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex μ L f g ∧ g 0 = 0 ∧
      IsGradientDescent γ g x ∧ x 0 ≠ 0 ∧
      ∀ t, ((L - μ) / (L + μ)) ^ t * ‖x 0 - 0‖ ≤ ‖x t - 0‖ := by
  sorry

end HeavyBall

end
