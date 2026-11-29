module

public import HeavyBall.Certs

/-!
# The rate of heavy-ball at four condition numbers

For `κ = 100`, `400`, `1000` and `10000`, with the tunings of Table 4 of Hernanz (arXiv:2611.12310,
Section 8.1 and Appendix C), the heavy-ball method converges at the rate `r = 1 - c/κ` on every
`L`-smooth `L/κ`-strongly convex function, in every real Hilbert space and from every pair of
initial points:

`‖x (t + 1) - x⋆‖ ≤ M rᵗ (‖x 1 - x⋆‖ + ‖x 0 - x⋆‖)`,

with `c = 5.032`, `6.173`, `6.734` and `7.548` (`heavyBall_rate_100`, …). The best constant for
gradient descent is `2κ/(κ + 1) < 2`.

Each rate is attained: on the quadratic `(L/(2κ)) ‖x‖²`, which belongs to the class, the method has
a sequence with `‖x (t + 1)‖ = rᵗ ‖x 1‖` (`heavyBall_rate_100_sharp`, …). So `r` is the exact rate of
the tuning on the class.
-/

@[expose] public section

namespace HeavyBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Quadratics -/

/-- The quadratic `(μ/2) ‖x‖²` is `μ`-strongly convex and `L`-smooth for `0 ≤ μ ≤ L`. -/
theorem isSmoothStronglyConvex_quadratic {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) :
    IsSmoothStronglyConvex μ L (fun x : E => μ / 2 * ‖x‖ ^ 2) (fun x : E => μ • x) where
  hasGradientAt x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (μ / 2)
    convert h using 1
    ext y
    simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, smul_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, RCLike.conj_to_real, Nat.cast_ofNat]
    ring
  strongConvexOn := by
    rw [strongConvexOn_iff_convex]
    simpa using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := E))
  lipschitz x y := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_right hμL (norm_nonneg _)

omit [CompleteSpace E] in
/-- On the quadratic `(μ/2) ‖x‖²`, a root `r` of `z² - (1 + β - γ μ) z + β` gives the heavy-ball
sequence `x t = rᵗ v`. -/
theorem isHeavyBall_geometric {γ β μ r : ℝ} (hr : r ^ 2 - (1 + β - γ * μ) * r + β = 0) (v : E) :
    IsHeavyBall γ β (fun x : E => μ • x) (fun t => r ^ t • v) := by
  intro t
  have e : r ^ (t + 2) = r ^ (t + 1) - γ * (μ * r ^ (t + 1)) + β * (r ^ (t + 1) - r ^ t) := by
    have : r ^ (t + 2) = r ^ t * r ^ 2 := by ring
    have h2 : r ^ 2 = (1 + β - γ * μ) * r - β := by linarith
    rw [this, h2]
    ring
  show r ^ (t + 2) • v = r ^ (t + 1) • v - γ • (μ • (r ^ (t + 1) • v)) +
    β • (r ^ (t + 1) • v - r ^ t • v)
  rw [e]
  module

/-- The rate `r` is attained on the quadratic, from a non-zero starting point. -/
theorem exists_geometric [Nontrivial E] {γ β μ L r : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hr0 : 0 < r)
    (hr : r ^ 2 - (1 + β - γ * μ) * r + β = 0) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex μ L f g ∧ g 0 = 0 ∧
      IsHeavyBall γ β g x ∧ x 1 ≠ 0 ∧ ∀ t, ‖x (t + 1) - 0‖ = r ^ t * ‖x 1 - 0‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x => μ / 2 * ‖x‖ ^ 2, fun x => μ • x, fun t => r ^ t • v,
    isSmoothStronglyConvex_quadratic hμ hμL, smul_zero μ, isHeavyBall_geometric hr v, ?_, ?_⟩
  · simpa using ⟨hr0.ne', hv⟩
  · intro t
    simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hr0, pow_one]
    ring

/-! ### The four rates -/

/-- **Heavy-ball at `κ = 100`**: rate `1 - 5.032/κ`, on every `L`-smooth `L/100`-strongly
convex function. -/
theorem heavyBall_rate_100 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 100) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (4958407 / 3125000 / L) (203195907 / 312500000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 21 * (11871 / 12500) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  have e : cert100.q * L = L / 100 := by
    simp only [cert100]
    ring
  rw [← e] at hf
  exact cert100_valid.rate hL hf hxs hx t

/-- The rate at `κ = 100` is attained on a quadratic of the class. -/
theorem heavyBall_rate_100_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex (L / 100) L f g ∧ g 0 = 0 ∧
      IsHeavyBall (4958407 / 3125000 / L) (203195907 / 312500000) g x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (11871 / 12500) ^ t * ‖x 1 - 0‖ := by
  refine exists_geometric (by positivity) (by linarith [div_le_self hL.le (by norm_num : (1 : ℝ) ≤ 100)])
    (by norm_num) ?_
  field_simp
  norm_num

/-- **Heavy-ball at `κ = 400`**: rate `1 - 6.173/κ`, on every `L`-smooth `L/400`-strongly
convex function. -/
theorem heavyBall_rate_400 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 400) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (133279034566039 / 123070937500000 / L) (101480295257 / 125000000000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 40 * (393827 / 400000) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  have e : cert400.q * L = L / 400 := by
    simp only [cert400]
    ring
  rw [← e] at hf
  exact cert400_valid.rate hL hf hxs hx t

/-- The rate at `κ = 400` is attained on a quadratic of the class. -/
theorem heavyBall_rate_400_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex (L / 400) L f g ∧ g 0 = 0 ∧
      IsHeavyBall (133279034566039 / 123070937500000 / L) (101480295257 / 125000000000) g x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (393827 / 400000) ^ t * ‖x 1 - 0‖ := by
  refine exists_geometric (by positivity) (by linarith [div_le_self hL.le (by norm_num : (1 : ℝ) ≤ 400)])
    (by norm_num) ?_
  field_simp
  norm_num

/-- **Heavy-ball at `κ = 1000`**: rate `1 - 6.734/κ`, on every `L`-smooth `L/1000`-strongly
convex function. -/
theorem heavyBall_rate_1000 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 1000) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (387381978567129 / 496633000000000 / L) (878213437313 / 1000000000000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 64 * (496633 / 500000) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  have e : cert1000.q * L = L / 1000 := by
    simp only [cert1000]
    ring
  rw [← e] at hf
  exact cert1000_valid.rate hL hf hxs hx t

/-- The rate at `κ = 1000` is attained on a quadratic of the class. -/
theorem heavyBall_rate_1000_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex (L / 1000) L f g ∧ g 0 = 0 ∧
      IsHeavyBall (387381978567129 / 496633000000000 / L) (878213437313 / 1000000000000) g x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (496633 / 500000) ^ t * ‖x 1 - 0‖ := by
  refine exists_geometric (by positivity) (by linarith [div_le_self hL.le (by norm_num : (1 : ℝ) ≤ 1000)])
    (by norm_num) ?_
  field_simp
  norm_num

/-- **Heavy-ball at `κ = 10000`**: rate `1 - 7.548/κ`, on every `L`-smooth `L/10000`-strongly
convex function. -/
theorem heavyBall_rate_10000 {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex (L / 10000) L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (74017896690099 / 249811300000000 / L) (960020029523 / 1000000000000) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 241 * (2498113 / 2500000) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  have e : cert10000.q * L = L / 10000 := by
    simp only [cert10000]
    ring
  rw [← e] at hf
  exact cert10000_valid.rate hL hf hxs hx t

/-- The rate at `κ = 10000` is attained on a quadratic of the class. -/
theorem heavyBall_rate_10000_sharp [Nontrivial E] {L : ℝ} (hL : 0 < L) :
    ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E), IsSmoothStronglyConvex (L / 10000) L f g ∧ g 0 = 0 ∧
      IsHeavyBall (74017896690099 / 249811300000000 / L) (960020029523 / 1000000000000) g x ∧ x 1 ≠ 0 ∧
      ∀ t, ‖x (t + 1) - 0‖ = (2498113 / 2500000) ^ t * ‖x 1 - 0‖ := by
  refine exists_geometric (by positivity) (by linarith [div_le_self hL.le (by norm_num : (1 : ℝ) ≤ 10000)])
    (by norm_num) ?_
  field_simp
  norm_num

end HeavyBall

end
