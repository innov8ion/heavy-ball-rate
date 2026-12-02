module

public import HeavyBall.Smooth

/-!
# The exact rate of gradient descent

On `L`-smooth `μ`-strongly convex functions, gradient descent with the step size `2/(L + μ)`
contracts the distance to the minimiser by `(L - μ)/(L + μ) = (κ - 1)/(κ + 1)` at every step
(`gradientDescent_rate`), and no step size does better: for every `γ` there is a quadratic of the
class on which the distance decays no faster than that (`gradientDescent_rate_sharp`). This is the
classical result (Nesterov, *Lectures on Convex Optimization*, Theorem 2.1.15) against which the
heavy-ball rates are compared: the constant of gradient descent is `2κ/(κ + 1) < 2`.
-/

@[expose] public section

namespace HeavyBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The quadratic `(c/2) ‖x‖²` is `μ`-strongly convex and `L`-smooth for `μ ≤ c ≤ L`, `0 ≤ c`. -/
theorem isSmoothStronglyConvex_quadratic {c μ L : ℝ} (hc : 0 ≤ c) (hμ : μ ≤ c) (hL : c ≤ L) :
    IsSmoothStronglyConvex μ L (fun x : E => c / 2 * ‖x‖ ^ 2) (fun x : E => c • x) where
  hasGradientAt x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (c / 2)
    convert h using 1
    ext y
    simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, smul_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, RCLike.conj_to_real, Nat.cast_ofNat]
    ring
  strongConvexOn := by
    refine StrongConvexOn.mono hμ ?_
    rw [strongConvexOn_iff_convex]
    simpa using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := E))
  lipschitz x y := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- **Strong convexity and smoothness together**: for the gradient `g` of a function of the class,
`(L + μ) ⟪g x - g y, x - y⟫ ≥ ‖g x - g y‖² + μ L ‖x - y‖²`, here at a point `xs` with `g xs = 0`. -/
theorem inner_gradient_ge {μ L : ℝ} (hμL : μ < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) {xs : E} (hxs : g xs = 0) (z : E) :
    ‖g z‖ ^ 2 + μ * L * ‖z - xs‖ ^ 2 ≤ (L + μ) * ⟪g z, z - xs⟫ := by
  have hℓ : 0 < L - μ := by linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : E → ℝ, ∀ a, φ a = f a - μ / 2 * ‖a - xs‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : E → E, ∀ a, p a = g a - μ • (a - xs) := ⟨_, fun _ => rfl⟩
  have hnorm : ∀ a b : E, ‖b - xs‖ ^ 2 = ‖a - xs‖ ^ 2 + 2 * ⟪a - xs, b - a⟫ + ‖b - a‖ ^ 2 := by
    intro a b
    rw [← norm_add_sq_real]
    congr 2
    abel
  have hlow : ∀ a b, φ a + ⟪p a, b - a⟫ ≤ φ b := by
    intro a b
    have h := strong_first_order hf.hasGradientAt hf.strongConvexOn a b
    rw [hφ, hφ, hp, inner_sub_left, real_inner_smul_left, hnorm a b]
    linarith
  have hup : ∀ a b, φ b ≤ φ a + ⟪p a, b - a⟫ + (L - μ) / 2 * ‖b - a‖ ^ 2 := by
    intro a b
    have h := descent hf.hasGradientAt hf.lipschitz a b
    rw [hφ, hφ, hp, inner_sub_left, real_inner_smul_left, hnorm a b]
    linarith
  have hco := lower_of_upper hℓ hlow hup
  have hp0 : p xs = 0 := by simp [hp, hxs]
  have h1 := hco z xs
  have h2 := hco xs z
  rw [hp0, zero_sub, norm_neg] at h1
  rw [hp0, inner_zero_left, sub_zero, add_zero] at h2
  have e1 : ⟪p z, xs - z⟫ = -⟪p z, z - xs⟫ := by rw [← inner_neg_right, neg_sub]
  rw [e1] at h1
  -- `⟪p z, z - xs⟫ ≥ ‖p z‖² / (L - μ)`
  have h3 : 2 * (1 / (2 * (L - μ)) * ‖p z‖ ^ 2) ≤ ⟪p z, z - xs⟫ := by linarith
  have e2 : 2 * (1 / (2 * (L - μ)) * ‖p z‖ ^ 2) = ‖p z‖ ^ 2 / (L - μ) := by
    field_simp
  rw [e2, div_le_iff₀ hℓ] at h3
  have e3 : ⟪p z, z - xs⟫ = ⟪g z, z - xs⟫ - μ * ‖z - xs‖ ^ 2 := by
    rw [hp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have e4 : ‖p z‖ ^ 2 = ‖g z‖ ^ 2 - 2 * (μ * ⟪g z, z - xs⟫) + μ ^ 2 * ‖z - xs‖ ^ 2 := by
    rw [hp, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e3, e4] at h3
  nlinarith

/-- **Gradient descent with the step size `2/(L + μ)` has the rate `(L - μ)/(L + μ)`.** -/
theorem gradientDescent_rate {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) {xs : E} (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsGradientDescent (2 / (L + μ)) g x) (t : ℕ) :
    ‖x t - xs‖ ≤ ((L - μ) / (L + μ)) ^ t * ‖x 0 - xs‖ := by
  have hs : 0 < L + μ := by linarith
  have hρ : 0 ≤ (L - μ) / (L + μ) := div_nonneg (by linarith) hs.le
  have hstep : ∀ n, ‖x (n + 1) - xs‖ ≤ (L - μ) / (L + μ) * ‖x n - xs‖ := by
    intro n
    have key := inner_gradient_ge hμL hf hxs (x n)
    have e : (L + μ) • (x (n + 1) - xs) = (L + μ) • (x n - xs) - (2 : ℝ) • g (x n) := by
      rw [hx n, smul_sub, smul_sub, smul_sub, smul_smul, mul_div_cancel₀ _ hs.ne']
      abel
    have hsq : ‖(L + μ) • (x (n + 1) - xs)‖ ^ 2 ≤ ((L - μ) * ‖x n - xs‖) ^ 2 := by
      rw [e, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_comm (g (x n)) (x n - xs)]
      nlinarith
    have h1 : ‖(L + μ) • (x (n + 1) - xs)‖ ≤ (L - μ) * ‖x n - xs‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
        two_ne_zero).1 hsq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  induction t with
  | zero => simp
  | succ n ih =>
    calc ‖x (n + 1) - xs‖ ≤ (L - μ) / (L + μ) * ‖x n - xs‖ := hstep n
      _ ≤ (L - μ) / (L + μ) * (((L - μ) / (L + μ)) ^ n * ‖x 0 - xs‖) :=
        mul_le_mul_of_nonneg_left ih hρ
      _ = ((L - μ) / (L + μ)) ^ (n + 1) * ‖x 0 - xs‖ := by ring

omit [CompleteSpace E] in
/-- On the quadratic `(c/2) ‖x‖²`, gradient descent is `x t = (1 - γ c)ᵗ v`. -/
theorem isGradientDescent_geometric (γ c : ℝ) (v : E) :
    IsGradientDescent γ (fun x : E => c • x) (fun t => (1 - γ * c) ^ t • v) := by
  intro t
  show (1 - γ * c) ^ (t + 1) • v = (1 - γ * c) ^ t • v - γ • (c • ((1 - γ * c) ^ t • v))
  rw [pow_succ]
  module

/-- **No step size gives gradient descent a better rate than `(L - μ)/(L + μ)`**: for every `γ`
there are a quadratic `(c/2) ‖y‖²` with `μ ≤ c ≤ L`, which belongs to the class, and a sequence of
gradient descent on it, from a non-zero starting point, whose distance to the minimiser `0` decays
no faster. -/
theorem gradientDescent_rate_sharp [Nontrivial E] {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (γ : ℝ) :
    ∃ (c : ℝ) (x : ℕ → E), μ ≤ c ∧ c ≤ L ∧
      IsSmoothStronglyConvex μ L (fun y : E => c / 2 * ‖y‖ ^ 2) (fun y : E => c • y) ∧
      IsGradientDescent γ (fun y : E => c • y) x ∧ x 0 ≠ 0 ∧
      ∀ t, ((L - μ) / (L + μ)) ^ t * ‖x 0 - 0‖ ≤ ‖x t - 0‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hs : 0 < L + μ := by linarith
  have hρ : 0 ≤ (L - μ) / (L + μ) := div_nonneg (by linarith) hs.le
  -- one of the two curvatures `μ`, `L` contracts no faster than `(L - μ)/(L + μ)`
  have hcase : ∃ c, μ ≤ c ∧ c ≤ L ∧ (L - μ) / (L + μ) ≤ |1 - γ * c| := by
    by_cases h : (L - μ) / (L + μ) ≤ |1 - γ * μ|
    · exact ⟨μ, le_rfl, hμL, h⟩
    · refine ⟨L, hμL, le_rfl, ?_⟩
      have h1 := (abs_lt.1 (not_le.1 h)).2
      rw [lt_div_iff₀ hs] at h1
      have h2 : (L - μ) / (L + μ) ≤ γ * L - 1 := by
        rw [div_le_iff₀ hs]
        nlinarith
      exact h2.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  obtain ⟨c, hc1, hc2, hc3⟩ := hcase
  refine ⟨c, fun t => (1 - γ * c) ^ t • v, hc1, hc2,
    isSmoothStronglyConvex_quadratic (by linarith) hc1 hc2,
    isGradientDescent_geometric γ c v, by simpa using hv, ?_⟩
  intro t
  simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_pow, pow_zero, abs_one, one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hc3 t) (norm_nonneg v)

end HeavyBall

end
