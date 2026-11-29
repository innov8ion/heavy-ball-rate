module

public import HeavyBall.Defs

/-!
# Three inequalities for smooth strongly convex functions

For `f` with gradient `g`:

* `strong_first_order`: if `f` is `m`-strongly convex,
  `f x + ⟪g x, y - x⟫ + m/2 ‖y - x‖² ≤ f y`;
* `descent`: if `g` is `L`-Lipschitz, `f y ≤ f x + ⟪g x, y - x⟫ + L/2 ‖y - x‖²`;
* `lower_of_upper`: a function `φ` with a first-order lower bound (convexity) and a quadratic upper
  bound of constant `ℓ` satisfies `φ x + ⟪p x, y - x⟫ + 1/(2ℓ) ‖p y - p x‖² ≤ φ y`.

The first two are proved along the segment from `x` to `y`, with one-variable calculus.
-/

@[expose] public section

namespace HeavyBall

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The derivative of `f` along a line. -/
theorem hasDerivAt_line {f : E → ℝ} {g : E → E} (hf : ∀ x, HasGradientAt f (g x) x) (x d : E)
    (t : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • d)) ⟪g (x + t • d), d⟫ t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have h2 := (hf (x + t • d)).hasFDerivAt.comp_hasDerivAt t h1
  simpa [toDual_apply_apply, Function.comp_def] using h2

/-- **First-order condition for strong convexity.** -/
theorem strong_first_order {f : E → ℝ} {g : E → E} {m : ℝ} (hf : ∀ x, HasGradientAt f (g x) x)
    (hc : StrongConvexOn Set.univ m f) (x y : E) :
    f x + ⟪g x, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hconv := strongConvexOn_iff_convex.1 hc
  -- the convex function `s ↦ f (x + s d) - m/2 ‖x + s d‖²` of one variable
  set d := y - x with hd
  have hk : ConvexOn ℝ Set.univ (fun s : ℝ => f (x + s • d) - m / 2 * ‖x + s • d‖ ^ 2) := by
    have := hconv.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
    simp only [Set.preimage_univ] at this
    convert this using 2 with s
    simp only [Function.comp_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [add_comm (s • (y - x)) x]
  have hder : HasDerivAt (fun s : ℝ => f (x + s • d) - m / 2 * ‖x + s • d‖ ^ 2)
      (⟪g x, d⟫ - m * ⟪x, d⟫) 0 := by
    have h1 := hasDerivAt_line hf x d 0
    simp only [zero_smul, add_zero] at h1
    have h2 : HasDerivAt (fun s : ℝ => m / 2 * ‖x + s • d‖ ^ 2) (m * ⟪x, d⟫) 0 := by
      have e : (fun s : ℝ => m / 2 * ‖x + s • d‖ ^ 2) =
          fun s : ℝ => m / 2 * (‖x‖ ^ 2 + 2 * (s * ⟪x, d⟫) + s ^ 2 * ‖d‖ ^ 2) := by
        funext s
        rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [e]
      have h3 : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 + 2 * (s * ⟪x, d⟫) + s ^ 2 * ‖d‖ ^ 2)
          (2 * ⟪x, d⟫ + 2 * 0 * ‖d‖ ^ 2) 0 := by
        have a1 : HasDerivAt (fun s : ℝ => 2 * (s * ⟪x, d⟫)) (2 * ⟪x, d⟫) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪x, d⟫).const_mul 2
        have a2 : HasDerivAt (fun s : ℝ => s ^ 2 * ‖d‖ ^ 2) (2 * 0 * ‖d‖ ^ 2) 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖d‖ ^ 2))
        simpa using (a1.const_add (‖x‖ ^ 2)).fun_add a2
      have h4 := h3.const_mul (m / 2)
      convert h4 using 1
      ring
    exact h1.sub h2
  have hslope := hk.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos hder
  simp only [slope, sub_zero, inv_one, vsub_eq_sub, one_smul, zero_smul, add_zero, smul_eq_mul,
    one_mul] at hslope
  have hy : x + d = y := by rw [hd]; abel
  rw [hy] at hslope
  have hn : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, d⟫ + ‖d‖ ^ 2 := by
    rw [← hy, norm_add_sq_real]
  rw [hn] at hslope
  linarith

/-- **The descent lemma.** -/
theorem descent {f : E → ℝ} {g : E → E} {L : ℝ} (hf : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x with hd
  -- `h s = f (x + s d) - s ⟪g x, d⟫ - L/2 s² ‖d‖²` is antitone on `[0, 1]`
  have hder : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => f (x + s • d) - s * ⟪g x, d⟫ - L / 2 * s ^ 2 * ‖d‖ ^ 2)
      (⟪g (x + s • d), d⟫ - ⟪g x, d⟫ - L * s * ‖d‖ ^ 2) s := by
    intro s
    have h1 := hasDerivAt_line hf x d s
    have h2 : HasDerivAt (fun s : ℝ => s * ⟪g x, d⟫) ⟪g x, d⟫ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪g x, d⟫
    have h3 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖d‖ ^ 2) (L * s * ‖d‖ ^ 2) s := by
      have := ((hasDerivAt_pow 2 s).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      convert this using 1
      ring
    exact (h1.sub h2).sub h3
  have hanti : AntitoneOn
      (fun s : ℝ => f (x + s • d) - s * ⟪g x, d⟫ - L / 2 * s ^ 2 * ‖d‖ ^ 2) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => (hder s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hder s).deriv]
    have h1 : ⟪g (x + s • d), d⟫ - ⟪g x, d⟫ = ⟪g (x + s • d) - g x, d⟫ := by
      rw [inner_sub_left]
    have h2 : ⟪g (x + s • d) - g x, d⟫ ≤ ‖g (x + s • d) - g x‖ * ‖d‖ := real_inner_le_norm _ _
    have h3 : ‖g (x + s • d) - g x‖ ≤ L * (s * ‖d‖) := by
      have := hL (x + s • d) x
      rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at this
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg d)
    nlinarith
  have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, one_pow, mul_one, sub_zero] at h01
  have hy : x + d = y := by rw [hd]; abel
  rw [hy] at h01
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    sub_zero] at h01
  linarith

omit [CompleteSpace E] in
/-- **From an upper quadratic bound to a lower one.** If `φ` lies above its tangent planes, with
slopes `p`, and below the tangent planes plus `ℓ/2 ‖·‖²`, then it lies above its tangent planes
plus `1/(2ℓ) ‖p y - p x‖²`. -/
theorem lower_of_upper {φ : E → ℝ} {p : E → E} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlow : ∀ x y, φ x + ⟪p x, y - x⟫ ≤ φ y)
    (hup : ∀ x y, φ y ≤ φ x + ⟪p x, y - x⟫ + ℓ / 2 * ‖y - x‖ ^ 2) (x y : E) :
    φ x + ⟪p x, y - x⟫ + 1 / (2 * ℓ) * ‖p y - p x‖ ^ 2 ≤ φ y := by
  have h1 := hlow x (y - (1 / ℓ) • (p y - p x))
  have h2 := hup y (y - (1 / ℓ) • (p y - p x))
  have e1 : y - (1 / ℓ) • (p y - p x) - x = (y - x) - (1 / ℓ) • (p y - p x) := by abel
  have e2 : y - (1 / ℓ) • (p y - p x) - y = -((1 / ℓ) • (p y - p x)) := by abel
  rw [e1, inner_sub_right, real_inner_smul_right] at h1
  rw [e2, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h2
  have e3 : ⟪p y, p y - p x⟫ - ⟪p x, p y - p x⟫ = ‖p y - p x‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have e4 : ℓ / 2 * ((1 / ℓ) ^ 2 * ‖p y - p x‖ ^ 2) = 1 / (2 * ℓ) * ‖p y - p x‖ ^ 2 := by
    field_simp
  have e5 : 1 / ℓ * ‖p y - p x‖ ^ 2 = 2 * (1 / (2 * ℓ) * ‖p y - p x‖ ^ 2) := by
    field_simp
  rw [e4] at h2
  have e6 : 1 / ℓ * ⟪p y, p y - p x⟫ - 1 / ℓ * ⟪p x, p y - p x⟫ =
      2 * (1 / (2 * ℓ) * ‖p y - p x‖ ^ 2) := by
    rw [← mul_sub, e3, e5]
  linarith

end HeavyBall

end
