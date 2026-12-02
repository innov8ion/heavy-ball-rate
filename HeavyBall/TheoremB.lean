module

public import HeavyBall.CertB
public import HeavyBall.Main

/-!
# The rate of heavy-ball for every condition number `κ ≥ 400`

Theorem B of Hernanz (arXiv:2611.12310). Let `κ = L/μ ≥ 400`, `s = κ^(-1/2)` and `C = 8 - 64 s`.
With the tuning of the paper's (4),

`r = 1 - C s²`, `β = r (r - 4 s)`, `γ = C s (4 + C s) / L`,

the heavy-ball method converges at the rate `r = 1 - (8 - 64/√κ)/κ` on every `L`-smooth
`μ`-strongly convex function, in every real Hilbert space and from every pair of initial points
(`heavyBall_rate_of_le`):

`‖x (t + 1) - x⋆‖ ≤ κ rᵗ (‖x 1 - x⋆‖ + ‖x 0 - x⋆‖)`.

The rate is attained on the quadratic `(μ/2) ‖x‖²`, which belongs to the class: by a geometric
sequence (`heavyBall_rate_of_le_sharp`), and also from rest, `x 1 = x 0`
(`heavyBall_rate_of_le_sharp_rest`). So `r` is the exact rate of this tuning on the class, for
arbitrary starts and for starts from rest. It is smaller than `(κ - 1)/(κ + 1)`, the best rate of
gradient descent (`rate_lt_gradientDescent`).

The proof is the Lyapunov argument of `HeavyBall.Certificate`, with the certificate of
`HeavyBall.CertB`, whose entries are rational functions of `s`.
-/

@[expose] public section

namespace HeavyBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Theorem B with `s` as the parameter: `0 < s ≤ 1/20` and `μ = s² L`. -/
theorem heavyBall_rate_of_sq {s L : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 20) (hL : 0 < L)
    {f : E → ℝ} {g : E → E} (hf : IsSmoothStronglyConvex (s ^ 2 * L) L f g) {xs : E}
    (hxs : g xs = 0) {x : ℕ → E}
    (hx : IsHeavyBall (TheoremB.step s / L) (TheoremB.momentum s) g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ 1 / s ^ 2 * TheoremB.rate s ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) :=
  (TheoremB.cert_valid hs0 hs1).rate hL hf hxs hx t

/-- What `s = √(μ/L)` and `κ ≥ 400` give. -/
theorem sqrt_facts {μ L s : ℝ} (hμ : 0 < μ) (hκ : 400 * μ ≤ L) (hs : s = √(μ / L)) :
    0 < L ∧ 0 < s ∧ s ≤ 1 / 20 ∧ μ = s ^ 2 * L := by
  have hL : 0 < L := by linarith
  have hq : 0 < μ / L := div_pos hμ hL
  have hsq : s ^ 2 = μ / L := by rw [hs, Real.sq_sqrt hq.le]
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.2 hq
  have hle : s ^ 2 ≤ 1 / 400 := by
    rw [hsq, div_le_div_iff₀ hL (by norm_num)]
    linarith
  refine ⟨hL, hs0, ?_, ?_⟩
  · by_contra h
    have h' : 1 / 20 < s := not_le.1 h
    nlinarith
  · rw [hsq]
    field_simp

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
  obtain ⟨hL, hs0, hs1, hμs⟩ := sqrt_facts hμ hκ hs
  rw [hμs] at hf
  have h := heavyBall_rate_of_sq hs0 hs1 hL hf hxs hx t
  have e : L / μ = 1 / s ^ 2 := by
    rw [hμs]
    field_simp
  rw [e]
  exact h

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
  obtain ⟨hL, hs0, hs1, hμs⟩ := sqrt_facts hμ hκ hs
  have hr0 : 0 < 1 - (8 - 64 * s) * s ^ 2 := by
    have h3 : 0 ≤ s ^ 3 := by positivity
    nlinarith
  refine exists_geometric hμ.le (by linarith) hr0 ?_
  rw [hμs]
  field_simp
  ring

/-! ### Starting from rest -/

omit [CompleteSpace E] in
/-- On the quadratic `(μ/2) ‖x‖²`, two roots `r₁`, `r₂` of `z² - (1 + β - γ μ) z + β` give the
heavy-ball sequences `x t = (a r₁ᵗ + b r₂ᵗ) v`. -/
theorem isHeavyBall_two_roots {γ β μ r₁ r₂ : ℝ} (h₁ : r₁ ^ 2 - (1 + β - γ * μ) * r₁ + β = 0)
    (h₂ : r₂ ^ 2 - (1 + β - γ * μ) * r₂ + β = 0) (a b : ℝ) (v : E) :
    IsHeavyBall γ β (fun x : E => μ • x) (fun t => (a * r₁ ^ t + b * r₂ ^ t) • v) := by
  intro t
  have e₁ : r₁ ^ (t + 2) = r₁ ^ (t + 1) - γ * (μ * r₁ ^ (t + 1)) + β * (r₁ ^ (t + 1) - r₁ ^ t) := by
    have : r₁ ^ (t + 2) = r₁ ^ t * r₁ ^ 2 := by ring
    have h2 : r₁ ^ 2 = (1 + β - γ * μ) * r₁ - β := by linarith
    rw [this, h2]
    ring
  have e₂ : r₂ ^ (t + 2) = r₂ ^ (t + 1) - γ * (μ * r₂ ^ (t + 1)) + β * (r₂ ^ (t + 1) - r₂ ^ t) := by
    have : r₂ ^ (t + 2) = r₂ ^ t * r₂ ^ 2 := by ring
    have h2 : r₂ ^ 2 = (1 + β - γ * μ) * r₂ - β := by linarith
    rw [this, h2]
    ring
  show (a * r₁ ^ (t + 2) + b * r₂ ^ (t + 2)) • v = (a * r₁ ^ (t + 1) + b * r₂ ^ (t + 1)) • v -
    γ • (μ • ((a * r₁ ^ (t + 1) + b * r₂ ^ (t + 1)) • v)) +
    β • ((a * r₁ ^ (t + 1) + b * r₂ ^ (t + 1)) • v - (a * r₁ ^ t + b * r₂ ^ t) • v)
  rw [e₁, e₂]
  module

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
  obtain ⟨hL, hs0, hs1, hμs⟩ := sqrt_facts hμ hκ hs
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - (8 - 64 * s) * s ^ 2 := ⟨_, rfl⟩
  have h3 : 0 ≤ s ^ 3 := by positivity
  have hs2 : s ^ 2 ≤ 1 / 400 := by nlinarith
  have hr1 : r ≤ 1 := by
    have : 0 ≤ (8 - 64 * s) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
    rw [hr]
    linarith
  -- the second root `r - 4 s` is positive and below `r`
  have hr2 : 0 < r - 4 * s := by
    rw [hr]
    nlinarith
  have hr0 : 0 < r := by linarith
  -- `x t = (a rᵗ + b (r - 4 s)ᵗ) v` with `a + b = 1` and `a r + b (r - 4 s) = 1`
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (r - 1) / (4 * s) := ⟨_, rfl⟩
  have hb0 : b ≤ 0 := by
    rw [hb]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hab : (1 - b) * r + b * (r - 4 * s) = 1 := by
    rw [hb]
    field_simp
    ring
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hroot₁ : r ^ 2 - (1 + r * (r - 4 * s) -
      (8 - 64 * s) * s * (4 + (8 - 64 * s) * s) / L * μ) * r + r * (r - 4 * s) = 0 := by
    rw [hμs, hr]
    field_simp
    ring
  have hroot₂ : (r - 4 * s) ^ 2 - (1 + r * (r - 4 * s) -
      (8 - 64 * s) * s * (4 + (8 - 64 * s) * s) / L * μ) * (r - 4 * s) + r * (r - 4 * s) = 0 := by
    rw [hμs, hr]
    field_simp
    ring
  refine ⟨fun t => ((1 - b) * r ^ t + b * (r - 4 * s) ^ t) • v,
    isSmoothStronglyConvex_quadratic hμ.le le_rfl (by linarith), ?_, ?_, ?_, ?_⟩
  · rw [← hr]
    exact isHeavyBall_two_roots hroot₁ hroot₂ (1 - b) b v
  · show ((1 - b) * r ^ 1 + b * (r - 4 * s) ^ 1) • v = ((1 - b) * r ^ 0 + b * (r - 4 * s) ^ 0) • v
    rw [pow_one, pow_one, hab]
    simp
  · show ((1 - b) * r ^ 0 + b * (r - 4 * s) ^ 0) • v ≠ 0
    simpa using hv
  · intro t
    rw [← hr]
    show r ^ t * ‖((1 - b) * r ^ 0 + b * (r - 4 * s) ^ 0) • v - 0‖ ≤
      ‖((1 - b) * r ^ t + b * (r - 4 * s) ^ t) • v - 0‖
    have hpow : (r - 4 * s) ^ t ≤ r ^ t := pow_le_pow_left₀ hr2.le (by linarith) t
    have hrt : 0 ≤ r ^ t := pow_nonneg hr0.le t
    -- `(1 - b) rᵗ + b (r - 4 s)ᵗ ≥ rᵗ`, since `b ≤ 0`
    have hge : r ^ t ≤ (1 - b) * r ^ t + b * (r - 4 * s) ^ t := by nlinarith
    simp only [sub_zero, norm_smul, Real.norm_eq_abs, pow_zero, mul_one]
    have e1 : (1 - b + b : ℝ) = 1 := by ring
    rw [e1, abs_one, one_mul, abs_of_nonneg (hrt.trans hge)]
    exact mul_le_mul_of_nonneg_right hge (norm_nonneg v)

/-! ### Comparison with gradient descent -/

/-- For `κ ≥ 400` the rate of Theorem B is smaller than `(L - μ)/(L + μ) = (κ - 1)/(κ + 1)`, the
best rate of gradient descent on the class (`gradientDescent_rate`,
`gradientDescent_rate_sharp`). -/
theorem rate_lt_gradientDescent {μ L s : ℝ} (hμ : 0 < μ) (hκ : 400 * μ ≤ L)
    (hs : s = √(μ / L)) : 1 - (8 - 64 * s) * s ^ 2 < (L - μ) / (L + μ) := by
  obtain ⟨hL, hs0, hs1, hμs⟩ := sqrt_facts hμ hκ hs
  have h3 : 0 ≤ s ^ 3 := by positivity
  have hs2 : 0 < s ^ 2 := by positivity
  rw [hμs, lt_div_iff₀ (by positivity)]
  have e : (1 - (8 - 64 * s) * s ^ 2) * (L + s ^ 2 * L) - (L - s ^ 2 * L) =
      -(L * s ^ 2 * ((8 - 64 * s) * (1 + s ^ 2) - 2)) := by ring
  have hpos : 0 < L * s ^ 2 * ((8 - 64 * s) * (1 + s ^ 2) - 2) := by
    refine mul_pos (mul_pos hL hs2) ?_
    nlinarith
  linarith

end HeavyBall

end
