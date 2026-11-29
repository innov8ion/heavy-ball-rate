module

public import HeavyBall.Smooth

/-!
# From a Lyapunov certificate to a rate for heavy-ball

Following Hernanz (arXiv:2611.12310, Section 6), take a `q`-strongly convex function with a
`1`-Lipschitz gradient and minimiser `x⋆`, and write `φ = f - (q/2) ‖· - x⋆‖²`, `p = ∇φ`,
`u_t = x_t - x⋆`. The heavy-ball method reads `u_{t+1} = (1 + β - h q) u_t - β u_{t-1} - h p_t`.
With a symmetric `3 × 3` matrix `P`, the Lyapunov function is
`V_t = ξ_tᵀ (P ⊗ I) ξ_t + φ(x_{t-1}) - φ(x⋆)`, `ξ_t = (u_t, u_{t-1}, p_{t-1})`.

A `Cert` holds the numbers `q, h, β, r`, the entries of `P`, and two decompositions into squares.
`Cert.Valid` says that, as identities between quadratic forms in the Gram matrix of four vectors:

* `r² V_t - V_{t+1} - r² I¹_t - (1 - r²) I²_t` is a non-negative combination of three squares,
  where `I¹_t` and `I²_t` are the two inequalities for `φ` that the proof uses;
* `ξᵀ (P ⊗ I) ξ + ‖p‖²/(2(1-q))` is a non-negative combination of squares with the term `e₃ ‖u‖²`.

`Cert.rate` then gives `‖x_t - x⋆‖ ≤ M rᵗ (‖x_0 - x⋆‖ + ‖x_{-1} - x⋆‖)` for every function of the
class with `L = 1` rescaled to any `L > 0`, in every real Hilbert space.
-/

@[expose] public section

namespace HeavyBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The coefficients of a combination of four vectors `u, w, s, p`. -/
abbrev C4 : Type := ℝ × ℝ × ℝ × ℝ

/-- The inner products of four vectors `u, w, s, p`. -/
structure Gram where
  /-- `⟪u, u⟫`, and so on. -/
  uu : ℝ
  uw : ℝ
  us : ℝ
  up : ℝ
  ww : ℝ
  ws : ℝ
  wp : ℝ
  ss : ℝ
  sp : ℝ
  pp : ℝ

/-- The inner product of two combinations, from the Gram data. -/
def Gram.ip (G : Gram) (a b : C4) : ℝ :=
  a.1 * b.1 * G.uu + a.2.1 * b.2.1 * G.ww + a.2.2.1 * b.2.2.1 * G.ss + a.2.2.2 * b.2.2.2 * G.pp +
    (a.1 * b.2.1 + a.2.1 * b.1) * G.uw + (a.1 * b.2.2.1 + a.2.2.1 * b.1) * G.us +
    (a.1 * b.2.2.2 + a.2.2.2 * b.1) * G.up + (a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1) * G.ws +
    (a.2.1 * b.2.2.2 + a.2.2.2 * b.2.1) * G.wp + (a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.2.1) * G.sp

/-- The Gram data of four vectors. -/
noncomputable def gramOf (u w s p : E) : Gram :=
  ⟨⟪u, u⟫, ⟪u, w⟫, ⟪u, s⟫, ⟪u, p⟫, ⟪w, w⟫, ⟪w, s⟫, ⟪w, p⟫, ⟪s, s⟫, ⟪s, p⟫, ⟪p, p⟫⟩

/-- A combination of four vectors. -/
def comb (u w s p : E) (a : C4) : E := a.1 • u + a.2.1 • w + a.2.2.1 • s + a.2.2.2 • p

theorem ip_gramOf (u w s p : E) (a b : C4) :
    (gramOf u w s p).ip a b = ⟪comb u w s p a, comb u w s p b⟫ := by
  simp only [Gram.ip, gramOf, comb, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u w, real_inner_comm u s, real_inner_comm u p,
    real_inner_comm w s, real_inner_comm w p, real_inner_comm s p]
  ring

theorem ip_self_nonneg (u w s p : E) (a : C4) : 0 ≤ (gramOf u w s p).ip a a := by
  rw [ip_gramOf]
  exact real_inner_self_nonneg

/-- The data of a certificate. -/
structure Cert where
  /-- `q = μ/L = 1/κ`. -/
  q : ℝ
  /-- `h = γ L`. -/
  h : ℝ
  /-- The momentum. -/
  β : ℝ
  /-- The rate. -/
  r : ℝ
  /-- The entries of the Lyapunov matrix `P`. -/
  P11 : ℝ
  P12 : ℝ
  P13 : ℝ
  P22 : ℝ
  P23 : ℝ
  P33 : ℝ
  /-- The weights and the combinations of the three squares of the dissipation. -/
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  l1 : C4
  l2 : C4
  l3 : C4
  /-- The weights and the combinations of the squares of the lower bound for `V`. -/
  g1 : ℝ
  g2 : ℝ
  e3 : ℝ
  m1 : C4
  m2 : C4
  /-- A bound for the initial value of `V`. -/
  K : ℝ
  /-- The constant of the rate. -/
  M : ℝ

/-- The quadratic form of `P` at three combinations. -/
def Cert.formP (c : Cert) (G : Gram) (a b s : C4) : ℝ :=
  c.P11 * G.ip a a + 2 * c.P12 * G.ip a b + 2 * c.P13 * G.ip a s + c.P22 * G.ip b b +
    2 * c.P23 * G.ip b s + c.P33 * G.ip s s

/-- `r² V_t - V_{t+1} - r² I¹_t - (1 - r²) I²_t` as a quadratic form in the Gram data of
`(u_t, u_{t-1}, p_{t-1}, p_t)`; the values of `φ` cancel. -/
noncomputable def Cert.diss (c : Cert) (G : Gram) : ℝ :=
  c.r ^ 2 * c.formP G (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) -
    c.formP G (1 + c.β - c.h * c.q, -c.β, 0, -c.h) (1, 0, 0, 0) (0, 0, 0, 1) +
    c.r ^ 2 * G.ip (0, 0, 0, 1) (-1, 1, 0, 0) +
    c.r ^ 2 / (2 * (1 - c.q)) * G.ip (0, 0, 1, -1) (0, 0, 1, -1) -
    (1 - c.r ^ 2) * G.ip (0, 0, 0, 1) (1, 0, 0, 0) +
    (1 - c.r ^ 2) / (2 * (1 - c.q)) * G.ip (0, 0, 0, 1) (0, 0, 0, 1)

/-- The certificate is valid. -/
structure Cert.Valid (c : Cert) : Prop where
  q_pos : 0 < c.q
  q_lt : c.q < 1
  r_pos : 0 < c.r
  r_le : c.r ≤ 1
  d1_nonneg : 0 ≤ c.d1
  d2_nonneg : 0 ≤ c.d2
  d3_nonneg : 0 ≤ c.d3
  g1_nonneg : 0 ≤ c.g1
  g2_nonneg : 0 ≤ c.g2
  e3_pos : 0 < c.e3
  M_nonneg : 0 ≤ c.M
  /-- The dissipation is a non-negative combination of three squares. -/
  diss_eq : ∀ G : Gram, c.diss G = c.d1 * G.ip c.l1 c.l1 + c.d2 * G.ip c.l2 c.l2 +
    c.d3 * G.ip c.l3 c.l3
  /-- `ξᵀPξ + ‖p‖²/(2(1-q))` is a non-negative combination of squares, with the term `e₃ ‖u‖²`. -/
  lower_eq : ∀ G : Gram, c.formP G (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) +
    1 / (2 * (1 - c.q)) * G.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * G.ip c.m1 c.m1 + c.g2 * G.ip c.m2 c.m2 + c.e3 * G.ip (1, 0, 0, 0) (1, 0, 0, 0)
  /-- `K` bounds the initial value of `V`. -/
  K1 : |c.P11| ≤ c.K
  K2 : |c.P12| + |c.P13| * (1 - c.q) ≤ c.K
  K3 : |c.P22| + 2 * |c.P23| * (1 - c.q) + |c.P33| * (1 - c.q) ^ 2 + (1 - c.q) / 2 ≤ c.K
  /-- `M² e₃ ≥ K`. -/
  KM : c.K ≤ c.e3 * c.M ^ 2

/-- The Gram data with the entry `uu` equal to 1 and the others 0. -/
def Gram.Euu : Gram := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The Gram data with the entry `uw` equal to 1 and the others 0. -/
def Gram.Euw : Gram := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The Gram data with the entry `us` equal to 1 and the others 0. -/
def Gram.Eus : Gram := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩

/-- The Gram data with the entry `up` equal to 1 and the others 0. -/
def Gram.Eup : Gram := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩

/-- The Gram data with the entry `ww` equal to 1 and the others 0. -/
def Gram.Eww : Gram := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩

/-- The Gram data with the entry `ws` equal to 1 and the others 0. -/
def Gram.Ews : Gram := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩

/-- The Gram data with the entry `wp` equal to 1 and the others 0. -/
def Gram.Ewp : Gram := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩

/-- The Gram data with the entry `ss` equal to 1 and the others 0. -/
def Gram.Ess : Gram := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩

/-- The Gram data with the entry `sp` equal to 1 and the others 0. -/
def Gram.Esp : Gram := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩

/-- The Gram data with the entry `pp` equal to 1 and the others 0. -/
def Gram.Epp : Gram := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

/-- Both sides of `Cert.Valid.diss_eq` are linear in the Gram data, so the identity holds once it
holds at the ten Gram data with a single entry. This splits the identity into ten identities
between numbers. -/
theorem Cert.diss_eq_of_units {c : Cert}
    (huu : c.diss Gram.Euu =
      c.d1 * Gram.Euu.ip c.l1 c.l1 + c.d2 * Gram.Euu.ip c.l2 c.l2 + c.d3 * Gram.Euu.ip c.l3 c.l3)
    (huw : c.diss Gram.Euw =
      c.d1 * Gram.Euw.ip c.l1 c.l1 + c.d2 * Gram.Euw.ip c.l2 c.l2 + c.d3 * Gram.Euw.ip c.l3 c.l3)
    (hus : c.diss Gram.Eus =
      c.d1 * Gram.Eus.ip c.l1 c.l1 + c.d2 * Gram.Eus.ip c.l2 c.l2 + c.d3 * Gram.Eus.ip c.l3 c.l3)
    (hup : c.diss Gram.Eup =
      c.d1 * Gram.Eup.ip c.l1 c.l1 + c.d2 * Gram.Eup.ip c.l2 c.l2 + c.d3 * Gram.Eup.ip c.l3 c.l3)
    (hww : c.diss Gram.Eww =
      c.d1 * Gram.Eww.ip c.l1 c.l1 + c.d2 * Gram.Eww.ip c.l2 c.l2 + c.d3 * Gram.Eww.ip c.l3 c.l3)
    (hws : c.diss Gram.Ews =
      c.d1 * Gram.Ews.ip c.l1 c.l1 + c.d2 * Gram.Ews.ip c.l2 c.l2 + c.d3 * Gram.Ews.ip c.l3 c.l3)
    (hwp : c.diss Gram.Ewp =
      c.d1 * Gram.Ewp.ip c.l1 c.l1 + c.d2 * Gram.Ewp.ip c.l2 c.l2 + c.d3 * Gram.Ewp.ip c.l3 c.l3)
    (hss : c.diss Gram.Ess =
      c.d1 * Gram.Ess.ip c.l1 c.l1 + c.d2 * Gram.Ess.ip c.l2 c.l2 + c.d3 * Gram.Ess.ip c.l3 c.l3)
    (hsp : c.diss Gram.Esp =
      c.d1 * Gram.Esp.ip c.l1 c.l1 + c.d2 * Gram.Esp.ip c.l2 c.l2 + c.d3 * Gram.Esp.ip c.l3 c.l3)
    (hpp : c.diss Gram.Epp =
      c.d1 * Gram.Epp.ip c.l1 c.l1 + c.d2 * Gram.Epp.ip c.l2 c.l2 + c.d3 * Gram.Epp.ip c.l3 c.l3)
    (G : Gram) : c.diss G = c.d1 * G.ip c.l1 c.l1 + c.d2 * G.ip c.l2 c.l2 + c.d3 * G.ip c.l3 c.l3 := by
  simp only [Cert.diss, Cert.formP, Gram.ip, Gram.Euu, Gram.Euw, Gram.Eus, Gram.Eup, Gram.Eww, Gram.Ews, Gram.Ewp, Gram.Ess, Gram.Esp, Gram.Epp] at *
  linear_combination G.uu * huu + G.uw * huw + G.us * hus + G.up * hup + G.ww * hww + G.ws * hws + G.wp * hwp + G.ss * hss + G.sp * hsp + G.pp * hpp

/-- The same for `Cert.Valid.lower_eq`. -/
theorem Cert.lower_eq_of_units {c : Cert}
    (huu : c.formP Gram.Euu (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Euu.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Euu.ip c.m1 c.m1 + c.g2 * Gram.Euu.ip c.m2 c.m2 + c.e3 * Gram.Euu.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (huw : c.formP Gram.Euw (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Euw.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Euw.ip c.m1 c.m1 + c.g2 * Gram.Euw.ip c.m2 c.m2 + c.e3 * Gram.Euw.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (hus : c.formP Gram.Eus (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Eus.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Eus.ip c.m1 c.m1 + c.g2 * Gram.Eus.ip c.m2 c.m2 + c.e3 * Gram.Eus.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (hup : c.formP Gram.Eup (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Eup.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Eup.ip c.m1 c.m1 + c.g2 * Gram.Eup.ip c.m2 c.m2 + c.e3 * Gram.Eup.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (hww : c.formP Gram.Eww (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Eww.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Eww.ip c.m1 c.m1 + c.g2 * Gram.Eww.ip c.m2 c.m2 + c.e3 * Gram.Eww.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (hws : c.formP Gram.Ews (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Ews.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Ews.ip c.m1 c.m1 + c.g2 * Gram.Ews.ip c.m2 c.m2 + c.e3 * Gram.Ews.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (hwp : c.formP Gram.Ewp (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Ewp.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Ewp.ip c.m1 c.m1 + c.g2 * Gram.Ewp.ip c.m2 c.m2 + c.e3 * Gram.Ewp.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (hss : c.formP Gram.Ess (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Ess.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Ess.ip c.m1 c.m1 + c.g2 * Gram.Ess.ip c.m2 c.m2 + c.e3 * Gram.Ess.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (hsp : c.formP Gram.Esp (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Esp.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Esp.ip c.m1 c.m1 + c.g2 * Gram.Esp.ip c.m2 c.m2 + c.e3 * Gram.Esp.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (hpp : c.formP Gram.Epp (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * Gram.Epp.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * Gram.Epp.ip c.m1 c.m1 + c.g2 * Gram.Epp.ip c.m2 c.m2 + c.e3 * Gram.Epp.ip (1, 0, 0, 0) (1, 0, 0, 0))
    (G : Gram) : c.formP G (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) + 1 / (2 * (1 - c.q)) * G.ip (0, 0, 1, 0) (0, 0, 1, 0) =
      c.g1 * G.ip c.m1 c.m1 + c.g2 * G.ip c.m2 c.m2 + c.e3 * G.ip (1, 0, 0, 0) (1, 0, 0, 0) := by
  simp only [Cert.formP, Gram.ip, Gram.Euu, Gram.Euw, Gram.Eus, Gram.Eup, Gram.Eww, Gram.Ews, Gram.Ewp, Gram.Ess, Gram.Esp, Gram.Epp] at *
  linear_combination G.uu * huu + G.uw * huw + G.us * hus + G.up * hup + G.ww * hww + G.ws * hws + G.wp * hwp + G.ss * hss + G.sp * hsp + G.pp * hpp

/-- The quadratic form of `P` at three vectors. -/
noncomputable def Cert.formV (c : Cert) (a b s : E) : ℝ :=
  c.P11 * ⟪a, a⟫ + 2 * c.P12 * ⟪a, b⟫ + 2 * c.P13 * ⟪a, s⟫ + c.P22 * ⟪b, b⟫ + 2 * c.P23 * ⟪b, s⟫ +
    c.P33 * ⟪s, s⟫

theorem Cert.formV_comb (c : Cert) (u w s p : E) (a b d : C4) :
    c.formV (comb u w s p a) (comb u w s p b) (comb u w s p d) =
      c.formP (gramOf u w s p) a b d := by
  simp only [Cert.formV, Cert.formP, ip_gramOf]

theorem comb_e1 (u w s p : E) : comb u w s p (1, 0, 0, 0) = u := by simp [comb]

theorem comb_e2 (u w s p : E) : comb u w s p (0, 1, 0, 0) = w := by simp [comb]

theorem comb_e3 (u w s p : E) : comb u w s p (0, 0, 1, 0) = s := by simp [comb]

theorem comb_e4 (u w s p : E) : comb u w s p (0, 0, 0, 1) = p := by simp [comb]

/-- **One step of the Lyapunov argument**, as an inequality between real numbers: if the two
inequalities `I¹` and `I²` hold, then `V` contracts by `r²`. Here `Φw` and `Φu` stand for the values
of `φ - φ(x⋆)` at `x_{t-1}` and `x_t`. -/
theorem Cert.Valid.step {c : Cert} (hc : c.Valid) (u w s p : E) (Φw Φu : ℝ)
    (h1 : 0 ≤ Φw - Φu - ⟪p, w - u⟫ - 1 / (2 * (1 - c.q)) * ⟪s - p, s - p⟫)
    (h2 : 0 ≤ -Φu + ⟪p, u⟫ - 1 / (2 * (1 - c.q)) * ⟪p, p⟫) :
    c.formV ((1 + c.β - c.h * c.q) • u - c.β • w - c.h • p) u p + Φu ≤
      c.r ^ 2 * (c.formV u w s + Φw) := by
  have hn : (1 + c.β - c.h * c.q) • u - c.β • w - c.h • p =
      comb u w s p (1 + c.β - c.h * c.q, -c.β, 0, -c.h) := by
    simp only [comb]
    module
  have e1 := c.formV_comb u w s p (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0)
  have e2 := c.formV_comb u w s p (1 + c.β - c.h * c.q, -c.β, 0, -c.h) (1, 0, 0, 0) (0, 0, 0, 1)
  rw [comb_e1, comb_e2, comb_e3] at e1
  rw [comb_e1, comb_e4, ← hn] at e2
  have e3 : ⟪p, w - u⟫ = (gramOf u w s p).ip (0, 0, 0, 1) (-1, 1, 0, 0) := by
    rw [ip_gramOf, comb_e4]
    congr 1
    simp only [comb]
    module
  have e4 : ⟪s - p, s - p⟫ = (gramOf u w s p).ip (0, 0, 1, -1) (0, 0, 1, -1) := by
    rw [ip_gramOf]
    have : comb u w s p (0, 0, 1, -1) = s - p := by
      simp only [comb]
      module
    rw [this]
  have e5 : ⟪p, u⟫ = (gramOf u w s p).ip (0, 0, 0, 1) (1, 0, 0, 0) := by
    rw [ip_gramOf, comb_e4, comb_e1]
  have e6 : ⟪p, p⟫ = (gramOf u w s p).ip (0, 0, 0, 1) (0, 0, 0, 1) := by
    rw [ip_gramOf, comb_e4]
  have hd := hc.diss_eq (gramOf u w s p)
  have n1 := mul_nonneg hc.d1_nonneg (ip_self_nonneg u w s p c.l1)
  have n2 := mul_nonneg hc.d2_nonneg (ip_self_nonneg u w s p c.l2)
  have n3 := mul_nonneg hc.d3_nonneg (ip_self_nonneg u w s p c.l3)
  have hr2 : 0 ≤ c.r ^ 2 := sq_nonneg _
  have hr1 : 0 ≤ 1 - c.r ^ 2 := by nlinarith [hc.r_pos, hc.r_le]
  rw [e1, e2]
  rw [e3, e4] at h1
  rw [e5, e6] at h2
  have k1 := mul_nonneg hr2 h1
  have k2 := mul_nonneg hr1 h2
  -- `diss = r² V - V⁺ - r² I¹ - (1 - r²) I² ≥ 0`, and `I¹, I² ≥ 0`
  have hd' : c.r ^ 2 * c.formP (gramOf u w s p) (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) -
      c.formP (gramOf u w s p) (1 + c.β - c.h * c.q, -c.β, 0, -c.h) (1, 0, 0, 0) (0, 0, 0, 1) +
      c.r ^ 2 * (gramOf u w s p).ip (0, 0, 0, 1) (-1, 1, 0, 0) +
      c.r ^ 2 * (1 / (2 * (1 - c.q)) * (gramOf u w s p).ip (0, 0, 1, -1) (0, 0, 1, -1)) -
      (1 - c.r ^ 2) * (gramOf u w s p).ip (0, 0, 0, 1) (1, 0, 0, 0) +
      (1 - c.r ^ 2) * (1 / (2 * (1 - c.q)) * (gramOf u w s p).ip (0, 0, 0, 1) (0, 0, 0, 1)) =
      c.d1 * (gramOf u w s p).ip c.l1 c.l1 + c.d2 * (gramOf u w s p).ip c.l2 c.l2 +
        c.d3 * (gramOf u w s p).ip c.l3 c.l3 := by
    rw [← hd]
    simp only [Cert.diss]
    ring
  linarith

/-- `ξᵀPξ ≤ Σ |Pᵢⱼ| ‖ξᵢ‖ ‖ξⱼ‖`. -/
theorem Cert.formV_le (c : Cert) (a b s : E) :
    c.formV a b s ≤ |c.P11| * (‖a‖ * ‖a‖) + 2 * (|c.P12| * (‖a‖ * ‖b‖)) +
      2 * (|c.P13| * (‖a‖ * ‖s‖)) + |c.P22| * (‖b‖ * ‖b‖) + 2 * (|c.P23| * (‖b‖ * ‖s‖)) +
      |c.P33| * (‖s‖ * ‖s‖) := by
  have t : ∀ (P : ℝ) (x y : E), P * ⟪x, y⟫ ≤ |P| * (‖x‖ * ‖y‖) := by
    intro P x y
    calc P * ⟪x, y⟫ ≤ |P * ⟪x, y⟫| := le_abs_self _
      _ = |P| * |⟪x, y⟫| := abs_mul _ _
      _ ≤ |P| * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (abs_nonneg _)
  have h11 := t c.P11 a a
  have h12 := t c.P12 a b
  have h13 := t c.P13 a s
  have h22 := t c.P22 b b
  have h23 := t c.P23 b s
  have h33 := t c.P33 s s
  simp only [Cert.formV]
  linarith

/-- **A valid certificate gives the rate `r`**: for every `L`-smooth `q L`-strongly convex function
on a real Hilbert space, with gradient `g` and minimiser `xs`, the heavy-ball method with step size
`h / L` and momentum `β` satisfies `‖x (t + 1) - xs‖ ≤ M rᵗ (‖x 1 - xs‖ + ‖x 0 - xs‖)`. -/
theorem Cert.Valid.rate [CompleteSpace E] {c : Cert} (hc : c.Valid) {L : ℝ} (hL : 0 < L)
    {f : E → ℝ} {g : E → E} (hf : IsSmoothStronglyConvex (c.q * L) L f g) {xs : E}
    (hxs : g xs = 0) {x : ℕ → E} (hx : IsHeavyBall (c.h / L) c.β g x) (t : ℕ) :
    ‖x (t + 1) - xs‖ ≤ c.M * c.r ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) := by
  have hℓ : 0 < 1 - c.q := by linarith [hc.q_lt]
  -- `φ = f/L - (q/2) ‖· - xs‖²` and its "gradient" `p`
  obtain ⟨φ, hφ⟩ : ∃ φ : E → ℝ, ∀ z, φ z = f z / L - c.q / 2 * ‖z - xs‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : E → E, ∀ z, p z = (1 / L) • g z - c.q • (z - xs) := ⟨_, fun _ => rfl⟩
  have hnorm : ∀ a b : E, ‖b - xs‖ ^ 2 = ‖a - xs‖ ^ 2 + 2 * ⟪a - xs, b - a⟫ + ‖b - a‖ ^ 2 := by
    intro a b
    rw [← norm_add_sq_real]
    congr 2
    abel
  have hlow : ∀ a b, φ a + ⟪p a, b - a⟫ ≤ φ b := by
    intro a b
    have h := strong_first_order hf.hasGradientAt hf.strongConvexOn a b
    have h' := div_le_div_of_nonneg_right h hL.le
    have e : (f a + ⟪g a, b - a⟫ + c.q * L / 2 * ‖b - a‖ ^ 2) / L =
        f a / L + 1 / L * ⟪g a, b - a⟫ + c.q / 2 * ‖b - a‖ ^ 2 := by
      field_simp
    rw [e] at h'
    rw [hφ, hφ, hp, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hnorm a b]
    linarith
  have hup : ∀ a b, φ b ≤ φ a + ⟪p a, b - a⟫ + (1 - c.q) / 2 * ‖b - a‖ ^ 2 := by
    intro a b
    have h := descent hf.hasGradientAt hf.lipschitz a b
    have h' := div_le_div_of_nonneg_right h hL.le
    have e : (f a + ⟪g a, b - a⟫ + L / 2 * ‖b - a‖ ^ 2) / L =
        f a / L + 1 / L * ⟪g a, b - a⟫ + 1 / 2 * ‖b - a‖ ^ 2 := by
      field_simp
    rw [e] at h'
    rw [hφ, hφ, hp, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hnorm a b]
    linarith
  have hco := lower_of_upper hℓ hlow hup
  have hp0 : p xs = 0 := by simp [hp, hxs]
  -- the recurrence for `u = x - xs`
  have hrec : ∀ n, x (n + 2) - xs = (1 + c.β - c.h * c.q) • (x (n + 1) - xs) -
      c.β • (x n - xs) - c.h • p (x (n + 1)) := by
    intro n
    rw [hx n, hp]
    module
  -- the Lyapunov function
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, ∀ n, V n =
      c.formV (x (n + 1) - xs) (x n - xs) (p (x n)) + (φ (x n) - φ xs) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ n, V (n + 1) ≤ c.r ^ 2 * V n := by
    intro n
    have h1 := hco (x (n + 1)) (x n)
    have h2 := hco (x (n + 1)) xs
    rw [hp0, zero_sub, norm_neg] at h2
    have e1 : x n - xs - (x (n + 1) - xs) = x n - x (n + 1) := by abel
    have e2 : ⟪p (x (n + 1)), xs - x (n + 1)⟫ = -⟪p (x (n + 1)), x (n + 1) - xs⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [e2] at h2
    have := hc.step (x (n + 1) - xs) (x n - xs) (p (x n)) (p (x (n + 1))) (φ (x n) - φ xs)
      (φ (x (n + 1)) - φ xs)
      (by rw [e1, real_inner_self_eq_norm_sq]; linarith)
      (by rw [real_inner_self_eq_norm_sq]; linarith)
    rw [hV, hV, hrec n]
    exact this
  have hVpow : ∀ n, V n ≤ (c.r ^ 2) ^ n * V 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc V (n + 1) ≤ c.r ^ 2 * V n := hstep n
        _ ≤ c.r ^ 2 * ((c.r ^ 2) ^ n * V 0) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = (c.r ^ 2) ^ (n + 1) * V 0 := by ring
  -- `V` bounds the distance to the minimiser from above
  have hlowV : ∀ n, c.e3 * ‖x (n + 1) - xs‖ ^ 2 ≤ V n := by
    intro n
    have hΦ := hco xs (x n)
    rw [hp0, inner_zero_left, sub_zero, add_zero] at hΦ
    have hl := hc.lower_eq (gramOf (x (n + 1) - xs) (x n - xs) (p (x n)) (0 : E))
    have ef : c.formP (gramOf (x (n + 1) - xs) (x n - xs) (p (x n)) (0 : E)) (1, 0, 0, 0)
        (0, 1, 0, 0) (0, 0, 1, 0) = c.formV (x (n + 1) - xs) (x n - xs) (p (x n)) := by
      rw [← c.formV_comb, comb_e1, comb_e2, comb_e3]
    have es : (gramOf (x (n + 1) - xs) (x n - xs) (p (x n)) (0 : E)).ip (0, 0, 1, 0) (0, 0, 1, 0) =
        ‖p (x n)‖ ^ 2 := by
      rw [ip_gramOf, comb_e3, real_inner_self_eq_norm_sq]
    have eu : (gramOf (x (n + 1) - xs) (x n - xs) (p (x n)) (0 : E)).ip (1, 0, 0, 0) (1, 0, 0, 0) =
        ‖x (n + 1) - xs‖ ^ 2 := by
      rw [ip_gramOf, comb_e1, real_inner_self_eq_norm_sq]
    rw [ef, es, eu] at hl
    have n1 := mul_nonneg hc.g1_nonneg
      (ip_self_nonneg (x (n + 1) - xs) (x n - xs) (p (x n)) (0 : E) c.m1)
    have n2 := mul_nonneg hc.g2_nonneg
      (ip_self_nonneg (x (n + 1) - xs) (x n - xs) (p (x n)) (0 : E) c.m2)
    rw [hV]
    linarith
  -- the initial value of `V`
  have hV0 : V 0 ≤ c.K * (‖x 1 - xs‖ + ‖x 0 - xs‖) ^ 2 := by
    have hA := norm_nonneg (x 1 - xs)
    have hB := norm_nonneg (x 0 - xs)
    have hS := norm_nonneg (p (x 0))
    have hΦlow := hco xs (x 0)
    rw [hp0, inner_zero_left, sub_zero, add_zero] at hΦlow
    have hΦup := hup xs (x 0)
    rw [hp0, inner_zero_left, add_zero] at hΦup
    -- `‖p (x 0)‖ ≤ (1 - q) ‖x 0 - xs‖`
    have hS2 : ‖p (x 0)‖ ^ 2 ≤ ((1 - c.q) * ‖x 0 - xs‖) ^ 2 := by
      have h3 : 1 / (2 * (1 - c.q)) * ‖p (x 0)‖ ^ 2 ≤ (1 - c.q) / 2 * ‖x 0 - xs‖ ^ 2 := by
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * (1 - c.q))
      have e : 2 * (1 - c.q) * (1 / (2 * (1 - c.q)) * ‖p (x 0)‖ ^ 2) = ‖p (x 0)‖ ^ 2 := by
        field_simp
      rw [e] at h4
      nlinarith
    have hSle : ‖p (x 0)‖ ≤ (1 - c.q) * ‖x 0 - xs‖ :=
      (pow_le_pow_iff_left₀ hS (mul_nonneg hℓ.le hB) two_ne_zero).1 hS2
    have hform := c.formV_le (x 1 - xs) (x 0 - xs) (p (x 0))
    have a13 : |c.P13| * (‖x 1 - xs‖ * ‖p (x 0)‖) ≤
        |c.P13| * (‖x 1 - xs‖ * ((1 - c.q) * ‖x 0 - xs‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSle hA) (abs_nonneg _)
    have a23 : |c.P23| * (‖x 0 - xs‖ * ‖p (x 0)‖) ≤
        |c.P23| * (‖x 0 - xs‖ * ((1 - c.q) * ‖x 0 - xs‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSle hB) (abs_nonneg _)
    have a33 : |c.P33| * (‖p (x 0)‖ * ‖p (x 0)‖) ≤
        |c.P33| * (((1 - c.q) * ‖x 0 - xs‖) * ((1 - c.q) * ‖x 0 - xs‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hSle hSle hS (mul_nonneg hℓ.le hB)) (abs_nonneg _)
    have k1 := mul_le_mul_of_nonneg_right hc.K1 (mul_nonneg hA hA)
    have k2 := mul_le_mul_of_nonneg_right hc.K2 (mul_nonneg hA hB)
    have k3 := mul_le_mul_of_nonneg_right hc.K3 (mul_nonneg hB hB)
    rw [hV]
    nlinarith
  -- conclusion
  have hK : 0 ≤ (‖x 1 - xs‖ + ‖x 0 - xs‖) ^ 2 := sq_nonneg _
  have hrn : 0 ≤ (c.r ^ 2) ^ t := pow_nonneg (sq_nonneg _) _
  have h1 := hlowV t
  have h2 := hVpow t
  have h3 := mul_le_mul_of_nonneg_left hV0 hrn
  have h4 := mul_le_mul_of_nonneg_right hc.KM (mul_nonneg hrn hK)
  have hsq : ‖x (t + 1) - xs‖ ^ 2 ≤ (c.M * c.r ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖)) ^ 2 := by
    have e : (c.M * c.r ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖)) ^ 2 =
        c.M ^ 2 * ((c.r ^ 2) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) ^ 2) := by
      rw [← pow_mul, mul_comm 2 t, pow_mul]
      ring
    rw [e]
    have h5 : c.e3 * ‖x (t + 1) - xs‖ ^ 2 ≤
        c.e3 * (c.M ^ 2 * ((c.r ^ 2) ^ t * (‖x 1 - xs‖ + ‖x 0 - xs‖) ^ 2)) := by
      nlinarith
    exact le_of_mul_le_mul_left h5 hc.e3_pos
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hc.M_nonneg (pow_nonneg hc.r_pos.le _))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))) two_ne_zero).1 hsq

end HeavyBall

end
