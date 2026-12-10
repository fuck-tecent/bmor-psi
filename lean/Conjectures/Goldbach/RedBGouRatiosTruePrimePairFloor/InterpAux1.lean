import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.GRHBounds
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux1
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux3
import Conjectures.Goldbach.GouDirichletRemovableMainTerm
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.StripInterpolation

/-!
Helpers for the interpolation family (paper Section 3.6), part 1: algebraic glue between the
frozen `raw` and the junk-free `rawH`, the abstract three-lines step, and the polynomial bounds
for the factors of the main term.
-/

namespace GouB2

open Complex.HadamardThreeLines

/-! ### Glue between `raw` and `rawH` -/

theorem interp_ne_one_of_re {w : ℂ} (h : 1 < w.re) : w ≠ 1 := by
  intro h1
  rw [h1, Complex.one_re] at h
  exact lt_irrefl _ h

theorem interp_invZetaQ_eq (q : ℕ) {w : ℂ} (hw : w ≠ 1) : invZetaQ q w = (zetaQ q w)⁻¹ := by
  unfold invZetaQ zetaQ invZeta
  rw [ite_eq_right hw, mul_inv, Finset.prod_inv_distrib]

theorem interp_ZqH_eq (q : ℕ) {a b c d : ℂ} (h1 : a + d ≠ 1) (h2 : b + c ≠ 1) :
    ZqH q a b c d = Zq q a b c d := by
  unfold ZqH Zq
  rw [interp_invZetaQ_eq q h1, interp_invZetaQ_eq q h2, div_eq_mul_inv, mul_inv]
  ring

theorem interp_rawH_eq_raw (q : ℕ) [NeZero q] {a b s t : ℂ} (h1 : a + t ≠ 1) (h2 : b + s ≠ 1)
    (h3 : 1 - b + t ≠ 1) (h4 : 1 - a + s ≠ 1) : rawH q a b s t = raw q a b s t := by
  unfold rawH raw
  rw [interp_ZqH_eq q h1 h2, interp_ZqH_eq q h3 h4]

/-- The limit along `a + b = 1` exists (verified module `GouDirichletRemovableMainTerm`). -/
theorem interp_raw_limit (q : ℕ) [NeZero q] (hq : 1 < q) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (a b s t : ℂ) (hbox : box q η a b s t) (hab : a + b = 1) :
    ∃ V : ℂ, Filter.Tendsto (fun z : ℂ => raw q z b s t) (nhdsWithin a {a}ᶜ) (nhds V) := by
  classical
  obtain ⟨V, hV⟩ :=
    Conjectures.Goldbach.GouDirichletRemovableMainTerm q hq η hη hη' a b s t hbox hab
  refine ⟨V, ?_⟩
  have hV' : Mlim q a b s t V := hV
  unfold Mlim at hV'
  rwa [ite_eq_left hab] at hV'

theorem interp_Mcont_of_ne (q : ℕ) [NeZero q] {a b s t : ℂ} (h : a + b ≠ 1) :
    Mcont q a b s t = rawH q a b s t := by
  unfold Mcont
  rw [ite_eq_right h]

/-- Near a point of the box, `rawH` and `raw` agree as functions of the first numerator. -/
theorem interp_raw_eventually (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η) {a b s t : ℂ}
    (hbox : box q η a b s t) : ∀ᶠ z in nhds a, rawH q z b s t = raw q z b s t := by
  obtain ⟨ha, hb, hs, ht, -⟩ := hbox
  have ho1 : IsOpen {z : ℂ | 1 < (z + t).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))
  have ho2 : IsOpen {z : ℂ | 1 < (1 - z + s).re} :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_const.sub continuous_id).add continuous_const))
  have h1 := ho1.mem_nhds (show a ∈ {z : ℂ | 1 < (z + t).re} by
    show 1 < (a + t).re
    rw [Complex.add_re, ha, ht]; linarith)
  have h2 := ho2.mem_nhds (show a ∈ {z : ℂ | 1 < (1 - z + s).re} by
    show 1 < (1 - a + s).re
    rw [Complex.add_re, Complex.sub_re, Complex.one_re, ha, hs]; linarith)
  have h3 : b + s ≠ 1 := interp_ne_one_of_re (by rw [Complex.add_re, hb, hs]; linarith)
  have h4 : 1 - b + t ≠ 1 := interp_ne_one_of_re (by
    rw [Complex.add_re, Complex.sub_re, Complex.one_re, hb, ht]; linarith)
  filter_upwards [h1, h2] with z hz1 hz2
  exact interp_rawH_eq_raw q (interp_ne_one_of_re hz1) h3 h4 (interp_ne_one_of_re hz2)

/-- On the box the value `V` of the hypothesis is the continued main term `Mcont`. -/
theorem interp_Mlim_eq_Mcont (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η) {a b s t V : ℂ}
    (hbox : box q η a b s t) (hV : Mlim q a b s t V) : V = Mcont q a b s t := by
  have hev := interp_raw_eventually q hη hbox
  by_cases hab : a + b = 1
  · unfold Mlim at hV
    rw [ite_eq_left hab] at hV
    have hT : Filter.Tendsto (fun z : ℂ => rawH q z b s t) (nhdsWithin a {a}ᶜ) (nhds V) :=
      hV.congr' (Filter.Eventually.mono (nhdsWithin_le_nhds hev) (fun z hz => hz.symm))
    unfold Mcont
    rw [ite_eq_left hab]
    exact hT.limUnder_eq.symm
  · unfold Mlim at hV
    rw [ite_eq_right hab] at hV
    rw [hV, interp_Mcont_of_ne q hab]
    exact hev.self_of_nhds.symm

/-- The continued main term is the limit of `rawH` at the diagonal point. -/
theorem interp_Mcont_tendsto (q : ℕ) [NeZero q] (hq : 1 < q) (η : ℝ) (hη : 0 < η)
    (hη' : η ≤ 1 / 16) {a b s t : ℂ} (hbox : box q η a b s t) (hab : a + b = 1) :
    Filter.Tendsto (fun z : ℂ => rawH q z b s t) (nhdsWithin a {a}ᶜ)
      (nhds (Mcont q a b s t)) := by
  obtain ⟨V, hV⟩ := interp_raw_limit q hq η hη hη' a b s t hbox hab
  have hev := interp_raw_eventually q hη hbox
  have hT : Filter.Tendsto (fun z : ℂ => rawH q z b s t) (nhdsWithin a {a}ᶜ) (nhds V) :=
    hV.congr' (Filter.Eventually.mono (nhdsWithin_le_nhds hev) (fun z hz => hz.symm))
  have hM : Mcont q a b s t = V := by
    unfold Mcont
    rw [ite_eq_left hab]
    exact hT.limUnder_eq
  rw [hM]
  exact hT

/-! ### The abstract three-lines step -/

/-- Three lines for `exp(ξ^2) g(ξ)` on `0 ≤ Re ξ ≤ 1/8`: a bound `q^κ` on the part
`|Im ξ| ≤ T` of the left edge (with `T ≥ 79 log 2q`) and a bound `q^K` everywhere give
`q^(κ + 8 θ K)` at the real point `θ`. -/
theorem interp_core (K κ C1 B C2 D : ℝ) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hC1 : 0 ≤ C1) (hB : 0 ≤ B)
    (hC2 : 0 ≤ C2) (hD : 0 ≤ D) :
    ∃ C3 : ℝ, 0 < C3 ∧ ∀ (q : ℕ) (g : ℂ → ℂ) (H T θ : ℝ), 1 ≤ q → 0 ≤ H →
      79 * Real.log (2 * (q : ℝ)) ≤ T → 0 ≤ θ → θ ≤ 1 / 8 →
      DiffContOnCl ℂ g (verticalStrip 0 (1 / 8)) →
      (∀ ξ : ℂ, 0 ≤ ξ.re → ξ.re ≤ 1 / 8 → ‖g ξ‖ ≤ C2 * (q : ℝ) ^ K * (1 + H + |ξ.im|) ^ D) →
      (∀ ξ : ℂ, ξ.re = 0 → |ξ.im| ≤ T → ‖g ξ‖ ≤ C1 * (q : ℝ) ^ κ * (1 + H + |ξ.im|) ^ B) →
      ‖g (θ : ℂ)‖ ≤ C3 * (q : ℝ) ^ (κ + 8 * θ * K) * (1 + H) ^ (B + D) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C1 + 3 * Real.exp (K ^ 2 / 4) * C2 + 1 := ⟨_, rfl⟩
  have hexpK : 1 ≤ Real.exp (K ^ 2 / 4) := Real.one_le_exp (by positivity)
  have hc1 : C1 ≤ c := by rw [hc]; nlinarith [Real.exp_pos (K ^ 2 / 4)]
  have hc2 : 3 * C2 ≤ c := by rw [hc]; nlinarith
  have hc3 : Real.exp (K ^ 2 / 4) * C2 ≤ c := by rw [hc]; nlinarith [Real.exp_pos (K ^ 2 / 4)]
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨SquareStrip.stripLoss 0 (1 / 8) (B + D) * c,
    mul_pos (SquareStrip.stripLoss_pos _ _ _) hc0, ?_⟩
  intro q g H T θ hq hH hT hθ0 hθ1 hg hpoly hleft
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (1 + H) ^ (B + D) := ⟨_, rfl⟩
  rw [← hW]
  have hW1 : 1 ≤ W := by rw [hW]; exact Real.one_le_rpow (by linarith) (by linarith)
  have hW0 : 0 < W := by linarith
  have hqK : 1 ≤ (q : ℝ) ^ K := Real.one_le_rpow hq1 hK
  have hqκ : 1 ≤ (q : ℝ) ^ κ := Real.one_le_rpow hq1 hκ
  have hpw : ∀ e : ℝ, 0 ≤ e → e ≤ B + D → ∀ y : ℝ, 0 ≤ y →
      (1 + H + y) ^ e ≤ W * (1 + y) ^ (B + D) := by
    intro e he0 he y hy
    have h1 : (1 + H + y) ^ e ≤ ((1 + H) * (1 + y)) ^ e :=
      Real.rpow_le_rpow (by linarith) (by nlinarith) he0
    rw [Real.mul_rpow (by linarith) (by linarith)] at h1
    have h2 : (1 + H) ^ e ≤ W := by
      rw [hW]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) he
    have h3 : (1 + y) ^ e ≤ (1 + y) ^ (B + D) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) he
    exact h1.trans (mul_le_mul h2 h3 (Real.rpow_nonneg (by linarith) _) hW0.le)
  have hP : ∀ y : ℝ, 0 ≤ W * (1 + |y|) ^ (B + D) := fun y =>
    mul_nonneg hW0.le (Real.rpow_nonneg (by positivity) _)
  have hnE : ∀ ξ : ℂ, ‖Complex.exp (ξ ^ 2)‖ = Real.exp (ξ.re ^ 2 - ξ.im ^ 2) := by
    intro ξ
    rw [Complex.norm_exp]
    congr 1
    simp [pow_two, Complex.mul_re]
  have hexpd : Differentiable ℂ (fun ξ : ℂ => Complex.exp (ξ ^ 2)) := by fun_prop
  have hEd : DiffContOnCl ℂ (fun ξ : ℂ => Complex.exp (ξ ^ 2) * g ξ)
      (verticalStrip 0 (1 / 8)) :=
    ⟨hexpd.differentiableOn.mul hg.1, hexpd.continuous.continuousOn.mul hg.2⟩
  have he3 : Real.exp (1 / 64) ≤ 3 := by
    have h1 : Real.exp (1 / 64) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  have hqKn : (0 : ℝ) ≤ (q : ℝ) ^ K := by linarith
  have hqκn : (0 : ℝ) ≤ (q : ℝ) ^ κ := by linarith
  have hgrow : ∀ ξ : ℂ, 0 ≤ ξ.re → ξ.re ≤ 1 / 8 →
      ‖Complex.exp (ξ ^ 2) * g ξ‖ ≤ c * (q : ℝ) ^ K * W * (1 + |ξ.im|) ^ (B + D) := by
    intro ξ h0 h1
    rw [norm_mul, hnE]
    have h2 : Real.exp (ξ.re ^ 2 - ξ.im ^ 2) ≤ 3 := by
      refine le_trans (Real.exp_le_exp.mpr ?_) he3
      nlinarith [sq_nonneg ξ.im]
    have h3 := hpoly ξ h0 h1
    have h4 := hpw D hD (by linarith) |ξ.im| (abs_nonneg _)
    have h5 : ‖g ξ‖ ≤ C2 * (q : ℝ) ^ K * (W * (1 + |ξ.im|) ^ (B + D)) :=
      h3.trans (mul_le_mul_of_nonneg_left h4 (mul_nonneg hC2 hqKn))
    have h6 : 0 ≤ (q : ℝ) ^ K * (W * (1 + |ξ.im|) ^ (B + D)) := mul_nonneg hqKn (hP _)
    calc Real.exp (ξ.re ^ 2 - ξ.im ^ 2) * ‖g ξ‖
        ≤ 3 * (C2 * (q : ℝ) ^ K * (W * (1 + |ξ.im|) ^ (B + D))) :=
          mul_le_mul h2 h5 (norm_nonneg _) (by norm_num)
      _ = 3 * C2 * ((q : ℝ) ^ K * (W * (1 + |ξ.im|) ^ (B + D))) := by ring
      _ ≤ c * ((q : ℝ) ^ K * (W * (1 + |ξ.im|) ^ (B + D))) := mul_le_mul_of_nonneg_right hc2 h6
      _ = c * (q : ℝ) ^ K * W * (1 + |ξ.im|) ^ (B + D) := by ring
  have hX : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hlogq : Real.log (q : ℝ) ≤ Real.log (2 * (q : ℝ)) := Real.log_le_log hq0 (by linarith)
  have hl : ∀ ξ : ℂ, ξ.re = 0 →
      ‖Complex.exp (ξ ^ 2) * g ξ‖ ≤ c * (q : ℝ) ^ κ * W * (1 + |ξ.im|) ^ (B + D) := by
    intro ξ h0
    rw [norm_mul, hnE, h0]
    have hPξ := hP ξ.im
    have hee : Real.exp ((0 : ℝ) ^ 2 - ξ.im ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ.im])
    rcases le_or_gt |ξ.im| T with hT' | hT'
    · have h3 := hleft ξ h0 hT'
      have h4 := hpw B hB (by linarith) |ξ.im| (abs_nonneg _)
      calc Real.exp ((0 : ℝ) ^ 2 - ξ.im ^ 2) * ‖g ξ‖ ≤ 1 * ‖g ξ‖ :=
            mul_le_mul_of_nonneg_right hee (norm_nonneg _)
        _ = ‖g ξ‖ := one_mul _
        _ ≤ C1 * (q : ℝ) ^ κ * (1 + H + |ξ.im|) ^ B := h3
        _ ≤ C1 * (q : ℝ) ^ κ * (W * (1 + |ξ.im|) ^ (B + D)) :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg hC1 hqκn)
        _ = C1 * ((q : ℝ) ^ κ * (W * (1 + |ξ.im|) ^ (B + D))) := by ring
        _ ≤ c * ((q : ℝ) ^ κ * (W * (1 + |ξ.im|) ^ (B + D))) :=
            mul_le_mul_of_nonneg_right hc1 (mul_nonneg hqκn hPξ)
        _ = c * (q : ℝ) ^ κ * W * (1 + |ξ.im|) ^ (B + D) := by ring
    · have h3 := hpoly ξ (by rw [h0]) (by rw [h0]; norm_num)
      have h4 := hpw D hD (by linarith) |ξ.im| (abs_nonneg _)
      have h5 : Real.exp ((0 : ℝ) ^ 2 - ξ.im ^ 2) * (q : ℝ) ^ K ≤ Real.exp (K ^ 2 / 4) := by
        rw [Real.rpow_def_of_pos hq0, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h7 : Real.log (2 * (q : ℝ)) ≤ |ξ.im| := by linarith
        have h8 : Real.log (2 * (q : ℝ)) ^ 2 ≤ ξ.im ^ 2 := by
          rw [← sq_abs ξ.im]; exact pow_le_pow_left₀ hX h7 2
        have h9 : Real.log (q : ℝ) * K ≤ Real.log (2 * (q : ℝ)) * K :=
          mul_le_mul_of_nonneg_right hlogq hK
        nlinarith [sq_nonneg (Real.log (2 * (q : ℝ)) - K / 2)]
      calc Real.exp ((0 : ℝ) ^ 2 - ξ.im ^ 2) * ‖g ξ‖
          ≤ Real.exp ((0 : ℝ) ^ 2 - ξ.im ^ 2) *
              (C2 * (q : ℝ) ^ K * (W * (1 + |ξ.im|) ^ (B + D))) :=
            mul_le_mul_of_nonneg_left
              (h3.trans (mul_le_mul_of_nonneg_left h4 (mul_nonneg hC2 hqKn))) (Real.exp_pos _).le
        _ = (Real.exp ((0 : ℝ) ^ 2 - ξ.im ^ 2) * (q : ℝ) ^ K) *
              (C2 * (W * (1 + |ξ.im|) ^ (B + D))) := by ring
        _ ≤ Real.exp (K ^ 2 / 4) * (C2 * (W * (1 + |ξ.im|) ^ (B + D))) :=
            mul_le_mul_of_nonneg_right h5 (mul_nonneg hC2 hPξ)
        _ = (Real.exp (K ^ 2 / 4) * C2) * (W * (1 + |ξ.im|) ^ (B + D)) := by ring
        _ ≤ c * (W * (1 + |ξ.im|) ^ (B + D)) := mul_le_mul_of_nonneg_right hc3 hPξ
        _ ≤ c * ((q : ℝ) ^ κ * (W * (1 + |ξ.im|) ^ (B + D))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hPξ hqκ) hc0.le
        _ = c * (q : ℝ) ^ κ * W * (1 + |ξ.im|) ^ (B + D) := by ring
  have hLn : 0 ≤ c * (q : ℝ) ^ κ * W := mul_nonneg (mul_nonneg hc0.le hqκn) hW0.le
  have hRn : 0 ≤ c * (q : ℝ) ^ K * W := mul_nonneg (mul_nonneg hc0.le hqKn) hW0.le
  have h3l := SquareStrip.polynomial_three_lines
    (E := fun ξ : ℂ => Complex.exp (ξ ^ 2) * g ξ) (l := 0) (u := 1 / 8) (η := θ) (B := B + D)
    (L := c * (q : ℝ) ^ κ * W) (R := c * (q : ℝ) ^ K * W)
    (by norm_num) ⟨hθ0, hθ1⟩ (by linarith) hLn hRn hEd
    ⟨c * (q : ℝ) ^ K * W, B + D, hRn, by linarith, hgrow⟩
    (fun z hz => hl z hz) (fun z hz => hgrow z (by rw [hz]; norm_num) (by rw [hz]))
  have hτ : (θ - 0) / (1 / 8 - 0) = 8 * θ := by ring
  rw [hτ] at h3l
  have hgE : ‖g (θ : ℂ)‖ ≤ ‖Complex.exp ((θ : ℂ) ^ 2) * g (θ : ℂ)‖ := by
    rw [norm_mul, hnE]
    have h1 : 1 ≤ Real.exp ((θ : ℂ).re ^ 2 - (θ : ℂ).im ^ 2) := by
      apply Real.one_le_exp
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [sq_nonneg θ]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hcW : 0 < c * W := mul_pos hc0 hW0
  have halg : (c * (q : ℝ) ^ κ * W) ^ (1 - 8 * θ) * (c * (q : ℝ) ^ K * W) ^ (8 * θ) ≤
      c * W * (q : ℝ) ^ (κ + 8 * θ * K) := by
    have e1 : c * (q : ℝ) ^ κ * W = (c * W) * (q : ℝ) ^ κ := by ring
    have e2 : c * (q : ℝ) ^ K * W = (c * W) * (q : ℝ) ^ K := by ring
    rw [e1, e2, Real.mul_rpow hcW.le hqκn, Real.mul_rpow hcW.le hqKn,
      ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le]
    have e4 : (c * W) ^ (1 - 8 * θ) * (c * W) ^ (8 * θ) = c * W := by
      rw [← Real.rpow_add hcW, sub_add_cancel, Real.rpow_one]
    have e3 : (c * W) ^ (1 - 8 * θ) * (q : ℝ) ^ (κ * (1 - 8 * θ)) *
        ((c * W) ^ (8 * θ) * (q : ℝ) ^ (K * (8 * θ)))
        = c * W * (q : ℝ) ^ (κ * (1 - 8 * θ) + K * (8 * θ)) := by
      rw [Real.rpow_add hq0]
      linear_combination (q : ℝ) ^ (κ * (1 - 8 * θ)) * (q : ℝ) ^ (K * (8 * θ)) * e4
    rw [e3]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) hcW.le
    nlinarith [mul_nonneg hκ hθ0]
  calc ‖g (θ : ℂ)‖ ≤ ‖Complex.exp ((θ : ℂ) ^ 2) * g (θ : ℂ)‖ := hgE
    _ ≤ SquareStrip.stripLoss 0 (1 / 8) (B + D) * (c * (q : ℝ) ^ κ * W) ^ (1 - 8 * θ) *
          (c * (q : ℝ) ^ K * W) ^ (8 * θ) := h3l
    _ = SquareStrip.stripLoss 0 (1 / 8) (B + D) * ((c * (q : ℝ) ^ κ * W) ^ (1 - 8 * θ) *
          (c * (q : ℝ) ^ K * W) ^ (8 * θ)) := by ring
    _ ≤ SquareStrip.stripLoss 0 (1 / 8) (B + D) * (c * W * (q : ℝ) ^ (κ + 8 * θ * K)) :=
        mul_le_mul_of_nonneg_left halg (SquareStrip.stripLoss_pos _ _ _).le
    _ = SquareStrip.stripLoss 0 (1 / 8) (B + D) * c * (q : ℝ) ^ (κ + 8 * θ * K) * W := by ring

/-! ### Reciprocal zeta and finite Euler factors -/

theorem interp_invZeta_eq (w : ℂ) : invZeta w = (w - 1) / Z1 w := by
  unfold invZeta
  by_cases h : w = 1
  · rw [ite_eq_left h, h, sub_self, zero_div]
  · rw [ite_eq_right h, Z1_of_ne_one h]
    by_cases hz : riemannZeta w = 0
    · rw [hz]; simp
    · have h1 : w - 1 ≠ 0 := sub_ne_zero.mpr h
      field_simp

theorem interp_invZeta_differentiableAt (hGRH : GRH) {w : ℂ} (hw : 1 / 2 < w.re) :
    DifferentiableAt ℂ invZeta w := by
  have hZ : Z1 w ≠ 0 := by
    have h := Lreg_ne_zero hGRH (1 : DirichletCharacter ℂ 1) (fun h => absurd rfl h) hw
    rwa [Lreg_of_eq _ rfl] at h
  have he : invZeta = fun w => (w - 1) / Z1 w := funext interp_invZeta_eq
  rw [he]
  exact (differentiableAt_id.sub_const 1).div (differentiable_Z1 w) hZ

theorem interp_invZeta_bound (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 13 / 16 ≤ w.re → ‖invZeta w‖ ≤ C * (2 + |w.im|) := by
  obtain ⟨C, hC, h⟩ := inv_LFunction_bound hGRH (5 / 16) (by norm_num) 1 (by norm_num)
  refine ⟨C, hC, fun w hw => ?_⟩
  unfold invZeta
  split_ifs with h1
  · rw [norm_zero]; positivity
  · have h2 := h 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one w
      (by linarith)
    rw [DirichletCharacter.LFunction_modOne_eq, Nat.cast_one, one_mul, Real.rpow_one] at h2
    exact h2

theorem interp_prime_cpow_norm {p : ℕ} (hp : p.Prime) (w : ℂ) :
    ‖(p : ℂ) ^ (-w)‖ = (p : ℝ) ^ (-w.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]

theorem interp_prime_cpow_le {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : 3 / 4 ≤ w.re) :
    ‖(p : ℂ) ^ (-w)‖ ≤ 3 / 5 := by
  rw [interp_prime_cpow_norm hp]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)).trans
    (prime_rpow_neg_le p hp)

theorem interp_one_sub_cpow_ne {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : 3 / 4 ≤ w.re) :
    1 - (p : ℂ) ^ (-w) ≠ 0 := by
  intro h0
  have h1 := interp_prime_cpow_le hp hw
  have h2 : (p : ℂ) ^ (-w) = 1 := by linear_combination -h0
  rw [h2, norm_one] at h1
  norm_num at h1

theorem interp_prod_primeFactors_le (q : ℕ) (hq : 0 < q) :
    (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
  have h := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have h' : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr h
  rwa [Nat.cast_prod] at h'

theorem interp_eFac_le (q : ℕ) (hq : 0 < q) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))‖ ≤ q := by
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)).trans
    (interp_prod_primeFactors_le q hq)
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have h1 : ‖(p : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [interp_prime_cpow_norm hpp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  calc ‖1 - (p : ℂ) ^ (-w)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-w)‖ := norm_sub_le _ _
    _ ≤ p := by rw [norm_one]; linarith

theorem interp_eFac_inv_le (q : ℕ) (hq : 0 < q) {w : ℂ} (hw : 3 / 4 ≤ w.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))⁻¹‖ ≤ (q : ℝ) ^ 2 := by
  rw [norm_prod]
  have h2 : (∏ p ∈ q.primeFactors, ((p : ℝ)) ^ 2) ≤ (q : ℝ) ^ 2 := by
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      (interp_prod_primeFactors_le q hq) 2
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)).trans h2
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have h1 := interp_prime_cpow_le hpp hw
  have h3 : 2 / 5 ≤ ‖1 - (p : ℂ) ^ (-w)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-w))
    rw [norm_one] at h
    linarith
  rw [norm_inv]
  calc ‖1 - (p : ℂ) ^ (-w)‖⁻¹ ≤ (2 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    _ ≤ (p : ℝ) ^ 2 := by nlinarith

theorem interp_zeta_near_one {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : 1 / 4 ≤ w.re)
    (h1 : δ ≤ ‖w - 1‖) : ‖riemannZeta w‖ ≤ 7 / δ * (2 + |w.im|) ^ 2 := by
  have hne : w ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at h1
    linarith
  have hpos : 0 < ‖w - 1‖ := lt_of_lt_of_le hδ h1
  have hZ := Z1_upper hw
  rw [Z1_of_ne_one hne, norm_mul] at hZ
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (2 + |w.im|) ^ 2 := ⟨_, rfl⟩
  rw [← hY] at hZ ⊢
  have hY4 : (4 : ℝ) ≤ Y := by rw [hY]; nlinarith [abs_nonneg w.im]
  have hz : ‖riemannZeta w‖ ≤ (2 * ‖w - 1‖ + 5 * Y) / ‖w - 1‖ := by
    rw [le_div_iff₀ hpos]; linarith [mul_comm ‖w - 1‖ ‖riemannZeta w‖]
  have h2 : (2 * ‖w - 1‖ + 5 * Y) / ‖w - 1‖ ≤ 7 / δ * Y := by
    rw [div_le_iff₀ hpos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Y) (sub_nonneg.mpr h1),
      mul_nonneg hpos.le (sub_nonneg.mpr hδ1), mul_nonneg hpos.le (sub_nonneg.mpr hY4)]
  exact hz.trans h2

/-! ### Characters -/

theorem interp_card_prim_le (q : ℕ) [NeZero q] : ((prim q).card : ℝ) ≤ q := by
  classical
  have h1 : (prim q).card ≤ q.totient := by
    unfold prim
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact_mod_cast h1.trans (Nat.totient_le q)

theorem interp_isPrimitive_star {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : (star χ).IsPrimitive := by
  rw [MulChar.star_eq_inv χ]
  have hfac : ∀ (ψ : DirichletCharacter ℂ q) (d : ℕ), ψ.FactorsThrough d →
      ψ⁻¹.FactorsThrough d := by
    rintro ψ d ⟨hd, χ₀, h⟩
    exact ⟨hd, χ₀⁻¹, by rw [map_inv, ← h]⟩
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  apply le_antisymm
  · exact Nat.le_of_dvd (NeZero.pos q) (DirichletCharacter.conductor_dvd_level _)
  · have h1 := hfac χ⁻¹ _ (DirichletCharacter.conductor_mem_conductorSet χ⁻¹)
    rw [inv_inv] at h1
    have h2 : χ.conductor ≤ χ⁻¹.conductor := Nat.sInf_le h1
    rwa [hχ] at h2

theorem interp_mem_prim {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ∈ prim q) :
    χ.IsPrimitive := by
  classical
  have h := hχ
  simp only [prim, Finset.mem_filter] at h
  exact h.2

end GouB2
