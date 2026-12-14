import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.CriticalLineMomentsDefs
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.DirichletMeanValue
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.Inversion
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.Decay

/- Derived from PaperLib.NumberTheory.CriticalLineMoments.MellinContour at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Authors: The PaperLib contributors
-/
section
open Asymptotics Complex Filter MeasureTheory Real Set Topology
namespace RiemannZeta
noncomputable def zetaReg (s : ℂ) : ℂ :=
  Function.update (fun z : ℂ ↦ riemannZeta z - (z - 1)⁻¹) 1
    (Real.eulerMascheroniConstant : ℂ) s
theorem zetaReg_def (s : ℂ) :
    zetaReg s =
      Function.update (fun z : ℂ ↦ riemannZeta z - (z - 1)⁻¹) 1
        (Real.eulerMascheroniConstant : ℂ) s :=
  rfl
@[simp]
theorem zetaReg_one : zetaReg 1 = (Real.eulerMascheroniConstant : ℂ) := by
  simp [zetaReg_def]
theorem zetaReg_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaReg s = riemannZeta s - (s - 1)⁻¹ := by
  simp [zetaReg_def, hs]
theorem differentiable_zetaReg : Differentiable ℂ zetaReg := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (s := Set.univ) (c := (1 : ℂ)) Filter.univ_mem).mp ⟨?_, ?_⟩
  · intro z hz
    have hne : z ≠ 1 := by simpa using hz.2
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta w - (w - 1)⁻¹) z :=
      (differentiableAt_riemannZeta hne).sub ((differentiableAt_id.sub_const 1).inv
        (sub_ne_zero.mpr hne))
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hne] with w hw
    exact zetaReg_of_ne_one hw
  · rw [continuousAt_iff_punctured_nhds, zetaReg_one]
    refine tendsto_riemannZeta_sub_one_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [zetaReg_of_ne_one hz, one_div]
noncomputable def zetaMulSubOne (s : ℂ) : ℂ :=
  1 + (s - 1) * zetaReg s
theorem zetaMulSubOne_def (s : ℂ) :
    zetaMulSubOne s = 1 + (s - 1) * zetaReg s :=
  rfl
@[simp]
theorem zetaMulSubOne_one : zetaMulSubOne 1 = 1 := by
  simp [zetaMulSubOne_def]
theorem differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne :=
  (differentiable_const 1).add ((differentiable_id.sub_const 1).mul differentiable_zetaReg)
theorem hasDerivAt_zetaMulSubOne_one :
    HasDerivAt zetaMulSubOne (Real.eulerMascheroniConstant : ℂ) 1 := by
  have h1 : HasDerivAt (fun s : ℂ ↦ s - 1) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)
  have h2 : HasDerivAt zetaReg (deriv zetaReg 1) 1 :=
    (differentiable_zetaReg 1).hasDerivAt
  have hmul := (h1.mul h2).const_add (1 : ℂ)
  refine hmul.congr_deriv ?_
  simp [zetaReg_one]
theorem riemannZeta_eq_zetaMulSubOne_div {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s = zetaMulSubOne s / (s - 1) := by
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [zetaMulSubOne_def, zetaReg_of_ne_one hs]
  field_simp [hne]
  ring
private lemma mem_rectEdges_subset_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d ⊆
      Set.Icc a b ×ℂ Set.Icc c d := by
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd]
  rintro z (⟨hx, rfl | rfl⟩ | ⟨rfl | rfl, hy⟩)
  · exact ⟨hx, le_rfl, hcd⟩
  · exact ⟨hx, hcd, le_rfl⟩
  · exact ⟨⟨le_rfl, hab⟩, hy⟩
  · exact ⟨⟨hab, le_rfl⟩, hy⟩
private lemma ne_of_mem_rectEdges {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d)
    {z : ℂ}
    (hz : z ∈ Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d) :
    z ≠ p := by
  rintro rfl
  rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
  · exact hc h
  · exact hd h
  · exact ha h
  · exact hb h
private lemma mem_edge_bot {a b c d x : ℝ} (hx : x ∈ Set.uIcc a b) :
    (x : ℂ) + (c : ℂ) * Complex.I ∈
      Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d :=
  Or.inl ⟨by simpa using hx, by simp⟩
private lemma mem_edge_top {a b c d x : ℝ} (hx : x ∈ Set.uIcc a b) :
    (x : ℂ) + (d : ℂ) * Complex.I ∈
      Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d :=
  Or.inl ⟨by simpa using hx, by simp⟩
private lemma mem_edge_right {a b c d y : ℝ} (hy : y ∈ Set.uIcc c d) :
    (b : ℂ) + (y : ℂ) * Complex.I ∈
      Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d :=
  Or.inr ⟨by simp, by simpa using hy⟩
private lemma mem_edge_left {a b c d y : ℝ} (hy : y ∈ Set.uIcc c d) :
    (a : ℂ) + (y : ℂ) * Complex.I ∈
      Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d :=
  Or.inr ⟨by simp, by simpa using hy⟩
theorem rectInt_congr_on_Icc_of_ne {f g : ℂ → ℂ} {p : ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d)
    (hfg : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d, z ≠ p → f z = g z) :
    rectInt f a b c d = rectInt g a b c d := by
  have hedge : ∀ z ∈ Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d,
      f z = g z := fun z hz ↦
    hfg z (mem_rectEdges_subset_Icc hab hcd hz) (ne_of_mem_rectEdges ha hb hc hd hz)
  exact rectInt_congr
    (fun x hx ↦ hedge _ (mem_edge_bot hx))
    (fun x hx ↦ hedge _ (mem_edge_top hx))
    (fun y hy ↦ hedge _ (mem_edge_right hy))
    (fun y hy ↦ hedge _ (mem_edge_left hy))
theorem rectInt_div_sub_eq {F : ℂ → ℂ} {p : ℂ} {a b c d : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hrect : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d)
    (hF : DifferentiableOn ℂ F U) :
    rectInt (fun z : ℂ ↦ F z / (z - p)) a b c d = 2 * (Real.pi : ℂ) * Complex.I * F p := by
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hpU : p ∈ U := hrect ⟨⟨ha.le, hb.le⟩, ⟨hc.le, hd.le⟩⟩
  have hd1 : DifferentiableOn ℂ (dslope F p) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hpU)).mpr hF
  let edges := Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d
  have hcongr : rectInt (fun z : ℂ ↦ F z / (z - p)) a b c d =
      rectInt (fun z : ℂ ↦ F p * (z - p)⁻¹ + dslope F p z) a b c d := by
    refine rectInt_congr_on_Icc_of_ne hab hcd ha.ne' hb.ne hc.ne' hd.ne fun z _ hzp ↦ ?_
    have hne : z - p ≠ 0 := sub_ne_zero.mpr hzp
    have hsl := sub_smul_dslope F p z
    rw [smul_eq_mul] at hsl
    calc F z / (z - p) = (F p + (z - p) * dslope F p z) / (z - p) := by
            congr 1; linear_combination -hsl
      _ = F p * (z - p)⁻¹ + dslope F p z := by field_simp [hne]
  have hc_pole : ContinuousOn (fun z : ℂ ↦ F p * (z - p)⁻¹) edges :=
    continuousOn_const.mul (continuousOn_rectEdges_inv_sub ha.ne' hb.ne hc.ne' hd.ne)
  have hc_rem : ContinuousOn (dslope F p) edges :=
    (hd1.mono ((mem_rectEdges_subset_Icc hab hcd).trans hrect)).continuousOn
  rw [hcongr, rectInt_add_continuous hc_pole hc_rem, rectInt_const_mul,
    rectInt_inv_sub ha hb hc hd, rectInt_eq_zero_of_diff hab hcd (hd1.mono hrect)]
  ring
theorem rectInt_div_sub_sq_eq {F : ℂ → ℂ} {p : ℂ} {a b c d : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hrect : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d)
    (hF : DifferentiableOn ℂ F U) :
    rectInt (fun z : ℂ ↦ F z / (z - p) ^ 2) a b c d =
      2 * (Real.pi : ℂ) * Complex.I * deriv F p := by
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hpU : p ∈ U := hrect ⟨⟨ha.le, hb.le⟩, ⟨hc.le, hd.le⟩⟩
  have hnhds : U ∈ 𝓝 p := hU.mem_nhds hpU
  have hd1 : DifferentiableOn ℂ (dslope F p) U :=
    (Complex.differentiableOn_dslope hnhds).mpr hF
  have hd2 : DifferentiableOn ℂ (dslope (dslope F p) p) U :=
    (Complex.differentiableOn_dslope hnhds).mpr hd1
  let edges := Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d
  have hcongr : rectInt (fun z : ℂ ↦ F z / (z - p) ^ 2) a b c d =
      rectInt (fun z : ℂ ↦ F p * ((z - p) ^ 2)⁻¹ +
        (deriv F p * (z - p)⁻¹ + dslope (dslope F p) p z)) a b c d := by
    refine rectInt_congr_on_Icc_of_ne hab hcd ha.ne' hb.ne hc.ne' hd.ne fun z _ hzp ↦ ?_
    have hne : z - p ≠ 0 := sub_ne_zero.mpr hzp
    have hsl1 := sub_smul_dslope F p z
    have hsl2 := sub_smul_dslope (dslope F p) p z
    rw [smul_eq_mul] at hsl1 hsl2
    rw [dslope_same] at hsl2
    have hF_eq : F z = F p + (z - p) * (deriv F p + (z - p) * dslope (dslope F p) p z) := by
      have h1 : dslope F p z = deriv F p + (z - p) * dslope (dslope F p) p z := by
        linear_combination -hsl2
      rw [← h1]; linear_combination -hsl1
    rw [hF_eq]
    field_simp [hne]
  have hc_inv : ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹) edges :=
    continuousOn_rectEdges_inv_sub ha.ne' hb.ne hc.ne' hd.ne
  have hc_sq : ContinuousOn (fun z : ℂ ↦ F p * ((z - p) ^ 2)⁻¹) edges :=
    continuousOn_const.mul ((hc_inv.pow 2).congr fun z _ ↦ by simp [inv_pow])
  have hc_lin : ContinuousOn (fun z : ℂ ↦ deriv F p * (z - p)⁻¹) edges :=
    continuousOn_const.mul hc_inv
  have hc_rem : ContinuousOn (dslope (dslope F p) p) edges :=
    (hd2.mono ((mem_rectEdges_subset_Icc hab hcd).trans hrect)).continuousOn
  have hc_tail : ContinuousOn
      (fun z : ℂ ↦ deriv F p * (z - p)⁻¹ + dslope (dslope F p) p z) edges :=
    hc_lin.add hc_rem
  rw [hcongr, rectInt_add_continuous hc_sq hc_tail,
    rectInt_add_continuous hc_lin hc_rem, rectInt_const_mul, rectInt_const_mul,
    rectInt_inv_sub_sq ha.ne' hb.ne hc.ne' hd.ne, rectInt_inv_sub ha hb hc hd,
    rectInt_eq_zero_of_diff hab hcd (hd2.mono hrect)]
  ring
theorem exists_rpow_mul_exp_neg_le {A η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ A * Real.exp (-η * u) ≤ B := by
  let k : ℕ := ⌈max A 0⌉₊ + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hA_le : A ≤ (k : ℝ) :=
    (le_max_left A 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  let δ : ℝ := η / (k : ℝ)
  have hδ : 0 < δ := div_pos hη (Nat.cast_pos.mpr hk_pos)
  refine ⟨(1 + 1 / δ) ^ k, by positivity, fun u hu ↦ ?_⟩
  have h1 : (1 + u) ^ A ≤ (1 + u) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hA_le
  rw [Real.rpow_natCast] at h1
  have hbase : (1 + u) * Real.exp (-δ * u) ≤ 1 + 1 / δ := by
    have hexp := Real.add_one_le_exp (δ * u)
    have hmul : (1 + u) ≤ (1 + 1 / δ) * Real.exp (δ * u) := by
      have hu_le : u ≤ (1 / δ) * Real.exp (δ * u) := by
        have hdu : δ * u ≤ Real.exp (δ * u) := by linarith
        have := mul_le_mul_of_nonneg_left hdu (by positivity : 0 ≤ 1 / δ)
        rwa [show 1 / δ * (δ * u) = u by field_simp [hδ.ne']] at this
      have h1_le : (1 : ℝ) ≤ Real.exp (δ * u) := by linarith [mul_nonneg hδ.le hu]
      nlinarith
    have := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-δ * u)).le
    rwa [mul_assoc, ← Real.exp_add, show δ * u + -δ * u = 0 by ring,
      Real.exp_zero, mul_one] at this
  have hpow := pow_le_pow_left₀ (by positivity) hbase k
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hkδ : (k : ℝ) * (-δ * u) = -η * u := by
    dsimp only [δ]; field_simp [(Nat.cast_pos.mpr hk_pos).ne']
  rw [hkδ] at hpow
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans hpow
end RiemannZeta
