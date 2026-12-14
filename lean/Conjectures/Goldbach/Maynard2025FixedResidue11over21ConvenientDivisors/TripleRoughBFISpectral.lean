import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFISpectralPart1
namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectral
open Finset Filter Complex MeasureTheory
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.PolarDoubleH
open Conjectures.Goldbach.Maynard11over21.PointwiseRationalMass
open Conjectures.Goldbach.Maynard11over21.SingleLevelKloosterman
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIExp
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFISlice
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment Erdos287.DoubleHeight
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open scoped BigOperators Topology Classical ComplexConjugate SchwartzMap FourierTransform
noncomputable section
lemma dyad_S_sum_le {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur k_S : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (S_lbl : Finset OffLabel) (hS_lbl : ∀ lbl ∈ S_lbl, lbl ∈ validLabels E L R_cur)
    (P_extra : OffLabel × ℕ → Prop) [DecidablePred P_extra]
    (f : OffLabel → ℝ) (hf : ∀ lbl ∈ S_lbl, 0 ≤ f lbl) :
    (∑ p ∈ (S_lbl ×ˢ dyadicIco k_S).filter (fun p =>
        p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧ P_extra p), f p.1) ≤
      T * ∑ lbl ∈ S_lbl, f lbl := by
  have hrew : (∑ p ∈ (S_lbl ×ˢ dyadicIco k_S).filter (fun p =>
        p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧ P_extra p), f p.1) =
      ∑ lbl ∈ S_lbl,
        (((dyadicIco k_S).filter (fun S => S ∣ lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 ∧ P_extra (lbl, S))).card : ℝ) *
          f lbl := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun lbl _ => ?_
    rw [← Finset.sum_filter]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
  rw [hrew, Finset.mul_sum]
  refine Finset.sum_le_sum fun lbl hlbl => ?_
  refine mul_le_mul_of_nonneg_right ?_ (hf lbl hlbl)
  have hval := hS_lbl lbl hlbl
  obtain ⟨hr, he1, _, _, _, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hre0_pos : 0 < lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 := Nat.mul_pos hr (e0_pos he1)
  have hsub : (dyadicIco k_S).filter (fun S => S ∣ lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 ∧ P_extra (lbl, S)) ⊆
      (lbl.1 * e0_crt lbl.2.1 lbl.2.2.1).divisors := fun S hS =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hS).2.1, hre0_pos.ne'⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (C.htau _ ?_)
  obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
  obtain ⟨hr_m, h2⟩ := Finset.mem_product.mp hmb
  obtain ⟨he1_m, _⟩ := Finset.mem_product.mp h2
  have hr_le : (lbl.1 : ℝ) ≤ 2 * (R_cur : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).2
  have he0_le : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * E :=
    (Nat.cast_le.mpr (Nat.gcd_le_left lbl.2.2.1 he1)).trans
      ((Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity)))
  have hx1 := C.x_gt_one
  have h4 : (4 : ℝ) ≤ x := by linarith [C.hx]
  have hR2 := C.R_le_x2
  have hEx := C.E_le_x
  calc ((lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 : ℕ) : ℝ)
      = (lbl.1 : ℝ) * (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) := Nat.cast_mul _ _
    _ ≤ (2 * (R_cur : ℝ)) * (2 * E) := by gcongr
    _ = 4 * (R_cur : ℝ) * E := by ring
    _ ≤ x * x ^ (2 : ℝ) * x := by gcongr
    _ = x ^ (4 : ℝ) := by rw [Real.rpow_two]; norm_cast; ring
    _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)


lemma spectral_bracket_le {A1 B1 M1 M2 U1 U2 C1 C2 G : ℝ}
    (_hU1 : 0 ≤ U1) (_hU2 : 0 ≤ U2) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hG : 1 ≤ G)
    (hA : A1 ≤ U1) (hM1 : M1 ≤ C1 * U1) (hB : B1 ≤ U2) (hM2 : M2 ≤ C2 * U2) :
    Real.sqrt A1 * Real.sqrt B1 +
      G * Real.sqrt (Real.exp 301000 * A1 + M1) * Real.sqrt (Real.exp 301000 * B1 + M2) ≤
    (1 + Real.sqrt (Real.exp 301000 + C1) * Real.sqrt (Real.exp 301000 + C2)) *
      G * Real.sqrt U1 * Real.sqrt U2 := by
  have h1 : Real.sqrt A1 * Real.sqrt B1 ≤ G * Real.sqrt U1 * Real.sqrt U2 := by
    have ha : Real.sqrt A1 * Real.sqrt B1 ≤ Real.sqrt U1 * Real.sqrt U2 :=
      mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc Real.sqrt A1 * Real.sqrt B1 ≤ 1 * (Real.sqrt U1 * Real.sqrt U2) := by rwa [one_mul]
      _ ≤ G * (Real.sqrt U1 * Real.sqrt U2) := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = G * Real.sqrt U1 * Real.sqrt U2 := by ring
  have h2a : Real.sqrt (Real.exp 301000 * A1 + M1) ≤ Real.sqrt (Real.exp 301000 + C1) * Real.sqrt U1 := by
    calc Real.sqrt (Real.exp 301000 * A1 + M1)
        ≤ Real.sqrt (Real.exp 301000 * U1 + C1 * U1) :=
          Real.sqrt_le_sqrt (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) hM1)
      _ = Real.sqrt ((Real.exp 301000 + C1) * U1) := by congr 1; ring
      _ = Real.sqrt (Real.exp 301000 + C1) * Real.sqrt U1 := Real.sqrt_mul (by positivity) U1
  have h2b : Real.sqrt (Real.exp 301000 * B1 + M2) ≤ Real.sqrt (Real.exp 301000 + C2) * Real.sqrt U2 := by
    calc Real.sqrt (Real.exp 301000 * B1 + M2)
        ≤ Real.sqrt (Real.exp 301000 * U2 + C2 * U2) :=
          Real.sqrt_le_sqrt (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) hM2)
      _ = Real.sqrt ((Real.exp 301000 + C2) * U2) := by congr 1; ring
      _ = Real.sqrt (Real.exp 301000 + C2) * Real.sqrt U2 := Real.sqrt_mul (by positivity) U2
  have h2 : G * Real.sqrt (Real.exp 301000 * A1 + M1) * Real.sqrt (Real.exp 301000 * B1 + M2) ≤
      (Real.sqrt (Real.exp 301000 + C1) * Real.sqrt (Real.exp 301000 + C2)) *
        G * Real.sqrt U1 * Real.sqrt U2 := by
    calc G * Real.sqrt (Real.exp 301000 * A1 + M1) * Real.sqrt (Real.exp 301000 * B1 + M2)
        ≤ G * (Real.sqrt (Real.exp 301000 + C1) * Real.sqrt U1) *
            (Real.sqrt (Real.exp 301000 + C2) * Real.sqrt U2) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2a (by linarith)) h2b (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  linarith


def stageBEqConst : ℝ :=
  10 ^ 32 * fixedSourceConstant ^ 8 * Real.exp 200 *
    (1 + Real.sqrt (Real.exp 301000 + 10 ^ 8) * Real.sqrt (Real.exp 301000 + 10 ^ 8)) *
    (positiveBudget ^ 2 + 1)

lemma stageBEqConst_one_le : 1 ≤ stageBEqConst := by
  have hC0 : 1 ≤ fixedSourceConstant := fixedSourceConstant_one_le
  have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ 32 := by norm_num
  have h2 : 1 ≤ fixedSourceConstant ^ 8 := one_le_pow₀ hC0
  have h3 : 1 ≤ Real.exp 200 := Real.one_le_exp (by norm_num)
  have h4 : 1 ≤ 1 + Real.sqrt (Real.exp 301000 + 10 ^ 8) * Real.sqrt (Real.exp 301000 + 10 ^ 8) :=
    le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h5 : 1 ≤ positiveBudget ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg _)
  unfold stageBEqConst
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5

lemma stageBEqConst_nonneg : 0 ≤ stageBEqConst := zero_le_one.trans stageBEqConst_one_le


private lemma stageB_eq_item_props {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ}
    {R_cur H_cur k_e0 k_S : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    {r e0 s : ℝ} (hR_lo_x : x ^ r ≤ (R_cur : ℝ))
    (hE0_lo_x : x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ)) (hE0_hi_x : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 2 * x ^ e0)
    (hS0_lo_x : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ))
    (item : OffLabel × ℕ)
    (hitem : item ∈ ((idxEq E L R_cur k_e0 1) ×ˢ dyadicIco k_S).filter (fun p =>
      p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧
      (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2)) :
    let e := Real.log E / Real.log x
    let l := Real.log L / Real.log x
    let b := r + 2 * e - e0
    let r2 := l + 2 * (e - e0)
    0 < item.2 ∧ 0 < B_crt item.1.1 item.1.2.1 item.1.2.2.1 ∧
    1 < r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 ∧
    (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2).Coprime item.2 ∧
    (1 / 4 : ℝ) * x ^ b ≤ (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) ∧
    (1 / 16 : ℝ) * x ^ r2 ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ∧
    (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 8 * x ^ r2 ∧
    x ^ s ≤ (item.2 : ℝ) := by
  intro e l b r2
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  set E₀ : ℕ := 2 ^ k_e0
  obtain ⟨hprod, _, hcop_rS⟩ := Finset.mem_filter.mp hitem
  obtain ⟨heq_m, hS_m⟩ := Finset.mem_product.mp hprod
  obtain ⟨hval, hleq, he0_m, _, _⟩ := Finset.mem_filter.mp heq_m
  obtain ⟨hr, he1, he2, hl1_ge2, hl2_ge2, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval
  obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
  obtain ⟨hr_m, h2⟩ := Finset.mem_product.mp hmb
  obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
  obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
  obtain ⟨hl1_m, _⟩ := Finset.mem_product.mp h4
  have hS_pos : 0 < item.2 := Nat.lt_of_lt_of_le (Nat.one_le_pow k_S 2 (by norm_num)) (Finset.mem_Ico.mp hS_m).1
  have hS_lo : x ^ s ≤ (item.2 : ℝ) := hS0_lo_x.trans (by exact_mod_cast (Finset.mem_Ico.mp hS_m).1)
  have hr_lo : (R_cur : ℝ) ≤ (item.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).1.le
  have he1_lo : E ≤ (item.1.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).1)
  have he2_lo : E ≤ (item.1.2.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).1)
  have he1_hi : (item.1.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
  have he2_hi : (item.1.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
  have hl1_lo : L ≤ (item.1.2.2.2.1 : ℝ) := (Nat.lt_floor_add_one L).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp hl1_m).1)
  have hl1_hi : (item.1.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
  have he0_lo' : (E₀ : ℝ) ≤ (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp he0_m).1
  have he0_hi' : (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ≤ 2 * (E₀ : ℝ) := by
    have := (Finset.mem_Ico.mp he0_m).2; rw [pow_succ'] at this; exact_mod_cast (show e0_crt item.1.2.1 item.1.2.2.1 ≤ 2 * E₀ by omega)
  have hB_lo : (1 / 4 : ℝ) * x ^ b ≤ (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) := by
    have hmul : (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) * (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) =
        (item.1.1 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := by
      have hnat : e0_crt item.1.2.1 item.1.2.2.1 * B_crt item.1.1 item.1.2.1 item.1.2.2.1 =
          item.1.1 * item.1.2.1 * item.1.2.2.1 := by
        unfold B_crt
        calc _ = item.1.1 * (e0_crt item.1.2.1 item.1.2.2.1 * e1p_crt item.1.2.1 item.1.2.2.1) *
                (e0_crt item.1.2.1 item.1.2.2.1 * e2p_crt item.1.2.1 item.1.2.2.1) := by ring
          _ = _ := by rw [e0_mul_e1p, e0_mul_e2p]
      exact_mod_cast hnat
    have he0_ub : (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ≤ 4 * x ^ e0 := by linarith
    have hxb : x ^ b = x ^ r * E ^ 2 / x ^ e0 := by
      dsimp only [b]; rw [Real.rpow_sub hxpos, Real.rpow_add hxpos,
        show x ^ (2 * e) = (x ^ e) ^ 2 by rw [← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
        rpow_log_div hx1 hEpos]
    rw [hxb]
    have h1 : x ^ r * E ^ 2 ≤ (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) * (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) := by
      rw [hmul]; calc x ^ r * E ^ 2 = x ^ r * E * E := by ring
        _ ≤ (R_cur : ℝ) * E * E := by gcongr
        _ ≤ (item.1.1 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := by gcongr
    have h2' : x ^ r * E ^ 2 ≤ (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) * (4 * x ^ e0) :=
      (h1.trans (mul_le_mul_of_nonneg_right he0_ub (Nat.cast_nonneg _))).trans_eq (by ring)
    have h3' : x ^ r * E ^ 2 / (4 * x ^ e0) ≤ (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) :=
      (div_le_iff₀ (show (0 : ℝ) < 4 * x ^ e0 by positivity)).mpr h2'
    linarith [show (1 / 4 : ℝ) * (x ^ r * E ^ 2 / x ^ e0) = x ^ r * E ^ 2 / (4 * x ^ e0) by ring]
  have hr2_eq : (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) *
      (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ^ 2 = (item.1.2.2.2.1 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := by
    have hl1p1 : l1p_crt item.1.2.2.2.1 item.1.2.2.2.2 = 1 := by unfold l1p_crt; rw [hleq, Nat.gcd_self, Nat.div_self (by omega)]
    have hl2p1 : l2p_crt item.1.2.2.2.1 item.1.2.2.2.2 = 1 := by unfold l2p_crt; rw [hleq, Nat.gcd_self, Nat.div_self (by omega)]
    have hn0 : n0_crt item.1.2.2.2.1 item.1.2.2.2.2 = item.1.2.2.2.1 := by unfold n0_crt; rw [hleq, Nat.gcd_self]
    have hnat : r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * (e0_crt item.1.2.1 item.1.2.2.1) ^ 2 =
        item.1.2.2.2.1 * item.1.2.1 * item.1.2.2.1 := by
      unfold r2_crt; rw [hn0, hl1p1, hl2p1]
      calc _ = item.1.2.2.2.1 * (e0_crt item.1.2.1 item.1.2.2.1 * e1p_crt item.1.2.1 item.1.2.2.1) *
              (e0_crt item.1.2.1 item.1.2.2.1 * e2p_crt item.1.2.1 item.1.2.2.1) := by ring
        _ = _ := by rw [e0_mul_e1p, e0_mul_e2p]
    exact_mod_cast hnat
  have hxr2 : x ^ r2 = L * (E / x ^ e0) ^ 2 := by
    dsimp only [r2]; rw [Real.rpow_add hxpos, rpow_log_div hx1 hLpos,
      show x ^ (2 * (e - e0)) = (x ^ (e - e0)) ^ 2 by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
      Real.rpow_sub hxpos, rpow_log_div hx1 hEpos]
  have hr2_lo : (1 / 16 : ℝ) * x ^ r2 ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) := by
    rw [hxr2]
    have he0_ub : (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ≤ 4 * x ^ e0 := by linarith
    have h1 : L * E ^ 2 ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (4 * x ^ e0) ^ 2 := by
      calc L * E ^ 2 = L * E * E := by ring
        _ ≤ (item.1.2.2.2.1 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := by gcongr
        _ = (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ^ 2 := hr2_eq.symm
        _ ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (4 * x ^ e0) ^ 2 := by gcongr
    have h2' := (div_le_iff₀ (show (0 : ℝ) < (4 * x ^ e0) ^ 2 by positivity)).mpr h1
    refine le_trans ?_ h2'
    rw [div_pow]; exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos hxpos e0).ne']; ring)
  have hr2_hi : (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 8 * x ^ r2 := by
    rw [hxr2]
    have h1 : (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (x ^ e0) ^ 2 ≤ 8 * L * E ^ 2 := by
      calc _ ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ^ 2 := by
            gcongr; exact hE0_lo_x.trans he0_lo'
        _ = (item.1.2.2.2.1 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := hr2_eq
        _ ≤ (2 * L) * (2 * E) * (2 * E) := by gcongr
        _ = 8 * L * E ^ 2 := by ring
    have h2' := (le_div_iff₀ (show (0 : ℝ) < (x ^ e0) ^ 2 by positivity)).mpr h1
    refine h2'.trans ?_
    rw [div_pow]; exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos hxpos e0).ne'])
  exact ⟨hS_pos, B_crt_pos hr he1 he2, one_lt_r2_crt he1 he2 hl1_ge2 (by omega), hcop_rS, hB_lo, hr2_lo, hr2_hi, hS_lo⟩


private lemma stageB_eq_exponents {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ}
    {R_cur H_cur k_e0 k_S k_l j_m : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1)
    (p₀ : OffLabel × ℕ)
    (hp0 : p₀ ∈ ((idxEq E L R_cur k_e0 1) ×ˢ dyadicIco k_S).filter (fun p =>
      p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧
      (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2))
    (hPm_act : mScale j_m ≤ 16 * (H_cur : ℝ) * max 1 (E / ((2 ^ k_e0 : ℕ) : ℝ))) :
    let q := Real.log Q / Real.log x
    let k := Real.log K / Real.log x
    let l := Real.log L / Real.log x
    let e := Real.log E / Real.log x
    let h := Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x
    ∃ r e0 s pm p : ℝ,
      0 ≤ r ∧ r ≤ k + l - q - e ∧ x ^ r ≤ (R_cur : ℝ) ∧ (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * x ^ r ∧
      0 ≤ e0 ∧ e0 ≤ e ∧ x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ) ∧ ((2 ^ k_e0 : ℕ) : ℝ) ≤ 2 * x ^ e0 ∧
      0 ≤ s ∧ s ≤ r + e0 ∧ x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) * x ^ (e - e0) ≤ max 1 (E / ((2 ^ k_e0 : ℕ) : ℝ)) ∧
      max 1 (E / ((2 ^ k_e0 : ℕ) : ℝ)) ≤ x ^ (e - e0) ∧
      0 ≤ pm ∧ pm ≤ h + (e - e0) ∧ (3 / 4 : ℝ) * x ^ pm ≤ mScale j_m ∧ mScale j_m ≤ x ^ pm ∧
      0 ≤ p ∧ p ≤ (r + 2 * e - e0) + l + ε / 1000 ∧ x ^ p = lScale k_l := by
  intro q k l e h
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
  have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
  set E₀ : ℕ := 2 ^ k_e0
  set S₀ : ℕ := 2 ^ k_S
  have hE0_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  have hS0_pos : (0 : ℝ) < (S₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_S 2 (by norm_num)
  set P_l : ℝ := lScale k_l
  set P_m : ℝ := mScale j_m
  have hPl1 : 1 ≤ P_l := one_le_lScale k_l
  have hPl_pos : 0 < P_l := lt_of_lt_of_le zero_lt_one hPl1
  have hPm_pos : 0 < P_m := mScale_pos j_m
  have hPm_ge : 3 / 4 ≤ P_m := mScale_ge j_m
  set L_uv : ℝ := max 1 (E / (E₀ : ℝ))
  have R := C.toLogRegime
  have he_nn := logRegime_e_nonneg R
  have hqe := logRegime_q_add_e_le R
  set r := min (Real.log (R_cur : ℝ) / Real.log x) (k + l - q - e)
  have hr_nn : 0 ≤ r := le_min (div_nonneg (Real.log_nonneg (by exact_mod_cast C.hR1)) hlx.le) (by linarith [R.hε_pos])
  have hr_hi : r ≤ k + l - q - e := min_le_right _ _
  have hR_lo_x : x ^ r ≤ (R_cur : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (min_le_left _ _)).trans_eq (rpow_log_div hx1 hRpos)
  have hR_hi_x : (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * x ^ r := by
    rcases le_total (Real.log (R_cur : ℝ) / Real.log x) (k + l - q - e) with hle | hgt
    · rw [show r = Real.log (R_cur : ℝ) / Real.log x from min_eq_left hle, rpow_log_div hx1 hRpos]; nlinarith
    · rw [show r = k + l - q - e from min_eq_right hgt]
      have hxpow : x ^ (k + l - q - e) = K * L / (Q * E) := by
        rw [Real.rpow_sub hxpos, Real.rpow_sub hxpos, Real.rpow_add hxpos,
          rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos, rpow_log_div hx1 C.Q_pos, rpow_log_div hx1 hEpos]; ring
      rw [hxpow]; exact C.hR_hi.trans_eq (by ring)
  have hE0_le_2E : (E₀ : ℝ) ≤ 2 * E := by
    have hp0_eq := (Finset.mem_product.mp (Finset.mem_filter.mp hp0).1).1
    obtain ⟨hval0, _, he0_m0, _, _⟩ := Finset.mem_filter.mp hp0_eq
    obtain ⟨_, he1_0, _, _, _, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval0
    obtain ⟨hmb0, _⟩ := Finset.mem_filter.mp hval0
    obtain ⟨_, h2⟩ := Finset.mem_product.mp hmb0
    obtain ⟨he1_m0, _⟩ := Finset.mem_product.mp h2
    have h1 : E₀ ≤ p₀.1.2.1 := (Finset.mem_Ico.mp he0_m0).1.trans (Nat.gcd_le_left _ he1_0)
    exact (Nat.cast_le.mpr h1).trans ((Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m0).1).2).trans (Nat.floor_le (by positivity)))
  set e0 := min (Real.log (E₀ : ℝ) / Real.log x) e
  have he0_nn : 0 ≤ e0 := le_min (div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num))) hlx.le) he_nn
  have he0_hi : e0 ≤ e := min_le_right _ _
  have hE0_lo_x : x ^ e0 ≤ (E₀ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (min_le_left _ _)).trans_eq (rpow_log_div hx1 hE0_pos)
  have hE0_hi_x : (E₀ : ℝ) ≤ 2 * x ^ e0 := by
    rcases le_total (Real.log (E₀ : ℝ) / Real.log x) e with hle | hgt
    · rw [show e0 = Real.log (E₀ : ℝ) / Real.log x from min_eq_left hle, rpow_log_div hx1 hE0_pos]; linarith
    · rw [show e0 = e from min_eq_right hgt, rpow_log_div hx1 hEpos]; exact hE0_le_2E
  set s := min (Real.log (S₀ : ℝ) / Real.log x) (r + e0)
  have hs_nn : 0 ≤ s := le_min (div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k_S 2 (by norm_num))) hlx.le) (by linarith)
  have hs_hi : s ≤ r + e0 := min_le_right _ _
  have hS0_lo_x : x ^ s ≤ (S₀ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (min_le_left _ _)).trans_eq (rpow_log_div hx1 hS0_pos)
  have hLuv_hi_x : L_uv ≤ x ^ (e - e0) := by
    have h1 : 1 ≤ x ^ (e - e0) := Real.one_le_rpow hx1.le (by linarith)
    have h2 : E / (E₀ : ℝ) ≤ x ^ (e - e0) := by
      rw [Real.rpow_sub hxpos, rpow_log_div hx1 hEpos]
      exact div_le_div_of_nonneg_left hEpos.le (Real.rpow_pos_of_pos hxpos e0) hE0_lo_x
    exact max_le h1 h2
  have hLuv_lo_x : (1 / 2 : ℝ) * x ^ (e - e0) ≤ L_uv := by
    refine le_trans ?_ (le_max_right 1 (E / (E₀ : ℝ)))
    rw [Real.rpow_sub hxpos, rpow_log_div hx1 hEpos]
    calc (1 / 2 : ℝ) * (E / x ^ e0) = E / (2 * x ^ e0) := by ring
      _ ≤ E / (E₀ : ℝ) := div_le_div_of_nonneg_left hEpos.le hE0_pos hE0_hi_x
  have hxh_eq : x ^ h = 64 * (a.natAbs : ℝ) * (H_cur : ℝ) := rpow_log_div hx1 (by positivity)
  have hPm_hi_all : P_m ≤ x ^ (h + (e - e0)) := by
    rw [Real.rpow_add hxpos, hxh_eq]
    have h16 : 16 * (H_cur : ℝ) ≤ 64 * (a.natAbs : ℝ) * (H_cur : ℝ) := by nlinarith
    have hLuv_nn : 0 ≤ L_uv := zero_le_one.trans (le_max_left _ _)
    exact hPm_act.trans (mul_le_mul h16 hLuv_hi_x hLuv_nn (by positivity))
  set pm := min (max 0 (Real.log P_m / Real.log x)) (h + (e - e0))
  have hpm_nn : 0 ≤ pm := le_min (le_max_left _ _) (by linarith [R.hh_nn])
  have hpm_hi : pm ≤ h + (e - e0) := min_le_right _ _
  have hPm_lo_x : (3 / 4 : ℝ) * x ^ pm ≤ P_m := by
    rcases le_total 1 P_m with hge1 | hlt1
    · have hlog_nn : 0 ≤ Real.log P_m / Real.log x := div_nonneg (Real.log_nonneg hge1) hlx.le
      have h1 : x ^ pm ≤ P_m :=
        (Real.rpow_le_rpow_of_exponent_le hx1.le ((min_le_left _ _).trans_eq (max_eq_right hlog_nn))).trans_eq
          (rpow_log_div hx1 hPm_pos)
      linarith [Real.rpow_pos_of_pos hxpos pm]
    · have hlog_np : Real.log P_m / Real.log x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hPm_pos.le hlt1) hlx.le
      have hpm0 : pm = 0 := le_antisymm ((min_le_left _ _).trans_eq (max_eq_left hlog_np)) hpm_nn
      rw [hpm0, Real.rpow_zero, mul_one]; exact hPm_ge
  have hPm_hi_x : P_m ≤ x ^ pm := by
    rcases le_total (max 0 (Real.log P_m / Real.log x)) (h + (e - e0)) with hle | hgt
    · rw [show pm = max 0 (Real.log P_m / Real.log x) from min_eq_left hle]
      exact (rpow_log_div hx1 hPm_pos).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_right _ _))
    · rw [show pm = h + (e - e0) from min_eq_right hgt]; exact hPm_hi_all
  set p := Real.log P_l / Real.log x
  have hp_nn : 0 ≤ p := div_nonneg (Real.log_nonneg hPl1) hlx.le
  have hPl_eq : x ^ p = P_l := rpow_log_div hx1 hPl_pos
  have hp_hi : p ≤ (r + 2 * e - e0) + l + ε / 1000 := by
    have hPl_ub : P_l ≤ x ^ ((r + 2 * e - e0) + l + ε / 1000) := by
      set M_cut := 40 * (R_cur : ℝ) * E ^ 2 / (E₀ : ℝ) * L * x ^ (ε / 2000)
      have hpow : ((2 ^ k_l : ℕ) : ℝ) ≤ 2 * M_cut := by
        have hM_ge1 : 1 ≤ M_cut := by
          have hxe : 1 ≤ x ^ (ε / 2000) := Real.one_le_rpow hx1.le (by linarith only [C.hε])
          have hRL : 1 ≤ (R_cur : ℝ) * (L * x ^ (ε / 2000)) :=
            one_le_mul_of_one_le_of_one_le (by exact_mod_cast C.hR1) (one_le_mul_of_one_le_of_one_le C.L1 hxe)
          have hE1 := C.E1
          dsimp only [M_cut]; rw [mul_assoc, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hE0_pos]
          have h40 : 2 * E ≤ 40 * E ^ 2 := by nlinarith only [hE1]
          calc 1 * (E₀ : ℝ) ≤ 2 * E := by linarith only [hE0_le_2E]
            _ ≤ 40 * E ^ 2 := h40
            _ ≤ (40 * E ^ 2) * ((R_cur : ℝ) * (L * x ^ (ε / 2000))) := le_mul_of_one_le_right (by positivity) hRL
            _ = 40 * ((R_cur : ℝ) * E ^ 2) * (L * x ^ (ε / 2000)) := by ring
        have hfl0 : ⌊M_cut⌋₊ ≠ 0 :=
          Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by exact_mod_cast hM_ge1)))
        have hk1 : 2 ^ k_l ≤ 2 * ⌊M_cut⌋₊ := by
          have h1 : 2 ^ k_l ≤ 2 ^ (Nat.log 2 ⌊M_cut⌋₊ + 1) := Nat.pow_le_pow_right (by norm_num) hkl
          have h2 := Nat.pow_log_le_self 2 hfl0
          rw [pow_succ'] at h1; omega
        have hfl_le : (⌊M_cut⌋₊ : ℝ) ≤ M_cut := Nat.floor_le (zero_le_one.trans hM_ge1)
        calc ((2 ^ k_l : ℕ) : ℝ) ≤ ((2 * ⌊M_cut⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hk1
          _ = 2 * (⌊M_cut⌋₊ : ℝ) := by push_cast; rfl
          _ ≤ 2 * M_cut := by linarith only [hfl_le]
      have hxa : 1280 * (a.natAbs : ℝ) ≤ x ^ (ε / 2000) := by
        have h1 : 1280 * (a.natAbs : ℝ) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) := by
          have hm1 : (1 : ℝ) ≤ max 1 (1 / c₁) := le_max_left _ _
          have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
          nlinarith only [hm1, ha_nn]
        exact h1.trans C.hx_a
      calc P_l ≤ 2 * ((2 ^ k_l : ℕ) : ℝ) := lScale_le k_l
        _ ≤ 4 * M_cut := by linarith
        _ = 160 * (R_cur : ℝ) * E ^ 2 / (E₀ : ℝ) * L * x ^ (ε / 2000) := by dsimp only [M_cut]; ring
        _ ≤ 160 * (8 * (a.natAbs : ℝ) * x ^ r) * E ^ 2 / x ^ e0 * L * x ^ (ε / 2000) := by gcongr
        _ = (1280 * (a.natAbs : ℝ)) * (x ^ r * (x ^ e) ^ 2 / x ^ e0 * x ^ l * x ^ (ε / 2000)) := by
            rw [rpow_log_div hx1 hEpos, rpow_log_div hx1 hLpos]; ring
        _ ≤ x ^ (ε / 2000) * (x ^ r * (x ^ e) ^ 2 / x ^ e0 * x ^ l * x ^ (ε / 2000)) := by gcongr
        _ = x ^ ((r + 2 * e - e0) + l + ε / 1000) := by
            rw [show (x ^ e) ^ 2 = x ^ (2 * e) by rw [← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
              ← Real.rpow_add hxpos, ← Real.rpow_sub hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
              ← Real.rpow_add hxpos]
            congr 1; ring
    have h1 := Real.log_le_log hPl_pos hPl_ub
    rw [Real.log_rpow hxpos] at h1
    exact (div_le_iff₀ hlx).mpr h1
  exact ⟨r, e0, s, pm, p, hr_nn, hr_hi, hR_lo_x, hR_hi_x, he0_nn, he0_hi, hE0_lo_x, hE0_hi_x,
    hs_nn, hs_hi, hS0_lo_x, hLuv_lo_x, hLuv_hi_x, hpm_nn, hpm_hi, hPm_lo_x, hPm_hi_x, hp_nn, hp_hi, hPl_eq⟩


private lemma stageB_eq_spectral_step {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 k_S k_l j_m : ℕ} (σ_pos ρ_pos : Bool) {ω : ℝ}
    {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w)
    {r e0 s pm p : ℝ}
    (hr_hi : r ≤ Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x)
    (hR_lo_x : x ^ r ≤ (R_cur : ℝ)) (hR_hi_x : (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * x ^ r)
    (he0_nn : 0 ≤ e0) (he0_hi : e0 ≤ Real.log E / Real.log x)
    (hE0_lo_x : x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ)) (hE0_hi_x : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 2 * x ^ e0)
    (hS0_lo_x : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ))
    (hLuv_lo_x : (1 / 2 : ℝ) * x ^ (Real.log E / Real.log x - e0) ≤ max 1 (E / ((2 ^ k_e0 : ℕ) : ℝ)))
    (hpm_nn : 0 ≤ pm) (hpm_hi : pm ≤ Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x + (Real.log E / Real.log x - e0))
    (hPm_lo_x : (3 / 4 : ℝ) * x ^ pm ≤ mScale j_m) (hPm_hi_x : mScale j_m ≤ x ^ pm)
    (hp_nn : 0 ≤ p) (hp_hi : p ≤ (r + 2 * (Real.log E / Real.log x) - e0) + Real.log L / Real.log x + ε / 1000)
    (hPl_eq : x ^ p = lScale k_l) :
    let IdxEqDyad : Finset (OffLabel × ℕ) :=
      ((idxEq E L R_cur k_e0 1) ×ˢ dyadicIco k_S).filter (fun p =>
        p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧
        (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2)
    let k := Real.log K / Real.log x
    let l := Real.log L / Real.log x
    let e := Real.log E / Real.log x
    let h := Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x
    let b := r + 2 * e - e0
    let r2 := l + 2 * (e - e0)
    let mlev := r2 + s
    let l_uv := e - e0
    let idx := b + l
    let Y_exp := (k + l) + r2 / 2 - (p + pm) / 2
    let z1 := max 0 (mlev - p)
    let z2 := max 0 (mlev - pm)
    let g_exp := max 0 ((2 * Y_exp - z1 - z2) / 4)
    let B_min := (1 / 4 : ℝ) * x ^ b
    let C_scale := 3 * (K * L) * x ^ (r2 / 2)
    let M_lev := (1 / 16 : ℝ) * x ^ mlev
    let Y_max := x ^ (10 : ℝ)
    let G_val := 8 * (a.natAbs : ℝ) * x ^ g_exp
    let E_A := 1024 * (a.natAbs : ℝ) * T * x ^ (idx + p)
    let E_B := 400 * positiveBudget ^ 4 * (512 * (a.natAbs : ℝ) * T * x ^ idx) * (x ^ h) ^ 2 * (3 * x ^ (max 0 (h - l_uv)))
    let E_M1 := 100000000 * (1 + lScale k_l / M_lev) * E_A
    let E_M2 := 100000000 * (1 + ((a'.natAbs : ℝ) * mScale j_m) / M_lev) * E_B
    ‖∑ q ∈ IdxEqDyad,
      ((ArithmeticFunction.moebius q.2 : ℂ) *
        (w_rel q.1.1 q.1.2.1 q.1.2.2.2.1 * star (w_rel q.1.1 q.1.2.2.1 q.1.2.2.2.2))) *
      stageBSlicedSum σ_pos ρ_pos q.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
        (B_crt q.1.1 q.1.2.1 q.1.2.2.1)
        (mu_crt q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
          (e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2)
          (e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2))‖ ≤
      (40 * M_w ^ 2 * K / (B_min * (K * L))) *
        ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
          (Real.sqrt ((1 + lScale k_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * mScale j_m) / M_lev) * E_B) +
           G_val * Real.sqrt (Real.exp 301000 * (1 + lScale k_l / M_lev) * E_A + E_M1) *
               Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * mScale j_m) / M_lev) * E_B + E_M2))) := by
  intro IdxEqDyad k l e h b r2 mlev l_uv idx Y_exp z1 z2 g_exp B_min C_scale M_lev Y_max G_val E_A E_B E_M1 E_M2
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr C.ha
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
  have ha'_pos : 0 < a'.natAbs := Int.natAbs_pos.mpr C.ha'
  have ha'1 : (1 : ℝ) ≤ (a'.natAbs : ℝ) := by exact_mod_cast ha'_pos
  have ha'_le : (a'.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast C.ha'_le
  have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one C.hT1
  set E₀ : ℕ := 2 ^ k_e0
  have hE0_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  set P_l : ℝ := lScale k_l
  set P_m : ℝ := mScale j_m
  have hPl1 : 1 ≤ P_l := one_le_lScale k_l
  have hPl_pos : 0 < P_l := lt_of_lt_of_le zero_lt_one hPl1
  have hPm_pos : 0 < P_m := mScale_pos j_m
  set L_uv : ℝ := max 1 (E / (E₀ : ℝ))
  have R := C.toLogRegime
  have hxh_eq : x ^ h = 64 * (a.natAbs : ℝ) * (H_cur : ℝ) := rpow_log_div hx1 (by positivity)
  have hY_lo_exp := logRegime_Y_lo_eq R hr_hi he0_hi hpm_hi hp_hi
  have hitem_props : ∀ item ∈ IdxEqDyad,
      0 < item.2 ∧ 0 < B_crt item.1.1 item.1.2.1 item.1.2.2.1 ∧
      1 < r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 ∧
      (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2).Coprime item.2 ∧
      (1 / 4 : ℝ) * x ^ b ≤ (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) ∧
      (1 / 16 : ℝ) * x ^ r2 ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ∧
      (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 8 * x ^ r2 ∧
      x ^ s ≤ (item.2 : ℝ) :=
    fun item hitem => stageB_eq_item_props C hR_lo_x hE0_lo_x hE0_hi_x hS0_lo_x item hitem
  have hY_lo_all : ∀ item ∈ IdxEqDyad,
      100 * Real.exp 6 ≤ spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2) item.2
        ((K * L) / (item.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) := by
    intro item hitem
    obtain ⟨hS_p, _, _, _, _, hr2_lo, _, _⟩ := hitem_props item hitem
    have hSR : (0 : ℝ) < (item.2 : ℝ) := by exact_mod_cast hS_p
    unfold spectralHeight
    rw [mul_assoc, mul_div_cancel₀ _ hSR.ne']
    have hsq_r2 : (1 / 4 : ℝ) * x ^ (r2 / 2) ≤ Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hr2_lo
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow (x ^ r2), ← Real.rpow_mul hxpos.le, show r2 * (1 / 2 : ℝ) = r2 / 2 by ring] at h1
      exact h1
    have hsq_pq : Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m)) ≤ Real.sqrt (a.natAbs : ℝ) * x ^ ((p + pm) / 2) := by
      calc Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m))
          ≤ Real.sqrt (x ^ p * ((a.natAbs : ℝ) * x ^ pm)) := by gcongr; rw [hPl_eq]
        _ = Real.sqrt ((a.natAbs : ℝ) * x ^ (p + pm)) := by rw [Real.rpow_add hxpos]; congr 1; ring
        _ = Real.sqrt (a.natAbs : ℝ) * x ^ ((p + pm) / 2) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (x ^ (p + pm)), ← Real.rpow_mul hxpos.le,
              show (p + pm) * (1 / 2 : ℝ) = (p + pm) / 2 by ring]
    have hKL_eq : K * L = x ^ (k + l) := by
      rw [Real.rpow_add hxpos, rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos]
    have hY_ge : x ^ Y_exp / (16 * Real.pi * Real.sqrt (a.natAbs : ℝ)) ≤
        Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (K * L) /
          (4 * Real.pi * Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m))) := by
      calc x ^ Y_exp / (16 * Real.pi * Real.sqrt (a.natAbs : ℝ))
          = ((1 / 4 : ℝ) * x ^ (r2 / 2) * x ^ (k + l)) / (4 * Real.pi * (Real.sqrt (a.natAbs : ℝ) * x ^ ((p + pm) / 2))) := by
            dsimp only [Y_exp]; rw [Real.rpow_sub hxpos, Real.rpow_add hxpos (k + l) (r2 / 2)]
            field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < (a.natAbs : ℝ) by positivity)).ne',
              (Real.rpow_pos_of_pos hxpos ((p + pm) / 2)).ne']
            ring
        _ ≤ Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (K * L) /
              (4 * Real.pi * Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m))) := by
            rw [hKL_eq]
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hsq_r2 (by positivity))
              (by positivity) (mul_le_mul_of_nonneg_left hsq_pq (by positivity))
    refine le_trans ?_ hY_ge
    rw [le_div_iff₀ (by positivity)]
    calc (100 * Real.exp 6) * (16 * Real.pi * Real.sqrt (a.natAbs : ℝ))
        ≤ 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) := by
          have hnn : 0 ≤ Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) := by positivity
          linarith only [hnn]
      _ ≤ x ^ ((2 : ℝ) / 5) := C.hx_Y
      _ ≤ x ^ Y_exp := Real.rpow_le_rpow_of_exponent_le hx1.le hY_lo_exp
  have hY_le_xY : ∀ item ∈ IdxEqDyad,
      spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2) item.2
        ((K * L) / (item.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ≤ x ^ Y_exp := by
    intro item hitem
    obtain ⟨hS_p, _, _, _, _, _, hr2_hi, _⟩ := hitem_props item hitem
    have hSR : (0 : ℝ) < (item.2 : ℝ) := by exact_mod_cast hS_p
    unfold spectralHeight
    rw [mul_assoc, mul_div_cancel₀ _ hSR.ne']
    have hsq_r2 : Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 3 * x ^ (r2 / 2) := by
      have h1 := Real.sqrt_le_sqrt hr2_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ r2), ← Real.rpow_mul hxpos.le,
        show r2 * (1 / 2 : ℝ) = r2 / 2 by ring] at h1
      have hsq8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right hsq8 (by positivity))
    have hsq_pq : (1 / 2 : ℝ) * x ^ ((p + pm) / 2) ≤ Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m)) := by
      have h1 : (1 / 4 : ℝ) * x ^ (p + pm) ≤ P_l * ((a'.natAbs : ℝ) * P_m) := by
        rw [Real.rpow_add hxpos, hPl_eq]
        have hpm1 : (1 / 4 : ℝ) * x ^ pm ≤ (a'.natAbs : ℝ) * P_m := by
          have hpm_a : (3 / 4 : ℝ) * x ^ pm ≤ 1 * P_m := by linarith only [hPm_lo_x]
          have hpm_b : 1 * P_m ≤ (a'.natAbs : ℝ) * P_m := mul_le_mul_of_nonneg_right ha'1 hPm_pos.le
          linarith only [hpm_a, hpm_b, Real.rpow_pos_of_pos hxpos pm]
        calc (1 / 4 : ℝ) * (P_l * x ^ pm) = P_l * ((1 / 4 : ℝ) * x ^ pm) := by ring
          _ ≤ P_l * ((a'.natAbs : ℝ) * P_m) := mul_le_mul_of_nonneg_left hpm1 hPl_pos.le
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow (x ^ (p + pm)), ← Real.rpow_mul hxpos.le, show (p + pm) * (1 / 2 : ℝ) = (p + pm) / 2 by ring] at h2
      exact h2
    have hKL_eq : K * L = x ^ (k + l) := by
      rw [Real.rpow_add hxpos, rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos]
    have hpi : (3 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    calc Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (K * L) /
            (4 * Real.pi * Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m)))
        ≤ (3 * x ^ (r2 / 2) * x ^ (k + l)) / (4 * Real.pi * ((1 / 2 : ℝ) * x ^ ((p + pm) / 2))) := by
          rw [hKL_eq]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hsq_r2 (by positivity))
            (by positivity) (mul_le_mul_of_nonneg_left hsq_pq (by positivity))
      _ = (3 / (2 * Real.pi)) * x ^ Y_exp := by
          dsimp only [Y_exp]; rw [Real.rpow_sub hxpos, Real.rpow_add hxpos (k + l) (r2 / 2)]
          field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos hxpos ((p + pm) / 2)).ne']; ring
      _ ≤ 1 * x ^ Y_exp := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hpi) (by positivity)
      _ = x ^ Y_exp := one_mul _
  have hY_le_10 : Y_exp ≤ 10 := by
    have hkl_le : k + l ≤ 1 := by
      have h1 := Real.log_le_log (mul_pos hKpos hLpos) C.KL_le_x
      rw [Real.log_mul hKpos.ne' hLpos.ne'] at h1
      dsimp only [k, l]; rw [← add_div]; exact (div_le_one hlx).mpr h1
    have he_le : e ≤ 1 := by
      dsimp only [e]; exact (div_le_one hlx).mpr (Real.log_le_log hEpos C.E_le_x)
    dsimp only [Y_exp, r2]; linarith only [hkl_le, he_le, R.hl_lo, R.hl_le_k, R.hε_pos, he0_nn, hp_nn, hpm_nn]
  have hY_hi_all : ∀ item ∈ IdxEqDyad,
      spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2) item.2
        ((K * L) / (item.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ≤ Y_max := fun item hitem =>
    (hY_le_xY item hitem).trans (Real.rpow_le_rpow_of_exponent_le hx1.le hY_le_10)
  have hmod_lo : ∀ item ∈ IdxEqDyad,
      M_lev ≤ ((r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 : ℕ) : ℝ) := by
    intro item hitem
    obtain ⟨_, _, _, _, _, hr2_lo, _, hS_lo⟩ := hitem_props item hitem
    rw [Nat.cast_mul]; dsimp only [M_lev, mlev]; rw [Real.rpow_add hxpos]
    calc (1 / 16 : ℝ) * (x ^ r2 * x ^ s) = ((1 / 16 : ℝ) * x ^ r2) * x ^ s := by ring
      _ ≤ _ := mul_le_mul hr2_lo hS_lo (by positivity) (by positivity)
  have hC_hi : ∀ item ∈ IdxEqDyad,
      Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) *
        (item.2 : ℝ) * ((K * L) / (item.2 : ℝ)) ≤ C_scale := by
    intro item hitem
    obtain ⟨hS_p, _, _, _, _, _, hr2_hi, _⟩ := hitem_props item hitem
    have hSR : (0 : ℝ) < (item.2 : ℝ) := by exact_mod_cast hS_p
    rw [mul_assoc, mul_div_cancel₀ _ hSR.ne']
    have hsq_r2 : Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 3 * x ^ (r2 / 2) := by
      have h1 := Real.sqrt_le_sqrt hr2_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ r2), ← Real.rpow_mul hxpos.le,
        show r2 * (1 / 2 : ℝ) = r2 / 2 by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (by positivity))
    dsimp only [C_scale]
    calc Real.sqrt _ * (K * L) ≤ (3 * x ^ (r2 / 2)) * (K * L) := mul_le_mul_of_nonneg_right hsq_r2 (by positivity)
      _ = 3 * (K * L) * x ^ (r2 / 2) := by ring
  let Z₁_fn : OffLabel × ℕ → ℝ := fun item =>
    max 1 (((r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 : ℕ) : ℝ) / P_l)
  let Z₂_fn : OffLabel × ℕ → ℝ := fun item =>
    max 1 (((r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 : ℕ) : ℝ) / ((a'.natAbs : ℝ) * P_m))
  have hscale : ∀ item ∈ IdxEqDyad,
      spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2) item.2
        ((K * L) / (item.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ^ 2 ≤ G_val ^ 4 * (Z₁_fn item * Z₂_fn item) := by
    intro item hitem
    have hZ1_lo : (1 / 16 : ℝ) * x ^ z1 ≤ Z₁_fn item := by
      dsimp only [Z₁_fn, z1]
      rcases le_total 0 (mlev - p) with hge | hlt
      · rw [max_eq_right hge]
        refine le_trans ?_ (le_max_right 1 _)
        rw [Real.rpow_sub hxpos, hPl_eq]
        exact (div_le_div_of_nonneg_right (hmod_lo item hitem) hPl_pos.le).trans_eq' (by dsimp only [M_lev]; ring)
      · rw [max_eq_left hlt, Real.rpow_zero, mul_one]; exact (by norm_num : (1 / 16 : ℝ) ≤ 1).trans (le_max_left _ _)
    have hZ2_lo : (1 / (16 * (a.natAbs : ℝ))) * x ^ z2 ≤ Z₂_fn item := by
      dsimp only [Z₂_fn, z2]
      rcases le_total 0 (mlev - pm) with hge | hlt
      · rw [max_eq_right hge]
        refine le_trans ?_ (le_max_right 1 _)
        rw [Real.rpow_sub hxpos]
        have hden : (a'.natAbs : ℝ) * P_m ≤ (a.natAbs : ℝ) * x ^ pm := mul_le_mul ha'_le hPm_hi_x hPm_pos.le (Nat.cast_nonneg _)
        calc (1 / (16 * (a.natAbs : ℝ))) * (x ^ mlev / x ^ pm)
            = M_lev / ((a.natAbs : ℝ) * x ^ pm) := by dsimp only [M_lev]; ring
          _ ≤ ((r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 : ℕ) : ℝ) / ((a'.natAbs : ℝ) * P_m) :=
              div_le_div₀ (by positivity) (hmod_lo item hitem) (by positivity) hden
      · rw [max_eq_left hlt, Real.rpow_zero, mul_one]
        exact ((div_le_one (by positivity)).mpr (by linarith only [ha1])).trans (le_max_left _ _)
    have hY_sq : spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2) item.2
        ((K * L) / (item.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ^ 2 ≤ x ^ (2 * Y_exp) := by
      calc _ ≤ (x ^ Y_exp) ^ 2 := pow_le_pow_left₀ (by unfold spectralHeight; positivity) (hY_le_xY item hitem) 2
        _ = x ^ (2 * Y_exp) := by rw [← Real.rpow_natCast (x ^ Y_exp) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring
    have hG4 : 256 * (a.natAbs : ℝ) * x ^ (2 * Y_exp - z1 - z2) ≤ G_val ^ 4 := by
      have ha4 : 256 * (a.natAbs : ℝ) ≤ (8 * (a.natAbs : ℝ)) ^ 4 := by
        have h1 : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ 4 := by
          calc (a.natAbs : ℝ) = (a.natAbs : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (a.natAbs : ℝ) ^ 4 := pow_le_pow_right₀ ha1 (by decide)
        rw [mul_pow]; linarith only [h1, ha1]
      have hx4 : x ^ (2 * Y_exp - z1 - z2) ≤ (x ^ g_exp) ^ 4 := by
        rw [← Real.rpow_natCast (x ^ g_exp) 4, ← Real.rpow_mul hxpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by dsimp only [g_exp]; push_cast; linarith only [le_max_right (0 : ℝ) ((2 * Y_exp - z1 - z2) / 4)])
      dsimp only [G_val]; rw [mul_pow]; exact mul_le_mul ha4 hx4 (by positivity) (by positivity)
    calc spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2) item.2
          ((K * L) / (item.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ^ 2 ≤ x ^ (2 * Y_exp) := hY_sq
      _ = (256 * (a.natAbs : ℝ) * x ^ (2 * Y_exp - z1 - z2)) *
            (((1 / 16 : ℝ) * x ^ z1) * ((1 / (16 * (a.natAbs : ℝ))) * x ^ z2)) := by
          rw [show (2 * Y_exp - z1 - z2) = 2 * Y_exp - (z1 + z2) by ring, Real.rpow_sub hxpos, Real.rpow_add hxpos]
          have ha_pos_r : (0 : ℝ) < (a.natAbs : ℝ) := Nat.cast_pos.mpr ha_pos
          field_simp [ha_pos_r.ne', (Real.rpow_pos_of_pos hxpos z1).ne', (Real.rpow_pos_of_pos hxpos z2).ne']; ring
      _ ≤ G_val ^ 4 * (Z₁_fn item * Z₂_fn item) :=
          mul_le_mul hG4 (mul_le_mul hZ1_lo hZ2_lo (by positivity) (by positivity)) (by positivity) (by positivity)
  have hcard_1 : ((idxEq E L R_cur k_e0 1).card : ℝ) ≤ 512 * (a.natAbs : ℝ) * x ^ idx := by
    have hc := card_idxEq_le (E := E) (L := L) (R_cur := R_cur) (k_e0 := k_e0) (S := 1) C.E1 C.L1 C.hR1 one_pos
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, mul_one, div_one] at hc
    refine hc.trans ?_
    have hidx_eq : x ^ idx = x ^ r * E ^ 2 / x ^ e0 * L := by
      dsimp only [idx, b]; rw [Real.rpow_add hxpos, Real.rpow_sub hxpos, Real.rpow_add hxpos,
        show x ^ (2 * e) = (x ^ e) ^ 2 by rw [← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
        rpow_log_div hx1 hEpos, rpow_log_div hx1 hLpos]
    rw [hidx_eq]
    calc 32 * ((R_cur : ℝ) * (E₀ : ℝ)) * (E / (E₀ : ℝ)) ^ 2 * L
        = 32 * (R_cur : ℝ) * E ^ 2 / (E₀ : ℝ) * L := by field_simp [hE0_pos.ne']
      _ ≤ 32 * (8 * (a.natAbs : ℝ) * x ^ r) * E ^ 2 / x ^ e0 * L := by gcongr
      _ = 256 * (a.natAbs : ℝ) * (x ^ r * E ^ 2 / x ^ e0 * L) := by ring
      _ ≤ 512 * (a.natAbs : ℝ) * (x ^ r * E ^ 2 / x ^ e0 * L) := by
          have hnn : 0 ≤ (a.natAbs : ℝ) * (x ^ r * E ^ 2 / x ^ e0 * L) := by positivity
          linarith only [hnn]
  have hcard_dyad : (IdxEqDyad.card : ℝ) ≤ 512 * (a.natAbs : ℝ) * T * x ^ idx := by
    have h1 := dyad_S_sum_le C (idxEq E L R_cur k_e0 1) (fun _ h => (Finset.mem_filter.mp h).1)
      (fun p => (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (k_S := k_S)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hcard_1 (by linarith only [C.hT1])).trans_eq (by ring))
  have hEA : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10,
      (∑ item ∈ IdxEqDyad, ∑ m ∈ DIMellin.frequencyWindow P_l,
        ‖Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
          (((mu_crt item.1.1 item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) /
              (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ)) -
            K * y / ((B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) * (K * L))))‖ ^ 2) ≤ E_A := by
    intro y _
    have hfw : ((DIMellin.frequencyWindow P_l).card : ℝ) ≤ 2 * P_l := by
      have hsub : DIMellin.frequencyWindow P_l ⊆ Finset.Icc 1 ⌊2 * P_l⌋₊ := Finset.filter_subset _ _
      exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans (Nat.floor_le (by positivity))
    simp_rw [Additive.norm_phase, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only [E_A]; rw [Real.rpow_add hxpos, hPl_eq]
    calc (IdxEqDyad.card : ℝ) * ((DIMellin.frequencyWindow P_l).card : ℝ)
        ≤ (512 * (a.natAbs : ℝ) * T * x ^ idx) * (2 * P_l) := mul_le_mul hcard_dyad hfw (Nat.cast_nonneg _) (by positivity)
      _ = 1024 * (a.natAbs : ℝ) * T * (x ^ idx * P_l) := by ring
  have hEB : (∑ item ∈ IdxEqDyad, ∑ n ∈ DIMellin.frequencyWindow ((a'.natAbs : ℝ) * P_m),
      ‖offDiagGm a' ρ_pos H_cur ω P_m
        (e1p_crt item.1.2.1 item.1.2.2.1 * l2p_crt item.1.2.2.2.1 item.1.2.2.2.2)
        (e2p_crt item.1.2.1 item.1.2.2.1 * l1p_crt item.1.2.2.2.1 item.1.2.2.2.2) n‖ ^ 2) ≤ E_B := by
    have h1 := dyad_S_sum_le C (idxEq E L R_cur k_e0 1) (fun _ h => (Finset.mem_filter.mp h).1)
      (fun p => (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2)
      (fun lbl => ∑ n ∈ DIMellin.frequencyWindow ((a'.natAbs : ℝ) * P_m),
        ‖offDiagGm a' ρ_pos H_cur ω P_m
          (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
          (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2) n‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (k_S := k_S)
    have heb := eb_eq_bound C.ha' ρ_pos C.E1 C.L1 C.hR1 C.hH1 ω P_m (k_e0 := k_e0) (S := 1)
    have hH_le_xh : (H_cur : ℝ) ≤ x ^ h := by rw [hxh_eq]; nlinarith only [ha1, hH1R]
    have hratio : 1 + (H_cur : ℝ) / L_uv ≤ 3 * x ^ (max 0 (h - l_uv)) := by
      have h1' : (H_cur : ℝ) / L_uv ≤ 2 * x ^ (h - l_uv) := by
        rw [Real.rpow_sub hxpos]
        calc (H_cur : ℝ) / L_uv ≤ x ^ h / ((1 / 2 : ℝ) * x ^ l_uv) :=
              div_le_div₀ (by positivity) hH_le_xh (by positivity) hLuv_lo_x
          _ = 2 * (x ^ h / x ^ l_uv) := by ring
      have h2' : 1 ≤ x ^ (max 0 (h - l_uv)) := Real.one_le_rpow hx1.le (le_max_left _ _)
      have h3' : x ^ (h - l_uv) ≤ x ^ (max 0 (h - l_uv)) := Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_right _ _)
      linarith only [h1', h2', h3']
    refine h1.trans ((mul_le_mul_of_nonneg_left heb (by linarith only [C.hT1])).trans ?_)
    dsimp only [E_B]
    have hpb := positiveBudget_nonneg
    have hmul_inner : 400 * positiveBudget ^ 4 * ((idxEq E L R_cur k_e0 1).card : ℝ) * (H_cur : ℝ) ^ 2 * (1 + (H_cur : ℝ) / L_uv) ≤
        400 * positiveBudget ^ 4 * (512 * (a.natAbs : ℝ) * x ^ idx) * (x ^ h) ^ 2 * (3 * x ^ (max 0 (h - l_uv))) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcard_1 (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le_xh 2) (sq_nonneg _) (by positivity))
        hratio (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hmul_inner hTpos.le).trans_eq (by ring)
  exact stageB_family_spectral_bound_varS IdxEqDyad σ_pos ρ_pos
    Prod.snd (fun p => B_crt p.1.1 p.1.2.1 p.1.2.2.1)
    (fun p => mu_crt p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
    (fun p => r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
    (fun p hp => (hitem_props p hp).1) (fun p hp => (hitem_props p hp).2.1)
    (fun p hp => (hitem_props p hp).2.2.1) (fun p hp => (hitem_props p hp).2.2.2.1)
    (fun p => (ArithmeticFunction.moebius p.2 : ℂ) *
      (w_rel p.1.1 p.1.2.1 p.1.2.2.2.1 * star (w_rel p.1.1 p.1.2.2.1 p.1.2.2.2.2)))
    (fun p => offDiagGm a' ρ_pos H_cur ω P_m
      (e1p_crt p.1.2.1 p.1.2.2.1 * l2p_crt p.1.2.2.2.1 p.1.2.2.2.2)
      (e2p_crt p.1.2.1 p.1.2.2.1 * l1p_crt p.1.2.2.2.1 p.1.2.2.2.2))
    (mul_pos hKpos hLpos) hKpos hPl_pos (by positivity)
    (by dsimp only [B_min]; positivity) (sq_nonneg M_w)
    (by dsimp only [C_scale]; positivity) (Real.one_le_rpow hx1.le (by norm_num))
    (by dsimp only [G_val]; have hg1 : 1 ≤ x ^ g_exp := Real.one_le_rpow hx1.le (le_max_left _ _); nlinarith only [ha1, hg1])
    (by dsimp only [M_lev]; positivity) (by dsimp only [E_A]; positivity)
    (by have := positiveBudget_nonneg; dsimp only [E_B]; positivity)
    (by dsimp only [E_M1, E_A, M_lev]; positivity)
    (by have := positiveBudget_nonneg; dsimp only [E_M2, E_B, M_lev]; positivity)
    (fun p hp => (hitem_props p hp).2.2.2.2.1)
    (fun p _ => by
      rw [norm_mul, norm_mul, norm_star]
      have hmu : ‖(ArithmeticFunction.moebius p.2 : ℂ)‖ ≤ 1 := by
        by_cases hsf : Squarefree p.2
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · simp [ArithmeticFunction.moebius, hsf]
      exact (mul_le_of_le_one_left (by positivity) hmu).trans
        (by rw [sq]; exact mul_le_mul (hw _ _ _) (hw _ _ _) (norm_nonneg _) hMw))
    Z₁_fn Z₂_fn (fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    hY_lo_all hY_hi_all hmod_lo hC_hi hscale hEA hEB
    (fun y hy τ => fixed_surface_mass_l_twist_varS IdxEqDyad (σ_pos == ρ_pos) _ _
      (fun p hp => zero_lt_one.trans (hitem_props p hp).2.2.1) (fun p hp => (hitem_props p hp).1) _ hPl_pos
      (by dsimp only [M_lev]; positivity) hmod_lo (hEA y hy) τ)
    (fun τ => fixed_surface_mass_m_twist_varS IdxEqDyad _ _
      (fun p hp => zero_lt_one.trans (hitem_props p hp).2.2.1) (fun p hp => (hitem_props p hp).1) _
      (by positivity) (by dsimp only [M_lev]; positivity) hmod_lo hEB τ)


theorem stageB_block_eq_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 k_S k_l j_m : ℕ} (σ_pos ρ_pos : Bool) {ω : ℝ}
    {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1) :
    let IdxEqDyad : Finset (OffLabel × ℕ) :=
      ((idxEq E L R_cur k_e0 1) ×ˢ dyadicIco k_S).filter (fun p =>
        p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧
        (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2)
    (R_cur : ℝ) * ‖∑ p ∈ IdxEqDyad,
      ((ArithmeticFunction.moebius p.2 : ℂ) *
        (w_rel p.1.1 p.1.2.1 p.1.2.2.2.1 * star (w_rel p.1.1 p.1.2.2.1 p.1.2.2.2.2))) *
      stageBSlicedSum σ_pos ρ_pos p.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
        (B_crt p.1.1 p.1.2.1 p.1.2.2.1)
        (mu_crt p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
        (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
        (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
          (e1p_crt p.1.2.1 p.1.2.2.1 * l2p_crt p.1.2.2.2.1 p.1.2.2.2.2)
          (e2p_crt p.1.2.1 p.1.2.2.1 * l1p_crt p.1.2.2.2.1 p.1.2.2.2.2))‖ ≤
      stageBEqConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T * (1 + Real.log x) *
        K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 50) := by
  intro IdxEqDyad
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr C.ha
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
  have ha'_le : (a'.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast C.ha'_le
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one C.hT1
  have hlogx_nn : 0 ≤ Real.log x := hlx.le
  set E₀ : ℕ := 2 ^ k_e0
  have hE0_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  set P_l : ℝ := lScale k_l
  set P_m : ℝ := mScale j_m
  have hPl1 : 1 ≤ P_l := one_le_lScale k_l
  have hPl_pos : 0 < P_l := lt_of_lt_of_le zero_lt_one hPl1
  have hPm_pos : 0 < P_m := mScale_pos j_m
  set L_uv : ℝ := max 1 (E / (E₀ : ℝ))

  by_cases hne : IdxEqDyad.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero, mul_zero]
    have := stageBEqConst_nonneg; positivity
  by_cases hPm_act : P_m ≤ 16 * (H_cur : ℝ) * L_uv
  swap
  · push Not at hPm_act
    have hzero : (∑ p ∈ IdxEqDyad,
      ((ArithmeticFunction.moebius p.2 : ℂ) *
        (w_rel p.1.1 p.1.2.1 p.1.2.2.2.1 * star (w_rel p.1.1 p.1.2.2.1 p.1.2.2.2.2))) *
      stageBSlicedSum σ_pos ρ_pos p.2 (K * L) K P_l ((a'.natAbs : ℝ) * P_m)
        (B_crt p.1.1 p.1.2.1 p.1.2.2.1)
        (mu_crt p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
        (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
        (offDiagGm a' ρ_pos H_cur ω P_m
          (e1p_crt p.1.2.1 p.1.2.2.1 * l2p_crt p.1.2.2.2.1 p.1.2.2.2.2)
          (e2p_crt p.1.2.1 p.1.2.2.1 * l1p_crt p.1.2.2.2.1 p.1.2.2.2.2))) = 0 := Finset.sum_eq_zero fun p hp => by
      have hp_eq := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      obtain ⟨hval, hleq, he0_m, _, _⟩ := Finset.mem_filter.mp hp_eq
      obtain ⟨_, he1, he2, hl1_ge2, _, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval
      have hl1p1 : l1p_crt p.1.2.2.2.1 p.1.2.2.2.2 = 1 := by
        unfold l1p_crt; rw [hleq, Nat.gcd_self, Nat.div_self (by omega)]
      have hl2p1 : l2p_crt p.1.2.2.2.1 p.1.2.2.2.2 = 1 := by
        unfold l2p_crt; rw [hleq, Nat.gcd_self, Nat.div_self (by omega)]
      obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
      obtain ⟨_, h2⟩ := Finset.mem_product.mp hmb
      obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
      obtain ⟨he2_m, _⟩ := Finset.mem_product.mp h3
      have he1_hi : (p.1.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
      have he2_hi : (p.1.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
      have he0_lo : (E₀ : ℝ) ≤ (e0_crt p.1.2.1 p.1.2.2.1 : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp he0_m).1
      have hu_le : ((e1p_crt p.1.2.1 p.1.2.2.1 * l2p_crt p.1.2.2.2.1 p.1.2.2.2.2 : ℕ) : ℝ) ≤ 2 * L_uv := by
        rw [hl2p1, mul_one]
        have h1 : (E₀ : ℝ) * (e1p_crt p.1.2.1 p.1.2.2.1 : ℝ) ≤ 2 * E := by
          have hm : (e0_crt p.1.2.1 p.1.2.2.1 : ℝ) * (e1p_crt p.1.2.1 p.1.2.2.1 : ℝ) = (p.1.2.1 : ℝ) := by
            exact_mod_cast e0_mul_e1p _ _
          nlinarith only [hm, he0_lo, he1_hi, show (0 : ℝ) ≤ (e1p_crt p.1.2.1 p.1.2.2.1 : ℝ) from Nat.cast_nonneg _]
        have h2' : (e1p_crt p.1.2.1 p.1.2.2.1 : ℝ) ≤ 2 * (E / (E₀ : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hE0_pos]; linarith only [h1]
        exact h2'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      have hv_le : ((e2p_crt p.1.2.1 p.1.2.2.1 * l1p_crt p.1.2.2.2.1 p.1.2.2.2.2 : ℕ) : ℝ) ≤ 2 * L_uv := by
        rw [hl1p1, mul_one]
        have h1 : (E₀ : ℝ) * (e2p_crt p.1.2.1 p.1.2.2.1 : ℝ) ≤ 2 * E := by
          have hm : (e0_crt p.1.2.1 p.1.2.2.1 : ℝ) * (e2p_crt p.1.2.1 p.1.2.2.1 : ℝ) = (p.1.2.2.1 : ℝ) := by
            exact_mod_cast e0_mul_e2p _ _
          nlinarith only [hm, he0_lo, he2_hi, show (0 : ℝ) ≤ (e2p_crt p.1.2.1 p.1.2.2.1 : ℝ) from Nat.cast_nonneg _]
        have h2' : (e2p_crt p.1.2.1 p.1.2.2.1 : ℝ) ≤ 2 * (E / (E₀ : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hE0_pos]; linarith only [h1]
        exact h2'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      have hkill : 2 * (H_cur : ℝ) * max ((e1p_crt p.1.2.1 p.1.2.2.1 * l2p_crt p.1.2.2.2.1 p.1.2.2.2.2 : ℕ) : ℝ)
          ((e2p_crt p.1.2.1 p.1.2.2.1 * l1p_crt p.1.2.2.2.1 p.1.2.2.2.2 : ℕ) : ℝ) ≤ P_m := by
        have hmax : max _ _ ≤ 2 * L_uv := max_le hu_le hv_le
        have hH_nn : (0 : ℝ) ≤ (H_cur : ℝ) := Nat.cast_nonneg _
        have hLuv_nn : 0 ≤ L_uv := le_trans zero_le_one (le_max_left _ _)
        nlinarith only [hmax, hPm_act, hH_nn, hLuv_nn]
      rw [stageBSlicedSum_eq_zero_of_zero_gm _ _ _ _ _ _ _ _ _ _ _
        (offDiagGm_eq_zero_of_large_Pm C.ha' ρ_pos ω hPm_pos hkill), mul_zero]
    rw [hzero, norm_zero, mul_zero]; have := stageBEqConst_nonneg; positivity

  obtain ⟨p₀, hp0⟩ := hne
  have R := C.toLogRegime
  set k := Real.log K / Real.log x
  set l := Real.log L / Real.log x
  set e := Real.log E / Real.log x
  set h := Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x
  obtain ⟨r, e0, s, pm, p, hr_nn, hr_hi, hR_lo_x, hR_hi_x, he0_nn, he0_hi, hE0_lo_x, hE0_hi_x,
    hs_nn, hs_hi, hS0_lo_x, hLuv_lo_x, _hLuv_hi_x, hpm_nn, hpm_hi, hPm_lo_x, hPm_hi_x, hp_nn, hp_hi, hPl_eq⟩ :=
    stageB_eq_exponents C hkl p₀ hp0 hPm_act
  set b := r + 2 * e - e0
  set r2 := l + 2 * (e - e0)
  set mlev := r2 + s
  set l_uv := e - e0
  set idx := b + l
  set Y_exp := (k + l) + r2 / 2 - (p + pm) / 2
  set z1 := max 0 (mlev - p)
  set z2 := max 0 (mlev - pm)
  set g_exp := max 0 ((2 * Y_exp - z1 - z2) / 4)
  set s1 := max 0 (p - mlev) + (idx + p)
  set s2 := max 0 (pm - mlev) + (idx + 2 * h + max 0 (h - l_uv))
  have hB_exp := logRegime_B_eq R hr_nn hr_hi he0_nn he0_hi hs_nn hs_hi hpm_nn hpm_hi hp_nn hp_hi
  set B_min := (1 / 4 : ℝ) * x ^ b
  set C_scale := 3 * (K * L) * x ^ (r2 / 2)
  set M_lev := (1 / 16 : ℝ) * x ^ mlev
  set Y_max := x ^ (10 : ℝ)
  set G_val := 8 * (a.natAbs : ℝ) * x ^ g_exp
  set E_A := 1024 * (a.natAbs : ℝ) * T * x ^ (idx + p)
  set E_B := 400 * positiveBudget ^ 4 * (512 * (a.natAbs : ℝ) * T * x ^ idx) * (x ^ h) ^ 2 * (3 * x ^ (max 0 (h - l_uv)))
  set E_M1 := 100000000 * (1 + P_l / M_lev) * E_A
  set E_M2 := 100000000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B
  have hspec := stageB_eq_spectral_step σ_pos ρ_pos C hMw hw hr_hi hR_lo_x hR_hi_x he0_nn he0_hi
    hE0_lo_x hE0_hi_x hS0_lo_x hLuv_lo_x hpm_nn hpm_hi hPm_lo_x hPm_hi_x hp_nn hp_hi hPl_eq

  have h1P : 1 + P_l / M_lev ≤ 17 * x ^ (max 0 (p - mlev)) := by
    have h1 : P_l / M_lev = 16 * x ^ (p - mlev) := by
      dsimp only [M_lev]; rw [Real.rpow_sub hxpos, hPl_eq]; ring
    rw [h1]
    have h2 : 1 ≤ x ^ (max 0 (p - mlev)) := Real.one_le_rpow hx1.le (le_max_left _ _)
    have h3 : x ^ (p - mlev) ≤ x ^ (max 0 (p - mlev)) := Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_right _ _)
    linarith
  have h1Q : 1 + ((a'.natAbs : ℝ) * P_m) / M_lev ≤ 17 * (a.natAbs : ℝ) * x ^ (max 0 (pm - mlev)) := by
    have h1 : ((a'.natAbs : ℝ) * P_m) / M_lev ≤ 16 * (a.natAbs : ℝ) * x ^ (pm - mlev) := by
      dsimp only [M_lev]; rw [Real.rpow_sub hxpos]
      calc (a'.natAbs : ℝ) * P_m / ((1 / 16 : ℝ) * x ^ mlev)
          ≤ (a.natAbs : ℝ) * x ^ pm / ((1 / 16 : ℝ) * x ^ mlev) := by gcongr
        _ = 16 * (a.natAbs : ℝ) * (x ^ pm / x ^ mlev) := by ring
    have h2 : 1 ≤ (a.natAbs : ℝ) * x ^ (max 0 (pm - mlev)) :=
      one_le_mul_of_one_le_of_one_le ha1 (Real.one_le_rpow hx1.le (le_max_left _ _))
    have h3 : x ^ (pm - mlev) ≤ x ^ (max 0 (pm - mlev)) := Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_right _ _)
    have : 16 * (a.natAbs : ℝ) * x ^ (pm - mlev) ≤ 16 * (a.natAbs : ℝ) * x ^ (max 0 (pm - mlev)) := by gcongr
    linarith
  set U1 := (17 * 1024 * (a.natAbs : ℝ) * T) * x ^ s1
  set U2 := (17 * 400 * 512 * 3 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) ^ 2 * T) * x ^ s2
  have hA1_le : (1 + P_l / M_lev) * E_A ≤ U1 := by
    dsimp only [U1, E_A, s1]; rw [Real.rpow_add hxpos (max 0 (p - mlev)) (idx + p)]
    calc (1 + P_l / M_lev) * (1024 * (a.natAbs : ℝ) * T * x ^ (idx + p))
        ≤ (17 * x ^ (max 0 (p - mlev))) * (1024 * (a.natAbs : ℝ) * T * x ^ (idx + p)) := by gcongr
      _ = 17 * 1024 * (a.natAbs : ℝ) * T * (x ^ (max 0 (p - mlev)) * x ^ (idx + p)) := by ring
  have hB1_le : (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B ≤ U2 := by
    have hpb := positiveBudget_nonneg
    have hs2_eq : x ^ s2 = x ^ (max 0 (pm - mlev)) * x ^ idx * (x ^ h) ^ 2 * x ^ (max 0 (h - l_uv)) := by
      dsimp only [s2]
      rw [Real.rpow_add hxpos (max 0 (pm - mlev)), Real.rpow_add hxpos (idx + 2 * h),
        Real.rpow_add hxpos idx (2 * h),
        show x ^ (2 * h) = (x ^ h) ^ 2 by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; push_cast; ring]
      ring
    dsimp only [U2, E_B]; rw [hs2_eq]
    have hpb4 : positiveBudget ^ 4 ≤ positiveBudget ^ 4 + 1 := by linarith only []
    calc (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) *
            (400 * positiveBudget ^ 4 * (512 * (a.natAbs : ℝ) * T * x ^ idx) *
              (x ^ h) ^ 2 * (3 * x ^ (max 0 (h - l_uv))))
        ≤ (17 * (a.natAbs : ℝ) * x ^ (max 0 (pm - mlev))) *
            (400 * (positiveBudget ^ 4 + 1) * (512 * (a.natAbs : ℝ) * T * x ^ idx) *
              (x ^ h) ^ 2 * (3 * x ^ (max 0 (h - l_uv)))) := by gcongr
      _ = 17 * 400 * 512 * 3 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) ^ 2 * T *
            (x ^ (max 0 (pm - mlev)) * x ^ idx * (x ^ h) ^ 2 * x ^ (max 0 (h - l_uv))) := by ring
  have hbr := spectral_bracket_le
    (A1 := (1 + P_l / M_lev) * E_A) (B1 := (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B)
    (M1 := E_M1) (M2 := E_M2) (U1 := U1) (U2 := U2) (C1 := 10 ^ 8) (C2 := 10 ^ 8) (G := G_val)
    (by dsimp only [U1]; positivity) (by dsimp only [U2]; positivity) (by norm_num) (by norm_num)
    (by dsimp only [G_val]; have hg1 : 1 ≤ x ^ g_exp := Real.one_le_rpow hx1.le (le_max_left _ _); nlinarith only [ha1, hg1])
    hA1_le (by dsimp only [E_M1]; rw [mul_assoc, show (100000000 : ℝ) = 10 ^ 8 by norm_num]; exact mul_le_mul_of_nonneg_left hA1_le (by norm_num))
    hB1_le (by dsimp only [E_M2]; rw [mul_assoc, show (100000000 : ℝ) = 10 ^ 8 by norm_num]; exact mul_le_mul_of_nonneg_left hB1_le (by norm_num))
  have hsq_U1U2 : Real.sqrt U1 * Real.sqrt U2 ≤
      10 ^ 6 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) ^ 2 * T * x ^ (s1 / 2 + s2 / 2) := by
    have hpb := positiveBudget_nonneg
    have hpb_sq : positiveBudget ^ 4 + 1 ≤ (positiveBudget ^ 2 + 1) ^ 2 := by nlinarith only [sq_nonneg positiveBudget]
    have ha3 : (a.natAbs : ℝ) ^ 3 ≤ (a.natAbs : ℝ) ^ 4 := pow_le_pow_right₀ ha1 (by decide)
    have hprod : U1 * U2 ≤ (10 ^ 6 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) ^ 2 * T * x ^ (s1 / 2 + s2 / 2)) ^ 2 := by
      dsimp only [U1, U2]
      have hxsq : (x ^ (s1 / 2 + s2 / 2)) ^ 2 = x ^ s1 * x ^ s2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le, show (s1 / 2 + s2 / 2) * (2 : ℕ) = s1 + s2 by push_cast; ring,
          Real.rpow_add hxpos]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hxsq]
      calc (17 * 1024 * (a.natAbs : ℝ) * T * x ^ s1) *
            (17 * 400 * 512 * 3 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) ^ 2 * T * x ^ s2)
          = (17 * 1024 * 17 * 400 * 512 * 3) * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) ^ 3 * T ^ 2 * (x ^ s1 * x ^ s2) := by ring
        _ ≤ ((10 ^ 6 : ℝ) ^ 2) * (positiveBudget ^ 2 + 1) ^ 2 * (a.natAbs : ℝ) ^ 4 * T ^ 2 * (x ^ s1 * x ^ s2) := by
            have hnum : (17 * 1024 * 17 * 400 * 512 * 3 : ℝ) ≤ (10 ^ 6 : ℝ) ^ 2 := by norm_num
            gcongr
        _ = _ := by ring
    rw [← Real.sqrt_mul (by dsimp only [U1]; positivity)]
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have hlogY : 1 + Real.log (2 * Y_max) ≤ 11 * (1 + Real.log x) := by
    dsimp only [Y_max]
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hxpos 10).ne', Real.log_rpow hxpos]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hfinal_x : x ^ r * (K / x ^ b) * x ^ (r2 / 2) * x ^ g_exp * x ^ (s1 / 2 + s2 / 2) ≤
      K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 50) := by
    have h1 : x ^ r * (K / x ^ b) * x ^ (r2 / 2) * x ^ g_exp * x ^ (s1 / 2 + s2 / 2) =
        x ^ ((r + k - b + r2 / 2) + g_exp + s1 / 2 + s2 / 2) := by
      rw [← rpow_log_div hx1 hKpos, ← Real.rpow_sub hxpos k b,
        ← Real.rpow_add hxpos r (k - b), ← Real.rpow_add hxpos (r + (k - b)) (r2 / 2),
        ← Real.rpow_add hxpos _ g_exp, ← Real.rpow_add hxpos _ (s1 / 2 + s2 / 2)]
      congr 1; ring
    have h2 : K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 50) = x ^ (2 * k + 3 * l - 1 / 50) := by
      rw [show (2 * k + 3 * l - 1 / 50 : ℝ) = (2 * k + 3 * l) + (-(1 : ℝ) / 50) by ring,
        Real.rpow_add hxpos, Real.rpow_add hxpos,
        show x ^ (2 * k) = (x ^ k) ^ 2 by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
        show x ^ (3 * l) = (x ^ l) ^ 3 by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hxpos.le]; push_cast; ring,
        rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos]
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le hB_exp

  have hC0_nn : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  have hpref_eq : 40 * M_w ^ 2 * K / (B_min * (K * L)) * C_scale = 480 * M_w ^ 2 * (K / x ^ b) * x ^ (r2 / 2) := by
    dsimp only [B_min, C_scale]; field_simp [hKpos.ne', hLpos.ne', (Real.rpow_pos_of_pos hxpos b).ne']; ring
  calc (R_cur : ℝ) * ‖∑ p ∈ IdxEqDyad, _‖
      ≤ (8 * (a.natAbs : ℝ) * x ^ r) *
          ((40 * M_w ^ 2 * K / (B_min * (K * L))) *
            ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
              (Real.sqrt ((1 + P_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B) +
               G_val * Real.sqrt (Real.exp 301000 * (1 + P_l / M_lev) * E_A + E_M1) *
                   Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B + E_M2)))) :=
        mul_le_mul hR_hi_x hspec (norm_nonneg _) (by positivity)
    _ = (8 * (a.natAbs : ℝ) * x ^ r) *
          ((40 * M_w ^ 2 * K / (B_min * (K * L)) * C_scale) *
            ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * (1 + Real.log (2 * Y_max)) *
              (Real.sqrt ((1 + P_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B) +
               G_val * Real.sqrt (Real.exp 301000 * (1 + P_l / M_lev) * E_A + E_M1) *
                   Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B + E_M2)))) := by ring
    _ ≤ (8 * (a.natAbs : ℝ) * x ^ r) *
          ((480 * M_w ^ 2 * (K / x ^ b) * x ^ (r2 / 2)) *
            ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * (11 * (1 + Real.log x)) *
              ((1 + Real.sqrt (Real.exp 301000 + 10 ^ 8) * Real.sqrt (Real.exp 301000 + 10 ^ 8)) *
                (8 * (a.natAbs : ℝ) * x ^ g_exp) *
                (10 ^ 6 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) ^ 2 * T * x ^ (s1 / 2 + s2 / 2))))) := by
          rw [hpref_eq]
          have hbr2 : Real.sqrt ((1 + P_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B) +
              G_val * Real.sqrt (Real.exp 301000 * (1 + P_l / M_lev) * E_A + E_M1) *
                Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B + E_M2) ≤
              (1 + Real.sqrt (Real.exp 301000 + 10 ^ 8) * Real.sqrt (Real.exp 301000 + 10 ^ 8)) *
                (8 * (a.natAbs : ℝ) * x ^ g_exp) *
                (10 ^ 6 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) ^ 2 * T * x ^ (s1 / 2 + s2 / 2)) := by
            rw [mul_assoc (Real.exp 301000), mul_assoc (Real.exp 301000)]
            refine hbr.trans ?_
            have : G_val = 8 * (a.natAbs : ℝ) * x ^ g_exp := rfl
            rw [mul_assoc _ _ (Real.sqrt U2), this]; gcongr
          gcongr
    _ = ((8 * 480 * 11 * 8 * 10 ^ 26 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
          (1 + Real.sqrt (Real.exp 301000 + 10 ^ 8) * Real.sqrt (Real.exp 301000 + 10 ^ 8)) *
          (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T * (1 + Real.log x) *
          (x ^ r * (K / x ^ b) * x ^ (r2 / 2) * x ^ g_exp * x ^ (s1 / 2 + s2 / 2)) := by ring
    _ ≤ stageBEqConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T * (1 + Real.log x) *
          (K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 50)) := by
          have hnum : (8 * 480 * 11 * 8 * 10 ^ 26 : ℝ) ≤ 10 ^ 32 := by norm_num
          have hC_le : (8 * 480 * 11 * 8 * 10 ^ 26 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + 10 ^ 8) * Real.sqrt (Real.exp 301000 + 10 ^ 8)) *
              (positiveBudget ^ 2 + 1) ≤ stageBEqConst := by
            unfold stageBEqConst
            have hfac_nn : 0 ≤ fixedSourceConstant ^ 8 * Real.exp 200 *
                (1 + Real.sqrt (Real.exp 301000 + 10 ^ 8) * Real.sqrt (Real.exp 301000 + 10 ^ 8)) *
                (positiveBudget ^ 2 + 1) :=
              mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC0_nn 8) (Real.exp_pos _).le)
                (add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
                (add_nonneg (sq_nonneg _) zero_le_one)
            have h1 := mul_le_mul_of_nonneg_right hnum hfac_nn
            linarith only [h1]
          have hstep1 : ((8 * 480 * 11 * 8 * 10 ^ 26 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + 10 ^ 8) * Real.sqrt (Real.exp 301000 + 10 ^ 8)) *
              (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T * (1 + Real.log x) ≤
              stageBEqConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T * (1 + Real.log x) := by
            have hrest_nn : 0 ≤ (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T * (1 + Real.log x) := by positivity
            have h1 := mul_le_mul_of_nonneg_right hC_le hrest_nn
            linarith only [h1]
          exact mul_le_mul hstep1 hfinal_x (by positivity)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg stageBEqConst_nonneg (by positivity)) (sq_nonneg _)) hTpos.le) (by linarith only [hlogx_nn]))
    _ = _ := by ring


def neLConst : ℝ :=
  64 * 16 * (2 * Real.exp 301200 * 10 ^ 13 * 3 * 257 * 20 +
    144 * density6Cost * 3201 ^ 2 * 10 ^ 11 * 30 ^ 2 * 513)

lemma neLConst_pos : 0 < neLConst := by
  have hd6 := density6Cost_nonneg; unfold neLConst; positivity


private lemma ne_l_side_single_prep {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S k_l : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (lbl : OffLabel) (S : ℕ)
    (hne_m : lbl ∈ idxNe E L R_cur k_e0 k_n0 1) (hS_m : S ∈ dyadicIco k_S)
    (hSdvd : S ∣ lbl.1 * e0_crt lbl.2.1 lbl.2.2.1)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1)
    {e0 n0 s : ℝ}
    (he0_hi : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 4 * x ^ e0)
    (hn0_hi : ((2 ^ k_n0 : ℕ) : ℝ) ≤ 2 * x ^ n0)
    (hs_lo : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ))
    (hS_p : 0 < S) {y : ℝ} (hy : y ∈ Set.Icc ((1 : ℝ) / 10) 10) :
    let P_l := lScale k_l
    let idx := 2 * (Real.log L / Real.log x) - n0 + 2 * (Real.log E / Real.log x - e0)
    let mlev := idx + s
    let B := B_crt lbl.1 lbl.2.1 lbl.2.2.1
    let r₂ := r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2
    let Z₁ : ℝ := ((r₂ * S : ℕ) : ℝ) / (B : ℝ)
    let q₁ := q1_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 S
    B ≤ r₂ * S ∧
    |K * y / ((B : ℝ) * (K * L))| ≤ (3200 * x ^ (ε / 2000)) / P_l ∧
    (1 / 256 : ℝ) * x ^ mlev ≤ ((r₂ * S : ℕ) : ℝ) ∧
    ((r₂ * S : ℕ) : ℝ) ≤ 32 * x ^ (5 : ℝ) ∧
    P_l ≤ 160 * x ^ (6 : ℝ) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 10 ^ 24 * ((q₁ : ℝ) * P_l * Z₁) ^ 2 → (m.divisors.card : ℝ) ≤ T) := by
  intro P_l idx mlev B r₂ Z₁ q₁
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have hPl1 : 1 ≤ P_l := one_le_lScale k_l
  have hPl_pos : 0 < P_l := lt_of_lt_of_le zero_lt_one hPl1
  have hE0_pos : (0 : ℝ) < ((2 ^ k_e0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  obtain ⟨hval, hne_l, he0_m, hn0_m, _, _⟩ := Finset.mem_filter.mp hne_m
  obtain ⟨hr, he1, he2, hl1_ge2, hl2_ge2, hcop1, hcop2, hdvd_ell⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval
  set f := f_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 S
  obtain ⟨hf, _, _, hfq, _, _, _⟩ :=
    crt_f_q1_Np_spec hr he1 he2 (by omega) (by omega) hS_p hcop1 hcop2 hdvd_ell
  have hB_pos : 0 < B := B_crt_pos hr he1 he2
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hB_le_r2S : B ≤ r₂ * S := by
    have hre0_le := crt_re0_le_lp_max hne_l (crt_div_lp_sub hcop1 hdvd_ell)
    have hmax_le : max (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2) (l2p_crt lbl.2.2.2.1 lbl.2.2.2.2) ≤
        l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 := by
      have h1 : 1 ≤ l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 := l1p_pos (by omega)
      have h2 : 1 ≤ l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 := l2p_pos (by omega)
      exact max_le (Nat.le_mul_of_pos_right _ h2) (Nat.le_mul_of_pos_left _ h1)
    have hn0_1 : 1 ≤ n0_crt lbl.2.2.2.1 lbl.2.2.2.2 := n0_pos (by omega)
    calc B = (lbl.1 * e0_crt lbl.2.1 lbl.2.2.1) * (e1p_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1) := by
            dsimp only [B, B_crt]; ring
      _ ≤ (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2) *
            (e1p_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1) :=
            Nat.mul_le_mul_right _ (hre0_le.trans hmax_le)
      _ ≤ (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 * (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)) *
            (e1p_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hn0_1)
      _ = r₂ := by dsimp only [r₂, r2_crt]; ring
      _ ≤ r₂ * S := Nat.le_mul_of_pos_right _ hS_p
  obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
  obtain ⟨hr_m, h2⟩ := Finset.mem_product.mp hmb
  obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
  obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
  obtain ⟨hl1_m, hl2_m⟩ := Finset.mem_product.mp h4
  have hB_lo : (R_cur : ℝ) * E ^ 2 / (2 * ((2 ^ k_e0 : ℕ) : ℝ)) ≤ (B : ℝ) := by
    have hmul : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) * (B : ℝ) = (lbl.1 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by
      have hnat : e0_crt lbl.2.1 lbl.2.2.1 * B = lbl.1 * lbl.2.1 * lbl.2.2.1 := by
        dsimp only [B, B_crt]
        calc _ = lbl.1 * (e0_crt lbl.2.1 lbl.2.2.1 * e1p_crt lbl.2.1 lbl.2.2.1) *
                (e0_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1) := by ring
          _ = _ := by rw [e0_mul_e1p, e0_mul_e2p]
      exact_mod_cast hnat
    have hr_lo' : (R_cur : ℝ) ≤ (lbl.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).1.le
    have he1_lo' : E ≤ (lbl.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).1)
    have he2_lo' : E ≤ (lbl.2.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).1)
    have he0_hi' : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * ((2 ^ k_e0 : ℕ) : ℝ) := by
      have := (Finset.mem_Ico.mp he0_m).2; rw [pow_succ'] at this; exact_mod_cast (show e0_crt lbl.2.1 lbl.2.2.1 ≤ 2 * 2 ^ k_e0 by omega)
    rw [div_le_iff₀ (by positivity)]
    calc (R_cur : ℝ) * E ^ 2 = (R_cur : ℝ) * E * E := by ring
      _ ≤ (lbl.1 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by gcongr
      _ = (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) * (B : ℝ) := hmul.symm
      _ ≤ (2 * ((2 ^ k_e0 : ℕ) : ℝ)) * (B : ℝ) := by gcongr
      _ = (B : ℝ) * (2 * ((2 ^ k_e0 : ℕ) : ℝ)) := by ring
  have hPl_ub : P_l ≤ 160 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000) := by
    set M_cut := 40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)
    have hE0_2E : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 2 * E := by
      have h1 : 2 ^ k_e0 ≤ lbl.2.1 := (Finset.mem_Ico.mp he0_m).1.trans (Nat.gcd_le_left _ he1)
      exact (Nat.cast_le.mpr h1).trans ((Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity)))
    have hM1 : 1 ≤ M_cut := by
      have hxe : 1 ≤ x ^ (ε / 2000) := Real.one_le_rpow hx1.le (by linarith [C.hε])
      have hRL : 1 ≤ (R_cur : ℝ) * (L * x ^ (ε / 2000)) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast C.hR1) (one_le_mul_of_one_le_of_one_le C.L1 hxe)
      have hE1 := C.E1
      dsimp only [M_cut]; rw [mul_assoc, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hE0_pos]
      have h40 : 2 * E ≤ 40 * E ^ 2 := by nlinarith
      calc 1 * ((2 ^ k_e0 : ℕ) : ℝ) ≤ 2 * E := by linarith
        _ ≤ 40 * E ^ 2 := h40
        _ ≤ (40 * E ^ 2) * ((R_cur : ℝ) * (L * x ^ (ε / 2000))) := le_mul_of_one_le_right (by positivity) hRL
        _ = 40 * ((R_cur : ℝ) * E ^ 2) * (L * x ^ (ε / 2000)) := by ring
    have hfl0 : ⌊M_cut⌋₊ ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by exact_mod_cast hM1)))
    have hk1 : 2 ^ k_l ≤ 2 * ⌊M_cut⌋₊ := by
      have h1 : 2 ^ k_l ≤ 2 ^ (Nat.log 2 ⌊M_cut⌋₊ + 1) := Nat.pow_le_pow_right (by norm_num) hkl
      have h2 := Nat.pow_log_le_self 2 hfl0; rw [pow_succ'] at h1; omega
    have hpow : ((2 ^ k_l : ℕ) : ℝ) ≤ 2 * M_cut :=
      (Nat.cast_le.mpr hk1).trans (by push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ M_cut)])
    calc P_l ≤ 2 * ((2 ^ k_l : ℕ) : ℝ) := lScale_le k_l
      _ ≤ 4 * M_cut := by linarith
      _ = 160 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000) := by dsimp only [M_cut]; ring
  have hw_bd : |K * y / ((B : ℝ) * (K * L))| ≤ (3200 * x ^ (ε / 2000)) / P_l := by
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    rw [abs_of_pos (by positivity), le_div_iff₀ hPl_pos]
    calc K * y / ((B : ℝ) * (K * L)) * P_l = y / ((B : ℝ) * L) * P_l := by field_simp [hKpos.ne']
      _ ≤ 10 / (((R_cur : ℝ) * E ^ 2 / (2 * ((2 ^ k_e0 : ℕ) : ℝ))) * L) *
            (160 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)) := by
          exact mul_le_mul (div_le_div₀ (by positivity) hy.2 (by positivity) (mul_le_mul_of_nonneg_right hB_lo hLpos.le))
            hPl_ub hPl_pos.le (by positivity)
      _ = 3200 * x ^ (ε / 2000) := by field_simp [hRpos.ne', hEpos.ne', hE0_pos.ne', hLpos.ne']; ring
  have hr2S_lo : (1 / 256 : ℝ) * x ^ mlev ≤ ((r₂ * S : ℕ) : ℝ) := by
    have hl1_lo' : L ≤ (lbl.2.2.2.1 : ℝ) := (Nat.lt_floor_add_one L).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp hl1_m).1)
    have hl2_lo' : L ≤ (lbl.2.2.2.2 : ℝ) := (Nat.lt_floor_add_one L).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp hl2_m).1)
    have he1_lo' : E ≤ (lbl.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).1)
    have he2_lo' : E ≤ (lbl.2.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).1)
    have he0_ub : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 8 * x ^ e0 := by
      have h1 : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * ((2 ^ k_e0 : ℕ) : ℝ) := by
        have := (Finset.mem_Ico.mp he0_m).2; rw [pow_succ'] at this; exact_mod_cast (show e0_crt lbl.2.1 lbl.2.2.1 ≤ 2 * 2 ^ k_e0 by omega)
      linarith
    have hn0_ub : (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) ≤ 4 * x ^ n0 := by
      have h1 : (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) ≤ 2 * ((2 ^ k_n0 : ℕ) : ℝ) := by
        have := (Finset.mem_Ico.mp hn0_m).2; rw [pow_succ'] at this; exact_mod_cast (show n0_crt lbl.2.2.2.1 lbl.2.2.2.2 ≤ 2 * 2 ^ k_n0 by omega)
      linarith
    have hmul_r2 : (r₂ : ℝ) * ((n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) * (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ^ 2) =
        (lbl.2.2.2.1 : ℝ) * (lbl.2.2.2.2 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by
      have hnat : r₂ * (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 * (e0_crt lbl.2.1 lbl.2.2.1) ^ 2) =
          lbl.2.2.2.1 * lbl.2.2.2.2 * lbl.2.1 * lbl.2.2.1 := by
        dsimp only [r₂, r2_crt]
        calc _ = (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2) *
                (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2) *
                (e0_crt lbl.2.1 lbl.2.2.1 * e1p_crt lbl.2.1 lbl.2.2.1) *
                (e0_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1) := by ring
          _ = _ := by rw [n0_mul_l1p, n0_mul_l2p, e0_mul_e1p, e0_mul_e2p]
      exact_mod_cast hnat
    have hden_ub : (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) * (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ^ 2 ≤
        256 * x ^ (n0 + 2 * e0) := by
      have hsq : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ^ 2 ≤ 64 * x ^ (2 * e0) := by
        calc (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ^ 2 ≤ (8 * x ^ e0) ^ 2 := by gcongr
          _ = 64 * (x ^ e0) ^ 2 := by ring
          _ = 64 * x ^ (2 * e0) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; push_cast; ring
      calc (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) * (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ^ 2
          ≤ (4 * x ^ n0) * (64 * x ^ (2 * e0)) := by gcongr
        _ = 256 * (x ^ n0 * x ^ (2 * e0)) := by ring
        _ = 256 * x ^ (n0 + 2 * e0) := by rw [← Real.rpow_add hxpos]
    have hden_pos : (0 : ℝ) < (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) * (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ^ 2 := by
      have h1 : (0 : ℝ) < (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) := by exact_mod_cast n0_pos (by omega)
      have h2 : (0 : ℝ) < (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) := by exact_mod_cast e0_pos he1
      positivity
    have hr2_lo : (1 / 256 : ℝ) * x ^ idx ≤ (r₂ : ℝ) := by
      have hnum_eq : L ^ 2 * E ^ 2 = x ^ (idx + (n0 + 2 * e0)) := by
        have hl_eq : L ^ 2 = x ^ (2 * (Real.log L / Real.log x)) := by
          rw [show 2 * (Real.log L / Real.log x) = (Real.log L / Real.log x) * (2 : ℕ) by push_cast; ring,
            Real.rpow_mul hxpos.le, rpow_log_div hx1 hLpos, Real.rpow_natCast]
        have he_eq : E ^ 2 = x ^ (2 * (Real.log E / Real.log x)) := by
          rw [show 2 * (Real.log E / Real.log x) = (Real.log E / Real.log x) * (2 : ℕ) by push_cast; ring,
            Real.rpow_mul hxpos.le, rpow_log_div hx1 hEpos, Real.rpow_natCast]
        rw [hl_eq, he_eq, ← Real.rpow_add hxpos]; congr 1; dsimp only [idx]; ring
      have hmul_le : (1 / 256 : ℝ) * x ^ idx * (256 * x ^ (n0 + 2 * e0)) ≤
          (r₂ : ℝ) * ((n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) * (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ^ 2) := by
        rw [hmul_r2]
        calc (1 / 256 : ℝ) * x ^ idx * (256 * x ^ (n0 + 2 * e0))
            = x ^ idx * x ^ (n0 + 2 * e0) := by ring
          _ = x ^ (idx + (n0 + 2 * e0)) := (Real.rpow_add hxpos _ _).symm
          _ = L ^ 2 * E ^ 2 := hnum_eq.symm
          _ = L * L * E * E := by ring
          _ ≤ (lbl.2.2.2.1 : ℝ) * (lbl.2.2.2.2 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by gcongr
      have hmul2 : (1 / 256 : ℝ) * x ^ idx * ((n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) * (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ^ 2) ≤
          (r₂ : ℝ) * ((n0_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) * (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ^ 2) :=
        (mul_le_mul_of_nonneg_left hden_ub (by positivity)).trans hmul_le
      exact le_of_mul_le_mul_right hmul2 hden_pos
    have hS_lo : x ^ s ≤ (S : ℝ) := hs_lo.trans (by exact_mod_cast (Finset.mem_Ico.mp hS_m).1)
    rw [Nat.cast_mul]
    calc (1 / 256 : ℝ) * x ^ mlev = (1 / 256 : ℝ) * x ^ idx * x ^ s := by
            dsimp only [mlev]; rw [Real.rpow_add hxpos]; ring
      _ ≤ (r₂ : ℝ) * (S : ℝ) := by gcongr
  have hL_le_x : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
  have hE_le_x : E ≤ x := C.E_le_x
  have hr2_ub : (r₂ : ℝ) ≤ 16 * x ^ (4 : ℝ) := by
    have hl1_u : (lbl.2.2.2.1 : ℝ) ≤ 2 * L :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
    have hl2_u : (lbl.2.2.2.2 : ℝ) ≤ 2 * L :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
    have he1_u : (lbl.2.1 : ℝ) ≤ 2 * E :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
    have he2_u : (lbl.2.2.1 : ℝ) ≤ 2 * E :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
    have hr2_nat : r₂ ≤ lbl.2.2.2.1 * lbl.2.2.2.2 * lbl.2.1 * lbl.2.2.1 := by
      dsimp only [r₂, r2_crt]
      have h1 : n0_crt lbl.2.2.2.1 lbl.2.2.2.2 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 = lbl.2.2.2.1 := n0_mul_l1p _ _
      have h2 : l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 ≤ lbl.2.2.2.2 := Nat.div_le_self _ _
      have h3 : e1p_crt lbl.2.1 lbl.2.2.1 ≤ lbl.2.1 := Nat.div_le_self _ _
      have h4 : e2p_crt lbl.2.1 lbl.2.2.1 ≤ lbl.2.2.1 := Nat.div_le_self _ _
      calc _ = (n0_crt lbl.2.2.2.1 lbl.2.2.2.2 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2) *
              l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 * e1p_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1 := by ring
        _ = lbl.2.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 * e1p_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1 := by rw [h1]
        _ ≤ lbl.2.2.2.1 * lbl.2.2.2.2 * lbl.2.1 * lbl.2.2.1 := by gcongr
    calc (r₂ : ℝ) ≤ (lbl.2.2.2.1 : ℝ) * (lbl.2.2.2.2 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by exact_mod_cast hr2_nat
      _ ≤ (2 * L) * (2 * L) * (2 * E) * (2 * E) := by gcongr
      _ ≤ (2 * x) * (2 * x) * (2 * x) * (2 * x) := by gcongr
      _ = 16 * x ^ (4 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hS_ub : (S : ℝ) ≤ 2 * x := by
    have hre0_le := crt_re0_le_lp_max hne_l (crt_div_lp_sub hcop1 hdvd_ell)
    have hS_le_re0 : S ≤ lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 := Nat.le_of_dvd (Nat.mul_pos hr (e0_pos he1)) hSdvd
    have hl1_u : (lbl.2.2.2.1 : ℝ) ≤ 2 * L :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
    have hl2_u : (lbl.2.2.2.2 : ℝ) ≤ 2 * L :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
    have hmax_nat : max (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2) (l2p_crt lbl.2.2.2.1 lbl.2.2.2.2) ≤
        max lbl.2.2.2.1 lbl.2.2.2.2 := max_le_max (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    have hS_nat : S ≤ max lbl.2.2.2.1 lbl.2.2.2.2 := (hS_le_re0.trans hre0_le).trans hmax_nat
    calc (S : ℝ) ≤ ((max lbl.2.2.2.1 lbl.2.2.2.2 : ℕ) : ℝ) := by exact_mod_cast hS_nat
      _ = max (lbl.2.2.2.1 : ℝ) (lbl.2.2.2.2 : ℝ) := Nat.cast_max _ _
      _ ≤ 2 * L := max_le hl1_u hl2_u
      _ ≤ 2 * x := by linarith
  have hr2S_ub : ((r₂ * S : ℕ) : ℝ) ≤ 32 * x ^ (5 : ℝ) := by
    rw [Nat.cast_mul]
    calc (r₂ : ℝ) * (S : ℝ) ≤ (16 * x ^ (4 : ℝ)) * (2 * x) := by gcongr
      _ = 32 * (x ^ (4 : ℝ) * x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 32 * x ^ (5 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
  have hPl_x6 : P_l ≤ 160 * x ^ (6 : ℝ) := by
    have hR2 := C.R_le_x2
    have hE0_1 : (1 : ℝ) ≤ ((2 ^ k_e0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
    have heps_le : x ^ (ε / 2000) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [C.hε_le])
    calc P_l ≤ 160 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000) := hPl_ub
      _ ≤ 160 * (R_cur : ℝ) * E ^ 2 / 1 * L * x ^ (1 : ℝ) := by gcongr
      _ ≤ 160 * x ^ (2 : ℝ) * x ^ 2 / 1 * x * x ^ (1 : ℝ) := by gcongr
      _ = 160 * x ^ (6 : ℝ) := by
          rw [Real.rpow_two, Real.rpow_one, show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hq1Z1_le : (q₁ : ℝ) * Z₁ ≤ ((r₂ * S : ℕ) : ℝ) := by
    have hq1_le_B : (q₁ : ℝ) ≤ (B : ℝ) := by
      have h1 : q₁ ≤ f * q₁ := Nat.le_mul_of_pos_left q₁ hf
      rw [hfq] at h1; exact_mod_cast h1
    dsimp only [Z₁]
    calc (q₁ : ℝ) * (((r₂ * S : ℕ) : ℝ) / (B : ℝ)) ≤ (B : ℝ) * (((r₂ * S : ℕ) : ℝ) / (B : ℝ)) := by gcongr
      _ = ((r₂ * S : ℕ) : ℝ) := mul_div_cancel₀ _ hBR.ne'
  have h1025_le_x4 : (10 ^ 25 : ℝ) ≤ x ^ (4 : ℝ) := by
    have ha1 : (1 : ℝ) ≤ ((a.natAbs : ℝ) + 1) ^ 4 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) a.natAbs])
    calc (10 ^ 25 : ℝ) = (10 ^ 25 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 := by gcongr
      _ ≤ x ^ (4 : ℝ) := C.hx_box
  have htau_pt : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 10 ^ 24 * ((q₁ : ℝ) * P_l * Z₁) ^ 2 →
      (m.divisors.card : ℝ) ≤ T := by
    intro m _ hm
    refine C.htau m (hm.trans ?_)
    have hqPZ : (q₁ : ℝ) * P_l * Z₁ ≤ 5120 * x ^ (11 : ℝ) := by
      calc (q₁ : ℝ) * P_l * Z₁ = P_l * ((q₁ : ℝ) * Z₁) := by ring
        _ ≤ (160 * x ^ (6 : ℝ)) * (32 * x ^ (5 : ℝ)) :=
            mul_le_mul hPl_x6 (hq1Z1_le.trans hr2S_ub) (by positivity) (by positivity)
        _ = 5120 * (x ^ (6 : ℝ) * x ^ (5 : ℝ)) := by ring
        _ = 5120 * x ^ (11 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    have hc_le : (10 ^ 24 : ℝ) * 5120 ^ 2 ≤ x ^ (8 : ℝ) := by
      calc (10 ^ 24 : ℝ) * 5120 ^ 2 ≤ (10 ^ 25 : ℝ) ^ 2 := by norm_num
        _ ≤ (x ^ (4 : ℝ)) ^ 2 := by gcongr
        _ = x ^ (8 : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; norm_num
    calc (10 ^ 24 : ℝ) * ((q₁ : ℝ) * P_l * Z₁) ^ 2
        ≤ (10 ^ 24 : ℝ) * (5120 * x ^ (11 : ℝ)) ^ 2 := by gcongr
      _ = ((10 ^ 24 : ℝ) * 5120 ^ 2) * (x ^ (11 : ℝ)) ^ 2 := by ring
      _ ≤ x ^ (8 : ℝ) * x ^ (22 : ℝ) := by
          have hsq : (x ^ (11 : ℝ)) ^ 2 = x ^ (22 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; norm_num
          rw [hsq]; gcongr
      _ = x ^ (30 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  exact ⟨hB_le_r2S, hw_bd, hr2S_lo, hr2S_ub, hPl_x6, htau_pt⟩


private lemma ne_l_side_single_mass_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S k_l : ℕ} (σ_pos ρ_pos : Bool) {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (lbl : OffLabel) (S : ℕ)
    (hne_m : lbl ∈ idxNe E L R_cur k_e0 k_n0 1) (hS_m : S ∈ dyadicIco k_S)
    (hSdvd : S ∣ lbl.1 * e0_crt lbl.2.1 lbl.2.2.1)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1)
    {e0 n0 s : ℝ}
    (he0_hi : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 4 * x ^ e0)
    (hn0_hi : ((2 ^ k_n0 : ℕ) : ℝ) ≤ 2 * x ^ n0)
    (hs_lo : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ))
    (hr_p : Real.log (lScale k_l) / Real.log x ≤
      (2 * (Real.log L / Real.log x) - n0 + 2 * (Real.log E / Real.log x - e0) + s) + ε / 1000)
    (hr2_p : 0 < r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2) (hS_p : 0 < S)
    {y : ℝ} (hy : y ∈ Set.Icc ((1 : ℝ) / 10) 10) (τ : ℝ) :
    let P_l := lScale k_l
    let p := Real.log P_l / Real.log x
    IntervalMean.surfaceMass (Nat.mul_pos hr2_p hS_p)
      (((r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 * S : ℕ) : ℝ) /
        (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ))
      (natCarrier (DIMellin.frequencyWindow P_l))
      (fun n => if (σ_pos == ρ_pos)
        then natCoefficient (fun m =>
          Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
            (((mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) /
                (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ)) -
              K * y / ((B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L)))) *
          geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n
        else star (natCoefficient (fun m =>
          Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
            (((mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) /
                (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ)) -
              K * y / ((B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L)))) *
          geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n))
      (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) ≤
    (1 + |τ|) ^ 2 * (neLConst * T ^ 2 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000)) := by
  intro P_l p
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hPl1 : 1 ≤ P_l := one_le_lScale k_l
  have hPl_pos : 0 < P_l := lt_of_lt_of_le zero_lt_one hPl1
  have hPl_eq : x ^ p = P_l := rpow_log_div hx1 hPl_pos
  set idx := 2 * (Real.log L / Real.log x) - n0 + 2 * (Real.log E / Real.log x - e0)
  set mlev := idx + s
  set W : ℝ := 3200 * x ^ (ε / 2000)
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  obtain ⟨hval, _, _, _, _, _⟩ := Finset.mem_filter.mp hne_m
  obtain ⟨hr, he1, he2, hl1_ge2, hl2_ge2, hcop1, hcop2, hdvd_ell⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval
  set B := B_crt lbl.1 lbl.2.1 lbl.2.2.1
  set r₂ := r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2
  set μ := mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2
  set f := f_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 S
  set q₁ := q1_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 S
  set N' := Np_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 S
  obtain ⟨hf, hq1, hNp, hfq, hfN, hcop_Nq, hcop_μq⟩ :=
    crt_f_q1_Np_spec hr he1 he2 (by omega) (by omega) hS_p hcop1 hcop2 hdvd_ell
  have hμ_lt : μ < f * q₁ := by rw [hfq]; exact (mu_crt_spec hr he1 he2 hcop1 hcop2 hdvd_ell).1
  have hB_pos : 0 < B := B_crt_pos hr he1 he2
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  set Z₁ : ℝ := ((r₂ * S : ℕ) : ℝ) / (B : ℝ)
  obtain ⟨hB_le_r2S, hw_bd, hr2S_lo, hr2S_ub, hPl_x6, htau_pt⟩ :=
    ne_l_side_single_prep C lbl S hne_m hS_m hSdvd hkl he0_hi hn0_hi hs_lo hS_p hy
  have hZ1_ge1 : 1 ≤ Z₁ := (one_le_div hBR).mpr (by exact_mod_cast hB_le_r2S)
  have hZ1_le_r2S : Z₁ ≤ ((r₂ * S : ℕ) : ℝ) := by
    dsimp only [Z₁]; exact div_le_self (by positivity) (by exact_mod_cast hB_pos)
  have h1025_le_x4 : (10 ^ 25 : ℝ) ≤ x ^ (4 : ℝ) := by
    have ha1 : (1 : ℝ) ≤ ((a.natAbs : ℝ) + 1) ^ 4 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) a.natAbs])
    calc (10 ^ 25 : ℝ) = (10 ^ 25 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 := by gcongr
      _ ≤ x ^ (4 : ℝ) := C.hx_box
  have hsm_eq : IntervalMean.surfaceMass (Nat.mul_pos hr2_p hS_p)
        Z₁ (natCarrier (DIMellin.frequencyWindow P_l))
        (fun n => if (σ_pos == ρ_pos)
          then natCoefficient (fun m =>
            Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
              (((μ : ℝ) / (B : ℝ)) - K * y / ((B : ℝ) * (K * L)))) *
            geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n
          else star (natCoefficient (fun m =>
            Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
              (((μ : ℝ) / (B : ℝ)) - K * y / ((B : ℝ) * (K * L)))) *
            geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n))
        (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) =
      IntervalMean.surfaceMass (Nat.mul_pos hf hNp) Z₁ (natCarrier (DIMellin.frequencyWindow P_l))
        (fun n => if (σ_pos == ρ_pos)
          then natCoefficient (fun m =>
            Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
              (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - K * y / ((B : ℝ) * (K * L)))) *
            geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n
          else star (natCoefficient (fun m =>
            Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
              (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - K * y / ((B : ℝ) * (K * L)))) *
            geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n))
        (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) := by
    refine (h5TripleRoughBFISpectral_surfaceMass_congr_mod_sp hfN.symm (Nat.mul_pos hr2_p hS_p) (Nat.mul_pos hf hNp) _ _ _ _).trans ?_
    refine h5TripleRoughBFISpectral_surfaceMass_congr_coeff_sp _ _ _ _ _ _ fun n _ => ?_
    rw [hfq]
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hlog1 : 1 ≤ 1 + Real.log x := by linarith
  have hlog2Z : 1 + Real.log (2 * Z₁) ≤ 20 * (1 + Real.log x) := by
    have h2Z_le : 2 * Z₁ ≤ x ^ (19 : ℝ) := by
      have h64 : (64 : ℝ) ≤ x ^ (2 : ℝ) := by
        calc (64 : ℝ) ≤ 16 * 16 := by norm_num
          _ ≤ x * x := mul_le_mul C.hx C.hx (by norm_num) hxpos.le
          _ = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
      calc 2 * Z₁ ≤ 2 * (32 * x ^ (5 : ℝ)) := by gcongr; exact hZ1_le_r2S.trans hr2S_ub
        _ = 64 * x ^ (5 : ℝ) := by ring
        _ ≤ x ^ (2 : ℝ) * x ^ (5 : ℝ) := by gcongr
        _ = x ^ (7 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ x ^ (19 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    have hlg : Real.log (2 * Z₁) ≤ 19 * Real.log x := by
      calc Real.log (2 * Z₁) ≤ Real.log (x ^ (19 : ℝ)) := Real.log_le_log (by positivity) h2Z_le
        _ = 19 * Real.log x := Real.log_rpow hxpos 19
    linarith
  have hlogPZ : 1 + Real.log (10 ^ 8 * P_l * Z₁) ≤ 30 * (1 + Real.log x) := by
    have hPZ_le : 10 ^ 8 * P_l * Z₁ ≤ x ^ (29 : ℝ) := by
      have hc : (10 ^ 8 : ℝ) * 160 * 32 ≤ x ^ (4 : ℝ) :=
        (show (10 ^ 8 : ℝ) * 160 * 32 ≤ (10 ^ 25 : ℝ) by norm_num).trans h1025_le_x4
      calc 10 ^ 8 * P_l * Z₁ ≤ 10 ^ 8 * (160 * x ^ (6 : ℝ)) * (32 * x ^ (5 : ℝ)) := by
              gcongr; exact hZ1_le_r2S.trans hr2S_ub
        _ = ((10 ^ 8 : ℝ) * 160 * 32) * (x ^ (6 : ℝ) * x ^ (5 : ℝ)) := by ring
        _ ≤ x ^ (4 : ℝ) * x ^ (11 : ℝ) := by
              rw [← Real.rpow_add hxpos, show (6 : ℝ) + 5 = 11 by norm_num]
              exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = x ^ (15 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ x ^ (29 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    have hlg : Real.log (10 ^ 8 * P_l * Z₁) ≤ 29 * Real.log x := by
      calc Real.log (10 ^ 8 * P_l * Z₁) ≤ Real.log (x ^ (29 : ℝ)) := Real.log_le_log (by positivity) hPZ_le
        _ = 29 * Real.log x := Real.log_rpow hxpos 29
    linarith
  have hPl_div_r2S : P_l / ((r₂ * S : ℕ) : ℝ) ≤ 256 * x ^ (ε / 1000) := by
    have hr2S_pos : (0 : ℝ) < ((r₂ * S : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr2_p hS_p
    calc P_l / ((r₂ * S : ℕ) : ℝ)
        ≤ x ^ p / ((1 / 256 : ℝ) * x ^ mlev) := by
          rw [hPl_eq]; exact div_le_div_of_nonneg_left hPl_pos.le (by positivity) hr2S_lo
      _ = 256 * (x ^ p / x ^ mlev) := by ring
      _ = 256 * x ^ (p - mlev) := by rw [Real.rpow_sub hxpos]
      _ ≤ 256 * x ^ (ε / 1000) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hr_p])) (by positivity)
  have hxeps1 : 1 ≤ x ^ (ε / 1000) := Real.one_le_rpow hx1.le (by linarith only [C.hε])
  have hxeps2 : 1 ≤ x ^ (ε / 2000) := Real.one_le_rpow hx1.le (by linarith only [C.hε])
  have h1W_sq : (1 + W) ^ 2 ≤ 3201 ^ 2 * x ^ (ε / 1000) := by
    have h1 : 1 + W ≤ 3201 * x ^ (ε / 2000) := by dsimp only [W]; linarith only [hxeps2]
    calc (1 + W) ^ 2 ≤ (3201 * x ^ (ε / 2000)) ^ 2 := by gcongr
      _ = 3201 ^ 2 * (x ^ (ε / 2000)) ^ 2 := by ring
      _ = 3201 ^ 2 * x ^ (ε / 1000) := by
          rw [← Real.rpow_natCast (x ^ (ε / 2000)) 2, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
  have hbr_3 : P_l ^ 2 / ((f * N' : ℕ) : ℝ) +
        ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * P_l * Z₁ +
        ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * P_l ^ 2 ≤
      513 * x ^ (ε / 1000) * P_l := by
    rw [hfN, hfq]
    have hr2S_pos : (0 : ℝ) < ((r₂ * S : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr2_p hS_p
    have hterm1 : P_l ^ 2 / ((r₂ * S : ℕ) : ℝ) ≤ 256 * x ^ (ε / 1000) * P_l := by
      rw [show P_l ^ 2 / ((r₂ * S : ℕ) : ℝ) = (P_l / ((r₂ * S : ℕ) : ℝ)) * P_l by ring]
      exact mul_le_mul_of_nonneg_right hPl_div_r2S hPl_pos.le
    have hterm2 : (B : ℝ) / ((r₂ * S : ℕ) : ℝ) * P_l * Z₁ = P_l := by
      dsimp only [Z₁]; field_simp [hBR.ne', hr2S_pos.ne']
    have hterm3 : (B : ℝ) / (((r₂ * S : ℕ) : ℝ) ^ 2) * P_l ^ 2 ≤ 256 * x ^ (ε / 1000) * P_l := by
      have hB_div : (B : ℝ) / ((r₂ * S : ℕ) : ℝ) ≤ 1 := (div_le_one hr2S_pos).mpr (by exact_mod_cast hB_le_r2S)
      calc (B : ℝ) / (((r₂ * S : ℕ) : ℝ) ^ 2) * P_l ^ 2
          = ((B : ℝ) / ((r₂ * S : ℕ) : ℝ)) * (P_l / ((r₂ * S : ℕ) : ℝ)) * P_l := by ring
        _ ≤ 1 * (256 * x ^ (ε / 1000)) * P_l := by gcongr
        _ = 256 * x ^ (ε / 1000) * P_l := by ring
    have h1P : P_l ≤ x ^ (ε / 1000) * P_l := le_mul_of_one_le_left hPl_pos.le hxeps1
    linarith only [hterm1, hterm2, hterm3, h1P]
  have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith only [C.hT1]
  have hd6 := density6Cost_nonneg
  have htermA : 2 * Real.exp 301200 * (1 + Real.log (2 * Z₁)) * 10000000000000 *
        (1 + P_l / ((f * N' : ℕ) : ℝ)) * (3 * P_l) ≤
      (2 * Real.exp 301200 * 10 ^ 13 * 3 * 257 * 20) * T ^ 2 * (1 + Real.log x) ^ 2 *
        x ^ (p + 2 * ε / 1000) := by
    rw [hfN]
    have h1P : 1 + P_l / ((r₂ * S : ℕ) : ℝ) ≤ 257 * x ^ (ε / 1000) := by linarith only [hPl_div_r2S, hxeps1]
    have h1P2 : 257 * x ^ (ε / 1000) * P_l ≤ 257 * x ^ (p + 2 * ε / 1000) := by
      rw [← hPl_eq, mul_assoc, ← Real.rpow_add hxpos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε])) (by positivity)
    have hlg2 : 1 + Real.log (2 * Z₁) ≤ 20 * (1 + Real.log x) ^ 2 :=
      hlog2Z.trans (by nlinarith only [hlog1])
    calc 2 * Real.exp 301200 * (1 + Real.log (2 * Z₁)) * 10000000000000 *
          (1 + P_l / ((r₂ * S : ℕ) : ℝ)) * (3 * P_l)
        ≤ 2 * Real.exp 301200 * (20 * (1 + Real.log x) ^ 2) * 10000000000000 *
            (257 * x ^ (ε / 1000)) * (3 * P_l) := by gcongr
      _ = (2 * Real.exp 301200 * 10 ^ 13 * 3 * 20) * (1 + Real.log x) ^ 2 * (257 * x ^ (ε / 1000) * P_l) := by norm_num; ring
      _ ≤ (2 * Real.exp 301200 * 10 ^ 13 * 3 * 20) * (1 + Real.log x) ^ 2 * (257 * x ^ (p + 2 * ε / 1000)) := by gcongr
      _ = (2 * Real.exp 301200 * 10 ^ 13 * 3 * 257 * 20) * 1 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000) := by ring
      _ ≤ (2 * Real.exp 301200 * 10 ^ 13 * 3 * 257 * 20) * T ^ 2 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000) := by gcongr
  have htermB : 144 * density6Cost * (1 + W) ^ 2 *
        ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * P_l * Z₁)) ^ 2 *
          (P_l ^ 2 / ((f * N' : ℕ) : ℝ) +
            ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * P_l * Z₁ +
            ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * P_l ^ 2)) ≤
      (144 * density6Cost * 3201 ^ 2 * 10 ^ 11 * 30 ^ 2 * 513) * T ^ 2 * (1 + Real.log x) ^ 2 *
        x ^ (p + 2 * ε / 1000) := by
    have hlogPZ_nn : 0 ≤ 1 + Real.log (10 ^ 8 * P_l * Z₁) := by
      have h1 : 1 ≤ 10 ^ 8 * P_l * Z₁ := by nlinarith only [hPl1, hZ1_ge1]
      linarith only [Real.log_nonneg h1]
    calc 144 * density6Cost * (1 + W) ^ 2 *
          ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * P_l * Z₁)) ^ 2 *
            (P_l ^ 2 / ((f * N' : ℕ) : ℝ) +
              ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * P_l * Z₁ +
              ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * P_l ^ 2))
        ≤ 144 * density6Cost * (3201 ^ 2 * x ^ (ε / 1000)) *
            ((10 : ℝ) ^ 11 * T ^ 2 * (30 * (1 + Real.log x)) ^ 2 * (513 * x ^ (ε / 1000) * P_l)) := by
            gcongr
      _ = (144 * density6Cost * 3201 ^ 2 * 10 ^ 11 * 30 ^ 2 * 513) * T ^ 2 * (1 + Real.log x) ^ 2 *
            (x ^ (ε / 1000) * x ^ (ε / 1000) * P_l) := by ring
      _ = (144 * density6Cost * 3201 ^ 2 * 10 ^ 11 * 30 ^ 2 * 513) * T ^ 2 * (1 + Real.log x) ^ 2 *
            x ^ (p + 2 * ε / 1000) := by
            rw [← hPl_eq, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
  have hpt := pointwise_rational_phase_l_mass_dualSign σ_pos ρ_pos hf hq1 hNp hμ_lt hcop_Nq hcop_μq
    hPl1 hZ1_ge1 hW_nn C.hT1 (K * y / ((B : ℝ) * (K * L))) τ hw_bd htau_pt
  refine hsm_eq.le.trans (hpt.trans ?_)
  have hsum := add_le_add htermA htermB
  calc 64 * (1 + |τ|) ^ 2 * (16 * _)
      ≤ 64 * (1 + |τ|) ^ 2 * (16 *
          ((2 * Real.exp 301200 * 10 ^ 13 * 3 * 257 * 20) * T ^ 2 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000) +
           (144 * density6Cost * 3201 ^ 2 * 10 ^ 11 * 30 ^ 2 * 513) * T ^ 2 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = (1 + |τ|) ^ 2 * (neLConst * T ^ 2 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000)) := by
        unfold neLConst; ring


lemma ne_l_side_mass_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S k_l : ℕ} (σ_pos ρ_pos : Bool) {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (Idx : Finset (OffLabel × ℕ))
    (hIdx : ∀ item ∈ Idx, item.1 ∈ idxNe E L R_cur k_e0 k_n0 1 ∧ item.2 ∈ dyadicIco k_S ∧
      item.2 ∣ item.1.1 * e0_crt item.1.2.1 item.1.2.2.1 ∧
      (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2).Coprime item.2)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1)
    {e0 n0 s : ℝ}
    (he0_hi : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 4 * x ^ e0)
    (hn0_hi : ((2 ^ k_n0 : ℕ) : ℝ) ≤ 2 * x ^ n0)
    (hE0_lo : x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ)) (hN0_lo : x ^ n0 ≤ ((2 ^ k_n0 : ℕ) : ℝ))
    (hs_lo : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ))
    (hr_p : Real.log (lScale k_l) / Real.log x ≤ (2 * (Real.log L / Real.log x) - n0 + 2 * (Real.log E / Real.log x - e0) + s) + ε / 1000) :
    let P_l := lScale k_l
    let idx := 2 * (Real.log L / Real.log x) - n0 + 2 * (Real.log E / Real.log x - e0)
    let p := Real.log P_l / Real.log x
    let hr2_pos : ∀ item ∈ Idx, 0 < r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 :=
      fun item hitem => by
        obtain ⟨_, he1, he2, hl1, hl2, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 (Finset.mem_filter.mp (hIdx item hitem).1).1
        exact r2_crt_pos he1 he2 (by omega) (by omega)
    let hS_pos : ∀ item ∈ Idx, 0 < item.2 := fun item hitem =>
      Nat.lt_of_lt_of_le (Nat.one_le_pow k_S 2 (by norm_num)) (Finset.mem_Ico.mp (hIdx item hitem).2.1).1
    ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10, ∀ τ : ℝ,
      (∑ item ∈ Idx.attach,
        IntervalMean.surfaceMass (Nat.mul_pos (hr2_pos item.val item.property) (hS_pos item.val item.property))
          (((r2_crt item.val.1.2.1 item.val.1.2.2.1 item.val.1.2.2.2.1 item.val.1.2.2.2.2 * item.val.2 : ℕ) : ℝ) /
            (B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ))
          (natCarrier (DIMellin.frequencyWindow P_l))
          (fun n => if (σ_pos == ρ_pos)
            then natCoefficient (fun m =>
              Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((mu_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 item.val.1.2.2.2.1 item.val.1.2.2.2.2 : ℝ) /
                    (B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ)) -
                  K * y / ((B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ) * (K * L)))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n
            else star (natCoefficient (fun m =>
              Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((mu_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 item.val.1.2.2.2.1 item.val.1.2.2.2.2 : ℝ) /
                    (B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ)) -
                  K * y / ((B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ) * (K * L)))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n))
          (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))) ≤
        (1 + |τ|) ^ 2 * (64 * neLConst * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (idx + p + 2 * ε / 1000)) := by
  intro P_l idx p hr2_pos hS_pos y hy τ
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hper : ∀ item : Idx,
      IntervalMean.surfaceMass (Nat.mul_pos (hr2_pos item.val item.property) (hS_pos item.val item.property))
        (((r2_crt item.val.1.2.1 item.val.1.2.2.1 item.val.1.2.2.2.1 item.val.1.2.2.2.2 * item.val.2 : ℕ) : ℝ) /
          (B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ))
        (natCarrier (DIMellin.frequencyWindow P_l))
        (fun n => if (σ_pos == ρ_pos)
          then natCoefficient (fun m =>
            Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
              (((mu_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 item.val.1.2.2.2.1 item.val.1.2.2.2.2 : ℝ) /
                  (B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ)) -
                K * y / ((B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ) * (K * L)))) *
            geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n
          else star (natCoefficient (fun m =>
            Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
              (((mu_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 item.val.1.2.2.2.1 item.val.1.2.2.2.2 : ℝ) /
                  (B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ)) -
                K * y / ((B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ) * (K * L)))) *
            geometricMellinPhase (τ / 2) ((m : ℝ) / P_l)) n))
        (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) ≤
      (1 + |τ|) ^ 2 * (neLConst * T ^ 2 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000)) := fun item => by
    obtain ⟨hne_m, hS_m, hSdvd, _⟩ := hIdx item.val item.property
    exact ne_l_side_single_mass_bound σ_pos ρ_pos C item.val.1 item.val.2 hne_m hS_m hSdvd hkl
      he0_hi hn0_hi hs_lo hr_p (hr2_pos item.val item.property) (hS_pos item.val item.property) hy τ
  have hcard : (Idx.card : ℝ) ≤ 64 * T ^ 3 * x ^ idx := by
    let S_all := ((idxNe E L R_cur k_e0 k_n0 1) ×ˢ dyadicIco k_S).filter
      (fun p : OffLabel × ℕ => p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧ True)
    have hsub : Idx ⊆ S_all := fun p hp => by
      obtain ⟨h1, h2, h3, _⟩ := hIdx p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3, trivial⟩
    have hS_dyad := dyad_S_sum_le (k_S := k_S) C (idxNe E L R_cur k_e0 k_n0 1)
      (fun lbl hlbl => (Finset.mem_filter.mp hlbl).1) (fun _ => True) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    have hcard_le_T : (Idx.card : ℝ) ≤ T * ((idxNe E L R_cur k_e0 k_n0 1).card : ℝ) := by
      calc (Idx.card : ℝ) ≤ (S_all.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ = ∑ _ ∈ S_all, (1 : ℝ) := by simp
        _ ≤ T * ∑ _ ∈ idxNe E L R_cur k_e0 k_n0 1, (1 : ℝ) := hS_dyad
        _ = T * ((idxNe E L R_cur k_e0 k_n0 1).card : ℝ) := by simp
    have htau_L : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * L → (n.divisors.card : ℝ) ≤ T := by
      intro n _ hn
      refine C.htau n (hn.trans ?_)
      have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
      calc 2 * L ≤ 2 * x := by linarith
        _ ≤ x * x := by nlinarith [C.hx]
        _ = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
        _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    have hne_card := card_idxNe_le (k_e0 := k_e0) (k_n0 := k_n0) C.E1 C.L1 C.hR1 (by norm_num : 0 < 1) C.hT1 htau_L
    have hrat_le : (L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 ≤ x ^ idx := by
      have h1 : L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ) ≤ x ^ (2 * (Real.log L / Real.log x) - n0) := by
        have hL2 : L ^ 2 = x ^ (2 * (Real.log L / Real.log x)) := by
          rw [show 2 * (Real.log L / Real.log x) = (Real.log L / Real.log x) * (2 : ℕ) by push_cast; ring,
            Real.rpow_mul hxpos.le, rpow_log_div hx1 hLpos, Real.rpow_natCast]
        rw [hL2, Real.rpow_sub hxpos]
        exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hxpos _).le (Real.rpow_pos_of_pos hxpos n0) hN0_lo
      have h2 : (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 ≤ x ^ (2 * (Real.log E / Real.log x - e0)) := by
        have hE1 : E / ((2 ^ k_e0 : ℕ) : ℝ) ≤ x ^ (Real.log E / Real.log x - e0) := by
          rw [Real.rpow_sub hxpos, rpow_log_div hx1 hEpos]
          exact div_le_div_of_nonneg_left hEpos.le (Real.rpow_pos_of_pos hxpos e0) hE0_lo
        calc (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 ≤ (x ^ (Real.log E / Real.log x - e0)) ^ 2 := by gcongr
          _ = x ^ (2 * (Real.log E / Real.log x - e0)) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
      calc (L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2
          ≤ x ^ (2 * (Real.log L / Real.log x) - n0) * x ^ (2 * (Real.log E / Real.log x - e0)) := by gcongr
        _ = x ^ idx := (Real.rpow_add hxpos _ _).symm
    calc (Idx.card : ℝ) ≤ T * ((idxNe E L R_cur k_e0 k_n0 1).card : ℝ) := hcard_le_T
      _ ≤ T * (64 * T ^ 2 * (L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 / (1 : ℕ)) :=
          mul_le_mul_of_nonneg_left hne_card (by linarith [C.hT1])
      _ = 64 * T ^ 3 * ((L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2) := by norm_num; ring
      _ ≤ 64 * T ^ 3 * x ^ idx := mul_le_mul_of_nonneg_left hrat_le (by have := C.hT1; positivity)
  have hneC_pos := neLConst_pos
  have hlogx_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
  calc (∑ item ∈ Idx.attach, _)
      ≤ ∑ _ ∈ Idx.attach, ((1 + |τ|) ^ 2 * (neLConst * T ^ 2 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000))) :=
        Finset.sum_le_sum fun item _ => hper item
    _ = (Idx.card : ℝ) * ((1 + |τ|) ^ 2 * (neLConst * T ^ 2 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000))) := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    _ ≤ (64 * T ^ 3 * x ^ idx) * ((1 + |τ|) ^ 2 * (neLConst * T ^ 2 * (1 + Real.log x) ^ 2 * x ^ (p + 2 * ε / 1000))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (1 + |τ|) ^ 2 * (64 * neLConst * T ^ 5 * (1 + Real.log x) ^ 2 * (x ^ idx * x ^ (p + 2 * ε / 1000))) := by ring
    _ = (1 + |τ|) ^ 2 * (64 * neLConst * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (idx + p + 2 * ε / 1000)) := by
        rw [← Real.rpow_add hxpos]; congr 3; ring

end
end Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectral
