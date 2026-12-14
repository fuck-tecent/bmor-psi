import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFISpectralNe















namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFI

open Finset Filter Complex MeasureTheory
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFI0
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIExp
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFISlice
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectral
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectralNe
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.DIBilinear Erdos287.DIMellin
open scoped BigOperators Topology Classical ComplexConjugate

noncomputable section



lemma one_add_log_le_rpow {δ : ℝ} (hδ : 0 < δ) {y : ℝ} (hy : 1 ≤ y) :
    1 + Real.log y ≤ (1 + 1 / δ) * y ^ δ := by
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hexp := Real.add_one_le_exp (δ * Real.log y)
  have hrpow : Real.exp (δ * Real.log y) = y ^ δ := by
    rw [Real.rpow_def_of_pos hypos, mul_comm]
  rw [hrpow] at hexp
  have hy1 : 1 ≤ y ^ δ := Real.one_le_rpow hy hδ.le
  have hlog : Real.log y ≤ (1 / δ) * y ^ δ := by
    have h1 : δ * Real.log y ≤ y ^ δ := by linarith only [hexp]
    calc Real.log y = (1 / δ) * (δ * Real.log y) := by field_simp [hδ.ne']
      _ ≤ (1 / δ) * y ^ δ := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc 1 + Real.log y ≤ 1 * y ^ δ + (1 / δ) * y ^ δ := by linarith only [hy1, hlog]
    _ = (1 + 1 / δ) * y ^ δ := by ring

lemma natLog2_add_one_le {X : ℝ} (hX : 1 ≤ X) :
    ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log X) := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hfl1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hpowN : 2 ^ Nat.log 2 ⌊X⌋₊ ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 ⌊X⌋₊ ≤ X := by
    have h1 : ((2 ^ Nat.log 2 ⌊X⌋₊ : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := Nat.cast_le.mpr hpowN
    have h2 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos.le
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1
    exact h1.trans h2
  have hlog_le : (Nat.log 2 ⌊X⌋₊ : ℝ) * Real.log 2 ≤ Real.log X := by
    have h1 := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hn_nn : (0 : ℝ) ≤ (Nat.log 2 ⌊X⌋₊ : ℝ) := Nat.cast_nonneg _
  have hhalf : (1 / 2 : ℝ) * (Nat.log 2 ⌊X⌋₊ : ℝ) ≤ Real.log X := by
    calc (1 / 2 : ℝ) * (Nat.log 2 ⌊X⌋₊ : ℝ)
        = (Nat.log 2 ⌊X⌋₊ : ℝ) * (1 / 2 : ℝ) := mul_comm _ _
      _ ≤ (Nat.log 2 ⌊X⌋₊ : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 hn_nn
      _ ≤ Real.log X := hlog_le
  push_cast; linarith only [hhalf]

lemma three_halves_pow_ge {Y : ℝ} (_hY : 1 ≤ Y) :
    Y ≤ (3 / 2 : ℝ) ^ (3 * (Nat.log 2 ⌊Y⌋₊ + 1) + 1) := by
  set n := Nat.log 2 ⌊Y⌋₊ + 1
  have hlt : ⌊Y⌋₊ < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊Y⌋₊
  have hY_le_2n : Y ≤ (2 : ℝ) ^ n := by
    have h1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    have h2 : (⌊Y⌋₊ + 1 : ℕ) ≤ 2 ^ n := hlt
    have h3 : (⌊Y⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast h2
    linarith only [h1, h3]
  have h2_le_cube : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 3 := by norm_num
  have h2n_le : (2 : ℝ) ^ n ≤ (3 / 2 : ℝ) ^ (3 * n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h2_le_cube n
  have hstep : (3 / 2 : ℝ) ^ (3 * n) ≤ (3 / 2 : ℝ) ^ (3 * n + 1) := by
    rw [pow_succ]; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (3 * n)]
  exact hY_le_2n.trans (h2n_le.trans hstep)

lemma reducedOuterSq_nonneg (a : ℤ) (E K L : ℝ) (R_cur H_cur : ℕ) (ω : ℝ)
    (w_rel : ℕ → ℕ → ℕ → ℂ) :
    0 ≤ reducedOuterSq a E K L R_cur H_cur ω w_rel := by
  unfold reducedOuterSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (cWeight_nonneg _) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _))

private lemma sum_divisors_filter_eq_dyadic {N r₂ K_S : ℕ} (hN : 0 < N) (hKS : N < 2 ^ K_S)
    (f : ℕ → ℂ) :
    (∑ S ∈ N.divisors.filter (fun S => r₂.Coprime S), f S) =
      ∑ k_S ∈ Finset.range K_S, ∑ S ∈ (dyadicIco k_S).filter (fun S => S ∣ N ∧ r₂.Coprime S), f S := by
  have hdisj : (Finset.range K_S : Set ℕ).PairwiseDisjoint
      (fun k_S => (dyadicIco k_S).filter (fun S => S ∣ N ∧ r₂.Coprime S)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact (dyadicIco_pairwiseDisjoint (Finset.range K_S) hk₁ hk₂ hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨hSN, _⟩, hcop⟩
    have hS1 : 1 ≤ S := Nat.pos_of_dvd_of_pos hSN hN
    have hS_lt : S < 2 ^ K_S := (Nat.le_of_dvd hN hSN).trans_lt hKS
    have hmem : S ∈ (Finset.range K_S).biUnion dyadicIco := by
      rw [biUnion_dyadicIco]; exact Finset.mem_Ico.mpr ⟨hS1, hS_lt⟩
    obtain ⟨k_S, hk_S, hSk⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨k_S, Finset.mem_range.mp hk_S, hSk, hSN, hcop⟩
  · rintro ⟨_, _, _, hSN, hcop⟩
    exact ⟨⟨hSN, hN.ne'⟩, hcop⟩

private lemma validLabels_eq_biUnion_eq_ne {E L : ℝ} {R_cur : ℕ} (hE : 1 ≤ E) (hL : 1 ≤ L) (hR : 1 ≤ R_cur)
    (f : OffLabel → ℂ) :
    let K_e0 : ℕ := Nat.log 2 ⌊2 * E⌋₊ + 1
    let K_n0 : ℕ := Nat.log 2 ⌊2 * L⌋₊ + 1
    (∑ lbl ∈ validLabels E L R_cur, f lbl) =
      (∑ k_e0 ∈ Finset.range K_e0, ∑ lbl ∈ idxEq E L R_cur k_e0 1, f lbl) +
      (∑ k_e0 ∈ Finset.range K_e0, ∑ k_n0 ∈ Finset.range K_n0,
        ∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1, f lbl) := by
  intro K_e0 K_n0
  rw [← Finset.sum_filter_add_sum_filter_not (validLabels E L R_cur) (fun lbl => lbl.2.2.2.1 = lbl.2.2.2.2)]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hdisj : (Finset.range K_e0 : Set ℕ).PairwiseDisjoint (fun k_e0 => idxEq E L R_cur k_e0 1) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Function.onFun, Finset.disjoint_left]; intro lbl h1 h2
      exact Finset.disjoint_left.mp (dyadicIco_pairwiseDisjoint (Finset.range K_e0) hk₁ hk₂ hne)
        (Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.2.1
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext lbl
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, idxEq]
    constructor
    · rintro ⟨hval, heq⟩
      obtain ⟨_, he1, _, _, _, _, _, _⟩ := mem_validLabels_pos hE hL hR hval
      have he1_m := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hval).1).2).1
      have he1_le : lbl.2.1 ≤ ⌊2 * E⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2
      have he0_pos : 1 ≤ e0_crt lbl.2.1 lbl.2.2.1 := e0_pos he1
      have he0_lt : e0_crt lbl.2.1 lbl.2.2.1 < 2 ^ K_e0 :=
        ((Nat.gcd_le_left _ he1).trans he1_le).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊2 * E⌋₊)
      have hmem : e0_crt lbl.2.1 lbl.2.2.1 ∈ (Finset.range K_e0).biUnion dyadicIco := by
        rw [biUnion_dyadicIco]; exact Finset.mem_Ico.mpr ⟨he0_pos, he0_lt⟩
      obtain ⟨k_e0, hk, hmem_k⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨k_e0, Finset.mem_range.mp hk, hval, heq, hmem_k, one_dvd _, Nat.coprime_one_right _⟩
    · rintro ⟨_, _, hval, heq, _, _, _⟩
      exact ⟨hval, heq⟩
  · have hprod_sum : (∑ k_e0 ∈ Finset.range K_e0, ∑ k_n0 ∈ Finset.range K_n0,
          ∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1, f lbl) =
        ∑ kn ∈ (Finset.range K_e0) ×ˢ (Finset.range K_n0),
          ∑ lbl ∈ idxNe E L R_cur kn.1 kn.2 1, f lbl := (Finset.sum_product' _ _ _).symm
    rw [hprod_sum]
    have hdisj : (((Finset.range K_e0) ×ˢ (Finset.range K_n0) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun kn => idxNe E L R_cur kn.1 kn.2 1) := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Finset.disjoint_left]; intro lbl h1 h2
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      have hp1' := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
      have hp2' := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
      by_cases h1eq : p₁.1 = p₂.1
      · have h2ne : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext h1eq h)
        exact Finset.disjoint_left.mp
          (dyadicIco_pairwiseDisjoint (Finset.range K_n0) hp1'.2 hp2'.2 h2ne)
          h1'.2.2.2.1 h2'.2.2.2.1
      · exact Finset.disjoint_left.mp
          (dyadicIco_pairwiseDisjoint (Finset.range K_e0) hp1'.1 hp2'.1 h1eq)
          h1'.2.2.1 h2'.2.2.1
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext lbl
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, idxNe]
    constructor
    · rintro ⟨hval, hne⟩
      obtain ⟨_, he1, _, hl1_ge2, _, _, _, _⟩ := mem_validLabels_pos hE hL hR hval
      have hmb := (Finset.mem_filter.mp hval).1
      have he1_m := (Finset.mem_product.mp (Finset.mem_product.mp hmb).2).1
      have hl1_m := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hmb).2).2).2).1
      have he1_le : lbl.2.1 ≤ ⌊2 * E⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2
      have hl1_le : lbl.2.2.2.1 ≤ ⌊2 * L⌋₊ := (Finset.mem_Ioc.mp hl1_m).2
      have he0_lt : e0_crt lbl.2.1 lbl.2.2.1 < 2 ^ K_e0 :=
        ((Nat.gcd_le_left _ he1).trans he1_le).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊2 * E⌋₊)
      have hn0_lt : n0_crt lbl.2.2.2.1 lbl.2.2.2.2 < 2 ^ K_n0 :=
        ((Nat.gcd_le_left _ (by omega)).trans hl1_le).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊2 * L⌋₊)
      have hme : e0_crt lbl.2.1 lbl.2.2.1 ∈ (Finset.range K_e0).biUnion dyadicIco := by
        rw [biUnion_dyadicIco]; exact Finset.mem_Ico.mpr ⟨e0_pos he1, he0_lt⟩
      have hmn : n0_crt lbl.2.2.2.1 lbl.2.2.2.2 ∈ (Finset.range K_n0).biUnion dyadicIco := by
        rw [biUnion_dyadicIco]; exact Finset.mem_Ico.mpr ⟨n0_pos (by omega), hn0_lt⟩
      obtain ⟨k_e0, hke, hmem_e⟩ := Finset.mem_biUnion.mp hme
      obtain ⟨k_n0, hkn, hmem_n⟩ := Finset.mem_biUnion.mp hmn
      exact ⟨(k_e0, k_n0), ⟨Finset.mem_range.mp hke, Finset.mem_range.mp hkn⟩,
        hval, hne, hmem_e, hmem_n, one_dvd _, Nat.coprime_one_right _⟩
    · rintro ⟨_, _, hval, hne, _, _, _, _⟩
      exact ⟨hval, hne⟩




private lemma reducedDiag_mul_R_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur : ℕ} {ω : ℝ} {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w) :
    (R_cur : ℝ) * ‖reducedDiag a' E K L R_cur H_cur ω w_rel‖ ≤
      10 ^ 6 * (a.natAbs : ℝ) ^ 2 * M_w ^ 2 * T ^ 2 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hQpos : 0 < Q := C.Q_pos
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow hx1.le (by linarith only [C.hε_le])).trans C.hQ_lo
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
  have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
  have htau_diag : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 8 * (H_cur : ℝ) * E * L → (n.divisors.card : ℝ) ≤ T := by
    intro n _ hn; refine C.htau n (hn.trans ?_)
    have hHx := C.H_le_x; have hEx := C.E_le_x
    have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
    have h8x : (8 : ℝ) ≤ x := by linarith only [C.hx]
    calc 8 * (H_cur : ℝ) * E * L ≤ x * x * x * x := by gcongr
      _ = x ^ (4 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hdiag := reducedDiag_bound (a := a') C.E1 C.K1 C.L1 hMw C.hT1 C.hR1 C.hH1 ω w_rel hw htau_diag
  have hRE_le : (R_cur : ℝ) * E ≤ 8 * (a.natAbs : ℝ) * (K * L) := by
    have h1 : (R_cur : ℝ) * (Q * E) ≤ 8 * (a.natAbs : ℝ) * K * L :=
      (le_div_iff₀ (mul_pos hQpos hEpos)).mp C.hR_hi
    have h2 : (R_cur : ℝ) * E ≤ (R_cur : ℝ) * (Q * E) := by
      have : (R_cur : ℝ) * E = (R_cur : ℝ) * (1 * E) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ1 hEpos.le) hRpos.le
    linarith only [h1, h2]
  have hterm1 : (R_cur : ℝ) * ((R_cur : ℝ) * (H_cur : ℝ) * E * L * K) ≤
      8 * (a.natAbs : ℝ) * ((R_cur : ℝ) * K ^ 2 * L ^ 2 * (H_cur : ℝ)) := by
    calc (R_cur : ℝ) * ((R_cur : ℝ) * (H_cur : ℝ) * E * L * K)
        = ((R_cur : ℝ) * E) * ((R_cur : ℝ) * K * L * (H_cur : ℝ)) := by ring
      _ ≤ (8 * (a.natAbs : ℝ) * (K * L)) * ((R_cur : ℝ) * K * L * (H_cur : ℝ)) :=
          mul_le_mul_of_nonneg_right hRE_le (by positivity)
      _ = 8 * (a.natAbs : ℝ) * ((R_cur : ℝ) * K ^ 2 * L ^ 2 * (H_cur : ℝ)) := by ring
  have R := C.toLogRegime
  set r_max := Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x
  have hR_le : (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * x ^ r_max := by
    have hxpow : x ^ r_max = K * L / (Q * E) := by
      dsimp only [r_max]; rw [Real.rpow_sub hxpos, Real.rpow_sub hxpos, Real.rpow_add hxpos,
        rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos, rpow_log_div hx1 hQpos, rpow_log_div hx1 hEpos]; ring
    rw [hxpow]; exact C.hR_hi.trans_eq (by ring)
  have hdiag_exp := logRegime_diag R (r := r_max) le_rfl
  have hmain : x ^ r_max * K ^ 2 * L ^ 2 * (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) ≤
      K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
    refine le_rpow_of_log_div_le hx1 (by positivity) (by positivity) ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.rpow_pos_of_pos hxpos r_max).ne' (pow_pos hKpos 2).ne',
      Real.log_rpow hxpos, Real.log_pow, Real.log_pow,
      Real.log_mul (pow_pos hKpos 2).ne' (pow_pos hLpos 3).ne', Real.log_pow, Real.log_pow]
    have hlx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    push_cast; simp only [add_div, mul_div_assoc, div_self hlx, mul_one] at hdiag_exp ⊢
    linarith only [hdiag_exp]
  have hRK2L2H : (R_cur : ℝ) * K ^ 2 * L ^ 2 * (H_cur : ℝ) ≤
      8 * (a.natAbs : ℝ) * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
    have hH_le : (H_cur : ℝ) ≤ 64 * (a.natAbs : ℝ) * (H_cur : ℝ) := by nlinarith only [ha1, hH1R]
    calc (R_cur : ℝ) * K ^ 2 * L ^ 2 * (H_cur : ℝ)
        ≤ (8 * (a.natAbs : ℝ) * x ^ r_max) * K ^ 2 * L ^ 2 * (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) := by gcongr
      _ = (8 * (a.natAbs : ℝ)) * (x ^ r_max * K ^ 2 * L ^ 2 * (64 * (a.natAbs : ℝ) * (H_cur : ℝ))) := by ring
      _ ≤ (8 * (a.natAbs : ℝ)) * (K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = 8 * (a.natAbs : ℝ) * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by ring
  have ha12 : (1 : ℝ) ≤ (a.natAbs : ℝ) := ha1
  have hboth : (R_cur : ℝ) * ((R_cur : ℝ) * (H_cur : ℝ) * E * L * K + K * L * K * (H_cur : ℝ) * L) ≤
      9 * (a.natAbs : ℝ) * ((R_cur : ℝ) * K ^ 2 * L ^ 2 * (H_cur : ℝ)) := by
    have h2 : (R_cur : ℝ) * (K * L * K * (H_cur : ℝ) * L) ≤
        1 * (a.natAbs : ℝ) * ((R_cur : ℝ) * K ^ 2 * L ^ 2 * (H_cur : ℝ)) := by
      have heq : (R_cur : ℝ) * (K * L * K * (H_cur : ℝ) * L) = 1 * ((R_cur : ℝ) * K ^ 2 * L ^ 2 * (H_cur : ℝ)) := by ring
      rw [heq, one_mul, one_mul]; exact le_mul_of_one_le_left (by positivity) ha12
    linarith only [hterm1, h2]
  have hTnn : 0 ≤ T := zero_le_one.trans C.hT1
  calc (R_cur : ℝ) * ‖reducedDiag a' E K L R_cur H_cur ω w_rel‖
      ≤ (R_cur : ℝ) * (6400 * M_w ^ 2 * T ^ 2 *
          ((R_cur : ℝ) * (H_cur : ℝ) * E * L * K + K * L * K * (H_cur : ℝ) * L)) :=
        mul_le_mul_of_nonneg_left hdiag hRpos.le
    _ = 6400 * M_w ^ 2 * T ^ 2 *
          ((R_cur : ℝ) * ((R_cur : ℝ) * (H_cur : ℝ) * E * L * K + K * L * K * (H_cur : ℝ) * L)) := by ring
    _ ≤ 6400 * M_w ^ 2 * T ^ 2 * (9 * (a.natAbs : ℝ) * ((R_cur : ℝ) * K ^ 2 * L ^ 2 * (H_cur : ℝ))) :=
        mul_le_mul_of_nonneg_left hboth (by positivity)
    _ ≤ 6400 * M_w ^ 2 * T ^ 2 *
          (9 * (a.natAbs : ℝ) * (8 * (a.natAbs : ℝ) * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRK2L2H (by positivity)) (by positivity)
    _ = 460800 * ((a.natAbs : ℝ) ^ 2 * M_w ^ 2 * T ^ 2 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)) := by ring
    _ ≤ 10 ^ 6 * ((a.natAbs : ℝ) ^ 2 * M_w ^ 2 * T ^ 2 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring


private lemma stageAMid_eq_slice_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 : ℕ} {ω : ℝ} {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w) :
    let K_L : ℕ := Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1
    (R_cur : ℝ) * ‖∑ lbl ∈ idxEq E L R_cur k_e0 1,
      w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAMid a' K L K_L lbl h₁ h₂‖ ≤
      10 ^ 5 * stageBEqConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T * (1 + Real.log x) ^ 4 *
        K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 50) := by
  intro K_L
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlogx_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have hTnn : 0 ≤ T := zero_le_one.trans C.hT1
  set J_m : ℕ := 3 * (Nat.log 2 ⌊32 * (H_cur : ℝ) * E * L⌋₊ + 1)
  set K_S : ℕ := Nat.log 2 ⌊4 * (R_cur : ℝ) * E⌋₊ + 1

  have hper_lbl : ∀ lbl ∈ idxEq E L R_cur k_e0 1,
      w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        (∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAMid a' K L K_L lbl h₁ h₂) =
      ∑ k_S ∈ Finset.range K_S, ∑ σ_pos : Bool, ∑ ρ_pos : Bool,
        ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
          ∑ S ∈ (dyadicIco k_S).filter (fun S =>
              S ∣ lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 ∧
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2).Coprime S),
            ((ArithmeticFunction.moebius S : ℂ) *
              (w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2))) *
            stageBSlicedSum σ_pos ρ_pos S (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
              (B_crt lbl.1 lbl.2.1 lbl.2.2.1)
              (mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
                (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
                (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2)) := by
    intro lbl hlbl
    have hval := (Finset.mem_filter.mp hlbl).1
    obtain ⟨hr, he1, he2, hl1_ge2, hl2_ge2, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval
    obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
    obtain ⟨hr_m, h2⟩ := Finset.mem_product.mp hmb
    obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
    obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
    obtain ⟨hl1_m, hl2_m⟩ := Finset.mem_product.mp h4
    have hr_le : (lbl.1 : ℝ) ≤ 2 * (R_cur : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).2
    have he1_le : (lbl.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
    have he2_le : (lbl.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
    have hl1_le : (lbl.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
    have hl2_le : (lbl.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
    have hJm : 8 * (H_cur : ℝ) * max ((e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℕ) : ℝ)
        ((e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ (J_m + 1) := by
      have hu : ((e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℕ) : ℝ) ≤ 4 * E * L := by
        have h1 : e1p_crt lbl.2.1 lbl.2.2.1 ≤ lbl.2.1 := Nat.div_le_self _ _
        have h2' : l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 ≤ lbl.2.2.2.2 := Nat.div_le_self _ _
        rw [Nat.cast_mul]; calc _ ≤ (2 * E) * (2 * L) := mul_le_mul ((Nat.cast_le.mpr h1).trans he1_le) ((Nat.cast_le.mpr h2').trans hl2_le) (Nat.cast_nonneg _) (by positivity)
          _ = 4 * E * L := by ring
      have hv : ((e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℕ) : ℝ) ≤ 4 * E * L := by
        have h1 : e2p_crt lbl.2.1 lbl.2.2.1 ≤ lbl.2.2.1 := Nat.div_le_self _ _
        have h2' : l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 ≤ lbl.2.2.2.1 := Nat.div_le_self _ _
        rw [Nat.cast_mul]; calc _ ≤ (2 * E) * (2 * L) := mul_le_mul ((Nat.cast_le.mpr h1).trans he2_le) ((Nat.cast_le.mpr h2').trans hl1_le) (Nat.cast_nonneg _) (by positivity)
          _ = 4 * E * L := by ring
      have h32 : 1 ≤ 32 * (H_cur : ℝ) * E * L := by
        have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
        have hEL : 1 ≤ E * L := one_le_mul_of_one_le_of_one_le C.E1 C.L1
        nlinarith only [hH1R, hEL]
      calc 8 * (H_cur : ℝ) * max _ _ ≤ 8 * (H_cur : ℝ) * (4 * E * L) :=
            mul_le_mul_of_nonneg_left (max_le hu hv) (by positivity)
        _ = 32 * (H_cur : ℝ) * E * L := by ring
        _ ≤ (3 / 2 : ℝ) ^ (J_m + 1) := three_halves_pow_ge h32
    have hre0_lt : lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 < 2 ^ K_S := by
      have hre0_le : lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 ≤ ⌊4 * (R_cur : ℝ) * E⌋₊ := by
        refine Nat.le_floor ?_
        have he0_le : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * E :=
          (Nat.cast_le.mpr (Nat.gcd_le_left _ he1)).trans he1_le
        rw [Nat.cast_mul]; calc _ ≤ (2 * (R_cur : ℝ)) * (2 * E) := by gcongr
          _ = 4 * (R_cur : ℝ) * E := by ring
      exact hre0_le.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊4 * (R_cur : ℝ) * E⌋₊)
    rw [stageAMid_eq_sum_stageBSlicedSum C.ha' C.K1 C.L1 C.hH1 ω K_L J_m hr he1 he2 (by omega) (by omega) hJm,
      sum_divisors_filter_eq_dyadic (Nat.mul_pos hr (e0_pos he1)) hre0_lt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k_S _ => ?_
    rw [Finset.mul_sum]
    have hpush : ∀ S, (w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2)) *
        ((ArithmeticFunction.moebius S : ℂ) *
          ∑ σ_pos : Bool, ∑ ρ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
            stageBSlicedSum σ_pos ρ_pos S (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
              (B_crt lbl.1 lbl.2.1 lbl.2.2.1)
              (mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
                (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
                (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2))) =
        ∑ σ_pos : Bool, ∑ ρ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
          ((ArithmeticFunction.moebius S : ℂ) *
            (w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2))) *
          stageBSlicedSum σ_pos ρ_pos S (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
            (B_crt lbl.1 lbl.2.1 lbl.2.2.1)
            (mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
            (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
            (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
              (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
              (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2)) := fun S => by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hpush]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ_pos _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ_pos _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k_l _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hper_lbl]

  rw [Finset.sum_comm]
  have hswap1 : ∀ k_S, (∑ lbl ∈ idxEq E L R_cur k_e0 1, ∑ σ_pos : Bool, ∑ ρ_pos : Bool,
        ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
          ∑ S ∈ (dyadicIco k_S).filter (fun S =>
              S ∣ lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 ∧
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2).Coprime S),
            ((ArithmeticFunction.moebius S : ℂ) *
              (w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2))) *
            stageBSlicedSum σ_pos ρ_pos S (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
              (B_crt lbl.1 lbl.2.1 lbl.2.2.1)
              (mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
                (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
                (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2))) =
      ∑ σ_pos : Bool, ∑ ρ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
        ∑ p ∈ ((idxEq E L R_cur k_e0 1) ×ˢ dyadicIco k_S).filter (fun p =>
            p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧
            (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2),
          ((ArithmeticFunction.moebius p.2 : ℂ) *
            (w_rel p.1.1 p.1.2.1 p.1.2.2.2.1 * star (w_rel p.1.1 p.1.2.2.1 p.1.2.2.2.2))) *
          stageBSlicedSum σ_pos ρ_pos p.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
            (B_crt p.1.1 p.1.2.1 p.1.2.2.1)
            (mu_crt p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
            (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
            (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
              (e1p_crt p.1.2.1 p.1.2.2.1 * l2p_crt p.1.2.2.2.1 p.1.2.2.2.2)
              (e2p_crt p.1.2.1 p.1.2.2.1 * l1p_crt p.1.2.2.2.1 p.1.2.2.2.2)) := fun k_S => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ_pos _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ_pos _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k_l _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j_m _ => ?_
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun lbl _ => Finset.sum_filter _ _
  simp_rw [hswap1]
  set B_blk : ℝ := stageBEqConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T * (1 + Real.log x) *
    K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 50)
  have hBblk_nn : 0 ≤ B_blk := by have := stageBEqConst_nonneg; dsimp only [B_blk]; positivity

  have hnorm_5 : (R_cur : ℝ) * ‖∑ k_S ∈ Finset.range K_S, ∑ σ_pos : Bool, ∑ ρ_pos : Bool,
        ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
          ∑ p ∈ ((idxEq E L R_cur k_e0 1) ×ˢ dyadicIco k_S).filter (fun p =>
              p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧
              (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2),
            ((ArithmeticFunction.moebius p.2 : ℂ) *
              (w_rel p.1.1 p.1.2.1 p.1.2.2.2.1 * star (w_rel p.1.1 p.1.2.2.1 p.1.2.2.2.2))) *
            stageBSlicedSum σ_pos ρ_pos p.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
              (B_crt p.1.1 p.1.2.1 p.1.2.2.1)
              (mu_crt p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
              (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
              (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
                (e1p_crt p.1.2.1 p.1.2.2.1 * l2p_crt p.1.2.2.2.1 p.1.2.2.2.2)
                (e2p_crt p.1.2.1 p.1.2.2.1 * l1p_crt p.1.2.2.2.1 p.1.2.2.2.2))‖ ≤
      (4 * (K_S : ℝ) * ((K_L + 1 : ℕ) : ℝ) * (J_m : ℝ)) * B_blk := by
    refine (?_ : _ ≤ ∑ _k_S ∈ Finset.range K_S, ∑ _σ_pos : Bool, ∑ _ρ_pos : Bool,
          ∑ _k_l ∈ Finset.range (K_L + 1), ∑ _j_m ∈ Finset.range J_m, B_blk).trans_eq ?_
    · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k_S _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun σ_pos _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ_pos _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k_l hkl_m => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j_m _ => ?_
      exact stageB_block_eq_bound σ_pos ρ_pos C hMw hw (Nat.le_of_lt_succ (Finset.mem_range.mp hkl_m))
    · simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      push_cast; ring

  have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
  have hKS_le : (K_S : ℝ) ≤ 10 * (1 + Real.log x) := by
    have h4RE1 : 1 ≤ 4 * (R_cur : ℝ) * E := by
      have h1 : (1 : ℝ) ≤ (R_cur : ℝ) := by exact_mod_cast C.hR1
      nlinarith only [h1, C.E1]
    have h4RE_x4 : 4 * (R_cur : ℝ) * E ≤ x ^ (4 : ℝ) := by
      have hR := C.R_le_x2; have hE := C.E_le_x; have h4x : (4 : ℝ) ≤ x := by linarith only [C.hx]
      calc 4 * (R_cur : ℝ) * E ≤ x * x ^ (2 : ℝ) * x := by gcongr
        _ = x ^ (4 : ℝ) := by rw [Real.rpow_two, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
    have hlg := (Real.log_le_log (by positivity) h4RE_x4).trans_eq (Real.log_rpow hxpos 4)
    have h1 := natLog2_add_one_le h4RE1
    dsimp only [K_S]; linarith only [h1, hlg, hlogx_nn]
  have hKL_le : ((K_L + 1 : ℕ) : ℝ) ≤ 20 * (1 + Real.log x) := by
    set X := 40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)
    have hX_le_x8 : X ≤ x ^ (8 : ℝ) := by
      have hR := C.R_le_x2; have hE := C.E_le_x
      have hE01 : (1 : ℝ) ≤ ((2 ^ k_e0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
      have h40 : (40 : ℝ) ≤ x ^ (2 : ℝ) := by
        have h1 : (40 : ℝ) ≤ 16 ^ 2 := by norm_num
        exact h1.trans (by rw [Real.rpow_two]; exact pow_le_pow_left₀ (by norm_num) C.hx 2)
      have hxe : x ^ (ε / 2000) ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε_le])).trans_eq (Real.rpow_one x)
      calc X = (40 * (R_cur : ℝ) * E ^ 2 * L * x ^ (ε / 2000)) / ((2 ^ k_e0 : ℕ) : ℝ) := by
            dsimp only [X]; ring
        _ ≤ 40 * (R_cur : ℝ) * E ^ 2 * L * x ^ (ε / 2000) := div_le_self (by positivity) hE01
        _ ≤ x ^ (2 : ℝ) * x ^ (2 : ℝ) * x ^ 2 * x * x := by gcongr
        _ = x ^ (8 : ℝ) := by rw [Real.rpow_two, show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]; ring
    by_cases hX1 : 1 ≤ X
    · have h1 := natLog2_add_one_le hX1
      have hlg := (Real.log_le_log (by positivity) hX_le_x8).trans_eq (Real.log_rpow hxpos 8)
      have hKL_eq : K_L = Nat.log 2 ⌊X⌋₊ + 1 := rfl
      rw [hKL_eq]; push_cast at h1 ⊢; linarith only [h1, hlg, hlogx_nn]
    · have hfl0 : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (not_le.mp hX1)
      have hkl1 : K_L = 1 := by dsimp only [K_L]; rw [hfl0]; simp
      rw [hkl1]; push_cast; linarith only [hlogx_nn]
  have hJm_le : (J_m : ℝ) ≤ 30 * (1 + Real.log x) := by
    have h32 : 1 ≤ 32 * (H_cur : ℝ) * E * L := by
      have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
      have hEL : 1 ≤ E * L := one_le_mul_of_one_le_of_one_le C.E1 C.L1
      nlinarith only [hH1R, hEL]
    have h32_x5 : 32 * (H_cur : ℝ) * E * L ≤ x ^ (5 : ℝ) := by
      have hHx := C.H_le_x; have hEx := C.E_le_x
      have h32x2 : (32 : ℝ) ≤ x ^ (2 : ℝ) := by
        have h1 : (32 : ℝ) ≤ 16 ^ 2 := by norm_num
        exact h1.trans (by rw [Real.rpow_two]; exact pow_le_pow_left₀ (by norm_num) C.hx 2)
      calc 32 * (H_cur : ℝ) * E * L ≤ x ^ (2 : ℝ) * x * x * x := by gcongr
        _ = x ^ (5 : ℝ) := by rw [Real.rpow_two, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; ring
    have h1 := natLog2_add_one_le h32
    have hlg := (Real.log_le_log (by positivity) h32_x5).trans_eq (Real.log_rpow hxpos 5)
    dsimp only [J_m]; push_cast at h1 ⊢; linarith only [h1, hlg, hlogx_nn]
  have hcnt : 4 * (K_S : ℝ) * ((K_L + 1 : ℕ) : ℝ) * (J_m : ℝ) ≤ 10 ^ 5 * (1 + Real.log x) ^ 3 := by
    calc 4 * (K_S : ℝ) * ((K_L + 1 : ℕ) : ℝ) * (J_m : ℝ)
        ≤ 4 * (10 * (1 + Real.log x)) * (20 * (1 + Real.log x)) * (30 * (1 + Real.log x)) := by gcongr
      _ = 24000 * (1 + Real.log x) ^ 3 := by ring
      _ ≤ 10 ^ 5 * (1 + Real.log x) ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine hnorm_5.trans ((mul_le_mul_of_nonneg_right hcnt hBblk_nn).trans_eq ?_)
  dsimp only [B_blk]; ring


private lemma stageAMid_ne_slice_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 k_n0 : ℕ} {ω : ℝ} {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w) :
    let K_L : ℕ := Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1
    (R_cur : ℝ) * ‖∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
      w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAMid a' K L K_L lbl h₁ h₂‖ ≤
      10 ^ 5 * stageBNeConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 6 *
        K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100) := by
  intro K_L
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlogx_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have hTnn : 0 ≤ T := zero_le_one.trans C.hT1
  set J_m : ℕ := 3 * (Nat.log 2 ⌊32 * (H_cur : ℝ) * E * L⌋₊ + 1)
  set K_S : ℕ := Nat.log 2 ⌊4 * (R_cur : ℝ) * E⌋₊ + 1
  have hper_lbl : ∀ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
      w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        (∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAMid a' K L K_L lbl h₁ h₂) =
      ∑ k_S ∈ Finset.range K_S, ∑ σ_pos : Bool, ∑ ρ_pos : Bool,
        ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
          ∑ S ∈ (dyadicIco k_S).filter (fun S =>
              S ∣ lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 ∧
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2).Coprime S),
            ((ArithmeticFunction.moebius S : ℂ) *
              (w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2))) *
            stageBSlicedSum σ_pos ρ_pos S (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
              (B_crt lbl.1 lbl.2.1 lbl.2.2.1)
              (mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
                (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
                (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2)) := by
    intro lbl hlbl
    have hval := (Finset.mem_filter.mp hlbl).1
    obtain ⟨hr, he1, he2, hl1_ge2, hl2_ge2, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval
    obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
    obtain ⟨hr_m, h2⟩ := Finset.mem_product.mp hmb
    obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
    obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
    obtain ⟨hl1_m, hl2_m⟩ := Finset.mem_product.mp h4
    have hr_le : (lbl.1 : ℝ) ≤ 2 * (R_cur : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).2
    have he1_le : (lbl.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
    have he2_le : (lbl.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
    have hl1_le : (lbl.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
    have hl2_le : (lbl.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
    have hJm : 8 * (H_cur : ℝ) * max ((e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℕ) : ℝ)
        ((e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ (J_m + 1) := by
      have hu : ((e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℕ) : ℝ) ≤ 4 * E * L := by
        have h1 : e1p_crt lbl.2.1 lbl.2.2.1 ≤ lbl.2.1 := Nat.div_le_self _ _
        have h2' : l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 ≤ lbl.2.2.2.2 := Nat.div_le_self _ _
        rw [Nat.cast_mul]; calc _ ≤ (2 * E) * (2 * L) := mul_le_mul ((Nat.cast_le.mpr h1).trans he1_le) ((Nat.cast_le.mpr h2').trans hl2_le) (Nat.cast_nonneg _) (by positivity)
          _ = 4 * E * L := by ring
      have hv : ((e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℕ) : ℝ) ≤ 4 * E * L := by
        have h1 : e2p_crt lbl.2.1 lbl.2.2.1 ≤ lbl.2.2.1 := Nat.div_le_self _ _
        have h2' : l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 ≤ lbl.2.2.2.1 := Nat.div_le_self _ _
        rw [Nat.cast_mul]; calc _ ≤ (2 * E) * (2 * L) := mul_le_mul ((Nat.cast_le.mpr h1).trans he2_le) ((Nat.cast_le.mpr h2').trans hl1_le) (Nat.cast_nonneg _) (by positivity)
          _ = 4 * E * L := by ring
      have h32 : 1 ≤ 32 * (H_cur : ℝ) * E * L := by
        have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
        have hEL : 1 ≤ E * L := one_le_mul_of_one_le_of_one_le C.E1 C.L1
        nlinarith only [hH1R, hEL]
      calc 8 * (H_cur : ℝ) * max _ _ ≤ 8 * (H_cur : ℝ) * (4 * E * L) :=
            mul_le_mul_of_nonneg_left (max_le hu hv) (by positivity)
        _ = 32 * (H_cur : ℝ) * E * L := by ring
        _ ≤ (3 / 2 : ℝ) ^ (J_m + 1) := three_halves_pow_ge h32
    have hre0_lt : lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 < 2 ^ K_S := by
      have hre0_le : lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 ≤ ⌊4 * (R_cur : ℝ) * E⌋₊ := by
        refine Nat.le_floor ?_
        have he0_le : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * E :=
          (Nat.cast_le.mpr (Nat.gcd_le_left _ he1)).trans he1_le
        rw [Nat.cast_mul]; calc _ ≤ (2 * (R_cur : ℝ)) * (2 * E) := by gcongr
          _ = 4 * (R_cur : ℝ) * E := by ring
      exact hre0_le.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊4 * (R_cur : ℝ) * E⌋₊)
    rw [stageAMid_eq_sum_stageBSlicedSum C.ha' C.K1 C.L1 C.hH1 ω K_L J_m hr he1 he2 (by omega) (by omega) hJm,
      sum_divisors_filter_eq_dyadic (Nat.mul_pos hr (e0_pos he1)) hre0_lt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k_S _ => ?_
    rw [Finset.mul_sum]
    have hpush : ∀ S, (w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2)) *
        ((ArithmeticFunction.moebius S : ℂ) *
          ∑ σ_pos : Bool, ∑ ρ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
            stageBSlicedSum σ_pos ρ_pos S (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
              (B_crt lbl.1 lbl.2.1 lbl.2.2.1)
              (mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
                (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
                (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2))) =
        ∑ σ_pos : Bool, ∑ ρ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
          ((ArithmeticFunction.moebius S : ℂ) *
            (w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2))) *
          stageBSlicedSum σ_pos ρ_pos S (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
            (B_crt lbl.1 lbl.2.1 lbl.2.2.1)
            (mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
            (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
            (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
              (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
              (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2)) := fun S => by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hpush]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ_pos _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ_pos _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k_l _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hper_lbl]
  rw [Finset.sum_comm]
  have hswap1 : ∀ k_S, (∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1, ∑ σ_pos : Bool, ∑ ρ_pos : Bool,
        ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
          ∑ S ∈ (dyadicIco k_S).filter (fun S =>
              S ∣ lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 ∧
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2).Coprime S),
            ((ArithmeticFunction.moebius S : ℂ) *
              (w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2))) *
            stageBSlicedSum σ_pos ρ_pos S (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
              (B_crt lbl.1 lbl.2.1 lbl.2.2.1)
              (mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
              (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
                (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
                (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2))) =
      ∑ σ_pos : Bool, ∑ ρ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
        ∑ g_hi : Bool, ∑ p ∈ idxNePart E L R_cur k_e0 k_n0 k_S g_hi,
          ((ArithmeticFunction.moebius p.2 : ℂ) *
            (w_rel p.1.1 p.1.2.1 p.1.2.2.2.1 * star (w_rel p.1.1 p.1.2.2.1 p.1.2.2.2.2))) *
          stageBSlicedSum σ_pos ρ_pos p.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
            (B_crt p.1.1 p.1.2.1 p.1.2.2.1)
            (mu_crt p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
            (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
            (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
              (e1p_crt p.1.2.1 p.1.2.2.1 * l2p_crt p.1.2.2.2.1 p.1.2.2.2.2)
              (e2p_crt p.1.2.1 p.1.2.2.1 * l1p_crt p.1.2.2.2.1 p.1.2.2.2.2)) := fun k_S => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ_pos _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ_pos _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k_l _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j_m _ => ?_
    rw [← idxNePart_sum_bool, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun lbl _ => Finset.sum_filter _ _
  simp_rw [hswap1]
  set B_blk : ℝ := stageBNeConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 *
    K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100)
  have hBblk_nn : 0 ≤ B_blk := by have := stageBNeConst_nonneg; dsimp only [B_blk]; positivity
  have hnorm_6 : (R_cur : ℝ) * ‖∑ k_S ∈ Finset.range K_S, ∑ σ_pos : Bool, ∑ ρ_pos : Bool,
        ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m, ∑ g_hi : Bool,
          ∑ p ∈ idxNePart E L R_cur k_e0 k_n0 k_S g_hi,
            ((ArithmeticFunction.moebius p.2 : ℂ) *
              (w_rel p.1.1 p.1.2.1 p.1.2.2.2.1 * star (w_rel p.1.1 p.1.2.2.1 p.1.2.2.2.2))) *
            stageBSlicedSum σ_pos ρ_pos p.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
              (B_crt p.1.1 p.1.2.1 p.1.2.2.1)
              (mu_crt p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
              (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)
              (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
                (e1p_crt p.1.2.1 p.1.2.2.1 * l2p_crt p.1.2.2.2.1 p.1.2.2.2.2)
                (e2p_crt p.1.2.1 p.1.2.2.1 * l1p_crt p.1.2.2.2.1 p.1.2.2.2.2))‖ ≤
      (8 * (K_S : ℝ) * ((K_L + 1 : ℕ) : ℝ) * (J_m : ℝ)) * B_blk := by
    refine (?_ : _ ≤ ∑ _k_S ∈ Finset.range K_S, ∑ _σ_pos : Bool, ∑ _ρ_pos : Bool,
          ∑ _k_l ∈ Finset.range (K_L + 1), ∑ _j_m ∈ Finset.range J_m, ∑ _g_hi : Bool, B_blk).trans_eq ?_
    · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k_S _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun σ_pos _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ_pos _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k_l hkl_m => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j_m _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun g_hi _ => ?_
      exact stageB_block_ne_bound σ_pos ρ_pos g_hi C hMw hw (Nat.le_of_lt_succ (Finset.mem_range.mp hkl_m))
    · simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      push_cast; ring
  have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
  have hKS_le : (K_S : ℝ) ≤ 10 * (1 + Real.log x) := by
    have h4RE1 : 1 ≤ 4 * (R_cur : ℝ) * E := by
      have h1 : (1 : ℝ) ≤ (R_cur : ℝ) := by exact_mod_cast C.hR1
      nlinarith only [h1, C.E1]
    have h4RE_x4 : 4 * (R_cur : ℝ) * E ≤ x ^ (4 : ℝ) := by
      have hR := C.R_le_x2; have hE := C.E_le_x; have h4x : (4 : ℝ) ≤ x := by linarith only [C.hx]
      calc 4 * (R_cur : ℝ) * E ≤ x * x ^ (2 : ℝ) * x := by gcongr
        _ = x ^ (4 : ℝ) := by rw [Real.rpow_two, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
    have hlg := (Real.log_le_log (by positivity) h4RE_x4).trans_eq (Real.log_rpow hxpos 4)
    have h1 := natLog2_add_one_le h4RE1
    dsimp only [K_S]; linarith only [h1, hlg, hlogx_nn]
  have hKL_le : ((K_L + 1 : ℕ) : ℝ) ≤ 20 * (1 + Real.log x) := by
    set X := 40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)
    have hX_le_x8 : X ≤ x ^ (8 : ℝ) := by
      have hR := C.R_le_x2; have hE := C.E_le_x
      have hE01 : (1 : ℝ) ≤ ((2 ^ k_e0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
      have h40 : (40 : ℝ) ≤ x ^ (2 : ℝ) := by
        have h1 : (40 : ℝ) ≤ 16 ^ 2 := by norm_num
        exact h1.trans (by rw [Real.rpow_two]; exact pow_le_pow_left₀ (by norm_num) C.hx 2)
      have hxe : x ^ (ε / 2000) ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε_le])).trans_eq (Real.rpow_one x)
      calc X = (40 * (R_cur : ℝ) * E ^ 2 * L * x ^ (ε / 2000)) / ((2 ^ k_e0 : ℕ) : ℝ) := by
            dsimp only [X]; ring
        _ ≤ 40 * (R_cur : ℝ) * E ^ 2 * L * x ^ (ε / 2000) := div_le_self (by positivity) hE01
        _ ≤ x ^ (2 : ℝ) * x ^ (2 : ℝ) * x ^ 2 * x * x := by gcongr
        _ = x ^ (8 : ℝ) := by rw [Real.rpow_two, show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]; ring
    by_cases hX1 : 1 ≤ X
    · have h1 := natLog2_add_one_le hX1
      have hlg := (Real.log_le_log (by positivity) hX_le_x8).trans_eq (Real.log_rpow hxpos 8)
      have hKL_eq : K_L = Nat.log 2 ⌊X⌋₊ + 1 := rfl
      rw [hKL_eq]; push_cast at h1 ⊢; linarith only [h1, hlg, hlogx_nn]
    · have hfl0 : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (not_le.mp hX1)
      have hkl1 : K_L = 1 := by dsimp only [K_L]; rw [hfl0]; simp
      rw [hkl1]; push_cast; linarith only [hlogx_nn]
  have hJm_le : (J_m : ℝ) ≤ 30 * (1 + Real.log x) := by
    have h32 : 1 ≤ 32 * (H_cur : ℝ) * E * L := by
      have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
      have hEL : 1 ≤ E * L := one_le_mul_of_one_le_of_one_le C.E1 C.L1
      nlinarith only [hH1R, hEL]
    have h32_x5 : 32 * (H_cur : ℝ) * E * L ≤ x ^ (5 : ℝ) := by
      have hHx := C.H_le_x; have hEx := C.E_le_x
      have h32x2 : (32 : ℝ) ≤ x ^ (2 : ℝ) := by
        have h1 : (32 : ℝ) ≤ 16 ^ 2 := by norm_num
        exact h1.trans (by rw [Real.rpow_two]; exact pow_le_pow_left₀ (by norm_num) C.hx 2)
      calc 32 * (H_cur : ℝ) * E * L ≤ x ^ (2 : ℝ) * x * x * x := by gcongr
        _ = x ^ (5 : ℝ) := by rw [Real.rpow_two, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; ring
    have h1 := natLog2_add_one_le h32
    have hlg := (Real.log_le_log (by positivity) h32_x5).trans_eq (Real.log_rpow hxpos 5)
    dsimp only [J_m]; push_cast at h1 ⊢; linarith only [h1, hlg, hlogx_nn]
  have hcnt : 8 * (K_S : ℝ) * ((K_L + 1 : ℕ) : ℝ) * (J_m : ℝ) ≤ 10 ^ 5 * (1 + Real.log x) ^ 3 := by
    calc 8 * (K_S : ℝ) * ((K_L + 1 : ℕ) : ℝ) * (J_m : ℝ)
        ≤ 8 * (10 * (1 + Real.log x)) * (20 * (1 + Real.log x)) * (30 * (1 + Real.log x)) := by gcongr
      _ = 48000 * (1 + Real.log x) ^ 3 := by ring
      _ ≤ 10 ^ 5 * (1 + Real.log x) ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine hnorm_6.trans ((mul_le_mul_of_nonneg_right hcnt hBblk_nn).trans_eq ?_)
  dsimp only [B_blk]; ring






theorem reducedOuterSq_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_sq : ℝ, 1 ≤ C_sq ∧
      ∀ {a a' : ℤ} {c₁ c₂ x Q K L M E T M_w : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
        {w_rel : ℕ → ℕ → ℕ → ℂ},
        LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω →
        0 ≤ M_w → (∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w) →
        (R_cur : ℝ) * reducedOuterSq a' E K L R_cur H_cur ω w_rel ≤
          C_sq * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 8 *
            K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
  obtain ⟨C_hi, hChi, hhigh⟩ := stageAHigh_slice_bound ε hε
  let C_sq : ℝ := 10 ^ 9 * (1 + C_hi + stageBEqConst + stageBNeConst)
  have hCsq_one : 1 ≤ C_sq := by
    have h1 := stageBEqConst_one_le; have h2 := stageBNeConst_one_le
    dsimp only [C_sq]; linarith only [hChi, h1, h2]
  refine ⟨C_sq, hCsq_one, ?_⟩
  intro a a' c₁ c₂ x Q K L M E T M_w R_cur H_cur ω w_rel C hMw hw
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlogx_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
  have hlog1 : 1 ≤ 1 + Real.log x := by linarith only [hlogx_nn]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
  have hT1 := C.hT1

  have hsplit_top : (R_cur : ℝ) * reducedOuterSq a' E K L R_cur H_cur ω w_rel ≤
      (R_cur : ℝ) * ‖reducedDiag a' E K L R_cur H_cur ω w_rel‖ +
      (R_cur : ℝ) * ‖reducedOffDiag a' E K L R_cur H_cur ω w_rel‖ := by
    have hnn := reducedOuterSq_nonneg a' E K L R_cur H_cur ω w_rel
    have hnorm : reducedOuterSq a' E K L R_cur H_cur ω w_rel ≤
        ‖reducedDiag a' E K L R_cur H_cur ω w_rel‖ + ‖reducedOffDiag a' E K L R_cur H_cur ω w_rel‖ := by
      calc reducedOuterSq a' E K L R_cur H_cur ω w_rel
          = ‖((reducedOuterSq a' E K L R_cur H_cur ω w_rel : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖reducedDiag a' E K L R_cur H_cur ω w_rel + reducedOffDiag a' E K L R_cur H_cur ω w_rel‖ := by
            rw [reducedOuterSq_eq_diag_add_offDiag]
        _ ≤ _ := norm_add_le _ _
    linarith only [mul_le_mul_of_nonneg_left hnorm hRpos.le]

  set K_e0 : ℕ := Nat.log 2 ⌊2 * E⌋₊ + 1
  set K_n0 : ℕ := Nat.log 2 ⌊2 * L⌋₊ + 1
  have hKe0_le : (K_e0 : ℝ) ≤ 6 * (1 + Real.log x) := by
    have h2E1 : 1 ≤ 2 * E := by linarith only [C.E1]
    have h2E_x2 : 2 * E ≤ x ^ (2 : ℝ) := by
      have hEx := C.E_le_x; have h2x : (2 : ℝ) ≤ x := by linarith only [C.hx]
      calc 2 * E ≤ x * x := by gcongr
        _ = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
    have h1 := natLog2_add_one_le h2E1
    have hlg := (Real.log_le_log (by positivity) h2E_x2).trans_eq (Real.log_rpow hxpos 2)
    dsimp only [K_e0]; linarith only [h1, hlg, hlogx_nn]
  have hKn0_le : (K_n0 : ℝ) ≤ 6 * (1 + Real.log x) := by
    have h2L1 : 1 ≤ 2 * L := by linarith only [C.L1]
    have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
    have h2L_x2 : 2 * L ≤ x ^ (2 : ℝ) := by
      have h2x : (2 : ℝ) ≤ x := by linarith only [C.hx]
      calc 2 * L ≤ x * x := by gcongr
        _ = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
    have h1 := natLog2_add_one_le h2L1
    have hlg := (Real.log_le_log (by positivity) h2L_x2).trans_eq (Real.log_rpow hxpos 2)
    dsimp only [K_n0]; linarith only [h1, hlg, hlogx_nn]

  set Base : ℝ := (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 8 *
    K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)
  have hBase_nn : 0 ≤ Base := by dsimp only [Base]; positivity
  have hxp_third : x ^ (-(1 : ℝ) / 3) ≤ x ^ (-(48 : ℝ) * ε / 100) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε_le])
  have hxp_two : x ^ (-(2 : ℝ)) ≤ x ^ (-(48 : ℝ) * ε / 100) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε_le])
  have hxp_50 : x ^ (-(1 : ℝ) / 50) ≤ x ^ (-(48 : ℝ) * ε / 100) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε_le])
  have hxp_75 : x ^ (-(75 : ℝ) * ε / 100) ≤ x ^ (-(48 : ℝ) * ε / 100) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε])
  have ha14 : (1 : ℝ) ≤ (a.natAbs : ℝ) ^ 4 := one_le_pow₀ ha1
  have ha1_4 : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ 4 := (pow_one _).symm.trans_le (pow_le_pow_right₀ ha1 (by decide))
  have ha2_4 : (a.natAbs : ℝ) ^ 2 ≤ (a.natAbs : ℝ) ^ 4 := pow_le_pow_right₀ ha1 (by decide)
  have hT08 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ hT1
  have hT18 : T ≤ T ^ 8 := (pow_one _).symm.trans_le (pow_le_pow_right₀ hT1 (by decide))
  have hT28 : T ^ 2 ≤ T ^ 8 := pow_le_pow_right₀ hT1 (by decide)
  have hT38 : T ^ 3 ≤ T ^ 8 := pow_le_pow_right₀ hT1 (by decide)
  have hlg08 : (1 : ℝ) ≤ (1 + Real.log x) ^ 8 := one_le_pow₀ hlog1
  have hlg18 : (1 + Real.log x) ≤ (1 + Real.log x) ^ 8 := (pow_one _).symm.trans_le (pow_le_pow_right₀ hlog1 (by decide))
  have hlg28 : (1 + Real.log x) ^ 2 ≤ (1 + Real.log x) ^ 8 := pow_le_pow_right₀ hlog1 (by decide)
  have hlg58 : (1 + Real.log x) ^ 5 ≤ (1 + Real.log x) ^ 8 := pow_le_pow_right₀ hlog1 (by decide)

  have hslice_3way : ∀ (S_lbl : Finset OffLabel) (K_L : ℕ),
      (∀ lbl ∈ S_lbl, lbl ∈ validLabels E L R_cur) →
      (∑ lbl ∈ S_lbl,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAInnerSum a' K L lbl h₁ h₂) =
      (∑ lbl ∈ S_lbl,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAZero a' K L lbl h₁ h₂) +
      (∑ lbl ∈ S_lbl,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAMid a' K L K_L lbl h₁ h₂) +
      (∑ lbl ∈ S_lbl,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAHigh a' K L K_L lbl h₁ h₂) := fun S_lbl K_L hS => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lbl hlbl => ?_
    obtain ⟨hr, he1, he2, _, _, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 (hS lbl hlbl)
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [stageAInnerSum_eq_split a' hKpos hLpos K_L (B_crt_pos hr he1 he2) h₁ h₂]; ring

  have hdiag_B : (R_cur : ℝ) * ‖reducedDiag a' E K L R_cur H_cur ω w_rel‖ ≤ 10 ^ 6 * Base := by
    refine (reducedDiag_mul_R_bound C hMw hw).trans ?_
    have hBase_eq : 10 ^ 6 * Base =
        10 ^ 6 * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 8 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
      dsimp only [Base]; ring
    have : 10 ^ 6 * (a.natAbs : ℝ) ^ 2 * M_w ^ 2 * T ^ 2 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) =
        10 ^ 6 * (a.natAbs : ℝ) ^ 2 * M_w ^ 2 * T ^ 2 * 1 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by ring
    rw [hBase_eq, this]; gcongr
  have hEq_per : ∀ k_e0 ∈ Finset.range K_e0,
      (R_cur : ℝ) * ‖∑ lbl ∈ idxEq E L R_cur k_e0 1,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAInnerSum a' K L lbl h₁ h₂‖ ≤
        (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 *
          (1 + Real.log x) ^ 4 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
    intro k_e0 _
    set K_L : ℕ := Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1
    rw [hslice_3way (idxEq E L R_cur k_e0 1) K_L (fun lbl hlbl => (Finset.mem_filter.mp hlbl).1)]
    have htri3 : ∀ u v w : ℂ, ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := fun u v w =>
      (norm_add_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)
    refine (mul_le_mul_of_nonneg_left (htri3 _ _ _) hRpos.le).trans ?_
    have h0 := stageAZero_eq_block_bound (k_e0 := k_e0) C hMw hw
    have hm := stageAMid_eq_slice_bound (k_e0 := k_e0) C hMw hw
    have hh := hhigh (idxEq E L R_cur k_e0 1) C hMw hw
      (fun lbl hlbl => ⟨(Finset.mem_filter.mp hlbl).1, (Finset.mem_filter.mp hlbl).2.2.1⟩)
    set U4 : ℝ := (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 4 *
      K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)
    have hlg04 : (1 : ℝ) ≤ (1 + Real.log x) ^ 4 := one_le_pow₀ hlog1
    have h0' : (R_cur : ℝ) * ‖∑ lbl ∈ idxEq E L R_cur k_e0 1,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAZero a' K L lbl h₁ h₂‖ ≤ 10 ^ 7 * U4 := by
      refine h0.trans ?_
      have hU : 10 ^ 7 * U4 = 10 ^ 7 * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 4 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
        dsimp only [U4]; ring
      have : 10 ^ 7 * (a.natAbs : ℝ) * M_w ^ 2 * T * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) =
          10 ^ 7 * (a.natAbs : ℝ) * M_w ^ 2 * T * 1 * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by ring
      rw [hU, this]; gcongr
    have hm' : (R_cur : ℝ) * ‖∑ lbl ∈ idxEq E L R_cur k_e0 1,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAMid a' K L K_L lbl h₁ h₂‖ ≤ (10 ^ 5 * stageBEqConst) * U4 := by
      refine hm.trans ?_; dsimp only [U4]
      have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hT18 (by positivity : 0 ≤ (a.natAbs : ℝ) ^ 4 * M_w ^ 2))
        (by positivity : 0 ≤ (1 + Real.log x) ^ 4 * K ^ 2 * L ^ 3))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 5) stageBEqConst_nonneg)
      have hstep := mul_le_mul hfac hxp_50 (by positivity)
        (mul_nonneg (mul_nonneg (by norm_num) stageBEqConst_nonneg) (by positivity))
      simpa only [mul_assoc] using hstep
    have hh' : (R_cur : ℝ) * ‖∑ lbl ∈ idxEq E L R_cur k_e0 1,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAHigh a' K L K_L lbl h₁ h₂‖ ≤ C_hi * U4 := by
      refine hh.trans ?_
      have hU : C_hi * U4 = C_hi * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 4 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
        dsimp only [U4]; ring
      have : C_hi * M_w ^ 2 * K ^ 2 * L ^ 3 * x ^ (-(2 : ℝ)) =
          C_hi * 1 * M_w ^ 2 * 1 * 1 * K ^ 2 * L ^ 3 * x ^ (-(2 : ℝ)) := by ring
      rw [hU, this]; gcongr
    dsimp only [U4] at h0' hm' hh'
    linarith only [h0', hm', hh']
  have hNe_per : ∀ k_e0 ∈ Finset.range K_e0, ∀ k_n0 ∈ Finset.range K_n0,
      (R_cur : ℝ) * ‖∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAInnerSum a' K L lbl h₁ h₂‖ ≤
        (10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst) * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 *
          (1 + Real.log x) ^ 6 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
    intro k_e0 _ k_n0 _
    set K_L : ℕ := Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1
    rw [hslice_3way (idxNe E L R_cur k_e0 k_n0 1) K_L (fun lbl hlbl => (Finset.mem_filter.mp hlbl).1)]
    have htri3 : ∀ u v w : ℂ, ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := fun u v w =>
      (norm_add_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)
    refine (mul_le_mul_of_nonneg_left (htri3 _ _ _) hRpos.le).trans ?_
    have h0 := stageAZero_ne_block_bound (k_e0 := k_e0) (k_n0 := k_n0) C hMw hw
    have hm := stageAMid_ne_slice_bound (k_e0 := k_e0) (k_n0 := k_n0) C hMw hw
    have hh := hhigh (idxNe E L R_cur k_e0 k_n0 1) C hMw hw
      (fun lbl hlbl => ⟨(Finset.mem_filter.mp hlbl).1, (Finset.mem_filter.mp hlbl).2.2.1⟩)
    set U6 : ℝ := (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 6 *
      K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)
    have hlg06 : (1 : ℝ) ≤ (1 + Real.log x) ^ 6 := one_le_pow₀ hlog1
    have h0' : (R_cur : ℝ) * ‖∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAZero a' K L lbl h₁ h₂‖ ≤ 10 ^ 7 * U6 := by
      refine h0.trans ?_
      have hU : 10 ^ 7 * U6 = 10 ^ 7 * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 6 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
        dsimp only [U6]; ring
      have : 10 ^ 7 * M_w ^ 2 * T ^ 3 * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) =
          10 ^ 7 * 1 * M_w ^ 2 * T ^ 3 * 1 * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by ring
      rw [hU, this]; gcongr
    have hm' : (R_cur : ℝ) * ‖∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAMid a' K L K_L lbl h₁ h₂‖ ≤ (10 ^ 5 * stageBNeConst) * U6 := by
      refine hm.trans ?_; dsimp only [U6]
      have hstep := mul_le_mul_of_nonneg_left hxp_75
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 5) stageBNeConst_nonneg)
          (by positivity : 0 ≤ (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 6 * K ^ 2 * L ^ 3))
      simpa only [mul_assoc] using hstep
    have hh' : (R_cur : ℝ) * ‖∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
        w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
          ∑ h₁ ∈ positiveFreq H_cur,
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAHigh a' K L K_L lbl h₁ h₂‖ ≤ C_hi * U6 := by
      refine hh.trans ?_
      have hU : C_hi * U6 = C_hi * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 6 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
        dsimp only [U6]; ring
      have : C_hi * M_w ^ 2 * K ^ 2 * L ^ 3 * x ^ (-(2 : ℝ)) =
          C_hi * 1 * M_w ^ 2 * 1 * 1 * K ^ 2 * L ^ 3 * x ^ (-(2 : ℝ)) := by ring
      rw [hU, this]; gcongr
    dsimp only [U6] at h0' hm' hh'
    linarith only [h0', hm', hh']

  have hoff_B : (R_cur : ℝ) * ‖reducedOffDiag a' E K L R_cur H_cur ω w_rel‖ ≤
      (6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) + 36 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst)) * Base := by
    rw [reducedOffDiag_eq_stageA a' C.E1 C.K1 C.L1 C.hR1 ω w_rel,
      validLabels_eq_biUnion_eq_ne C.E1 C.L1 C.hR1]
    set body : OffLabel → ℂ := fun lbl =>
      w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAInnerSum a' K L lbl h₁ h₂
    have htri2 : ∀ u v : ℂ, ‖u + v‖ ≤ ‖u‖ + ‖v‖ := fun u v => norm_add_le u v
    refine (mul_le_mul_of_nonneg_left (htri2 _ _) hRpos.le).trans ?_
    have hEq_tot : (R_cur : ℝ) * ‖∑ k_e0 ∈ Finset.range K_e0, ∑ lbl ∈ idxEq E L R_cur k_e0 1, body lbl‖ ≤
        6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) * Base := by
      have h1 : (R_cur : ℝ) * ‖∑ k_e0 ∈ Finset.range K_e0, ∑ lbl ∈ idxEq E L R_cur k_e0 1, body lbl‖ ≤
          (K_e0 : ℝ) * ((10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 *
            (1 + Real.log x) ^ 4 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)) := by
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum hEq_per).trans_eq ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcoef_nn : 0 ≤ 10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst := by have := stageBEqConst_nonneg; positivity
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_right hKe0_le (mul_nonneg hcoef_nn (by positivity :
        0 ≤ (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 4 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)))
      have h3 : (6 * (1 + Real.log x)) * ((10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) *
            ((a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 4 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100))) ≤
          6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) * Base := by
        have hstep := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlg58 (by positivity : 0 ≤ (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8))
            (by positivity : 0 ≤ K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hcoef_nn)
        have hL_eq : (6 * (1 + Real.log x)) * ((10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) *
              ((a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 4 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100))) =
            6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) *
              ((a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 5 * (K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100))) := by ring
        have hR_eq : 6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) *
              ((a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 8 * (K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100))) =
            6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) * Base := by dsimp only [Base]; ring
        rw [hL_eq, ← hR_eq]; exact hstep
      calc _ ≤ (6 * (1 + Real.log x)) * ((10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) *
              ((a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 4 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100))) := by
            simpa only [mul_assoc] using h2
        _ ≤ _ := h3
    have hNe_tot : (R_cur : ℝ) * ‖∑ k_e0 ∈ Finset.range K_e0, ∑ k_n0 ∈ Finset.range K_n0,
          ∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1, body lbl‖ ≤
        36 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst) * Base := by
      have h1 : (R_cur : ℝ) * ‖∑ k_e0 ∈ Finset.range K_e0, ∑ k_n0 ∈ Finset.range K_n0,
            ∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1, body lbl‖ ≤
          ((K_e0 : ℝ) * (K_n0 : ℝ)) * ((10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst) *
            ((a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 6 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100))) := by
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans ?_
        rw [Finset.mul_sum]
        calc ∑ k_e0 ∈ Finset.range K_e0, (R_cur : ℝ) * ‖∑ k_n0 ∈ Finset.range K_n0,
                ∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1, body lbl‖
            ≤ ∑ _k_e0 ∈ Finset.range K_e0, ∑ _k_n0 ∈ Finset.range K_n0,
                ((10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst) * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 *
                  (1 + Real.log x) ^ 6 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)) :=
              Finset.sum_le_sum fun k_e0 hk_e0 =>
                (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hRpos.le).trans (by
                  rw [Finset.mul_sum]
                  exact Finset.sum_le_sum fun k_n0 hk_n0 => hNe_per k_e0 hk_e0 k_n0 hk_n0)
          _ = ((K_e0 : ℝ) * (K_n0 : ℝ)) * ((10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst) *
                ((a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 6 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100))) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hcoef_nn : 0 ≤ 10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst := by have := stageBNeConst_nonneg; positivity
      have hprod_K : (K_e0 : ℝ) * (K_n0 : ℝ) ≤ 36 * (1 + Real.log x) ^ 2 := by
        calc (K_e0 : ℝ) * (K_n0 : ℝ) ≤ (6 * (1 + Real.log x)) * (6 * (1 + Real.log x)) :=
              mul_le_mul hKe0_le hKn0_le (Nat.cast_nonneg _) (by positivity)
          _ = 36 * (1 + Real.log x) ^ 2 := by ring
      have h2 := mul_le_mul_of_nonneg_right hprod_K (mul_nonneg hcoef_nn (by positivity :
        0 ≤ (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 6 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)))
      refine h1.trans (h2.trans_eq ?_)
      dsimp only [Base]; ring
    calc (R_cur : ℝ) * (‖∑ k_e0 ∈ Finset.range K_e0, ∑ lbl ∈ idxEq E L R_cur k_e0 1, body lbl‖ +
          ‖∑ k_e0 ∈ Finset.range K_e0, ∑ k_n0 ∈ Finset.range K_n0,
            ∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1, body lbl‖)
        = (R_cur : ℝ) * ‖∑ k_e0 ∈ Finset.range K_e0, ∑ lbl ∈ idxEq E L R_cur k_e0 1, body lbl‖ +
          (R_cur : ℝ) * ‖∑ k_e0 ∈ Finset.range K_e0, ∑ k_n0 ∈ Finset.range K_n0,
            ∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1, body lbl‖ := by ring
      _ ≤ 6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) * Base +
          36 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst) * Base := add_le_add hEq_tot hNe_tot
      _ = (6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) +
          36 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst)) * Base := by ring
  have hsum_coef : 10 ^ 6 + (6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) +
      36 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst)) ≤ C_sq := by
    have h1 := stageBEqConst_one_le; have h2 := stageBNeConst_one_le
    dsimp only [C_sq]; linarith only [hChi, h1, h2]
  have hcomb : (R_cur : ℝ) * reducedOuterSq a' E K L R_cur H_cur ω w_rel ≤
      (10 ^ 6 + (6 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBEqConst) +
        36 * (10 ^ 7 + C_hi + 10 ^ 5 * stageBNeConst))) * Base := by
    linarith only [hsplit_top, hdiag_B, hoff_B]
  exact (hcomb.trans (mul_le_mul_of_nonneg_right hsum_coef hBase_nn)).trans_eq (by dsimp only [Base]; ring)



private lemma triple_bfi_e2_term1
    {a : ℤ} {ε c₁ x Q K L C_lin C_A : ℝ} {H₂ : ℕ}
    (_hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hx16 : 16 ≤ x)
    (hQpos : 0 < Q) (hKpos : 0 < K) (hLpos : 0 < L) (hClin : 0 < C_lin) (hCA1 : 1 ≤ C_A)
    (hQ_hi : Q ≤ x ^ ((11 : ℝ) / 21)) (hKL_35 : K * L ≤ x ^ ((3 : ℝ) / 5 + ε))
    (hH2_QM : (H₂ : ℝ) ≤ (1 / c₁) * (Q * K * L / x) * x ^ (ε / 100)) :
    2 * C_lin * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * C_A * x ^ (ε / 1000)) ^ 2 * (K * L) / Q ^ 2 ≤
      (2 * C_lin * (a.natAbs : ℝ) * (1 / c₁) ^ 2 * (4 * C_A) ^ 2) * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
  have hx1 : 1 < x := by linarith only [hx16]
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hH2_sq : (H₂ : ℝ) ^ 2 ≤ (1 / c₁) ^ 2 * (Q * K * L / x) ^ 2 * x ^ (2 * ε / 100) := by
    calc (H₂ : ℝ) ^ 2 ≤ ((1 / c₁) * (Q * K * L / x) * x ^ (ε / 100)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hH2_QM 2
      _ = (1 / c₁) ^ 2 * (Q * K * L / x) ^ 2 * (x ^ (ε / 100)) ^ 2 := by ring
      _ = (1 / c₁) ^ 2 * (Q * K * L / x) ^ 2 * x ^ (2 * ε / 100) := by
          rw [← Real.rpow_natCast (x ^ (ε / 100)) 2, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
  have hMα_sq : (4 * C_A * x ^ (ε / 1000)) ^ 2 = (4 * C_A) ^ 2 * x ^ (2 * ε / 1000) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 1000)) 2, ← Real.rpow_mul hxpos.le]
    congr 2; push_cast; ring
  have hQKL_x2 : (Q * K * L) / x ^ 2 * x ^ (2 * ε / 100) * x ^ (2 * ε / 1000) ≤ x ^ (-(ε / 10)) := by
    calc (Q * K * L) / x ^ 2 * x ^ (2 * ε / 100) * x ^ (2 * ε / 1000)
        ≤ (x ^ ((11 : ℝ) / 21) * x ^ ((3 : ℝ) / 5 + ε)) / x ^ (2 : ℝ) * x ^ (2 * ε / 100) * x ^ (2 * ε / 1000) := by
          rw [Real.rpow_two, mul_assoc Q K L]; gcongr
      _ = x ^ ((11 : ℝ) / 21 + (3 / 5 + ε) - 2 + 2 * ε / 100 + 2 * ε / 1000) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_sub hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ x ^ (-(ε / 10)) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε_le])
  set C_1 : ℝ := 2 * C_lin * (a.natAbs : ℝ) * (1 / c₁) ^ 2 * (4 * C_A) ^ 2
  calc 2 * C_lin * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * C_A * x ^ (ε / 1000)) ^ 2 * (K * L) / Q ^ 2
      ≤ 2 * C_lin * (a.natAbs : ℝ) * ((1 / c₁) ^ 2 * (Q * K * L / x) ^ 2 * x ^ (2 * ε / 100)) *
          ((4 * C_A) ^ 2 * x ^ (2 * ε / 1000)) * (K * L) / Q ^ 2 := by rw [← hMα_sq]; gcongr
    _ = C_1 * ((K * L) ^ 2 / Q) * ((Q * K * L) / x ^ 2 * x ^ (2 * ε / 100) * x ^ (2 * ε / 1000)) := by
        dsimp only [C_1]; field_simp [hQpos.ne', hxpos.ne']
    _ ≤ C_1 * ((K * L) ^ 2 / Q) * x ^ (-(ε / 10)) :=
        mul_le_mul_of_nonneg_left hQKL_x2 (by dsimp only [C_1]; positivity)
    _ = C_1 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
        rw [Real.rpow_neg hxpos.le]; field_simp [hQpos.ne', (Real.rpow_pos_of_pos hxpos (ε / 10)).ne']

private lemma triple_bfi_e2_term2
    {ε x Q K L M C_dec C_A : ℝ} {H₂ : ℕ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hx16 : 16 ≤ x)
    (hQpos : 0 < Q) (hMpos : 0 < M) (hCdec : 0 < C_dec) (hCA1 : 1 ≤ C_A)
    (hQ_hi : Q ≤ x ^ ((11 : ℝ) / 21)) (hM : x ^ ε ≤ M)
    (hH2_lo : (Q / M) * x ^ (ε / 100) - 1 ≤ (H₂ : ℝ)) (hH2_hi : (H₂ : ℝ) ≤ (Q / M) * x ^ (ε / 100))
    (hQM_x_ge2 : 2 ≤ (Q / M) * x ^ (ε / 100)) (h6 : (6 : ℝ) ≤ x ^ (ε / 200)) :
    2 * C_dec * (H₂ : ℝ) * (4 * C_A * x ^ (ε / 1000)) ^ 2 * (K * L) ^ 2 /
        (Q * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ (⌈400 / ε⌉₊ + 10)) ≤
      (2 * C_dec * (4 * C_A) ^ 2) * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
  have hx1 : 1 < x := by linarith only [hx16]
  have hxpos : 0 < x := zero_lt_one.trans hx1
  set N_dec : ℕ := ⌈400 / ε⌉₊ + 10
  set C_2 : ℝ := 2 * C_dec * (4 * C_A) ^ 2
  have hbase_ge : x ^ (ε / 200) ≤ 1 + (H₂ : ℝ) * M / (3 * Q) := by
    have hH2_half : (1 / 2 : ℝ) * ((Q / M) * x ^ (ε / 100)) ≤ (H₂ : ℝ) := by linarith only [hH2_lo, hQM_x_ge2]
    have hprod : 6 * x ^ (ε / 200) ≤ x ^ (ε / 100) := by
      calc 6 * x ^ (ε / 200) ≤ x ^ (ε / 200) * x ^ (ε / 200) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = x ^ (ε / 100) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have hdiv : x ^ (ε / 200) ≤ (H₂ : ℝ) * M / (3 * Q) := by
      calc x ^ (ε / 200) ≤ (1 / 6 : ℝ) * x ^ (ε / 100) := by linarith only [hprod]
        _ = ((1 / 2 : ℝ) * ((Q / M) * x ^ (ε / 100))) * M / (3 * Q) := by field_simp [hQpos.ne', hMpos.ne']; ring
        _ ≤ (H₂ : ℝ) * M / (3 * Q) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH2_half hMpos.le) (by positivity)
    linarith only [hdiv]
  have hpow_ge : x ^ (2 : ℝ) ≤ (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec := by
    calc x ^ (2 : ℝ) ≤ x ^ ((ε / 200) * (N_dec : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
          have hceil : 400 / ε ≤ (⌈400 / ε⌉₊ : ℝ) := Nat.le_ceil _
          have hN : 400 / ε ≤ (N_dec : ℝ) := by dsimp only [N_dec]; push_cast; linarith only [hceil]
          have hmul : (ε / 200) * (400 / ε) = 2 := by field_simp [hε.ne']; norm_num
          have := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ ε / 200)
          linarith only [this, hmul]
      _ = (x ^ (ε / 200)) ^ N_dec := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      _ ≤ (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec := pow_le_pow_left₀ (by positivity) hbase_ge N_dec
  have hH2_le_x : (H₂ : ℝ) ≤ x := by
    have hQ_le_x : Q ≤ x := hQ_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans_eq (Real.rpow_one x))
    have hxe_le_M : x ^ (ε / 100) ≤ M := (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε])).trans hM
    calc (H₂ : ℝ) ≤ (Q / M) * x ^ (ε / 100) := hH2_hi
      _ = Q * (x ^ (ε / 100) / M) := by ring
      _ ≤ x * 1 := mul_le_mul hQ_le_x ((div_le_one hMpos).mpr hxe_le_M) (by positivity) hxpos.le
      _ = x := mul_one _
  have hMα_sq : (4 * C_A * x ^ (ε / 1000)) ^ 2 = (4 * C_A) ^ 2 * x ^ (2 * ε / 1000) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 1000)) 2, ← Real.rpow_mul hxpos.le]
    congr 2; push_cast; ring
  have hnum_den : (H₂ : ℝ) * x ^ (2 * ε / 1000) / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec ≤ x ^ (-(ε / 10)) := by
    calc (H₂ : ℝ) * x ^ (2 * ε / 1000) / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec
        ≤ (x * x ^ (2 * ε / 1000)) / x ^ (2 : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hH2_le_x (by positivity)) (by positivity) hpow_ge
      _ = (x ^ (1 : ℝ) * x ^ (2 * ε / 1000)) / x ^ (2 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (1 + 2 * ε / 1000 - 2) := by
          rw [← Real.rpow_add hxpos 1 (2 * ε / 1000), ← Real.rpow_sub hxpos (1 + 2 * ε / 1000) 2]
      _ ≤ x ^ (-(ε / 10)) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε_le])
  calc 2 * C_dec * (H₂ : ℝ) * (4 * C_A * x ^ (ε / 1000)) ^ 2 * (K * L) ^ 2 /
        (Q * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec)
      = C_2 * ((K * L) ^ 2 / Q) * ((H₂ : ℝ) * x ^ (2 * ε / 1000) / (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) := by
        dsimp only [C_2]; rw [hMα_sq]; ring
    _ ≤ C_2 * ((K * L) ^ 2 / Q) * x ^ (-(ε / 10)) := mul_le_mul_of_nonneg_left hnum_den (by dsimp only [C_2]; positivity)
    _ = C_2 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
        rw [Real.rpow_neg hxpos.le]; field_simp [hQpos.ne', (Real.rpow_pos_of_pos hxpos (ε / 10)).ne']

private lemma triple_bfi_e2_term3
    {a : ℤ} {ε x Q E K L M Δ C_sep C_sq C_A C_B C_T : ℝ} {H₂ : ℕ} {η lam : ℕ → ℂ}
    (hε : 0 < ε) (hx16 : 16 ≤ x)
    (hQ1 : 1 ≤ Q) (hE1 : 1 ≤ E) (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hMpos : 0 < M)
    (hCsep : 0 < C_sep) (hCsq1 : 1 ≤ C_sq) (hCA1 : 1 ≤ C_A) (hCB1 : 1 ≤ C_B) (hCT1 : 1 ≤ C_T)
    (hQ_hi : Q ≤ x ^ ((11 : ℝ) / 21)) (hM : x ^ ε ≤ M) (hKL_le_x : K * L ≤ x)
    (h8a : 8 * (a.natAbs : ℝ) ≤ x) (hΔ_pos : 0 < Δ) (hΔ_lo : K * L / x ^ (ε / 100) ≤ Δ)
    (hH2_ge1 : 1 ≤ H₂) (hH2_hi : (H₂ : ℝ) ≤ (Q / M) * x ^ (ε / 100))
    (hMα_bd : ∀ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam n‖ ≤ 4 * C_A * x ^ (ε / 1000))
    (hMη_bd : ∀ d ∈ dyadicIoc K, ‖η d‖ ≤ 2 * C_B * x ^ (ε / 1000)) :
    let C_l : ℝ := 1 + 1000 / ε
    let B_sq : ℝ := C_sq * (a.natAbs : ℝ) ^ 4 * (2 * C_B * x ^ (ε / 1000)) ^ 2 *
      (C_T * x ^ (2 * ε / 1000)) ^ 8 * (1 + Real.log x) ^ 8 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)
    let C_3 : ℝ := 16000 * C_sep * (a.natAbs.divisors.card : ℝ) * (20 * C_l) ^ 3 *
      Real.sqrt ((4 * (4 * C_A) ^ 2) * (2 * (2 * C_B) ^ 2) *
        (C_sq * (a.natAbs : ℝ) ^ 4 * (2 * C_B) ^ 2 * C_T ^ 8 * C_l ^ 8))
    (16000 * C_sep / Q) * ((Nat.log 2 H₂ + 2 : ℕ) : ℝ) * (a.natAbs.divisors.card : ℝ) *
        ((Nat.log 2 ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ + 1 : ℕ) : ℝ) *
        (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 *
        Real.sqrt ((∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2) *
          (∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2) * B_sq) ≤
      C_3 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
  intro C_l B_sq C_3
  have hx1 : 1 < x := by linarith only [hx16]
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ1
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hlogx_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
  have hCl1 : 1 ≤ C_l := by dsimp only [C_l]; linarith only [show (0 : ℝ) < 1000 / ε by positivity]
  have hlog_x : 1 + Real.log x ≤ C_l * x ^ (ε / 1000) := by
    have h := one_add_log_le_rpow (δ := ε / 1000) (by positivity) hx1.le
    simpa only [one_div_div, show (1000 : ℝ) / ε = 1000 / ε from rfl] using h
  have hH2_le_x : (H₂ : ℝ) ≤ x := by
    have hQ_le_x : Q ≤ x := hQ_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans_eq (Real.rpow_one x))
    have hxe_le_M : x ^ (ε / 100) ≤ M := (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε])).trans hM
    calc (H₂ : ℝ) ≤ (Q / M) * x ^ (ε / 100) := hH2_hi
      _ = Q * (x ^ (ε / 100) / M) := by ring
      _ ≤ x * 1 := mul_le_mul hQ_le_x ((div_le_one hMpos).mpr hxe_le_M) (by positivity) hxpos.le
      _ = x := mul_one _
  have hlogH2 : ((Nat.log 2 H₂ + 2 : ℕ) : ℝ) ≤ 20 * C_l * x ^ (ε / 1000) := by
    have h1 := natLog2_add_one_le (show (1 : ℝ) ≤ (H₂ : ℝ) by exact_mod_cast hH2_ge1)
    rw [Nat.floor_natCast] at h1
    have hlg : Real.log (H₂ : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hH2_ge1) hH2_le_x
    have h2 : ((Nat.log 2 H₂ + 2 : ℕ) : ℝ) ≤ 20 * (1 + Real.log x) := by push_cast at h1 ⊢; linarith only [h1, hlg, hlogx_nn]
    exact h2.trans (by linarith only [mul_le_mul_of_nonneg_left hlog_x (by norm_num : (0 : ℝ) ≤ 20)])
  have hlogR : ((Nat.log 2 ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ + 1 : ℕ) : ℝ) ≤ 20 * C_l * x ^ (ε / 1000) := by
    set XR := 8 * (a.natAbs : ℝ) * K * L / (Q * E)
    have hXR_x2 : XR ≤ x ^ (2 : ℝ) := by
      calc XR ≤ 8 * (a.natAbs : ℝ) * (K * L) := by
            dsimp only [XR]; rw [mul_assoc]; exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hQ1 hE1)
        _ ≤ x * x := mul_le_mul h8a hKL_le_x (by positivity) hxpos.le
        _ = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
    have h2 : ((Nat.log 2 ⌊XR⌋₊ + 1 : ℕ) : ℝ) ≤ 20 * (1 + Real.log x) := by
      by_cases hXR1 : 1 ≤ XR
      · have h1 := natLog2_add_one_le hXR1
        have hlg := (Real.log_le_log (by positivity) hXR_x2).trans_eq (Real.log_rpow hxpos 2)
        linarith only [h1, hlg, hlogx_nn]
      · have hfl0 : ⌊XR⌋₊ = 0 := Nat.floor_eq_zero.mpr (not_le.mp hXR1)
        rw [hfl0]; simp; linarith only [hlogx_nn]
    exact h2.trans (by linarith only [mul_le_mul_of_nonneg_left hlog_x (by norm_num : (0 : ℝ) ≤ 20)])
  have hlog32 : 28 + 2 * Real.log (32 * K * L) ≤ 20 * C_l * x ^ (ε / 1000) := by
    have h32x : 32 * K * L ≤ x ^ (3 : ℝ) := by
      have h32 : (32 : ℝ) ≤ x ^ (2 : ℝ) := by
        have h1 : (32 : ℝ) ≤ 16 ^ 2 := by norm_num
        exact h1.trans (by rw [Real.rpow_two]; exact pow_le_pow_left₀ (by norm_num) hx16 2)
      calc 32 * K * L = 32 * (K * L) := by ring
        _ ≤ x ^ (2 : ℝ) * x := mul_le_mul h32 hKL_le_x (by positivity) (by positivity)
        _ = x ^ (3 : ℝ) := by rw [Real.rpow_two, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
    have hlg := (Real.log_le_log (by positivity) h32x).trans_eq (Real.log_rpow hxpos 3)
    have h2 : 28 + 2 * Real.log (32 * K * L) ≤ 20 * (1 + Real.log x) := by
      have h16lg : 2 ≤ Real.log x := by
        have h1 : (2 : ℝ) ≤ Real.log 16 := by
          have h2 := Real.log_two_gt_d9
          have h16eq : (16 : ℝ) = 2 ^ 4 := by norm_num
          rw [h16eq, Real.log_pow]; push_cast; linarith only [h2]
        exact h1.trans (Real.log_le_log (by norm_num) hx16)
      linarith only [hlg, h16lg]
    exact h2.trans (by linarith only [mul_le_mul_of_nonneg_left hlog_x (by norm_num : (0 : ℝ) ≤ 20)])
  have hKLΔ : (K * L / Δ) ^ 2 ≤ x ^ (2 * ε / 100) := by
    have h1 : K * L / Δ ≤ x ^ (ε / 100) := by
      rw [div_le_iff₀ hΔ_pos]
      have h2 := (div_le_iff₀ (Real.rpow_pos_of_pos hxpos (ε / 100))).mp hΔ_lo
      linarith only [h2]
    calc (K * L / Δ) ^ 2 ≤ (x ^ (ε / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = x ^ (2 * ε / 100) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
  have hSα : (∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2) ≤
      4 * (4 * C_A) ^ 2 * (K * L) * x ^ (2 * ε / 1000) := by
    have hcard : ((Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).card : ℝ) ≤ 4 * (K * L) := by
      have h1 : (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).card ≤ ⌊4 * K * L⌋₊ := by rw [Nat.card_Ioc]; omega
      exact ((Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity : 0 ≤ 4 * K * L))).trans_eq (by ring)
    have hMα_sq : (4 * C_A * x ^ (ε / 1000)) ^ 2 = (4 * C_A) ^ 2 * x ^ (2 * ε / 1000) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 1000)) 2, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
    calc _ ≤ ∑ _c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, (4 * C_A * x ^ (ε / 1000)) ^ 2 :=
          Finset.sum_le_sum fun c hc => pow_le_pow_left₀ (norm_nonneg _) (hMα_bd c hc) 2
      _ = ((Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).card : ℝ) * (4 * C_A * x ^ (ε / 1000)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (K * L)) * ((4 * C_A) ^ 2 * x ^ (2 * ε / 1000)) := by rw [hMα_sq]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * (4 * C_A) ^ 2 * (K * L) * x ^ (2 * ε / 1000) := by ring
  have hSη : (∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2) ≤ 2 * (2 * C_B) ^ 2 * K * x ^ (2 * ε / 1000) := by
    have hcard : ((dyadicIoc K).card : ℝ) ≤ 2 * K := by
      have h1 : (dyadicIoc K).card ≤ ⌊2 * K⌋₊ := by unfold dyadicIoc; rw [Nat.card_Ioc]; omega
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity : 0 ≤ 2 * K))
    have hMlam_sq : (2 * C_B * x ^ (ε / 1000)) ^ 2 = (2 * C_B) ^ 2 * x ^ (2 * ε / 1000) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 1000)) 2, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
    calc _ ≤ ∑ _d ∈ dyadicIoc K, (2 * C_B * x ^ (ε / 1000)) ^ 2 :=
          Finset.sum_le_sum fun d hd => pow_le_pow_left₀ (norm_nonneg _) (hMη_bd d hd) 2
      _ = ((dyadicIoc K).card : ℝ) * (2 * C_B * x ^ (ε / 1000)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * K) * ((2 * C_B) ^ 2 * x ^ (2 * ε / 1000)) := by rw [hMlam_sq]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (2 * C_B) ^ 2 * K * x ^ (2 * ε / 1000) := by ring
  have hBsq_rpow : B_sq ≤
      (C_sq * (a.natAbs : ℝ) ^ 4 * (2 * C_B) ^ 2 * C_T ^ 8 * C_l ^ 8) *
        K ^ 2 * L ^ 3 * x ^ (-(454 : ℝ) * ε / 1000) := by
    have hMlam_sq : (2 * C_B * x ^ (ε / 1000)) ^ 2 = (2 * C_B) ^ 2 * x ^ (2 * ε / 1000) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 1000)) 2, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
    have hT8 : (C_T * x ^ (2 * ε / 1000)) ^ 8 = C_T ^ 8 * x ^ (16 * ε / 1000) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (2 * ε / 1000)) 8, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
    have hlg8 : (1 + Real.log x) ^ 8 ≤ C_l ^ 8 * x ^ (8 * ε / 1000) := by
      calc (1 + Real.log x) ^ 8 ≤ (C_l * x ^ (ε / 1000)) ^ 8 := pow_le_pow_left₀ (by positivity) hlog_x 8
        _ = C_l ^ 8 * x ^ (8 * ε / 1000) := by rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 1000)) 8, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
    dsimp only [B_sq]; rw [hMlam_sq, hT8]
    calc C_sq * (a.natAbs : ℝ) ^ 4 * ((2 * C_B) ^ 2 * x ^ (2 * ε / 1000)) *
          (C_T ^ 8 * x ^ (16 * ε / 1000)) * (1 + Real.log x) ^ 8 * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)
        ≤ C_sq * (a.natAbs : ℝ) ^ 4 * ((2 * C_B) ^ 2 * x ^ (2 * ε / 1000)) *
            (C_T ^ 8 * x ^ (16 * ε / 1000)) * (C_l ^ 8 * x ^ (8 * ε / 1000)) * K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100) := by
          gcongr
      _ = (C_sq * (a.natAbs : ℝ) ^ 4 * (2 * C_B) ^ 2 * C_T ^ 8 * C_l ^ 8) * K ^ 2 * L ^ 3 *
            (x ^ (2 * ε / 1000) * x ^ (16 * ε / 1000) * x ^ (8 * ε / 1000) * x ^ (-(48 : ℝ) * ε / 100)) := by ring
      _ = _ := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
  set K_rad : ℝ := (4 * (4 * C_A) ^ 2) * (2 * (2 * C_B) ^ 2) *
    (C_sq * (a.natAbs : ℝ) ^ 4 * (2 * C_B) ^ 2 * C_T ^ 8 * C_l ^ 8)
  have hKrad_nn : 0 ≤ K_rad := by dsimp only [K_rad]; positivity
  have hsqrt_bd : Real.sqrt ((∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2) *
        (∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2) * B_sq) ≤
      Real.sqrt K_rad * (K * L) ^ 2 * x ^ (-(225 : ℝ) * ε / 1000) := by
    have hprod : (∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2) *
          (∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2) * B_sq ≤
        K_rad * ((K * L) ^ 2 * x ^ (-(225 : ℝ) * ε / 1000)) ^ 2 := by
      have hsq_eq : ((K * L) ^ 2 * x ^ (-(225 : ℝ) * ε / 1000)) ^ 2 =
          (K * L) * K * (K ^ 2 * L ^ 3) * (x ^ (2 * ε / 1000) * x ^ (2 * ε / 1000) * x ^ (-(454 : ℝ) * ε / 1000)) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (-(225 : ℝ) * ε / 1000)) 2, ← Real.rpow_mul hxpos.le,
          ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        have hex : -(225 : ℝ) * ε / 1000 * (2 : ℕ) = 2 * ε / 1000 + 2 * ε / 1000 + -(454 : ℝ) * ε / 1000 := by push_cast; ring
        rw [hex]; ring
      rw [hsq_eq]
      have h12 := mul_le_mul hSα hSη (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 hBsq_rpow (by dsimp only [B_sq]; positivity) (by positivity)
      refine h123.trans_eq ?_
      dsimp only [K_rad]; ring
    calc Real.sqrt _ ≤ Real.sqrt (K_rad * ((K * L) ^ 2 * x ^ (-(225 : ℝ) * ε / 1000)) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt K_rad * Real.sqrt (((K * L) ^ 2 * x ^ (-(225 : ℝ) * ε / 1000)) ^ 2) := Real.sqrt_mul hKrad_nn _
      _ = Real.sqrt K_rad * ((K * L) ^ 2 * x ^ (-(225 : ℝ) * ε / 1000)) := by rw [Real.sqrt_sq (by positivity)]
      _ = _ := by ring
  have hlog32_nn : 0 ≤ 28 + 2 * Real.log (32 * K * L) := by
    have : 0 ≤ Real.log (32 * K * L) := Real.log_nonneg (by have := one_le_mul_of_one_le_of_one_le hK1 hL1; nlinarith only [this])
    linarith only [this]
  have hexp_fin : x ^ (ε / 1000) * x ^ (ε / 1000) * x ^ (ε / 1000) * x ^ (2 * ε / 100) * x ^ (-(225 : ℝ) * ε / 1000) ≤
      x ^ (-(ε / 10)) := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε])
  calc (16000 * C_sep / Q) * ((Nat.log 2 H₂ + 2 : ℕ) : ℝ) * (a.natAbs.divisors.card : ℝ) *
        ((Nat.log 2 ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ + 1 : ℕ) : ℝ) *
        (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 *
        Real.sqrt ((∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2) *
          (∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2) * B_sq)
      ≤ (16000 * C_sep / Q) * (20 * C_l * x ^ (ε / 1000)) * (a.natAbs.divisors.card : ℝ) *
          (20 * C_l * x ^ (ε / 1000)) * (20 * C_l * x ^ (ε / 1000)) * x ^ (2 * ε / 100) *
          (Real.sqrt K_rad * (K * L) ^ 2 * x ^ (-(225 : ℝ) * ε / 1000)) := by gcongr
    _ = C_3 * ((K * L) ^ 2 / Q) *
          (x ^ (ε / 1000) * x ^ (ε / 1000) * x ^ (ε / 1000) * x ^ (2 * ε / 100) * x ^ (-(225 : ℝ) * ε / 1000)) := by
        dsimp only [C_3, K_rad]; ring
    _ ≤ C_3 * ((K * L) ^ 2 / Q) * x ^ (-(ε / 10)) :=
        mul_le_mul_of_nonneg_left hexp_fin (by dsimp only [C_3]; positivity)
    _ = C_3 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
        rw [Real.rpow_neg hxpos.le]; field_simp [hQpos.ne', (Real.rpow_pos_of_pos hxpos (ε / 10)).ne']




theorem triple_bfi_e2
    (a : ℤ) (ha : a ≠ 0) (ε B₀ c₁ c₂ : ℝ)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hB₀ : 1 ≤ B₀) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ X₀ C : ℝ, 16 ≤ X₀ ∧ 0 < C ∧
      ∀ (x Q E K L M Δ : ℝ) (H₂ : ℕ) (η lam : ℕ → ℂ),
        X₀ ≤ x →
        c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
        x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
        x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q → Q ≤ x ^ ((11 : ℝ) / 21) →
        Q * x ^ ε ≤ K * L →
        L ≤ K →
        ((K * L ≤ x ^ ((4 : ℝ) / 7 - ε) ∧ K ≤ (K * L) ^ ((3 : ℝ) / 4)) ∨
         (x ^ ((1 : ℝ) / 7) ≤ L ∧ K ≤ x ^ ((3 : ℝ) / 7 + ε) ∧
          K * L ≤ x ^ ((3 : ℝ) / 5 + ε) ∧ K * L ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 2 * ε))) →
        E = max 1 (K ^ 2 * L / x ^ (1 - ε / 2)) →
        K * L / x ^ (ε / 100) ≤ Δ → Δ ≤ K * L / 2 →
        (Q / M) * x ^ (ε / 100) - 1 ≤ (H₂ : ℝ) → (H₂ : ℝ) ≤ (Q / M) * x ^ (ε / 100) →
        DivisorBounded B₀ η → DivisorBounded B₀ lam →
        ‖tripleE2 a Q E M K L Δ H₂ (convSeq K L η lam)‖ ≤
          C * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos

  let N_dec : ℕ := ⌈400 / ε⌉₊ + 10
  obtain ⟨C_lin, C_dec, C_sep, hClin, hCdec, hCsep, hred⟩ := tripleE2_reduction_to_reducedOuterSq N_dec
  obtain ⟨C_sq, hCsq1, hsq_thm⟩ := reducedOuterSq_bound ε hε
  obtain ⟨C_d1, hCd1, hd1⟩ := divisors_rpow_le_rpow (B := 1) (ε := ε / 20000) (by norm_num) (by positivity)
  obtain ⟨C_dB, hCdB, hdB⟩ := divisors_rpow_le_rpow (B := B₀) (ε := ε / 1000) (by linarith only [hB₀]) (by positivity)
  obtain ⟨C_dA, hCdA, hdA⟩ := divisors_rpow_le_rpow (B := 2 * B₀ + 1) (ε := ε / 1000) (by linarith only [hB₀]) (by positivity)
  let C_T : ℝ := max 1 C_d1
  let C_B : ℝ := max 1 C_dB
  let C_A : ℝ := max 1 C_dA
  let C_l : ℝ := 1 + 1000 / ε
  have hCT1 : 1 ≤ C_T := le_max_left _ _
  have hCB1 : 1 ≤ C_B := le_max_left _ _
  have hCA1 : 1 ≤ C_A := le_max_left _ _
  have hCl1 : 1 ≤ C_l := by dsimp only [C_l]; linarith only [show (0 : ℝ) < 1000 / ε by positivity]

  let B_thr : ℝ := 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) * max 1 c₂ +
    64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) +
    (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 + 100
  have hBthr_ge : 100 ≤ B_thr := by dsimp only [B_thr]; linarith only [show (0 : ℝ) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) * max 1 c₂ + 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) + (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 by positivity]
  let X₀ : ℝ := max 16 (B_thr ^ (2000 / ε))
  have hX0_ge : 16 ≤ X₀ := le_max_left _ _
  let C_1 : ℝ := 2 * C_lin * (a.natAbs : ℝ) * (1 / c₁) ^ 2 * (4 * C_A) ^ 2
  let C_2 : ℝ := 2 * C_dec * (4 * C_A) ^ 2
  let C_3 : ℝ := 16000 * C_sep * (a.natAbs.divisors.card : ℝ) * (20 * C_l) ^ 3 *
    Real.sqrt ((4 * (4 * C_A) ^ 2) * (2 * (2 * C_B) ^ 2) *
      (C_sq * (a.natAbs : ℝ) ^ 4 * (2 * C_B) ^ 2 * C_T ^ 8 * C_l ^ 8))
  let C_tot : ℝ := C_1 + C_2 + C_3 + 1
  have hCtot_pos : 0 < C_tot := by
    have h1 : 0 ≤ C_1 := by dsimp only [C_1]; positivity
    have h2 : 0 ≤ C_2 := by dsimp only [C_2]; positivity
    have h3 : 0 ≤ C_3 := by dsimp only [C_3]; positivity
    dsimp only [C_tot]; linarith only [h1, h2, h3]
  refine ⟨X₀, C_tot, hX0_ge, hCtot_pos, ?_⟩
  intro x Q E K L M Δ H₂ η lam hxX0 hKLM_lo hKLM_hi hK hL hM hQ_lo hQ_hi hQKL hLK hbranch
    hE_eq hΔ_lo hΔ_hi hH2_lo hH2_hi hη hlam
  have hx16 : 16 ≤ x := hX0_ge.trans hxX0
  have hx1 : 1 < x := by linarith only [hx16]
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hlogx_nn : 0 ≤ Real.log x := hlx.le
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1.le hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1.le hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1.le hε.le).trans hM
  have hE1 : 1 ≤ E := by rw [hE_eq]; exact le_max_left _ _
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow hx1.le (by linarith only [hε_le])).trans hQ_lo
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hEpos : 0 < E := zero_lt_one.trans_le hE1
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ1

  have hBthr_x : B_thr ≤ x ^ (ε / 2000) := by
    have h1 : B_thr ^ (2000 / ε) ≤ x := (le_max_right 16 _).trans hxX0
    have h2 : (B_thr ^ (2000 / ε)) ^ (ε / 2000) ≤ x ^ (ε / 2000) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul (by positivity), show (2000 / ε) * (ε / 2000) = 1 by field_simp [hε.ne'],
      Real.rpow_one] at h2
    exact h2
  have hBthr_mono : ∀ {t : ℝ}, ε / 2000 ≤ t → B_thr ≤ x ^ t := fun ht =>
    hBthr_x.trans (Real.rpow_le_rpow_of_exponent_le hx1.le ht)
  have hx_c2 : max 1 c₂ ≤ x ^ (ε / 1000) := by
    have h1 : max 1 c₂ ≤ B_thr := by
      have hm1 : (1 : ℝ) ≤ max 1 (1 / c₁) := le_max_left _ _
      have hprod : max 1 c₂ ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) * max 1 c₂ := by
        have : 1 ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) := by nlinarith only [ha1, hm1]
        exact le_mul_of_one_le_left (by positivity) this
      dsimp only [B_thr]; linarith only [hprod, show (0 : ℝ) ≤ 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) + (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 + 100 by positivity]
    exact h1.trans (hBthr_mono (by linarith only [hε]))
  have hx_c1 : max 1 (1 / c₁) ≤ x ^ (ε / 1000) := by
    have h1 : max 1 (1 / c₁) ≤ B_thr := by
      have hm2 : (1 : ℝ) ≤ max 1 c₂ := le_max_left _ _
      have hprod : max 1 (1 / c₁) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) * max 1 c₂ := by
        have h10 : 1 ≤ 10000 * (a.natAbs : ℝ) := by linarith only [ha1]
        have hmul : max 1 (1 / c₁) * 1 ≤ (10000 * (a.natAbs : ℝ) * max 1 (1 / c₁)) * max 1 c₂ :=
          mul_le_mul (le_mul_of_one_le_left (by positivity) h10) hm2 zero_le_one (by positivity)
        linarith only [hmul]
      dsimp only [B_thr]; linarith only [hprod, show (0 : ℝ) ≤ 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) + (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 + 100 by positivity]
    exact h1.trans (hBthr_mono (by linarith only [hε]))
  have hx_a : 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) ≤ x ^ (ε / 2000) := by
    have h1 : 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) ≤ B_thr := by
      have hm2 : (1 : ℝ) ≤ max 1 c₂ := le_max_left _ _
      have hprod : 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) * max 1 c₂ :=
        le_mul_of_one_le_right (by positivity) hm2
      dsimp only [B_thr]; linarith only [hprod, show (0 : ℝ) ≤ 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) + (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 + 100 by positivity]
    exact h1.trans hBthr_x
  have hx_Y : 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) ≤ x ^ ((2 : ℝ) / 5) := by
    have h1 : 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) ≤ B_thr := by
      dsimp only [B_thr]; linarith only [show (0 : ℝ) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) * max 1 c₂ by positivity, show (0 : ℝ) ≤ (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 + 100 by positivity]
    exact h1.trans (hBthr_mono (by linarith only [hε_le]))
  have hx_box : (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 ≤ x ^ (4 : ℝ) := by
    have h1 : (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 ≤ B_thr := by
      dsimp only [B_thr]; linarith only [show (0 : ℝ) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) * max 1 c₂ + 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) by positivity]
    exact h1.trans (hBthr_mono (by linarith only [hε_le]))

  set T : ℝ := C_T * x ^ (2 * ε / 1000)
  have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le hCT1 (Real.one_le_rpow hx1.le (by positivity))
  have htau_x40 : ∀ n : ℕ, (n : ℝ) ≤ x ^ (40 : ℝ) → (n.divisors.card : ℝ) ≤ T := by
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp; linarith only [hT1]
    · have h1 := hd1 n (Nat.pos_of_ne_zero hn0)
      rw [Real.rpow_one] at h1
      have h2 : (n : ℝ) ^ (ε / 20000) ≤ x ^ (2 * ε / 1000) := by
        calc (n : ℝ) ^ (ε / 20000) ≤ (x ^ (40 : ℝ)) ^ (ε / 20000) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by positivity)
          _ = x ^ (2 * ε / 1000) := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
      exact h1.trans (mul_le_mul (le_max_right 1 C_d1) h2 (by positivity) (zero_le_one.trans hCT1))

  have hQM_lo : (1 / c₂) ≤ Q / M := by
    have hM_le : M ≤ c₂ * x / (K * L) := (le_div_iff₀ (mul_pos hKpos hLpos)).mpr (by linarith only [hKLM_hi])
    have hQKL_ge : x ≤ Q * (K * L) := by
      have h1 : x ^ ((1 : ℝ) / 2 - ε / 2) * (x ^ ((1 : ℝ) / 2 - ε / 2) * x ^ ε) ≤ Q * (K * L) :=
        mul_le_mul hQ_lo ((mul_le_mul_of_nonneg_right hQ_lo (by positivity)).trans hQKL) (by positivity) hQpos.le
      have h2 : x ^ ((1 : ℝ) / 2 - ε / 2) * (x ^ ((1 : ℝ) / 2 - ε / 2) * x ^ ε) = x := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, show (1 : ℝ) / 2 - ε / 2 + ((1 : ℝ) / 2 - ε / 2 + ε) = 1 by ring, Real.rpow_one]
      linarith only [h1, h2]
    rw [div_le_div_iff₀ hc₂ hMpos]
    calc 1 * M ≤ c₂ * x / (K * L) := by linarith only [hM_le]
      _ ≤ c₂ * (Q * (K * L)) / (K * L) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQKL_ge hc₂.le) (by positivity)
      _ = Q * c₂ := by field_simp [hKpos.ne', hLpos.ne']
  have hQM_x_ge2 : 2 ≤ (Q / M) * x ^ (ε / 100) := by
    have h1 : 2 * c₂ ≤ x ^ (ε / 100) := by
      have hc2_le : c₂ ≤ x ^ (ε / 1000) := (le_max_right 1 c₂).trans hx_c2
      have h2_le : (2 : ℝ) ≤ x ^ (9 * ε / 1000) :=
        (by linarith only [hBthr_ge] : (2 : ℝ) ≤ B_thr).trans (hBthr_mono (by linarith only [hε]))
      calc 2 * c₂ ≤ x ^ (9 * ε / 1000) * x ^ (ε / 1000) := mul_le_mul h2_le hc2_le hc₂.le (by positivity)
        _ = x ^ (ε / 100) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have h2 : 2 ≤ (1 / c₂) * x ^ (ε / 100) := by rw [one_div_mul_eq_div, le_div_iff₀ hc₂]; exact h1
    exact h2.trans (mul_le_mul_of_nonneg_right hQM_lo (by positivity))
  have hH2_ge1 : 1 ≤ H₂ := by
    have h1 : (1 : ℝ) ≤ (H₂ : ℝ) := by linarith only [hQM_x_ge2, hH2_lo]
    exact_mod_cast h1

  have hC_base : LargeCtx a a ε c₁ c₂ x Q K L M E T 1 1 0 := by
    have hH1_ub : (1 : ℝ) ≤ 2 * (Q / M) * x ^ (ε / 100) := by linarith only [hQM_x_ge2]
    have hR1_ub : (1 : ℝ) ≤ 8 * (a.natAbs : ℝ) * K * L / (Q * E) := by

      have hKL_x : K * L ≤ x := by
        have hc2_e : c₂ ≤ x ^ ε := ((le_max_right 1 c₂).trans hx_c2).trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε]))
        calc K * L ≤ c₂ * x / M := (le_div_iff₀ hMpos).mpr hKLM_hi
          _ ≤ (x ^ ε * x) / x ^ ε := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc2_e hxpos.le) (Real.rpow_pos_of_pos hxpos ε) hM
          _ = x := by field_simp [(Real.rpow_pos_of_pos hxpos ε).ne']
      have hQE_KL : Q * E ≤ K * L := by
        rw [hE_eq]; rcases le_total (1 : ℝ) (K ^ 2 * L / x ^ (1 - ε / 2)) with hle | hge
        · rw [max_eq_right hle]
          have hQE_eq : Q * (K ^ 2 * L / x ^ (1 - ε / 2)) = (K * L) * (Q * K / x ^ (1 - ε / 2)) := by ring
          rw [hQE_eq]; refine mul_le_of_le_one_right (by positivity) ((div_le_one (Real.rpow_pos_of_pos hxpos _)).mpr ?_)
          rcases hbranch with ⟨hkl, hk34⟩ | ⟨_, hk37, _, _⟩
          · have hK_ub : K ≤ x ^ ((3 : ℝ) / 7) := by
              calc K ≤ (K * L) ^ ((3 : ℝ) / 4) := hk34
                _ ≤ (x ^ ((4 : ℝ) / 7 - ε)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hkl (by norm_num)
                _ = x ^ (((4 : ℝ) / 7 - ε) * (3 / 4)) := (Real.rpow_mul hxpos.le _ _).symm
                _ ≤ x ^ ((3 : ℝ) / 7) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε])
            calc Q * K ≤ x ^ ((11 : ℝ) / 21) * x ^ ((3 : ℝ) / 7) := mul_le_mul hQ_hi hK_ub hKpos.le (by positivity)
              _ = x ^ ((20 : ℝ) / 21) := by rw [← Real.rpow_add hxpos]; congr 1; norm_num
              _ ≤ x ^ (1 - ε / 2) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε_le])
          · calc Q * K ≤ x ^ ((11 : ℝ) / 21) * x ^ ((3 : ℝ) / 7 + ε) := mul_le_mul hQ_hi hk37 hKpos.le (by positivity)
              _ = x ^ ((20 : ℝ) / 21 + ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
              _ ≤ x ^ (1 - ε / 2) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε_le])
        · rw [max_eq_left hge, mul_one]
          exact (le_mul_of_one_le_right hQpos.le (Real.one_le_rpow hx1.le hε.le)).trans hQKL
      rw [le_div_iff₀ (mul_pos hQpos hEpos)]
      calc 1 * (Q * E) = Q * E := one_mul _
        _ ≤ K * L := hQE_KL
        _ ≤ 8 * (a.natAbs : ℝ) * K * L := by have := mul_pos hKpos hLpos; nlinarith only [ha1, this]
    refine ⟨ha, ha, le_rfl, hε, hε_le, hc₁, hc₁₂, hx16, hKLM_lo, hKLM_hi, hK, hL, hM, hQ_lo, hQ_hi,
      hQKL, hLK, hbranch, hE_eq, le_rfl, hR1_ub, le_rfl, by simpa using hH1_ub,
      by simp; positivity, hT1, htau_x40, hx_c2, hx_c1, hx_a, hx_Y, hx_box⟩
  have hKL_le_x : K * L ≤ x := hC_base.KL_le_x
  have hQE_le : Q * E ≤ K * L * x ^ (-ε) := hC_base.QE_le_KL
  have h12QE_Δ : 12 * Q * E ≤ Δ := by
    have h12x : (12 : ℝ) ≤ x ^ (99 * ε / 100) :=
      (by linarith only [hBthr_ge] : (12 : ℝ) ≤ B_thr).trans (hBthr_mono (by linarith only [hε]))
    calc 12 * Q * E = 12 * (Q * E) := by ring
      _ ≤ x ^ (99 * ε / 100) * (K * L * x ^ (-ε)) := mul_le_mul h12x hQE_le (by positivity) (by positivity)
      _ = K * L * (x ^ (99 * ε / 100) * x ^ (-ε)) := by ring
      _ = K * L / x ^ (ε / 100) := by
          rw [← Real.rpow_add hxpos, show (99 * ε / 100 + -ε : ℝ) = -(ε / 100) by ring,
            Real.rpow_neg hxpos.le, ← div_eq_mul_inv]
      _ ≤ Δ := hΔ_lo
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) h12QE_Δ

  set M_α : ℝ := 4 * C_A * x ^ (ε / 1000)
  set M_lam : ℝ := 2 * C_B * x ^ (ε / 1000)
  have hconv_db : DivisorBounded (2 * B₀ + 1) (convSeq K L η lam) :=
    convSeq_divisorBounded hK1 hL1 (by linarith only [hB₀]) hη hlam
  have hMα_bd : ∀ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam n‖ ≤ M_α := by
    intro n hn
    have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by exact_mod_cast one_le_mul_of_one_le_of_one_le hK1 hL1)
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hn_le : (n : ℝ) ≤ 4 * x :=
      ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))).trans (by linarith only [hKL_le_x])
    have h4e : (4 : ℝ) ^ (ε / 1000) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε_le] : ε / 1000 ≤ 1)).trans_eq (Real.rpow_one 4)
    calc ‖convSeq K L η lam n‖ ≤ ((n.divisors.card : ℝ) ^ (2 * B₀ + 1)) := hconv_db n hn1
      _ ≤ C_dA * (n : ℝ) ^ (ε / 1000) := hdA n hn1
      _ ≤ C_A * (4 * x) ^ (ε / 1000) := mul_le_mul (le_max_right 1 C_dA) (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by positivity)) (by positivity) (by positivity)
      _ = C_A * ((4 : ℝ) ^ (ε / 1000) * x ^ (ε / 1000)) := by rw [Real.mul_rpow (by norm_num) hxpos.le]
      _ = (4 : ℝ) ^ (ε / 1000) * (C_A * x ^ (ε / 1000)) := by ring
      _ ≤ 4 * (C_A * x ^ (ε / 1000)) := mul_le_mul_of_nonneg_right h4e (by positivity)
      _ = 4 * C_A * x ^ (ε / 1000) := by ring
  have hMlam_bd : ∀ ℓ ∈ dyadicIoc L, ‖lam ℓ‖ ≤ M_lam := by
    intro ℓ hℓ
    have hfl1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL1)
    have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
    have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le hK1).trans hKL_le_x
    have hℓ_le : (ℓ : ℝ) ≤ 2 * x :=
      ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ).2).trans (Nat.floor_le (by positivity))).trans (by linarith only [hLx])
    have h2e : (2 : ℝ) ^ (ε / 1000) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε_le] : ε / 1000 ≤ 1)).trans_eq (Real.rpow_one 2)
    calc ‖lam ℓ‖ ≤ ((ℓ.divisors.card : ℝ) ^ B₀) := hlam ℓ hℓ1
      _ ≤ C_dB * (ℓ : ℝ) ^ (ε / 1000) := hdB ℓ hℓ1
      _ ≤ C_B * (2 * x) ^ (ε / 1000) := mul_le_mul (le_max_right 1 C_dB) (Real.rpow_le_rpow (Nat.cast_nonneg _) hℓ_le (by positivity)) (by positivity) (by positivity)
      _ = C_B * ((2 : ℝ) ^ (ε / 1000) * x ^ (ε / 1000)) := by rw [Real.mul_rpow (by norm_num) hxpos.le]
      _ = (2 : ℝ) ^ (ε / 1000) * (C_B * x ^ (ε / 1000)) := by ring
      _ ≤ 2 * (C_B * x ^ (ε / 1000)) := mul_le_mul_of_nonneg_right h2e (by positivity)
      _ = 2 * C_B * x ^ (ε / 1000) := by ring
  have hMη_bd : ∀ d ∈ dyadicIoc K, ‖η d‖ ≤ M_lam := by
    intro d hd
    have hfl1 : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by exact_mod_cast hK1)
    have hd1' : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
    have hKx : K ≤ x := (le_mul_of_one_le_right hKpos.le hL1).trans hKL_le_x
    have hd_le : (d : ℝ) ≤ 2 * x :=
      ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by positivity))).trans (by linarith only [hKx])
    have h2e : (2 : ℝ) ^ (ε / 1000) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε_le] : ε / 1000 ≤ 1)).trans_eq (Real.rpow_one 2)
    calc ‖η d‖ ≤ ((d.divisors.card : ℝ) ^ B₀) := hη d hd1'
      _ ≤ C_dB * (d : ℝ) ^ (ε / 1000) := hdB d hd1'
      _ ≤ C_B * (2 * x) ^ (ε / 1000) := mul_le_mul (le_max_right 1 C_dB) (Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le (by positivity)) (by positivity) (by positivity)
      _ = C_B * ((2 : ℝ) ^ (ε / 1000) * x ^ (ε / 1000)) := by rw [Real.mul_rpow (by norm_num) hxpos.le]
      _ = (2 : ℝ) ^ (ε / 1000) * (C_B * x ^ (ε / 1000)) := by ring
      _ ≤ 2 * (C_B * x ^ (ε / 1000)) := mul_le_mul_of_nonneg_right h2e (by positivity)
      _ = 2 * C_B * x ^ (ε / 1000) := by ring

  set B_sq : ℝ := C_sq * (a.natAbs : ℝ) ^ 4 * M_lam ^ 2 * T ^ 8 * (1 + Real.log x) ^ 8 *
    K ^ 2 * L ^ 3 * x ^ (-(48 : ℝ) * ε / 100)
  have hBsq_bd : ∀ (a' : ℤ) (R_cur H_cur : ℕ) (ω : ℝ) (w_rel : ℕ → ℕ → ℕ → ℂ),
      a' ≠ 0 → a'.natAbs ≤ a.natAbs →
      1 ≤ R_cur → Δ / (10 * Q * E) ≤ (R_cur : ℝ) →
      (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * K * L / (Q * E) →
      1 ≤ H_cur → H_cur ≤ 2 * H₂ → |ω| ≤ 5 * M / Q →
      (∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_lam) →
      (R_cur : ℝ) * reducedOuterSq a' E K L R_cur H_cur ω w_rel ≤ B_sq := by
    intro a' R_cur H_cur ω w_rel ha' ha'_le hR1 _ hR_hi hH1 hH_le hω hw_rel
    have hH_hi : (H_cur : ℝ) ≤ 2 * (Q / M) * x ^ (ε / 100) := by
      have h1 : (H_cur : ℝ) ≤ 2 * (H₂ : ℝ) := by exact_mod_cast hH_le
      linarith only [h1, hH2_hi]
    exact hsq_thm ⟨ha, ha', ha'_le, hε, hε_le, hc₁, hc₁₂, hx16, hKLM_lo, hKLM_hi, hK, hL, hM,
      hQ_lo, hQ_hi, hQKL, hLK, hbranch, hE_eq, hR1, hR_hi, hH1, hH_hi, hω, hT1, htau_x40,
      hx_c2, hx_c1, hx_a, hx_Y, hx_box⟩ (by dsimp only [M_lam]; positivity) hw_rel
  have hred_app := hred ha hQ1 hE1 hM1 hK1 hL1 hΔ_pos h12QE_Δ hΔ_hi hH2_ge1
    (by dsimp only [M_α]; positivity) (by dsimp only [M_lam]; positivity) (by dsimp only [B_sq]; positivity)
    hMα_bd hMlam_bd hBsq_bd

  have hH2_QM : (H₂ : ℝ) ≤ (1 / c₁) * (Q * K * L / x) * x ^ (ε / 100) := by
    have hM_lo : c₁ * x / (K * L) ≤ M := (div_le_iff₀ (mul_pos hKpos hLpos)).mpr (by linarith only [hKLM_lo])
    have h1 : Q / M ≤ (1 / c₁) * (Q * K * L / x) := by
      calc Q / M ≤ Q / (c₁ * x / (K * L)) := div_le_div_of_nonneg_left hQpos.le (by positivity) hM_lo
        _ = (1 / c₁) * (Q * K * L / x) := by field_simp [hc₁.ne', hxpos.ne', hKpos.ne', hLpos.ne']
    exact hH2_hi.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have hKL_35 : K * L ≤ x ^ ((3 : ℝ) / 5 + ε) := by
    rcases hbranch with ⟨hkl, _⟩ | ⟨_, _, hkl35, _⟩
    · exact hkl.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε]))
    · exact hkl35
  have hT1_bd : 2 * C_lin * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * M_α ^ 2 * (K * L) / Q ^ 2 ≤
      C_1 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) :=
    triple_bfi_e2_term1 hε hε_le hc₁ hx16 hQpos hKpos hLpos hClin hCA1 hQ_hi hKL_35 hH2_QM
  have h6x : (6 : ℝ) ≤ x ^ (ε / 200) :=
    (by linarith only [hBthr_ge] : (6 : ℝ) ≤ B_thr).trans (hBthr_mono (by linarith only [hε]))
  have hT2_bd : 2 * C_dec * (H₂ : ℝ) * M_α ^ 2 * (K * L) ^ 2 /
        (Q * (1 + (H₂ : ℝ) * M / (3 * Q)) ^ N_dec) ≤
      C_2 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) :=
    triple_bfi_e2_term2 hε hε_le hx16 hQpos hMpos hCdec hCA1 hQ_hi hM hH2_lo hH2_hi hQM_x_ge2 h6x
  have h8a_x : 8 * (a.natAbs : ℝ) ≤ x := by
    have h1 : 8 * (a.natAbs : ℝ) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) := by
      have hm1 : (1 : ℝ) ≤ max 1 (1 / c₁) := le_max_left _ _
      nlinarith only [ha1, hm1]
    exact (h1.trans hx_a).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε_le])).trans_eq (Real.rpow_one x))
  have hT3_bd : (16000 * C_sep / Q) * ((Nat.log 2 H₂ + 2 : ℕ) : ℝ) * (a.natAbs.divisors.card : ℝ) *
        ((Nat.log 2 ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ + 1 : ℕ) : ℝ) *
        (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 *
        Real.sqrt ((∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2) *
          (∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2) * B_sq) ≤
      C_3 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) :=
    triple_bfi_e2_term3 hε hx16 hQ1 hE1 hK1 hL1 hMpos hCsep hCsq1 hCA1 hCB1 hCT1
      hQ_hi hM hKL_le_x h8a_x hΔ_pos hΔ_lo hH2_ge1 hH2_hi hMα_bd hMη_bd
  have hsum3 : C_1 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) + C_2 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) +
      C_3 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) ≤ C_tot * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
    have hnn : 0 ≤ (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by positivity
    have heq1 : C_1 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) + C_2 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) +
        C_3 * (K * L) ^ 2 / (Q * x ^ (ε / 10)) = (C_1 + C_2 + C_3) * ((K * L) ^ 2 / (Q * x ^ (ε / 10))) := by ring
    have heq2 : C_tot * (K * L) ^ 2 / (Q * x ^ (ε / 10)) = (C_1 + C_2 + C_3 + 1) * ((K * L) ^ 2 / (Q * x ^ (ε / 10))) := by
      dsimp only [C_tot]; ring
    rw [heq1, heq2]; linarith only [hnn]
  linarith only [hred_app, hT1_bd, hT2_bd, hT3_bd, hsum3]

end
end Conjectures.Goldbach.Maynard11over21.TripleRoughBFI
