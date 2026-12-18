import Mathlib
import Conjectures.TriangleLogSaving.Pc01
import Conjectures.TriangleLogSaving.D05a
import Conjectures.TriangleLogSaving.Pc04
import Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
import Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

namespace Conjectures.TriangleLogSaving.Pc06Aux

open MeasureTheory Set Finset
open Conjectures.TriangleLogSaving.Pc04Aux
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

noncomputable section

lemma pc06_part1
    (hCompact :
      RiemannHypothesis →
      let ρ := fun y : ℝ => (1 / 2 : ℂ) + Complex.I * y
      let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
      let F := fun (T : ℝ) (Γ : Finset ℝ) (a : ℝ) =>
        2 * Real.pi / (T * Real.log T) * ∑ y ∈ Γ, ∑ z ∈ Γ,
          (m y : ℝ) * m z * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * a * Real.log T)
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
        ∃ Γ : Finset ℝ, full' Γ (Set.Ioc 0 T) ∧ ∀ a : ℝ, 1 ≤ a → a ≤ 2 → F T Γ a ≤ C)
    (hGrow :
      RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      let mult' : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult' y
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∃ Γ : Finset ℝ, full' (Set.Ioc 0 x) Γ ∧
      let F : ℝ → ℝ := fun t =>
        let S := Γ.filter (fun y => y ≤ t)
        ∑ y ∈ S, ∑ z ∈ S, ((mult' y * mult' z : ℕ) : ℝ) *
          (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
      let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
      ∀ j ∈ M, let T := (2 : ℝ) ^ j
               let a := Real.log x / Real.log T
               2 ≤ a → F T * (1 + Real.log a) ^ 2 ≤ C * T * Real.log T * a ^ 2)
    (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ Γ : Finset ℝ, full (Set.Ioc 0 (4 * x ^ 2)) Γ →
        let M := (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter
          (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
        (∑ m ∈ M, (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ m)) / (2 : ℝ) ^ m +
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2)) ≤
          C * (Real.log x) ^ 2 := by
  obtain ⟨C1, hC1, hComp⟩ := hCompact hRH
  obtain ⟨C2, hC2, hGr⟩ := hGrow hRH
  obtain ⟨Cp1, hCp1, hPc01⟩ := Conjectures.TriangleLogSaving.Pc01 hRH
  obtain ⟨Cd05, hCd05, hD05⟩ := Conjectures.TriangleLogSaving.D05a
  obtain ⟨Ctriv, hCtriv, hTriv⟩ := F_trivial_upper hRH
  obtain ⟨Cmont, hCmont, hMont⟩ := montgomery_F_upper hRH
  obtain ⟨_, hIntD02, _⟩ := d02d_clean hRH
  let Cmid : ℝ := 3 * C1 / (2 * Real.pi) + 32 * C2
  have hCmid_pos : 0 < Cmid := by dsimp only [Cmid]; positivity
  let Ctot : ℝ := Cd05 * (4 * Ctriv + Cmont) + (2 * Cmid + Cp1)
  refine ⟨Ctot, by dsimp only [Ctot]; positivity, fun x hx Γ hΓ => ?_⟩
  set L : ℝ := Real.log x
  have hL_ge2 : 2 ≤ L := log_ge_two hx
  have hL_pos : 0 < L := by linarith
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  let Lmax : ℕ := ⌊Real.logb 2 (2 * x ^ 2)⌋₊
  let F : ℝ → ℝ := fun t => Fset x (Γ.filter (fun y => y ≤ t))
  let Fend : ℕ → ℝ := fun m => F ((2 : ℝ) ^ m) / (2 : ℝ) ^ m
  let Iblock : ℕ → ℝ := fun m =>
    ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2
  have h2m_le : ∀ m : ℕ, m ≤ Lmax → (2 : ℝ) ^ m ≤ 2 * x ^ 2 := fun m hm =>
    two_pow_le_of_le_floor_logb (by nlinarith) hm
  have hMall_eq : (Finset.range (Lmax + 1)).filter (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2) =
      Finset.range (Lmax + 1) :=
    Finset.filter_true_of_mem fun m hm => h2m_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  change (∑ m ∈ (Finset.range (Lmax + 1)).filter (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2),
      (Fend m + Iblock m)) ≤ Ctot * L ^ 2
  rw [hMall_eq]
  have hIcc_int : ∀ m : ℕ, m ≤ Lmax →
      IntegrableOn (fun t : ℝ => F t / t ^ 2) (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) := by
    intro m hm
    have hm_mem : m ∈ levelsFn x := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    have hint := hIntD02 x (by linarith) m hm_mem
    have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hioc : IntegrableOn (fun t : ℝ => F_finsum x t / t ^ 2)
        (Set.Ioc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint
    have hicc : IntegrableOn (fun t : ℝ => F_finsum x t / t ^ 2)
        (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr hioc
    have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by
      rw [pow_succ]; linarith [h2m_le m hm]
    refine hicc.congr_fun (fun t ht => ?_) measurableSet_Icc
    dsimp only [F]
    rw [F_finsum_eq_Fset hΓ (ht.2.trans h2m1_le)]
  classical
  let pOuter : ℕ → Prop := fun m => (2 : ℝ) ^ m < Real.exp (L ^ (2 / 3 : ℝ)) ∨ x ≤ (2 : ℝ) ^ m
  let Mouter := (Finset.range (Lmax + 1)).filter pOuter
  let Mmid := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp (L ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
  have hcomp_eq : (Finset.range (Lmax + 1)).filter (fun m => ¬ pOuter m) = Mmid := by
    ext m
    simp only [Mmid, pOuter, Finset.mem_filter, Finset.mem_range, not_or, not_lt, not_le]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      refine ⟨?_, hlo, hhi⟩
      have hlog : (m : ℝ) < Real.logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith), Real.rpow_natCast]
        exact hhi
      have hfl : m ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor hlog.le
      omega
    · rintro ⟨hm, hlo, hhi⟩
      refine ⟨?_, hlo, hhi⟩
      have hlog_le : Real.logb 2 x ≤ Real.logb 2 (2 * x ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by nlinarith)
      have hfl_le : ⌊Real.logb 2 x⌋₊ ≤ Lmax := Nat.floor_mono hlog_le
      omega
  -- Part A: Outer blocks via D05a + F_trivial_upper + montgomery_F_upper
  have hOuter : ∑ m ∈ Mouter, (Fend m + Iblock m) ≤ Cd05 * (4 * Ctriv + Cmont) * L ^ 2 := by
    have hnn_all : ∀ m : ℕ, m ≤ Lmax → 0 ≤ Fend m ∧ 0 ≤ Iblock m := by
      intro m _
      refine ⟨div_nonneg (Fset_nonneg x _) (by positivity), ?_⟩
      exact setIntegral_nonneg measurableSet_Icc fun t _ =>
        div_nonneg (Fset_nonneg x _) (sq_nonneg t)
    have hlo_all : ∀ m : ℕ, m ≤ Lmax → (2 : ℝ) ^ m < Real.exp (L ^ (2 / 3 : ℝ)) →
        Fend m ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 ∧
        Iblock m ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      intro m hm _
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by
        rw [pow_succ]; linarith [h2m_le m hm]
      have hF_t : ∀ t : ℝ, (2 : ℝ) ^ m ≤ t → t ≤ (2 : ℝ) ^ (m + 1) →
          F t ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 * t := by
        intro t ht1 ht2
        have ht_ge1 : (1 : ℝ) ≤ t := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans ht1
        have hfull_t := full_filter_full hΓ (ht2.trans h2m1_le)
        have hb := hTriv x t (Γ.filter (fun y => y ≤ t)) ht_ge1 hfull_t
        have hlog_le : Real.log (2 * t) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
          have h2t : 2 * t ≤ (2 : ℝ) ^ (m + 2) := by rw [pow_succ]; linarith
          have hl2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc
            Real.log (2 * t) ≤ Real.log ((2 : ℝ) ^ (m + 2)) :=
              Real.log_le_log (by positivity) h2t
            _ = ((m + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
            _ ≤ ((m + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (by positivity)
            _ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hsq : (Real.log (2 * t)) ^ 2 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
          linarith [show (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 = 4 * ((m + 1 : ℕ) : ℝ) ^ 2 by ring]
        calc
          F t ≤ Ctriv * t * (Real.log (2 * t)) ^ 2 := hb
          _ ≤ Ctriv * t * (4 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 * t := by ring
      constructor
      · dsimp only [Fend]
        have h1 := hF_t ((2 : ℝ) ^ m) le_rfl (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])
        rw [div_le_iff₀ (by positivity)]
        exact h1
      · dsimp only [Iblock]
        have hle2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
        let B : ℝ := 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2 ≤ B := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          calc
            F t / t ^ 2 ≤ (4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 * t) / t ^ 2 :=
              div_le_div_of_nonneg_right (hF_t t ht.1 ht.2) (sq_nonneg t)
            _ = 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 / t := by field_simp [htpos.ne']
            _ ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) ht.1
        have hconst_int : IntegrableOn (fun _ : ℝ => B) (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
          integrableOn_const (by simp [Real.volume_Icc])
        calc
          (∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)
            ≤ ∫ _t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), B :=
              setIntegral_mono_on (hIcc_int m hm) hconst_int measurableSet_Icc hpt
          _ = ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) * B := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith)]
          _ = 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 := by
              dsimp only [B]
              have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
              rw [pow_succ]
              field_simp [h2m_ne]
              ring
    have hhi_all : ∀ m : ℕ, m ≤ Lmax → x ≤ (2 : ℝ) ^ m →
        Fend m ≤ Cmont * L ∧ Iblock m ≤ Cmont * L := by
      intro m hm hxm
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by
        rw [pow_succ]; linarith [h2m_le m hm]
      have hF_t : ∀ t : ℝ, (2 : ℝ) ^ m ≤ t → t ≤ (2 : ℝ) ^ (m + 1) → F t ≤ Cmont * t * L := by
        intro t ht1 ht2
        have hfull_t := full_filter_full hΓ (ht2.trans h2m1_le)
        exact hMont x t (by linarith) (hxm.trans ht1) (by linarith [sq_nonneg x]) _ hfull_t
      constructor
      · dsimp only [Fend]
        have h1 := hF_t ((2 : ℝ) ^ m) le_rfl (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])
        rw [div_le_iff₀ (by positivity)]
        linarith
      · dsimp only [Iblock]
        have hle2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
        let B : ℝ := Cmont * L / (2 : ℝ) ^ m
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2 ≤ B := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          calc
            F t / t ^ 2 ≤ (Cmont * t * L) / t ^ 2 :=
              div_le_div_of_nonneg_right (hF_t t ht.1 ht.2) (sq_nonneg t)
            _ = Cmont * L / t := by field_simp [htpos.ne']
            _ ≤ Cmont * L / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) ht.1
        have hconst_int : IntegrableOn (fun _ : ℝ => B) (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
          integrableOn_const (by simp [Real.volume_Icc])
        calc
          (∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)
            ≤ ∫ _t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), B :=
              setIntegral_mono_on (hIcc_int m hm) hconst_int measurableSet_Icc hpt
          _ = ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) * B := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith)]
          _ = Cmont * L := by
              dsimp only [B]
              have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
              rw [pow_succ]
              field_simp [h2m_ne]
              ring
    have hd := hD05 x (4 * Ctriv) Cmont Fend Iblock (by linarith) (by positivity) hCmont.le
      hnn_all hlo_all hhi_all
    convert hd using 1
  -- Part B: Middle block endpoints E via hCompact (1 ≤ a < 2) and hGrow (2 ≤ a)
  have hE_mid : ∑ j ∈ Mmid, Fend j ≤ Cmid * L ^ 2 := by
    let aFn : ℕ → ℝ := fun j => L / Real.log ((2 : ℝ) ^ j)
    have hMmid_props : ∀ j ∈ Mmid,
        2 ≤ (2 : ℝ) ^ j ∧ 1 ≤ Real.log ((2 : ℝ) ^ j) ∧ Real.log ((2 : ℝ) ^ j) < L ∧ 1 ≤ j := by
      intro j hj
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hj
      have hL23 : (1 : ℝ) ≤ L ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have he1 : Real.exp 1 ≤ (2 : ℝ) ^ j := (Real.exp_le_exp.mpr hL23).trans hlo
      have h2j_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by linarith [Real.exp_one_gt_d9]
      have hlog_ge1 : (1 : ℝ) ≤ Real.log ((2 : ℝ) ^ j) := by
        have h := Real.log_le_log (Real.exp_pos 1) he1
        rwa [Real.log_exp] at h
      have hlog_lt : Real.log ((2 : ℝ) ^ j) < L :=
        Real.log_lt_log (by positivity) hhi
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        norm_num at h2j_ge2
      exact ⟨h2j_ge2, hlog_ge1, hlog_lt, hj1⟩
    have hMmid_card : (Mmid.card : ℝ) ≤ 3 * L := by
      have hsub : Mmid ⊆ Finset.range (⌊Real.logb 2 x⌋₊ + 1) := Finset.filter_subset _ _
      have hc : (Mmid.card : ℝ) ≤ (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
        have h := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
        exact_mod_cast h
      have hlogb : Real.logb 2 x ≤ 2 * L := by
        rw [Real.logb, div_le_iff₀ hl2_pos]
        nlinarith
      have hfl : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x :=
        Nat.floor_le (Real.logb_nonneg (by norm_num) (by linarith))
      linarith
    rw [← Finset.sum_filter_add_sum_filter_not Mmid (fun j => aFn j < 2)]
    -- Sub-part B1: 1 < a < 2 (compact exponent range via hCompact)
    have hB1 : ∑ j ∈ Mmid.filter (fun j => aFn j < 2), Fend j ≤ (3 * C1 / (2 * Real.pi)) * L ^ 2 := by
      have hterm : ∀ j ∈ Mmid.filter (fun j => aFn j < 2),
          Fend j ≤ (C1 / (2 * Real.pi)) * L := by
        intro j hj
        obtain ⟨hjM, ha_lt2⟩ := Finset.mem_filter.mp hj
        obtain ⟨hT2, hlogT1, hlogT_lt, _⟩ := hMmid_props j hjM
        have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hjM).2.2
        set T : ℝ := (2 : ℝ) ^ j
        have hT_pos : 0 < T := by positivity
        have hlogT_pos : 0 < Real.log T := by linarith
        have ha_ge1 : 1 ≤ aFn j := by
          dsimp only [aFn]
          rw [one_le_div hlogT_pos]
          exact hlogT_lt.le
        obtain ⟨ΓT, hΓT, hFT⟩ := hComp T hT2
        have hΓT_full : full (Set.Ioc 0 T) ΓT := by
          intro y
          have h := hΓT y
          have hpt : (1 / 2 : ℂ) + Complex.I * (y : ℂ) = (1 / 2 : ℂ) + (y : ℂ) * Complex.I := by ring
          simpa only [full, mult, hpt] using h
        have hΓT_eq : ΓT = Γ.filter (fun y => y ≤ T) := by
          ext y
          rw [hΓT_full y, (full_filter_full hΓ (by nlinarith [h2j_lt] : T ≤ 4 * x ^ 2)) y]
        have hba := hFT (aFn j) ha_ge1 ha_lt2.le
        have hsum_eq :
            (∑ y ∈ ΓT, ∑ z ∈ ΓT,
              ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) : ℝ) *
                (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (z : ℂ)) : ℝ)) *
                (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * aFn j * Real.log T)) = F T := by
          rw [hΓT_eq]
          dsimp only [F, Fset]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          have hpt1 : (1 / 2 : ℂ) + Complex.I * (y : ℂ) = (1 / 2 : ℂ) + (y : ℂ) * Complex.I := by ring
          have hpt2 : (1 / 2 : ℂ) + Complex.I * (z : ℂ) = (1 / 2 : ℂ) + (z : ℂ) * Complex.I := by ring
          have ha_mul : (y - z) * aFn j * Real.log T = (y - z) * Real.log x := by
            dsimp only [aFn, T]
            change (y - z) * (Real.log x / Real.log ((2 : ℝ) ^ j)) * Real.log ((2 : ℝ) ^ j) =
              (y - z) * Real.log x
            have hlt' : Real.log ((2 : ℝ) ^ j) ≠ 0 := hlogT_pos.ne'
            field_simp [hlt']
          simp only [mult, hpt1, hpt2, ha_mul, Nat.cast_mul]
        dsimp only at hba
        rw [hsum_eq] at hba
        have hF_le : F T / T ≤ (C1 / (2 * Real.pi)) * Real.log T := by
          have hpi : 0 < 2 * Real.pi := by positivity
          have hmul := mul_le_mul_of_nonneg_left hba (show 0 ≤ Real.log T / (2 * Real.pi) by positivity)
          have hlhs : (Real.log T / (2 * Real.pi)) * (2 * Real.pi / (T * Real.log T) * F T) = F T / T := by
            field_simp [hpi.ne', hT_pos.ne', hlogT_pos.ne']
          have hrhs : (Real.log T / (2 * Real.pi)) * C1 = (C1 / (2 * Real.pi)) * Real.log T := by ring
          linarith
        exact hF_le.trans (mul_le_mul_of_nonneg_left hlogT_lt.le (by positivity))
      calc
        ∑ j ∈ Mmid.filter (fun j => aFn j < 2), Fend j
          ≤ ∑ _j ∈ Mmid.filter (fun j => aFn j < 2), (C1 / (2 * Real.pi)) * L :=
            Finset.sum_le_sum hterm
        _ = ((Mmid.filter (fun j => aFn j < 2)).card : ℝ) * ((C1 / (2 * Real.pi)) * L) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Mmid.card : ℝ) * ((C1 / (2 * Real.pi)) * L) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ ≤ (3 * L) * ((C1 / (2 * Real.pi)) * L) :=
            mul_le_mul_of_nonneg_right hMmid_card (by positivity)
        _ = (3 * C1 / (2 * Real.pi)) * L ^ 2 := by ring
    -- Sub-part B2: 2 ≤ a (growing exponent range via hGrow + dyadic grouping in a)
    have hB2 : ∑ j ∈ Mmid.filter (fun j => ¬ aFn j < 2), Fend j ≤ 32 * C2 * L ^ 2 := by
      obtain ⟨Γg, hΓg, hGbd⟩ := hGr x hx
      let M2 := Mmid.filter (fun j => ¬ aFn j < 2)
      let key : ℕ → ℕ := fun j => ⌊Real.logb 2 (aFn j)⌋₊
      let K : ℕ := M2.sup key + 1
      have hmaps : ∀ j ∈ M2, key j ∈ Finset.range K := fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hj))
      calc
        ∑ j ∈ M2, Fend j
          = ∑ k ∈ Finset.range K, ∑ j ∈ M2.filter (fun j => key j = k), Fend j :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ ≤ ∑ k ∈ Finset.range K, (16 * C2 * L ^ 2) * ((1 : ℝ) / (1 + 0 + (k : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            let Bk := M2.filter (fun j => key j = k)
            have hBk_sub : Bk ⊆ Finset.Icc 1 ⌊L / ((2 : ℝ) ^ k * Real.log 2)⌋₊ := by
              intro j hj
              obtain ⟨hj2, hkj⟩ := Finset.mem_filter.mp hj
              obtain ⟨hjM, hna⟩ := Finset.mem_filter.mp hj2
              obtain ⟨_, hlogT1, _, hj1⟩ := hMmid_props j hjM
              have ha2 : 2 ≤ aFn j := le_of_not_gt hna
              have h2k_le_a : (2 : ℝ) ^ k ≤ aFn j := by
                have hfl : (k : ℝ) ≤ Real.logb 2 (aFn j) := by
                  rw [← hkj]; exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by linarith))
                have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hfl
                rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
              have hlog_eq : Real.log ((2 : ℝ) ^ j) = (j : ℝ) * Real.log 2 := Real.log_pow 2 j
              have hj_le : (j : ℝ) ≤ L / ((2 : ℝ) ^ k * Real.log 2) := by
                rw [le_div_iff₀ (by positivity)]
                have h1 : (2 : ℝ) ^ k * Real.log ((2 : ℝ) ^ j) ≤ L := by
                  dsimp only [aFn] at h2k_le_a
                  exact (le_div_iff₀ (by linarith)).mp h2k_le_a
                rw [hlog_eq] at h1
                linarith
              exact Finset.mem_Icc.mpr ⟨hj1, Nat.le_floor hj_le⟩
            have hBk_card : (Bk.card : ℝ) ≤ L / ((2 : ℝ) ^ k * Real.log 2) := by
              have h1 : (Bk.card : ℝ) ≤ (⌊L / ((2 : ℝ) ^ k * Real.log 2)⌋₊ : ℝ) := by
                have hc := (Finset.card_le_card hBk_sub).trans_eq (Nat.card_Icc 1 _)
                simp only [add_tsub_cancel_right] at hc
                exact_mod_cast hc
              exact h1.trans (Nat.floor_le (by positivity))
            have hterm_k : ∀ j ∈ Bk,
                Fend j ≤ C2 * L ^ 2 * ((2 : ℝ) ^ (k + 1) / L) * (4 / ((k : ℝ) + 1) ^ 2) := by
              intro j hj
              obtain ⟨hj2, hkj⟩ := Finset.mem_filter.mp hj
              obtain ⟨hjM, hna⟩ := Finset.mem_filter.mp hj2
              obtain ⟨_, hlogT1, _, _⟩ := hMmid_props j hjM
              have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hjM).2.2
              have ha2 : 2 ≤ aFn j := le_of_not_gt hna
              have h2k_le_a : (2 : ℝ) ^ k ≤ aFn j := by
                have hfl : (k : ℝ) ≤ Real.logb 2 (aFn j) := by
                  rw [← hkj]; exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by linarith))
                have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hfl
                rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
              have ha_lt_2k1 : aFn j < (2 : ℝ) ^ (k + 1) := by
                have hlt : Real.logb 2 (aFn j) < ((k + 1 : ℕ) : ℝ) := by
                  rw [← hkj]; push_cast; exact Nat.lt_floor_add_one _
                have h1 := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hlt
                rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
              have hg := hGbd j hjM ha2
              have hFeq : Fset x (Γg.filter (fun y => y ≤ (2 : ℝ) ^ j)) = F ((2 : ℝ) ^ j) := by
                dsimp only [F]
                rw [full_filter_eq hΓg hΓ h2j_lt.le (by nlinarith [h2j_lt])]
              change Fset x (Γg.filter (fun y => y ≤ (2 : ℝ) ^ j)) * (1 + Real.log (aFn j)) ^ 2 ≤
                C2 * (2 : ℝ) ^ j * Real.log ((2 : ℝ) ^ j) * (aFn j) ^ 2 at hg
              rw [hFeq] at hg
              have hlog_a_ge : ((k : ℝ) + 1) / 2 ≤ 1 + Real.log (aFn j) := by
                have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (aFn j) := by
                  have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k_le_a
                  rwa [Real.log_pow] at h
                have h2 : (k : ℝ) / 2 ≤ (k : ℝ) * Real.log 2 := by
                  nlinarith [Nat.cast_nonneg (α := ℝ) k]
                linarith
              have hlogT_ge : L / (2 : ℝ) ^ (k + 1) ≤ Real.log ((2 : ℝ) ^ j) := by
                rw [div_le_iff₀ (by positivity)]
                dsimp only [aFn] at ha_lt_2k1
                have h1 := (div_lt_iff₀ (by linarith)).mp ha_lt_2k1
                linarith
              have hlogT_pos : 0 < Real.log ((2 : ℝ) ^ j) := by linarith
              have h1a_pos : 0 < 1 + Real.log (aFn j) := by
                linarith [Nat.cast_nonneg (α := ℝ) k]
              have hFend1 : Fend j ≤ C2 * L ^ 2 / (Real.log ((2 : ℝ) ^ j) * (1 + Real.log (aFn j)) ^ 2) := by
                dsimp only [Fend]
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hrew : C2 * (2 : ℝ) ^ j * Real.log ((2 : ℝ) ^ j) * (aFn j) ^ 2 =
                    C2 * (2 : ℝ) ^ j * L ^ 2 / Real.log ((2 : ℝ) ^ j) := by
                  dsimp only [aFn]; field_simp [hlogT_pos.ne']
                have hg2 : F ((2 : ℝ) ^ j) * (1 + Real.log (aFn j)) ^ 2 * Real.log ((2 : ℝ) ^ j) ≤
                    C2 * (2 : ℝ) ^ j * L ^ 2 := by
                  have hm := mul_le_mul_of_nonneg_right hg hlogT_pos.le
                  rw [hrew, div_mul_cancel₀ _ hlogT_pos.ne'] at hm
                  exact hm
                linarith
              have hden_ge : (L / (2 : ℝ) ^ (k + 1)) * (((k : ℝ) + 1) / 2) ^ 2 ≤
                  Real.log ((2 : ℝ) ^ j) * (1 + Real.log (aFn j)) ^ 2 :=
                mul_le_mul hlogT_ge (pow_le_pow_left₀ (by positivity) hlog_a_ge 2)
                  (by positivity) hlogT_pos.le
              calc
                Fend j ≤ C2 * L ^ 2 / (Real.log ((2 : ℝ) ^ j) * (1 + Real.log (aFn j)) ^ 2) := hFend1
                _ ≤ C2 * L ^ 2 / ((L / (2 : ℝ) ^ (k + 1)) * (((k : ℝ) + 1) / 2) ^ 2) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
                _ = C2 * L ^ 2 * ((2 : ℝ) ^ (k + 1) / L) * (4 / ((k : ℝ) + 1) ^ 2) := by
                    have hne1 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
                    have hne2 : ((k : ℝ) + 1) ≠ 0 := by positivity
                    field_simp [hL_pos.ne', hne1, hne2]
                    ring
            calc
              ∑ j ∈ Bk, Fend j
                ≤ ∑ _j ∈ Bk, C2 * L ^ 2 * ((2 : ℝ) ^ (k + 1) / L) * (4 / ((k : ℝ) + 1) ^ 2) :=
                  Finset.sum_le_sum hterm_k
              _ = (Bk.card : ℝ) * (C2 * L ^ 2 * ((2 : ℝ) ^ (k + 1) / L) * (4 / ((k : ℝ) + 1) ^ 2)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (L / ((2 : ℝ) ^ k * Real.log 2)) *
                    (C2 * L ^ 2 * ((2 : ℝ) ^ (k + 1) / L) * (4 / ((k : ℝ) + 1) ^ 2)) :=
                  mul_le_mul_of_nonneg_right hBk_card (by positivity)
              _ = (8 / Real.log 2) * C2 * L ^ 2 * ((1 : ℝ) / (1 + 0 + (k : ℝ)) ^ 2) := by
                  have hne1 : (2 : ℝ) ^ k ≠ 0 := by positivity
                  have hne2 : (1 + 0 + (k : ℝ)) ≠ 0 := by positivity
                  rw [pow_succ]
                  have hadd : (k : ℝ) + 1 = 1 + 0 + (k : ℝ) := by ring
                  rw [hadd]
                  field_simp [hL_pos.ne', hne1, hl2_pos.ne', hne2]
                  ring
              _ ≤ (16 * C2 * L ^ 2) * ((1 : ℝ) / (1 + 0 + (k : ℝ)) ^ 2) := by
                  have h8 : 8 / Real.log 2 ≤ 16 := by rw [div_le_iff₀ hl2_pos]; linarith
                  have hfac : 0 ≤ C2 * L ^ 2 * ((1 : ℝ) / (1 + 0 + (k : ℝ)) ^ 2) := by positivity
                  have h := mul_le_mul_of_nonneg_right h8 hfac
                  linarith [show (8 / Real.log 2) * (C2 * L ^ 2 * (1 / (1 + 0 + (k : ℝ)) ^ 2)) =
                    (8 / Real.log 2) * C2 * L ^ 2 * (1 / (1 + 0 + (k : ℝ)) ^ 2) by ring,
                    show 16 * (C2 * L ^ 2 * (1 / (1 + 0 + (k : ℝ)) ^ 2)) =
                    (16 * C2 * L ^ 2) * (1 / (1 + 0 + (k : ℝ)) ^ 2) by ring]
        _ = (16 * C2 * L ^ 2) * ∑ k ∈ Finset.range K, (1 : ℝ) / (1 + 0 + (k : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (16 * C2 * L ^ 2) * (2 / (1 + 0)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le 0 le_rfl K) (by positivity)
        _ = 32 * C2 * L ^ 2 := by ring
    dsimp only [Cmid]
    linarith
  -- Part C: Middle block integrals I via Pc01
  have hI_mid : ∑ j ∈ Mmid, Iblock j ≤ (Cmid + Cp1) * L ^ 2 := by
    obtain ⟨Γ1, hΓ1, _, _, hI_le⟩ := hPc01 x hx
    have hE_eq : ∑ j ∈ Mmid, Fset x (Γ1.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j =
        ∑ j ∈ Mmid, Fend j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
      dsimp only [Fend, F]
      rw [full_filter_eq hΓ1 hΓ (by linarith) (by nlinarith)]
    have hI_eq : ∑ j ∈ Mmid,
        (∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
          Fset x (Γ1.filter (fun y => y ≤ t)) / t ^ 2) =
        ∑ j ∈ Mmid, Iblock j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
      have h2j1 : (2 : ℝ) ^ (j + 1) ≤ 2 * x := by rw [pow_succ]; linarith
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      dsimp only [F]
      rw [full_filter_eq hΓ1 hΓ (ht.2.trans h2j1) (ht.2.trans (by nlinarith))]
    have hI_pc : ∑ j ∈ Mmid, Iblock j ≤ (∑ j ∈ Mmid, Fend j) + Cp1 * L ^ 2 := by
      rw [← hI_eq, ← hE_eq]
      exact hI_le
    linarith [hE_mid]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Lmax + 1)) pOuter, hcomp_eq]
  have hMid_sum : ∑ j ∈ Mmid, (Fend j + Iblock j) =
      (∑ j ∈ Mmid, Fend j) + ∑ j ∈ Mmid, Iblock j := Finset.sum_add_distrib
  rw [hMid_sum]
  dsimp only [Ctot]
  linarith

end

end Conjectures.TriangleLogSaving.Pc06Aux

theorem Conjectures.TriangleLogSaving.Pc06 : ((
  RiemannHypothesis →
  let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
  let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

  let F := fun (T : ℝ) (Γ : Finset ℝ) (a : ℝ) =>
   2*Real.pi/(T*Real.log T) * ∑ y ∈ Γ, ∑ z ∈ Γ,
    (m y:ℝ)*m z * (4/(4+(y-z)^2))*Real.cos ((y-z)*a*Real.log T)

  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
   ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 T) ∧ ∀ a : ℝ, 1 ≤ a → a ≤ 2 → F T Γ a ≤ C
) →
(
  RiemannHypothesis →
  let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
  let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
    ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
  ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
  let F : ℝ → ℝ := fun t =>
    let S := Γ.filter (fun y => y ≤ t)
    ∑ y ∈ S, ∑ z ∈ S, ((mult y*mult z:ℕ):ℝ) *
      (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
  let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
    Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
  ∀ j ∈ M, let T := (2:ℝ)^j
           let a := Real.log x / Real.log T
           2 ≤ a → F T * (1+Real.log a)^2 ≤ C*T*Real.log T*a^2
) →
(
  (
    RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
        ∀ Γ : Finset ℝ, full (Set.Ioc 0 (4 * x ^ 2)) Γ →
          let F : ℝ → ℝ := fun t =>
            let S := Γ.filter (fun y => y ≤ t)
            ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
              (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
          let M := (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter
            (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
          (∑ m ∈ M, (F ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
            ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)) ≤
            C * (Real.log x) ^ 2
  ) ∧
  (
    RiemannHypothesis →
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        |S N| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  )
)) := by
  intro hCompact hGrow
  refine ⟨fun hRH => Conjectures.TriangleLogSaving.Pc06Aux.pc06_part1 hCompact hGrow hRH, fun hRH => ?_⟩
  obtain ⟨C0, hC0, hP1⟩ := Conjectures.TriangleLogSaving.Pc06Aux.pc06_part1 hCompact hGrow hRH
  exact Conjectures.TriangleLogSaving.Pc04Aux.pc04_part2 hRH hC0 hP1
