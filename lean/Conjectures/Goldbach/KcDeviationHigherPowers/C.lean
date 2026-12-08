import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationHigherPowers.B


open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators
noncomputable section
namespace KcHP

-- @@ rep_block

section rep_block_sec

open Complex MeasureTheory Set Filter DirichletCharacter
open SingleN2sSelberg

/-- Verbatim copy (renamed, made public) of the library lemma
SingleN2sMain.selberg_imprimitive_unweighted_L2 from SingleNGeneral2sEnergyGrh/WeightedSelberg.lean,
which is private there. Unweighted imprimitive Selberg mean square on [X/8, 2X], for every
window length 0 <= L <= h with 1 <= h <= X/100. Apply it with hGRH := LFunction_eq_zero_re. -/
theorem rep_block_selberg_unw (hGRH : GRHProp) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ (X M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h L : ℝ),
      1000 ≤ X → M ≤ X → 1 ≤ h → h ≤ (X : ℝ) / 100 → 0 ≤ L → L ≤ h →
      let U (z : ℝ) : ℂ :=
        ∑ n ∈ Finset.Icc 1 (4 * X),
          if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
            (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) else 0
      ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖U z‖ ^ 2 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_S, hCS_pos, hCS⟩ := selberg_primitive_mean_square hGRH
  refine ⟨4 * C_S + 1000, by positivity, ?_⟩
  intro X M _ χ h L hX hMX hh1 hhX hL0 hLh U
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_ge4 : 4 ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ (X : ℝ) by linarith)]
  have hlog_sq_le : (Real.log (X : ℝ)) ^ 2 ≤ 4 * (X : ℝ) := by
    have hsq : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have h1 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hXpos)).trans (by linarith)
      rw [Real.log_sqrt hXpos.le] at h1; linarith
    have h2 := pow_le_pow_left₀ (by linarith) hsq 2
    rw [mul_pow, Real.sq_sqrt hXpos.le] at h2; linarith
  have hU_int : IntervalIntegrable (fun z : ℝ => ‖U z‖ ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
    have hmeas : Measurable U := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), (ArithmeticFunction.vonMangoldt n + 1)) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
    by_cases hc : z < (n : ℝ) ∧ (n : ℝ) ≤ z + L
    · rw [if_pos hc]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      have h2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      linarith
    · rw [if_neg hc, norm_zero]; linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  by_cases hL1 : L < 1
  · have hpt : ∀ z ∈ Set.Icc ((X : ℝ) / 8) (2 * (X : ℝ)), ‖U z‖ ^ 2 ≤ (3 * Real.log (X : ℝ)) ^ 2 := by
      intro z _
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hcard : ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hab1 : (a : ℝ) < (b : ℝ) + 1 := by linarith
        have hab2 : (b : ℝ) < (a : ℝ) + 1 := by linarith
        have hlt1 : a < b + 1 := by exact_mod_cast hab1
        have hlt2 : b < a + 1 := by exact_mod_cast hab2
        omega
      dsimp only [U]; rw [← Finset.sum_filter]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L),
            ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0‖
          ≤ ∑ _n ∈ (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L), (3 * Real.log (X : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have h4X : (4 * X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith only [hXR]
            have hv : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log (X : ℝ) := by
              have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
              have h2 : (n : ℝ) ≤ (X : ℝ) ^ 2 := (show (n : ℝ) ≤ (4 * X : ℝ) by exact_mod_cast hnI.2).trans h4X
              have h3 := Real.log_le_log (by exact_mod_cast hnI.1) h2
              rw [Real.log_pow] at h3; push_cast at h3; linarith
            refine (norm_sub_le _ _).trans ?_
            have h1 : ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
            have h2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
            linarith
        _ = ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card * (3 * Real.log (X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (3 * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
        _ = 3 * Real.log (X : ℝ) := one_mul _
    calc ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖U z‖ ^ 2
        ≤ ∫ _z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (3 * Real.log (X : ℝ)) ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) hU_int intervalIntegrable_const hpt
      _ = (2 * (X : ℝ) - (X : ℝ) / 8) * (9 * (Real.log (X : ℝ)) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (4 * C_S + 1000) * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have hsq_nn : 0 ≤ (Real.log (X : ℝ)) ^ 2 := sq_nonneg _
          have h1 : (2 * (X : ℝ) - (X : ℝ) / 8) * 9 ≤ 1000 * h * (X : ℝ) := by nlinarith only [hXR, hh1]
          have h2 : (2 * (X : ℝ) - (X : ℝ) / 8) * (9 * (Real.log (X : ℝ)) ^ 2) ≤
              1000 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [h1, hsq_nn]
          have hnn : 0 ≤ h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
          nlinarith only [h2, hCS_pos, hnn]
  · push_neg at hL1
    let q₀ : ℕ := χ.conductor
    haveI : NeZero q₀ := ⟨χ.conductor_ne_zero⟩
    let χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
    have hq₀_dvd : q₀ ∣ M := χ.conductor_dvd_level
    have hMpos : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hq₀_leX : (q₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.le_of_dvd hMpos hq₀_dvd).trans hMX
    have hχ_one_iff : χ = 1 ↔ q₀ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one
    have hfloor4X : ⌊4 * (X : ℝ)⌋₊ = 4 * X := by
      have : (4 * (X : ℝ)) = ((4 * X : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    have hprim := hCS q₀ χ₀ χ.primitiveCharacter_isPrimitive (X : ℝ) L hXR hq₀_leX hL1 (hLh.trans hhX)
    simp only [hfloor4X] at hprim
    let S_prim (z : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 (4 * X),
        if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
          (χ₀ (n : ZMod q₀) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    let Bad : Finset ℕ := (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n M)
    let B (z : ℝ) : ℝ := ∑ n ∈ Bad, if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0
    have hpt : ∀ z ∈ Set.Icc ((X : ℝ) / 8) (2 * (X : ℝ)),
        ‖U z‖ ^ 2 ≤ 4 * ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 + 4 * (B z) ^ 2 + 4 := by
      intro z hz
      have hcnt : ‖(∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
          (if q₀ = 1 then (L : ℂ) else 0)‖ ≤ 1 := by
        by_cases h1 : χ = 1
        · have hq1 : q₀ = 1 := hχ_one_iff.mp h1
          rw [if_pos hq1]
          simp only [if_pos h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard_eq : ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card =
              ⌊z + L⌋₊ - ⌊z⌋₊ := by
            have hset : (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L) =
                Finset.Ioc ⌊z⌋₊ ⌊z + L⌋₊ := by
              ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
              have hz_nn : 0 ≤ z := by linarith [hz.1]
              have hzL_nn : 0 ≤ z + L := by linarith [hz.1]
              constructor
              · rintro ⟨_, hlt, hle⟩
                exact ⟨(Nat.floor_lt hz_nn).mpr hlt, (Nat.le_floor_iff hzL_nn).mpr hle⟩
              · rintro ⟨h1', h2'⟩
                have hlt : z < (n : ℝ) := (Nat.floor_lt hz_nn).mp h1'
                have hle : (n : ℝ) ≤ z + L := (Nat.le_floor_iff hzL_nn).mp h2'
                have hn1 : 1 ≤ n := by omega
                have hn4 : (n : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by push_cast; linarith [hz.2]
                exact ⟨⟨hn1, by exact_mod_cast hn4⟩, hlt, hle⟩
            rw [hset, Nat.card_Ioc]
          rw [hcard_eq]
          have hfl_le : ⌊z⌋₊ ≤ ⌊z + L⌋₊ := Nat.floor_mono (by linarith)
          have hcast : ((⌊z + L⌋₊ - ⌊z⌋₊ : ℕ) : ℂ) - (L : ℂ) = (((⌊z + L⌋₊ : ℝ) - (⌊z⌋₊ : ℝ) - L : ℝ) : ℂ) := by
            rw [Nat.cast_sub hfl_le]; push_cast; ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          have h1a : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith [hz.1])
          have h1b : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
          have h2a : (⌊z + L⌋₊ : ℝ) ≤ z + L := Nat.floor_le (by linarith [hz.1])
          have h2b : z + L < (⌊z + L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (z + L)
          rw [abs_le]; constructor <;> linarith
        · have hqne : q₀ ≠ 1 := fun hq1 => h1 (hχ_one_iff.mpr hq1)
          simp [if_neg h1, if_neg hqne]
      have hdiff_eu : ‖(∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖ ≤ B z := by
        refine (norm_sum_le _ _).trans ?_
        have hsub :
            (∑ n ∈ Finset.Icc 1 (4 * X),
              ‖if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖) =
            ∑ n ∈ Bad,
              ‖if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnb => ?_
          have hcop : Nat.Coprime n M := by
            by_contra hnc; exact hnb (Finset.mem_filter.mpr ⟨hn, hnc⟩)
          have hcopZ : IsCoprime (n : ℤ) (M : ℤ) := by exact_mod_cast hcop.isCoprime
          have heq := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcopZ
          simp only [Int.cast_natCast] at heq
          dsimp only [χ₀]; rw [heq, sub_self, zero_mul]; split_ifs <;> simp
        rw [hsub]
        refine Finset.sum_le_sum fun n hn => ?_
        have hncop : ¬ Nat.Coprime n M := (Finset.mem_filter.mp hn).2
        have hχ0 : χ (n : ZMod M) = 0 := by
          apply MulChar.map_nonunit
          intro hu
          exact hncop ((ZMod.isUnit_iff_coprime n M).mp hu)
        rw [hχ0, zero_sub]
        split_ifs
        · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ₀ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
        · rw [norm_zero]
      have hdecomp : U z =
          (S_prim z - (if q₀ = 1 then (L : ℂ) else 0)) +
          (∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) -
          ((∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
            (if q₀ = 1 then (L : ℂ) else 0)) := by
        dsimp only [U, S_prim]
        have hcancel : ∀ a b c d : ℂ, (a - c) + b - (d - c) = a + b - d := fun a b c d => by ring
        rw [hcancel, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      have htri : ‖U z‖ ≤ ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ + B z + 1 := by
        rw [hdecomp]
        have h1 := norm_sub_le
          ((S_prim z - (if q₀ = 1 then (L : ℂ) else 0)) +
            ∑ n ∈ Finset.Icc 1 (4 * X),
              if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
          ((∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
            (if q₀ = 1 then (L : ℂ) else 0))
        have h2 := norm_add_le
          (S_prim z - (if q₀ = 1 then (L : ℂ) else 0))
          (∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
        linarith only [h1, h2, hdiff_eu, hcnt]
      have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 := fun a b c => by
        nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c),
          sq_nonneg a, sq_nonneg b, sq_nonneg c]
      calc ‖U z‖ ^ 2 ≤ (‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ + B z + 1) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 4 * ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 + 4 * (B z) ^ 2 + 4 * 1 ^ 2 := h3sq _ _ _
        _ = _ := by ring
    -- Bound ∫ B(z)^2 dz ≤ L * (∑_{n ∈ Bad} Λ n)^2 ≤ 16 L (log X)^4 ≤ 64 h X (log X)^2!
    have hB_int : IntervalIntegrable (fun z : ℝ => (B z) ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable B := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) ^ 2)).mono_fun'
        (hmeas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hBnn : 0 ≤ B z := Finset.sum_nonneg fun n _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
      exact pow_le_pow_left₀ hBnn (Finset.sum_le_sum fun n _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]) 2
    have hB_L2 : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (B z) ^ 2 ≤ 64 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hexpB : ∀ z : ℝ, (B z) ^ 2 ≤
          (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * B z := fun z => by
        have hBnn : 0 ≤ B z := Finset.sum_nonneg fun n _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
        have hBle : B z ≤ ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum fun n _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]
        nlinarith only [hBnn, hBle]
      have hB1_int : ∀ n ∈ Bad, IntervalIntegrable
          (fun z : ℝ => if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0)
          volume ((X : ℝ) / 8) (2 * (X : ℝ)) := fun n _ => by
        have hmeas : Measurable (fun z : ℝ => if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0) :=
          Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
            (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
        refine (intervalIntegrable_const (c := ArithmeticFunction.vonMangoldt n)).mono_fun' hmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs
        · rw [Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
      have hB_int1 : IntervalIntegrable B volume ((X : ℝ) / 8) (2 * (X : ℝ)) :=
        intervalIntegrable_sum_finset Bad _ _ _ hB1_int
      have hB_L1 : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), B z ≤ L * ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n := by
        dsimp only [B]
        rw [intervalIntegral_sum_finset Bad _ _ _ hB1_int, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hind : ∀ z : ℝ, (if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0) =
            (Set.Ico ((n : ℝ) - L) (n : ℝ)).indicator (fun _ => ArithmeticFunction.vonMangoldt n) z := fun z => by
          by_cases hc : z < (n : ℝ) ∧ (n : ℝ) ≤ z + L
          · rw [if_pos hc, Set.indicator_of_mem (s := Set.Ico ((n : ℝ) - L) (n : ℝ)) ⟨by linarith [hc.2], hc.1⟩]
          · rw [if_neg hc, Set.indicator_of_notMem (s := Set.Ico ((n : ℝ) - L) (n : ℝ)) (fun hx => hc ⟨hx.2, by linarith [hx.1]⟩)]
        simp_rw [hind]
        calc ∫ z in Set.Ioc ((X : ℝ) / 8) (2 * (X : ℝ)), (Set.Ico ((n : ℝ) - L) (n : ℝ)).indicator (fun _ => ArithmeticFunction.vonMangoldt n) z
            ≤ ∫ z in Set.Ico ((n : ℝ) - L) (n : ℝ), ArithmeticFunction.vonMangoldt n := by
              rw [MeasureTheory.setIntegral_indicator measurableSet_Ico]
              exact MeasureTheory.setIntegral_mono_set
                (integrableOn_const (by simp [Real.volume_Ico]))
                (Filter.Eventually.of_forall fun _ => ArithmeticFunction.vonMangoldt_nonneg)
                (Filter.Eventually.of_forall fun _ hx => hx.2)
          _ = L * ArithmeticFunction.vonMangoldt n := by
              rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ico,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      have heu := euler_loss_sum_le (by omega : 100 ≤ X) hMpos hMX
      have hBad_nn : 0 ≤ ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      calc ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (B z) ^ 2
          ≤ ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * B z :=
            intervalIntegral.integral_mono_on (by linarith) hB_int (hB_int1.const_mul _) fun z _ => hexpB z
        _ = (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), B z :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * (L * ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) :=
            mul_le_mul_of_nonneg_left hB_L1 hBad_nn
        _ = L * (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) ^ 2 := by ring
        _ ≤ h * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 :=
            mul_le_mul hLh (pow_le_pow_left₀ hBad_nn heu 2) (sq_nonneg _) (by linarith)
        _ = 16 * h * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
        _ ≤ 16 * h * (4 * (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)) (sq_nonneg _)
        _ = 64 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
    have hSp_int : IntervalIntegrable (fun z : ℝ => ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2)
        volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable S_prim := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := ((∑ n ∈ Finset.Icc 1 (4 * X), ArithmeticFunction.vonMangoldt n) + L) ^ 2)).mono_fun'
        ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      have h1 : ‖S_prim z‖ ≤ ∑ n ∈ Finset.Icc 1 (4 * X), ArithmeticFunction.vonMangoldt n :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ₀ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
          · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg)
      have h2 : ‖if q₀ = 1 then (L : ℂ) else 0‖ ≤ L := by split_ifs <;> [rw [Complex.norm_real, Real.norm_of_nonneg hL0]; simp [hL0]]
      linarith
    have hmono := intervalIntegral.integral_mono_on (by linarith : (X : ℝ) / 8 ≤ 2 * (X : ℝ)) hU_int
      (((hSp_int.const_mul 4).add (hB_int.const_mul 4)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add ((hSp_int.const_mul 4).add (hB_int.const_mul 4)) intervalIntegrable_const,
      intervalIntegral.integral_add (hSp_int.const_mul 4) (hB_int.const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hprim_h : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 ≤
        C_S * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
      hprim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLh hCS_pos.le) hXpos.le) (sq_nonneg _))
    have h4_bd : (2 * (X : ℝ) - (X : ℝ) / 8) * 4 ≤ 10 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hsq : 1 ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
      have h1 : 1 ≤ h * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hh1, hsq]
      nlinarith only [h1, hXpos]
    have hnn_tot : 0 ≤ h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    linarith only [hmono, hprim_h, hB_L2, h4_bd, hnn_tot]


/-- Window sum of chi(n) Lambda(n) - [chi = 1] over n in Icc 1 R with s < n <= t. -/
def rep_block_W {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (R : ℕ) (s t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 R, if s < (n : ℝ) ∧ (n : ℝ) ≤ t then
    (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) else 0

theorem rep_block_W_congr {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (R R' : ℕ) (s t s' t' : ℝ)
    (H : ∀ n : ℕ, 1 ≤ n → ((s < (n : ℝ) ∧ (n : ℝ) ≤ t ∧ n ≤ R) ↔ (s' < (n : ℝ) ∧ (n : ℝ) ≤ t' ∧ n ≤ R'))) :
    rep_block_W χ R s t = rep_block_W χ R' s' t' := by
  unfold rep_block_W
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨a, b, c⟩ := (H n h1).mp ⟨h3, h4, h2⟩
    exact ⟨⟨h1, c⟩, a, b⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨a, b, c⟩ := (H n h1).mpr ⟨h3, h4, h2⟩
    exact ⟨⟨h1, c⟩, a, b⟩

theorem rep_block_W_R {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (R R' : ℕ) (s t : ℝ)
    (h1 : t ≤ (R : ℝ)) (h2 : t ≤ (R' : ℝ)) : rep_block_W χ R s t = rep_block_W χ R' s t :=
  rep_block_W_congr χ R R' s t s t fun n _ => by
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨a, b, by exact_mod_cast b.trans h2⟩
    · rintro ⟨a, b, _⟩; exact ⟨a, b, by exact_mod_cast b.trans h1⟩

theorem rep_block_W_trunc {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (R : ℕ) (s t : ℝ)
    (h1 : (R : ℝ) ≤ t) : rep_block_W χ R s t = rep_block_W χ R s R :=
  rep_block_W_congr χ R R s t s R fun n _ => by
    constructor
    · rintro ⟨a, _, c⟩; exact ⟨a, by exact_mod_cast c, c⟩
    · rintro ⟨a, _, c⟩; exact ⟨a, (show (n : ℝ) ≤ R by exact_mod_cast c).trans h1, c⟩

theorem rep_block_W_empty {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (R : ℕ) (s t : ℝ)
    (h1 : t ≤ s) : rep_block_W χ R s t = 0 := by
  unfold rep_block_W
  exact Finset.sum_eq_zero fun n _ => if_neg fun h => by linarith [h.1, h.2]

theorem rep_block_f_bd {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (R n : ℕ) (hn : n ∈ Finset.Icc 1 R) :
    ‖(χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0)‖ ≤
      Real.log (R : ℝ) + 1 := by
  have hnI := Finset.mem_Icc.mp hn
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
  have h2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  have h3 : ArithmeticFunction.vonMangoldt n ≤ Real.log (R : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hnI.1) (by exact_mod_cast hnI.2))
  linarith

theorem rep_block_W_jump {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (R : ℕ) (s t s' t' p q : ℝ)
    (hpq : q < p + 1)
    (H : ∀ n : ℕ, ¬ ((s < (n : ℝ) ∧ (n : ℝ) ≤ t) ↔ (s' < (n : ℝ) ∧ (n : ℝ) ≤ t')) →
      p < (n : ℝ) ∧ (n : ℝ) ≤ q) :
    ‖rep_block_W χ R s t - rep_block_W χ R s' t'‖ ≤ Real.log (R : ℝ) + 1 := by
  have hc0 : 0 ≤ Real.log (R : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR; simp
    · have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith [Real.log_nonneg this]
  unfold rep_block_W
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hcard : ((Finset.Icc 1 R).filter (fun n : ℕ => p < (n : ℝ) ∧ (n : ℝ) ≤ q)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hab1 : (a : ℝ) < (b : ℝ) + 1 := by linarith
    have hab2 : (b : ℝ) < (a : ℝ) + 1 := by linarith
    have hlt1 : a < b + 1 := by exact_mod_cast hab1
    have hlt2 : b < a + 1 := by exact_mod_cast hab2
    omega
  refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => if p < (n : ℝ) ∧ (n : ℝ) ≤ q then
    Real.log (R : ℝ) + 1 else 0) fun n hn => ?_) ?_
  · by_cases hA : s < (n : ℝ) ∧ (n : ℝ) ≤ t <;> by_cases hB : s' < (n : ℝ) ∧ (n : ℝ) ≤ t'
    · rw [if_pos hA, if_pos hB, sub_self, norm_zero]; split_ifs <;> linarith
    · rw [if_pos (H n (by tauto)), if_pos hA, if_neg hB, sub_zero]
      exact rep_block_f_bd χ R n hn
    · rw [if_pos (H n (by tauto)), if_neg hA, if_pos hB, zero_sub, norm_neg]
      exact rep_block_f_bd χ R n hn
    · rw [if_neg hA, if_neg hB, sub_self, norm_zero]; split_ifs <;> linarith
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc (((Finset.Icc 1 R).filter (fun n : ℕ => p < (n : ℝ) ∧ (n : ℝ) ≤ q)).card : ℝ) * (Real.log (R : ℝ) + 1)
        ≤ 1 * (Real.log (R : ℝ) + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc0
      _ = _ := one_mul _

theorem rep_block_W_int {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (R : ℕ) (α β : ℝ → ℝ)
    (hα : Measurable α) (hβ : Measurable β) (a b : ℝ) :
    IntervalIntegrable (fun x => ‖rep_block_W χ R (α x) (β x)‖ ^ 2) volume a b := by
  have hmeas : Measurable (fun x => rep_block_W χ R (α x) (β x)) := by
    unfold rep_block_W
    exact Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt hα measurable_const).inter
        (measurableSet_le measurable_const hβ)) measurable_const measurable_const
  refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 R,
      ‖(χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0)‖) ^ 2)).mono_fun'
    (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold rep_block_W
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
  split_ifs <;> simp only [norm_zero, le_refl, norm_nonneg]

theorem rep_block_T_eq {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (R b : ℕ) (x h : ℝ) :
    (∑ n ∈ Finset.Icc 1 R, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
      (if b < n then (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) -
        if χ = 1 then 1 else 0) else 0) else 0) = rep_block_W χ R (max x (b : ℝ)) (x + h) := by
  unfold rep_block_W
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc : b < n ↔ (b : ℝ) < (n : ℝ) := Nat.cast_lt.symm
  by_cases h1 : b < n <;> by_cases h2 : x < (n : ℝ) <;> by_cases h3 : (n : ℝ) ≤ x + h
  all_goals simp [max_lt_iff, Nat.cast_lt, h1, h2, h3]

theorem rep_block_S_eq {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (b b' : ℕ) (hb : 1 ≤ b) (θ : ℝ) :
    (∑ n ∈ Finset.Ioc b b', (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0)) * e ((n : ℝ) * θ)) =
    ∑ n ∈ Finset.Icc 1 b', (if b < n then (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0)) else 0) * e ((n : ℝ) * θ) := by
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
  omega

/-- The Selberg mean square bound on subintervals of [X/8, 2X], for a fixed constant C_U. -/
def rep_block_ScaleProp (C_U : ℝ) : Prop :=
  ∀ (X M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h L a b : ℝ),
    1000 ≤ X → M ≤ X → 1 ≤ h → h ≤ (X : ℝ) / 100 → 0 ≤ L → L ≤ h →
    (X : ℝ) / 8 ≤ a → a ≤ b → b ≤ 2 * (X : ℝ) →
    ∫ z in a..b, ‖rep_block_W χ (4 * X) z (z + L)‖ ^ 2 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2

theorem rep_block_scale : ∃ C_U : ℝ, 0 < C_U ∧ rep_block_ScaleProp C_U := by
  obtain ⟨C_U, hC, hU⟩ := rep_block_selberg_unw LFunction_eq_zero_re
  refine ⟨C_U, hC, ?_⟩
  intro X M _ χ h L a b hX hMX hh1 hhX hL0 hLh ha hab hb
  have hfull : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖rep_block_W χ (4 * X) z (z + L)‖ ^ 2 ≤
      C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
    hU X M χ h L hX hMX hh1 hhX hL0 hLh
  refine le_trans (intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun z => by simp only [Pi.zero_apply]; positivity)
    (rep_block_W_int χ (4 * X) (fun z => z) (fun z => z + L) measurable_id
      (measurable_id.add measurable_const) _ _)) hfull

theorem rep_block_avg (G : ℝ → ℝ) (v : ℕ → ℝ) (B N : ℕ)
    (hG : IntervalIntegrable G volume (B : ℝ) ((B : ℝ) + N))
    (hpt : ∀ b ∈ Finset.Ico B (B + N), ∀ z ∈ Set.Ioo (b : ℝ) ((b : ℝ) + 1), v b ≤ G z) :
    ∑ b ∈ Finset.Ico B (B + N), v b ≤ ∫ z in (B : ℝ)..((B : ℝ) + N), G z := by
  rw [Finset.sum_Ico_eq_sum_range, show B + N - B = N by omega]
  have hsub : ∀ k < N, IntervalIntegrable G volume ((fun k : ℕ => (B : ℝ) + k) k)
      ((fun k : ℕ => (B : ℝ) + k) (k + 1)) := by
    intro k hk
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine hG.mono_set ?_
    rw [Set.uIcc_of_le (by push_cast; linarith), Set.uIcc_of_le (by have := Nat.cast_nonneg (α := ℝ) N; linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals hsub
  simp only [Nat.cast_zero, add_zero] at hadj
  rw [← hadj]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hlt : (B : ℝ) + k ≤ (B : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc v (B + k) = ∫ _z in ((B : ℝ) + k)..((B : ℝ) + ((k + 1 : ℕ) : ℝ)), v (B + k) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    _ ≤ ∫ z in ((B : ℝ) + k)..((B : ℝ) + ((k + 1 : ℕ) : ℝ)), G z :=
        intervalIntegral.integral_mono_on_of_le_Ioo hlt intervalIntegrable_const (hsub k hkN)
          fun z hz => hpt (B + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) z
            ⟨by push_cast; exact hz.1, by push_cast at hz ⊢; linarith [hz.2]⟩

theorem rep_block_sq_aux (a x c : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hc : 0 ≤ c) (h : a ≤ x + c) :
    a ^ 2 ≤ 2 * x ^ 2 + 2 * c ^ 2 := by
  nlinarith [sq_nonneg (x - c)]

theorem rep_block_interior (C_U : ℝ) (hC : 0 < C_U) (hS : rep_block_ScaleProp C_U)
    (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h : ℝ) (B B' : ℕ)
    (hh1 : 1 ≤ h) (hhB : 100 * h ≤ (B : ℝ)) (hB : 1000 ≤ B) (hMB : M ≤ B) (hBB' : B ≤ B') :
    ∫ x in (B : ℝ)..(2 * (B' : ℝ)), ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2 ≤
      32 * C_U * h * (B' : ℝ) * (Real.log (B' : ℝ)) ^ 2 := by
  have hB'R : (1000 : ℝ) ≤ B' := by exact_mod_cast hB.trans hBB'
  have hBR : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have hBB'R : (B : ℝ) ≤ B' := by exact_mod_cast hBB'
  have hMBR : (M : ℝ) ≤ B := by exact_mod_cast hMB
  set Λ := Real.log (4 * (B' : ℝ)) with hΛ
  have hΛnn : 0 ≤ Λ := Real.log_nonneg (by linarith)
  have hint : ∀ a c : ℝ, IntervalIntegrable (fun x => ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2) volume a c :=
    fun a c => rep_block_W_int χ (8 * B') (fun x => x) (fun x => x + h) measurable_id
      (measurable_id.add measurable_const) a c
  have claim : ∀ k : ℕ, ((B * 2 ^ k : ℕ) : ℝ) ≤ 4 * B' →
      ∫ x in (B : ℝ)..((B * 2 ^ k : ℕ) : ℝ), ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2 ≤
        2 * C_U * h * ((B * 2 ^ k : ℕ) : ℝ) * Λ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, intervalIntegral.integral_same]
      positivity
    | succ k ih =>
      intro hk
      have hcast : ((B * 2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((B * 2 ^ k : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hk ⊢
      set Xk : ℕ := B * 2 ^ k with hXk
      have hXkB : (B : ℝ) ≤ Xk := by
        rw [hXk]; push_cast
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have hXk1000 : 1000 ≤ Xk := by exact_mod_cast (show (1000 : ℝ) ≤ Xk by linarith)
      have hMXk : M ≤ Xk := by exact_mod_cast (show (M : ℝ) ≤ Xk by linarith)
      have ih' := ih (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint (B : ℝ) (Xk : ℝ)) (hint _ _)]
      have hpiece : ∫ x in (Xk : ℝ)..(2 * (Xk : ℝ)), ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2 ≤
          C_U * h * Xk * Λ ^ 2 := by
        have heq : ∫ x in (Xk : ℝ)..(2 * (Xk : ℝ)), ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2 =
            ∫ x in (Xk : ℝ)..(2 * (Xk : ℝ)), ‖rep_block_W χ (4 * Xk) x (x + h)‖ ^ 2 := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          simp only
          rw [rep_block_W_R χ (8 * B') (4 * Xk) x (x + h) (by push_cast; linarith [hx.2])
            (by push_cast; linarith [hx.2])]
        rw [heq]
        refine (hS Xk M χ h h Xk (2 * Xk) hXk1000 hMXk hh1 (by linarith) (by linarith) le_rfl
          (by linarith) (by linarith) le_rfl).trans ?_
        have hlog : Real.log Xk ≤ Λ := Real.log_le_log (by linarith) (by linarith)
        have hlog0 : 0 ≤ Real.log Xk := Real.log_nonneg (by linarith)
        have h2 := pow_le_pow_left₀ hlog0 hlog 2
        have h3 : 0 ≤ C_U * h * Xk := by positivity
        nlinarith
      have hnn : 0 ≤ C_U * h * Xk * Λ ^ 2 := by positivity
      linarith
  have hex : ∃ k : ℕ, 2 * B' ≤ B * 2 ^ k := by
    refine ⟨B', ?_⟩
    have h1 : B' < 2 ^ B' := Nat.lt_two_pow_self
    have h2 : 2 ≤ B := by omega
    nlinarith
  have hK := Nat.find_spec hex
  have hK0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hK
    simp at hK
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hK0
  have hjmin := Nat.find_min hex (show j < Nat.find hex by omega)
  rw [hj] at hK
  have hup : B * 2 ^ (j + 1) < 4 * B' := by
    rw [pow_succ]; push_neg at hjmin; nlinarith
  have hupR : ((B * 2 ^ (j + 1) : ℕ) : ℝ) ≤ 4 * B' := by exact_mod_cast hup.le
  have hloR : 2 * (B' : ℝ) ≤ ((B * 2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hK
  have hc := claim (j + 1) hupR
  have hmono := intervalIntegral.integral_mono_interval (le_refl (B : ℝ)) (by linarith : (B : ℝ) ≤ 2 * B') hloR
    (Filter.Eventually.of_forall fun z => by simp only [Pi.zero_apply]; positivity) (hint (B : ℝ) ((B * 2 ^ (j + 1) : ℕ) : ℝ))
  have hΛle : Λ ≤ 2 * Real.log (B' : ℝ) := by
    rw [hΛ, ← Real.log_rpow (by linarith)]
    refine Real.log_le_log (by linarith) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hΛsq : Λ ^ 2 ≤ 4 * (Real.log (B' : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ hΛnn hΛle 2
    nlinarith
  have hp : 0 ≤ 2 * C_U * h := by positivity
  calc ∫ x in (B : ℝ)..(2 * (B' : ℝ)), ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2
      ≤ 2 * C_U * h * ((B * 2 ^ (j + 1) : ℕ) : ℝ) * Λ ^ 2 := hmono.trans hc
    _ ≤ 2 * C_U * h * (4 * B') * (4 * (Real.log (B' : ℝ)) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hupR hp) hΛsq (sq_nonneg _)
        positivity
    _ = 32 * C_U * h * (B' : ℝ) * (Real.log (B' : ℝ)) ^ 2 := by ring

theorem rep_block_left (C_U : ℝ) (hC : 0 < C_U) (hS : rep_block_ScaleProp C_U)
    (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h : ℝ) (B N : ℕ)
    (hh1 : 1 ≤ h) (hhB : 100 * h ≤ (B : ℝ)) (hB : 1000 ≤ B) (hMB : M ≤ B) (hBN : B ≤ 9 * N)
    (hNB : N ≤ B) (u : ℝ) (hu0 : 0 ≤ u) (huh : u ≤ h) :
    ∑ b ∈ Finset.Ico B (B + N), ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2 ≤
      (N : ℝ) * (18 * C_U * h * (Real.log (B : ℝ)) ^ 2 +
        2 * (Real.log ((4 * B : ℕ) : ℝ) + 1) ^ 2) := by
  set c := Real.log ((4 * B : ℕ) : ℝ) + 1 with hc
  have hBR : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have hBNR : (B : ℝ) ≤ 9 * N := by exact_mod_cast hBN
  have hNBR : (N : ℝ) ≤ B := by exact_mod_cast hNB
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ ((4 * B : ℕ) : ℝ) := by push_cast; linarith
    linarith [Real.log_nonneg this]
  have hint : IntervalIntegrable (fun z => 2 * ‖rep_block_W χ (4 * B) z (z + u)‖ ^ 2 + 2 * c ^ 2)
      volume (B : ℝ) ((B : ℝ) + N) :=
    ((rep_block_W_int χ (4 * B) (fun z => z) (fun z => z + u) measurable_id
      (measurable_id.add measurable_const) _ _).const_mul 2).add intervalIntegrable_const
  have havg := rep_block_avg (fun z => 2 * ‖rep_block_W χ (4 * B) z (z + u)‖ ^ 2 + 2 * c ^ 2)
    (fun b => ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2) B N hint (by
      intro b _ z hz
      have hj := rep_block_W_jump χ (4 * B) b (b + u) z (z + u) (b + u) (z + u)
        (by linarith [hz.2]) (by
          intro n hn
          rcases Nat.lt_or_ge b n with hbn | hbn
          · have h1 : (b : ℝ) + 1 ≤ n := by exact_mod_cast hbn
            by_cases h2 : (n : ℝ) ≤ b + u
            · exact absurd ⟨fun _ => ⟨by linarith [hz.2], by linarith [hz.1]⟩,
                fun _ => ⟨by linarith, h2⟩⟩ hn
            · by_cases h3 : (n : ℝ) ≤ z + u
              · exact ⟨not_le.mp h2, h3⟩
              · exact absurd ⟨fun h => absurd h.2 h2, fun h => absurd h.2 h3⟩ hn
          · have h1 : (n : ℝ) ≤ b := by exact_mod_cast hbn
            exact absurd ⟨fun h => absurd h.1 (not_lt.mpr h1),
              fun h => absurd h.1 (not_lt.mpr (by linarith [hz.1]))⟩ hn)
      have htri := norm_sub_norm_le (rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u))
        (rep_block_W χ (4 * B) z (z + u))
      exact rep_block_sq_aux _ _ _ (norm_nonneg _) (norm_nonneg _) hc0 (by linarith))
  rw [intervalIntegral.integral_add
      ((rep_block_W_int χ (4 * B) (fun z => z) (fun z => z + u) measurable_id
        (measurable_id.add measurable_const) _ _).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at havg
  have hsel := hS B M χ h u (B : ℝ) ((B : ℝ) + N) hB hMB hh1 (by linarith) hu0 huh (by linarith)
    (by linarith) (by linarith)
  have hL : 0 ≤ C_U * h * (Real.log (B : ℝ)) ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hBNR hL
  nlinarith

theorem rep_block_right (C_U : ℝ) (hC : 0 < C_U) (hS : rep_block_ScaleProp C_U)
    (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h : ℝ) (B N : ℕ)
    (hh1 : 1 ≤ h) (hhB : 100 * h ≤ (B : ℝ)) (hB : 1000 ≤ B) (hMB : M ≤ B) (hBN : B ≤ 9 * N)
    (hNB : N ≤ B) (u : ℝ) (hu0 : 0 ≤ u) (huh : u ≤ h) :
    ∑ b ∈ Finset.Ico B (B + N), ‖rep_block_W χ (4 * B) ((b : ℝ) - u) (b : ℝ)‖ ^ 2 ≤
      (N : ℝ) * (18 * C_U * h * (Real.log (B : ℝ)) ^ 2 +
        2 * (Real.log ((4 * B : ℕ) : ℝ) + 1) ^ 2) := by
  set c := Real.log ((4 * B : ℕ) : ℝ) + 1 with hc
  have hBR : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have hBNR : (B : ℝ) ≤ 9 * N := by exact_mod_cast hBN
  have hNBR : (N : ℝ) ≤ B := by exact_mod_cast hNB
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ ((4 * B : ℕ) : ℝ) := by push_cast; linarith
    linarith [Real.log_nonneg this]
  have hint0 : IntervalIntegrable (fun w => ‖rep_block_W χ (4 * B) (w - u) w‖ ^ 2)
      volume (B : ℝ) ((B : ℝ) + N) :=
    rep_block_W_int χ (4 * B) (fun w => w - u) (fun w => w) (measurable_id.sub measurable_const)
      measurable_id _ _
  have hint : IntervalIntegrable (fun w => 2 * ‖rep_block_W χ (4 * B) (w - u) w‖ ^ 2 + 2 * c ^ 2)
      volume (B : ℝ) ((B : ℝ) + N) :=
    (hint0.const_mul 2).add intervalIntegrable_const
  have havg := rep_block_avg (fun w => 2 * ‖rep_block_W χ (4 * B) (w - u) w‖ ^ 2 + 2 * c ^ 2)
    (fun b => ‖rep_block_W χ (4 * B) ((b : ℝ) - u) (b : ℝ)‖ ^ 2) B N hint (by
      intro b _ z hz
      have hj := rep_block_W_jump χ (4 * B) (b - u) b (z - u) z (b - u) (z - u)
        (by linarith [hz.2]) (by
          intro n hn
          rcases Nat.lt_or_ge b n with hbn | hbn
          · have h1 : (b : ℝ) + 1 ≤ n := by exact_mod_cast hbn
            exact absurd ⟨fun h => absurd h.2 (not_le.mpr (by linarith)),
              fun h => absurd h.2 (not_le.mpr (by linarith [hz.2]))⟩ hn
          · have h1 : (n : ℝ) ≤ b := by exact_mod_cast hbn
            by_cases h2 : (b : ℝ) - u < n
            · by_cases h3 : z - u < (n : ℝ)
              · exact absurd ⟨fun _ => ⟨h3, by linarith [hz.1]⟩, fun _ => ⟨h2, h1⟩⟩ hn
              · exact ⟨h2, not_lt.mp h3⟩
            · exact absurd ⟨fun h => absurd h.1 h2,
                fun h => absurd h.1 (fun h4 => h2 (by linarith [hz.1]))⟩ hn)
      have htri := norm_sub_norm_le (rep_block_W χ (4 * B) ((b : ℝ) - u) (b : ℝ))
        (rep_block_W χ (4 * B) (z - u) z)
      exact rep_block_sq_aux _ _ _ (norm_nonneg _) (norm_nonneg _) hc0 (by linarith))
  rw [intervalIntegral.integral_add (hint0.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at havg
  have hsubst : ∫ w in (B : ℝ)..((B : ℝ) + N), ‖rep_block_W χ (4 * B) (w - u) w‖ ^ 2 =
      ∫ z in ((B : ℝ) - u)..((B : ℝ) + N - u), ‖rep_block_W χ (4 * B) z (z + u)‖ ^ 2 := by
    rw [← intervalIntegral.integral_comp_sub_right
      (fun z => ‖rep_block_W χ (4 * B) z (z + u)‖ ^ 2) u]
    simp only [sub_add_cancel]
  rw [hsubst] at havg
  have hsel := hS B M χ h u ((B : ℝ) - u) ((B : ℝ) + N - u) hB hMB hh1 (by linarith) hu0 huh
    (by linarith) (by linarith) (by linarith)
  have hL : 0 ≤ C_U * h * (Real.log (B : ℝ)) ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hBNR hL
  nlinarith

theorem rep_block_pair (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h : ℝ) (B N B' N' : ℕ)
    (hh1 : 1 ≤ h) (hhB : 100 * h ≤ (B : ℝ)) (hB : 1000 ≤ B) (hNB : N ≤ B)
    (hBB' : (B : ℝ) + (N : ℝ) + h ≤ (B' : ℝ)) (hN'B' : N' ≤ B')
    (b b' : ℕ) (hb : b ∈ Finset.Ico B (B + N)) (hb' : b' ∈ Finset.Ico B' (B' + N')) :
    ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Ioc b b', (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0)) * e ((n : ℝ) * θ)‖ ^ 2 ≤
      (Real.pi / (2 * h)) ^ 2 *
        ((∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2) +
        (∫ x in (B : ℝ)..(2 * (B' : ℝ)), ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2) +
        (∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B') ((b' : ℝ) - u) (b' : ℝ)‖ ^ 2)) := by
  have hbI := Finset.mem_Ico.mp hb
  have hb'I := Finset.mem_Ico.mp hb'
  have hbR1 : (B : ℝ) ≤ b := by exact_mod_cast hbI.1
  have hbR2 : (b : ℝ) + 1 ≤ B + N := by exact_mod_cast hbI.2
  have hb'R1 : (B' : ℝ) ≤ b' := by exact_mod_cast hb'I.1
  have hb'R2 : (b' : ℝ) + 1 ≤ B' + N' := by exact_mod_cast hb'I.2
  have hBR : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have hNBR : (N : ℝ) ≤ B := by exact_mod_cast hNB
  have hN'B'R : (N' : ℝ) ≤ B' := by exact_mod_cast hN'B'
  have hh0 : 0 < h := by linarith
  have hb'1 : 1 ≤ b' := by exact_mod_cast (show (1 : ℝ) ≤ b' by linarith)
  have hb1 : 1 ≤ b := by exact_mod_cast (show (1 : ℝ) ≤ b by linarith)
  have hg := SingleN2sMain.gallagher_L2_interval (X := b') hb'1
    (fun n => if b < n then (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) -
      if χ = 1 then 1 else 0) else 0) hh0 rfl
  dsimp only at hg
  simp only [rep_block_T_eq, ← rep_block_S_eq χ b b' hb1] at hg
  have hFi : ∀ a c : ℝ, IntervalIntegrable
      (fun x => ‖rep_block_W χ b' (max x (b : ℝ)) (x + h)‖ ^ 2) volume a c :=
    fun a c => rep_block_W_int χ b' (fun x => max x (b : ℝ)) (fun x => x + h)
      (measurable_id.max measurable_const) (measurable_id.add measurable_const) a c
  rw [← intervalIntegral.integral_add_adjacent_intervals (hFi (-h) ((b : ℝ) - h)) (hFi _ (b' : ℝ)),
    ← intervalIntegral.integral_add_adjacent_intervals (hFi ((b : ℝ) - h) (b : ℝ)) (hFi _ (b' : ℝ)),
    ← intervalIntegral.integral_add_adjacent_intervals (hFi (b : ℝ) ((b' : ℝ) - h))
      (hFi _ (b' : ℝ))] at hg
  have h1 : ∫ x in (-h)..((b : ℝ) - h), ‖rep_block_W χ b' (max x (b : ℝ)) (x + h)‖ ^ 2 = 0 := by
    have hc : Set.EqOn (fun x => ‖rep_block_W χ b' (max x (b : ℝ)) (x + h)‖ ^ 2) (fun _ => (0 : ℝ))
        (Set.uIcc (-h) ((b : ℝ) - h)) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [rep_block_W_empty χ b' _ _ (by rw [max_eq_right (by linarith [hx.2])]; linarith [hx.2])]
      simp
    rw [intervalIntegral.integral_congr hc]
    simp
  have h2 : ∫ x in ((b : ℝ) - h)..(b : ℝ), ‖rep_block_W χ b' (max x (b : ℝ)) (x + h)‖ ^ 2 =
      ∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2 := by
    have hc : Set.EqOn (fun x => ‖rep_block_W χ b' (max x (b : ℝ)) (x + h)‖ ^ 2)
        (fun x => ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + (x + (h - b)))‖ ^ 2)
        (Set.uIcc ((b : ℝ) - h) b) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [max_eq_right hx.2, show (b : ℝ) + (x + (h - b)) = x + h by ring,
        rep_block_W_R χ b' (4 * B) _ _ (by linarith [hx.2]) (by push_cast; linarith [hx.2])]
    rw [intervalIntegral.integral_congr hc]
    have := intervalIntegral.integral_comp_add_right
      (fun u => ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2) (h - b) (a := (b : ℝ) - h)
      (b := (b : ℝ))
    rw [this, show (b : ℝ) - h + (h - b) = 0 by ring, show (b : ℝ) + (h - b) = h by ring]
  have h3 : ∫ x in (b : ℝ)..((b' : ℝ) - h), ‖rep_block_W χ b' (max x (b : ℝ)) (x + h)‖ ^ 2 ≤
      ∫ x in (B : ℝ)..(2 * (B' : ℝ)), ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2 := by
    have hc : Set.EqOn (fun x => ‖rep_block_W χ b' (max x (b : ℝ)) (x + h)‖ ^ 2)
        (fun x => ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2)
        (Set.uIcc (b : ℝ) ((b' : ℝ) - h)) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [max_eq_left hx.1,
        rep_block_W_R χ b' (8 * B') _ _ (by linarith [hx.2]) (by push_cast; linarith [hx.2])]
    rw [intervalIntegral.integral_congr hc]
    exact intervalIntegral.integral_mono_interval hbR1 (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun z => by simp only [Pi.zero_apply]; positivity)
      (rep_block_W_int χ (8 * B') (fun x => x) (fun x => x + h) measurable_id
        (measurable_id.add measurable_const) _ _)
  have h4 : ∫ x in ((b' : ℝ) - h)..(b' : ℝ), ‖rep_block_W χ b' (max x (b : ℝ)) (x + h)‖ ^ 2 =
      ∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B') ((b' : ℝ) - u) (b' : ℝ)‖ ^ 2 := by
    have hc : Set.EqOn (fun x => ‖rep_block_W χ b' (max x (b : ℝ)) (x + h)‖ ^ 2)
        (fun x => ‖rep_block_W χ (4 * B') x (b' : ℝ)‖ ^ 2)
        (Set.uIcc ((b' : ℝ) - h) b') := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [max_eq_left (by linarith [hx.1]), rep_block_W_trunc χ b' x (x + h) (by linarith [hx.1]),
        rep_block_W_R χ b' (4 * B') _ _ le_rfl (by push_cast; linarith)]
    rw [intervalIntegral.integral_congr hc]
    have := intervalIntegral.integral_comp_sub_left
      (fun x => ‖rep_block_W χ (4 * B') x (b' : ℝ)‖ ^ 2) (b' : ℝ) (a := (0 : ℝ)) (b := h)
    simp only [sub_zero] at this
    rw [this]
  rw [h1, h2, h4, zero_add] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  linarith [h3]

end rep_block_sec

/-- Block mean square with averaged sharp end points (GRH).
For a Dirichlet character chi mod M with M <= B, the sum of (chi(n) Lambda(n) - [chi = 1]) e(n theta)
over b < n <= b', averaged over the integer cut points b in [B, B + N) and b' in [B', B' + N'),
has mean square over |theta| <= 1/(2h) at most C (B'/h + 1) (log B')^2.
Proof route (see PLAN.md): Gallagher (SingleN2sMain.gallagher_L2_interval with X := b') turns the
theta-integral into (pi/(2h))^2 times the x-integral over [-h, b'] of |T(x)|^2, T(x) the sum over
x < n <= x + h inside (b, b']. Windows inside (b, b'] are full windows of length h: bound them
with rep_block_selberg_unw on the dyadic scales B 2^k (at most 4 C h B' (log 2B')^2 in total).
The windows touching b (resp. b') are sums of length u <= h starting at b (ending at b'); average
over the cut point and compare the integer average with the integral (one jump of size <= log B'),
then use rep_block_selberg_unw with window length u at scale B (resp. B'): C h^2 (log B')^2. -/
theorem rep_block_L2 : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h : ℝ)
    (B N B' N' : ℕ), 1 ≤ h → 100 * h ≤ (B : ℝ) → 1000 ≤ B → M ≤ B → B ≤ 9 * N → N ≤ B →
    (B : ℝ) + (N : ℝ) + h ≤ (B' : ℝ) → B' ≤ 9 * N' → N' ≤ B' →
    (1 / ((N : ℝ) * (N' : ℝ))) * ∑ b ∈ Finset.Ico B (B + N), ∑ b' ∈ Finset.Ico B' (B' + N'),
      ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Ioc b b', (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0)) * e ((n : ℝ) * θ)‖ ^ 2 ≤
      C * ((B' : ℝ) / h + 1) * (Real.log (B' : ℝ)) ^ 2 := by
  obtain ⟨C_U, hC, hS⟩ := rep_block_scale
  refine ⟨4 * (36 * C_U + 36), by positivity, ?_⟩
  intro M _ χ h B N B' N' hh1 hhB hB hMB hBN hNB hBB' hB'N' hN'B'
  have hBR : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have hBNR : (B : ℝ) ≤ 9 * N := by exact_mod_cast hBN
  have hB'NR : (B' : ℝ) ≤ 9 * N' := by exact_mod_cast hB'N'
  have hN'B'R : (N' : ℝ) ≤ B' := by exact_mod_cast hN'B'
  have hNpos : (0 : ℝ) < N := by linarith
  have hB'R : (1000 : ℝ) ≤ B' := by linarith
  have hN'pos : (0 : ℝ) < N' := by linarith
  have hBB'n : B ≤ B' := by exact_mod_cast (show (B : ℝ) ≤ B' by linarith)
  have hBB'R : (B : ℝ) ≤ B' := by exact_mod_cast hBB'n
  have hh0 : 0 < h := by linarith
  have hMB' : M ≤ B' := hMB.trans hBB'n
  have hhB' : 100 * h ≤ (B' : ℝ) := by linarith
  have hB'n : 1000 ≤ B' := hB.trans hBB'n
  have hpair := fun b hb b' hb' => rep_block_pair M χ h B N B' N' hh1 hhB hB hNB hBB' hN'B' b b' hb hb'
  have hintL : ∀ b ∈ Finset.Ico B (B + N), IntervalIntegrable
      (fun u => ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2) MeasureTheory.volume 0 h :=
    fun b _ => rep_block_W_int χ (4 * B) (fun _ => (b : ℝ)) (fun u => (b : ℝ) + u) measurable_const
      (measurable_const.add measurable_id) _ _
  have hintR : ∀ b ∈ Finset.Ico B' (B' + N'), IntervalIntegrable
      (fun u => ‖rep_block_W χ (4 * B') ((b : ℝ) - u) (b : ℝ)‖ ^ 2) MeasureTheory.volume 0 h :=
    fun b _ => rep_block_W_int χ (4 * B') (fun u => (b : ℝ) - u) (fun _ => (b : ℝ))
      (measurable_const.sub measurable_id) measurable_const _ _
  set K := 18 * C_U * h * (Real.log (B : ℝ)) ^ 2 + 2 * (Real.log ((4 * B : ℕ) : ℝ) + 1) ^ 2 with hK
  set K' := 18 * C_U * h * (Real.log (B' : ℝ)) ^ 2 + 2 * (Real.log ((4 * B' : ℕ) : ℝ) + 1) ^ 2
    with hK'
  have hELsum : ∑ b ∈ Finset.Ico B (B + N),
      ∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2 ≤ h * (N * K) := by
    rw [← intervalIntegral_sum_finset (Finset.Ico B (B + N))
      (fun b u => ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2) 0 h hintL]
    calc ∫ u in (0 : ℝ)..h, ∑ b ∈ Finset.Ico B (B + N),
          ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2
        ≤ ∫ _u in (0 : ℝ)..h, (N : ℝ) * K :=
          intervalIntegral.integral_mono_on hh0.le
            (intervalIntegrable_sum_finset _ _ _ _ hintL) intervalIntegrable_const
            (fun u hu => rep_block_left C_U hC hS M χ h B N hh1 hhB hB hMB hBN hNB u hu.1 hu.2)
      _ = h * (N * K) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hERsum : ∑ b ∈ Finset.Ico B' (B' + N'),
      ∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B') ((b : ℝ) - u) (b : ℝ)‖ ^ 2 ≤ h * (N' * K') := by
    rw [← intervalIntegral_sum_finset (Finset.Ico B' (B' + N'))
      (fun b u => ‖rep_block_W χ (4 * B') ((b : ℝ) - u) (b : ℝ)‖ ^ 2) 0 h hintR]
    calc ∫ u in (0 : ℝ)..h, ∑ b ∈ Finset.Ico B' (B' + N'),
          ‖rep_block_W χ (4 * B') ((b : ℝ) - u) (b : ℝ)‖ ^ 2
        ≤ ∫ _u in (0 : ℝ)..h, (N' : ℝ) * K' :=
          intervalIntegral.integral_mono_on hh0.le
            (intervalIntegrable_sum_finset _ _ _ _ hintR) intervalIntegrable_const
            (fun u hu => rep_block_right C_U hC hS M χ h B' N' hh1 hhB' hB'n hMB' hB'N' hN'B'
              u hu.1 hu.2)
      _ = h * (N' * K') := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hJ := rep_block_interior C_U hC hS M χ h B B' hh1 hhB hB hMB hBB'n
  set Λ := Real.log (B' : ℝ) with hΛ
  set P := (Real.pi / (2 * h)) ^ 2 with hP
  set J := ∫ x in (B : ℝ)..(2 * (B' : ℝ)), ‖rep_block_W χ (8 * B') x (x + h)‖ ^ 2 with hJdef
  set SL := ∑ b ∈ Finset.Ico B (B + N),
    ∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2 with hSL
  set SR := ∑ b ∈ Finset.Ico B' (B' + N'),
    ∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B') ((b : ℝ) - u) (b : ℝ)‖ ^ 2 with hSR
  have hstep := Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun b' hb' => hpair b hb b' hb'
  have hsum : ∑ b ∈ Finset.Ico B (B + N), ∑ b' ∈ Finset.Ico B' (B' + N'),
      P * ((∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B) (b : ℝ) ((b : ℝ) + u)‖ ^ 2) + J +
        (∫ u in (0 : ℝ)..h, ‖rep_block_W χ (4 * B') ((b' : ℝ) - u) (b' : ℝ)‖ ^ 2)) =
      P * ((N' : ℝ) * SL + (N : ℝ) * N' * J + (N : ℝ) * SR) := by
    rw [hSL, hSR]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Ico, (add_tsub_cancel_left), nsmul_eq_mul]
    ring
  have hP0 : 0 ≤ P := sq_nonneg _
  have hNN : (0 : ℝ) < (N : ℝ) * N' := mul_pos hNpos hN'pos
  have hLHS := mul_le_mul_of_nonneg_left (hstep.trans_eq hsum) (le_of_lt (one_div_pos.mpr hNN))
  have hinner : (N' : ℝ) * SL + (N : ℝ) * N' * J + (N : ℝ) * SR ≤
      (N : ℝ) * N' * (h * K + J + h * K') := by
    have a1 := mul_le_mul_of_nonneg_left hELsum hN'pos.le
    have a2 := mul_le_mul_of_nonneg_left hERsum hNpos.le
    have a3 : (N' : ℝ) * (h * (N * K)) + (N : ℝ) * N' * J + (N : ℝ) * (h * (N' * K')) =
        (N : ℝ) * N' * (h * K + J + h * K') := by ring
    linarith
  have hmid : (1 / ((N : ℝ) * N')) * (P * ((N' : ℝ) * SL + (N : ℝ) * N' * J + (N : ℝ) * SR)) ≤
      P * (h * K + J + h * K') := by
    calc (1 / ((N : ℝ) * N')) * (P * ((N' : ℝ) * SL + (N : ℝ) * N' * J + (N : ℝ) * SR))
        ≤ (1 / ((N : ℝ) * N')) * (P * ((N : ℝ) * N' * (h * K + J + h * K'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner hP0)
            (le_of_lt (one_div_pos.mpr hNN))
      _ = P * (h * K + J + h * K') := by field_simp
  have hΛ1 : 1 ≤ Λ := by
    have h1 : Real.exp 1 ≤ (B' : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogB : Real.log (B : ℝ) ≤ Λ := Real.log_le_log (by linarith) hBB'R
  have hlogB0 : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by linarith)
  have hlog4' : Real.log ((4 * B' : ℕ) : ℝ) ≤ 2 * Λ := by
    have h1 : ((4 * B' : ℕ) : ℝ) ≤ (B' : ℝ) ^ 2 := by push_cast; nlinarith
    have h2 := Real.log_le_log (by push_cast; linarith) h1
    rw [Real.log_pow] at h2; rw [hΛ]; push_cast at h2 ⊢; linarith
  have hlog4 : Real.log ((4 * B : ℕ) : ℝ) ≤ 2 * Λ :=
    le_trans (Real.log_le_log (by push_cast; linarith) (by push_cast; linarith)) hlog4'
  have hlog40 : 0 ≤ Real.log ((4 * B : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  have hlog40' : 0 ≤ Real.log ((4 * B' : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  have hc2 : (Real.log ((4 * B : ℕ) : ℝ) + 1) ^ 2 ≤ 9 * Λ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by linarith only [hlog40]) (show Real.log ((4 * B : ℕ) : ℝ) + 1 ≤ 3 * Λ by
      linarith only [hlog4, hΛ1]) 2
    linarith only [h1]
  have hc2' : (Real.log ((4 * B' : ℕ) : ℝ) + 1) ^ 2 ≤ 9 * Λ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by linarith only [hlog40']) (show Real.log ((4 * B' : ℕ) : ℝ) + 1 ≤ 3 * Λ by
      linarith only [hlog4', hΛ1]) 2
    linarith only [h1]
  have hlogBsq : (Real.log (B : ℝ)) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hlogB0 hlogB 2
  have hΛsq0 : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  have e2 : h * Λ ^ 2 ≤ h ^ 2 * Λ ^ 2 :=
    mul_le_mul_of_nonneg_right (show h ≤ h ^ 2 by nlinarith only [hh1]) hΛsq0
  have hKle : h * K ≤ (18 * C_U + 18) * Λ ^ 2 * h ^ 2 := by
    have e1 : C_U * h * (Real.log (B : ℝ)) ^ 2 ≤ C_U * h * Λ ^ 2 :=
      mul_le_mul_of_nonneg_left hlogBsq (by positivity)
    have f1 := mul_le_mul_of_nonneg_left e1 hh0.le
    have f2 := mul_le_mul_of_nonneg_left hc2 hh0.le
    rw [hK]
    linear_combination 18 * f1 + 2 * f2 + 18 * e2
  have hK'le : h * K' ≤ (18 * C_U + 18) * Λ ^ 2 * h ^ 2 := by
    have f2 := mul_le_mul_of_nonneg_left hc2' hh0.le
    rw [hK']
    linear_combination 2 * f2 + 18 * e2
  have hsumle : h * K + J + h * K' ≤ (36 * C_U + 36) * Λ ^ 2 * (h ^ 2 + h * B') := by
    have t1 : 0 ≤ C_U * h * B' * Λ ^ 2 := by positivity
    have t2 : 0 ≤ h * B' * Λ ^ 2 := by positivity
    have t3 : (36 * C_U + 36) * Λ ^ 2 * (h ^ 2 + h * B') =
        (18 * C_U + 18) * Λ ^ 2 * h ^ 2 + (18 * C_U + 18) * Λ ^ 2 * h ^ 2 +
          36 * (C_U * h * B' * Λ ^ 2) + 36 * (h * B' * Λ ^ 2) := by ring
    linarith only [hKle, hK'le, hJ, t1, t2, t3]
  have hPeq : P * (h ^ 2 + h * B') = Real.pi ^ 2 / 4 * ((B' : ℝ) / h + 1) := by
    rw [hP]; field_simp; ring
  have hpi : Real.pi ^ 2 / 4 ≤ 4 := by
    have h1 := Real.pi_le_four
    have h2 := Real.pi_pos
    have h3 : Real.pi ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ h2.le h1 2
    linarith only [h3]
  have hA0 : 0 ≤ (36 * C_U + 36) * Λ ^ 2 := by positivity
  have hQ0 : 0 ≤ (B' : ℝ) / h + 1 := by positivity
  calc (1 / ((N : ℝ) * (N' : ℝ))) * ∑ b ∈ Finset.Ico B (B + N), ∑ b' ∈ Finset.Ico B' (B' + N'),
        ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
          ‖∑ n ∈ Finset.Ioc b b', (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            (if χ = 1 then (1 : ℂ) else 0)) * e ((n : ℝ) * θ)‖ ^ 2
      ≤ P * (h * K + J + h * K') := hLHS.trans hmid
    _ ≤ P * ((36 * C_U + 36) * Λ ^ 2 * (h ^ 2 + h * B')) := mul_le_mul_of_nonneg_left hsumle hP0
    _ = (36 * C_U + 36) * Λ ^ 2 * (Real.pi ^ 2 / 4 * ((B' : ℝ) / h + 1)) := by rw [← hPeq]; ring
    _ ≤ (36 * C_U + 36) * Λ ^ 2 * (4 * ((B' : ℝ) / h + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpi hQ0) hA0
    _ = 4 * (36 * C_U + 36) * ((B' : ℝ) / h + 1) * Λ ^ 2 := by ring

-- @@ rep_char

/-- Ramp weight: the fraction of the cut points b in [B, B + N) with b < n
(0 for n <= B, 1 for n > B + N - 1, linear in between). -/
def rampW (B N n : ℕ) : ℝ :=
  (((Finset.Ico B (B + N)).filter (fun b => b < n)).card : ℝ) / (N : ℝ)

theorem rep_char_ramp_sum (A X' : ℕ) (F : ℕ → ℂ) (hA : 0 < A) :
    ∑ n ∈ Finset.Icc 1 X', ((rampW A A n : ℝ) : ℂ) * F n =
      (1 / (A : ℂ)) * ∑ b ∈ Finset.Ico A (A + A), ∑ n ∈ Finset.Ioc b X', F n := by
  have hfil : ∀ b : ℕ, (Finset.Icc 1 X').filter (fun n => b < n) = Finset.Ioc b X' := by
    intro b; ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hU : ∀ b : ℕ, ∑ n ∈ Finset.Ioc b X', F n =
      ∑ n ∈ Finset.Icc 1 X', (if b < n then F n else 0) := by
    intro b; rw [← Finset.sum_filter, hfil]
  simp_rw [hU]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  unfold rampW
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs <;> simp [one_div, mul_comm]

theorem rep_char_jensen {ι : Type*} (s : Finset ι) (A : ℕ) (hs : s.card = A) (hA : 0 < A)
    (g : ι → ℂ) :
    ‖(1 / (A : ℂ)) * ∑ b ∈ s, g b‖ ^ 2 ≤ (1 / (A : ℝ)) * ∑ b ∈ s, ‖g b‖ ^ 2 := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  rw [norm_mul, mul_pow]
  have h1 : ‖(1 / (A : ℂ))‖ = 1 / (A : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1]
  have h2 : ‖∑ b ∈ s, g b‖ ^ 2 ≤ (A : ℝ) * ∑ b ∈ s, ‖g b‖ ^ 2 := by
    calc ‖∑ b ∈ s, g b‖ ^ 2 ≤ (∑ b ∈ s, ‖g b‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (s.card : ℝ) * ∑ b ∈ s, ‖g b‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (A : ℝ) * ∑ b ∈ s, ‖g b‖ ^ 2 := by rw [hs]
  calc (1 / (A : ℝ)) ^ 2 * ‖∑ b ∈ s, g b‖ ^ 2 ≤ (1 / (A : ℝ)) ^ 2 * ((A : ℝ) * ∑ b ∈ s, ‖g b‖ ^ 2) := by
        gcongr
    _ = (1 / (A : ℝ)) * ∑ b ∈ s, ‖g b‖ ^ 2 := by field_simp

theorem rep_char_sq_split (a : ℂ) (K : ℕ) (s : ℕ → ℂ) :
    ‖a + ∑ k ∈ Finset.range K, s k‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * (K : ℝ) * ∑ k ∈ Finset.range K, ‖s k‖ ^ 2 := by
  have h1 : ‖a + ∑ k ∈ Finset.range K, s k‖ ≤ ‖a‖ + ‖∑ k ∈ Finset.range K, s k‖ := norm_add_le _ _
  have h2 : ‖∑ k ∈ Finset.range K, s k‖ ^ 2 ≤ (K : ℝ) * ∑ k ∈ Finset.range K, ‖s k‖ ^ 2 := by
    calc ‖∑ k ∈ Finset.range K, s k‖ ^ 2 ≤ (∑ k ∈ Finset.range K, ‖s k‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((Finset.range K).card : ℝ) * ∑ k ∈ Finset.range K, ‖s k‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (K : ℝ) * ∑ k ∈ Finset.range K, ‖s k‖ ^ 2 := by rw [Finset.card_range]
  have h0 : 0 ≤ ‖a + ∑ k ∈ Finset.range K, s k‖ := norm_nonneg _
  have h3 : 0 ≤ ‖∑ k ∈ Finset.range K, s k‖ := norm_nonneg _
  have h4 : 0 ≤ ‖a‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖∑ k ∈ Finset.range K, s k‖)]

theorem rep_char_cont (s : Finset ℕ) (G : ℕ → ℂ) :
    Continuous (fun θ : ℝ => ‖∑ n ∈ s, G n * e ((n : ℝ) * θ)‖ ^ 2) := by
  refine (Continuous.norm ?_).pow 2
  exact continuous_sum_finset _ _ (fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))

theorem rep_char_intble (s : Finset ℕ) (G : ℕ → ℂ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => ‖∑ n ∈ s, G n * e ((n : ℝ) * θ)‖ ^ 2) MeasureTheory.volume a b :=
  (rep_char_cont s G).intervalIntegrable a b

theorem rep_char_widen (s : Finset ℕ) (G : ℕ → ℂ) (h hk : ℝ) (hk0 : 0 < hk) (hkh : hk ≤ h) :
    ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)), ‖∑ n ∈ s, G n * e ((n : ℝ) * θ)‖ ^ 2 ≤
      ∫ θ in (-(1 / (2 * hk)))..(1 / (2 * hk)), ‖∑ n ∈ s, G n * e ((n : ℝ) * θ)‖ ^ 2 := by
  have hh0 : 0 < h := lt_of_lt_of_le hk0 hkh
  have h1 : 1 / (2 * h) ≤ 1 / (2 * hk) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  have h2 : 0 ≤ 1 / (2 * h) := by positivity
  apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) h1
  · exact Filter.Eventually.of_forall (fun θ => by positivity)
  · exact rep_char_intble s G _ _

theorem rep_char_mid (A A' X' : ℕ) (F : ℕ → ℂ) (h hk Bd : ℝ) (hA : 0 < A) (hA' : A' = 4 * A)
    (hX' : 8 * A ≤ X') (hk0 : 0 < hk) (hkh : hk ≤ h)
    (hyp : (1 / ((A : ℝ) * (A' : ℝ))) * ∑ b ∈ Finset.Ico A (A + A), ∑ b' ∈ Finset.Ico A' (A' + A'),
      ∫ θ in (-(1 / (2 * hk)))..(1 / (2 * hk)),
        ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 ≤ Bd) :
    ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
      ‖∑ n ∈ Finset.Icc 1 X', (((rampW A A n : ℝ) : ℂ) - ((rampW A' A' n : ℝ) : ℂ)) * F n *
        e ((n : ℝ) * θ)‖ ^ 2 ≤ Bd := by
  have hA'0 : 0 < A' := by omega
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hA'r : (0 : ℝ) < A' := by exact_mod_cast hA'0
  have hh0 : 0 < h := lt_of_lt_of_le hk0 hkh
  -- pointwise identity
  have hid : ∀ θ : ℝ, ∑ n ∈ Finset.Icc 1 X', (((rampW A A n : ℝ) : ℂ) - ((rampW A' A' n : ℝ) : ℂ)) * F n *
        e ((n : ℝ) * θ) = (1 / (A : ℂ)) * ∑ b ∈ Finset.Ico A (A + A),
          ((1 / (A' : ℂ)) * ∑ b' ∈ Finset.Ico A' (A' + A'),
            ∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)) := by
    intro θ
    have e1 : ∑ n ∈ Finset.Icc 1 X', (((rampW A A n : ℝ) : ℂ) - ((rampW A' A' n : ℝ) : ℂ)) * F n *
        e ((n : ℝ) * θ) = ∑ n ∈ Finset.Icc 1 X', ((rampW A A n : ℝ) : ℂ) * (F n * e ((n : ℝ) * θ)) -
          ∑ n ∈ Finset.Icc 1 X', ((rampW A' A' n : ℝ) : ℂ) * (F n * e ((n : ℝ) * θ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => by ring)
    rw [e1, rep_char_ramp_sum A X' _ hA, rep_char_ramp_sum A' X' _ hA'0]
    have hcons : ∀ b ∈ Finset.Ico A (A + A), ∀ b' ∈ Finset.Ico A' (A' + A'),
        ∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ) =
          ∑ n ∈ Finset.Ioc b X', F n * e ((n : ℝ) * θ) - ∑ n ∈ Finset.Ioc b' X', F n * e ((n : ℝ) * θ) := by
      intro b hb b' hb'
      rw [Finset.mem_Ico] at hb hb'
      rw [eq_sub_iff_add_eq]
      exact Finset.sum_Ioc_consecutive _ (by omega) (by omega)
    have hcard' : ((Finset.Ico A' (A' + A')).card : ℂ) = (A' : ℂ) := by
      rw [Nat.card_Ico]; congr 1; omega
    have hinner : ∀ b ∈ Finset.Ico A (A + A), (1 / (A' : ℂ)) * ∑ b' ∈ Finset.Ico A' (A' + A'),
        ∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ) =
          ∑ n ∈ Finset.Ioc b X', F n * e ((n : ℝ) * θ) - (1 / (A' : ℂ)) * ∑ b' ∈ Finset.Ico A' (A' + A'),
            ∑ n ∈ Finset.Ioc b' X', F n * e ((n : ℝ) * θ) := by
      intro b hb
      rw [Finset.sum_congr rfl (hcons b hb), Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard']
      have : (A' : ℂ) ≠ 0 := by exact_mod_cast hA'0.ne'
      rw [mul_sub, ← mul_assoc, one_div_mul_cancel this, one_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const]
    have hcard : ((Finset.Ico A (A + A)).card : ℂ) = (A : ℂ) := by
      rw [Nat.card_Ico]; congr 1; omega
    rw [nsmul_eq_mul, hcard]
    have : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    rw [mul_sub _ _ ((A : ℂ) * _), ← mul_assoc (1 / (A : ℂ)), one_div_mul_cancel this, one_mul]
  -- pointwise bound
  have hpt : ∀ θ : ℝ, ‖∑ n ∈ Finset.Icc 1 X', (((rampW A A n : ℝ) : ℂ) - ((rampW A' A' n : ℝ) : ℂ)) * F n *
        e ((n : ℝ) * θ)‖ ^ 2 ≤ (1 / ((A : ℝ) * (A' : ℝ))) * ∑ b ∈ Finset.Ico A (A + A),
          ∑ b' ∈ Finset.Ico A' (A' + A'), ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 := by
    intro θ
    rw [hid θ]
    have hcA : (Finset.Ico A (A + A)).card = A := by rw [Nat.card_Ico]; omega
    have hcA' : (Finset.Ico A' (A' + A')).card = A' := by rw [Nat.card_Ico]; omega
    refine (rep_char_jensen _ A hcA hA _).trans ?_
    have hj : ∀ b ∈ Finset.Ico A (A + A), ‖(1 / (A' : ℂ)) * ∑ b' ∈ Finset.Ico A' (A' + A'),
        ∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 ≤ (1 / (A' : ℝ)) *
          ∑ b' ∈ Finset.Ico A' (A' + A'), ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 :=
      fun b _ => rep_char_jensen _ A' hcA' hA'0 _
    calc (1 / (A : ℝ)) * ∑ b ∈ Finset.Ico A (A + A), ‖(1 / (A' : ℂ)) * ∑ b' ∈ Finset.Ico A' (A' + A'),
        ∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2
        ≤ (1 / (A : ℝ)) * ∑ b ∈ Finset.Ico A (A + A), ((1 / (A' : ℝ)) *
          ∑ b' ∈ Finset.Ico A' (A' + A'), ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2) := by
          gcongr with b hb; exact hj b hb
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div]
  -- integrate
  have hint : ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)), (1 / ((A : ℝ) * (A' : ℝ))) * ∑ b ∈ Finset.Ico A (A + A),
          ∑ b' ∈ Finset.Ico A' (A' + A'), ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 =
      (1 / ((A : ℝ) * (A' : ℝ))) * ∑ b ∈ Finset.Ico A (A + A), ∑ b' ∈ Finset.Ico A' (A' + A'),
        ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)), ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [intervalIntegral.integral_finsetSum]
      intro b' _; exact rep_char_intble _ _ _ _
    · intro b _
      exact (continuous_finsetSum _ (fun b' _ => rep_char_cont _ _)).intervalIntegrable _ _
  have h2h : -(1 / (2 * h)) ≤ 1 / (2 * h) := by
    have : 0 ≤ 1 / (2 * h) := by positivity
    linarith
  have hcS : Continuous (fun θ : ℝ => ∑ b ∈ Finset.Ico A (A + A),
          ∑ b' ∈ Finset.Ico A' (A' + A'), ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2) :=
    continuous_finsetSum _ (fun b _ => continuous_finsetSum _ (fun b' _ => rep_char_cont _ _))
  have hcontR : Continuous (fun θ : ℝ => (1 / ((A : ℝ) * (A' : ℝ))) * ∑ b ∈ Finset.Ico A (A + A),
          ∑ b' ∈ Finset.Ico A' (A' + A'), ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2) :=
    continuous_const.mul hcS
  have hmono := intervalIntegral.integral_mono_on h2h (rep_char_intble _ _ _ _)
    (hcontR.intervalIntegrable _ _) (fun θ _ => hpt θ)
  refine (hmono.trans (le_of_eq hint)).trans (le_trans ?_ hyp)
  have hc : 0 ≤ 1 / ((A : ℝ) * (A' : ℝ)) := by positivity
  gcongr with b hb b' hb'
  exact rep_char_widen _ _ h hk hk0 hkh

theorem rep_char_top_one (A X' : ℕ) (F : ℕ → ℂ) (h : ℝ) (hA : 0 < A) (hh : 0 < h) :
    ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
      ‖∑ n ∈ Finset.Icc 1 X', ((rampW A A n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2 ≤
    (1 / (A : ℝ)) * ∑ b ∈ Finset.Ico A (A + A), ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
      ‖∑ n ∈ Finset.Ioc b X', F n * e ((n : ℝ) * θ)‖ ^ 2 := by
  have hcA : (Finset.Ico A (A + A)).card = A := by rw [Nat.card_Ico]; omega
  have hpt : ∀ θ : ℝ, ‖∑ n ∈ Finset.Icc 1 X', ((rampW A A n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2 ≤
      (1 / (A : ℝ)) * ∑ b ∈ Finset.Ico A (A + A), ‖∑ n ∈ Finset.Ioc b X', F n * e ((n : ℝ) * θ)‖ ^ 2 := by
    intro θ
    simp_rw [mul_assoc]
    rw [rep_char_ramp_sum A X' _ hA]
    exact rep_char_jensen _ A hcA hA _
  have hcS : Continuous (fun θ : ℝ => ∑ b ∈ Finset.Ico A (A + A),
      ‖∑ n ∈ Finset.Ioc b X', F n * e ((n : ℝ) * θ)‖ ^ 2) :=
    continuous_finsetSum _ (fun b _ => rep_char_cont _ _)
  have hcontR : Continuous (fun θ : ℝ => (1 / (A : ℝ)) * ∑ b ∈ Finset.Ico A (A + A),
      ‖∑ n ∈ Finset.Ioc b X', F n * e ((n : ℝ) * θ)‖ ^ 2) := continuous_const.mul hcS
  have h2h : -(1 / (2 * h)) ≤ 1 / (2 * h) := by
    have : 0 ≤ 1 / (2 * h) := by positivity
    linarith
  have hlhs : Continuous (fun θ : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 X', ((rampW A A n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2) :=
    rep_char_cont _ _
  refine (intervalIntegral.integral_mono_on h2h (hlhs.intervalIntegrable _ _)
    (hcontR.intervalIntegrable _ _) (fun θ _ => hpt θ)).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  intro b _; exact rep_char_intble _ _ _ _

theorem rep_char_top (A X N' : ℕ) (F : ℕ → ℂ) (h Bd : ℝ) (hA : 0 < A) (hN : 0 < N') (hh : 0 < h)
    (hyp : (1 / ((A : ℝ) * (N' : ℝ))) * ∑ b ∈ Finset.Ico A (A + A), ∑ b' ∈ Finset.Ico X (X + N'),
      ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 ≤ Bd) :
    (1 / (N' : ℝ)) * ∑ i ∈ Finset.range N', ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
      ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW A A n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2 ≤ Bd := by
  have hc : 0 ≤ 1 / (N' : ℝ) := by positivity
  calc (1 / (N' : ℝ)) * ∑ i ∈ Finset.range N', ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
      ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW A A n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2
      ≤ (1 / (N' : ℝ)) * ∑ i ∈ Finset.range N', (1 / (A : ℝ)) * ∑ b ∈ Finset.Ico A (A + A),
      ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)), ‖∑ n ∈ Finset.Ioc b (X + i), F n * e ((n : ℝ) * θ)‖ ^ 2 := by
        gcongr with i hi
        exact rep_char_top_one A (X + i) F h hA hh
    _ = (1 / ((A : ℝ) * (N' : ℝ))) * ∑ b ∈ Finset.Ico A (A + A), ∑ b' ∈ Finset.Ico X (X + N'),
      ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 := by
        have key : ∀ b ∈ Finset.Ico A (A + A), ∑ i ∈ Finset.range N', ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
            ‖∑ n ∈ Finset.Ioc b (X + i), F n * e ((n : ℝ) * θ)‖ ^ 2 = ∑ b' ∈ Finset.Ico X (X + N'),
            ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)), ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 := by
          intro b _
          rw [Finset.sum_Ico_eq_sum_range]
          have : X + N' - X = N' := by omega
          rw [this]
        rw [Finset.sum_congr rfl (fun b hb => (key b hb).symm), ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
          one_div_mul_one_div, mul_comm (N' : ℝ)]
    _ ≤ Bd := hyp

theorem rep_char_K_bound (B : ℕ) (h : ℝ) (K : ℕ) (hB : 1000 ≤ B) (hh : 1 ≤ h)
    (hKmin : ∀ k < K, ((4 ^ k * B : ℕ) : ℝ) < 100 * h) :
    (K : ℝ) ≤ 8 * Real.log (2 + h / (B : ℝ)) := by
  have hBr : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := by linarith
  set z : ℝ := 2 + h / (B : ℝ) with hz
  have hz2 : 2 ≤ z := by
    have : 0 ≤ h / (B : ℝ) := by positivity
    linarith
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hy : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz2
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [hK0]; push_cast; linarith
  · obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have hm := hKmin m (by omega)
    push_cast at hm
    have hzB : z * (B : ℝ) = 2 * B + h := by
      rw [hz, add_mul, div_mul_cancel₀ _ hBpos.ne']
    have h4m : (4 : ℝ) ^ m < 100 * z := by
      have key : (4 : ℝ) ^ m * B < (100 * z) * B := by
        rw [mul_assoc, hzB]; nlinarith
      exact lt_of_mul_lt_mul_right key hBpos.le
    have hz7 : (2 : ℝ) ^ 7 ≤ z ^ 7 := pow_le_pow_left₀ (by norm_num) hz2 7
    have hz8 : 100 * z ≤ z ^ 8 := by
      have : z ^ 8 = z ^ 7 * z := by ring
      rw [this]; nlinarith
    have hlt : Real.log ((4 : ℝ) ^ m) < Real.log (z ^ 8) :=
      Real.log_lt_log (by positivity) (lt_of_lt_of_le h4m hz8)
    rw [Real.log_pow, Real.log_pow] at hlt
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [h4] at hlt
    push_cast at hlt ⊢
    have hm0 : (0 : ℝ) ≤ m := by positivity
    nlinarith [mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.6931471803)]

theorem rep_char_core (X M B : ℕ) (F : ℕ → ℂ) (h C : ℝ) (hC : 0 < C)
    (hX : 100000 ≤ X) (hMB : M ≤ B) (hB : 1000 ≤ B) (h8B : 8 * B ≤ X) (hh : 1 ≤ h)
    (hhX : 1000 * h ≤ (X : ℝ))
    (hblk : ∀ (h' : ℝ) (B₁ N B' N' : ℕ), 1 ≤ h' → 100 * h' ≤ (B₁ : ℝ) → 1000 ≤ B₁ → M ≤ B₁ →
      B₁ ≤ 9 * N → N ≤ B₁ → (B₁ : ℝ) + (N : ℝ) + h' ≤ (B' : ℝ) → B' ≤ 9 * N' → N' ≤ B' →
      (1 / ((N : ℝ) * (N' : ℝ))) * ∑ b ∈ Finset.Ico B₁ (B₁ + N), ∑ b' ∈ Finset.Ico B' (B' + N'),
        ∫ θ in (-(1 / (2 * h')))..(1 / (2 * h')),
          ‖∑ n ∈ Finset.Ioc b b', F n * e ((n : ℝ) * θ)‖ ^ 2 ≤
        C * ((B' : ℝ) / h' + 1) * (Real.log (B' : ℝ)) ^ 2) :
    (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8),
      ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW B B n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2 ≤
      (60000 * C) * (Real.log (X : ℝ)) ^ 2 * ((X : ℝ) / h + (Real.log (2 + h / (B : ℝ))) ^ 2) := by
  have hX8 : 0 < X / 8 := by omega
  have hXr : (100000 : ℝ) ≤ X := by exact_mod_cast hX
  have hBr : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have h8Br : 8 * (B : ℝ) ≤ X := by exact_mod_cast h8B
  have hh0 : 0 < h := by linarith
  have hex : ∃ k : ℕ, 100 * h ≤ ((4 ^ k * B : ℕ) : ℝ) := by
    refine ⟨⌈100 * h⌉₊, ?_⟩
    have h1 : 100 * h ≤ (⌈100 * h⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈100 * h⌉₊ < 4 ^ ⌈100 * h⌉₊ := Nat.lt_pow_self (by norm_num)
    have h3 : 4 ^ ⌈100 * h⌉₊ ≤ 4 ^ ⌈100 * h⌉₊ * B := Nat.le_mul_of_pos_right _ (by omega)
    have h4 : ⌈100 * h⌉₊ ≤ 4 ^ ⌈100 * h⌉₊ * B := by omega
    exact h1.trans (by exact_mod_cast h4)
  classical
  obtain ⟨K, hK, hKmin⟩ : ∃ K : ℕ, 100 * h ≤ ((4 ^ K * B : ℕ) : ℝ) ∧
      ∀ k < K, ((4 ^ k * B : ℕ) : ℝ) < 100 * h :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_le.mp (Nat.find_min hex hk)⟩
  have hpow1 : ∀ k : ℕ, B ≤ 4 ^ k * B := fun k => Nat.le_mul_of_pos_left _ (by positivity)
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  -- top block
  have hAtop : ((4 ^ K * B : ℕ) : ℝ) + ((4 ^ K * B : ℕ) : ℝ) + h ≤ (X : ℝ) := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · subst hK0
      simp only [pow_zero, one_mul] at hK ⊢
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
      have hm := hKmin m (by omega)
      have : ((4 ^ (m + 1) * B : ℕ) : ℝ) = 4 * ((4 ^ m * B : ℕ) : ℝ) := by push_cast; ring
      rw [this]; linarith
  have hTop : (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8),
      ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW (4 ^ K * B) (4 ^ K * B) n : ℝ) : ℂ) * F n *
          e ((n : ℝ) * θ)‖ ^ 2 ≤ C * ((X : ℝ) / h + 1) * (Real.log (X : ℝ)) ^ 2 := by
    apply rep_char_top (4 ^ K * B) X (X / 8) F h _ (by positivity) hX8 hh0
    exact hblk h (4 ^ K * B) (4 ^ K * B) X (X / 8) hh hK (le_trans hB (hpow1 K))
      (le_trans hMB (hpow1 K)) (by omega) le_rfl hAtop (by omega) (by omega)
  -- middle blocks
  set Bm : ℝ := 401 * C * (Real.log (X : ℝ)) ^ 2 with hBm
  have hMid : ∀ k < K, ∀ X' : ℕ, X ≤ X' → ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
      ‖∑ n ∈ Finset.Icc 1 X', (((rampW (4 ^ k * B) (4 ^ k * B) n : ℝ) : ℂ) -
        ((rampW (4 ^ (k + 1) * B) (4 ^ (k + 1) * B) n : ℝ) : ℂ)) * F n * e ((n : ℝ) * θ)‖ ^ 2 ≤ Bm := by
    intro k hk X' hXX'
    have hkb := hKmin k hk
    have hBk : B ≤ 4 ^ k * B := hpow1 k
    have hBkr : (1000 : ℝ) ≤ ((4 ^ k * B : ℕ) : ℝ) := by exact_mod_cast le_trans hB hBk
    have h4k : 4 ^ (k + 1) * B = 4 * (4 ^ k * B) := by ring
    have h8k : 8 * (4 ^ k * B) ≤ X := by
      have : (8 : ℝ) * ((4 ^ k * B : ℕ) : ℝ) ≤ X := by linarith
      exact_mod_cast this
    set hk' : ℝ := ((4 ^ k * B : ℕ) : ℝ) / 100 with hhk'
    have hk'0 : 0 < hk' := by rw [hhk']; positivity
    have hk'h : hk' ≤ h := by rw [hhk']; linarith
    apply rep_char_mid (4 ^ k * B) (4 ^ (k + 1) * B) X' F h hk' Bm (by positivity) h4k (by omega) hk'0 hk'h
    refine (hblk hk' (4 ^ k * B) (4 ^ k * B) (4 ^ (k + 1) * B) (4 ^ (k + 1) * B) (by rw [hhk']; linarith)
      (by rw [hhk']; linarith) (le_trans hB hBk) (le_trans hMB hBk) (by omega) le_rfl ?_ (by omega)
      le_rfl).trans ?_
    · rw [h4k]; push_cast; rw [hhk']; push_cast; push_cast at hBkr; linarith
    · rw [h4k, hBm]
      have hpos : (0 : ℝ) < ((4 ^ k * B : ℕ) : ℝ) := by linarith
      have hq : (((4 * (4 ^ k * B) : ℕ) : ℝ)) / hk' + 1 = 401 := by
        rw [hhk']; push_cast; push_cast at hpos; field_simp; ring
      rw [hq]
      have hl1 : 0 ≤ Real.log (((4 * (4 ^ k * B) : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; push_cast at hBkr; linarith)
      have hl2 : Real.log (((4 * (4 ^ k * B) : ℕ) : ℝ)) ≤ Real.log (X : ℝ) := by
        apply Real.log_le_log (by push_cast; push_cast at hBkr; linarith)
        have : 4 * (4 ^ k * B) ≤ X := by omega
        exact_mod_cast this
      have : (Real.log (((4 * (4 ^ k * B) : ℕ) : ℝ))) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 := by
        gcongr
      nlinarith
  -- pointwise decomposition
  have hdec : ∀ (X' : ℕ) (θ : ℝ), ∑ n ∈ Finset.Icc 1 X', ((rampW B B n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ) =
      ∑ n ∈ Finset.Icc 1 X', ((rampW (4 ^ K * B) (4 ^ K * B) n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ) +
      ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Icc 1 X', (((rampW (4 ^ k * B) (4 ^ k * B) n : ℝ) : ℂ) -
        ((rampW (4 ^ (k + 1) * B) (4 ^ (k + 1) * B) n : ℝ) : ℂ)) * F n * e ((n : ℝ) * θ) := by
    intro X' θ
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have ht := Finset.sum_range_sub' (fun k => ((rampW (4 ^ k * B) (4 ^ k * B) n : ℝ) : ℂ)) K
    simp only [pow_zero, one_mul] at ht
    rw [← Finset.sum_mul, ← Finset.sum_mul, ht]
    ring
  have h2h : -(1 / (2 * h)) ≤ 1 / (2 * h) := by
    have : 0 ≤ 1 / (2 * h) := by positivity
    linarith
  have hBm0 : 0 ≤ Bm := by rw [hBm]; positivity
  have hint1 : ∀ i ∈ Finset.range (X / 8), ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW B B n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2 ≤
      2 * (∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW (4 ^ K * B) (4 ^ K * B) n : ℝ) : ℂ) * F n *
          e ((n : ℝ) * θ)‖ ^ 2) + 2 * (K : ℝ) * ((K : ℝ) * Bm) := by
    intro i _
    have hpt : ∀ θ : ℝ, ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW B B n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2 ≤
        2 * ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW (4 ^ K * B) (4 ^ K * B) n : ℝ) : ℂ) * F n *
          e ((n : ℝ) * θ)‖ ^ 2 + 2 * (K : ℝ) * ∑ k ∈ Finset.range K,
          ‖∑ n ∈ Finset.Icc 1 (X + i), (((rampW (4 ^ k * B) (4 ^ k * B) n : ℝ) : ℂ) -
            ((rampW (4 ^ (k + 1) * B) (4 ^ (k + 1) * B) n : ℝ) : ℂ)) * F n * e ((n : ℝ) * θ)‖ ^ 2 := by
      intro θ
      rw [hdec]
      exact rep_char_sq_split _ _ _
    have hc1 : Continuous (fun θ : ℝ => ‖∑ n ∈ Finset.Icc 1 (X + i),
        ((rampW (4 ^ K * B) (4 ^ K * B) n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2) := rep_char_cont _ _
    have hc2 : Continuous (fun θ : ℝ => ∑ k ∈ Finset.range K,
          ‖∑ n ∈ Finset.Icc 1 (X + i), (((rampW (4 ^ k * B) (4 ^ k * B) n : ℝ) : ℂ) -
            ((rampW (4 ^ (k + 1) * B) (4 ^ (k + 1) * B) n : ℝ) : ℂ)) * F n * e ((n : ℝ) * θ)‖ ^ 2) :=
      continuous_finsetSum _ (fun k _ => rep_char_cont _ _)
    have hc1' : Continuous (fun θ : ℝ => 2 * ‖∑ n ∈ Finset.Icc 1 (X + i),
        ((rampW (4 ^ K * B) (4 ^ K * B) n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2) := continuous_const.mul hc1
    have hc2' : Continuous (fun θ : ℝ => 2 * (K : ℝ) * ∑ k ∈ Finset.range K,
          ‖∑ n ∈ Finset.Icc 1 (X + i), (((rampW (4 ^ k * B) (4 ^ k * B) n : ℝ) : ℂ) -
            ((rampW (4 ^ (k + 1) * B) (4 ^ (k + 1) * B) n : ℝ) : ℂ)) * F n * e ((n : ℝ) * θ)‖ ^ 2) :=
      continuous_const.mul hc2
    have hmono := intervalIntegral.integral_mono_on h2h (rep_char_intble _ _ _ _)
      ((hc1'.add hc2').intervalIntegrable _ _) (fun θ _ => hpt θ)
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hc1'.intervalIntegrable _ _) (hc2'.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun k _ => rep_char_intble _ _ _ _)] at hmono
    refine hmono.trans ?_
    have hsum : ∑ k ∈ Finset.range K, ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
          ‖∑ n ∈ Finset.Icc 1 (X + i), (((rampW (4 ^ k * B) (4 ^ k * B) n : ℝ) : ℂ) -
            ((rampW (4 ^ (k + 1) * B) (4 ^ (k + 1) * B) n : ℝ) : ℂ)) * F n * e ((n : ℝ) * θ)‖ ^ 2 ≤
          (K : ℝ) * Bm := by
      calc _ ≤ ∑ k ∈ Finset.range K, Bm :=
            Finset.sum_le_sum (fun k hk => hMid k (Finset.mem_range.mp hk) (X + i) (Nat.le_add_right _ _))
        _ = (K : ℝ) * Bm := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK0 : (0 : ℝ) ≤ 2 * (K : ℝ) := by positivity
    gcongr
  have hN : (0 : ℝ) < ((X / 8 : ℕ) : ℝ) := by exact_mod_cast hX8
  have havg : (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8),
      ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW B B n : ℝ) : ℂ) * F n * e ((n : ℝ) * θ)‖ ^ 2 ≤
      2 * ((1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8),
      ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW (4 ^ K * B) (4 ^ K * B) n : ℝ) : ℂ) * F n *
          e ((n : ℝ) * θ)‖ ^ 2) + 2 * (K : ℝ) * ((K : ℝ) * Bm) := by
    have hc : 0 ≤ 1 / ((X / 8 : ℕ) : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hint1) hc).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  have hKb := rep_char_K_bound B h K hB hh hKmin
  set y : ℝ := Real.log (2 + h / (B : ℝ)) with hy
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ y := by
    rw [hy]; apply Real.log_le_log (by norm_num)
    have : 0 ≤ h / (B : ℝ) := by positivity
    linarith
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hKK : (K : ℝ) ^ 2 ≤ 64 * y ^ 2 := by nlinarith
  have h1y : 1 ≤ 3 * y ^ 2 := by nlinarith
  set P : ℝ := C * (Real.log (X : ℝ)) ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  have hXh : 0 ≤ (X : ℝ) / h := by positivity
  have e1 : P * (K : ℝ) ^ 2 ≤ P * (64 * y ^ 2) := mul_le_mul_of_nonneg_left hKK hP0
  have e2 : P * 1 ≤ P * (3 * y ^ 2) := mul_le_mul_of_nonneg_left h1y hP0
  have e3 : 0 ≤ P * ((X : ℝ) / h) := mul_nonneg hP0 hXh
  refine havg.trans ?_
  have hT2 := mul_le_mul_of_nonneg_left hTop (by norm_num : (0 : ℝ) ≤ 2)
  refine (add_le_add hT2 le_rfl).trans ?_
  rw [hBm]
  have eq1 : 2 * (C * ((X : ℝ) / h + 1) * (Real.log (X : ℝ)) ^ 2) +
      2 * (K : ℝ) * ((K : ℝ) * (401 * C * (Real.log (X : ℝ)) ^ 2)) =
      2 * (P * ((X : ℝ) / h)) + 2 * (P * 1) + 802 * (P * (K : ℝ) ^ 2) := by rw [hP]; ring
  have eq2 : 60000 * C * (Real.log (X : ℝ)) ^ 2 * ((X : ℝ) / h + y ^ 2) =
      60000 * (P * ((X : ℝ) / h)) + 60000 * (P * y ^ 2) := by rw [hP]; ring
  rw [eq1, eq2]
  nlinarith

/-- Per-character mean square of the ramp-weighted sharp sum, averaged over the end point X' in
[X, X + X/8). The weight cuts off n below about B (that part is handled by the comb large sieve in
rep_comb_L2). Proof route (see PLAN.md): Jensen/Cauchy-Schwarz turns the ramp into an average of
sharp cut points. If 100 h <= B apply rep_block_L2 once (h, B, N = B, B' = X, N' = X/8).
Otherwise cut (B, X'] at the quadrupling scales B_k = 4^k B (ramps on [B_k, 2B_k)) until
B_K >= 100 h: the middle blocks use rep_block_L2 with h_k = B_k/100 <= h (enlarging the theta
range only increases the integral) and cost C (log X)^2 each, the top block uses rep_block_L2 with
h; there are K <= 1 + log_4(100 h/B) middle blocks; combine by Minkowski in L^2(theta). -/
theorem rep_char_L2 : ∃ C : ℝ, 0 < C ∧ ∀ (X M B : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h : ℝ),
    100000 ≤ X → M ≤ B → 1000 ≤ B → 8 * B ≤ X → 1 ≤ h → 1000 * h ≤ (X : ℝ) →
    (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8),
      ∫ θ in (-(1 / (2 * h)))..(1 / (2 * h)),
        ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW B B n : ℝ) : ℂ) *
          (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)) *
          e ((n : ℝ) * θ)‖ ^ 2 ≤
      C * (Real.log (X : ℝ)) ^ 2 * ((X : ℝ) / h + (Real.log (2 + h / (B : ℝ))) ^ 2) := by
  obtain ⟨C, hC, hblock⟩ := rep_block_L2
  refine ⟨60000 * C, by positivity, ?_⟩
  intro X M B _ χ h hX hMB hB h8B hh hhX
  exact rep_char_core X M B (fun n => χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) -
      (if χ = 1 then (1 : ℂ) else 0)) h C hC hX hMB hB h8B hh hhX
    (fun h' B₁ N B' N' a1 a2 a3 a4 a5 a6 a7 a8 a9 => hblock M χ h' B₁ N B' N' a1 a2 a3 a4 a5 a6 a7 a8 a9)

end KcHP
end
