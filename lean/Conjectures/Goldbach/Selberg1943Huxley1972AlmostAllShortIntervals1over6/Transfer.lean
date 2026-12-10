import Mathlib
import Conjectures.Goldbach.Selberg1943Huxley1972AlmostAllShortIntervals1over6.SelbergGrhMeanSquare

open Filter Finset MeasureTheory
open scoped Topology

namespace SelbergShortTransfer

noncomputable def err (n H : ℕ) : ℝ :=
  |(∑ m ∈ Finset.Ioc n (n+H), ArithmeticFunction.vonMangoldt m) - H|

noncomputable def moment (X H : ℕ) (x : ℝ) : ℝ :=
  ‖(∑ m ∈ Finset.Icc 1 (8*X),
     if x < (m : ℝ) ∧ (m : ℝ) ≤ x + H then (ArithmeticFunction.vonMangoldt m : ℂ) else 0) -
    (H : ℂ)‖^2

private theorem moment_cell {X H n : ℕ} (hn : n ≤ 2*X) (hH : H ≤ X)
    {x : ℝ} (hx : x ∈ Set.Ioo (n : ℝ) (n+1)) : moment X H x = (err n H)^2 := by
  classical
  have heq : (Finset.Icc 1 (8*X)).filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) ≤ x+H) =
      Finset.Ioc n (n+H) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨_,hm,hm'⟩
      have hnm : n < m := by exact_mod_cast (hx.1.trans hm)
      refine ⟨hnm,?_⟩
      by_contra! hh
      have Hlt : ((n : ℝ)+(H : ℝ))+1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hh)
      linarith [hx.2]
    · rintro ⟨hm,hm'⟩
      have hnm : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
      have hend : (m : ℝ) ≤ (n : ℝ)+(H : ℝ) := by exact_mod_cast hm'
      exact ⟨⟨by omega, by omega⟩,hx.2.trans_le hnm,by linarith [hx.1]⟩
  unfold moment err
  rw [← Finset.sum_filter, heq, ← Complex.ofReal_sum]
  rw [show (H : ℂ) = ((H : ℝ) : ℂ) by simp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem moment_sum {X H : ℕ} (hX : 1 ≤ X) (hH : H ≤ X)
    (hi : IntervalIntegrable (moment X H) volume ((X : ℝ)/4) (4*(X : ℝ))) :
    ∑ n ∈ Finset.Icc X (2*X), (err n H)^2 ≤
      ∫ x in ((X : ℝ)/4)..(4*(X : ℝ)), moment X H x := by
  classical
  let T := 2*X+1
  have hxr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have ht : (T : ℝ) = 2*(X : ℝ)+1 := by dsimp [T]; push_cast; ring
  have heq : Finset.Icc X (2*X) = Finset.Ico X T := by ext; simp [T]
  rw [heq]
  have hcell (n) (hn : n ∈ Finset.Ico X T) :
      (err n H)^2 = ∫ x in (n : ℝ)..((n+1 : ℕ) : ℝ), moment X H x := by
    rw [Nat.cast_succ]
    have h := intervalIntegral.integral_congr_Ioo_of_le (μ := volume)
      (f := moment X H) (g := fun _ => (err n H)^2)
      (by linarith : (n : ℝ) ≤ n+1) (fun x hx => moment_cell (by
        have hn' := (Finset.mem_Ico.mp hn).2; dsimp [T] at hn'; omega) hH hx)
    rw [h, intervalIntegral.integral_const]; simp
  rw [Finset.sum_congr rfl hcell, intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun n : ℕ => (n : ℝ)) (by dsimp [T]; omega : X ≤ T)]
  · apply intervalIntegral.integral_mono_interval
    · linarith
    · rw [ht]; linarith
    · rw [ht]; linarith
    · exact Filter.Eventually.of_forall (fun x => sq_nonneg _)
    · exact hi
  · intro n hn
    have h1 : (X : ℝ) ≤ n := by exact_mod_cast hn.1
    have h2 : (n : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn.2)
    apply hi.mono_set
    rw [Set.uIcc_of_le (by push_cast; linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by push_cast; linarith)

private theorem count_bound {X H : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (((Finset.Icc X (2*X)).filter (fun n => δ*(H : ℝ) < err n H)).card : ℝ) *
        (δ*(H : ℝ))^2 ≤ ∑ n ∈ Finset.Icc X (2*X), (err n H)^2 := by
  classical
  let B := (Finset.Icc X (2*X)).filter (fun n => δ*(H : ℝ) < err n H)
  calc
    _ = ∑ _ ∈ B, (δ*(H : ℝ))^2 := by simp [B]
    _ ≤ ∑ n ∈ B, (err n H)^2 := by
      exact Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hn).2.le 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => sq_nonneg _)

private theorem density_from_moment {C α δ : ℝ} (hC : 0 < C) (ha : 0 < α) (ha1 : α < 1)
    (hδ : 0 < δ)
    (bound : ∀ X H : ℕ, 1000 ≤ X → 1 ≤ H → 50*(H : ℝ) ≤ (X : ℝ) →
      IntervalIntegrable (moment X H) volume ((X : ℝ)/4) (4*(X : ℝ)) ∧
      (∫ x in ((X : ℝ)/4)..(4*(X : ℝ)), moment X H x) ≤
        C*(H : ℝ)*(X : ℝ)*(Real.log (2*(X : ℝ)))^2) :
    Tendsto (fun X : ℕ => let H := ⌊(X : ℝ)^α⌋₊
      (((Finset.Icc X (2*X)).filter (fun n => δ*(H : ℝ) < err n H)).card : ℝ)/(X : ℝ))
      atTop (𝓝 0) := by
  classical
  have castTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have vanish : Tendsto (fun X : ℕ => (Real.log (X : ℝ))^2 / ((X : ℝ)^α)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_two] using
      ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) ha).tendsto_div_nhds_zero.comp castTop)
  apply squeeze_zero' (g := fun X : ℕ => (8*C/δ^2)*((Real.log X)^2/((X : ℝ)^α)))
  · exact .of_forall (fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_ge_atTop (1000 : ℕ),
      ((tendsto_rpow_atTop ha).comp castTop).eventually_ge_atTop 2,
      ((tendsto_rpow_atTop (sub_pos.mpr ha1)).comp castTop).eventually_ge_atTop 50] with X hX hp hq
    let H := ⌊(X : ℝ)^α⌋₊
    have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h2x : (2 : ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
    change 2 ≤ (X : ℝ)^α at hp
    change 50 ≤ (X : ℝ)^(1-α) at hq
    have hpos : 0 < (X : ℝ)^α := Real.rpow_pos_of_pos hx _
    have Hle : (H : ℝ) ≤ (X : ℝ)^α := Nat.floor_le hpos.le
    have Hlt : (X : ℝ)^α < (H : ℝ)+1 := Nat.lt_floor_add_one _
    have H1 : 1 ≤ H := (Nat.le_floor_iff hpos.le).mpr (by norm_num; linarith)
    have Hpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    have Hsize : 50*(H : ℝ) ≤ (X : ℝ) := calc
      _ ≤ (X : ℝ)^(1-α)*(X : ℝ)^α := mul_le_mul hq Hle Hpos.le (by positivity)
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
    obtain ⟨hi,hm⟩ := bound X H hX H1 Hsize
    let B := ((Finset.Icc X (2*X)).filter (fun n => δ*(H : ℝ) < err n H)).card
    have coarse := (count_bound (X := X) (H := H) hδ).trans
      ((moment_sum (by omega : 1 ≤ X) (by exact_mod_cast (by linarith : (H : ℝ) ≤ X)) hi).trans hm)
    have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) h2x
    have hlog0 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ X)
    have hlogSq : (Real.log (2*(X : ℝ)))^2 ≤ 4*(Real.log X)^2 := by
      rw [Real.log_mul (by norm_num) hx.ne']
      have hh := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)] :
        0 ≤ Real.log 2 + Real.log X) (by linarith : Real.log 2 + Real.log X ≤ 2*Real.log X) 2
      linarith
    have hfrac : (Real.log (2*(X : ℝ)))^2/(H : ℝ) ≤ 8*(Real.log X)^2/((X : ℝ)^α) := by
      apply (div_le_div_iff₀ Hpos hpos).mpr
      have h := mul_le_mul hlogSq (show (X : ℝ)^α ≤ 2*(H : ℝ) by
        have hHr : (1 : ℝ) ≤ H := by exact_mod_cast H1
        linarith) hpos.le (by positivity)
      linarith
    change (B : ℝ)/X ≤ _
    calc
      _ = ((B : ℝ)*(δ*(H : ℝ))^2)/((X : ℝ)*(δ*(H : ℝ))^2) := by field_simp [ne_of_gt hδ, ne_of_gt Hpos, ne_of_gt hx]
      _ ≤ (C*(H : ℝ)*(X : ℝ)*(Real.log (2*(X : ℝ)))^2)/((X : ℝ)*(δ*(H : ℝ))^2) :=
        div_le_div_of_nonneg_right coarse (by positivity)
      _ = C/δ^2*((Real.log (2*(X : ℝ)))^2/(H : ℝ)) := by field_simp [ne_of_gt hδ, ne_of_gt Hpos, ne_of_gt hx]
      _ ≤ C/δ^2*(8*(Real.log X)^2/((X : ℝ)^α)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (8*C/δ^2)*((Real.log X)^2/((X : ℝ)^α)) := by ring
  · simpa using vanish.const_mul (8*C/δ^2)

/- We use the workbench's Selberg mean-square estimate at modulus one.
   On each open unit cell the von Mangoldt sum has its exact discrete value. -/
theorem from_grh (hGRH : SingleN2sSelberg.GRHProp)
    (ε δ : ℝ) (hε : 0 < ε) (hu : ε < 5/6) (hδ : 0 < δ) :
    Tendsto (fun X : ℕ => let H := ⌊(X : ℝ)^((1 : ℝ)/6+ε)⌋₊
      (((Finset.Icc X (2*X)).filter (fun n => δ*(H : ℝ) < err n H)).card : ℝ)/(X : ℝ))
      atTop (𝓝 0) := by
  classical
  obtain ⟨C,hC,hs⟩ := SingleN2sSelberg.selberg_primitive_mean_square hGRH
  apply density_from_moment (C := 2*C) (by positivity) (by linarith) (by linarith) hδ
  intro X H hX hH hsize
  have hx : (1000 : ℝ) ≤ X := by exact_mod_cast hX
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h := hs 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    (2*(X : ℝ)) (H : ℝ) (by linarith) (by norm_num; linarith) hh (by linarith)
  have hi := SingleN2sSelberg.intervalIntegrable_S_sharp (1 : DirichletCharacter ℂ 1)
    (X := 2*(X : ℝ)) (h := (H : ℝ)) (by positivity)
  have hmax : ⌊4*(2*(X : ℝ))⌋₊ = 8*X := by
    rw [show 4*(2*(X : ℝ)) = ((8*X : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hχ (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    rw [Subsingleton.elim (m : ZMod 1) (1 : ZMod 1), map_one]
  have hleft : (2*(X : ℝ))/8 = (X : ℝ)/4 := by ring
  have hright : 2*(2*(X : ℝ)) = 4*(X : ℝ) := by ring
  dsimp only [] at h hi
  simp only [hleft, hright, hmax, hχ, one_mul, ite_true, Complex.ofReal_natCast] at h hi
  refine ⟨hi,h.trans_eq ?_⟩
  ring

end SelbergShortTransfer
