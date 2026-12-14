import Mathlib
import Conjectures.Goldbach.Selberg1943Huxley1972AlmostAllShortIntervals1over6.Transfer
import Conjectures.Goldbach.Stadlmann2023SmoothModuli21over40AndMeanSquareGaps.Windows

open Filter Finset MeasureTheory SelbergShortTransfer

namespace StadlmannGaps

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

set_option maxHeartbeats 800000 in
theorem discrete (hGRH : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, 1000 ≤ X → 1 ≤ H → H ≤ X / 100 →
      ∑ n ∈ Icc X (2 * X), (err n H)^2 ≤
        C * H * X * Real.log (2 * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hs⟩ := SingleN2sSelberg.selberg_primitive_mean_square hGRH
  refine ⟨2 * C, by positivity, ?_⟩
  intro X H hX hH hsize
  have hbound : (H : ℝ) * 100 ≤ X := by
    exact_mod_cast (show H * 100 ≤ X by omega)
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
  refine (moment_sum (X := X) (H := H) (by omega) (by omega) hi).trans (h.trans_eq ?_)
  ring

lemma blank_le (n h : ℕ) : blank n h * (h : ℝ)^2 ≤
    2 * (err n h)^2 + 2 * (windowMass n h)^2 := by
  unfold blank
  split
  next hfree =>
    have he : windowMass n h = ∑ m ∈ Ioc n (n + h), ArithmeticFunction.vonMangoldt m := by
      apply sum_congr rfl
      intro m hm
      simp [extra, hfree m hm]
    unfold err
    rw [sq_abs, ← he]
    nlinarith [sq_nonneg (2 * windowMass n h - (h : ℝ))]
  next => rw [zero_mul]; positivity

noncomputable def scale (X : ℕ) : ℝ := 1 + Real.log (4 * (X : ℝ))

lemma scale_one {X : ℕ} (hX : 1 ≤ X) : 1 ≤ scale X := by
  have : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))

lemma blank_count {C : ℝ} {X h : ℕ} (hC : 0 < C) (hX : 1000 ≤ X)
    (hh : 1 ≤ h) (hsize : h ≤ X / 100)
    (hb : ∑ n ∈ Icc X (2 * X), (err n h)^2 ≤ C * h * X * Real.log (2 * (X : ℝ)) ^ 2) :
    ∑ n ∈ Icc X (2 * X), blank n h ≤ (2 * C + 32) * X * scale X ^ 2 * (h : ℝ)⁻¹ := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have hlog : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
  have hlog' : Real.log (2 * (X : ℝ)) ≤ Real.log (4 * (X : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsc : Real.log (4 * (X : ℝ)) ≤ scale X := by unfold scale; linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [sum_mul]
  refine (sum_le_sum (fun n _ => blank_le n h)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
    (mul_le_mul_of_nonneg_left (extra_square (X := X) (h := h) (by omega) (by omega))
      (by norm_num))).trans ?_
  calc
    _ ≤ 2 * (C * h * X * scale X ^ 2) + 2 * (16 * (h : ℝ) * X * scale X ^ 2) := by
      have : 0 ≤ Real.log (4 * (X : ℝ)) := hlog.trans hlog'
      gcongr <;> linarith
    _ = _ := by field_simp; ring

theorem blocks (hGRH : SingleN2sSelberg.GRHProp) :
    ∃ D : ℝ, 2000 ≤ D ∧ ∀ X : ℕ, 1000 ≤ X →
      ∑ n ∈ Icc X (2 * X), weight n ≤ D * X * scale X ^ 3 := by
  obtain ⟨C, hC, momentBound⟩ := discrete hGRH
  refine ⟨2 * C + 2032, by linarith, fun X hX => ?_⟩
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hsc := scale_one (X := X) (by omega)
  have hsc' : 0 < scale X := by linarith
  have upper (n) (hn : n ∈ Icc X (2 * X)) :
      weight n ≤ 1 + ∑ h ∈ Icc 1 (X / 100), blank n h := by
    have := (mem_Icc.mp hn).2
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc le_rfl (by omega)) (fun h _ _ => blank_nonneg n h))
  refine (sum_le_sum upper).trans ?_
  rw [sum_add_distrib, sum_comm (s := Icc X (2 * X)) (t := Icc 1 (X / 100))]
  have card : (∑ _n ∈ Icc X (2 * X), (1 : ℝ)) ≤ 2 * (X : ℝ) * scale X ^ 3 := by
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    refine le_trans (b := 2 * (X : ℝ)) ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hsc))
    exact_mod_cast (show 2 * X + 1 - X ≤ 2 * X by omega)
  have har : ∑ h ∈ Icc 1 (X / 100), (h : ℝ)⁻¹ ≤ scale X := by
    have hb := harmonic_le_one_add_log X
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hb
    simp only [Rat.cast_inv, Rat.cast_natCast] at hb
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl
      (Nat.div_le_self X 100)) (fun _ _ _ => by positivity)).trans (hb.trans ?_)
    exact add_le_add le_rfl (Real.log_le_log (by linarith) (by linarith))
  have hcount (h) (hh : h ∈ Icc 1 (X / 100)) := blank_count hC hX
    (mem_Icc.mp hh).1 (mem_Icc.mp hh).2 (momentBound X h hX (mem_Icc.mp hh).1 (mem_Icc.mp hh).2)
  refine (add_le_add card (sum_le_sum hcount)).trans ?_
  rw [← mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left har (by positivity))).trans ?_
  nlinarith [show 0 ≤ (X : ℝ) * scale X ^ 3 by positivity]

end StadlmannGaps
