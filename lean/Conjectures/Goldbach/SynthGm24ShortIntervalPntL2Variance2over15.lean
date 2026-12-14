import Mathlib
import Main
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.SelbergGrhMeanSquare

/- The unit-cell comparison and specialization to the level-one character follow
Conjectures.Goldbach.Selberg1943Huxley1972AlmostAllShortIntervals1over6.Transfer.
The sharp-sum integrability argument is from
Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.SelbergGrhMeanSquare. -/

open Filter Finset MeasureTheory
open scoped Topology

namespace GMV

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

theorem moment_sum {X H : ℕ} (hX : 1 ≤ X) (hH : H ≤ X)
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

private lemma intervalIntegrable_S_sharp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X h : ℝ} (hh : 0 ≤ h) :
    let S_sharp (x : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    IntervalIntegrable (fun x => ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2) volume (X / 8) (2 * X) := by
  intro S_sharp
  have hmeas : Measurable S_sharp := Finset.measurable_sum _ fun n _ =>
    Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
  have hbdd : ∀ x : ℝ,
      ‖‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2‖ ≤
        ((∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ArithmeticFunction.vonMangoldt n) + h) ^ 2 := by
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    apply add_le_add
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
    · split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg hh]
      · rw [norm_zero]; exact hh
  exact (intervalIntegrable_const (c := ((∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ArithmeticFunction.vonMangoldt n) + h) ^ 2)).mono_fun'
    ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall hbdd)

/-- Modulus one, followed by summation of the unit cells. Adapted from
Selberg1943Huxley1972AlmostAllShortIntervals1over6/Transfer.lean. -/
theorem discrete_psi : ∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, 1000 ≤ X → 1 ≤ H →
    50 * (H : ℝ) ≤ X → ∑ n ∈ Finset.Icc X (2*X), (err n H)^2 ≤
      C * (H : ℝ) * X * Real.log (2*(X : ℝ))^2 := by
  obtain ⟨C,hC,hs⟩ := SingleN2sSelberg.selberg_primitive_mean_square LFunction_eq_zero_re
  refine ⟨2*C, by positivity, ?_⟩
  intro X H hX hH hsize
  have hx : (1000 : ℝ) ≤ X := by exact_mod_cast hX
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h := hs 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    (2*(X : ℝ)) (H : ℝ) (by linarith) (by norm_num; linarith) hh (by linarith)
  have hi := intervalIntegrable_S_sharp (1 : DirichletCharacter ℂ 1)
    (X := 2*(X : ℝ)) (h := (H : ℝ)) (by positivity)
  have hmax : ⌊4*(2*(X : ℝ))⌋₊ = 8*X := by
    rw [show 4*(2*(X : ℝ)) = ((8*X : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hχ (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    rw [Subsingleton.elim (m : ZMod 1) (1 : ZMod 1), map_one]
  have hleft : (2*(X : ℝ))/8 = (X : ℝ)/4 := by ring
  have hright : 2*(2*(X : ℝ)) = 4*(X : ℝ) := by ring
  dsimp only [] at h hi
  simp only [hleft, hright, hmax, hχ, one_mul, ite_true, Complex.ofReal_natCast] at h hi
  refine (moment_sum (by omega) (by exact_mod_cast (show (H : ℝ) ≤ X by linarith)) hi).trans (h.trans_eq ?_)
  ring

end GMV

open Finset ArithmeticFunction
namespace GMV
noncomputable def extra (k : ℕ) : ℝ := if k.Prime then 0 else vonMangoldt k

theorem extra_nonneg (k : ℕ) : 0 ≤ extra k := by
  unfold extra
  split_ifs <;> simp

theorem extra_sum (N : ℕ) :
    ∑ n ∈ Ioc 0 N, extra n = Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  simp [extra, ite_not]

theorem extra_sq_sum (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, extra n ^ 2 ≤
    Real.log N * (Chebyshev.psi N - Chebyshev.theta N) := by
  rw [← extra_sum, mul_sum]
  apply sum_le_sum
  intro n hn
  have hn' := mem_Ioc.mp hn
  have hu : extra n ≤ Real.log N := by
    unfold extra
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast hN)
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2))
  simpa [sq] using mul_le_mul_of_nonneg_right hu (extra_nonneg n)

theorem window_range (f : ℕ → ℝ) (m H : ℕ) :
    ∑ n ∈ Ioc m (m+H), f n = ∑ t ∈ range H, f (m+(t+1)) := by
  have eq : Ioc m (m+H) = Ico (m+1) (m+H+1) := by ext; simp
  rw [eq, sum_Ico_eq_sum_range, show m+H+1-(m+1) = H by omega]
  apply sum_congr rfl
  intro t _
  congr 1
  omega

theorem extra_windows (Y H : ℕ) (hY : 1 ≤ Y) (hH : H ≤ Y) :
    ∑ m ∈ Ico Y (2*Y), (∑ n ∈ Ioc m (m+H), extra n)^2 ≤
    (H:ℝ)^2 * (Real.log (3*Y : ℕ) * (Chebyshev.psi (3*Y : ℕ) - Chebyshev.theta (3*Y : ℕ))) := by
  classical
  let T := Real.log (3*Y : ℕ) * (Chebyshev.psi (3*Y : ℕ) - Chebyshev.theta (3*Y : ℕ))
  have hs (t : ℕ) (ht : t ∈ range H) :
      ∑ m ∈ Ico Y (2*Y), extra (m+(t+1)) ^ 2 ≤ T := by
    rw [sum_Ico_add' (fun n => extra n ^ 2)]
    apply le_trans _ (extra_sq_sum (3*Y) (by omega))
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have := mem_Ico.mp hn
      have := mem_range.mp ht
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intros; positivity
  simp_rw [window_range]
  calc
    _ ≤ ∑ m ∈ Ico Y (2*Y), (H:ℝ) * ∑ t ∈ range H, extra (m+(t+1))^2 := by
      apply sum_le_sum
      intro m _
      simpa using (sq_sum_le_card_mul_sum_sq (s := range H) (f := fun t => extra (m+(t+1))))
    _ = (H:ℝ) * ∑ t ∈ range H, ∑ m ∈ Ico Y (2*Y), extra (m+(t+1))^2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (H:ℝ) * ∑ _t ∈ range H, T := mul_le_mul_of_nonneg_left (sum_le_sum hs) (by positivity)
    _ = _ := by simp [T, sq, mul_assoc]

end GMV

open Finset ArithmeticFunction
namespace GMV

noncomputable def centered (m : ℕ) : ℝ := Chebyshev.psi m - m

theorem err_sq (m h : ℕ) :
    err m h ^ 2 = (centered (m+h)-centered m)^2 := by
  have hadd := sum_Ioc_consecutive vonMangoldt (Nat.zero_le m) (Nat.le_add_right m h)
  unfold err centered Chebyshev.psi
  simp only [Nat.floor_natCast, sq_abs]
  push_cast
  congr 1
  linarith

theorem all_psi : ∃ K : ℝ, 0 < K ∧ ∀ Y H : ℕ, 5000 ≤ Y → H ≤ Y →
    ∑ m ∈ Ico Y (2*Y), (centered (m+H)-centered m)^2 ≤
      K * (Y:ℝ) * H * Real.log (4*(Y:ℝ))^2 := by
  obtain ⟨C,hC,hbound⟩ := discrete_psi
  refine ⟨20000*C, by positivity, ?_⟩
  intro Y H hY hH
  let b (i : ℕ) := (i*H)/100
  let w (i : ℕ) := b (i+1) - b i
  have step (i : ℕ) : b i + w i = b (i+1) := by
    apply Nat.add_sub_of_le
    exact Nat.div_le_div_right (Nat.mul_le_mul_right H (Nat.le_succ i))
  have endpt : b 100 = H := by simp [b]
  have start : b 0 = 0 := by simp [b]
  have bmono : Monotone b := fun i j hij => Nat.div_le_div_right (Nat.mul_le_mul_right H hij)
  let d (m i : ℕ) := centered (m+b (i+1)) - centered (m+b i)
  have tel (m : ℕ) : ∑ i ∈ range 100, d m i = centered (m+H) - centered m := by
    simpa [d, endpt, start] using sum_range_sub (fun i => centered (m+b i)) 100
  let T : ℝ := C * (H:ℝ) * (2*(Y:ℝ)) * Real.log (4*(Y:ℝ))^2
  have block (i : ℕ) (hi : i ∈ range 100) :
      ∑ m ∈ Ico Y (2*Y), (d m i)^2 ≤ T := by
    have hi' := mem_range.mp hi
    have hb : b i ≤ H := (bmono (by omega : i ≤ 100)).trans_eq endpt
    have hwH : w i ≤ H := by
      have hh := (bmono (by omega : i+1 ≤ 100)).trans_eq endpt
      dsimp [w]; omega
    have hw : 50*w i ≤ Y := by
      have divbound (z h y : ℕ) (big : 5000 ≤ y) (small : h ≤ y) : 50*((z+h)/100-z/100) ≤ y := by omega
      change 50 * (((i+1)*H)/100-(i*H)/100) ≤ Y
      rw [Nat.succ_mul i H]
      exact divbound (i*H) H Y hY hH
    by_cases hz : w i = 0
    · have hh := step i
      rw [hz, add_zero] at hh
      simp [d, ← hh, T]; positivity
    have hz' : 1 ≤ w i := by omega
    have h := hbound (Y+b i) (w i) (by omega) hz' (by exact_mod_cast (show 50*w i ≤ Y+b i by omega))
    have eq (m : ℕ) : (d m i)^2 = err (m+b i) (w i)^2 := by
      rw [err_sq, Nat.add_assoc, step]
    simp_rw [eq]
    rw [sum_Ico_add' (fun m => err m (w i)^2)]
    apply le_trans _ (le_trans h _)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        have := mem_Ico.mp hm
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intros; positivity
    · have hXY : ((Y + b i : ℕ) : ℝ) ≤ 2*(Y:ℝ) := by exact_mod_cast (show Y+b i ≤ 2*Y by omega)
      have hlog : Real.log (2*((Y+b i : ℕ):ℝ)) ≤ Real.log (4*(Y:ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlogpos : 0 ≤ Real.log (2*((Y+b i : ℕ):ℝ)) := Real.log_nonneg (by
        have one : (1:ℝ) ≤ ((Y+b i : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ Y+b i by omega)
        linarith)
      dsimp [T]
      gcongr

  calc
    _ ≤ ∑ m ∈ Ico Y (2*Y), (100:ℝ)*∑ i ∈ range 100, (d m i)^2 := by
      apply sum_le_sum
      intro m _
      rw [← tel]
      simpa using (sq_sum_le_card_mul_sum_sq (s := range 100) (f := d m))
    _ = 100*∑ i ∈ range 100, ∑ m ∈ Ico Y (2*Y), (d m i)^2 := by rw [← mul_sum, sum_comm]
    _ ≤ 100*∑ _i ∈ range 100, T := mul_le_mul_of_nonneg_left (sum_le_sum block) (by norm_num)
    _ = _ := by simp [T]; ring

end GMV

open Finset
namespace GMV

noncomputable def variance (Y H : ℕ) : ℝ :=
  ∑ m ∈ Ico Y (2*Y), (Chebyshev.theta (m+H : ℕ) - Chebyshev.theta m - (H:ℝ))^2

theorem theta_split (m h : ℕ) :
    Chebyshev.theta (m+h : ℕ) - Chebyshev.theta m - (h:ℝ) =
    centered (m+h)-centered m-∑ k ∈ Ioc m (m+h), extra k := by
  have hh := sum_Ioc_consecutive extra (Nat.zero_le m) (Nat.le_add_right m h)
  rw [extra_sum, extra_sum] at hh
  unfold centered
  have he : ((m+h : ℕ):ℝ) = (m:ℝ)+h := Nat.cast_add _ _
  linarith

theorem theta_variance_bound : ∃ K : ℝ, 0 < K ∧ ∀ Y H : ℕ, 5000 ≤ Y → H ≤ Y →
    variance Y H ≤ 2 * (K * (Y:ℝ) * H * Real.log (4*(Y:ℝ))^2) +
      4 * (H:ℝ)^2 * Real.sqrt (3*(Y:ℝ)) * Real.log (3*(Y:ℝ))^2 := by
  obtain ⟨K,hK,hs⟩ := all_psi
  refine ⟨K,hK,?_⟩
  intro Y H hY hH
  have hp := extra_windows Y H (by omega) hH
  have hc := Chebyshev.psi_sub_theta_le (x := ((3*Y:ℕ):ℝ)) (by exact_mod_cast (show 1 ≤ 3*Y by omega))
  have hlog : 0 ≤ Real.log ((3*Y:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3*Y by omega))
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hlog) (sq_nonneg (H:ℝ))
  have hb := hp.trans ha
  push_cast at hb
  unfold variance
  simp_rw [theta_split]
  calc
    _ ≤ ∑ m ∈ Ico Y (2*Y), (2*(centered (m+H)-centered m)^2 +
        2*(∑ k ∈ Ioc m (m+H), extra k)^2) := by
      apply sum_le_sum
      intro m _
      nlinarith only [sq_nonneg ((centered (m+H)-centered m)+(∑ k ∈ Ioc m (m+H), extra k))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      nlinarith only [hs Y H hY hH, hb]

end GMV

open Filter Finset
namespace GMV

theorem log_absorb (A : ℝ) : ∀ᶠ y : ℕ in atTop,
    Real.log (y:ℝ)^2 ≤ (y:ℝ)^((2:ℝ)/15) * (Real.log (y:ℝ))^(-A) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (A+2) (by norm_num : (0:ℝ) < 2/15)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ho.bound (by norm_num : (0:ℝ)<1), eventually_ge_atTop (2:ℕ)] with y hy hy'
  have h1 : (1:ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hl := Real.log_pos h1
  change ‖(Real.log (y:ℝ))^(A+2)‖ ≤ 1 * ‖(y:ℝ)^((2:ℝ)/15)‖ at hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul] at hy
  calc
    _ = (Real.log (y:ℝ))^(A+2) * (Real.log (y:ℝ))^(-A) := by
      rw [← Real.rpow_add hl, show A+2 + -A = 2 by ring, Real.rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hl.le _)

theorem eventually_variance (δ A : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, ∀ H : ℕ, H ≤ Y →
    (Y:ℝ)^((2:ℝ)/15+δ) ≤ (H:ℝ) →
    variance Y H ≤ C * (Y:ℝ) * (H:ℝ)^2 * (Real.log (Y:ℝ))^(-A) := by
  obtain ⟨K,hK,hk⟩ := theta_variance_bound
  refine ⟨8*K+32, by positivity, ?_⟩
  filter_upwards [log_absorb A, eventually_ge_atTop (5000:ℕ)] with Y hlog hY H hH hlen
  have hy : (4:ℝ) ≤ Y := by exact_mod_cast (show 4 ≤ Y by omega)
  have hy1 : (1:ℝ) ≤ Y := by linarith
  have hypos : (0:ℝ) < Y := by linarith
  have hlog0 := Real.log_nonneg hy1
  let L := (Real.log (Y:ℝ))^(-A)
  have hL : 0 ≤ L := Real.rpow_nonneg hlog0 _
  have logH : Real.log (Y:ℝ)^2 ≤ (H:ℝ)*L := by
    apply hlog.trans
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hy1 (by linarith : (2:ℝ)/15 ≤ 2/15+δ)).trans hlen) hL
  have logS : Real.log (Y:ℝ)^2 ≤ Real.sqrt Y * L := by
    apply hlog.trans
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)) hL
  have scale (r : ℝ) (hr : 1 ≤ r) (hr4 : r ≤ 4) :
      Real.log (r*(Y:ℝ))^2 ≤ 4 * Real.log (Y:ℝ)^2 := by
    have hrY := Real.log_le_log (by linarith : 0 < r) (hr4.trans hy)
    rw [Real.log_mul (by linarith) hypos.ne']
    nlinarith only [sq_nonneg (Real.log Y - Real.log r),
      mul_nonneg (sub_nonneg.mpr hrY) (show 0 ≤ 3*Real.log Y + Real.log r by linarith [Real.log_nonneg hr])]
  have bound₁ := mul_le_mul_of_nonneg_left ((scale 4 (by norm_num) le_rfl).trans
    (mul_le_mul_of_nonneg_left logH (by norm_num : (0:ℝ) ≤ 4))) (show 0 ≤ 2*K*(Y:ℝ)*H by positivity)
  have sqrt3 : Real.sqrt (3*(Y:ℝ)) ≤ 2*Real.sqrt Y := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    gcongr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have bound₂ := mul_le_mul sqrt3 ((scale 3 (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left logS (by norm_num : (0:ℝ) ≤ 4))) (sq_nonneg _) (by positivity)
  have bound₃ := mul_le_mul_of_nonneg_left bound₂ (show 0 ≤ 4*(H:ℝ)^2 by positivity)
  have hsq := Real.sq_sqrt hypos.le
  change variance Y H ≤ (8*K+32) * (Y:ℝ) * (H:ℝ)^2 * L
  apply (hk Y H hY hH).trans
  calc
    _ ≤ (2*K*(Y:ℝ)*H)*(4*((H:ℝ)*L)) + 4*(H:ℝ)^2*((2*Real.sqrt Y)*(4*(Real.sqrt Y * L))) := by
      nlinarith only [bound₁, bound₃]
    _ = _ := by linear_combination (32*(H:ℝ)^2*L) * hsq

end GMV

theorem Conjectures.Goldbach.SynthGm24ShortIntervalPntL2Variance2over15 : (letI := Classical.propDecidable;
∀ (δ A : ℝ), 0 < δ → 0 < A →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (Y H : ℕ), 16 ≤ Y → 1 ≤ H → H ≤ Y →
      ((Y : ℝ) ^ (((2 : ℝ) / 15) + δ)) ≤ (H : ℝ) →
      let theta : ℕ → ℝ := fun u =>
        ∑ p ∈ (Finset.Icc 2 u).filter Nat.Prime, Real.log (p : ℝ);
      (∑ m ∈ Finset.Ico Y (2 * Y),
        ((theta (m + H) - theta m) - (H : ℝ)) ^ 2) ≤
        C * (Y : ℝ) * ((H : ℝ) ^ 2) * ((Real.log (Y : ℝ)) ^ (-A))) := by
  classical
  intro δ A hδ _
  obtain ⟨C,hC,hev⟩ := GMV.eventually_variance δ A hδ
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hev
  let weight (y h : ℕ) : ℝ := (y:ℝ) * (h:ℝ)^2 * Real.log (y:ℝ)^(-A)
  let ratio (y h : ℕ) := |GMV.variance y h / weight y h|
  let B := ∑ y ∈ Finset.range N, ∑ h ∈ Finset.range (y+1), ratio y h
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  refine ⟨C+B, by linarith, ?_⟩
  intro Y H hY hH hHY hlen
  have hy : (1:ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hL := Real.rpow_pos_of_pos (Real.log_pos hy) (-A)
  have hw : 0 < weight Y H := by dsimp [weight]; positivity
  have hmain : GMV.variance Y H ≤ (C+B)*weight Y H := by
    by_cases h : N ≤ Y
    · have ha := hN Y h H hHY hlen
      have hu := mul_le_mul_of_nonneg_right (show C ≤ C+B by linarith) hw.le
      dsimp [weight] at hu ⊢
      apply le_trans _ hu
      convert ha using 1; ring
    · have ht : ratio Y H ≤ B := by
        apply le_trans (Finset.single_le_sum (f := ratio Y) (fun h _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : H < Y+1)))
        exact Finset.single_le_sum (f := fun y => ∑ k ∈ Finset.range (y+1), ratio y k)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_range.mpr (by omega : Y < N))
      apply (div_le_iff₀ hw).mp
      exact (le_abs_self _).trans (ht.trans (by linarith))
  have agree (dec : DecidablePred Nat.Prime) (u : ℕ) :
      (∑ p ∈ @Finset.filter ℕ Nat.Prime dec (Finset.Icc 2 u), Real.log (p:ℝ)) = Chebyshev.theta u := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hp⟩
      exact ⟨⟨by omega,h₂⟩,hp⟩
    · rintro ⟨⟨_,h₂⟩,hp⟩
      exact ⟨⟨hp.two_le,h₂⟩,hp⟩
  dsimp only
  simp_rw [agree]
  convert hmain using 1 <;> first | rfl | (dsimp [weight]; ring)
