import Conjectures.Goldbach.Ogp02GowersShort.Progressions
import Conjectures.Goldbach.Ogp02GowersShort.Global

noncomputable section
namespace OGPWindow.Arc
open Finset
open scoped Classical

theorem phase_int (a : ℤ) : addPhase (a:ℝ) = 1 := by
  unfold addPhase
  have h := Complex.exp_int_mul_two_pi_mul_I a
  rw [← h]
  congr 1
  push_cast
  ring

theorem phase_diff (x y : ℝ) : ‖addPhase (x+y) - addPhase x‖ ≤ 16 * |y| := by
  rw [phase_add, ← mul_sub_one, norm_mul, phase_norm, one_mul]
  let z : ℂ := ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 8 * |y| := by
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  rcases le_or_gt ‖z‖ 1 with hl | hl
  · apply (Complex.norm_exp_sub_one_le hl).trans
    linarith
  · apply (norm_sub_le _ _).trans
    rw [phase_norm,norm_one]
    linarith

theorem rat_phase (a : ℤ) {q : ℕ} (hq : 0 < q) (u i : ℕ) :
    addPhase ((a:ℝ)/q * ((u+i*q : ℕ):ℝ)) = addPhase ((a:ℝ)/q * u) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h : (a:ℝ)/q * ((u+i*q:ℕ):ℝ) = a/q * u + ((a*i:ℤ):ℝ) := by
    push_cast
    field_simp
  rw [h,phase_add,phase_int,mul_one]

theorem fiber_sum (f : ℕ → ℂ) (a : ℤ) {q N j : ℕ}
    (hq : 0 < q) (hj : j < q) (hN : j < N) :
    let k := (N-1-j)/q + 1
    (∑ n ∈ (range N).filter (fun n => Nat.mod n q = j),
      f (n+1) * addPhase ((a:ℝ)/q * ((n+1:ℕ):ℝ))) =
      (∑ i ∈ range k, f (j+1+i*q)) * addPhase ((a:ℝ)/q * ((j+1:ℕ):ℝ)) := by
  intro k
  rw [sum_mul]
  symm
  refine sum_nbij' (fun i => j+i*q) (fun n => n/q) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hle : i ≤ (N-1-j)/q := Nat.le_of_lt_succ (mem_range.mp hi)
    have hh := (Nat.le_div_iff_mul_le hq).mp hle
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    exact (Nat.add_mul_mod_self_right j i q).trans (Nat.mod_eq_of_lt hj)
  · intro n hn
    obtain ⟨hn,hj'⟩ := mem_filter.mp hn
    have := mem_range.mp hn
    have hdiv := Nat.div_add_mod n q
    change n % q = j at hj'
    rw [hj', mul_comm] at hdiv
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr (by omega)))
  · intro i _
    rw [mul_comm i q, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hj, zero_add]
  · intro n hn
    obtain ⟨_,hm⟩ := mem_filter.mp hn
    rw [← hm,mul_comm (n/q)]
    exact Nat.mod_add_div n q
  · intro i _
    rw [show j+i*q+1 = j+1+i*q by omega,rat_phase a hq]

theorem rational_bound {X : ℕ} {Y : ℝ} {f : ℕ → ℂ} (hY : 0 < Y)
    (hsmall : ¬ LargeAP X f Y) (a : ℤ) {q : ℕ} (hq : 1 ≤ q) {N : ℕ} (hN : N ≤ X) :
    ‖∑ n ∈ range N, f (n+1) * addPhase ((a:ℝ)/q * ((n+1:ℕ):ℝ))‖ ≤ q * ((X:ℝ)/Y) := by
  have hmap : ∀ i ∈ range N, Nat.mod i q ∈ range q :=
    fun i _ => mem_range.mpr (Nat.mod_lt i hq)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range q, (X:ℝ)/Y := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      by_cases hjN : j < N
      · rw [fiber_sum f a hq hj' hjN, norm_mul, phase_norm, mul_one]
        apply le_of_not_gt
        intro hbig
        apply hsmall
        refine ⟨j+1,q,(N-1-j)/q+1, Nat.succ_pos _,hq,Nat.succ_pos _,?_,hbig.le⟩
        rw [Nat.add_sub_cancel, mul_comm _ q]
        have hv := Nat.mul_div_le (N-1-j) q
        omega
      · have he : (range N).filter (fun i => Nat.mod i q = j) = ∅ := by
          refine eq_empty_of_forall_notMem fun i hi => ?_
          obtain ⟨hi,he⟩ := mem_filter.mp hi
          have hh := mem_range.mp hi
          have hl : Nat.mod i q < N := (Nat.mod_le i q).trans_lt hh
          rw [he] at hl
          exact hjN hl
        rw [he,sum_empty,norm_zero]
        positivity
    _ = _ := by simp

theorem major_bound {X : ℕ} {Y : ℝ} {f : ℕ → ℂ} (hY : 0 < Y)
    (hsmall : ¬ LargeAP X f Y) (a : ℤ) {q : ℕ} (hq : 1 ≤ q) (α : ℝ) :
    ‖linearSum X f α‖ ≤ (1 + X * (16 * |α - (a:ℝ)/q|)) * (q * ((X:ℝ)/Y)) := by
  let β := α - (a:ℝ)/q
  let A := fun j : ℕ => addPhase (β * (j+1:ℕ))
  let g := fun j : ℕ => f (j+1) * addPhase ((a:ℝ)/q * ((j+1:ℕ):ℝ))
  have hsum : linearSum X f α = ∑ j ∈ range X, A j * g j := by
    unfold linearSum
    rw [reindex]
    refine sum_congr rfl fun j _ => ?_
    have he : α * ((j+1:ℕ):ℝ) = β * ((j+1:ℕ):ℝ) + (a:ℝ)/q * ((j+1:ℕ):ℝ) := by
      unfold β
      ring
    unfold A g
    rw [he,phase_add]
    ring
  rw [hsum]
  refine block_abel_bound A g X (by norm_num) (by positivity) (by positivity)
    (phase_norm _).le ?_ (fun _ hn => rational_bound hY hsmall a hq hn)
  intro i _
  unfold A
  rw [Nat.cast_succ (i+1), mul_add, mul_one]
  exact phase_diff _ β

theorem major_at_scale {X : ℕ} {f : ℕ → ℂ} {α R : ℝ} (hx : 16 ≤ X) (hr : 10000 ≤ R)
    (hlarge : 17 * X / R < ‖linearSum X f α‖) {q : ℕ} (hq : 1 ≤ q) (hqR : (q:ℝ) ≤ R^5)
    (a : ℤ) (hb : |α - (a:ℝ)/q| ≤ R^5 / ((X:ℝ)/R)) :
    LargeAP X f (R^12) := by
  have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hR0 : 0 < R := by linarith
  have hr1 : 1 ≤ R^6 := one_le_pow₀ (by linarith)
  by_contra hs
  have hh : 1 + X * (16 * |α - (a:ℝ)/q|) ≤ 17 * R^6 := by
    have he := mul_le_mul_of_nonneg_left hb hX0.le
    have heq : (X:ℝ) * (R^5 / ((X:ℝ)/R)) = R^6 := by field_simp
    rw [heq] at he
    linarith
  apply hlarge.not_ge
  apply (major_bound (by positivity) hs a hq α).trans
  calc
    _ ≤ 17 * R^6 * (R^5 * ((X:ℝ)/R^12)) := by
      exact mul_le_mul hh (mul_le_mul_of_nonneg_right hqR (by positivity)) (by positivity) (by positivity)
    _ = _ := by field_simp

end OGPWindow.Arc
