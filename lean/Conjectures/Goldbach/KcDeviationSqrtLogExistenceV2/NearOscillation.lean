import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.NearPhase
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.NearLandau

open Finset

noncomputable section

namespace KcCriticalNear

private def jump (d : ℕ) (x : ℝ) := (x+1)^d-x^d

private theorem jump_eq (d : ℕ) (x : ℝ) :
    jump d x = ∑ i ∈ range d, (x+1)^i*x^(d-1-i) := by
  have h := geom_sum₂_mul (x+1) x d
  rwa [add_sub_cancel_left, mul_one, eq_comm] at h

private theorem jump_mono (d : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    jump d x ≤ jump d y := by
  rw [jump_eq, jump_eq]
  apply sum_le_sum
  intro i _
  have hy := hx.trans hxy
  gcongr

private theorem jump_bounds (d : ℕ) (hd : 1 ≤ d) (x : ℝ) (hx : 0 ≤ x) :
    x^(d-1) ≤ jump d x ∧ jump d x ≤ (d : ℝ)*(x+1)^(d-1) := by
  rw [jump_eq]
  constructor
  · have h := single_le_sum (s := range d) (f := fun i => (x+1)^i*x^(d-1-i))
      (fun i _ => by positivity) (mem_range.mpr (show 0 < d by omega))
    simpa only [pow_zero, one_mul, Nat.sub_zero] using h
  · calc
      _ ≤ ∑ _i ∈ range d, (x+1)^(d-1) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        have e : i+(d-1-i)=d-1 := by omega
        rw [← e, pow_add]
        rw [e]
        gcongr
        linarith
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]

private theorem wave_e (x : ℝ) : wave x = KcCriticalNearLandau.e x := by
  unfold wave KcCriticalNearLandau.e
  congr 1
  push_cast
  ring

private theorem abs_sum_sign (u k d : ℕ) (β : ℝ) :
    ‖∑ i ∈ range k, angular u d β i‖ =
      ‖∑ i ∈ range k, KcCriticalNearLandau.e
        (-|β| * ((u+1+i : ℕ) : ℝ)^d)‖ := by
  simp only [angular, wave_e]
  rcases le_total β 0 with h | h
  · rw [abs_of_nonpos h, neg_neg]
  · rw [abs_of_nonneg h]
    simp only [neg_mul, ← KcCriticalNearLandau.conj_e, ← map_sum, Complex.norm_conj]

theorem angular_sum_bound {u k d : ℕ} (hu : 2 ≤ u) (hk : k ≤ u+1) (hd : 1 ≤ d)
    {β : ℝ} (hβ : β ≠ 0) (hsize : |β| *d*(2*(u:ℝ)+2)^(d-1) ≤ 1/2) :
    ‖∑ i ∈ range k, angular u d β i‖ ≤ 2/(|β| *(u:ℝ)^(d-1)) := by
  let δ := |β| *(u:ℝ)^(d-1)
  have huR : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hkR : (k:ℝ) ≤ u+1 := by exact_mod_cast hk
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hb := abs_pos.mpr hβ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let φ := fun i : ℕ => -|β| *((u : ℝ)+k-i)^d
  have diff (i : ℕ) : φ (i+1)-φ i = |β| *jump d ((u:ℝ)+k-i-1) := by
    dsimp [φ,jump]
    push_cast
    rw [show (u:ℝ)+k-((i:ℝ)+1) = (u:ℝ)+k-i-1 by ring,
      sub_add_cancel]
    ring
  have inc (x : ℝ) (hx : u ≤ x) (hx' : x+1 ≤ 2*(u:ℝ)+2) :
      δ ≤ |β| *jump d x ∧ |β| *jump d x ≤ 1/2 := by
    have hx0 := (Nat.cast_nonneg u).trans hx
    obtain ⟨hlo,hhi⟩ := jump_bounds d hd x hx0
    refine ⟨mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _) hx _).trans hlo) hb.le, ?_⟩
    refine (mul_le_mul_of_nonneg_left hhi hb.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hx' _) (by positivity)).trans hsize
  have hδ1 := (inc (u:ℝ) le_rfl (by linarith)).1.trans (inc (u:ℝ) le_rfl (by linarith)).2
  have hl (i : ℕ) (hi : i+1 < k) :
      δ ≤ φ (i+1)-φ i ∧ φ (i+1)-φ i ≤ 1/2 := by
    have hi' : (i : ℝ)+1 ≤ k := by exact_mod_cast hi.le
    rw [diff]
    exact inc _ (by linarith) (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
  have HH := KcCriticalNearLandau.kusmin_landau φ k δ hδ hδ1
    (fun i hi => (hl i hi).1) (fun i hi => (hl i hi).2) (fun i hi => by
      rw [show i+2=i+1+1 by omega, diff (i+1), diff i]
      apply mul_le_mul_of_nonneg_left _ hb.le
      have hi' : (i:ℝ)+2 ≤ k := by exact_mod_cast hi.le
      push_cast
      apply jump_mono d <;> linarith)
  rw [abs_sum_sign, ← sum_range_reflect]
  convert HH using 2
  apply sum_congr rfl
  intro i hi
  congr 2
  have hi' := mem_range.mp hi
  have hj : (((u+1+(k-1-i) : ℕ)) : ℝ) = (u:ℝ)+k-i := by
    apply eq_sub_of_add_eq
    exact_mod_cast (show u+1+(k-1-i)+i=u+k by omega)
  rw [hj]

theorem inverseLog_sum_bound {u k d : ℕ} (hu : 2 ≤ u) (hk : k ≤ u+1) (hd : 1 ≤ d)
    {β : ℝ} (hβ : β ≠ 0) (hsize : |β| *d*(2*(u:ℝ)+2)^(d-1) ≤ 1/2) :
    ‖∑ i ∈ range k, (inverseLog u i : ℂ)*angular u d β i‖ ≤
      inverseLog u 0 * (2/(|β| *(u:ℝ)^(d-1))) := by
  let F := angular u d β
  let v := inverseLog u
  let B := 2/(|β| *(u:ℝ)^(d-1))
  have hp (j : ℕ) (hj : j ≤ k) : ‖∑ i ∈ range j, F i‖ ≤ B :=
    angular_sum_bound hu (hj.trans hk) hd hβ hsize
  have hl (i : ℕ) : 0 < Real.log ((u+1+i : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < u+1+i by omega))
  have hv (i : ℕ) : 0 ≤ v i := (inv_pos.mpr (hl i)).le
  have hm : Antitone v := by
    intro i j hij
    apply inv_anti₀ (hl i)
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show u+1+i ≤ u+1+j by omega)
  have h := sum_range_by_parts (fun i => (v i : ℂ)) F k
  simp only [smul_eq_mul] at h
  change ‖∑ i ∈ range k, (v i : ℂ)*F i‖ ≤ _
  rw [h]
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ v (k-1)*B + ∑ i ∈ range (k-1), (v i-v (i+1))*B := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv _)]
        exact mul_le_mul_of_nonneg_left (hp _ le_rfl) (hv _)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hm (Nat.le_succ _))), neg_sub]
        exact mul_le_mul_of_nonneg_left (hp _ (by omega)) (sub_nonneg.mpr (hm (Nat.le_succ _)))
    _ = _ := by rw [← sum_mul, sum_range_sub']; change _ = v 0*B; ring

end KcCriticalNear
