import Conjectures.Goldbach.Ogp05Divisor.DvMid
import Conjectures.Goldbach.Ogp05Divisor.DvPBasic
import Conjectures.Goldbach.Ogp05Divisor.AdPTail

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05.MidOmission

lemma val_sum (z : G) (hz : z ≠ 0) :
    omega z = ∑ p ∈ gPrimeFactors z, gVal z p := by
  have hs : gPrimeFactors z ⊆ gPrimaryPrimes (gnorm z) := by
    intro p hp
    obtain ⟨_,hp,hd⟩ := mem_gPrimeFactors.mp hp
    exact mem_gPrimaryPrimes.mpr ⟨hp,gnorm_le_of_dvd hz hd⟩
  rw [p_omega_eq hz le_rfl]
  exact (sum_subset hs fun p hp hnot =>
    gVal_eq_zero_of_not_mem hz (mem_gPrimaryPrimes.mp hp).1 hnot).symm

lemma B2_est (X : ℕ) (z : G) (hz : z ≠ 0) :
    B2 z ≤ omega z ∧ 2 * small X z ≤ B2 z + omega z := by
  rw [val_sum z hz,B2]
  constructor
  · exact sum_le_sum fun p _ => b_le _
  have hcard : small X z ≤ (gPrimeFactors z).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact mem_gPrimeFactors.mpr ⟨hz,(mem_gPrimaryPrimes.mp hp).1,hd⟩
  apply (Nat.mul_le_mul_left _ hcard).trans
  rw [←sum_add_distrib, mul_comm,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hp,hd⟩ := mem_gPrimeFactors.mp hp
  have hval := (gVal_pos_iff hz hp.2).mpr hd
  by_cases h : gVal z p = 1
  · rw [h,b_one]
  omega

def extra (k : ℕ) (z : G) : ℝ := ∑ p ∈ primes k, p_hit p z

lemma extra_nn (k : ℕ) (z : G) : 0 ≤ extra k z := by
  apply sum_nonneg
  intros
  unfold p_hit
  split <;> norm_num

lemma count_est (X k : ℕ) (z : G) :
    midCount X k z ≤ small X z ∧
    (small X z : ℝ) ≤ midCount X k z + extra k z := by
  let H := (primes k).filter fun p => p ∣ z
  have he : extra k z = (H.card : ℝ) := by
    simp only [extra,H,p_hit,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  constructor
  · exact card_le_card (filter_subset_filter _ sdiff_subset)
  have hs : (P X).filter (fun p => p ∣ z) ⊆ ((mid X k).filter fun p => p ∣ z) ∪ H := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    by_cases h : p ∈ primes k
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hd⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,h⟩,hd⟩)
  unfold small midCount
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

lemma diff_est (X k : ℕ) (z : G) (hz : z ≠ 0) :
    |(B2 z:ℝ) - midCount X k z| ≤ p_rest X z + extra k z := by
  obtain ⟨h1,h2⟩ := B2_est X z hz
  obtain ⟨h3,h4⟩ := count_est X k z
  unfold p_rest
  rw [abs_le]
  have hr1 : (B2 z:ℝ) ≤ omega z := by exact_mod_cast h1
  have hr2 : 2 * (small X z:ℝ) ≤ B2 z + (omega z:ℝ) := by exact_mod_cast h2
  have hr3 : (midCount X k z:ℝ) ≤ small X z := by exact_mod_cast h3
  constructor <;> linarith only [hr1,hr2,hr3,h4,extra_nn k z]

-- Adapt the omitted prime and prime power estimates of Dv05Aux.p_loc and Dv05Aux.tail.
lemma point (X k : ℕ) (t : ℝ) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    ‖phase (t * ((B2 (As05.Z w + 1) : ℝ) - (B2 (As05.Z w) : ℝ))) -
      osc X k t (As05.Z w)‖ ≤
      2*|t| *((p_rest X (As05.Z w + 1) + extra k (As05.Z w + 1)) +
        (p_rest X (As05.Z w) + extra k (As05.Z w))) := by
  unfold osc
  refine (p_phase _ _).trans ?_
  rw [← mul_sub,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add
    (diff_est X k _ (As05.in_S.mp hw).2.2) (diff_est X k _ (As05.in_S.mp hw).2.1))

lemma extra_mean (M k : ℕ) :
    (∑ z ∈ p_ball M, extra k z) ≤
      47 * M * (∑ p ∈ gPrimaryPrimes k, 1 / N p) := by
  unfold extra primes
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun p hp => p_hit_sum _ (mem_gPrimaryPrimes.mp hp).1.2.ne_zero

lemma extra_cost : ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℕ in atTop,
    (∑ p ∈ gPrimaryPrimes ⌈V X⌉₊, 1 / N p) ≤ K * log (V X) := by
  obtain ⟨K,hK,hM⟩ := p_mert
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [p_v_lim.eventually (eventually_ge_atTop 2),p_y_event] with X hv hy
  let k := ⌈V X⌉₊
  have hk : 2 ≤ (k:ℝ) := hv.trans (Nat.le_ceil _)
  have hbound : (k:ℝ) ≤ (V X)^2 := by
    have hku : (k:ℝ) < V X + 1 := Nat.ceil_lt_add_one (by linarith)
    nlinarith
  have hh := (abs_le.mp (hM k hk)).2
  rw [Nat.floor_natCast] at hh
  have hlog := log_le_sub_one_of_pos (Real.log_pos (by linarith : 1 < (k:ℝ)))
  have hmul := Real.log_le_log (by linarith : 0 < (k:ℝ)) hbound
  rw [Real.log_pow,Nat.cast_ofNat] at hmul
  change (∑ p ∈ gPrimaryPrimes k, 1/N p) ≤ _
  nlinarith only [hh,hlog,hmul,mul_le_mul_of_nonneg_left hy.2.1 hK.le]

lemma pull (X k : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (f : ℤ × ℤ → G) (hf : Function.Injective f)
    (hg : ∀ w ∈ As05.S X, f w ∈ p_ball (4*X)) :
    (∑ w ∈ As05.S X, (p_rest X (f w) + extra k (f w))) ≤
      47 * (↑(4*X:ℕ):ℝ) * (((∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1 / N p) + 1) +
        (∑ p ∈ gPrimaryPrimes k, 1 / N p)) := by
  rw [sum_add_distrib,mul_add]
  apply add_le_add ((p_pull X hP f hf hg).trans (p_mean X hP))
  rw [← sum_image (f:=extra k) hf.injOn]
  exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg)
    (fun _ _ _ => extra_nn _ _)).trans (extra_mean _ _)

end Dv05.MidOmission

namespace Dv05
open MidOmission

theorem osc_cost : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    (∑ w ∈ As05.S X, ‖phase (t * ((B2 (As05.Z w + 1) : ℝ) - (B2 (As05.Z w) : ℝ))) -
      osc X ⌈V X⌉₊ t (As05.Z w)‖) ≤ C * ((As05.S X).card:ℝ) * |t| * log (V X) := by
  obtain ⟨C,hc,h⟩ := p_complement
  obtain ⟨K,hK,hk⟩ := extra_cost
  refine ⟨752*(C+1+K),by positivity,?_⟩
  filter_upwards [h,hk,p_y_event,eventually_ge_atTop 10000] with X hx hM hv hg t
  have hX : 1 ≤ (X:ℝ) := by linarith [hv.1]
  have hS := As05.S_lower hg
  have hl := hv.2.1
  have hm : 47 * (↑(4*X:ℕ):ℝ) * (((∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1 / N p) + 1) +
        (∑ p ∈ gPrimaryPrimes ⌈V X⌉₊, 1 / N p)) ≤
      188 * (As05.S X).card * ((C+1+K)*log (V X)) := by
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_left
      (show ((∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p)+1) +
        (∑ p ∈ gPrimaryPrimes ⌈V X⌉₊, 1 / N p) ≤ (C+1+K)*log (V X)
        by linarith only [hx.2,hl,hM]) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₁ := (pull X _ hx.1 As05.Z As05.Z_inj (fun _ hw => (p_in X hX hw).1)).trans hm
  have h₂ := (pull X _ hx.1 (fun w => As05.Z w + 1)
    (fun _ _ h => As05.Z_inj (add_right_cancel h)) (fun _ hw => (p_in X hX hw).2)).trans hm
  apply (sum_le_sum fun _ hw => point X ⌈V X⌉₊ t hw).trans
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity : 0 ≤ 2*|t|)).trans_eq ?_
  ring

end Dv05
