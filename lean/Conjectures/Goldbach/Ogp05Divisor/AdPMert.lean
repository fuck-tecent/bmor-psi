import Conjectures.Goldbach.Ogp05Divisor.AdBase
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT

open Finset GaussDisk GaussianChen Real Filter
open scoped Classical
noncomputable section
namespace Dv05Aux

theorem p_mert : ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T →
    |(∑ p ∈ gPrimaryPrimes ⌊T⌋₊, 1/N p) - log (log T)| ≤ K := by
  obtain ⟨C,hC,h⟩ := gMertens_sum_inv_error
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C/log 2 + |log (log 2)| + log 2,by positivity,?_⟩
  intro T ht
  let n := ⌊T⌋₊ + 1
  have hn : T < (n:ℝ) := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
  have hn' : 2 ≤ n := by exact_mod_cast (ht.trans hn.le)
  have hnt : (n:ℝ) ≤ T^2 := by
    dsimp [n]
    push_cast
    nlinarith [Nat.floor_le (by linarith : 0 ≤ T)]
  have ht' := log_pos (by linarith : 1 < T)
  have hn'' := log_pos (by linarith : 1 < (n:ℝ))
  have hlo := log_le_log ht' (log_le_log (by linarith : 0 < T) hn.le)
  have hhi := log_le_log hn'' (log_le_log (by linarith : 0 < (n:ℝ)) hnt)
  rw [log_pow,Nat.cast_ofNat,log_mul (by norm_num) ht'.ne'] at hhi
  have hm := h 2 n le_rfl hn'
  push_cast at hm
  rw [log_div hn''.ne' hl.ne'] at hm
  have he : gPrimaryPrimes ⌊T⌋₊ = gPrimeAnnulus 2 n := by
    ext p
    exact ⟨fun h => mem_filter.mpr ⟨h,gnorm_prime_ge_two (mem_gPrimaryPrimes.mp h).1.2⟩,
      fun h => (mem_filter.mp h).1⟩
  rw [he]
  simp only [N_nat]
  rw [abs_le] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2,hlo,hhi,hl,le_abs_self (log (log 2)),
    neg_le_abs (log (log 2))]

theorem p_v_lim : Tendsto V atTop atTop :=
  (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

theorem p_y_event : ∀ᶠ X : ℕ in atTop,
    2 ≤ (X:ℝ) ∧ 1 ≤ log (V X) ∧ 2 ≤ y X ∧ y X ≤ (X:ℝ) ∧
    log (log (y X)) = V X - (log 10000 + log (V X)) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    p_v_lim.eventually (eventually_ge_atTop 10000),
    p_v_lim.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h] with X hx hv hl hh
  have hx' := log_pos (by linarith : 1 < (X:ℝ))
  have hX : 0 < (X:ℝ) := by linarith
  have hv' : 0 < V X := by linarith
  have hv2 : V X ^ 2 ≤ log X := by
    change ‖log (log X) ^ (2:ℝ)‖ ≤ 1 * ‖log X ^ (1:ℝ)‖ at hh
    rw [Real.rpow_two,Real.rpow_one,one_mul,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hx'.le] at hh
    exact hh
  have hlog : log (y X) = log X / (10000 * V X) := by
    rw [y,log_rpow hX,one_div,mul_comm,div_eq_mul_inv]
  refine ⟨hx,hl,?_,?_,?_⟩
  · have hL : 1 ≤ log (y X) := by
      rw [hlog,le_div_iff₀ (by positivity)]
      nlinarith
    exact (log_le_log_iff (by norm_num) (show 0 < y X by unfold y; positivity)).mp
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
  · exact Real.rpow_le_self_of_one_le (by linarith : 1 ≤ (X:ℝ))
      ((div_le_iff₀ (by positivity : 0 < 10000 * V X)).mpr (by linarith))
  · rw [hlog,log_div hx'.ne' (by positivity),log_mul (by norm_num) hv'.ne']
    rfl

theorem mertens : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    |(∑ p ∈ P X, 1/N p) - V X| ≤ C * log (V X) ∧
    (∑ p ∈ P X, 1/N p) ≤ 2 * V X := by
  obtain ⟨K,hk,h⟩ := p_mert
  have ht := log_pos (by norm_num : (1:ℝ) < 10000)
  refine ⟨K+log 10000+1,by positivity,?_⟩
  filter_upwards [p_y_event,p_v_lim.eventually (eventually_ge_atTop K)] with X hv hK
  obtain ⟨_,hl,hy,_,he⟩ := hv
  have hh := h _ hy
  rw [abs_le,he] at hh
  unfold P
  rw [abs_le]
  have hc := mul_le_mul_of_nonneg_left hl (show 0 ≤ K+log 10000 by positivity)
  constructor
  · constructor <;> linarith
  · linarith

theorem p_complement : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    P X ⊆ gPrimaryPrimes (4*X) ∧
    (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p) ≤ C * log (V X) := by
  obtain ⟨K,hK,h⟩ := p_mert
  obtain ⟨C,hC,hm⟩ := mertens
  have hl := log_pos (by norm_num : (1:ℝ) < 3)
  refine ⟨K+log 3+C,by positivity,?_⟩
  filter_upwards [p_y_event,hm] with X hv hM
  obtain ⟨hx,hv',_,hy,_⟩ := hv
  have hs : P X ⊆ gPrimaryPrimes (4*X) := by
    have hxy : ⌊y X⌋₊ ≤ X := (Nat.floor_mono hy).trans_eq (Nat.floor_natCast X)
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_gPrimaryPrimes.mp hp
    exact mem_gPrimaryPrimes.mpr ⟨hp,hp'.trans (hxy.trans (by omega))⟩
  refine ⟨hs,?_⟩
  rw [sum_sdiff_eq_sub hs]
  have h4 := (abs_le.mp (h ((4*X:ℕ):ℝ) (by push_cast; linarith))).2
  rw [Nat.floor_natCast] at h4
  push_cast at h4
  have hp := log_pos (by linarith : 1 < (X:ℝ))
  have hlog : log (4*(X:ℝ)) ≤ 3*log X := by
    have hu := log_le_log (by norm_num : (0:ℝ) < 2) hx
    rw [log_mul (by norm_num) (by linarith),
      show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
    linarith
  have hi := log_le_log (log_pos (by linarith : 1 < 4*(X:ℝ))) hlog
  rw [log_mul (by norm_num) hp.ne'] at hi
  change log (log (4*(X:ℝ))) ≤ log 3 + V X at hi
  linarith only [h4,hi,(abs_le.mp hM.1).1,
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ K+log 3 by positivity)]

end Dv05Aux
