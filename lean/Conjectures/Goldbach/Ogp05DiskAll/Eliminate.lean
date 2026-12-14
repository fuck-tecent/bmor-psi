import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Disk

open Finset Filter Topology GaussianChen Real
open scoped Classical
noncomputable section
namespace GaussDisk


/- On one logarithmic band, the lattice estimate costs a constant
   times the reciprocal of the lower bound for both norms. -/
lemma reciprocal_band {S : Finset G} {p : G} (hp : p ≠ 0)
    {H : ℝ} (hh : 0 < H) (hp' : H ≤ N p)
    (hlo : ∀ z ∈ S, H ≤ N z)
    (hd : ∀ z ∈ S, ∀ w ∈ S, p ∣ z-w)
    (i : ℕ) :
    ∑ z ∈ S.filter (fun z => ⌊log (N z)⌋₊ = i), (N z)⁻¹ ≤ 141 / H := by
  let U := S.filter (fun z => ⌊log (N z)⌋₊ = i)
  change ∑ z ∈ U, _ ≤ _
  rcases U.eq_empty_or_nonempty with hu | ⟨y, hy⟩
  · rw [hu, sum_empty]; positivity
  let T := max H (exp i)
  have ht : H ≤ T := le_max_left _ _
  have hm : exp i ≤ T := le_max_right _ _
  have ht' : 0 < T := hh.trans_le ht
  have hy' := (mem_filter.mp hy).1
  have hlo' (z : G) (hz : z ∈ U) : T ≤ N z := by
    obtain ⟨hs, he⟩ := mem_filter.mp hz
    have hn := hlo z hs
    refine max_le hn ?_
    rw [← he]
    by_cases hz1 : 1 ≤ N z
    · exact (le_log_iff_exp_le (hh.trans_le hn)).mp (Nat.floor_le (log_nonneg hz1))
    · have : (1 : ℝ) ≤ H := by
        by_contra! h
        have hne : z ≠ 0 := fun e => by subst z; rw [N_zero] at hn; linarith
        exact hz1 (N_ge hne)
      exact (le_log_iff_exp_le (hh.trans_le hn)).mp (Nat.floor_le (log_nonneg (this.trans hn)))
  have hupper (z : G) (hz : z ∈ U) : N z ≤ 3*T := by
    obtain ⟨hs, he⟩ := mem_filter.mp hz
    have hn := hh.trans_le (hlo z hs)
    have h : N z < exp ((i : ℝ)+1) := by
      rw [← log_lt_iff_lt_exp hn, ← he]
      exact Nat.lt_floor_add_one _
    rw [exp_add] at h
    exact h.le.trans (by nlinarith [exp_one_lt_d9, exp_pos (i:ℝ)])
  have hu : U ⊆ coset (3*T) p y := fun z hz =>
    mem_coset.mpr ⟨hupper z hz, hd z (mem_filter.mp hz).1 y hy'⟩
  have hs := coset_le (by positivity : 0 ≤ 3*T) hp y
    (show 1 ≤ 3*T/H by rw [le_div_iff₀ hh]; linarith)
    (div_le_div_of_nonneg_left (by positivity) hh hp')
  calc
    _ ≤ ∑ _z ∈ U, T⁻¹ := sum_le_sum fun z hz => inv_anti₀ ht' (hlo' z hz)
    _ = (U.card : ℝ) * T⁻¹ := by simp
    _ ≤ (47*(3*T/H))*T⁻¹ := mul_le_mul_of_nonneg_right
        (le_trans (Nat.cast_le.mpr (card_le_card hu)) hs) (by positivity)
    _ = 141 / H := by field_simp; ring

lemma reciprocal_congruence {S : Finset G} {p : G} (hp : p ≠ 0)
    {H Y : ℝ} (hh : 0 < H) (hy : 1 ≤ Y) (hp' : H ≤ N p)
    (hlo : ∀ z ∈ S, H ≤ N z) (hhi : ∀ z ∈ S, N z ≤ Y)
    (hd : ∀ z ∈ S, ∀ w ∈ S, p ∣ z-w) :
    ∑ z ∈ S, (N z)⁻¹ ≤ 141 * (1 + log Y) / H := by
  let d := fun z => ⌊log (N z)⌋₊
  have him (z : G) (hz : z ∈ S) : d z ∈ range (⌊log Y⌋₊+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (log_le_log (hh.trans_le (hlo z hz)) (hhi z hz))))
  rw [← sum_fiberwise_of_maps_to him]
  refine (sum_le_sum (g := fun _ => 141/H)
    (fun i _ => reciprocal_band hp hh hp' hlo hd i)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
  have := Nat.floor_le (log_nonneg hy)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hh.le

theorem reciprocal_linear_congruence_sum (S : Finset G) (H Y : ℕ) (p A B : G)
    (hH : 0 < H) (hY : 1 ≤ Y) (hp : IsPrimaryPrime p) (hA : ¬ p ∣ A)
    (hp' : H ≤ gnorm p)
    (hlo : ∀ x ∈ S, H ≤ gnorm x) (hhi : ∀ x ∈ S, gnorm x ≤ Y)
    (hd : ∀ x ∈ S, p ∣ A*x+B) :
    ∑ x ∈ S, (gnorm x : ℝ)⁻¹ ≤ 141 * (1 + log Y) / (H : ℝ) := by
  simp only [← N_nat]
  refine reciprocal_congruence hp.2.ne_zero (by exact_mod_cast hH)
    (by exact_mod_cast hY) (by rw [N_nat]; exact_mod_cast hp') ?_ ?_ ?_
  · intro x hx
    rw [N_nat]; exact_mod_cast hlo x hx
  · intro x hx
    rw [N_nat]; exact_mod_cast hhi x hx
  · intro z hz w hw
    have he := dvd_sub (hd z hz) (hd w hw)
    rw [add_sub_add_right_eq_sub, ← mul_sub] at he
    exact (hp.2.dvd_or_dvd he).resolve_left hA
