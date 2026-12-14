import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoScale

/- TwoSignalMean -/
section

/-! Moving a finite average of backward shifts onto the weight.
The support convention is the one used in TwoFourier. -/

namespace Lin2
open Finset
noncomputable section

def forward (L : ℕ) (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i ∈ Icc 1 L, W (n + jump i)

private lemma weighted_shift {N L : ℕ} {f : ℕ → ℝ} (hf : Small N f)
    (W : ℕ → ℝ) {i : ℕ} (hi : i ∈ Icc 1 L) :
    (∑ m ∈ Icc 1 (pad N L), W m * f (m - jump i)) =
      ∑ n ∈ Icc 1 N, f n * W (n + jump i) := by
  have hj : jump i ≤ 2 * 2 ^ L := by
    rw [jump, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hi).2)
  let S := (Icc 1 (pad N L)).filter (fun m => m - jump i ∈ Icc 1 N)
  have hS : (∑ m ∈ S, W m * f (m - jump i)) =
      ∑ m ∈ Icc 1 (pad N L), W m * f (m - jump i) := by
    refine sum_subset (filter_subset _ _) ?_
    intro m hm h
    have h' : m - jump i ∉ Icc 1 N := fun h' => h (mem_filter.mpr ⟨hm, h'⟩)
    rw [mem_Icc] at h'
    rcases show m - jump i = 0 ∨ N < m - jump i by omega with hz | hz
    · rw [hz, hf.1, mul_zero]
    · rw [hf.2 _ hz, mul_zero]
  rw [← hS]
  refine sum_bij' (fun m _ => m - jump i) (fun n _ => n + jump i) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hm => (mem_filter.mp hm).2
  · intro n hn
    refine mem_filter.mpr ⟨?_, by simpa using hn⟩
    rw [mem_Icc] at hn ⊢
    unfold pad
    omega
  · intro m hm
    have := mem_Icc.mp (mem_filter.mp hm).2
    omega
  · exact fun _ _ => Nat.add_sub_cancel _ _
  · intro m hm
    have := mem_Icc.mp (mem_filter.mp hm).2
    rw [Nat.sub_add_cancel (show jump i ≤ m by omega), mul_comm]

private lemma weighted_sum {N : ℕ} {f : ℕ → ℝ} (hf : Small N f)
    (W : ℕ → ℝ) (L : ℕ) :
    (∑ n ∈ Icc 1 (pad N L), weighted W L f n) =
      ∑ n ∈ Icc 1 N, f n * forward L W n := by
  simp only [weighted, P, forward, mul_left_comm _ (L : ℝ)⁻¹, ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := Icc 1 N)]
  exact sum_congr rfl fun _ hi => weighted_shift hf W hi

theorem weighted_mean {N : ℕ} {f : ℕ → ℝ} (hf : Small N f) (W : ℕ → ℝ) (L : ℕ) :
    mean N (pad N L) (weighted W L f) = mean N N (fun n => f n * forward L W n) := by
  rw [mean, mean, weighted_sum hf]

theorem signal_mean (W : ℕ → ℝ) (t : ℝ) (N L : ℕ) (hL : 0 < L) :
    mean N (cap N L) (signal W t N L) = mean N N (fun n => prime N n * forward L W n) := by
  let f := weighted W L (prime N)
  have hf : Small (pad N L) f := (small_prime N).weighted W L
  have hc : cap N L = pad (pad N L) L := by unfold cap pad; omega
  have hp : (∑ n ∈ Icc 1 (cap N L), P L f n) = ∑ n ∈ Icc 1 (pad N L), f n := by
    rw [hc]
    simpa [weighted, forward, hL.ne'] using weighted_sum hf (fun _ => 1) L
  have hs : (∑ n ∈ Icc 1 (pad N L), f n) = ∑ n ∈ Icc 1 (cap N L), f n := by
    refine sum_subset (Icc_subset_Icc le_rfl ?_) ?_
    · rw [hc]
      exact Nat.le_add_right _ _
    · intro n hn hn'
      rw [mem_Icc] at hn hn'
      exact hf.2 _ (by omega)
  rw [← weighted_mean (small_prime N) W L]
  change mean N (cap N L) (signed t L f) = mean N (pad N L) f
  simp only [mean, signed, sum_sub_distrib, ← mul_sum, hp, ← hs]
  ring

private lemma centered_period {D : ℕ} (hD : 0 < D) (g : ℕ → ℝ)
    (h : ∀ i, g (D + i) = g i) (hz : (∑ i ∈ range D, g i) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ i, |g i| ≤ C) (k : ℕ) :
    |∑ i ∈ range k, g i| ≤ D * C := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : D ≤ k
    · have h' := ih (k - D) (by omega)
      rw [← Nat.add_sub_of_le hk, sum_range_add, hz, zero_add]
      simpa only [h] using h'
    · calc
        _ ≤ ∑ i ∈ range k, C :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hg i)
        _ = k * C := by simp
        _ ≤ D * C := mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_ge hk) hC

private lemma forward_range (k : ℕ) (W : ℕ → ℝ) (n : ℕ) :
    forward k W n = (k : ℝ)⁻¹ * ∑ i ∈ range k, W (n + jump (1 + i)) := by
  rw [forward, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]

theorem forward_uniform {D : ℕ} (hD : 0 < D) (W : ℕ → ℝ)
    (h : ∀ i n : ℕ, W (n + jump (i+D)) = W (n + jump i)) (B : ℝ)
    (hb : ∀ n, |W n| ≤ B) (L : ℕ) (hL : 0 < L) (n : ℕ) :
    |forward L W n - forward D W n| ≤ 2 * D * B / L := by
  let f (i : ℕ) := W (n + jump (1 + i))
  let c := forward D W n
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hd : (D : ℝ) * c = ∑ i ∈ range D, f i := by
    rw [show c = _ from forward_range D W n, mul_inv_cancel_left₀ hD'.ne']
  have hc : |c| ≤ B := by
    rw [← mul_le_mul_iff_right₀ hD', ← abs_of_pos hD', ← abs_mul, hd, abs_of_pos hD']
    exact (abs_sum_le_sum_abs _ _).trans <| by
      simpa using (sum_le_sum (s := range D) (f := fun i => |f i|)
        (g := fun _ => B) fun i _ => hb _)
  have hp (i : ℕ) : f (D + i) - c = f i - c := by
    unfold f
    rw [show 1 + (D + i) = 1 + i + D by omega, h]
  have hz : (∑ i ∈ range D, (f i - c)) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hd, sub_self]
  have hg (i : ℕ) : |f i - c| ≤ 2 * B :=
    (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hb _) hc)
  have he := centered_period hD (fun i => f i - c) hp hz (by positivity) hg L
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at he
  rw [le_div_iff₀ hL', mul_comm, ← abs_of_pos hL', ← abs_mul, mul_sub,
    forward_range L, mul_inv_cancel_left₀ hL'.ne']
  simpa only [mul_left_comm (D : ℝ) 2 B, mul_assoc] using he

end
end Lin2

end

/- TwoPrimeMean -/
section

/-! Prime averages against a fixed periodic weight. The prime number theorem in
arithmetic progressions applies to each unit class. Only 2 and the prime divisors
of the period can change when passing to odd primes. -/

namespace Lin2
open Filter Finset
open scoped Topology
noncomputable section

def rowMean (H : ℕ) (W : ℕ → ℝ) : ℝ :=
  (H.totient : ℝ)⁻¹ * ∑ a ∈ range H, if a.Coprime H then W a else 0

private lemma unit_prime_limit {H : ℕ} (hH : 0 < H) (W : ℕ → ℝ) :
    Tendsto (fun N : ℕ => Real.log N / (N : ℝ) *
      ∑ p ∈ N.primesLE, if (p % H).Coprime H then W (p % H) else 0)
      atTop (𝓝 (rowMean H W)) := by
  let : NeZero H := ⟨hH.ne'⟩
  let U := fun a : ℕ => if a.Coprime H then W a else 0
  let S := fun (a N : ℕ) => (Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ a [MOD H])
  have hclasses (N : ℕ) : (∑ p ∈ N.primesLE, U (p % H)) =
      ∑ a ∈ range H, ((S a N).card : ℝ) * U a := by
    have hm : ∀ p ∈ N.primesLE, p % H ∈ range H :=
      fun p _ => mem_range.mpr (Nat.mod_lt p hH)
    rw [← sum_fiberwise_of_maps_to' hm U]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_const, nsmul_eq_mul, Nat.primesLE_eq_filter_Ioc_zero, filter_filter]
    simp only [S, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha)]
  change Tendsto (fun N : ℕ => Real.log N / (N : ℝ) * ∑ p ∈ N.primesLE, U (p % H))
    atTop (𝓝 ((H.totient : ℝ)⁻¹ * ∑ a ∈ range H, U a))
  simp_rw [hclasses, mul_sum]
  refine tendsto_finsetSum _ fun a _ => ?_
  by_cases ha : a.Coprime H
  · have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine (h.mul_const (U a)).congr' (Eventually.of_forall fun N => ?_)
    simp only [Function.comp_apply, Nat.floor_natCast, S]
    ring
  · simp [U, ha]

private lemma odd_prime_sum (N : ℕ) (W : ℕ → ℝ) :
    mean N N (fun n => prime N n * W n) =
      Real.log N / (N : ℝ) * ∑ p ∈ N.primesLE, if Odd p then W p else 0 := by
  have hI : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [mean, hI, Nat.primesLE_eq_filter_Ioc_zero, sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [prime]
  have hle := (mem_Ioc.mp hp).2
  by_cases ho : Odd p <;> by_cases hpr : p.Prime <;> simp [hle, ho, hpr]
  ring

theorem prime_mean {H : ℕ} (hH : 0 < H) (W : ℕ → ℝ) (hw : Function.Periodic W H) :
    Tendsto (fun N => mean N N (fun n => prime N n * W n)) atTop (𝓝 (rowMean H W)) := by
  let U := fun p : ℕ => if (p % H).Coprime H then W (p % H) else 0
  let diff := fun p : ℕ => (if Odd p then W p else 0) - U p
  let E := ∑ p ∈ (H+2).primesLE, diff p
  have he (N : ℕ) (hN : H + 2 ≤ N) :
      (∑ p ∈ N.primesLE, U p) + E = ∑ p ∈ N.primesLE, if Odd p then W p else 0 := by
    have hsum : E = ∑ p ∈ N.primesLE, diff p := by
      refine sum_subset (Nat.primesLE_mono hN) fun p hp hn => ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hlt : H + 2 < p := lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
      have hc : (p % H).Coprime H := by
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec H p, Nat.gcd_comm,
          ← Nat.coprime_iff_gcd_eq_one, hpr.coprime_iff_not_dvd]
        exact fun hd => (by omega : H < p).not_ge (Nat.le_of_dvd hH hd)
      simp only [diff, ite_eq_left (hpr.odd_of_ne_two (by omega)), U,
        ite_eq_left hc, hw.map_mod_nat, sub_self]
    rw [hsum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => add_sub_cancel _ _
  have hsmall : Tendsto (fun N : ℕ => Real.log N / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.div_apply, Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (unit_prime_limit hH W).add (hsmall.mul_const E)
  rw [zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (H + 2)] with N hN
  rw [odd_prime_sum, ← mul_add, he N hN]

private lemma periodic_forward {H : ℕ} {W : ℕ → ℝ} (hw : Function.Periodic W H) (D : ℕ) :
    Function.Periodic (forward D W) H := by
  intro n
  rw [forward, forward]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [add_right_comm, hw]

theorem signal_limit {H D : ℕ} (hH : 0 < H) (hD : 0 < D) (W : ℕ → ℝ)
    (hw : Function.Periodic W H)
    (hp : ∀ i n : ℕ, W (n + jump (i+D)) = W (n + jump i)) (t : ℝ) :
    Tendsto (fun N => mean N (cap N (len N)) (signal W t N (len N)))
      atTop (𝓝 (rowMean H (forward D W))) := by
  let B := ∑ a ∈ range H, |W a|
  have hb (n : ℕ) : |W n| ≤ B := by
    rw [← hw.map_mod_nat n]
    exact single_le_sum (f := fun a => |W a|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.mod_lt n hH))
  have hscale : Tendsto (fun N => 2 * D * B / (len N : ℝ)) atTop (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp len_grows).const_div_atTop _
  have hbound := hscale.mul (prime_mean hH (fun _ => 1) fun _ => rfl)
  rw [zero_mul] at hbound
  refine tendsto_of_tendsto_of_dist (prime_mean hH _ (periodic_forward hw D))
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbound)
  filter_upwards [len_grows.eventually (eventually_gt_atTop 0)] with N hL
  rw [signal_mean W t N (len N) hL, Real.dist_eq, abs_sub_comm]
  unfold mean
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (N : ℝ)),
    mul_left_comm (2 * D * B / (len N : ℝ)), mul_sum (s := Icc 1 N)
      (a := 2 * D * B / (len N : ℝ))]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine sum_le_sum fun n _ => ?_
  have hn : 0 ≤ prime N n := by
    unfold prime
    split
    · exact div_nonneg (Real.log_natCast_nonneg N) (by norm_num)
    · exact le_rfl
  rw [← mul_sub, abs_mul, abs_of_nonneg hn, mul_one, mul_comm _ (prime N n)]
  exact mul_le_mul_of_nonneg_left (forward_uniform hD W hp B hb (len N) hL n) hn

end
end Lin2

end
