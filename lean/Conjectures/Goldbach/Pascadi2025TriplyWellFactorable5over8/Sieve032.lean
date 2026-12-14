import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve024
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SieveGh012

-- Fixed-residue adaptation of PrimeTypeI.
/-!
Type I at the shift by two, adapted from the .565 Goldbach proof in
WeakChenLi2026S1SieveLower/Distribution/Identity.lean, Apache-2.0.
The cutoff for the long increasing factor is .582. The residue and
the endpoint of the source interval are independent.
-/

noncomputable section
namespace DistributionSieve.Prime

open ArithmeticFunction Filter Finset
open Goldbach.Dyadic2k.HighModulus

def smoothCut (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (582/1000 : ℝ)⌋₊

def shortSmooth (H : ℕ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ smoothCut H then A n else 0, by simp⟩

def longSmooth (H : ℕ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ smoothCut H then 0 else A n, by simp⟩

theorem shortSmooth_add_longSmooth (H : ℕ) (A : ArithmeticFunction ℝ) :
    shortSmooth H A + longSmooth H A = A := by
  ext n
  rw [add_apply]
  change (if n ≤ smoothCut H then A n else 0) + (if n ≤ smoothCut H then 0 else A n) = A n
  by_cases h : n ≤ smoothCut H <;> simp [h]

theorem longSmooth_apply (H n : ℕ) (A : ArithmeticFunction ℝ) :
    longSmooth H A n = if n ≤ smoothCut H then 0 else A n := rfl

def centered (L q : ℕ) (F : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ (Ico 1 L).filter Odd, F n * hbKernel (residue q) q n

def cutoffKernel (L q n : ℕ) : ℝ :=
  if n < L then r3OddKernel (residue q) q n else 0

theorem centered_eq_cutoff (L q : ℕ) (F : ArithmeticFunction ℝ) :
    centered L q F = ∑ n ∈ Ioc 0 L, F n * cutoffKernel L q n := by
  unfold centered cutoffKernel r3OddKernel
  simp only [mul_ite, mul_zero, ← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Ico, mem_Ioc, Nat.odd_iff]
  omega

theorem centered_mul (L q : ℕ) (B A : ArithmeticFunction ℝ) :
    centered L q (B*A) =
      ∑ u ∈ Ioc 0 L, ∑ v ∈ Ioc 0 L, B u * A v * cutoffKernel L q (u*v) := by
  rw [centered_eq_cutoff]
  exact hb_unfold L B A _ (fun n hn => by simp [cutoffKernel, not_lt.mpr hn.le])

private theorem residue_even (q : ℕ) : Even (residue q) := by
  exact ⟨q-1, by unfold residue; omega⟩

private theorem longSmooth_mono (H : ℕ) {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    Monotone (longSmooth H A) := by
  intro m n h
  simp only [longSmooth_apply]
  have hn := ha.1 (Nat.zero_le n)
  simp only [ArithmeticFunction.map_zero] at hn
  split <;> split
  · exact le_rfl
  · exact hn
  · omega
  · exact ha.1 h

private theorem longSmooth_interval {H L q u : ℕ} (hLH : L ≤ H) (hq : Odd q) (hu : 0 < u)
    {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    |∑ x ∈ Ioc 0 L, longSmooth H A x * cutoffKernel L q (u*x)| ≤ 4 * (1 + Real.log H) := by
  let B := (L-1) / u
  have hB : B ≤ L := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hm := longSmooth_mono H ha
  have hl : longSmooth H A B ≤ 1 + Real.log H := by
    refine (hm (hB.trans hLH)).trans ?_
    rw [longSmooth_apply]
    split
    · linarith [Real.log_natCast_nonneg H]
    · exact ha.2 H
  by_cases hL : 0 < L
  · have he : (∑ x ∈ Ioc 0 L, longSmooth H A x * cutoffKernel L q (u*x)) =
        (∑ x ∈ range (B+1), longSmooth H A x * r3OddKernel (residue q) q (u*x)) := by
      have hs : Ioc 0 B ⊆ Ioc 0 L := Ioc_subset_Ioc_right hB
      have ht : Ioc 0 B ⊆ range (B+1) := fun x hx =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hx).2)
      have hxB (x : ℕ) : x ≤ B ↔ u*x < L := by
        unfold B
        rw [Nat.le_div_iff_mul_le hu, Nat.mul_comm]
        omega
      rw [← sum_subset hs, ← sum_subset ht]
      · apply sum_congr rfl
        intro x hx
        simp [cutoffKernel, (hxB x).1 (mem_Ioc.mp hx).2]
      · intro x hx hx'
        have h0 : x = 0 := by
          simp only [mem_Ioc, mem_range] at hx hx'
          omega
        simp [h0]
      · intro x hx hx'
        have h : ¬ u*x < L := fun h => hx' (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,(hxB x).2 h⟩)
        simp [cutoffKernel,h]
    rw [he]
    exact (r3_abel_bound _ (fun x => r3OddKernel (residue q) q (u*x)) hm
      ArithmeticFunction.map_zero (fun N => r3_odd_kernel_prefix (residue_even q) hq
        (residue_coprime hq) N u) B).trans
        (mul_le_mul_of_nonneg_left hl (by norm_num))
  · have hz : L = 0 := by omega
    simp [hz]
    positivity

private def cofactorCut (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (418/1000 : ℝ)⌋₊

private theorem longSmooth_vanish {H L u : ℕ} (hH : 0 < H) (hLH : L ≤ H)
    (hu : cofactorCut H < u) (q x : ℕ) (A : ArithmeticFunction ℝ) :
    longSmooth H A x * cutoffKernel L q (u*x) = 0 := by
  rw [longSmooth_apply]
  split
  · exact zero_mul _
  next h =>
    have h₁ : (H:ℝ)^(418/1000 : ℝ) < u := Nat.lt_of_floor_lt hu
    have h₂ : (H:ℝ)^(582/1000 : ℝ) < x := Nat.lt_of_floor_lt (lt_of_not_ge h)
    have ht := (mul_le_mul_of_nonneg_right h₁.le (Real.rpow_nonneg (Nat.cast_nonneg H) _)).trans_lt
      (mul_lt_mul_of_pos_left h₂ (lt_trans (by positivity) h₁))
    rw [← Real.rpow_add (by positivity), show (418/1000 + 582/1000:ℝ) = 1 by norm_num,
      Real.rpow_one] at ht
    have hx : H < u*x := by exact_mod_cast ht
    simp [cutoffKernel,not_lt.mpr (hLH.trans hx.le)]

theorem typeI_pointwise {H L q : ℕ} (hH : 0 < H) (hLH : L ≤ H) (hq : Odd q)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor H B 2) :
    |centered L q (B * longSmooth H A)| ≤
      4 * (H:ℝ)^(418/1000 : ℝ) * (1+Real.log H)^5 := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hE : cofactorCut H ≤ H := by
    have h := Nat.floor_mono (Real.rpow_le_self_of_one_le hH' (show (418/1000:ℝ) ≤ 1 by norm_num))
    simpa [cofactorCut] using h
  let S := (Ioc 0 L).filter (fun u => u ≤ cofactorCut H)
  have hs : S ⊆ Ioc 0 L := filter_subset _ _
  have hs' : S ⊆ Ioc 0 (cofactorCut H) := fun _ hu =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩
  rw [centered_mul, ← sum_subset hs]
  · have hl := Real.log_natCast_nonneg H
    have ht (u : ℕ) (hu : u ∈ S) :
        |∑ x ∈ Ioc 0 L, B u * longSmooth H A x * cutoffKernel L q (u*x)| ≤
          (u.divisors.card : ℝ)^2 * (4 * (1 + Real.log H)^2) := by
      obtain ⟨hu,hu'⟩ := mem_Ioc.mp (hs' hu)
      simp only [mul_assoc, ← mul_sum]
      rw [abs_mul]
      refine (mul_le_mul (hb _ hu (hu'.trans hE))
        (longSmooth_interval hLH hq hu ha) (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
    rw [← sum_mul]
    have hd := (sum_le_sum_of_subset_of_nonneg hs' (fun n _ _ =>
      show 0 ≤ (n.divisors.card : ℝ)^2 by positivity)).trans
      (r3_divisor_moment hH 2 (ρ := 418/1000) (by norm_num) (by norm_num))
    refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
    norm_num
    ring
  · intro u hu hu'
    have h : cofactorCut H < u := lt_of_not_ge fun h => hu' (mem_filter.mpr ⟨hu,h⟩)
    refine sum_eq_zero fun x _ => ?_
    rw [mul_assoc, longSmooth_vanish hH hLH h q x A, mul_zero]

 
theorem typeI_saving (A J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, L ≤ H → ∀ (Q : Finset ℕ) (c : ℕ → ℝ),
      (∀ q ∈ Q, Odd q ∧ (q : ℝ) ≤ (H : ℝ)^(5815/10000 : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (J+1 : ℝ)*(q.divisors.card : ℝ)^J) →
      ∀ B F : ArithmeticFunction ℝ, R3Cofactor H B 2 → R3Increasing F →
      |weightedError Q c (fun q => centered L q (B * longSmooth H F))| ≤
        ε * ((H : ℝ) / Real.log H ^ A) := by
  let N : ℕ := (2^J - 1) + 5
  let K : ℝ := 4*(J+1:ℝ)
  have hK : 0 < K := by unfold K; positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlog.eventually_ge_atTop (1 : ℝ),
    ht.eventually (abl_eventually_logPower_mul_le_rpow (N+A) (C := K*2^N/ε)
      (by positivity) (η := 5/10000) (by norm_num))]
    with H hH hL ha L hLH Q c hQ hc B F hB hF
  have hL' : 1 ≤ Real.log H := hL
  have hl : 0 < Real.log H := zero_lt_one.trans_le hL'
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  have hu : Q ⊆ Ioc 0 ⌊(H : ℝ)^(5815/10000 : ℝ)⌋₊ :=
    fun q hq => mem_Ioc.mpr ⟨(hQ q hq).1.pos, Nat.le_floor (hQ q hq).2⟩
  have hm := (sum_le_sum_of_subset_of_nonneg hu
    (fun q _ _ => show 0 ≤ (q.divisors.card : ℝ)^J by positivity)).trans
    (r3_divisor_moment hH J (ρ := 5815/10000) (by norm_num) (by norm_num))
  have hA : (0 : ℝ) < Real.log H^A := pow_pos hl _
  have h₀ : 1 + Real.log H ≤ 2*Real.log H := by linarith
  unfold weightedError
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ Q, (q.divisors.card : ℝ)^J *
        (K*(H : ℝ)^(418/1000 : ℝ)*(1+Real.log H)^5) := by
      apply sum_le_sum
      intro q hq
      rw [abs_mul]
      exact (mul_le_mul (hc _ hq) (typeI_pointwise hH hLH (hQ _ hq).1 hF hB)
        (abs_nonneg _) (by positivity)).trans_eq (by unfold K; ring)
    _ ≤ (H : ℝ)^(5815/10000 : ℝ) * (1+Real.log H)^(2^J-1) *
        (K*(H : ℝ)^(418/1000 : ℝ)*(1+Real.log H)^5) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = K*(H : ℝ)^(9995/10000 : ℝ)*(1+Real.log H)^N := by
      rw [show (9995/10000 : ℝ) = 5815/10000 + 418/1000 by norm_num, Real.rpow_add hh]
      unfold N
      rw [pow_add]
      ring
    _ ≤ K*(H : ℝ)^(9995/10000 : ℝ)*(2*Real.log H)^N := by gcongr
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ hA]
      have hpay : (K*2^N/ε)*Real.log H^(N+A) ≤ (H : ℝ)^(5/10000 : ℝ) := ha
      have hpay' := mul_le_mul_of_nonneg_left hpay
        (show 0 ≤ ε*(H : ℝ)^(9995/10000 : ℝ) by positivity)
      convert hpay' using 1
      · rw [mul_pow, pow_add]
        field_simp <;> simp only [N, pow_add, mul_assoc]
      · rw [mul_assoc, ← Real.rpow_add hh,
          show (9995/10000 : ℝ) + 5/10000 = 1 by norm_num, Real.rpow_one]

end DistributionSieve.Prime
end
