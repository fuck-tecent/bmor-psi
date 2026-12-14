import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginSieve024

section PsLibPSieve032Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve032
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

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
        field_simp; simp only [N, pow_add, mul_assoc]
      · rw [mul_assoc, ← Real.rpow_add hh,
          show (9995/10000 : ℝ) + 5/10000 = 1 by norm_num, Real.rpow_one]

end DistributionSieve.Prime
end

end PsLibPSieve032Scope

section PsLibPSieve033Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve033
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PrimeHBParts.
/-!
The Heath-Brown tiles and grouped Siegel–Walfisz bounds are adapted from
Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Identity
(Goldbach-Proofs, Apache-2.0). The long-factor cutoff rises from .566 to
.582. The large factor guaranteed inside the chosen short group falls
from .144 to .138, still strictly above the .125 required for the
uniform Siegel–Walfisz estimate.
-/

open private Goldbach.Dyadic2k.HighModulus.r3_cells_mul
  from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part009

open private Goldbach.Dyadic2k.HighModulus.r3_group_rough_lower
  from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006
open DistributionSieve.Prime (smoothCut shortSmooth)

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def r3Walls582 (H W : ℕ) : Finset ℕ :=
  r3Wall H W (smoothCut H) ∪ r3Wall H W (Nat.sqrt H)

theorem r3_walls_card582 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ((r3Walls582 H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (abl_eventually_logPower_mul_le_rpow
    (P+2) (C := 2) (by norm_num) (η := 1/2) (by norm_num)), hL.eventually_ge_atTop 6,
    ht.eventually_gt_atTop 1] with H hH h6 hH'
  change 6 ≤ Real.log H at h6
  change 2*(Real.log H)^(P+2) ≤ (H:ℝ)^(1/2:ℝ) at hH
  have h1 : 1 ≤ Real.log H := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hρ : r3Rho H (P+2) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hC (C : ℕ) (hc : (H:ℝ)^(1/2:ℝ) < C + 1) : 1 ≤ r3Rho H (P+2) * C := by
    unfold r3Rho
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    linarith [one_le_pow₀ h1 (n := P+2)]
  have hc₁ := hC (smoothCut H) (lt_of_le_of_lt
    (Real.rpow_le_rpow_of_exponent_le hH'.le (show (1/2:ℝ) ≤ 582/1000 by norm_num))
    (Nat.lt_floor_add_one _))
  have hc₂ := hC (Nat.sqrt H) (by
    rw [← Real.sqrt_eq_rpow]
    exact Real.real_sqrt_lt_nat_sqrt_succ)
  have hu : ((r3Walls582 H (P+2)).card:ℝ) ≤
      ((r3Wall H (P+2) (smoothCut H)).card:ℝ) + (r3Wall H (P+2) (Nat.sqrt H)).card := by
    unfold r3Walls582
    exact_mod_cast card_union_le _ _
  refine (hu.trans (add_le_add (r3_wall_card_finite _ _ _ hρ hc₁)
    (r3_wall_card_finite _ _ _ hρ hc₂))).trans ?_
  unfold r3Rho
  rw [pow_add]
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) H)
    (show 0 ≤ (Real.log H)^2 - 32 by nlinarith)]

end
end Goldbach.Dyadic2k.HighModulus
end

section
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Finset
variable {ι : Type*} [DecidableEq ι]
theorem hbTwo_long_inner582 {s t : Finset ι} {a : ι → ℝ}
    (hc : s.card ≤ 4) (ht : t ⊆ s)
    (ha : ∀ i ∈ s, a i ≤ 582/1000)
    (hlo : 999 / 1000 ≤ ∑ i ∈ s, a i)
    (hmin : 333 / 1000 ≤ ∑ i ∈ t, a i) :
    ∃ i ∈ t, 138/1000 ≤ a i := by
  by_contra! h
  have h₀ : 0 < t.card := by
    by_contra! hh
    have : t = ∅ := card_eq_zero.mp (by omega)
    rw [this, sum_empty] at hmin
    norm_num at hmin
  have ht' : (∑ i ∈ t, a i) < (t.card : ℝ) * (138/1000) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_lt_sum_of_nonempty (card_pos.mp h₀) h)
  have hs : (∑ i ∈ s \ t, a i) ≤ ((s \ t).card : ℝ) * (582/1000) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := s \ t) (g := fun _ => (582/1000 : ℝ))
        (fun i hi => ha i (mem_sdiff.mp hi).1))
  have hc' : ((s \ t).card : ℝ) + (t.card : ℝ) ≤ 4 := by
    exact_mod_cast (show (s \ t).card + t.card ≤ 4 by rw [card_sdiff_add_card_eq_card ht]; exact hc)
  have ht₃ : 3 ≤ t.card := by
    by_contra! hh
    have ht₂ : (t.card : ℝ) ≤ 2 := by exact_mod_cast (show t.card ≤ 2 by omega)
    linarith only [ht₂, ht', hmin]
  have ht₃' : (3 : ℝ) ≤ t.card := by exact_mod_cast ht₃
  linarith only [ht', hs, hc', ht₃', hlo, sum_sdiff ht (f := a)]

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} [DecidableEq ι]
theorem r3_select582 {s : Finset ι} {a : ι → ℝ}
    (hc : s.card ≤ 4) (ha : ∀ i ∈ s, a i ≤ 582/1000)
    (hl : 99999/100000 ≤ ∑ i ∈ s, a i) :
    ∃ t ⊆ s, (∑ i ∈ s, a i)/3 ≤ (∑ i ∈ t, a i) ∧
      (∑ i ∈ t, a i) ≤ (∑ i ∈ s \ t, a i) ∧ ∃ j ∈ t, 138/1000 ≤ a j := by
  let L := (∑ i ∈ s, a i)/3
  have hm (t : Finset ι) (ht : t ⊆ s) (h : L ≤ ∑ i ∈ t, a i) :
      ∃ j ∈ t, 138/1000 ≤ a j :=
    hbTwo_long_inner582 hc ht ha (by linarith) (by unfold L at h; linarith)
  rcases exists_balanced_blocks_or_long_slot s a (L := L) (by unfold L; linarith)
      (by unfold L; linarith) with ⟨t,ht,h,_⟩ | ⟨i,hi,h⟩
  · obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
    rcases le_total (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i) with h'|h'
    · exact ⟨t,ht,h₁,h',hm t ht h₁⟩
    · exact ⟨s \ t,sdiff_subset,h₂,by rwa [Finset.sdiff_sdiff_eq_self ht],hm _ sdiff_subset h₂⟩
  · unfold L at h
    linarith [ha i hi]

theorem r3_group_finite582 {H : ℝ} (hH : 1 < H) (P : ℕ)
    (hp : 2*(Real.log H)^P ≤ H^(6/1000000:ℝ))
    {s : Finset ι} {S T : ι → ℝ} (hc : s.card ≤ 4)
    (hS : ∀ i ∈ s, 1 ≤ S i ∧ S i ≤ H^(1/1000000:ℝ))
    (hT : ∀ i ∈ s, 1 ≤ T i ∧ T i ≤ H^(582/1000:ℝ))
    (hl : H/(Real.log H)^P ≤ 2*(∏ i ∈ s, S i*T i))
    (hu : (∏ i ∈ s, S i*T i) ≤ H) :
    ∃ t ⊆ s, H^(33333/100000:ℝ) ≤ r3N₀ t T ∧ r3N₀ t T ≤ r3M₀ s t S T ∧
      r3N₀ t T ≤ H^(1/2:ℝ) ∧ ∃ j ∈ t, H^(138/1000:ℝ) ≤ T j := by
  have hH₀ := zero_lt_one.trans hH
  have hL := Real.log_pos hH
  let a := fun i => Real.log (T i) / Real.log H
  have ht (i : ι) (hi : i ∈ s) := zero_lt_one.trans_le (hT i hi).1
  have hpos (u : Finset ι) (hu : u ⊆ s) : 0 < ∏ i ∈ u, T i :=
    prod_pos (fun i hi => ht i (hu hi))
  have he (u : Finset ι) (hu : u ⊆ s) :
      (∑ i ∈ u, a i) = Real.log (∏ i ∈ u, T i) / Real.log H := by
    rw [Real.log_prod (fun i hi => (ht i (hu hi)).ne'),sum_div]
  have ha (i : ι) (hi : i ∈ s) : a i ≤ 582/1000 := by
    apply (div_le_iff₀ hL).mpr
    rw [← Real.log_rpow hH₀]
    exact Real.log_le_log (ht i hi) (hT _ hi).2
  have hr : 99999/100000 ≤ ∑ i ∈ s, a i := by
    rw [he _ Subset.rfl,le_div_iff₀ hL,← Real.log_rpow hH₀]
    exact Real.log_le_log (by positivity)
      (Goldbach.Dyadic2k.HighModulus.r3_group_rough_lower hH P hp hc hS (fun i hi => (hT i hi).1) hl)
  obtain ⟨t,hts,hlo,hbalance,j,hj,hj'⟩ := r3_select582 hc ha hr
  have hn : H^(33333/100000:ℝ) ≤ r3N₀ t T := by
    have h : 33333/100000 ≤ ∑ i ∈ t, a i := by linarith
    rw [he _ hts,le_div_iff₀ hL,← Real.log_rpow hH₀] at h
    exact (Real.log_le_log_iff (by positivity) (hpos _ hts)).mp h
  have hm : r3N₀ t T ≤ r3M₀ s t S T := by
    rw [he _ hts,he _ sdiff_subset,div_le_div_iff_of_pos_right hL] at hbalance
    have hb := (Real.log_le_log_iff (hpos _ hts) (hpos _ sdiff_subset)).mp hbalance
    exact hb.trans (le_mul_of_one_le_left (hpos _ sdiff_subset).le
      (one_le_prod₀ (fun i hi => (hS _ hi).1)))
  have hn' : r3N₀ t T ≤ H^(1/2:ℝ) := by
    rw [r3N₀, ← Real.sqrt_eq_rpow, Real.le_sqrt (hpos _ hts).le hH₀.le, pow_two]
    exact (mul_le_mul_of_nonneg_right hm (hpos _ hts).le).trans
      ((r3_group_product hts S T).trans_le hu)
  refine ⟨t,hts,hn,hm,hn',j,hj,?_⟩
  unfold a at hj'
  rw [le_div_iff₀ hL, ← Real.log_rpow hH₀] at hj'
  exact (Real.log_le_log_iff (by positivity) (ht _ (hts hj))).mp hj'

theorem r3_group582 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Finset ι) (S T : ι → ℝ), s.card ≤ 4 →
    (∀ i ∈ s, 1 ≤ S i ∧ S i ≤ (H:ℝ)^(1/1000000:ℝ)) →
    (∀ i ∈ s, 1 ≤ T i ∧ T i ≤ (H:ℝ)^(582/1000:ℝ)) →
    (H:ℝ)/(Real.log H)^P ≤ 2*(∏ i ∈ s, S i*T i) → (∏ i ∈ s, S i*T i) ≤ (H:ℝ) →
    ∃ t ⊆ s, (H:ℝ)^(33333/100000:ℝ) ≤ r3N₀ t T ∧ r3N₀ t T ≤ r3M₀ s t S T ∧
      r3N₀ t T ≤ (H:ℝ)^(1/2:ℝ) ∧ ∃ j ∈ t, (H:ℝ)^(138/1000:ℝ) ≤ T j := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1, ht.eventually
      (abl_eventually_logPower_mul_le_rpow P (C := 2) (by norm_num)
        (η := 6/1000000) (by norm_num))] with H hH hp s S T
  exact r3_group_finite582 hH P hp

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_grid_large_fiber582 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i : ℕ, (H:ℝ)^(138/1000:ℝ) ≤ r3Base H (P+2) i →
      let B := r3Left (r3Base H (P+2) i)
      let Y := r3Right H (P+2) i
      r3Fiber H (P+2) i = Ioc B Y ∧ (H:ℝ)^(1/8:ℝ) ≤ B ∧
        Y ≤ 2*B ∧ Y ≤ H := by
  filter_upwards [r3_grid_ratio P, eventually_gt_atTop 1, r3_rounded_exp
    (β := 1/8) (α := 138/1000) (by norm_num) (by norm_num)] with H hr hH he i hi
  have hb := he _ hi
  refine ⟨r3_fiber_Ioc hH _ _,hb.lower,?_,min_le_left _ _⟩
  let Y := r3Right H (P+2) i
  have hu : (Y:ℝ) < r3Base H (P+2) (i+1) :=
    lt_of_le_of_lt (by exact_mod_cast (show Y ≤ r3Left (r3Base H (P+2) (i+1))
      from min_le_right _ _)) (r3_left_lt (zero_lt_one.trans_le (r3_base_ge _ _ _)))
  have heq : r3Base H (P+2) (i+1) = (1+r3Rho H (P+2))^1 * r3Base H (P+2) i := by
    rw [pow_one]
    exact pow_succ' _ _
  have hp := zero_le_one.trans (r3_base_ge H (P+2) i)
  have ht : (Y:ℝ) ≤ 2*(r3Left (r3Base H (P+2) i):ℝ) := by
    rw [heq] at hu
    exact (hu.le.trans (mul_le_mul_of_nonneg_right (hr 1 (by decide)) hp)).trans
      (by linarith [hb.upper])
  exact_mod_cast ht

end
end Goldbach.Dyadic2k.HighModulus
end

section
open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def r3L582 (H : ℕ) := shortSmooth H log

def r3Z582 (H : ℕ) := shortSmooth H (ζ : ArithmeticFunction ℝ)

def r3Pair582 (H : ℕ) := r3L582 H * r3M H

def r3Quad582 (H : ℕ) := r3Pair582 H * (r3Z582 H * r3M H)

def r3PairClean582 (H : ℕ) := r3Clean H (r3L582 H) * r3Clean H (r3M H)

def r3QuadClean582 (H : ℕ) := r3PairClean582 H * (r3Clean H (r3Z582 H) * r3Clean H (r3M H))

theorem r3_pair_near582 {H : ℕ} (hh : 0 < H) :
    r3Near H (Real.log H) 1 (r3Pair582 H) (r3PairClean582 H) := by
  have h₀ := Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hh)
  have h : r3Near H (Real.log H) 0 (r3L582 H) (r3Clean H (r3L582 H)) := by
    apply r3_clean_near h₀
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    change |if n ≤ smoothCut H then Real.log n else 0| ≤ Real.log H
    split
    · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp))]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    · rwa [abs_zero]
  simpa only [mul_one,r3Pair582,r3PairClean582] using h.mul (r3_m_near H)

theorem r3_quad_near582 {H : ℕ} (hh : 0 < H) :
    r3Near H (Real.log H) 3 (r3Quad582 H) (r3QuadClean582 H) := by
  have h : r3Near H 1 0 (r3Z582 H) (r3Clean H (r3Z582 H)) := by
    apply r3_clean_near zero_le_one
    intro n hn
    have hn' := (mem_Ioc.mp hn).1.ne'
    by_cases hn₀ : n ≤ smoothCut H <;> simp [r3Z582,shortSmooth,hn₀,hn']
  simpa only [mul_one,r3Quad582,r3QuadClean582] using (r3_pair_near582 hh).mul (h.mul (r3_m_near H))

end
end Goldbach.Dyadic2k.HighModulus
end

section
open ArithmeticFunction Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {α β : Type}
structure R3Cover582 (H W b d : ℕ) (M : ℝ) (A : ArithmeticFunction ℝ) (x : R3Tiles α) : Prop where
  pos : 0 ≤ M
  mass : ∀ n ∈ Ico 1 H, ∑ i ∈ x.cells, |x.wt i n| ≤ M*(n.divisors.card:ℝ)^b
  agree : ∀ n ∈ Ico 1 H, n ∉ r3Walls582 H W → ∑ i ∈ x.cells, x.wt i n = A n
  band : ∀ i ∈ x.cells, ∀ n : ℕ, x.wt i n ≠ 0 → 1 ≤ x.base i ∧ x.base i ≤ n ∧
    (n:ℝ) ≤ (1+r3Rho H W)^d * x.base i

theorem r3_not_walls_dvd582 {H W n a : ℕ} (hn : n ∈ Ico 1 H)
    (hd : a ∣ n) (h : n ∉ r3Walls582 H W) : a ∉ r3Walls582 H W := by
  have hh (C : ℕ) (ha : a ∈ r3Wall H W C) : n ∈ r3Wall H W C := by
    obtain ⟨_,d,h₁,h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hn,d,Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors h₁).trans hd, by have := mem_Ico.mp hn; omega⟩,h₂⟩
  intro ha
  exact h (mem_union.mpr ((mem_union.mp ha).imp (hh _) (hh _)))

theorem R3Cover582.join {H W i j a b : ℕ} {M N : ℝ} {A B : ArithmeticFunction ℝ}
    {x : R3Tiles α} {y : R3Tiles β}
    (hx : R3Cover582 H W i a M A x) (hy : R3Cover582 H W j b N B y) :
    R3Cover582 H W (i+j+1) (a+b) (M*N) (A*B) (x.join y) := by
  have hm := hx.pos
  have hk := hy.pos
  have hρ : 0 ≤ r3Rho H W := by
    have := Real.log_natCast_nonneg H
    unfold r3Rho; positivity
  refine ⟨mul_nonneg hm hk, ?_, ?_, ?_⟩
  · intro n hn
    simp only [R3Tiles.join,ArithmeticFunction.mul_apply]
    apply (sum_le_sum fun p _ => abs_sum_le_sum_abs _ _).trans
    rw [Goldbach.Dyadic2k.HighModulus.r3_cells_mul x y n (fun a => |a|) abs_mul]
    calc
      _ ≤ ∑ _ ∈ n.divisorsAntidiagonal, M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_tile_factors hn hp
        have ht (u k : ℕ) (hu : u ∣ n) : (u.divisors.card:ℝ)^k ≤ (n.divisors.card:ℝ)^k := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by have := mem_Ico.mp hn; omega : n ≠ 0) hu)
        exact mul_le_mul ((hx.mass _ h₃).trans (mul_le_mul_of_nonneg_left (ht _ i h₁) hm))
          ((hy.mass _ h₄).trans (mul_le_mul_of_nonneg_left (ht _ j h₂) hk))
          (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j)),
          sum_const,nsmul_eq_mul,pow_succ,pow_add]
        ring
  · intro n hn hn'
    simp only [R3Tiles.join,ArithmeticFunction.mul_apply]
    refine (Goldbach.Dyadic2k.HighModulus.r3_cells_mul x y n id (fun _ _ => rfl)).trans ?_
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_tile_factors hn hp
    exact congrArg₂ (· * ·) (hx.agree _ h₃ (r3_not_walls_dvd582 hn h₁ hn'))
      (hy.agree _ h₄ (r3_not_walls_dvd582 hn h₂ hn'))
  · intro p hp n hn
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    simp only [R3Tiles.join, ArithmeticFunction.mul_apply] at hn
    obtain ⟨t,ht,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨ha,hb,hc⟩ := hx.band _ hp₁ _ (left_ne_zero_of_mul hw)
    obtain ⟨hd,he,hf⟩ := hy.band _ hp₂ _ (right_ne_zero_of_mul hw)
    have ha₀ := zero_lt_one.trans_le ha
    have hd₀ := zero_lt_one.trans_le hd
    simp only [R3Tiles.join, ← (Nat.mem_divisorsAntidiagonal.mp ht).1,Nat.cast_mul]
    refine ⟨one_le_mul_of_one_le_of_one_le ha hd,
      mul_le_mul hb he (by positivity) (by positivity),?_⟩
    exact (mul_le_mul hc hf (by positivity) (by positivity)).trans_eq (by rw [pow_add]; ring)

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {α : Type}
theorem r3_individual_mass582 {H W b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover582 H W b d (Real.log H) B x) {i : α} (hi : i ∈ x.cells)
    {n : ℕ} (hn : n ∈ Ico 1 H) :
    |x.wt i n| ≤ Real.log H * (n.divisors.card:ℝ)^b :=
  (single_le_sum (f := fun j => |x.wt j n|) (fun _ _ => abs_nonneg _) hi).trans (hc.mass n hn)

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_slot_cover582 {H W C : ℕ} (hH : 1 < H)
    (hc : C = smoothCut H ∨ C = Nat.sqrt H) {A : ArithmeticFunction ℝ} {M : ℝ}
    (hm : r3Near H M 0 A (r3Clean H A)) (ha : ∀ n : ℕ, C < n → A n = 0) :
    R3Cover582 H W 0 2 M (r3Clean H A) (r3Slot H W C A) := by
  let x := r3Slot H W C A
  have hw (n : ℕ) (hn : n ≤ H) (p : ℕ × ℕ) :
      x.wt p n = if p = r3Key H W n then r3Clean H A n else 0 := by
    simp [x,r3Slot,hn,eq_comm]
  refine ⟨hm.1,?_,?_,?_⟩
  · intro n hn
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hn
    have ht := (hm.2 n (mem_Ioc.mpr ⟨h₀,h₁.le⟩)).2.1
    change (∑ p ∈ x.cells, |x.wt p n|) ≤ _
    simp only [hw n h₁.le,apply_ite abs,abs_zero,sum_ite_eq']
    split
    · exact ht
    · exact (abs_nonneg _).trans ht
  · intro n hn hv
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hn
    obtain ⟨hk,_,hl,_⟩ := r3_key_bound hH W (mem_Ioc.mpr ⟨h₀,h₁.le⟩)
    change (∑ p ∈ x.cells, x.wt p n) = _
    simp only [hw n h₁.le,sum_ite_eq']
    split
    · rfl
    next h =>
      by_cases hu : C < n
      · simp [r3Clean,ha n hu]
      have hh : (C:ℝ) < (1+r3Rho H W)^2 * r3Size H W (r3Key H W n) :=
        lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨hk,h'⟩))
      have hρ := r3_rho_nonneg H W
      have hv' : n ∈ r3Wall H W C := by
        refine mem_filter.mpr ⟨hn,n,Nat.mem_divisors_self n (by omega),?_,by omega⟩
        rw [div_lt_iff₀ (by positivity),mul_comm]
        exact hh.trans_le (mul_le_mul_of_nonneg_left hl (by positivity))
      apply False.elim
      apply hv
      rcases hc with rfl|rfl
      · exact mem_union_left _ hv'
      · exact mem_union_right _ hv'
  · intro p _ n hne
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hne)
    have hkey : n ≤ H ∧ r3Key H W n = p := by
      by_contra h
      simp [r3Slot,h] at hne
    rw [← hkey.2]
    exact (r3_key_bound hH W (mem_Ioc.mpr ⟨hn,hkey.1⟩)).2

def r3LogTiles582 (H W : ℕ) := r3Slot H W (smoothCut H) (r3L582 H)

def r3OneTiles582 (H W : ℕ) := r3Slot H W (smoothCut H) (r3Z582 H)

def r3TwoTiles582 (H W : ℕ) := (r3LogTiles582 H W).join (r3MobTiles H W)

def r3FourTiles582 (H W : ℕ) := (r3TwoTiles582 H W).join ((r3OneTiles582 H W).join (r3MobTiles H W))

theorem r3_mob_cover582 {H : ℕ} (hh : 1 < H) (W : ℕ) :
    R3Cover582 H W 0 2 1 (r3Clean H (r3M H)) (r3MobTiles H W) :=
  r3_slot_cover582 hh (.inr rfl) (r3_m_near H) (fun n hn => by simp [r3M,truncatedMoebius,hn.not_ge])

theorem r3_two_cover582 {H : ℕ} (hh : 1 < H) (W : ℕ) :
    R3Cover582 H W 1 4 (Real.log H) (r3PairClean582 H) (r3TwoTiles582 H W) := by
  have h₀ := Real.log_natCast_nonneg H
  have h : r3Near H (Real.log H) 0 (r3L582 H) (r3Clean H (r3L582 H)) := by
    apply r3_clean_near h₀
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    change |if n ≤ smoothCut H then Real.log n else 0| ≤ Real.log H
    split
    · rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    · rwa [abs_zero]
  have hl := r3_slot_cover582 (W := W) hh (.inl rfl) h
    (fun n hn => by simp [r3L582,shortSmooth,hn.not_ge])
  have ht := hl.join (r3_mob_cover582 hh W)
  rw [mul_one] at ht
  exact ht

theorem r3_four_cover582 {H : ℕ} (hh : 1 < H) (W : ℕ) :
    R3Cover582 H W 3 8 (Real.log H) (r3QuadClean582 H) (r3FourTiles582 H W) := by
  have h : r3Near H 1 0 (r3Z582 H) (r3Clean H (r3Z582 H)) := by
    apply r3_clean_near zero_le_one
    intro n hn
    have hn' := (mem_Ioc.mp hn).1.ne'
    by_cases hn₀ : n ≤ smoothCut H <;> simp [r3Z582,shortSmooth,hn₀,hn']
  have hz := r3_slot_cover582 (W := W) hh (.inl rfl) h
    (fun n hn => by simp [r3Z582,shortSmooth,hn.not_ge])
  have ht := (r3_two_cover582 hh W).join (hz.join (r3_mob_cover582 hh W))
  rw [mul_one,mul_one] at ht
  exact ht

theorem r3_two_card582 (H W : ℕ) : (r3TwoTiles582 H W).cells.card ≤ (r3Count H W)^4 := by
  simp only [r3TwoTiles582,R3Tiles.join,card_product]
  exact (Nat.mul_le_mul (r3_slot_card _ _ _ _) (r3_slot_card _ _ _ _)).trans_eq (by ring)

theorem r3_four_card582 (H W : ℕ) : (r3FourTiles582 H W).cells.card ≤ (r3Count H W)^8 := by
  simp only [r3FourTiles582,R3Tiles.join,card_product]
  exact (Nat.mul_le_mul (r3_two_card582 H W)
    (Nat.mul_le_mul (r3_slot_card _ _ _ _) (r3_slot_card _ _ _ _))).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*}
variable [DecidableEq ι]
structure R3Grouping582 (H P : ℕ) (s : Finset ι) (p : ι → ℕ × ℕ) (t : Finset ι) (j : ι) : Prop where
  sub : t ⊆ s
  card : s.card ≤ 4
  member : j ∈ t
  large : (H:ℝ)^(138/1000:ℝ) ≤ r3TBase H (P+2) p j
  fiber : r3Fiber H (P+2) (p j).2 =
    Ioc (r3Left (r3TBase H (P+2) p j)) (r3Right H (P+2) (p j).2)
  bmin : (H:ℝ)^(1/8:ℝ) ≤ r3Left (r3TBase H (P+2) p j)
  ymax : r3Right H (P+2) (p j).2 ≤ 2*r3Left (r3TBase H (P+2) p j)
  ycap : r3Right H (P+2) (p j).2 ≤ H
  ratio : ∀ d : ℕ, d ≤ 8 → (1+r3Rho H (P+2))^d ≤ 3/2
  box : R3DyadicBox H P (r3N₀ t (r3TBase H (P+2) p))
    (r3M₀ s t (r3SBase H (P+2) p) (r3TBase H (P+2) p))
  inside : (1+r3Rho H (P+2))^(2*s.card) * (∏ i ∈ s, r3Size H (P+2) (p i)) < H

theorem r3_grouping582 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Finset ι) (p : ι → ℕ × ℕ), s.card ≤ 4 →
    (∀ i ∈ s, r3SBase H (P+2) p i ≤ r3Y H ∧
      r3TBase H (P+2) p i ≤ (H:ℝ)^(582/1000:ℝ)) →
    (H:ℝ)/(Real.log H)^P ≤ 2*(∏ i ∈ s, r3Size H (P+2) (p i)) →
    (1+r3Rho H (P+2))^(2*s.card) * (∏ i ∈ s, r3Size H (P+2) (p i)) < H →
    ∃ t j, R3Grouping582 H P s p t j := by
  filter_upwards [r3_group582 (ι := ι) P, r3_dyadic_box P,r3_grid_large_fiber582 P,r3_grid_ratio P]
    with H hg hd hf hr s p hc hp hl hu
  let S := r3SBase H (P+2) p
  let T := r3TBase H (P+2) p
  have hS (i : ι) (_ : i ∈ s) : 1 ≤ S i := r3_base_ge _ _ _
  have hT (i : ι) (_ : i ∈ s) : 1 ≤ T i := r3_base_ge _ _ _
  have hh : (∏ i ∈ s, S i * T i) ≤ (H:ℝ) := by
    refine le_trans (le_mul_of_one_le_left ?_ (one_le_pow₀
      (le_add_of_nonneg_right (r3_rho_nonneg H (P+2))) (n := 2*s.card))) hu.le
    exact zero_le_one.trans (one_le_prod₀ fun i hi =>
      one_le_mul_of_one_le_of_one_le (hS i hi) (hT i hi))
  obtain ⟨t,ht,h1,h2,h3,j,hj,hj'⟩ := hg s S T hc
    (fun i hi => ⟨hS i hi,(hp i hi).1⟩) (fun i hi => ⟨hT i hi,(hp i hi).2⟩) hl hh
  obtain ⟨h4,h5,h6,h7⟩ := hf _ hj'
  exact ⟨t,j,ht,hc,hj,hj',h4,h5,h6,h7,hr,
    hd _ _ h1 h2 h3 (by rw [r3_group_product ht]; exact hl)
      (by rw [r3_group_product ht]; exact hh),hu⟩

theorem R3Grouping582.support {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : R3Grouping582 H P s p t j) {A B : ι → ArithmeticFunction ℝ}
    (ha : ∀ i ∈ s, R3Band H (P+2) 1 (r3SBase H (P+2) p i) (A i))
    (hb : ∀ i ∈ s, R3Band H (P+2) 1 (r3TBase H (P+2) p i) (B i)) :
    let F := ∏ i ∈ t, B i
    let G := (∏ i ∈ s, A i)*(∏ i ∈ s \ t, B i)
    (∀ n, F n ≠ 0 → n ∈ Ioc (r3N H P p t) (2*r3N H P p t)) ∧
    (∀ m, G m ≠ 0 → m ∈ Ioc (r3MSize H P p s t) (2*r3MSize H P p s t)) ∧
    (∀ n m, F n ≠ 0 → G m ≠ 0 → m*n < H) := by
  have hn := r3_band_prod t (fun i hi => hb i (hg.sub hi))
  have hm := (r3_band_prod s ha).mul (r3_band_prod (s \ t)
    (fun i hi => hb i (mem_sdiff.mp hi).1))
  have hc := hg.card
  have ht := card_le_card hg.sub
  have hd : (s \ t).card ≤ s.card := card_le_card sdiff_subset
  refine ⟨fun n h => hg.box.short.band (hg.ratio t.card (by omega))
    (hn.2 _ h).1 (hn.2 _ h).2,fun m h => hg.box.long.band
      (hg.ratio (s.card+(s \ t).card) (by omega)) (hm.2 _ h).1 (hm.2 _ h).2,?_⟩
  intro n m h₁ h₂
  have hn' := (hn.2 _ h₁).2
  have hm' := (hm.2 _ h₂).2
  have hc' : s.card + (s \ t).card + t.card = 2*s.card := by
    rw [Nat.add_assoc,card_sdiff_add_card_eq_card hg.sub,two_mul]
  have hmn : (m:ℝ)*n < H := by
    refine (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans_lt ?_
    rw [mul_mul_mul_comm, ← pow_add,hc']
    have he := r3_group_product hg.sub (r3SBase H (P+2) p) (r3TBase H (P+2) p)
    unfold r3N₀ r3M₀ at he
    rw [he]
    exact hg.inside
  exact_mod_cast hmn

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_one_separated582 {H W : ℕ} (hh : 1 < H)
    {p : ℕ × ℕ} (hp : p ∈ (r3OneTiles582 H W).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r3OneTiles582 H W).wt p n = r3Sep H W p r3U r3U n := by
  rw [r3_sep_eval _ _ _ _ _ hn]
  apply r3_slot_eval (C := smoothCut H) (A := r3Z582 H) (F := fun s t => r3U s * r3U t) hh _ hp hn
  intro m hm h
  simp [r3Z582,shortSmooth,h,(mem_Ioc.mp hm).1.ne',r3U]

theorem r3_log_separated582 {H W : ℕ} (hh : 1 < H)
    {p : ℕ × ℕ} (hp : p ∈ (r3LogTiles582 H W).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r3LogTiles582 H W).wt p n =
      r3Sep H W p r3Log r3U n + r3Sep H W p r3U r3Log n := by
  rw [r3_sep_eval _ _ _ _ _ hn,r3_sep_eval _ _ _ _ _ hn]
  simp only [r3U,mul_one,one_mul,ite_add_ite,add_zero]
  apply r3_slot_eval (C := smoothCut H) (A := r3L582 H) (F := fun s t => r3Log s + r3Log t) hh _ hp hn
  intro m hm h
  obtain ⟨_,hs,ht,he,_⟩ := r3_factors H (mem_Ioc.mp hm).1
  have hlog := Real.log_mul (show (r3S H m:ℝ) ≠ 0 by positivity)
    (show (r3T H m:ℝ) ≠ 0 by positivity)
  rw [← Nat.cast_mul, he] at hlog
  simpa [r3L582,shortSmooth,h,r3Log] using hlog

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_slot_base_bounds582 {H W C n : ℕ} (hH : 1 < H)
    (hc : C = smoothCut H ∨ C = Nat.sqrt H) {A : ArithmeticFunction ℝ} {p : ℕ × ℕ}
    (hp : p ∈ (r3Slot H W C A).cells) (hn : (r3Slot H W C A).wt p n ≠ 0) :
    r3Base H W p.1 ≤ r3Y H ∧ r3Base H W p.2 ≤ (H:ℝ)^(582/1000:ℝ) := by
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
  change (if n ≤ H ∧ r3Key H W n = p then A n * ablSmallSmoothFactorMass
    (r3Primes H : Set ℕ) (r3Y H) n else 0) ≠ 0 at hn
  rw [r3_small_mass _ hn₀] at hn
  have hkey : n ≤ H ∧ r3Key H W n = p := by
    by_contra h
    simp [h] at hn
  have hs : (r3S H n:ℝ) ≤ r3Y H := by
    by_contra h
    simp [h] at hn
  constructor
  · obtain ⟨hd,h₀,_⟩ := r3_factors H hn₀
    have hh := mem_Ioc.mpr ⟨h₀,(Nat.le_of_dvd hn₀ hd).trans hkey.1⟩
    rw [← hkey.2]
    exact (r3_grid_point hH W _ hh).2.2.1.trans hs
  · have h₁ := r3_base_ge H W p.1
    have h₂ := zero_le_one.trans (r3_base_ge H W p.2)
    have h₃ : r3Base H W p.2 ≤ r3Size H W p := le_mul_of_one_le_left h₂ h₁
    have hρ := one_le_pow₀ (le_add_of_nonneg_right (r3_rho_nonneg H W)) (n := 2)
    have hu : r3Base H W p.2 ≤ (C:ℝ) :=
      h₃.trans ((le_mul_of_one_le_left (h₂.trans h₃) hρ).trans (mem_filter.mp hp).2)
    refine hu.trans ?_
    rcases hc with rfl|rfl
    · exact Nat.floor_le (by positivity)
    · refine Real.nat_sqrt_le_real_sqrt.trans ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH.le) (by norm_num)

theorem r3_two_grouping582 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ r3Keep H P 4 (r3TwoTiles582 H (P+2)),
      (∃ n ∈ (Ico 1 H).filter Odd, (r3TwoTiles582 H (P+2)).wt i n ≠ 0) →
      ∃ t j, R3Grouping582 H P univ (r3TwoKeys i) t j := by
  filter_upwards [eventually_gt_atTop 1,r3_grouping582 (ι := Fin 2) P] with H hH hg i hi hn
  obtain ⟨n,_,hne⟩ := hn
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  change ((r3LogTiles582 H (P+2)).wt i.1 * (r3MobTiles H (P+2)).wt i.2) n ≠ 0 at hne
  obtain ⟨a,b,_,ha,hb⟩ := r3_mul_ne hne
  have he : (∏ k, r3Size H (P+2) (r3TwoKeys i k)) = (r3TwoTiles582 H (P+2)).base i := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    rfl
  refine hg _ _ (by simp) ?_ (by rw [he]; exact hl) ?_
  · intro k _
    fin_cases k
    · exact r3_slot_base_bounds582 hH (.inl rfl) h₁ ha
    · exact r3_slot_base_bounds582 hH (.inr rfl) h₂ hb
  · rw [he,card_univ,Fintype.card_fin]
    exact hu

theorem r3_four_grouping582 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ r3Keep H P 8 (r3FourTiles582 H (P+2)),
      (∃ n ∈ (Ico 1 H).filter Odd, (r3FourTiles582 H (P+2)).wt i n ≠ 0) →
      ∃ t j, R3Grouping582 H P univ (r3FourKeys i) t j := by
  filter_upwards [eventually_gt_atTop 1,r3_grouping582 (ι := Fin 4) P] with H hH hg i hi hn
  obtain ⟨n,_,hne⟩ := hn
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi₁
  obtain ⟨h₃,h₄⟩ := mem_product.mp hi₂
  let W := P+2
  change (((r3LogTiles582 H W).wt i.1.1 * (r3MobTiles H W).wt i.1.2) *
    ((r3OneTiles582 H W).wt i.2.1 * (r3MobTiles H W).wt i.2.2)) n ≠ 0 at hne
  obtain ⟨a,b,_,ha,hb⟩ := r3_mul_ne hne
  obtain ⟨x,y,_,hx,hy⟩ := r3_mul_ne ha
  obtain ⟨z,w,_,hz,hw⟩ := r3_mul_ne hb
  have he : (∏ k, r3Size H (P+2) (r3FourKeys i k)) = (r3FourTiles582 H (P+2)).base i := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    rw [← mul_assoc]
    rfl
  refine hg _ _ (by simp) ?_ (by rw [he]; exact hl) ?_
  · intro k _
    fin_cases k
    · exact r3_slot_base_bounds582 hH (.inl rfl) h₁ hx
    · exact r3_slot_base_bounds582 hH (.inr rfl) h₂ hy
    · exact r3_slot_base_bounds582 hH (.inl rfl) h₃ hz
    · exact r3_slot_base_bounds582 hH (.inr rfl) h₄ hw
  · rw [he,card_univ,Fintype.card_fin]
    exact hu

variable {ι : Type*} [DecidableEq ι]
theorem R3Grouping582.realized {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : R3Grouping582 H P s p t j) (hH : 1 < H) (f g : ι → ℕ → ℝ) :
    let F := r3ShortSide H (P+2) p t g
    let G := r3LongSide H (P+2) p s t f g
    (∀ n, F n ≠ 0 → n ∈ Ioc (r3N H P p t) (2*r3N H P p t)) ∧
    (∀ m, G m ≠ 0 → m ∈ Ioc (r3MSize H P p s t) (2*r3MSize H P p s t)) ∧
    (∀ n m, F n ≠ 0 → G m ≠ 0 → m*n < H) :=
  hg.support (A := fun i => r3Smooth H (P+2) (p i).1 (f i))
    (B := fun i => r3Rough H (P+2) (p i).2 (g i))
    (fun _ _ => r3_smooth_band hH _ _ _) (fun _ _ => r3_rough_band hH _ _ _)

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r4_two_sep582 {H W : ℕ} (hH : 1 < H)
    {i : (ℕ × ℕ) × (ℕ × ℕ)} (hi : i ∈ (r3TwoTiles582 H W).cells) :
    R4Eq H ((r3TwoTiles582 H W).wt i)
      (r4Terms H W (r3TwoKeys i) (r4w₂ r3Log) (r4w₂ r3U) +
       r4Terms H W (r3TwoKeys i) (r4w₂ r3U) (r4w₂ r3Log)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  have hl : R4Eq H ((r3LogTiles582 H W).wt i.1)
      (r3Sep H W i.1 r3Log r3U + r3Sep H W i.1 r3U r3Log) :=
    fun _ hn => r3_log_separated582 hH hi₁ hn
  have hm : R4Eq H ((r3MobTiles H W).wt i.2) (r3Sep H W i.2 r3Mu r3Mu) :=
    fun _ hn => r3_mob_separated hH hi₂ hn
  have h := hl.mul hm
  rw [add_mul] at h
  simp only [r4Terms,Fin.prod_univ_two]
  exact h

theorem r4_four_sep582 {H W : ℕ} (hH : 1 < H)
    {i : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))} (hi : i ∈ (r3FourTiles582 H W).cells) :
    R4Eq H ((r3FourTiles582 H W).wt i)
      (r4Terms H W (r3FourKeys i) (r4w₄ r3Log) (r4w₄ r3U) +
       r4Terms H W (r3FourKeys i) (r4w₄ r3U) (r4w₄ r3Log)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨hi₃,hi₄⟩ := mem_product.mp hi₂
  have hz : R4Eq H ((r3OneTiles582 H W).wt i.2.1) (r3Sep H W i.2.1 r3U r3U) :=
    fun _ hn => r3_one_separated582 hH hi₃ hn
  have hm : R4Eq H ((r3MobTiles H W).wt i.2.2) (r3Sep H W i.2.2 r3Mu r3Mu) :=
    fun _ hn => r3_mob_separated hH hi₄ hn
  have h := (r4_two_sep582 hH hi₁).mul (hz.mul hm)
  rw [add_mul] at h
  simp only [r4Terms,Fin.prod_univ_two] at h
  simp only [r4Terms,Fin.prod_univ_four,mul_assoc]
  simp only [mul_assoc] at h
  exact h

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} [DecidableEq ι]
variable {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
theorem R3Grouping582.outer_support (hg : R3Grouping582 H P s p t j) (hH : 1 < H)
    (f : ι → ℕ → ℝ) (n : ℕ) (hn : r3ShortSide H (P+2) p (t.erase j) f n ≠ 0) :
    n ∈ Ioc 0 (2*r3N H P p t) := by
  have hu := card_le_card ((erase_subset j t).trans hg.sub)
  have hc := hg.card
  have hr := hg.ratio (t.erase j).card (by omega)
  have hp := r3_base_ge H (P+2) (p j).2
  have ha := r3_band_prod (x := r3TBase H (P+2) p)
    (A := fun i => r3Rough H (P+2) (p i).2 (f i)) (t.erase j)
    (fun i _ => r3_rough_band hH _ _ _)
  have hm : r3N₀ (t.erase j) (r3TBase H (P+2) p) ≤ r3N₀ t (r3TBase H (P+2) p) := by
    unfold r3N₀
    exact (le_mul_of_one_le_right (zero_le_one.trans ha.1) hp).trans_eq
      (prod_erase_mul _ _ hg.member)
  have h₁ := (ha.2 n hn).1
  have h₂ := (ha.2 n hn).2
  have h₃ : (n:ℝ) ≤ 2*(r3N H P p t:ℝ) := by
    refine (h₂.trans (mul_le_mul hr hm (zero_le_one.trans ha.1) (by norm_num))).trans ?_
    unfold r3N
    linarith [hg.box.short.upper]
  exact mem_Ioc.mpr ⟨by exact_mod_cast zero_lt_one.trans_le (ha.1.trans h₁),
    by exact_mod_cast h₃⟩

theorem R3Grouping582.outer_mass (hg : R3Grouping582 H P s p t j) (hH : 1 < H)
    (hL : 1 ≤ Real.log H) (X : ℕ)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ t, R4Kind (f i)) :
    (r3Right H (P+2) (p j).2:ℝ) *
      (∑ n ∈ Ioc 0 X, |r3ShortSide H (P+2) p (t.erase j) f n|) ≤
        4*(r3N H P p t:ℝ)*(Real.log H)^4 := by
  let T := r3TBase H (P+2) p
  let D := r3N₀ (t.erase j) T
  have hD : 0 ≤ D := zero_le_one.trans (one_le_prod₀ fun i _ => r3_base_ge H (P+2) (p i).2)
  have hT := zero_lt_one.trans_le (show 1 ≤ T j from r3_base_ge _ _ _)
  have hL₀ := zero_le_one.trans hL
  have hu := card_le_card ((erase_subset j t).trans hg.sub)
  have hc := hg.card
  have hr := hg.ratio (t.erase j).card (by omega)
  have hY : (r3Right H (P+2) (p j).2:ℝ) ≤ 2*T j :=
    le_trans (by exact_mod_cast hg.ymax)
      (mul_le_mul_of_nonneg_left (r3_left_lt hT).le (by norm_num))
  have hm := r4_short_l1 (P := P) hH hL X p (t.erase j)
    (fun i hi => hf i (mem_of_mem_erase hi))
  have hm' : (∑ n ∈ Ioc 0 X, |r3ShortSide H (P+2) p (t.erase j) f n|) ≤
      3/2 * D * (Real.log H)^4 :=
    hm.trans (mul_le_mul (mul_le_mul_of_nonneg_right hr hD) (pow_le_pow_right₀ hL (by omega))
      (by positivity) (by positivity))
  have he : D*T j = r3N₀ t T := prod_erase_mul _ _ hg.member
  refine (mul_le_mul hY hm' (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 3*(D*T j)*(Real.log H)^4 := by ring
    _ ≤ _ := by
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold r3N
      exact (mul_le_mul_of_nonneg_left hg.box.short.upper (by norm_num : (0:ℝ) ≤ 3)).trans_eq
        (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end

 

section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} [DecidableEq ι]
variable {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
theorem R3Grouping582.short_exact (hg : R3Grouping582 H P s p t j) (hH : 1 < H)
    (f : ι → ℕ → ℝ) :
    (fun n => (r3ShortSide H (P+2) p t f n : ℂ)) =
    ablBoxWeight (Ioc 0 (2*r3N H P p t))
      (Ioc (r3Left (r3TBase H (P+2) p j)) (r3Right H (P+2) (p j).2))
      (fun x => (r3ShortSide H (P+2) p (t.erase j) f x : ℂ))
      (r4RoughCoefficient H (f j)) := by
  let A := r3ShortSide H (P+2) p (t.erase j) f
  let B := r3Rough H (P+2) (p j).2 (f j)
  have he : r3ShortSide H (P+2) p t f = A*B := (prod_erase_mul _ _ hg.member).symm
  rw [he,← hg.fiber]
  refine r4_convolution_box (fun _ h => (mem_Ioc.mp h).1)
    (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).1) (hg.outer_support hH f) ?_ ?_
  · intro y hy
    change y ∈ r3Fiber H (P+2) (p j).2
    by_contra h
    simp [B,r3Rough_eval,h] at hy
  · intro y hy
    change y ∈ r3Fiber H (P+2) (p j).2 at hy
    simp only [B,r3Rough_eval,ite_eq_left hy,r4RoughCoefficient]

theorem R3Grouping582.short_box (hg : R3Grouping582 H P s p t j) (hH : 1 < H)
    (hL : 1 ≤ Real.log H) {f : ι → ℕ → ℝ} (hf : ∀ i ∈ t, R4Kind (f i)) :
    ∃ (I : Finset ℕ) (B Y : ℕ) (F g : ℕ → ℂ),
      (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) = ablBoxWeight I (Ioc B Y) F g ∧
      (∀ x ∈ I, 0 < x) ∧ (H:ℝ)^(1/8:ℝ) ≤ B ∧ Y ≤ 2*B ∧ Y ≤ H ∧
      (g = ablRoughMobiusCoefficient H ∨ g = ablRoughPlainCoefficient H ∨
        g = ablRoughLogCoefficient H) ∧
      (Y:ℝ)*(∑ x ∈ I, ‖F x‖) ≤ 4*(r3N H P p t:ℝ)*(Real.log H)^4 := by
  refine ⟨_,_,_,_,_,hg.short_exact hH f,fun _ hx => (mem_Ioc.mp hx).1,hg.bmin,hg.ymax,
    hg.ycap,(hf j hg.member).rough H,?_⟩
  simp only [Complex.norm_real,Real.norm_eq_abs]
  exact hg.outer_mass hH hL _ hf

end
end Goldbach.Dyadic2k.HighModulus
end

 

section
open Finset Filter
open scoped Classical
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
universe v
theorem r4_short_sw582 (hgrh : DirichletGRH) (u G J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (ι : Type v) [DecidableEq ι] (P : ℕ)
      (s t : Finset ι) (p : ι → ℕ × ℕ) (j : ι), R3Grouping582 H P s p t j →
      ∀ f : ι → ℕ → ℝ, (∀ i ∈ t, R4Kind (f i)) →
      R4ShortAt H (r3N H P p t) u G J (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) := by
  obtain ⟨C,hC,h⟩ := grh_abl_groupedRoughMasked_interval_uniform hgrh
    (η := 1/8) (by norm_num) u (G+1) (J+5)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually h, hlog.eventually_ge_atTop (4*C),
    hlog.eventually_ge_atTop 1, eventually_gt_atTop 1] with H h hc hl hH
  intro ι _ P s t p j hg f hf q _ χ hχ hq b A X hb hb'
  change 4*C ≤ Real.log H at hc
  change 1 ≤ Real.log H at hl
  have hL := zero_lt_one.trans_le hl
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH.le
  obtain ⟨I,B,Y,F,g,he,hi,hB,_,hY,hg',hm⟩ := hg.short_box hH hl hf
  have hb'' := hb'.trans (pow_le_pow_right₀ hH' (Nat.le_succ G))
  have hY' : (Y:ℝ) ≤ (H:ℝ)^(G+1) := le_trans
    (by exact_mod_cast hY) (le_self_pow₀ hH' (by omega))
  rw [he]
  refine (h q χ hχ hq b A X B Y hb hb'' hB hY' I F g hi hg').trans ?_
  rw [div_mul_eq_mul_div,mul_assoc]
  let N := r3N H P p t
  calc
    _ ≤ C * (4*(N:ℝ)*(Real.log H)^4)/(Real.log H)^(J+5) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC.le) (by positivity)
    _ = (4*C)*(N:ℝ)*(Real.log H)^4 / (Real.log H)^(J+5) := by ring
    _ ≤ Real.log H * N * (Real.log H)^4 / (Real.log H)^(J+5) := by gcongr
    _ = (N:ℝ)/(Real.log H)^J := by
      rw [pow_add]
      field_simp

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Filter Finset ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
variable [DecidableEq ι]
theorem R3Grouping582.short_weight (hg : R3Grouping582 H P s p t j) (hL : 1 ≤ Real.log H)
    {g : ι → ℕ → ℝ} (h : ∀ i ∈ t, R4Kind (g i)) :
    R4Envelope H 4 (r3ShortSide H (P+2) p t g) :=
  (r4_short_envelope hL _ _ _ h).mono hL ((card_le_card hg.sub).trans hg.card)

theorem R3Grouping582.long_weight (hg : R3Grouping582 H P s p t j) (hL : 1 ≤ Real.log H)
    {f g : ι → ℕ → ℝ} (hf : ∀ i ∈ s, R4Kind (f i)) (h : ∀ i ∈ s, R4Kind (g i)) :
    R4Envelope H 7 (r3LongSide H (P+2) p s t f g) := by
  have he := r4_short_envelope hL (P+2) p (s \ t) (fun i hi => h i (mem_sdiff.mp hi).1)
  have ht := r4_prod_envelope (A := fun i => r3Smooth H (P+2) (p i).1 (f i)) s he
    (fun i hi => r4_smooth_weight hL _ _ (hf i hi))
  have hc := hg.card
  have hc' := card_sdiff_add_card_eq_card hg.sub
  have ht' : 0 < t.card := card_pos.mpr ⟨j,hg.member⟩
  exact ht.mono hL (by omega)

end
end Goldbach.Dyadic2k.HighModulus
end

 

section
open Filter Finset ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} [DecidableEq ι] {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
theorem R3Grouping582.ranges (hg : R3Grouping582 H P s p t j) :
    2 * r3MSize H P p s t ≤ H ∧ 2 * r3N H P p t ≤ H := by
  have hm : 4 ≤ r3MSize H P p s t := hg.box.long.size
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hp : r3MSize H P p s t * r3N H P p t ≤ H := hg.box.product
  exact ⟨(Nat.mul_le_mul_right _ (show 2 ≤ r3N H P p t by omega)).trans
    ((Nat.mul_comm _ _).trans_le hp), (Nat.mul_le_mul_right _
      (show 2 ≤ r3MSize H P p s t by omega)).trans hp⟩

theorem R3Grouping582.rect (hg : R3Grouping582 H P s p t j) (hH : 1 < H)
    (h₂ : 2 ∈ r3Primes H) (f g : ι → ℕ → ℝ) (h : ℕ) :
    hbCentered H h (r3LongSide H (P+2) p s t f g * r3ShortSide H (P+2) p t g) =
    r4Rect H (r3MSize H P p s t) (r3N H P p t)
      (r3LongSide H (P+2) p s t f g) (r3ShortSide H (P+2) p t g) h := by
  obtain ⟨ha,hb,hp⟩ := hg.realized hH f g
  exact r4_rect_eq hg.ranges.1 hg.ranges.2 ha hb (fun _ h => r4_short_odd h₂ _ _ _ _ h) hp h

end
end Goldbach.Dyadic2k.HighModulus
end

 

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def R4Available582 (Good : R4Condition) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ d P : ℕ, ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    R3Grouping582 H P univ p t j → ∀ g : Fin d → ℕ → ℝ, (∀ i, R4Kind (g i)) →
    Good H (r3N H P p t) (r3ShortSide H (P+2) p t g)

theorem R3Grouping582.physical {d H P : ℕ} {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : R3Grouping582 H P univ p t j) (hh : 1 < H) (hl : 1 ≤ Real.log H)
    {f g : Fin d → ℕ → ℝ} (hf : ∀ i, R4Kind (f i)) (hw : ∀ i, R4Kind (g i)) :
    R4Physical H P (r3MSize H P p univ t) (r3N H P p t)
      (r3LongSide H (P+2) p univ t f g) (r3ShortSide H (P+2) p t g) := by
  obtain ⟨ha,hb,hc⟩ := hg.realized hh f g
  exact ⟨hg.box.short.size,hg.box.order,hg.box.mass,hg.box.product,hg.box.exponent,
    hg.box.half,hb,ha,hc,fun _ ht _ hp => r4_short_rough _ _ _ _ _ ht hp,
    hg.long_weight hl (fun i _ => hf i) (fun i _ => hw i),hg.short_weight hl (fun i _ => hw i)⟩

theorem r4_sw_available582 (h : DirichletGRH) (u Z : ℕ) : R4Available582 (r4SW u Z) := by
  filter_upwards [r4_short_sw582.{0} h u 4 Z] with H hh d P p t j hg g hkind
  exact hh (Fin d) P univ t p j hg g (fun i _ => hkind i)

end
end Goldbach.Dyadic2k.HighModulus
end

section
open Filter Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem R3Grouping582.short_energy {ι : Type*} [DecidableEq ι]
    {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : R3Grouping582 H P s p t j) (hL : 2 ≤ Real.log H)
    {g : ι → ℕ → ℝ} (h : ∀ i ∈ t, R4Kind (g i)) (r : ℕ) :
    let N := r3N H P p t
    let a := fun n => (r3ShortSide H (P+2) p t g n:ℂ)
    (∑ n ∈ Ioc N (2*N), ‖hbMasked r a n‖^2) ≤ (N:ℝ)*(Real.log H)^527 := by
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  exact (hg.short_weight (by linarith) h).dyadic_energy (by omega) hg.ranges.2 hL r

end
end Goldbach.Dyadic2k.HighModulus
end

 

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
universe v
theorem r4_short_bdh582 (hgrh : DirichletGRH) (K B A : ℕ) (hK : 0 < K)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ (ι : Type v) [DecidableEq ι] (P : ℕ)
      (s t : Finset ι) (p : ι → ℕ × ℕ) (j : ι), R3Grouping582 H P s p t j →
      ∀ f : ι → ℕ → ℝ, (∀ i ∈ t, R4Kind (f i)) →
      R4BDHAt H (r3N H P p t) K B A η (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) := by
  let T := r4BdhCut B A
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r4_short_sw582.{v} hgrh T 2 T,hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3*(K:ℝ)),
    hlog.eventually_ge_atTop (2*((K:ℝ)^2+4*(1+(2*Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K:ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with H hsw hl hk hc hk' ht'
  intro ι _ P s t p j hg f hf
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hh := hg.ranges.2
  exact (hsw ι P s t p j hg f hf).bdh (by omega) (by omega) hK
    (hg.short_energy hl hf) hl hk hc hk' (by simpa only [one_mul] using ht')

end
end Goldbach.Dyadic2k.HighModulus
end

end PsLibPSieve033Scope
