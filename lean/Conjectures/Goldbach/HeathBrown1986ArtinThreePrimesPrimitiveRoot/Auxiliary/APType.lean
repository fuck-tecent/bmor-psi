import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APDefs
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part009

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/APType.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Type I estimates in the progression 53 modulo 120

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005,
006, 008 and 009, revision ff8607e35d06ec684a7780f05b7d294d93a72f90
(Apache-2.0).

When the modulus r is coprime to 30, each unit class modulo r combines
with 53 modulo 120 to give one unit class modulo 120r. The corresponding
counts have the same main term. Averaging their differences over units
gives the bound needed for summation by parts.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta

private lemma ap_unit_sum {r : ℕ} [NeZero r] (m : ℕ) :
    (∑ v : (ZMod r)ˣ, if m % r = (v : ZMod r).val % r then (1 : ℝ) else 0) =
      if m.Coprime r then 1 else 0 := by
  simp only [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
  by_cases hc : m.Coprime r
  · obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime m r).2 hc
    rw [ite_eq_left hc, ← hu]
    simp only [Units.val_inj, sum_ite_eq, mem_univ, ite_true]
  · rw [ite_eq_right hc]
    exact sum_eq_zero fun v _ => ite_eq_right fun h =>
      hc ((ZMod.isUnit_iff_coprime m r).1 ⟨v, h.symm⟩)

private def ap_class_sum (N r u b : ℕ) : ℝ :=
  ∑ x ∈ range N, if (u * x) % 120 = 53 ∧ (u * x) % r = b % r then (1 : ℝ) else 0

private lemma ap_class_estimate {r b : ℕ} (hr : 0 < r) (hc : Nat.Coprime 120 r)
    (hb : b.Coprime r) (N u : ℕ) :
    |ap_class_sum N r u b - (if u.Coprime (120 * r) then
      (N : ℝ) / ((120 * r : ℕ) : ℝ) else 0)| ≤ 1 := by
  obtain ⟨a, h₁, h₂⟩ := Nat.chineseRemainder hc 53 b
  have ha : a.Coprime (120 * r) := Nat.coprime_mul_iff_right.mpr
    ⟨h₁.gcd_eq.trans (by decide : Nat.Coprime 53 120), h₂.gcd_eq.trans hb⟩
  have hclass (n : ℕ) : n % 120 = 53 ∧ n % r = b % r ↔ n % (120 * r) = a % (120 * r) := by
    change n ≡ 53 [MOD 120] ∧ n ≡ b [MOD r] ↔ n ≡ a [MOD 120 * r]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨fun h => ⟨h.1.trans h₁.symm, h.2.trans h₂.symm⟩,
      fun h => ⟨h.1.trans h₁, h.2.trans h₂⟩⟩
  have he : ap_class_sum N r u b = ((typeIPrefix N (120 * r) a u).card : ℝ) := by
    simp [ap_class_sum, typeIPrefix, hclass]
  rw [he]
  by_cases hu : u.Coprime (120 * r)
  · rw [ite_eq_left hu]
    exact typeIPrefix_error_abs_le_one (by positivity) hu N a
  · have hnone : typeIPrefix N (120 * r) a u = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hu ?_
      have heq : u * x ≡ a [MOD 120 * r] := (mem_filter.mp hx).2
      exact (Nat.coprime_mul_iff_left.mp (heq.gcd_eq.trans ha : (u * x).Coprime (120 * r))).1
    simp [hu, hnone]

private lemma ap_kernel_sum (H N r u : ℕ) (hr : 0 < r) :
    |∑ x ∈ range N, apKernel H r (u * x)| ≤ 2 := by
  by_cases hc : Nat.Coprime 30 r
  · have hcr : Nat.Coprime 120 r :=
      Nat.Coprime.of_dvd_left (by decide : 120 ∣ 30 ^ 3) (hc.pow_left 3)
    let : NeZero r := ⟨hr.ne'⟩
    have hφ : 0 < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
    have hd (v : (ZMod r)ˣ) :
        |ap_class_sum N r u 1 - ap_class_sum N r u (v : ZMod r).val| ≤ 2 := by
      have hv : (v : ZMod r).val.Coprime r := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact v.isUnit
      have h₁ := abs_le.mp (ap_class_estimate hr hcr (Nat.coprime_one_left r) N u)
      have h₂ := abs_le.mp (ap_class_estimate hr hcr hv N u)
      exact abs_le.mpr ⟨by linarith only [h₁, h₂], by linarith only [h₁, h₂]⟩
    have he : ∑ x ∈ range N, apKernel H r (u * x) = ap_class_sum N r u 1 -
        (∑ v : (ZMod r)ˣ, ap_class_sum N r u (v : ZMod r).val) / r.totient := by
      unfold ap_class_sum
      rw [sum_comm (s := univ), Finset.sum_div, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      by_cases hp : (u * x) % 120 = 53
      · simp only [apKernel, hp, true_and, hbKernel, ap_unit_sum]
        split_ifs <;> simp [one_div]
      · simp [apKernel, hp]
    rw [he, sub_div' hφ.ne', abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
    have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun v _ => hd v))
    rw [sum_sub_distrib, sum_const, sum_const, card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, nsmul_eq_mul] at hs
    simpa [mul_comm] using hs
  · simp [apKernel, hc]

private def apLongMask (H r n : ℕ) : ℝ := if n < H ∧ Odd n then apKernel H r n else 0

private lemma ap_masked_pair (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    apCentered H r (A * B) =
      ∑ x ∈ Ioc 0 H, ∑ y ∈ Ioc 0 H, A x * B y * apLongMask H r (x * y) := by
  rw [← hb_unfold H A B (apLongMask H r) (fun n hn => by simp [apLongMask, not_lt.mpr hn.le])]
  unfold apCentered apLongMask
  simp only [mul_ite, mul_zero, ← sum_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_Ico, mem_Ioc, Nat.odd_iff]
  omega

private lemma ap_mask_lt {H n : ℕ} (hn : n < H) (r : ℕ) :
    apLongMask H r n = apKernel H r n := by
  by_cases ho : Odd n
  · simp [apLongMask, hn, ho]
  · have hx : ¬ n % 120 = 53 := by rw [Nat.odd_iff] at ho; omega
    simp [apLongMask, ho, apKernel, hx]

private lemma ap_long_interval {H r : ℕ} (hr : 0 < r)
    (hpos : 0 < H) {u : ℕ} (hu : 0 < u)
    {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    |∑ x ∈ Ioc 0 H, r3Long H A x * apLongMask H r (u*x)| ≤ 4 * (1 + Real.log H) := by
  let B := (H-1) / u
  have hB : B ≤ H := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hm : Monotone (r3Long H A) := r3_long_increasing H ha
  have hl : r3Long H A B ≤ 1 + Real.log H := by
    refine (hm hB).trans ?_
    change (if H ≤ r3Cut H then 0 else A H) ≤ _
    split
    · linarith [Real.log_natCast_nonneg H]
    · exact ha.2 H
  have he : (∑ x ∈ Ioc 0 H, r3Long H A x * apLongMask H r (u*x)) =
      (∑ x ∈ range (B+1), r3Long H A x * apKernel H r (u*x)) := by
    have hs : Ioc 0 B ⊆ Ioc 0 H := Ioc_subset_Ioc_right hB
    have ht : Ioc 0 B ⊆ range (B+1) := fun x hx =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hx).2)
    have hxB (x : ℕ) : x ≤ B ↔ u*x < H := by
      unfold B
      rw [Nat.le_div_iff_mul_le hu, Nat.mul_comm]
      omega
    rw [← sum_subset hs, ← sum_subset ht]
    · apply sum_congr rfl
      intro x hx
      rw [ap_mask_lt ((hxB x).1 (mem_Ioc.mp hx).2)]
    · intro x hx hx'
      have h0 : x = 0 := by
        simp only [mem_Ioc, mem_range] at hx hx'
        omega
      simp [h0]
    · intro x hx hx'
      have h : ¬ u*x < H := fun h => hx' (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,(hxB x).2 h⟩)
      simp [apLongMask,h]
  rw [he]
  exact (r3_abel_bound _ (fun x => apKernel H r (u*x)) hm ArithmeticFunction.map_zero
    (fun N => ap_kernel_sum H N r u hr) B).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))

private lemma ap_long_vanish {H u : ℕ} (hH : 0 < H) (hu : r3Complement H < u)
    (r x : ℕ) (A : ArithmeticFunction ℝ) : r3Long H A x * apLongMask H r (u*x) = 0 := by
  change (if x ≤ r3Cut H then 0 else A x) * _ = 0
  split
  · exact zero_mul _
  next h =>
    have h₁ : (H:ℝ)^(439/1000 : ℝ) < u := Nat.lt_of_floor_lt hu
    have h₂ : (H:ℝ)^(561/1000 : ℝ) < x := Nat.lt_of_floor_lt (lt_of_not_ge h)
    have ht := (mul_le_mul_of_nonneg_right h₁.le (Real.rpow_nonneg (Nat.cast_nonneg H) _)).trans_lt
      (mul_lt_mul_of_pos_left h₂ (lt_trans (by positivity) h₁))
    rw [← Real.rpow_add (by positivity), show (439/1000 + 561/1000:ℝ) = 1 by norm_num,
      Real.rpow_one] at ht
    have hx : H < u*x := by exact_mod_cast ht
    simp [apLongMask, not_lt.mpr hx.le]

private lemma ap_typeI_pointwise {H r : ℕ} (hr : 0 < r) (hpos : 0 < H)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor H B 2) :
    |apCentered H r (B * r3Long H A)| ≤
      4 * (H:ℝ)^(439/1000 : ℝ) * (1+Real.log H)^5 := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hpos
  have hE : r3Complement H ≤ H := by
    have h := Nat.floor_mono (Real.rpow_le_self_of_one_le hH' (show (439/1000:ℝ) ≤ 1 by norm_num))
    simpa [r3Complement] using h
  have hs : Ioc 0 (r3Complement H) ⊆ Ioc 0 H := Ioc_subset_Ioc_right hE
  rw [ap_masked_pair, ← sum_subset hs]
  · have hL := Real.log_natCast_nonneg H
    have ht (u : ℕ) (hu : u ∈ Ioc 0 (r3Complement H)) :
        |∑ x ∈ Ioc 0 H, B u * r3Long H A x * apLongMask H r (u*x)| ≤
          (u.divisors.card : ℝ)^2 * (4 * (1 + Real.log H)^2) := by
      obtain ⟨hu,hu'⟩ := mem_Ioc.mp hu
      simp only [mul_assoc, ← mul_sum]
      rw [abs_mul]
      refine (mul_le_mul (hb _ hu (hu'.trans hE))
        (ap_long_interval hr hpos hu ha) (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right
      (r3_divisor_moment hpos 2 (ρ := 439/1000) (by norm_num) (by norm_num))
      (by positivity)).trans_eq ?_
    norm_num
    ring
  · intro u hu hu'
    have h : r3Complement H < u :=
      lt_of_not_ge fun h => hu' (mem_Ioc.mpr ⟨(mem_Ioc.mp hu).1, h⟩)
    refine sum_eq_zero fun x _ => ?_
    rw [mul_assoc, ap_long_vanish hpos h, mul_zero]

private lemma ap_long_of_pointwise {F : ℕ → ℕ → ℝ}
    (hf : ∀ k : ℕ, 0 < k → R3Pointwise k (F (2^k))) : APSaving F := by
  intro _ J ε he
  filter_upwards [r3_typeI_log_saving J 1 he, eventually_gt_atTop 0] with k hk hk' c hc
  have hs : highModuliAbove (49999/100000) k ⊆ oddInterval 0 (hbD k) := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu⟩,ho⟩
  simpa only [pow_one,scale] using hk _ (hf _ hk') _ hs c
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr))

private lemma ap_saving_add {F G K : ℕ → ℕ → ℝ}
    (he : ∀ H r, K H r = F H r + G H r)
    (hf : APSaving F) (hg : APSaving G) : APSaving K := by
  intro h J ε hε
  filter_upwards [hf h J _ (half_pos hε), hg h J _ (half_pos hε)] with k hk hk' c hc
  let S := highModuliAbove (49999/100000) k
  have he' : weightedError S c (K (2^k)) =
      weightedError S c (F (2^k)) + weightedError S c (G (2^k)) := by
    simp only [weightedError, he, mul_add, sum_add_distrib]
  rw [he']
  exact (abs_add_le _ _).trans ((add_le_add (hk c hc) (hk' c hc)).trans_eq (by ring))

private lemma ap_long_saving (A : ArithmeticFunction ℝ) (B : ℕ → ArithmeticFunction ℝ)
    (ha : R3Increasing A) (hb : ∀ H, R3Cofactor H (B H) 2) :
    APSaving (fun H r => apCentered H r (B H * r3Long H A)) := by
  apply ap_long_of_pointwise
  intro k _ r hr
  exact ap_typeI_pointwise hr.pos (by positivity) ha (hb _)

private lemma ap_centered_add (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    apCentered H r (A + B) = apCentered H r A + apCentered H r B := by
  simp only [apCentered, dyadicClosureGlobalAddApply, add_mul, sum_add_distrib]

/-- Adding the long logarithmic factor back to the pair. -/
theorem ap_pair_long (hp : APSaving (fun H r => apCentered H r (r3Pair H))) :
    APSaving apPair := by
  refine ap_saving_add ?_ hp (ap_long_saving log r3M r3_log_increasing
    (fun H => r3_moebius_cofactor H _ _))
  intro H r
  unfold apPair r3Pair r3L r3M
  rw [← ap_centered_add, mul_comm _ (r3Long H log), ← add_mul, r3Short_add_long]

/-- The quadruple has two long cases, separated according to the logarithmic factor. -/
theorem ap_quad_long (hq : APSaving (fun H r => apCentered H r (r3Quad H))) :
    APSaving apQuad := by
  have hl := ap_long_saving log (fun H => ((ζ : ArithmeticFunction ℝ) * r3M H) * r3M H)
    r3_log_increasing (fun H => r3_triple_cofactor r3_zeta_increasing H _)
  have hz := ap_long_saving (ζ : ArithmeticFunction ℝ) (fun H => r3Pair H * r3M H)
    r3_zeta_increasing (fun H => r3_short_triple_cofactor r3_log_increasing H _)
  refine ap_saving_add ?_ hq (ap_saving_add (fun _ _ => rfl) hl hz)
  intro H r
  let M := r3M H
  change apCentered H r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M)) = _
  rw [← ap_centered_add, ← ap_centered_add]
  congr 1
  unfold r3Quad r3Pair r3L r3Z
  calc
    _ = ((r3Short H log + r3Long H log) * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long]
    _ = (r3Short H log * M) * ((r3Short H (ζ : ArithmeticFunction ℝ) +
        r3Long H (ζ : ArithmeticFunction ℝ)) * M) +
        (r3Long H log * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long H (ζ : ArithmeticFunction ℝ), add_mul, add_mul]
    _ = _ := by dsimp [M]; ring

end HBFixedSieve
