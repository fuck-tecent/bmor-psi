import Conjectures.Goldbach.OaildGoldRough.Short
import Conjectures.Goldbach.OaildGoldRough.FI.APDefs

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, FouvryIwaniec1983GoldbachUpperBound34over9
and logtrusoul's Dyadic2kLitHighModulusGhClosure and Dyadic2kLitRiNarrowStripSieve.
The residue is L and the summation endpoint may be smaller. -/

noncomputable section
namespace OaildInterior
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

def centered (e : Edge) (L r : ℕ) (F : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ (Ico 1 (e.atN L)).filter Odd, F n * apKernel L r n

def cutSum (e : Edge) (L : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ (Ico 1 (e.atN L)).filter Odd, f n * apKernel L r n

def Reduced (e : Edge) (b : ℕ) (B : ℕ → ArithmeticFunction ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∃ f : ℕ → ℝ, APValid (2^k) (e.atN L) (r3Power J b) b (B (2^k)) f ∧
      ∀ c : ℕ → ℝ, APSplit J k c →
        |weightedError (highModuliAbove (49999/100000) k) c (cutSum e L f)| ≤ ε * scale k

def pairSum (e : Edge) (H L r : ℕ) : ℝ :=
  centered e L r (log * truncatedMoebius (Nat.sqrt H))

def quadSum (e : Edge) (H L r : ℕ) : ℝ :=
  let M := truncatedMoebius (Nat.sqrt H)
  centered e L r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M))


def mask (E L r v : ℕ) : ℝ := if v < E ∧ Odd v then hbKernel L r v else 0

theorem pair_mask {E L r : ℕ} (A B : ArithmeticFunction ℝ) :
    (∑ v ∈ (Ico 1 E).filter Odd, (A * B) v * hbKernel L r v) =
      ∑ x ∈ Ioc 0 E, ∑ y ∈ Ioc 0 E, A x * B y * mask E L r (x*y) := by
  rw [← hb_unfold E A B (mask E L r) (fun n hn => by simp [mask, not_lt.mpr hn.le])]
  unfold mask
  simp only [mul_ite,mul_zero,← sum_filter]
  congr 1
  ext v
  simp only [mem_filter,mem_Ico,mem_Ioc,Nat.odd_iff]
  omega

theorem long_interval {H L r : ℕ} (hH : Even L) (hr : Odd r) (hc : L.Coprime r)
    (hpos : 0 < H) {u : ℕ} (hu : 0 < u)
    {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    |∑ x ∈ Ioc 0 H, r3Long H A x * mask H L r (u*x)| ≤ 4 * (1 + Real.log H) := by
  let B := (H-1) / u
  have hB : B ≤ H := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hm : Monotone (r3Long H A) := r3_long_increasing H ha
  have hl : r3Long H A B ≤ 1 + Real.log H := by
    refine (hm hB).trans ?_
    change (if H ≤ r3Cut H then 0 else A H) ≤ _
    split
    · linarith [Real.log_natCast_nonneg H]
    · exact ha.2 H
  have he : (∑ x ∈ Ioc 0 H, r3Long H A x * mask H L r (u*x)) =
      (∑ x ∈ range (B+1), r3Long H A x * r3OddKernel L r (u*x)) := by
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
      simp [mask, (hxB x).1 (mem_Ioc.mp hx).2, r3OddKernel]
    · intro x hx hx'
      have h0 : x = 0 := by
        simp only [mem_Ioc, mem_range] at hx hx'
        omega
      simp [h0]
    · intro x hx hx'
      have h : ¬ u*x < H := fun h => hx' (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,(hxB x).2 h⟩)
      simp [mask,h]
  rw [he]
  exact (r3_abel_bound _ (fun x => r3OddKernel L r (u*x)) hm ArithmeticFunction.map_zero
    (fun N => r3_odd_kernel_prefix hH hr hc N u) B).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))

theorem long_vanish {H u : ℕ} (hH : 0 < H) (hu : r3Complement H < u)
    (L r x : ℕ) (A : ArithmeticFunction ℝ) : r3Long H A x * mask H L r (u*x) = 0 := by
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
    simp [mask, not_lt.mpr hx.le]

theorem typeI_pointwise {H L r : ℕ} (hH : Even L) (hr : Odd r)
    (hc : L.Coprime r) (hpos : 0 < H)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor H B 2) :
    |∑ v ∈ (Ico 1 H).filter Odd, (B * r3Long H A) v * hbKernel L r v| ≤
      4 * (H:ℝ)^(439/1000 : ℝ) * (1+Real.log H)^5 := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hpos
  have hE : r3Complement H ≤ H := by
    have h := Nat.floor_mono (Real.rpow_le_self_of_one_le hH' (show (439/1000:ℝ) ≤ 1 by norm_num))
    simpa [r3Complement] using h
  have hs : Ioc 0 (r3Complement H) ⊆ Ioc 0 H := Ioc_subset_Ioc_right hE
  rw [pair_mask, ← sum_subset hs]
  · have hL := Real.log_natCast_nonneg H
    have ht (u : ℕ) (hu : u ∈ Ioc 0 (r3Complement H)) :
        |∑ x ∈ Ioc 0 H, B u * r3Long H A x * mask H L r (u*x)| ≤
          (u.divisors.card : ℝ)^2 * (4 * (1 + Real.log H)^2) := by
      obtain ⟨hu,hu'⟩ := mem_Ioc.mp hu
      simp only [mul_assoc, ← mul_sum]
      rw [abs_mul]
      refine (mul_le_mul (hb _ hu (hu'.trans hE))
        (long_interval hH hr hc hpos hu ha) (abs_nonneg _) (by positivity)).trans_eq ?_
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
    rw [mul_assoc, long_vanish hpos h, mul_zero]

private lemma long_increasing (H : ℕ) {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    R3Increasing (r3Long H A) := by
  refine ⟨r3_long_increasing H ha,fun n => ?_⟩
  change (if n ≤ r3Cut H then 0 else A n) ≤ _
  split
  · exact add_nonneg zero_le_one (Real.log_natCast_nonneg n)
  · exact ha.2 n

private lemma long_stable {H L : ℕ} (h : L ≤ H) (A : ArithmeticFunction ℝ) :
    r3Long L (r3Long H A) = r3Long H A := by
  have ht : r3Cut L ≤ r3Cut H :=
    Nat.floor_mono (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) (by norm_num))
  ext n
  change (if n ≤ r3Cut L then 0 else if n ≤ r3Cut H then 0 else A n) =
    if n ≤ r3Cut H then 0 else A n
  split
  next hn => rw [ite_eq_left (hn.trans ht)]
  next => rfl

variable (e : Edge)

private lemma type_pointwise {H L r : ℕ} (hL : Even L) (hpos : 0 < e.atN L)
    (hle : L ≤ H) (hr : Odd r)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor (e.atN L) B 2) :
    |centered e L r (B * r3Long H A)| ≤
      4 * (H:ℝ)^(439/1000 : ℝ) * (1+Real.log H)^5 := by
  have hlog := Real.log_natCast_nonneg H
  by_cases hc : L.Coprime r
  · have h := typeI_pointwise hL hr hc hpos (long_increasing H ha) hb
    rw [long_stable ((e.le L).trans hle)] at h
    have he : centered e L r (B * r3Long H A) = ∑ v ∈ (Ico 1 (e.atN L)).filter Odd, (B * r3Long H A) v * hbKernel L r v := by
      simp only [centered,apKernel,ite_eq_left hc]
    rw [he]
    refine h.trans ?_
    have hlog' := Real.log_natCast_nonneg (e.atN L)
    have hcast : (e.atN L:ℝ) ≤ H := Nat.cast_le.mpr ((e.le L).trans hle)
    have hlogle := Real.log_le_log (Nat.cast_pos.mpr hpos) hcast
    gcongr
  · simp [centered,apKernel,hc]
    positivity

private lemma ap_long_saving (A : ArithmeticFunction ℝ) (B : ℕ → ArithmeticFunction ℝ)
    (ha : R3Increasing A) (hb : ∀ H L, R3Cofactor L (B H) 2) :
    APSaving (fun H L r => centered e L r (B H * r3Long H A)) := by
  intro _ J ε he
  filter_upwards [r3_typeI_log_saving J 1 he,edge_ge] with k hk hed L hL hlo hle c hc
  have hpos : 0 < L := by
    have h : 0 < (2:ℕ)^k := by positivity
    omega
  have hs : highModuliAbove (49999/100000) k ⊆ oddInterval 0 (hbD k) := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu⟩,ho⟩
  have hf : R3Pointwise k (fun r => centered e L r (B (2^k) * r3Long (2^k) A)) :=
    fun _ hr => type_pointwise e hL (by have := (hed L hlo e).1; omega) hle hr ha (hb _ _)
  simpa only [pow_one,scale] using hk _ hf _ hs c
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr))

private lemma ap_saving_add {F G K : ℕ → ℕ → ℕ → ℝ}
    (he : ∀ H L r, K H L r = F H L r + G H L r)
    (hf : APSaving F) (hg : APSaving G) : APSaving K := by
  intro h J ε hε
  filter_upwards [hf h J _ (half_pos hε), hg h J _ (half_pos hε)] with k hk hk' L hL hlo hle c hc
  let S := highModuliAbove (49999/100000) k
  have he' : weightedError S c (K (2^k) L) =
      weightedError S c (F (2^k) L) + weightedError S c (G (2^k) L) := by
    simp only [weightedError, he, mul_add, sum_add_distrib]
  rw [he']
  exact (abs_add_le _ _).trans ((add_le_add (hk L hL hlo hle c hc)
    (hk' L hL hlo hle c hc)).trans_eq (by ring))

private lemma short_cofactor (H L : ℕ) : R3Cofactor L (r3Pair H * r3M H) 2 := by
  apply r3_cofactor_mul
  apply r3_cofactor_mul
  intro n _ hn
  rw [pow_zero,mul_one]
  change |if n ≤ r3Cut H then log n else 0| ≤ _
  split
  · rw [abs_of_nonneg (show 0 ≤ log n by rw [log_apply];exact Real.log_natCast_nonneg _)]
    exact (r3_log_increasing.1 hn).trans (r3_log_increasing.2 L)
  · rw [abs_zero]
    exact add_nonneg zero_le_one (Real.log_natCast_nonneg L)

private lemma ap_centered_add (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    centered e H r (A + B) = centered e H r A + centered e H r B := by
  simp only [centered, dyadicClosureGlobalAddApply, add_mul, sum_add_distrib]

/-- Adding the long logarithmic factor back to the pair. -/
theorem pair_long (hp : APSaving (fun H L r => centered e L r (r3Pair H))) :
    APSaving (pairSum e) := by
  refine ap_saving_add ?_ hp (ap_long_saving e log r3M r3_log_increasing
    (fun _ L => r3_moebius_cofactor L _ _))
  intro H L r
  unfold pairSum r3Pair r3L r3M
  rw [← ap_centered_add, mul_comm _ (r3Long H log), ← add_mul, r3Short_add_long]

/-- The quadruple has two long cases, separated according to the logarithmic factor. -/
theorem quad_long (hq : APSaving (fun H L r => centered e L r (r3Quad H))) :
    APSaving (quadSum e) := by
  have hl := ap_long_saving e log (fun H => ((ζ : ArithmeticFunction ℝ) * r3M H) * r3M H)
    r3_log_increasing (fun _ L => r3_triple_cofactor r3_zeta_increasing L _)
  have hz := ap_long_saving e (ζ : ArithmeticFunction ℝ) (fun H => r3Pair H * r3M H)
    r3_zeta_increasing short_cofactor
  refine ap_saving_add ?_ hq (ap_saving_add (fun _ _ _ => rfl) hl hz)
  intro H L r
  let M := r3M H
  change centered e L r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M)) = _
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

end OaildInterior
