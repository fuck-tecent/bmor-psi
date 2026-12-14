import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.BigOperators.Ring.Finset

/- DoubleSieve5TypeI2ShellSmoothingWeights -/
section SourceDoubleSieve5TypeI2ShellSmoothingWeights

/- Adapted from A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Compiler version 4.36.0, in namespace WangDS, with only needed auxiliary estimates. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical ContDiff

noncomputable section

/-- A smooth inward cutoff for a real interval, at a fixed boundary width. -/
def inwardCut (δ lo hi t : ℝ) : ℝ :=
  Real.smoothTransition ((t - lo) / δ) * Real.smoothTransition ((hi - t) / δ)

theorem inwardCut_nonneg (δ lo hi t : ℝ) : 0 ≤ inwardCut δ lo hi t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem inwardCut_le_one (δ lo hi t : ℝ) : inwardCut δ lo hi t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)

theorem inwardCut_contDiff (δ lo hi : ℝ) : ContDiff ℝ ∞ (inwardCut δ lo hi) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem inwardCut_eq_zero {δ lo hi t : ℝ} (hδ : 0 < δ) (ht : t ≤ lo ∨ hi ≤ t) :
    inwardCut δ lo hi t = 0 := by
  unfold inwardCut
  rcases ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le), mul_zero]

theorem inwardCut_eq_one {δ lo hi t : ℝ} (hδ : 0 < δ) (hl : lo + δ ≤ t) (hh : t ≤ hi - δ) :
    inwardCut δ lo hi t = 1 := by
  have h₁ : 1 ≤ (t - lo) / δ := (one_le_div hδ).2 (by linarith only [hl])
  have h₂ : 1 ≤ (hi - t) / δ := (one_le_div hδ).2 (by linarith only [hh])
  unfold inwardCut
  rw [Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂, one_mul]

def boundaryStrip (N : ℕ) (lo hi δ : ℝ) : Finset ℕ :=
  (Icc 1 N).filter fun n : ℕ =>
    (n : ℝ) ∈ Set.Icc lo (lo + δ) ∨ (n : ℝ) ∈ Set.Icc (hi - δ) hi

theorem inwardCut_eq_one_off_strip {N n : ℕ} {δ lo hi : ℝ}
    (hδ : 0 < δ) (hn : n ∈ Icc 1 N) (hlo : lo ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ hi)
    (h : n ∉ boundaryStrip N lo hi δ) : inwardCut δ lo hi n = 1 := by
  apply inwardCut_eq_one hδ
  · apply le_of_not_gt
    intro ht
    exact h (Finset.mem_filter.mpr ⟨hn, Or.inl ⟨hlo, ht.le⟩⟩)
  · apply le_of_not_gt
    intro ht
    exact h (Finset.mem_filter.mpr ⟨hn, Or.inr ⟨ht.le, hhi⟩⟩)

theorem card_natPoints_interval_le {a b : ℝ} {S : Finset ℕ} (hab : a ≤ b)
    (hS : ∀ n ∈ S, (n : ℝ) ∈ Set.Icc a b) : (S.card : ℝ) ≤ b - a + 1 := by
  by_cases h : S.Nonempty
  · let u := S.min' h
    let v := S.max' h
    have hu := hS u (Finset.min'_mem S h)
    have hv := hS v (Finset.max'_mem S h)
    have huv : u ≤ v := Finset.min'_le_max' S h
    have hsub : S ⊆ Icc u v := fun n hn =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
    calc
      _ ≤ ((Icc u v).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (v : ℝ) - u + 1 := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega : u ≤ v + 1), Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ _ := by linarith only [hu.1, hv.2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    linarith only [hab]

theorem boundaryStrip_card_le (N : ℕ) (lo hi δ : ℝ) (hδ : 0 ≤ δ) :
    ((boundaryStrip N lo hi δ).card : ℝ) ≤ 2 * (δ + 1) := by
  let L₀ := (Icc 1 N).filter fun n : ℕ => (n : ℝ) ∈ Set.Icc lo (lo + δ)
  let H₀ := (Icc 1 N).filter fun n : ℕ => (n : ℝ) ∈ Set.Icc (hi - δ) hi
  have h : boundaryStrip N lo hi δ = L₀ ∪ H₀ := by
    ext n
    simp only [boundaryStrip, L₀, H₀, Finset.mem_filter, Finset.mem_union]
    tauto
  have hl : (L₀.card : ℝ) ≤ δ + 1 := by
    have h := card_natPoints_interval_le (show lo ≤ lo + δ by linarith only [hδ])
      (S := L₀) (fun n hn => (Finset.mem_filter.mp hn).2)
    linarith only [h]
  have hh : (H₀.card : ℝ) ≤ δ + 1 := by
    have h := card_natPoints_interval_le (show hi - δ ≤ hi by linarith only [hδ])
      (S := H₀) (fun n hn => (Finset.mem_filter.mp hn).2)
    linarith only [h]
  rw [h]
  have hcount : ((L₀ ∪ H₀).card : ℝ) ≤ (L₀.card : ℝ) + H₀.card := by
    exact_mod_cast Finset.card_union_le L₀ H₀
  linarith only [hcount, hl, hh]

/-- The coefficients of an increasing sequence when written as a sum
of lower-threshold indicators. -/
def lowerIncrement (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | i + 1 => f (i + 1) - f i

theorem lowerIncrement_nonneg (f : ℕ → ℝ) (hf : Monotone f) (h₀ : 0 ≤ f 0) (n : ℕ) :
    0 ≤ lowerIncrement f n := by
  cases n with
  | zero => exact h₀
  | succ n => exact sub_nonneg.mpr (hf (Nat.le_succ n))

theorem sum_lowerIncrement (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), lowerIncrement f i) = f n := by
  induction n with
  | zero => simp [lowerIncrement]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [lowerIncrement]

theorem increasing_cut_expansion (f : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N) :
    (∑ i ∈ range (N + 1), if i ≤ n then lowerIncrement f i else 0) = f n := by
  rw [← Finset.sum_filter]
  have he : ((range (N + 1)).filter (fun i => i ≤ n)) = range (n + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he, sum_lowerIncrement]

theorem decreasing_cut_expansion (f : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N) :
    (∑ i ∈ range (N + 1), if n ≤ N - i then lowerIncrement (fun j => f (N - j)) i else 0) = f n := by
  calc
    _ = ∑ i ∈ range (N + 1),
        if i ≤ N - n then lowerIncrement (fun j => f (N - j)) i else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have he : n ≤ N - i ↔ i ≤ N - n := by omega
      simp [he]
    _ = _ := by
      rw [increasing_cut_expansion (fun j => f (N - j)) (Nat.sub_le ..), Nat.sub_sub_self hn]

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellSmoothingWeights

/- DoubleSieve5TypeI2ShellSmoothingMix -/
section SourceDoubleSieve5TypeI2ShellSmoothingMix

/- Adapted from A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Compiler version 4.36.0, in namespace WangDS, with only needed auxiliary estimates. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

/-- The twists only depend on the short scale and its coefficients. -/
def shortClosure (family : ℕ → Set TwoSmoothBox) (X : ℕ) : Set TwoSmoothBox :=
  {b | ∃ b₀ ∈ family X, b.short = b₀.short ∧ b.c = b₀.c}

theorem hasMaskedTwists_shortClosure {family : ℕ → Set TwoSmoothBox}
    (hf : HasMaskedTwists family) : HasMaskedTwists (shortClosure family) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hf ε hε
  refine ⟨C, hC, fun X b hX hb => ?_⟩
  obtain ⟨b₀, hb₀, hs, hc⟩ := hb
  rw [hs, hc]
  exact h X b₀ hX hb₀

abbrev CutKeys (X : ℕ) := Fin 6 → Fin (Y X + 1)

private def cutInterval (N : ℕ) (i j : Fin (N + 1)) : Set ℝ :=
  Set.Ioc ((i.val : ℝ) - 1) ((N - j.val : ℕ) : ℝ)

def clippedBox (X : ℕ) (b : TwoSmoothBox) (k : CutKeys X) : TwoSmoothBox :=
  { b with
    vCut := b.vCut ∩ cutInterval (Y X) (k 0) (k 1)
    wCut := b.wCut ∩ cutInterval (Y X) (k 2) (k 3)
    productCut := b.productCut ∩ cutInterval (Y X) (k 4) (k 5) }

private theorem ioc_inter_ioc (a b c d : ℝ) :
    Set.Ioc a b ∩ Set.Ioc c d = Set.Ioc (max a c) (min b d) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
  tauto

theorem fixedBox_clipped {X : ℕ} {K : ℝ} {b : TwoSmoothBox} (hb : FixedBox X b K) (k : CutKeys X) :
    FixedBox X (clippedBox X b k) K := by
  obtain ⟨hs, hl, hr, hlow, hhigh, hn, ⟨l₁, u₁, hv⟩, ⟨l₂, u₂, hw⟩, l₃, u₃, hlo, hhi, hp⟩ := hb
  refine ⟨hs, hl, hr, hlow, hhigh, hn, ?_, ?_, ?_⟩
  · simp only [clippedBox, hv, cutInterval, ioc_inter_ioc]
    exact ⟨_, _, rfl⟩
  · simp only [clippedBox, hw, cutInterval, ioc_inter_ioc]
    exact ⟨_, _, rfl⟩
  · simp only [clippedBox, hp, cutInterval, ioc_inter_ioc]
    exact ⟨_, _, hlo.trans (le_max_left _ _), (min_le_left _ _).trans hhi, rfl⟩

def cutArguments (X v w p : ℕ) : Fin 6 → ℕ := ![v, Y X - v, w, Y X - w, p, Y X - p]

def cutMixWeight (X : ℕ) (g : Fin 6 → ℕ → ℝ) (k : CutKeys X) : ℝ :=
  ∏ j : Fin 6, lowerIncrement (g j) (k j).val

theorem cutMixWeight_nonneg {X : ℕ} {g : Fin 6 → ℕ → ℝ} (hg : ∀ j, Monotone (g j))
    (h₀ : ∀ j, 0 ≤ g j 0) (k : CutKeys X) : 0 ≤ cutMixWeight X g k :=
  Finset.prod_nonneg fun j _ => lowerIncrement_nonneg (g j) (hg j) (h₀ j) (k j).val

theorem sum_cutMixWeight_le {X : ℕ} {g : Fin 6 → ℕ → ℝ}
    (h : ∀ j, g j (Y X) ∈ Set.Icc (0 : ℝ) 1) :
    (∑ k : CutKeys X, cutMixWeight X g k) ≤ 1 := by
  unfold cutMixWeight
  rw [← Fintype.prod_sum (fun (j : Fin 6) (i : Fin (Y X + 1)) => lowerIncrement (g j) i.val)]
  simp_rw [Fin.sum_univ_eq_sum_range, sum_lowerIncrement]
  exact Finset.prod_le_one₀ (fun j _ => (h j).1) (fun j _ => (h j).2)

private theorem cutMixWeight_sum {X v w p : ℕ} (g : Fin 6 → ℕ → ℝ)
    (hv : v ≤ Y X) (hw : w ≤ Y X) (hp : p ≤ Y X) :
    (∑ k : CutKeys X, if ∀ j : Fin 6, (k j).val ≤ cutArguments X v w p j then cutMixWeight X g k else 0) =
      ∏ j : Fin 6, g j (cutArguments X v w p j) := by
  have hprod (k : CutKeys X) : (if ∀ j : Fin 6, (k j).val ≤ cutArguments X v w p j then cutMixWeight X g k else 0) =
      ∏ j : Fin 6, if (k j).val ≤ cutArguments X v w p j then lowerIncrement (g j) (k j).val else 0 := by
    split_ifs with h
    · exact Finset.prod_congr rfl fun j _ => (ite_eq_left (h j)).symm
    · obtain ⟨j, hj⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (j : Fin 6) (i : Fin (Y X + 1)) =>
    if i.val ≤ cutArguments X v w p j then lowerIncrement (g j) i.val else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    if i ≤ cutArguments X v w p j then lowerIncrement (g j) i else 0)]
  apply increasing_cut_expansion
  fin_cases j <;> simp [cutArguments, hv, hw, hp]

private theorem mem_cutInterval {N n : ℕ} {i j : Fin (N + 1)} (hn : n ≤ N) :
    (n : ℝ) ∈ cutInterval N i j ↔ i.val ≤ n ∧ j.val ≤ N - n := by
  change ((i.val : ℝ) - 1 < (n : ℝ) ∧ (n : ℝ) ≤ (N - j.val : ℕ)) ↔ _
  have he : (i.val : ℝ) - 1 < (n : ℝ) ↔ i.val ≤ n := by
    rw [sub_lt_iff_lt_add]
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp, Nat.cast_lt]
    omega
  rw [he, Nat.cast_le]
  have hj := j.isLt
  omega

private theorem cut_key_test {X v w p : ℕ} (k : CutKeys X) (hv : v ≤ Y X)
    (hw : w ≤ Y X) (hp : p ≤ Y X) :
    ((v : ℝ) ∈ cutInterval (Y X) (k 0) (k 1) ∧ (w : ℝ) ∈ cutInterval (Y X) (k 2) (k 3) ∧
      (p : ℝ) ∈ cutInterval (Y X) (k 4) (k 5)) ↔
      ∀ j : Fin 6, (k j).val ≤ cutArguments X v w p j := by
  rw [mem_cutInterval hv, mem_cutInterval hw, mem_cutInterval hp]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, h₄, h₅⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩, h 4, h 5⟩

def cutWeightedBox (X : ℕ) (b : TwoSmoothBox) (g : Fin 6 → ℕ → ℝ)
    (mask : ℕ → ℕ → ℕ → Prop) (α : ℝ) : ℂ :=
  ∑ n ∈ dyad X b.short, ∑ v ∈ dyad X b.left, ∑ w ∈ dyad X b.right,
    if (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
      ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X ∧ mask n v w then
        ((∏ j : Fin 6, g j (cutArguments X v w (n * v * w) j) : ℝ) : ℂ) *
          (b.c n * smooth b.leftLog v * smooth b.rightLog w * e ((n * v * w : ℕ) * α))
    else 0

/-- At the integer inputs the smooth inward factors are a finite weighted
sum of sharp boxes. This identity also holds under each divisor mask. -/
theorem cutWeightedBox_eq_mix (X : ℕ) (b : TwoSmoothBox) (g : Fin 6 → ℕ → ℝ)
    (mask : ℕ → ℕ → ℕ → Prop) (α : ℝ) :
    cutWeightedBox X b g mask α =
      ∑ k : CutKeys X, (cutMixWeight X g k : ℂ) * boxSumWith X (clippedBox X b k) mask α := by
  unfold cutWeightedBox boxSumWith
  have hs (k : CutKeys X) : (clippedBox X b k).short = b.short := rfl
  have hv (k : CutKeys X) : (clippedBox X b k).left = b.left := rfl
  have hw (k : CutKeys X) : (clippedBox X b k).right = b.right := rfl
  simp only [hs, hv, hw, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (CutKeys X))) (t := dyad X b.short)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset (CutKeys X))) (t := dyad X b.left)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_comm (s := (univ : Finset (CutKeys X))) (t := dyad X b.right)]
  refine Finset.sum_congr rfl fun w hw => ?_
  let p := n * v * w
  let P := (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
    (p : ℝ) ∈ b.productCut ∧ p ≤ Y X ∧ mask n v w
  let a := b.c n * smooth b.leftLog v * smooth b.rightLog w * e ((p : ℝ) * α)
  have hb (k : CutKeys X) :
      ((n : ℝ) ∈ (clippedBox X b k).nCut ∧ (v : ℝ) ∈ (clippedBox X b k).vCut ∧
        (w : ℝ) ∈ (clippedBox X b k).wCut ∧
        (p : ℝ) ∈ (clippedBox X b k).productCut ∧ p ≤ Y X ∧ mask n v w) ↔
          P ∧ ((v : ℝ) ∈ cutInterval (Y X) (k 0) (k 1) ∧
            (w : ℝ) ∈ cutInterval (Y X) (k 2) (k 3) ∧ (p : ℝ) ∈ cutInterval (Y X) (k 4) (k 5)) := by
    simp only [P, clippedBox, Set.mem_inter_iff]
    tauto
  change (if P then ((∏ j : Fin 6, g j (cutArguments X v w p j) : ℝ) : ℂ) * a else 0) = _
  by_cases h : P
  · have hvY := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
    have hwY := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).2
    have hp : p ≤ Y X := h.2.2.2.2.1
    have he := cutMixWeight_sum g hvY hwY hp
    rw [ite_eq_left h, ← he, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases ht : ∀ j : Fin 6, (k j).val ≤ cutArguments X v w p j
    · have hclip := (hb k).2 ⟨h, (cut_key_test k hvY hwY hp).2 ht⟩
      rw [ite_eq_left ht, ite_eq_left hclip]
      rfl
    · have hclip : ¬ _ := fun hk => ht ((cut_key_test k hvY hwY hp).1 ((hb k).1 hk).2)
      rw [ite_eq_right ht, ite_eq_right hclip, Complex.ofReal_zero, zero_mul, mul_zero]
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hclip : ¬ _ := fun hk => h ((hb k).1 hk).1
    rw [ite_eq_right hclip, mul_zero]

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellSmoothingMix
