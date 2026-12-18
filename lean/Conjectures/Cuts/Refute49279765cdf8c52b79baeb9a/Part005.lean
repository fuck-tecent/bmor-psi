import Mathlib

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open scoped BigOperators ComplexConjugate

private theorem norm_sum_mul_sq_le {I : Type*} (s : Finset I) (f g : I → ℂ) :
    ‖∑ i ∈ s, f i * g i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖ ^ 2) * ∑ i ∈ s, ‖g i‖ ^ 2 := by
  have h := norm_sum_le s (fun i => f i * g i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun i => ‖g i‖))

theorem norm_bilinear_sum_pow_four_le {I J : Type*}
    (s : Finset I) (t : Finset J) (a : I → ℂ) (b : J → ℂ) (F : I → J → ℂ) :
    ‖∑ i ∈ s, ∑ j ∈ t, a i * b j * F i j‖ ^ 4 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) ^ 2 * (∑ j ∈ t, ‖b j‖ ^ 2) ^ 2 *
        ∑ j ∈ t, ∑ k ∈ t, ‖∑ i ∈ s, F i j * conj (F i k)‖ ^ 2 := by
  let row (i : I) := ∑ j ∈ t, b j * F i j
  let A := ∑ i ∈ s, ‖a i‖ ^ 2
  let B := ∑ j ∈ t, ‖b j‖ ^ 2
  let E := ∑ i ∈ s, ‖row i‖ ^ 2
  let R (j k : J) := ∑ i ∈ s, F i j * conj (F i k)
  let W (p : J × J) := b p.1 * conj (b p.2)
  let C (i : I) (j k : J) := (b j * conj (b k)) * (F i j * conj (F i k))
  have hrow (i : I) : ‖row i‖ ^ 2 = (∑ j ∈ t, ∑ k ∈ t, C i j k).re := by
    calc
      _ = (row i * conj (row i)).re := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      _ = _ := by
        congr 1
        simp only [row, map_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, map_mul]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        dsimp [C]
        ac_rfl
  have hE : E = (∑ p ∈ t ×ˢ t, W p * R p.1 p.2).re := by
    simp only [E, hrow, ← Complex.re_sum]
    congr 1
    calc
      _ = ∑ j ∈ t, ∑ i ∈ s, ∑ k ∈ t, C i j k := Finset.sum_comm
      _ = ∑ j ∈ t, ∑ k ∈ t, ∑ i ∈ s, C i j k := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_product]
        simp only [W, R, C, Finset.mul_sum]
  have hW : (∑ p ∈ t ×ˢ t, ‖W p‖ ^ 2) = B ^ 2 := by
    rw [Finset.sum_product]
    simp only [W, norm_mul, Complex.norm_conj, mul_pow]
    rw [pow_two B]
    simp only [B, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]
  have hsq : E ^ 2 ≤ B ^ 2 * ∑ j ∈ t, ∑ k ∈ t, ‖R j k‖ ^ 2 := by
    have h := norm_sum_mul_sq_le (t ×ˢ t) W (fun p => R p.1 p.2)
    rw [hW] at h
    have hnonneg : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simpa only [Finset.sum_product] using
      (pow_le_pow_left₀ hnonneg (hE.trans_le (Complex.re_le_norm _)) 2).trans h
  have hfirst : ‖∑ i ∈ s, ∑ j ∈ t, a i * b j * F i j‖ ^ 2 ≤ A * E := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact norm_sum_mul_sq_le s a row
  calc
    _ = (‖∑ i ∈ s, ∑ j ∈ t, a i * b j * F i j‖ ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ (A * E) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ = A ^ 2 * E ^ 2 := mul_pow _ _ _
    _ ≤ A ^ 2 * (B ^ 2 * ∑ j ∈ t, ∑ k ∈ t, ‖R j k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by simp only [A, B, R, mul_assoc]

def typeIIKernel (L X : ℕ) (f : ℕ → ℂ) (i j : ℕ) : ℂ :=
  if L ≤ i * j ∧ i * j ≤ X then f (i * j) else 0

theorem norm_typeII_sum_pow_four_le (s t : Finset ℕ) (a b f : ℕ → ℂ) (L X : ℕ) :
    ‖∑ i ∈ s, ∑ j ∈ t, a i * b j * typeIIKernel L X f i j‖ ^ 4 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) ^ 2 * (∑ j ∈ t, ‖b j‖ ^ 2) ^ 2 *
        ∑ j ∈ t, ∑ k ∈ t,
          ‖∑ i ∈ s, typeIIKernel L X f i j * conj (typeIIKernel L X f i k)‖ ^ 2 :=
  norm_bilinear_sum_pow_four_le s t a b (typeIIKernel L X f)

theorem dense_large_column_correlations {I J : Type*} (s : Finset I) (t : Finset J)
    (hs : s.Nonempty) (F : I → J → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ i ∈ s, ∀ j ∈ t, ‖F i j‖ ≤ 1)
    (hlower : δ * (s.card : ℝ) ^ 2 * (t.card : ℝ) ^ 2 ≤
      ∑ j ∈ t, ∑ k ∈ t, ‖∑ i ∈ s, F i j * conj (F i k)‖ ^ 2) :
    (δ / 2) * (t.card : ℝ) ^ 2 ≤
      (((t ×ˢ t).filter (fun p : J × J =>
        (δ / 2) * (s.card : ℝ) ≤ ‖∑ i ∈ s, F i p.1 * conj (F i p.2)‖)).card : ℝ) := by
  classical
  let U := t ×ˢ t
  let R (p : J × J) := ‖∑ i ∈ s, F i p.1 * conj (F i p.2)‖
  let good (p : J × J) := (δ / 2) * (s.card : ℝ) ≤ R p
  have hR (p : J × J) (hp : p ∈ U) : R p ≤ (s.card : ℝ) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    calc
      _ ≤ ∑ i ∈ s, ‖F i p.1 * conj (F i p.2)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_one₀ (hF i hi _ h₁) (norm_nonneg _) (hF i hi _ h₂)
      _ = _ := by simp
  have hpoint (p : J × J) (hp : p ∈ U) :
      R p ^ 2 ≤ (s.card : ℝ) ^ 2 * (δ / 2 + if good p then 1 else 0) := by
    have hr := hR p hp
    have hr0 : 0 ≤ R p := norm_nonneg _
    by_cases hg : good p
    · rw [if_pos hg]
      exact (pow_le_pow_left₀ hr0 hr 2).trans (le_mul_of_one_le_right (sq_nonneg _)
        (by linarith))
    · rw [if_neg hg, add_zero]
      have hrδ : R p ≤ (δ / 2) * (s.card : ℝ) := (lt_of_not_ge hg).le
      calc
        R p ^ 2 = R p * R p := pow_two _
        _ ≤ ((δ / 2) * (s.card : ℝ)) * (s.card : ℝ) :=
          mul_le_mul hrδ hr hr0 (by positivity)
        _ = _ := by ring
  have hsum : δ * (s.card : ℝ) ^ 2 * (t.card : ℝ) ^ 2 ≤ ∑ p ∈ U, R p ^ 2 := by
    simpa only [U, R, Finset.sum_product] using hlower
  have hupper := hsum.trans (Finset.sum_le_sum hpoint)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter] at hupper
  have hcard : (U.card : ℝ) = (t.card : ℝ) ^ 2 := by
    simp only [U, Finset.card_product, Nat.cast_mul, pow_two]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hupper
  have hspos : 0 < (s.card : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hs.card_pos) _
  have hcancel : δ * (t.card : ℝ) ^ 2 ≤ (t.card : ℝ) ^ 2 * (δ / 2) + ((U.filter good).card : ℝ) :=
    (mul_le_mul_iff_right₀ hspos).mp (by
      calc
        _ = δ * (s.card : ℝ) ^ 2 * (t.card : ℝ) ^ 2 := by ring
        _ ≤ _ := hupper)
  change _ ≤ ((U.filter good).card : ℝ)
  linarith

end PrimeUniformity

end

section
namespace PrimeUniformity

open scoped BigOperators

noncomputable def survivingWeight {ι α : Type*} (I : Finset ι) (X : Finset α)
    (bad : ι → α → Prop) (w : α → ℝ) : ℝ := by
  classical
  exact ∑ x ∈ X with ∀ i ∈ I, ¬ bad i x, w x

noncomputable def intersectionWeight {ι α : Type*} (J : Finset ι) (X : Finset α)
    (bad : ι → α → Prop) (w : α → ℝ) : ℝ := by
  classical
  exact ∑ x ∈ X with ∀ i ∈ J, bad i x, w x

noncomputable def truncation {ι α : Type*} (I : Finset ι) (X : Finset α)
    (bad : ι → α → Prop) (w : α → ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (L + 1), (-1 : ℝ) ^ j *
    ∑ J ∈ I.powersetCard j, intersectionWeight J X bad w

private noncomputable def binomialTruncation (n L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (L + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ)

private noncomputable def badIndices {ι α : Type*} (I : Finset ι) (bad : ι → α → Prop)
    (x : α) : Finset ι := by
  classical exact I.filter fun i => bad i x

private theorem binomialTruncation_zero (L : ℕ) : binomialTruncation 0 L = 1 := by
  simp [binomialTruncation, Finset.sum_range_succ', Nat.choose_eq_zero_of_lt]

private theorem binomialTruncation_succ (n L : ℕ) :
    binomialTruncation (n + 1) L = (-1 : ℝ) ^ L * (n.choose L : ℝ) := by
  unfold binomialTruncation
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := L))

private noncomputable def subsetsAllBad {ι α : Type*} (I : Finset ι) (bad : ι → α → Prop)
    (x : α) (j : ℕ) : Finset (Finset ι) := by
  classical
  exact (I.powersetCard j).filter fun J => ∀ i ∈ J, bad i x

private theorem count_subset_badIndices {ι α : Type*} (I : Finset ι) (bad : ι → α → Prop)
    (x : α) (j : ℕ) :
    (subsetsAllBad I bad x j).card = (badIndices I bad x).card.choose j := by
  classical
  have h : subsetsAllBad I bad x j = (badIndices I bad x).powersetCard j := by
    ext J
    simp only [subsetsAllBad, badIndices, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨fun i hi => Finset.mem_filter.mpr ⟨h₁ hi, h₃ i hi⟩, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨fun i hi => (Finset.mem_filter.mp (h₁ hi)).1, h₂⟩,
        fun i hi => (Finset.mem_filter.mp (h₁ hi)).2⟩
  rw [h, Finset.card_powersetCard]

private theorem truncation_eq_sum {ι α : Type*} (I : Finset ι) (X : Finset α)
    (bad : ι → α → Prop) (w : α → ℝ) (L : ℕ) :
    truncation I X bad w L =
      ∑ x ∈ X, w x * binomialTruncation (badIndices I bad x).card L := by
  classical
  unfold truncation intersectionWeight binomialTruncation
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  have hterm (x : α) (j : ℕ) :
      ∑ J ∈ I.powersetCard j, (-1 : ℝ) ^ j * (if ∀ i ∈ J, bad i x then w x else 0) =
        w x * ((-1 : ℝ) ^ j * ((badIndices I bad x).card.choose j : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    change (-1 : ℝ) ^ j * (∑ _J ∈ subsetsAllBad I bad x j, w x) = _
    rw [Finset.sum_const, nsmul_eq_mul, count_subset_badIndices] <;> ring
  calc
    _ = ∑ j ∈ Finset.range (L + 1), ∑ x ∈ X, ∑ J ∈ I.powersetCard j,
        (-1 : ℝ) ^ j * (if ∀ i ∈ J, bad i x then w x else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ x ∈ X, ∑ j ∈ Finset.range (L + 1), ∑ J ∈ I.powersetCard j,
        (-1 : ℝ) ^ j * (if ∀ i ∈ J, bad i x then w x else 0) := Finset.sum_comm
    _ = _ := by simp_rw [hterm]

private theorem badIndices_card_eq_zero_iff {ι α : Type*}
    (I : Finset ι) (bad : ι → α → Prop) (x : α) :
    (badIndices I bad x).card = 0 ↔ ∀ i ∈ I, ¬ bad i x := by
  classical
  simp [badIndices, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem bonferroni {ι α : Type*} (I : Finset ι) (X : Finset α)
    (bad : ι → α → Prop) (w : α → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x)
    (L : ℕ) (hL : Odd L) :
    truncation I X bad w L ≤ survivingWeight I X bad w ∧
      survivingWeight I X bad w ≤ truncation I X bad w (L + 1) := by
  classical
  have hsign : Even (L + 1) := hL.add_odd odd_one
  have hpoint (n : ℕ) :
      binomialTruncation n L ≤ (if n = 0 then 1 else 0 : ℝ) ∧
        (if n = 0 then 1 else 0 : ℝ) ≤ binomialTruncation n (L + 1) := by
    cases n with
    | zero => simp [binomialTruncation_zero]
    | succ n =>
      rw [binomialTruncation_succ, binomialTruncation_succ, hL.neg_one_pow, hsign.neg_one_pow]
      simp
  have hsurv : survivingWeight I X bad w =
      ∑ x ∈ X, w x * (if (badIndices I bad x).card = 0 then 1 else 0 : ℝ) := by
    unfold survivingWeight
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have hcard := badIndices_card_eq_zero_iff I bad x
    by_cases hx : ∀ i ∈ I, ¬ bad i x
    · rw [if_pos hx, if_pos (hcard.mpr hx), mul_one]
    · rw [if_neg hx, if_neg (mt hcard.mp hx), mul_zero]
  rw [truncation_eq_sum, truncation_eq_sum, hsurv]
  exact ⟨Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hpoint _).1 (hw x hx),
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hpoint _).2 (hw x hx)⟩

end PrimeUniformity

end

section
namespace Jsp000881

export PrimeUniformity (survivingWeight intersectionWeight truncation bonferroni)

end Jsp000881

end
