import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.AnchoredQuarticDivisors
import Mathlib.Data.Int.ModEq
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.QuarticChineseRemainder

section

open scoped BigOperators

namespace BlomerPascadiResearch

def symmetricInterval (H : ℕ) : Finset ℤ := Finset.Icc (-(H : ℤ)) H

/-- A single residue class in [-H,H] has at most floor(2H/D)+1 elements. -/
theorem same_class_card (D H : ℕ) (s : Finset ℤ) (hs : s ⊆ symmetricInterval H)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [ZMOD (D : ℤ)]) :
    s.card ≤ 2 * H / D + 1 := by
  let t (x : ℤ) := (x + H).toNat
  have ht (x : ℤ) (hx : x ∈ s) : (t x : ℤ) = x + H := by
    apply Int.toNat_of_nonneg
    have hlo := (Finset.mem_Icc.mp (hs hx)).1
    omega
  calc
    _ ≤ (Finset.range (2 * H / D + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun x => t x / D)
      · intro x hx
        have hhi := (Finset.mem_Icc.mp (hs hx)).2
        have ht' := ht x hx
        have hle : t x ≤ 2 * H := by omega
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
      · intro x hx y hy he
        change t x / D = t y / D at he
        have hm : t x ≡ t y [MOD D] := by
          apply Int.natCast_modEq_iff.mp
          rw [ht x hx, ht y hy]
          exact (hc x hx y hy).add_right _
        have hxy : t x = t y := by
          calc
            _ = t x % D + D * (t x / D) := (Nat.mod_add_div ..).symm
            _ = t y % D + D * (t y / D) := by rw [show t x % D = t y % D from hm, he]
            _ = _ := Nat.mod_add_div ..
        have := ht x hx
        have := ht y hy
        omega
    _ = _ := Finset.card_range _

/-- Count a fiber of multiplication by t, even if t is a zero divisor modulo d. -/
theorem linear_fiber_card (d H : ℕ) (hd : 0 < d) (hdH : d ≤ H) (t : ℤ) (s : Finset ℤ)
    (hs : s ⊆ symmetricInterval H)
    (hprod : ∀ x ∈ s, ∀ y ∈ s, (x : ZMod d) * (t : ZMod d) = (y : ZMod d) * (t : ZMod d)) :
    s.card * d ≤ 3 * H * d.gcd t.natAbs := by
  let g := d.gcd t.natAbs
  let e := d / g
  have heg : e * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have heH : e ≤ H := (Nat.div_le_self _ _).trans hdH
  have hsame (x : ℤ) (hx : x ∈ s) (y : ℤ) (hy : y ∈ s) : x ≡ y [ZMOD (e : ℤ)] := by
    have hxy : x * t ≡ y * t [ZMOD (d : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      simpa only [Int.cast_mul] using hprod x hx y hy
    have hdiv := hxy.cancel_right_div_gcd (by exact_mod_cast hd)
    simpa only [e, g, Int.natCast_ediv, Int.gcd, Int.natAbs_natCast] using hdiv
  have hcard := same_class_card e H s hs hsame
  have hce : s.card * e ≤ 3 * H := by
    calc
      _ ≤ (2 * H / e + 1) * e := Nat.mul_le_mul_right _ hcard
      _ ≤ 2 * H + e := by rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ ≤ _ := by omega
  calc
    s.card * d = (s.card * e) * g := by rw [Nat.mul_assoc, heg]
    _ ≤ _ := Nat.mul_le_mul_right _ hce

/-- Split nonzero integers in a centered interval by sign and apply the positive gcd average. -/
theorem centered_nonzero_gcd_sum (d H : ℕ) (hd : 0 < d) :
    (∑ t ∈ (symmetricInterval H).erase 0, d.gcd t.natAbs) ≤ 2 * d.divisors.card * H := by
  classical
  let I := (symmetricInterval H).erase 0
  let J := Finset.Icc 1 H
  have hsign (P : ℤ → Prop) [DecidablePred P] (hf : Set.InjOn Int.natAbs (↑(I.filter P) : Set ℤ)) :
      (∑ t ∈ I.filter P, d.gcd t.natAbs) ≤ d.divisors.card * H := by
    apply le_trans ?_ (positive_difference_gcd_sum d H hd)
    rw [← Finset.sum_image hf]
    apply Finset.sum_le_sum_of_subset
    intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    have hx := Finset.mem_erase.mp (Finset.mem_filter.mp ht).1
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx.2
    obtain hp | hp := Int.natAbs_eq t <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hpos : Set.InjOn Int.natAbs (↑(I.filter (fun t => 0 ≤ t)) : Set ℤ) := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hxx := Int.natAbs_of_nonneg hx'
    have hyy := Int.natAbs_of_nonneg hy'
    omega
  have hneg : Set.InjOn Int.natAbs (↑(I.filter (fun t => ¬ 0 ≤ t)) : Set ℤ) := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    obtain hxx | hxx := Int.natAbs_eq x <;> obtain hyy | hyy := Int.natAbs_eq y <;> omega
  calc
    _ = _ := (Finset.sum_filter_add_sum_filter_not I (fun t => 0 ≤ t) (fun t => d.gcd t.natAbs)).symm
    _ ≤ d.divisors.card * H + d.divisors.card * H := Nat.add_le_add (hsign _ hpos) (hsign _ hneg)
    _ = _ := by ring

end BlomerPascadiResearch

end

section

open scoped BigOperators
open Matrix

namespace BlomerPascadiResearch

def shiftPairCount (H : ℕ) (k : ℤ) : ℕ :=
  (((Finset.range H) ×ˢ Finset.range H).filter (fun t => (t.2 : ℤ) - (t.1 : ℤ) = k)).card

theorem shift_pair_count_le (H : ℕ) (k : ℤ) : shiftPairCount H k ≤ H := by
  apply le_trans ?_ (le_of_eq (Finset.card_range H))
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro t ht
    exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  · intro t ht u hu he
    have ht' := (Finset.mem_filter.mp ht).2
    have hu' := (Finset.mem_filter.mp hu).2
    exact Prod.ext he (by omega)

/-- The exact convolution of two box weights, grouped by the signed difference. -/
theorem sum_box_differences {R : Type*} [AddCommMonoid R] (H : ℕ) (f : ℤ → R) :
    (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, f ((j : ℤ) - (i : ℤ))) =
      ∑ k ∈ symmetricInterval H, shiftPairCount H k • f k := by
  let s := (Finset.range H) ×ˢ Finset.range H
  let diff (t : ℕ × ℕ) : ℤ := (t.2 : ℤ) - (t.1 : ℤ)
  have hm (t : ℕ × ℕ) (ht : t ∈ s) : diff t ∈ symmetricInterval H := by
    have h1 := Finset.mem_range.mp (Finset.mem_product.mp ht).1
    have h2 := Finset.mem_range.mp (Finset.mem_product.mp ht).2
    exact Finset.mem_Icc.mpr ⟨by dsimp only [diff]; omega, by dsimp only [diff]; omega⟩
  have h := (Finset.sum_fiberwise_of_maps_to' (s := s) (t := symmetricInterval H) (g := diff)
    hm f).symm
  simpa only [s, diff, Finset.sum_product, Finset.sum_const, shiftPairCount] using h

noncomputable def translationMatrixSum {X : Type*} [Fintype X] [DecidableEq X]
    (U : ℤ → Matrix X X ℂ) (H : ℕ) := ∑ i ∈ Finset.range H, U (i : ℤ)

theorem translation_sum_gram {X : Type*} [Fintype X] [DecidableEq X]
    (U : ℤ → Matrix X X ℂ) (H : ℕ) (hadj : ∀ i, (U i).conjTranspose = U (-i))
    (hadd : ∀ i j, U i * U j = U (i + j)) :
    (translationMatrixSum U H).conjTranspose * translationMatrixSum U H =
      ∑ k ∈ symmetricInterval H, shiftPairCount H k • U k := by
  unfold translationMatrixSum
  simp only [Matrix.conjTranspose_sum, hadj, Finset.sum_mul, Finset.mul_sum, hadd,
    show ∀ i j : ℤ, -i + j = j - i by intros; omega]
  rw [Finset.sum_comm]
  exact sum_box_differences H U

theorem translation_sum_normal {X : Type*} [Fintype X] [DecidableEq X]
    (U : ℤ → Matrix X X ℂ) (H : ℕ) (hadj : ∀ i, (U i).conjTranspose = U (-i))
    (hadd : ∀ i j, U i * U j = U (i + j)) :
    translationMatrixSum U H * (translationMatrixSum U H).conjTranspose =
      (translationMatrixSum U H).conjTranspose * translationMatrixSum U H := by
  unfold translationMatrixSum
  simp only [Matrix.conjTranspose_sum, hadj, Finset.sum_mul, Finset.mul_sum, hadd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [add_comm]

theorem trace_four_weighted {X I : Type*} [Fintype X] [DecidableEq X]
    (s : Finset I) (w : I → ℂ) (M : I → Matrix X X ℂ) :
    ((∑ i ∈ s, w i • M i) ^ 4).trace =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ r ∈ s,
        (w i * w j * w k * w r) * (M r * M k * M j * M i).trace := by
  rw [show (∑ i ∈ s, w i • M i) ^ 4 =
    (∑ i ∈ s, w i • M i) * (∑ i ∈ s, w i • M i) * (∑ i ∈ s, w i • M i) *
    (∑ i ∈ s, w i • M i) by simp only [pow_succ, pow_zero, one_mul]]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  ring

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

private theorem pairedFactor_le_modulus (q : ℕ) (hq : 0 < q) (h : Fin 4 → ℤ) :
    pairedFactor q h ≤ q := by
  apply Nat.le_of_dvd hq
  unfold pairedFactor
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..)).trans q.prod_primeFactors_dvd

/-- Bound the sum of the exceptional factors by a one-dimensional average of gcds.
Choosing a singleton as an anchor removes the zero differences from the generic term. -/
theorem pairedFactor_tuple_sum {A : Type*} [Fintype A] [DecidableEq A] (q : ℕ) (hq : 0 < q)
    (b : A → ℤ) (R : ℕ) (hR : ∀ a, (∑ v : A, if v = a then 0 else q.gcd (b a - b v).natAbs) ≤ R) :
    (∑ h : Fin 4 → A, pairedFactor q (b ∘ h)) ≤
      3 * Fintype.card A ^ 2 * q + 4 * Fintype.card A * R ^ 3 := by
  classical
  let w (a v : A) := if v = a then 0 else q.gcd (b a - b v).natAbs
  let F (i : Fin 4) (a : A) (j : Fin 4) (v : A) :=
    if j = i then (if v = a then 1 else 0) else w a v
  let G (h : Fin 4 → A) := ∑ i : Fin 4, ∑ a : A, ∏ j, F i a j (h j)
  have hpoint (h : Fin 4 → A) : pairedFactor q (b ∘ h) ≤
      (if paired h then q else 0) + G h := by
    by_cases hp : paired h
    · rw [ite_eq_left hp]
      exact (pairedFactor_le_modulus q hq _).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right hp, zero_add]
      obtain ⟨i, hi⟩ := singleton_of_not_paired h hp
      have hprod : (∏ j, F i (h i) j (h j)) =
          ∏ j ∈ Finset.univ.erase i, q.gcd ((b ∘ h) i - (b ∘ h) j).natAbs := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        simp only [F, ite_true, mul_one]
        apply Finset.prod_congr rfl
        intro j hj
        have hj' := (Finset.mem_erase.mp hj).1
        have hne : h j ≠ h i := fun he => hj' (hi j he)
        simp [hj', w, hne]
      apply (pairedFactor_le_anchor q hq _ i).trans
      rw [← hprod]
      exact (Finset.single_le_sum (f := fun a => ∏ j, F i a j (h j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (h i))).trans
        (Finset.single_le_sum (f := fun i => ∑ a, ∏ j, F i a j (h j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hrows (i : Fin 4) (a : A) : (∏ j : Fin 4, ∑ v : A, F i a j v) ≤ R ^ 3 := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hi : (∑ v : A, F i a i v) = 1 := by simp [F]
    rw [hi, mul_one]
    calc
      _ ≤ ∏ _j ∈ (Finset.univ : Finset (Fin 4)).erase i, R := by
        apply Finset.prod_le_prod
        intro j hj
        simpa only [F, ite_eq_right (Finset.mem_erase.mp hj).1] using hR a
      _ = R ^ 3 := by simp
  have hgeneric : (∑ h, G h) ≤ 4 * Fintype.card A * R ^ 3 := by
    calc
      _ = ∑ i : Fin 4, ∑ a : A, ∏ j, ∑ v : A, F i a j v := by
        unfold G
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => (Fintype.prod_sum (F i a)).symm
      _ ≤ ∑ _i : Fin 4, ∑ _a : A, R ^ 3 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hrows i a
      _ = _ := by simp [mul_assoc]
  refine (Finset.sum_le_sum fun h _ => hpoint h).trans ?_
  rw [Finset.sum_add_distrib]
  apply Nat.add_le_add _ hgeneric
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact Nat.mul_le_mul_right q (card_paired_le A)

end BlomerPascadiResearch

end
