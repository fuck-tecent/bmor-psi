import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleSquareCore
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleTailCount
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LiouvilleAffine

open Polynomial Finset LiouvilleSquare LiouvilleTail
open scoped Classical

variable {K : Type*} [Field K]

noncomputable def shortSet (K : Type*) [Field K] [Fintype K] (B : ℕ) : Finset K[X] :=
  (range (B + 1)).biUnion fun j => univ.image (P (K := K) j)

theorem mem_shortSet [Fintype K] {B : ℕ} {d : K[X]} :
    d ∈ shortSet K B ↔ d.Monic ∧ d.natDegree ≤ B := by
  simp only [shortSet, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, c, rfl⟩
    exact ⟨P_monic j c, by rw [P_degree]; omega⟩
  · rintro ⟨hm, he⟩
    refine ⟨d.natDegree, by omega, (boxEquiv K _).symm ⟨d, hm, rfl⟩, ?_⟩
    rw [← boxEquiv_val, Equiv.apply_symm_apply]

noncomputable def divisorTuples (K : Type*) [Field K] [Fintype K] (L B : ℕ) :
    Finset (Fin L → K[X]) := Fintype.piFinset (fun _ => shortSet K B)

theorem product_expansion [Fintype K] {L : ℕ} (h : Fin L → K[X]) {F : K[X]}
    (hm : ∀ i, (F + h i).Monic) (B : ℕ) :
    (∏ i, truncated B (F + h i)) = ∑ d ∈ divisorTuples K L B,
      if ∀ i, d i ^ 2 ∣ F + h i then ∏ i, mu ((F + h i) / d i ^ 2) else 0 := by
  classical
  simp_rw [truncated_eq_squareDivisor_sum (hm _) B (shortSet K B) (fun _ => mem_shortSet)]
  rw [Finset.prod_univ_sum]
  apply sum_congr rfl
  intro d _
  by_cases hd : ∀ i, d i ^ 2 ∣ F + h i
  · simp [hd]
  · obtain ⟨i, hi⟩ := not_forall.mp hd
    simp only [hd, ite_false]
    apply prod_eq_zero (mem_univ i)
    simp [hi]

/-- No pairwise coprimality of the square factors is needed. -/
theorem affine_quotient {D d R G h : K[X]} (hd : d ≠ 0) (hdD : d ∣ D)
    (hR : d ^ 2 ∣ R + h) :
    (R + D ^ 2 * G + h) / d ^ 2 = (D / d) ^ 2 * G + (R + h) / d ^ 2 := by
  have he1 := EuclideanDomain.mul_div_cancel' hd hdD
  have he2 := EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hd) hR
  have hfactor : R + D ^ 2 * G + h = d ^ 2 * ((D / d) ^ 2 * G + (R + h) / d ^ 2) := by
    rw [mul_add, ← mul_assoc, ← mul_pow, he1, he2]
    ring
  conv_lhs => lhs; rw [hfactor]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hd)

theorem affine_dvd_iff {D d R G h : K[X]} (hdD : d ∣ D) :
    d ^ 2 ∣ R + D ^ 2 * G + h ↔ d ^ 2 ∣ R + h := by
  rw [show R + D ^ 2 * G + h = D ^ 2 * G + (R + h) by ring]
  exact dvd_add_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hdD 2) G)

private abbrev MonicN (K : Type*) [Field K] (n : ℕ) := {f : K[X] // f.Monic ∧ f.natDegree = n}

private noncomputable def splitEquiv (Q : K[X]) (hQ : Q.Monic) (n : ℕ) (hn : Q.natDegree ≤ n) :
    MonicN K n ≃ (degreeLT K Q.natDegree × MonicN K (n - Q.natDegree)) where
  toFun f := (⟨f.1 %ₘ Q, mem_degreeLT.mpr ((degree_modByMonic_lt _ hQ).trans_eq
    (degree_eq_natDegree hQ.ne_zero))⟩,
    ⟨f.1 /ₘ Q, by
      change (f.1 /ₘ Q).leadingCoeff = 1
      rw [leadingCoeff_divByMonic_of_monic hQ, f.property.1.leadingCoeff]
      rw [degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree f.property.1.ne_zero, f.property.2]
      exact_mod_cast hn,
      by rw [natDegree_divByMonic _ hQ, f.property.2]⟩)
  invFun z := ⟨z.1.1 + Q * z.2.1, by
    have hd : z.1.1.degree < (Q * z.2.1).degree := by
      apply (mem_degreeLT.mp z.1.property).trans_le
      rw [degree_eq_natDegree (mul_ne_zero hQ.ne_zero z.2.property.1.ne_zero),
        natDegree_mul hQ.ne_zero z.2.property.1.ne_zero]
      exact_mod_cast Nat.le_add_right _ _
    exact ⟨(hQ.mul z.2.property.1).add_of_right hd, by
      rw [natDegree_add_eq_right_of_degree_lt hd, natDegree_mul hQ.ne_zero z.2.property.1.ne_zero,
        z.2.property.2]; omega⟩⟩
  left_inv f := Subtype.ext (modByMonic_add_div _ _)
  right_inv z := by
    have h := div_modByMonic_unique (g := Q) (f := z.1.1 + Q * z.2.1) z.2.1 z.1.1 hQ
      ⟨rfl, (mem_degreeLT.mp z.1.property).trans_eq (degree_eq_natDegree hQ.ne_zero).symm⟩
    exact Prod.ext (Subtype.ext h.2) (Subtype.ext h.1)

noncomputable def residue (k : ℕ) (a : Fin k → K) : K[X] := ((degreeLTEquiv K k).symm a).1

theorem sum_monic_split [Fintype K] (Q : K[X]) (hQ : Q.Monic) (n : ℕ)
    (hn : Q.natDegree ≤ n) (g : K[X] → ℤ) :
    (∑ c : Fin n → K, g (P n c)) =
      ∑ a : Fin Q.natDegree → K, ∑ b : Fin (n - Q.natDegree) → K,
        g (residue Q.natDegree a + Q * P (n - Q.natDegree) b) := by
  let e := (boxEquiv K n).trans ((splitEquiv Q hQ n hn).trans
    ((degreeLTEquiv K Q.natDegree).toEquiv.prodCongr (boxEquiv K (n - Q.natDegree)).symm))
  have he (z : (Fin Q.natDegree → K) × (Fin (n - Q.natDegree) → K)) :
      P n (e.symm z) = residue Q.natDegree z.1 + Q * P (n - Q.natDegree) z.2 := by
    rw [← boxEquiv_val, ← boxEquiv_val]
    change ((boxEquiv K n) ((boxEquiv K n).symm _)).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  calc
    _ = ∑ z, g (P n (e.symm z)) := (e.symm.sum_comp (fun c => g (P n c))).symm
    _ = _ := by simp_rw [he]; exact Fintype.sum_prod_type _

noncomputable def commonRoot {L : ℕ} (d : Fin L → K[X]) : K[X] := ∏ i, d i

theorem commonRoot_monic {L : ℕ} {d : Fin L → K[X]} (hd : ∀ i, (d i).Monic) :
    (commonRoot d).Monic := monic_prod_of_monic _ _ (fun i _ => hd i)

theorem commonRoot_degree_le {L B : ℕ} {d : Fin L → K[X]} (hd : ∀ i, (d i).natDegree ≤ B) :
    (commonRoot d ^ 2).natDegree ≤ 2 * (L * B) := by
  have hdeg : (commonRoot d).natDegree ≤ L * B := calc
    _ ≤ ∑ i : Fin L, (d i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _ : Fin L, B := sum_le_sum (fun i _ => hd i)
    _ = _ := by simp
  rw [natDegree_pow]
  omega

private theorem dvd_commonRoot {L : ℕ} (d : Fin L → K[X]) (i : Fin L) : d i ∣ commonRoot d :=
  dvd_prod_of_mem d (mem_univ i)

noncomputable def affineSum [Fintype K] {L : ℕ} (n : ℕ) (h d : Fin L → K[X]) : ℤ :=
  let D := commonRoot d
  let k := (D ^ 2).natDegree
  ∑ a : Fin k → K,
    let R := residue k a
    if ∀ i, d i ^ 2 ∣ R + h i then
      ∑ b : Fin (n - k) → K, ∏ i, mu ((D / d i) ^ 2 * P (n - k) b + (R + h i) / d i ^ 2)
    else 0

theorem tuple_sum_eq_affineSum [Fintype K] {L : ℕ} (n : ℕ) (h d : Fin L → K[X])
    (hd : ∀ i, (d i).Monic) (hn : (commonRoot d ^ 2).natDegree ≤ n) :
    (∑ c : Fin n → K, if ∀ i, d i ^ 2 ∣ P n c + h i
      then ∏ i, mu ((P n c + h i) / d i ^ 2) else 0) = affineSum n h d := by
  let D := commonRoot d
  have hD := (commonRoot_monic hd).pow 2
  let k := (D ^ 2).natDegree
  let g (f : K[X]) : ℤ :=
    if ∀ i, d i ^ 2 ∣ f + h i then ∏ i, mu ((f + h i) / d i ^ 2) else 0
  change (∑ c : Fin n → K, g (P n c)) = _
  rw [sum_monic_split (D ^ 2) hD n hn g]
  unfold affineSum
  apply sum_congr rfl
  intro a _
  let R := residue k a
  have he (b : Fin (n - k) → K) (i : Fin L) :
      d i ^ 2 ∣ R + D ^ 2 * P (n - k) b + h i ↔ d i ^ 2 ∣ R + h i :=
    affine_dvd_iff (dvd_commonRoot d i)
  by_cases hR : ∀ i, d i ^ 2 ∣ R + h i
  · change (∑ b : Fin (n - k) → K, g (R + D ^ 2 * P (n - k) b)) = if _ then _ else _
    rw [ite_eq_left hR]
    apply sum_congr rfl
    intro b _
    have hall : ∀ i, d i ^ 2 ∣ R + D ^ 2 * P (n - k) b + h i := fun i => (he b i).2 (hR i)
    unfold g
    rw [ite_eq_left hall]
    apply prod_congr rfl
    intro i _
    rw [affine_quotient (hd i).ne_zero (dvd_commonRoot d i) (hR i)]
  · change (∑ b : Fin (n - k) → K, g (R + D ^ 2 * P (n - k) b)) = if _ then _ else _
    rw [ite_eq_right hR]
    apply sum_eq_zero
    intro b _
    have hbad : ¬ ∀ i, d i ^ 2 ∣ R + D ^ 2 * P (n - k) b + h i :=
      fun hh => hR (fun i => (he b i).1 (hh i))
    simp [g, hbad]

/-- Exact reduction to finitely many simultaneous residue classes and affine Möbius correlations.
Each common modulus has degree at most `2 * (L * B)`. -/
theorem truncated_correlation_eq_sum_affine [Fintype K] {L : ℕ} (n B : ℕ) (h : Fin L → K[X])
    (hm : ∀ (c : Fin n → K) (i : Fin L), (P n c + h i).Monic)
    (hn : 2 * (L * B) ≤ n) :
    (∑ c : Fin n → K, ∏ i, truncated B (P n c + h i)) =
      ∑ d ∈ divisorTuples K L B, affineSum n h d := by
  simp_rw [product_expansion h (hm _) B]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hmem (i : Fin L) := mem_shortSet.mp (Fintype.mem_piFinset.mp hd i)
  exact tuple_sum_eq_affineSum n h d (fun i => (hmem i).1)
    ((commonRoot_degree_le (fun i => (hmem i).2)).trans hn)

end LiouvilleAffine
