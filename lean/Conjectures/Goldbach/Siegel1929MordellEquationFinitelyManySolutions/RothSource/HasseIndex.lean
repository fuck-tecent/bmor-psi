import Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.RothSource.SiegelLemma
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Proof source from Goldbach-Proofs, credited to @lapluma86, verified commit 9a27a7c92.
-- Repository revision: 7000415504280c6fe46b4a8e6153e8fc313155f2; original file lean/Conjectures/Goldbach/Roth1955RationalApproximationAlgebraicIrrationals/HasseIndex.lean
-- Original SHA256: c93b7d783f8b45ea74a7b60c56091c675698949f0732dd01950e6d1de79748aa.
-- Adaptation: change module and namespace names only; see the repository LICENSE.


namespace Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955

open scoped BigOperators

/-- Convert a finite multi-index Fin m → ℕ into a Finsupp exponent Fin m →₀ ℕ. -/
noncomputable def toExp {m : ℕ} (i : Fin m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm i

@[simp] lemma toExp_apply {m : ℕ} (i : Fin m → ℕ) (j : Fin m) : toExp i j = i j := by
  simp [toExp]

@[simp] lemma toExp_zero {m : ℕ} : toExp (0 : Fin m → ℕ) = 0 := by
  ext j; simp

@[simp] lemma toExp_add {m : ℕ} (i₁ i₂ : Fin m → ℕ) :
    toExp (i₁ + i₂) = toExp i₁ + toExp i₂ := by
  ext j; simp

/-- Multivariate Hasse derivative ∂^i / i! on MvPolynomial (Fin m) R over any CommRing R. -/
noncomputable def hasseDeriv {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R :=
  ∑ a ∈ P.support,
    if ∀ j, i j ≤ a j then
      MvPolynomial.monomial (toExp fun j => a j - i j)
        ((∏ j : Fin m, (Nat.choose (a j) (i j) : R)) * P.coeff a)
    else 0

lemma coeff_hasseDeriv {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (P : MvPolynomial (Fin m) R) (k : Fin m →₀ ℕ) :
    (hasseDeriv i P).coeff k =
      (∏ j : Fin m, (Nat.choose (k j + i j) (i j) : R)) * P.coeff (k + toExp i) := by
  unfold hasseDeriv
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : k + toExp i ∈ P.support
  · rw [Finset.sum_eq_single (k + toExp i)]
    · have hle : ∀ j, i j ≤ (k + toExp i) j := fun j => by simp
      have hsub : toExp (fun j => (k + toExp i) j - i j) = k := by
        ext j; simp
      rw [if_pos hle, hsub, MvPolynomial.coeff_monomial, if_pos rfl]
      simp
    · intro a _ hne
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hne
          ext j
          have hj := congrArg (fun f : Fin m →₀ ℕ => f j) heq
          simp only [toExp_apply] at hj
          have := hle j
          simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply]
          omega
        · rfl
      · simp
    · intro h; exact absurd hmem h
  · have hcoeff0 : P.coeff (k + toExp i) = 0 :=
      MvPolynomial.notMem_support_iff.mp hmem
    rw [hcoeff0, mul_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    split_ifs with hle
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        apply hmem
        have haeq : a = k + toExp i := by
          ext j
          have hj := congrArg (fun f : Fin m →₀ ℕ => f j) heq
          simp only [toExp_apply] at hj
          have := hle j
          simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply]
          omega
        rwa [← haeq]
      · rfl
    · simp

lemma hasseDeriv_zero_index {m : ℕ} {R : Type*} [CommRing R] (P : MvPolynomial (Fin m) R) :
    hasseDeriv 0 P = P := by
  ext k
  rw [coeff_hasseDeriv]
  simp

lemma hasseDeriv_zero {m : ℕ} {R : Type*} [CommRing R] (i : Fin m → ℕ) :
    hasseDeriv i (0 : MvPolynomial (Fin m) R) = 0 := by
  ext k
  rw [coeff_hasseDeriv]
  simp

lemma hasseDeriv_add {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (P Q : MvPolynomial (Fin m) R) :
    hasseDeriv i (P + Q) = hasseDeriv i P + hasseDeriv i Q := by
  ext k
  simp [coeff_hasseDeriv, mul_add]

lemma hasseDeriv_neg {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (P : MvPolynomial (Fin m) R) :
    hasseDeriv i (-P) = -hasseDeriv i P := by
  ext k
  simp only [coeff_hasseDeriv, MvPolynomial.coeff_neg, mul_neg]

lemma hasseDeriv_sub {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (P Q : MvPolynomial (Fin m) R) :
    hasseDeriv i (P - Q) = hasseDeriv i P - hasseDeriv i Q := by
  rw [sub_eq_add_neg, hasseDeriv_add, hasseDeriv_neg, ← sub_eq_add_neg]

lemma hasseDeriv_C_mul {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (c : R) (P : MvPolynomial (Fin m) R) :
    hasseDeriv i (MvPolynomial.C c * P) = MvPolynomial.C c * hasseDeriv i P := by
  ext k
  simp only [coeff_hasseDeriv, MvPolynomial.coeff_C_mul]
  ring

lemma hasseDeriv_sum {m : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (i : Fin m → ℕ) (S : Finset ι) (f : ι → MvPolynomial (Fin m) R) :
    hasseDeriv i (∑ s ∈ S, f s) = ∑ s ∈ S, hasseDeriv i (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hasseDeriv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, hasseDeriv_add, ih, Finset.sum_insert ha]

lemma hasseDeriv_map {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin m → ℕ) (P : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (hasseDeriv i P) = hasseDeriv i (MvPolynomial.map f P) := by
  ext k
  simp only [MvPolynomial.coeff_map, coeff_hasseDeriv, map_mul, map_prod, map_natCast]

lemma hasseDeriv_monomial {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (a : Fin m →₀ ℕ) (c : R) :
    hasseDeriv i (MvPolynomial.monomial a c) =
      if ∀ j, i j ≤ a j then
        MvPolynomial.monomial (toExp fun j => a j - i j)
          ((∏ j : Fin m, (Nat.choose (a j) (i j) : R)) * c)
      else 0 := by
  ext k
  rw [coeff_hasseDeriv, MvPolynomial.coeff_monomial]
  by_cases hle : ∀ j, i j ≤ a j
  · rw [if_pos hle, MvPolynomial.coeff_monomial]
    have hiff : (a = k + toExp i) ↔ (toExp (fun j => a j - i j) = k) := by
      constructor
      · intro h; ext j
        have hj := congrArg (fun f : Fin m →₀ ℕ => f j) h
        simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply] at hj ⊢
        omega
      · intro h; ext j
        have hj := congrArg (fun f : Fin m →₀ ℕ => f j) h
        have := hle j
        simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply] at hj ⊢
        omega
    by_cases ha : a = k + toExp i
    · rw [if_pos ha, if_pos (hiff.mp ha)]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj := congrArg (fun f : Fin m →₀ ℕ => f j) ha
      simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply] at hj
      rw [hj]
    · rw [if_neg ha, if_neg (fun h => ha (hiff.mpr h)), mul_zero]
  · rw [if_neg hle]
    have hne : a ≠ k + toExp i := by
      intro h; apply hle; intro j
      have hj := congrArg (fun f : Fin m →₀ ℕ => f j) h
      simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply] at hj
      omega
    rw [if_neg hne, mul_zero]
    rfl

lemma hasseDeriv_single_one {m : ℕ} {R : Type*} [CommRing R]
    (u : Fin m) (P : MvPolynomial (Fin m) R) :
    hasseDeriv (Pi.single u 1) P = MvPolynomial.pderiv u P := by
  ext k
  rw [coeff_hasseDeriv, MvPolynomial.coeff_pderiv]
  have hsingle : toExp (Pi.single u 1 : Fin m → ℕ) = Finsupp.single u 1 := by
    ext j
    by_cases hj : j = u
    · subst hj; simp
    · rw [toExp_apply, Pi.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj]
  have hprod : ∏ j : Fin m, (Nat.choose (k j + (Pi.single u 1 : Fin m → ℕ) j)
      ((Pi.single u 1 : Fin m → ℕ) j) : R) = ((k u : R) + 1) := by
    rw [Finset.prod_eq_single u]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [hsingle, hprod]
  ring

lemma hasseDeriv_comp {m : ℕ} {R : Type*} [CommRing R]
    (i j : Fin m → ℕ) (P : MvPolynomial (Fin m) R) :
    hasseDeriv i (hasseDeriv j P) =
      MvPolynomial.C (∏ s : Fin m, (Nat.choose (i s + j s) (i s) : R)) * hasseDeriv (i + j) P := by
  ext k
  simp only [coeff_hasseDeriv, MvPolynomial.coeff_C_mul]
  have hexp : k + toExp i + toExp j = k + toExp (i + j) := by
    rw [add_assoc, ← toExp_add]
  rw [hexp, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hnat : Nat.choose (k s + i s) (i s) * Nat.choose ((k + toExp i) s + j s) (j s) =
      Nat.choose (i s + j s) (i s) * Nat.choose (k s + (i + j) s) ((i + j) s) := by
    simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply]
    have h1 := Nat.choose_mul (n := k s + i s + j s) (k := i s + j s) (s := j s) (by omega)
    have h2 : k s + i s + j s - j s = k s + i s := by omega
    have h3 : i s + j s - j s = i s := by omega
    have h4 : Nat.choose (i s + j s) (j s) = Nat.choose (i s + j s) (i s) := Nat.choose_symm_add.symm
    rw [h2, h3, h4] at h1
    have h5 : k s + (i s + j s) = k s + i s + j s := by omega
    rw [h5]
    linarith
  have hcast := congrArg (Nat.cast (R := R)) hnat
  simpa using hcast

lemma hasseDeriv_mul_monomial {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (u v : Fin m →₀ ℕ) (c d : R) :
    hasseDeriv i (MvPolynomial.monomial u c * MvPolynomial.monomial v d) =
      ∑ a ∈ degBox i, hasseDeriv a (MvPolynomial.monomial u c) *
        hasseDeriv (fun j => i j - a j) (MvPolynomial.monomial v d) := by
  rw [MvPolynomial.monomial_mul]
  ext k
  rw [coeff_hasseDeriv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_sum]
  have hterm : ∀ a ∈ degBox i,
      (hasseDeriv a (MvPolynomial.monomial u c) *
        hasseDeriv (fun j => i j - a j) (MvPolynomial.monomial v d)).coeff k =
      if u + v = k + toExp i then
        (∏ j : Fin m, (Nat.choose (u j) (a j) : R) * (Nat.choose (v j) (i j - a j) : R)) * (c * d)
      else 0 := by
    intro a ha
    have hale : ∀ j, a j ≤ i j := mem_degBox.mp ha
    rw [hasseDeriv_monomial, hasseDeriv_monomial]
    by_cases hu : ∀ j, a j ≤ u j
    · by_cases hv : ∀ j, i j - a j ≤ v j
      · rw [if_pos hu, if_pos hv, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
        have heq_iff : (toExp (fun j => u j - a j) + toExp (fun j => v j - (i j - a j)) = k) ↔
            (u + v = k + toExp i) := by
          constructor
          · intro h; ext j
            have hj := congrArg (fun f : Fin m →₀ ℕ => f j) h
            simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply] at hj ⊢
            have := hale j; have := hu j; have := hv j; omega
          · intro h; ext j
            have hj := congrArg (fun f : Fin m →₀ ℕ => f j) h
            simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply] at hj ⊢
            have := hale j; have := hu j; have := hv j; omega
        by_cases h2 : u + v = k + toExp i
        · rw [if_pos (heq_iff.mpr h2), if_pos h2, Finset.prod_mul_distrib]; ring
        · rw [if_neg (fun h => h2 (heq_iff.mp h)), if_neg h2]
      · rw [if_pos hu, if_neg hv, mul_zero]
        change (0 : R) = _
        split_ifs with h2
        · push_neg at hv
          obtain ⟨j₀, hj₀⟩ := hv
          symm
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀)]
          · simp
          · rw [Nat.choose_eq_zero_of_lt hj₀]; simp
        · rfl
    · rw [if_neg hu, zero_mul]
      change (0 : R) = _
      split_ifs with h2
      · push_neg at hu
        obtain ⟨j₀, hj₀⟩ := hu
        symm
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀)]
        · simp
        · rw [Nat.choose_eq_zero_of_lt hj₀]; simp
      · rfl
  rw [Finset.sum_congr rfl hterm]
  split_ifs with huv
  · rw [← Finset.sum_mul, sum_degBox_prod i (fun j r => (Nat.choose (u j) r : R) * (Nat.choose (v j) (i j - r) : R))]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj := congrArg (fun f : Fin m →₀ ℕ => f j) huv
    simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply] at hj
    rw [← hj]
    have hvand : Nat.choose (u j + v j) (i j) =
        ∑ r ∈ Finset.range (i j + 1), Nat.choose (u j) r * Nat.choose (v j) (i j - r) := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => Nat.choose (u j) x * Nat.choose (v j) y)]
    rw [hvand]
    push_cast
    rfl
  · simp

/-- Multivariate Leibniz rule for Hasse derivatives. -/
theorem hasseDeriv_mul {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (P Q : MvPolynomial (Fin m) R) :
    hasseDeriv i (P * Q) =
      ∑ a ∈ degBox i, hasseDeriv a P * hasseDeriv (fun j => i j - a j) Q := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial v d => exact hasseDeriv_mul_monomial i u v c d
    | add Q₁ Q₂ ih₁ ih₂ =>
      rw [mul_add, hasseDeriv_add, ih₁, ih₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hasseDeriv_add, mul_add]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, hasseDeriv_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hasseDeriv_add, add_mul]

lemma le_degreeOf_of_mem_support {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} (j : Fin m) {a : Fin m →₀ ℕ} (ha : a ∈ P.support) :
    a j ≤ P.degreeOf j := by
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun b : Fin m →₀ ℕ => b j) ha

lemma degreeOf_le_iff {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {j : Fin m} {d : ℕ} :
    P.degreeOf j ≤ d ↔ ∀ a ∈ P.support, a j ≤ d := by
  constructor
  · intro h a ha
    exact (le_degreeOf_of_mem_support j ha).trans h
  · intro h
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun a ha => h a ha

lemma degreeOf_hasseDeriv_le {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (P : MvPolynomial (Fin m) R) (j : Fin m) :
    (hasseDeriv i P).degreeOf j ≤ P.degreeOf j - i j := by
  rw [degreeOf_le_iff]
  intro k hk
  have hne : (hasseDeriv i P).coeff k ≠ 0 := MvPolynomial.mem_support_iff.mp hk
  rw [coeff_hasseDeriv] at hne
  have hmem : k + toExp i ∈ P.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hle := le_degreeOf_of_mem_support j hmem
  simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply] at hle
  omega

lemma hasseDeriv_eq_zero_of_degreeOf_lt {m : ℕ} {R : Type*} [CommRing R]
    {i : Fin m → ℕ} {P : MvPolynomial (Fin m) R} {j : Fin m} (h : P.degreeOf j < i j) :
    hasseDeriv i P = 0 := by
  ext k
  rw [coeff_hasseDeriv]
  have hnot : k + toExp i ∉ P.support := by
    intro hmem
    have hle := le_degreeOf_of_mem_support j hmem
    simp only [Finsupp.coe_add, Pi.add_apply, toExp_apply] at hle
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
  rfl

/-- Exact multivariate polynomial Taylor expansion around any point a : Fin m → R. -/
theorem taylor_polynomial {m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin m) R) (d : Fin m → ℕ) (hd : ∀ j, P.degreeOf j ≤ d j)
    (a : Fin m → R) :
    P = ∑ i ∈ degBox d, MvPolynomial.C (MvPolynomial.eval a (hasseDeriv i P)) *
      ∏ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (i j) := by
  have hmon : ∀ (k : Fin m →₀ ℕ) (c : R), (∀ j, k j ≤ d j) →
      MvPolynomial.monomial k c =
        ∑ i ∈ degBox d, MvPolynomial.C (MvPolynomial.eval a (hasseDeriv i (MvPolynomial.monomial k c))) *
          ∏ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (i j) := by
    intro k c hk
    have h1 : MvPolynomial.monomial k c =
        MvPolynomial.C c * ∏ j : Fin m, (MvPolynomial.X j) ^ (k j) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      intro j; simp
    have hbin : ∀ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (k j) =
        ∑ r ∈ Finset.range (d j + 1),
          MvPolynomial.C ((Nat.choose (k j) r : R) * (a j) ^ (k j - r)) *
            (MvPolynomial.X j - MvPolynomial.C (a j)) ^ r := by
      intro j
      have hsplit : (MvPolynomial.X j : MvPolynomial (Fin m) R) =
          (MvPolynomial.X j - MvPolynomial.C (a j)) + MvPolynomial.C (a j) := by ring
      rw [hsplit, add_pow]
      have hsub : Finset.range (k j + 1) ⊆ Finset.range (d j + 1) :=
        Finset.range_mono (Nat.succ_le_succ (hk j))
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, map_pow, map_natCast]
        ring
      · intro r _ hnot
        have hlt : k j < r := by
          simp only [Finset.mem_range] at hnot
          omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp
    have hprod_eq : ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (k j) =
        ∑ i ∈ degBox d,
          MvPolynomial.C (∏ j : Fin m, (Nat.choose (k j) (i j) : R) * (a j) ^ (k j - i j)) *
            ∏ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (i j) := by
      calc ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (k j)
          = ∏ j : Fin m, ∑ r ∈ Finset.range (d j + 1),
              MvPolynomial.C ((Nat.choose (k j) r : R) * (a j) ^ (k j - r)) *
                (MvPolynomial.X j - MvPolynomial.C (a j)) ^ r :=
            Finset.prod_congr rfl fun j _ => hbin j
        _ = ∑ i ∈ degBox d, ∏ j : Fin m,
              (MvPolynomial.C ((Nat.choose (k j) (i j) : R) * (a j) ^ (k j - i j)) *
                (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (i j)) := (sum_degBox_prod d _).symm
        _ = ∑ i ∈ degBox d,
              MvPolynomial.C (∏ j : Fin m, (Nat.choose (k j) (i j) : R) * (a j) ^ (k j - i j)) *
                ∏ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (i j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.prod_mul_distrib, map_prod]
    conv_lhs => rw [h1, hprod_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hasseDeriv_monomial]
    by_cases hle : ∀ j, i j ≤ k j
    · rw [if_pos hle, MvPolynomial.eval_monomial]
      rw [Finsupp.prod_fintype _ _ (fun j => by simp)]
      simp only [toExp_apply]
      rw [← mul_assoc, ← map_mul]
      congr 2
      rw [Finset.prod_mul_distrib]
      ring
    · rw [if_neg hle, map_zero, map_zero, zero_mul]
      push_neg at hle
      obtain ⟨j₀, hj₀⟩ := hle
      have hprod0 : ∏ j : Fin m, (Nat.choose (k j) (i j) : R) * (a j) ^ (k j - i j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [Nat.choose_eq_zero_of_lt hj₀]; simp
      rw [hprod0, map_zero, zero_mul, mul_zero]
  rw [P.as_sum]
  calc ∑ k ∈ P.support, MvPolynomial.monomial k (P.coeff k)
      = ∑ k ∈ P.support, ∑ i ∈ degBox d,
          MvPolynomial.C (MvPolynomial.eval a (hasseDeriv i (MvPolynomial.monomial k (P.coeff k)))) *
            ∏ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (i j) := by
        refine Finset.sum_congr rfl fun k hk => hmon k (P.coeff k) fun j =>
          (le_degreeOf_of_mem_support j hk).trans (hd j)
    _ = ∑ i ∈ degBox d, ∑ k ∈ P.support,
          MvPolynomial.C (MvPolynomial.eval a (hasseDeriv i (MvPolynomial.monomial k (P.coeff k)))) *
            ∏ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (i j) := Finset.sum_comm
    _ = ∑ i ∈ degBox d, MvPolynomial.C (MvPolynomial.eval a (hasseDeriv i (∑ k ∈ P.support, MvPolynomial.monomial k (P.coeff k)))) *
          ∏ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hasseDeriv_sum, map_sum, map_sum]

theorem taylor_eval {m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin m) R) (d : Fin m → ℕ) (hd : ∀ j, P.degreeOf j ≤ d j)
    (a y : Fin m → R) :
    MvPolynomial.eval y P =
      ∑ i ∈ degBox d, MvPolynomial.eval a (hasseDeriv i P) * ∏ j : Fin m, (y j - a j) ^ (i j) := by
  conv_lhs => rw [taylor_polynomial P d hd a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sub, MvPolynomial.eval_X]

lemma eq_zero_of_forall_hasseDeriv_eval_eq_zero {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {a : Fin m → R}
    (h : ∀ i ∈ degBox (fun j => P.degreeOf j), MvPolynomial.eval a (hasseDeriv i P) = 0) :
    P = 0 := by
  rw [taylor_polynomial P (fun j => P.degreeOf j) (fun _ => le_rfl) a]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h i hi, map_zero, zero_mul]

/-! ### L1 coefficient length of integer multivariate polynomials -/

/-- L1 norm (sum of absolute values of coefficients) of an integer polynomial. -/
noncomputable def polyL1 {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

lemma polyL1_zero {m : ℕ} : polyL1 (0 : MvPolynomial (Fin m) ℤ) = 0 := by
  simp [polyL1]

lemma polyL1_pos_iff {m : ℕ} {P : MvPolynomial (Fin m) ℤ} : 0 < polyL1 P ↔ P ≠ 0 := by
  constructor
  · intro h h0; rw [h0, polyL1_zero] at h; exact lt_irrefl 0 h
  · intro hne
    have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨a, ha⟩ := hsupp
    have hpos : 0 < (P.coeff a).natAbs :=
      Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp ha)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) ha)

lemma polyL1_eq_sum_of_subset {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    {S : Finset (Fin m →₀ ℕ)} (hS : P.support ⊆ S) :
    polyL1 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold polyL1
  refine Finset.sum_subset hS fun a _ hnot => ?_
  rw [MvPolynomial.notMem_support_iff.mp hnot, Int.natAbs_zero]

lemma polyL1_neg {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : polyL1 (-P) = polyL1 P := by
  have hsupp : (-P).support = P.support := by
    ext a; simp [MvPolynomial.mem_support_iff]
  simp only [polyL1, hsupp, MvPolynomial.coeff_neg, Int.natAbs_neg]

lemma polyL1_add_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    polyL1 (P + Q) ≤ polyL1 P + polyL1 Q := by
  let S := P.support ∪ Q.support
  have hPQ : (P + Q).support ⊆ S := MvPolynomial.support_add
  rw [polyL1_eq_sum_of_subset (P + Q) hPQ,
    polyL1_eq_sum_of_subset P Finset.subset_union_left,
    polyL1_eq_sum_of_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact Int.natAbs_add_le _ _

lemma polyL1_sum_le {m : ℕ} {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) :
    polyL1 (∑ s ∈ S, f s) ≤ ∑ s ∈ S, polyL1 (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [polyL1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma polyL1_monomial {m : ℕ} (a : Fin m →₀ ℕ) (c : ℤ) :
    polyL1 (MvPolynomial.monomial a c) = c.natAbs := by
  by_cases hc : c = 0
  · simp [hc, polyL1_zero]
  · simp [polyL1, MvPolynomial.support_monomial, hc]

lemma polyL1_mul_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    polyL1 (P * Q) ≤ polyL1 P * polyL1 Q := by
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
  calc polyL1 (∑ a ∈ P.support, MvPolynomial.monomial a (P.coeff a) *
          ∑ b ∈ Q.support, MvPolynomial.monomial b (Q.coeff b))
      ≤ ∑ a ∈ P.support, polyL1 (MvPolynomial.monomial a (P.coeff a) *
          ∑ b ∈ Q.support, MvPolynomial.monomial b (Q.coeff b)) := polyL1_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          polyL1 (MvPolynomial.monomial a (P.coeff a) *
            MvPolynomial.monomial b (Q.coeff b)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        exact polyL1_sum_le _ _
    _ = ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [MvPolynomial.monomial_mul, polyL1_monomial, Int.natAbs_mul]
    _ = polyL1 P * polyL1 Q := by
        unfold polyL1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

lemma polyL1_prod_le {m : ℕ} {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) :
    polyL1 (∏ s ∈ S, f s) ≤ ∏ s ∈ S, polyL1 (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : (1 : MvPolynomial (Fin m) ℤ) = MvPolynomial.monomial 0 1 := rfl
    rw [h1, polyL1_monomial]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyL1_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma polyL1_hasseDeriv_le {m : ℕ} (i : Fin m → ℕ) (P : MvPolynomial (Fin m) ℤ)
    (d : Fin m → ℕ) (hd : ∀ j, P.degreeOf j ≤ d j) :
    polyL1 (hasseDeriv i P) ≤ 2 ^ (∑ j : Fin m, d j) * polyL1 P := by
  unfold hasseDeriv
  refine (polyL1_sum_le _ _).trans ?_
  rw [polyL1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  split_ifs with hle
  · rw [polyL1_monomial, Int.natAbs_mul]
    refine Nat.mul_le_mul_right _ ?_
    have hcast : (∏ j : Fin m, (Nat.choose (a j) (i j) : ℤ)).natAbs =
        ∏ j : Fin m, Nat.choose (a j) (i j) := by
      rw [← Nat.cast_prod, Int.natAbs_natCast]
    rw [hcast, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun j _ => ?_
    calc Nat.choose (a j) (i j)
        ≤ 2 ^ (a j) := Nat.choose_le_two_pow (a j) (i j)
      _ ≤ 2 ^ (d j) := Nat.pow_le_pow_right (by omega) ((le_degreeOf_of_mem_support j ha).trans (hd j))
  · rw [polyL1_zero]; exact Nat.zero_le _

lemma abs_eval_le_polyL1 {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ)
    (hd : ∀ j, P.degreeOf j ≤ d j) (x : Fin m → ℝ) {B : ℝ} (hB : 1 ≤ B) (hx : ∀ j, |x j| ≤ B) :
    |MvPolynomial.aeval x P| ≤ (polyL1 P : ℝ) * B ^ (∑ j : Fin m, d j) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  calc |∑ a ∈ P.support, (algebraMap ℤ ℝ) (P.coeff a) * ∏ j : Fin m, x j ^ a j|
      ≤ ∑ a ∈ P.support, |(algebraMap ℤ ℝ) (P.coeff a) * ∏ j : Fin m, x j ^ a j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ) * B ^ (∑ j : Fin m, d j) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [abs_mul, Finset.abs_prod]
        have hc : |(algebraMap ℤ ℝ) (P.coeff a)| = ((P.coeff a).natAbs : ℝ) := by
          simp only [eq_intCast]
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [hc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
        rw [abs_pow]
        calc |x j| ^ a j ≤ B ^ a j := pow_le_pow_left₀ (abs_nonneg _) (hx j) (a j)
          _ ≤ B ^ d j := pow_le_pow_right₀ hB ((le_degreeOf_of_mem_support j ha).trans (hd j))
    _ = (polyL1 P : ℝ) * B ^ (∑ j : Fin m, d j) := by
        rw [← Finset.sum_mul, polyL1, Nat.cast_sum]

/-! ### Weighted index of a multivariate polynomial -/

/-- Weighted degree ∑ j, i j / d j of a multi-index i. -/
noncomputable def indexWeight {m : ℕ} (d : Fin m → ℕ) (i : Fin m → ℕ) : ℝ :=
  ∑ j : Fin m, (i j : ℝ) / (d j : ℝ)

lemma indexWeight_nonneg {m : ℕ} (d : Fin m → ℕ) (i : Fin m → ℕ) : 0 ≤ indexWeight d i :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma indexWeight_add {m : ℕ} (d i₁ i₂ : Fin m → ℕ) :
    indexWeight d (i₁ + i₂) = indexWeight d i₁ + indexWeight d i₂ := by
  unfold indexWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Nat.cast_add, add_div]

lemma indexWeight_scale {m : ℕ} (d : Fin m → ℕ) (k : ℕ) (i : Fin m → ℕ) :
    indexWeight (fun j => k * d j) i = indexWeight d i / (k : ℝ) := by
  unfold indexWeight
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [div_div, mul_comm]

/-- Finite set of multi-indices in the degree box where ∂^i P(ξ) ≠ 0. -/
noncomputable def nonzeroDerivs {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (ξ : Fin m → ℝ) :
    Finset (Fin m → ℕ) :=
  (degBox fun j => P.degreeOf j).filter fun i => MvPolynomial.eval ξ (hasseDeriv i P) ≠ 0

lemma nonzeroDerivs_nonempty {m : ℕ} {P : MvPolynomial (Fin m) ℝ} (hP : P ≠ 0) (ξ : Fin m → ℝ) :
    (nonzeroDerivs P ξ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hP
  refine eq_zero_of_forall_hasseDeriv_eval_eq_zero (a := ξ) fun i hi => ?_
  by_contra hne
  have hmem : i ∈ nonzeroDerivs P ξ := Finset.mem_filter.mpr ⟨hi, hne⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty i hmem

/-- Weighted index of P at ξ with respect to degree vector d. -/
noncomputable def polyIndex {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (ξ : Fin m → ℝ) (d : Fin m → ℕ) : ℝ :=
  if h : (nonzeroDerivs P ξ).Nonempty then
    ((nonzeroDerivs P ξ).image (indexWeight d)).min' (h.image _)
  else 0

lemma polyIndex_nonneg {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (ξ : Fin m → ℝ) (d : Fin m → ℕ) :
    0 ≤ polyIndex P ξ d := by
  unfold polyIndex
  split_ifs with h
  · obtain ⟨i, _, hi⟩ :=
      Finset.mem_image.mp (Finset.min'_mem ((nonzeroDerivs P ξ).image (indexWeight d)) (h.image _))
    rw [← hi]
    exact indexWeight_nonneg d i
  · exact le_rfl

lemma exists_hasseDeriv_ne_zero_of_polyIndex {m : ℕ} {P : MvPolynomial (Fin m) ℝ} (hP : P ≠ 0)
    (ξ : Fin m → ℝ) (d : Fin m → ℕ) :
    ∃ i ∈ degBox (fun j => P.degreeOf j),
      MvPolynomial.eval ξ (hasseDeriv i P) ≠ 0 ∧ indexWeight d i = polyIndex P ξ d := by
  have hne := nonzeroDerivs_nonempty hP ξ
  have hmem := Finset.min'_mem ((nonzeroDerivs P ξ).image (indexWeight d)) (hne.image _)
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.mem_image.mp hmem
  have hfilt := Finset.mem_filter.mp hi_mem
  refine ⟨i, hfilt.1, hfilt.2, ?_⟩
  unfold polyIndex
  rw [dif_pos hne, hi_eq]

lemma polyIndex_le_of_hasseDeriv_ne_zero {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    {ξ : Fin m → ℝ} {d : Fin m → ℕ} {i : Fin m → ℕ}
    (hne : MvPolynomial.eval ξ (hasseDeriv i P) ≠ 0) :
    polyIndex P ξ d ≤ indexWeight d i := by
  have hbox : i ∈ degBox (fun j => P.degreeOf j) := by
    rw [mem_degBox]
    intro j
    by_contra hlt
    push_neg at hlt
    rw [hasseDeriv_eq_zero_of_degreeOf_lt hlt, map_zero] at hne
    exact hne rfl
  have hmem : i ∈ nonzeroDerivs P ξ := Finset.mem_filter.mpr ⟨hbox, hne⟩
  have hne_set : (nonzeroDerivs P ξ).Nonempty := ⟨i, hmem⟩
  unfold polyIndex
  rw [dif_pos hne_set]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

lemma hasseDeriv_eval_eq_zero_of_lt_polyIndex {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    {ξ : Fin m → ℝ} {d : Fin m → ℕ} {i : Fin m → ℕ}
    (hlt : indexWeight d i < polyIndex P ξ d) :
    MvPolynomial.eval ξ (hasseDeriv i P) = 0 := by
  by_contra hne
  exact not_le_of_gt hlt (polyIndex_le_of_hasseDeriv_ne_zero hne)

lemma le_polyIndex_of_forall_eq_zero {m : ℕ} {P : MvPolynomial (Fin m) ℝ} (hP : P ≠ 0)
    {ξ : Fin m → ℝ} {d : Fin m → ℕ} {θ : ℝ}
    (h : ∀ i : Fin m → ℕ, indexWeight d i < θ → MvPolynomial.eval ξ (hasseDeriv i P) = 0) :
    θ ≤ polyIndex P ξ d := by
  obtain ⟨i, _, hne, hwt⟩ := exists_hasseDeriv_ne_zero_of_polyIndex hP ξ d
  rw [← hwt]
  by_contra hlt
  push_neg at hlt
  exact hne (h i hlt)

lemma polyIndex_sum_ge {m : ℕ} {ι : Type*} {S : Finset ι} {f : ι → MvPolynomial (Fin m) ℝ}
    {ξ : Fin m → ℝ} {d : Fin m → ℕ} {θ : ℝ}
    (hne : ∑ s ∈ S, f s ≠ 0)
    (h : ∀ s ∈ S, f s ≠ 0 → θ ≤ polyIndex (f s) ξ d) :
    θ ≤ polyIndex (∑ s ∈ S, f s) ξ d := by
  refine le_polyIndex_of_forall_eq_zero hne fun i hi => ?_
  rw [hasseDeriv_sum, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  by_cases hfs : f s = 0
  · simp [hfs, hasseDeriv_zero]
  · exact hasseDeriv_eval_eq_zero_of_lt_polyIndex (lt_of_lt_of_le hi (h s hs hfs))

lemma polyIndex_neg {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (ξ : Fin m → ℝ) (d : Fin m → ℕ) :
    polyIndex (-P) ξ d = polyIndex P ξ d := by
  have hset : nonzeroDerivs (-P) ξ = nonzeroDerivs P ξ := by
    ext i
    simp only [nonzeroDerivs, Finset.mem_filter, mem_degBox, hasseDeriv_neg, map_neg, neg_ne_zero]
    have hdeg : ∀ j, (-P).degreeOf j = P.degreeOf j := fun j => by
      simp only [MvPolynomial.degreeOf_eq_sup]
      have hsupp : (-P).support = P.support := by ext a; simp [MvPolynomial.mem_support_iff]
      rw [hsupp]
    simp_rw [hdeg]
  simp only [polyIndex, hset]

lemma polyIndex_mul_ge {m : ℕ} {P Q : MvPolynomial (Fin m) ℝ} (hPQ : P * Q ≠ 0)
    (ξ : Fin m → ℝ) (d : Fin m → ℕ) :
    polyIndex P ξ d + polyIndex Q ξ d ≤ polyIndex (P * Q) ξ d := by
  refine le_polyIndex_of_forall_eq_zero hPQ fun i hi => ?_
  rw [hasseDeriv_mul, map_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [map_mul]
  have hsum_wt : indexWeight d a + indexWeight d (fun j => i j - a j) = indexWeight d i := by
    have hale := mem_degBox.mp ha
    unfold indexWeight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le (hale j)]
  by_cases ha_lt : indexWeight d a < polyIndex P ξ d
  · rw [hasseDeriv_eval_eq_zero_of_lt_polyIndex ha_lt, zero_mul]
  · have hb_lt : indexWeight d (fun j => i j - a j) < polyIndex Q ξ d := by linarith
    rw [hasseDeriv_eval_eq_zero_of_lt_polyIndex hb_lt, mul_zero]

lemma polyIndex_prod_ge {m : ℕ} {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin m) ℝ)
    (ξ : Fin m → ℝ) (d : Fin m → ℕ) (hne : ∏ s ∈ S, f s ≠ 0) :
    ∑ s ∈ S, polyIndex (f s) ξ d ≤ polyIndex (∏ s ∈ S, f s) ξ d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact polyIndex_nonneg _ _ _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hne ⊢
    rw [Finset.sum_insert ha]
    have hs_ne : ∏ x ∈ s, f x ≠ 0 := right_ne_zero_of_mul hne
    have h1 := ih hs_ne
    have h2 := polyIndex_mul_ge hne ξ d
    linarith

lemma polyIndex_hasseDeriv_ge {m : ℕ} {P : MvPolynomial (Fin m) ℝ} {i : Fin m → ℕ}
    (hne : hasseDeriv i P ≠ 0) (ξ : Fin m → ℝ) (d : Fin m → ℕ) :
    polyIndex P ξ d - indexWeight d i ≤ polyIndex (hasseDeriv i P) ξ d := by
  refine le_polyIndex_of_forall_eq_zero hne fun k hk => ?_
  rw [hasseDeriv_comp, map_mul, MvPolynomial.eval_C]
  have hlt : indexWeight d (k + i) < polyIndex P ξ d := by
    rw [indexWeight_add]; linarith
  rw [hasseDeriv_eval_eq_zero_of_lt_polyIndex hlt, mul_zero]

lemma polyIndex_scale_deg {m : ℕ} {P : MvPolynomial (Fin m) ℝ} (hP : P ≠ 0)
    (ξ : Fin m → ℝ) (d : Fin m → ℕ) {k : ℕ} (hk : 0 < k) :
    polyIndex P ξ (fun j => k * d j) = polyIndex P ξ d / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  apply le_antisymm
  · obtain ⟨i, _, hne, hwt⟩ := exists_hasseDeriv_ne_zero_of_polyIndex hP ξ d
    calc polyIndex P ξ (fun j => k * d j)
        ≤ indexWeight (fun j => k * d j) i := polyIndex_le_of_hasseDeriv_ne_zero hne
      _ = indexWeight d i / (k : ℝ) := indexWeight_scale d k i
      _ = polyIndex P ξ d / (k : ℝ) := by rw [hwt]
  · refine le_polyIndex_of_forall_eq_zero hP fun i hi => ?_
    rw [indexWeight_scale] at hi
    have hlt : indexWeight d i < polyIndex P ξ d := (div_lt_div_iff_of_pos_right hkpos).mp hi
    exact hasseDeriv_eval_eq_zero_of_lt_polyIndex hlt

end Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955
