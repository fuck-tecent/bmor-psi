import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Part02

/-!
# Erdős problem 12: all three questions

Call an infinite set A of positive integers good if no a in A divides b + c for distinct
b, c in A that are both larger than a. Then: (i) some good set has at least a constant times
sqrt N elements up to N; (ii) no fixed power saving N ^ (1 - c) holds for all good sets;
(iii) the reciprocals of every good set have a finite sum.

This file is a port to the pinned Mathlib of the single-file development
https://github.com/JENW1N/erdos12-proof (commit 91e9d493ed79404a5e329a614fd29888d79dbfce).
As recorded there: parts (i) and (ii) are prior results of AlphaProof Nexus / Google DeepMind
(Tsoukalas, Kovsharov, Shirobokov et al., arXiv:2605.22763), adapted from
google-deepmind/alphaproof-nexus-results, Copyright 2025 Google LLC, Apache License 2.0;
part (iii) and its formal proof are by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam
Kruer, whose copyright in that argument is unchanged; the Euler-Maclaurin and Mertens
material originates in AlexKontorovich/PrimeNumberTheoremAnd via lixiang90/chen_theorem
(Apache-2.0), and the large sieve in subfish-zhou/goldbach-lean (Apache-2.0).
Changes made here: comments removed, about ten proof steps repaired for interface changes
in the pinned Mathlib, one identifier renamed, and the final bridge to the frozen statement.
-/

open scoped Classical

/- Own compatibility transplant from P12 source SHA256 a7b63611e7b3c6a9f580770c6551546b450dedb81cbce7905763c12032e9e389.
Layout targeted; original complete scopes retained in source order.
Additional change details are in the accompanying manifest. -/


section

namespace Erdos12Proof

def localSieveCoefficient (w : ℝ) (a b r : Bool) : ℝ :=
  if r then
    if a then (if b then w * (1 - w) else -w) else (if b then -w else 0)
  else
    if a then (if b then w else 0) else (if b then 0 else 1)

theorem localSieveCoefficient_abs_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (a b r : Bool) :
    |localSieveCoefficient w a b r| ≤ if r then w else if a then w else 1 := by
  cases a <;> cases b <;> cases r <;>
    simp [localSieveCoefficient, abs_of_nonneg hw0,
      abs_of_nonneg (mul_nonneg hw0 (sub_nonneg.mpr hw1))]
  all_goals nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def tensorSieveCoefficient (w : ι → ℝ) (R s t : Finset ι) : ℝ :=
  ∏ i, localSieveCoefficient (w i) (decide (i ∈ s)) (decide (i ∈ t)) (decide (i ∈ R))

theorem tensorSieveCoefficient_zero (w : ι → ℝ) (R s t : Finset ι)
    (hne : s \ R ≠ t \ R) : tensorSieveCoefficient w R s t = 0 := by
  have hnot : ¬∀ i, i ∈ s \ R ↔ i ∈ t \ R := by
    intro h
    exact hne (Finset.ext h)
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> by_cases hR : i ∈ R <;>
    simp_all [localSieveCoefficient]

theorem tensorSieveCoefficient_abs_le (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (R s t : Finset ι) :
    |tensorSieveCoefficient w R s t| ≤ tensorWeight w R * tensorWeight w (s \ R) := by
  unfold tensorSieveCoefficient
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i, if i ∈ R then w i else if i ∈ s then w i else 1 := by
      apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
      intro i _
      simpa only [decide_eq_true_eq] using
        localSieveCoefficient_abs_le (hw0 i) (hw1 i)
          (decide (i ∈ s)) (decide (i ∈ t)) (decide (i ∈ R))
    _ = (∏ i, if i ∈ R then w i else 1) * (∏ i, if i ∈ s \ R then w i else 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hR : i ∈ R <;> by_cases hs : i ∈ s <;> simp [hR, hs]
    _ = tensorWeight w R * tensorWeight w (s \ R) := by
      simp only [Fintype.prod_ite_mem, tensorWeight]

theorem tensorSieveCoefficient_sum_bound (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (F : Finset (Finset ι)) (hdown : ∀ s ∈ F, ∀ t : Finset ι, t ⊆ s → t ∈ F)
    (R : Finset ι) :
    (∑ s ∈ F, ∑ t ∈ F, |tensorSieveCoefficient w R s t|) ≤
      (4 : ℝ) ^ R.card * tensorWeight w R * selbergMass w F := by
  have h := coefficient_pair_sum_bound F R hdown
    (fun c => tensorWeight w R * tensorWeight w c)
    (fun c _ => mul_nonneg (Finset.prod_nonneg (fun i _ => hw0 i))
      (Finset.prod_nonneg (fun i _ => hw0 i)))
    (fun s t => |tensorSieveCoefficient w R s t|)
    (fun s _ t _ hne => by rw [tensorSieveCoefficient_zero w R s t hne, abs_zero])
    (fun s _ t _ _ => tensorSieveCoefficient_abs_le w hw0 hw1 R s t)
  simpa only [← Finset.mul_sum, selbergMass, mul_assoc] using h

noncomputable def normalizedSieveCoefficient (w : ι → ℝ)
    (F : Finset (Finset ι)) (R : Finset ι) : ℝ :=
  (∑ s ∈ F, ∑ t ∈ F, tensorSieveCoefficient w R s t) / selbergMass w F ^ 2

theorem normalizedSieveCoefficient_bound (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (F : Finset (Finset ι)) (hF : ∅ ∈ F)
    (hdown : ∀ s ∈ F, ∀ t : Finset ι, t ⊆ s → t ∈ F) (R : Finset ι) :
    |normalizedSieveCoefficient w F R| ≤
      (4 : ℝ) ^ R.card * tensorWeight w R / selbergMass w F := by
  have hG := selbergMass_pos w hw0 F hF
  have habs : |∑ s ∈ F, ∑ t ∈ F, tensorSieveCoefficient w R s t| ≤
      ∑ s ∈ F, ∑ t ∈ F, |tensorSieveCoefficient w R s t| := by
    calc
      _ ≤ ∑ s ∈ F, |∑ t ∈ F, tensorSieveCoefficient w R s t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun s _ => Finset.abs_sum_le_sum_abs _ _)
  unfold normalizedSieveCoefficient
  rw [abs_div, abs_of_pos (sq_pos_of_pos hG)]
  calc
    _ ≤ ((4 : ℝ) ^ R.card * tensorWeight w R * selbergMass w F) /
        selbergMass w F ^ 2 :=
      (div_le_div_iff_of_pos_right (sq_pos_of_pos hG)).mpr
        (habs.trans (tensorSieveCoefficient_sum_bound w hw0 hw1 F hdown R))
    _ = _ := by field_simp

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {p : ℕ} [NeZero p]

noncomputable def localAdditiveChar (k x : ZMod p) : ℂ :=
  ZMod.stdAddChar ((-k) * x)

noncomputable def complexSieveLocal (p : ℕ) (x : ZMod p) : ℂ :=
  if x = 0 then -1 else 1 / ((p : ℂ) - 1)

theorem localAdditiveChar_zero (k : ZMod p) : localAdditiveChar k 0 = 1 := by
  simp [localAdditiveChar, AddChar.map_zero_eq_one]

theorem complexSieveLocal_fin (x : Fin p) :
    complexSieveLocal p (ZMod.finEquiv p x) = (sieveLocal p x : ℂ) := by
  by_cases hx : x.val = 0
  · have hx0 : x = 0 := Fin.ext hx
    simp [hx0, complexSieveLocal, sieveLocal]
  · have hx0 : x ≠ 0 := by
      intro h
      exact hx (by simp [h])
    have heq : ZMod.finEquiv p x ≠ 0 := by
      intro h
      apply hx0
      apply (ZMod.finEquiv p).injective
      simpa using h
    simp [complexSieveLocal, sieveLocal, sieveLocalWeight, hx, heq]

theorem localAdditiveChar_sum (k : ZMod p) :
    ∑ x : ZMod p, localAdditiveChar k x = if k = 0 then (p : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [localAdditiveChar, hk, AddChar.map_zero_eq_one, ZMod.card]
  · rw [ite_eq_right hk]
    have hsum := AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar p (neg_ne_zero.mpr hk))
    exact hsum

theorem localAdditiveChar_mean (k : ZMod p) :
    finiteMean (localAdditiveChar k) = if k = 0 then (1 : ℂ) else 0 := by
  unfold finiteMean
  rw [localAdditiveChar_sum, ZMod.card]
  split_ifs
  · exact div_self (by exact_mod_cast (NeZero.ne p))
  · exact zero_div _

theorem complexSieveLocal_fourier (hp : 1 < p) (k : ZMod p) :
    finiteMean (fun x => complexSieveLocal p x * localAdditiveChar k x) =
      if k = 0 then 0 else -(1 / ((p : ℂ) - 1)) := by
  classical
  have hform : (fun x : ZMod p => complexSieveLocal p x * localAdditiveChar k x) =
      fun x => (1 / ((p : ℂ) - 1)) * localAdditiveChar k x +
        if x = 0 then (-1 - 1 / ((p : ℂ) - 1)) else 0 := by
    funext x
    by_cases hx : x = 0
    · simp [hx, complexSieveLocal, localAdditiveChar_zero]
    · simp [hx, complexSieveLocal]
  rw [hform, finiteMean_add, finiteMean_const_mul, localAdditiveChar_mean]
  have hdelta : finiteMean (fun x : ZMod p =>
      if x = 0 then (-1 - 1 / ((p : ℂ) - 1)) else 0) =
      (-1 - 1 / ((p : ℂ) - 1)) / p := by
    simp [finiteMean, ZMod.card]
  rw [hdelta]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (ne_of_gt hp)
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

theorem complexSieveLocal_square (p : ℕ) (x : ZMod p) :
    complexSieveLocal p x ^ 2 = 1 / ((p : ℂ) - 1) +
      (1 / ((p : ℂ) - 1) - 1) * complexSieveLocal p x := by
  unfold complexSieveLocal
  split_ifs <;> ring

theorem complexSieveLocal_square_fourier (hp : 1 < p) (k : ZMod p) :
    finiteMean (fun x => complexSieveLocal p x ^ 2 * localAdditiveChar k x) =
      if k = 0 then 1 / ((p : ℂ) - 1) else
        (1 / ((p : ℂ) - 1)) * (1 - 1 / ((p : ℂ) - 1)) := by
  have hfun : (fun x => complexSieveLocal p x ^ 2 * localAdditiveChar k x) =
      fun x => (1 / ((p : ℂ) - 1)) * localAdditiveChar k x +
        (1 / ((p : ℂ) - 1) - 1) * (complexSieveLocal p x * localAdditiveChar k x) := by
    funext x
    rw [complexSieveLocal_square]
    ring
  rw [hfun, finiteMean_add, finiteMean_const_mul, finiteMean_const_mul,
    localAdditiveChar_mean, complexSieveLocal_fourier hp]
  split_ifs <;> ring

theorem complexSieveLocal_product_fourier (hp : 1 < p) (k : ZMod p) (a b : Bool) :
    finiteMean (fun x => (if a then complexSieveLocal p x else 1) *
      (if b then complexSieveLocal p x else 1) * localAdditiveChar k x) =
      (localSieveCoefficient (sieveLocalWeight p) a b (decide (k ≠ 0)) : ℂ) := by
  have hcast : ((sieveLocalWeight p : ℝ) : ℂ) = 1 / ((p : ℂ) - 1) := by
    simp [sieveLocalWeight]
  cases a <;> cases b
  · change finiteMean (fun x => (1 : ℂ) * 1 * localAdditiveChar k x) = _
    simp only [one_mul]
    rw [localAdditiveChar_mean]
    by_cases hk : k = 0 <;> simp [localSieveCoefficient, hk]
  · change finiteMean (fun x => 1 * complexSieveLocal p x * localAdditiveChar k x) = _
    simp only [one_mul]
    rw [complexSieveLocal_fourier hp]
    by_cases hk : k = 0 <;> simp [localSieveCoefficient, hk, hcast]
  · change finiteMean (fun x => complexSieveLocal p x * 1 * localAdditiveChar k x) = _
    simp only [mul_one]
    rw [complexSieveLocal_fourier hp]
    by_cases hk : k = 0 <;> simp [localSieveCoefficient, hk, hcast]
  · change finiteMean (fun x => complexSieveLocal p x * complexSieveLocal p x *
      localAdditiveChar k x) = _
    simp_rw [← pow_two]
    rw [complexSieveLocal_square_fourier hp]
    by_cases hk : k = 0 <;> simp [localSieveCoefficient, hk, hcast]

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem four_sieveLocalWeight_le {p : ℕ} (hp : 25 ≤ p) :
    4 * sieveLocalWeight p ≤ 1 / Real.sqrt (p : ℝ) := by
  have hpR : (25 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hs : 5 ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hs0 : 0 < Real.sqrt (p : ℝ) := by linarith
  have hsq := Real.sq_sqrt hp0
  have hmul : 0 ≤ (Real.sqrt (p : ℝ) - 5) * Real.sqrt (p : ℝ) :=
    mul_nonneg (by linarith) hs0.le
  have hbound : 4 * Real.sqrt (p : ℝ) ≤ (p : ℝ) - 1 := by nlinarith
  unfold sieveLocalWeight
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1) hs0).mpr
  simpa only [one_mul] using hbound

theorem four_pow_tensorWeight_le {ι : Type*} [DecidableEq ι]
    (m : ι → ℕ) (R : Finset ι) (hm : ∀ i ∈ R, 25 ≤ m i) :
    (4 : ℝ) ^ R.card * tensorWeight (fun i => sieveLocalWeight (m i)) R ≤
      1 / Real.sqrt ((∏ i ∈ R, m i : ℕ) : ℝ) := by
  calc
    _ = ∏ i ∈ R, 4 * sieveLocalWeight (m i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      rfl
    _ ≤ ∏ i ∈ R, 1 / Real.sqrt (m i : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact mul_nonneg (by norm_num) (sieveLocalWeight_pos (by have := hm i hi; omega)).le
      · intro i hi
        exact four_sieveLocalWeight_le (hm i hi)
    _ = 1 / Real.sqrt ((∏ i ∈ R, m i : ℕ) : ℝ) := by
      simp only [one_div, Finset.prod_inv_distrib, Nat.cast_prod]
      rw [Real.sqrt_prod R (fun i _ => Nat.cast_nonneg (m i))]

theorem normalizedSieveCoefficient_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 25 ≤ m i) (z : ℝ) (hz : 1 < z) (R : Finset ι) :
    |normalizedSieveCoefficient (fun i => sieveLocalWeight (m i)) (sieveSupport m z) R| ≤
      1 / (sieveMass m z * Real.sqrt ((∏ i ∈ R, m i : ℕ) : ℝ)) := by
  have hm1 : ∀ i, 1 < m i := by intro i; have := hm i; omega
  have hG := sieveMass_pos hm1 hz
  have hbase := normalizedSieveCoefficient_bound (fun i => sieveLocalWeight (m i))
    (fun i => (sieveLocalWeight_pos (hm1 i)).le)
    (fun i => sieveLocalWeight_le_one (hm1 i)) (sieveSupport m z)
    (sieveSupport_empty hz) (sieveSupport_downwardClosed (fun i => (hm1 i).le) z) R
  calc
    _ ≤ ((4 : ℝ) ^ R.card * tensorWeight (fun i => sieveLocalWeight (m i)) R) /
        sieveMass m z := hbase
    _ ≤ (1 / Real.sqrt ((∏ i ∈ R, m i : ℕ) : ℝ)) / sieveMass m z :=
      (div_le_div_iff_of_pos_right hG).mpr (four_pow_tensorWeight_le m R (fun i _ => hm i))
    _ = _ := by ring

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tensorSieveCoefficient_zero_of_not_subset (w : ι → ℝ) (R s t : Finset ι)
    (hR : ¬R ⊆ s ∪ t) : tensorSieveCoefficient w R s t = 0 := by
  obtain ⟨i, hiR, hist⟩ := Finset.not_subset.mp hR
  have his : i ∉ s := fun hi => hist (Finset.mem_union_left _ hi)
  have hit : i ∉ t := fun hi => hist (Finset.mem_union_right _ hi)
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [localSieveCoefficient, hiR, his, hit]

omit [Fintype ι] in
theorem product_subset_union_le (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i)
    {R s t : Finset ι} (hR : R ⊆ s ∪ t) :
    (∏ i ∈ R, m i) ≤ (∏ i ∈ s, m i) * ∏ i ∈ t, m i := by
  have hsub : (∏ i ∈ R, m i) ≤ ∏ i ∈ s ∪ t, m i :=
    Finset.prod_le_prod_of_subset_of_one_le hR (fun i _ _ => hm i)
  have hi : 1 ≤ ∏ i ∈ s ∩ t, m i := Finset.one_le_prod (fun i _ => hm i)
  have hu : (∏ i ∈ s ∪ t, m i) ≤
      (∏ i ∈ s ∪ t, m i) * ∏ i ∈ s ∩ t, m i := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  exact hsub.trans (hu.trans_eq Finset.prod_union_inter)

theorem normalizedSieveCoefficient_zero_of_large_support (m : ι → ℕ)
    (hm : ∀ i, 1 ≤ m i) (z : ℝ) (hz : 0 < z) (R : Finset ι)
    (hR : z ^ 2 ≤ ((∏ i ∈ R, m i : ℕ) : ℝ)) :
    normalizedSieveCoefficient (fun i => sieveLocalWeight (m i)) (sieveSupport m z) R = 0 := by
  have hzero : ∀ s ∈ sieveSupport m z, ∀ t ∈ sieveSupport m z,
      tensorSieveCoefficient (fun i => sieveLocalWeight (m i)) R s t = 0 := by
    intro s hs t ht
    apply tensorSieveCoefficient_zero_of_not_subset
    intro hsub
    have hprod : ((∏ i ∈ R, m i : ℕ) : ℝ) ≤
        ((∏ i ∈ s, m i : ℕ) : ℝ) * ((∏ i ∈ t, m i : ℕ) : ℝ) := by
      exact_mod_cast product_subset_union_le m hm hsub
    have hs' := (Finset.mem_filter.mp hs).2
    have ht' := (Finset.mem_filter.mp ht).2
    have htpos : 0 < ((∏ i ∈ t, m i : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun i _ => lt_of_lt_of_le Nat.zero_lt_one (hm i))
    have hmul : ((∏ i ∈ s, m i : ℕ) : ℝ) * ((∏ i ∈ t, m i : ℕ) : ℝ) < z * z :=
      (mul_lt_mul_of_pos_right hs' htpos).trans (mul_lt_mul_of_pos_left ht' hz)
    nlinarith
  unfold normalizedSieveCoefficient
  rw [Finset.sum_eq_zero (fun s hs => Finset.sum_eq_zero (fun t ht => hzero s hs t ht))]
  exact zero_div _

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

abbrev ComplexSieveCube := ∀ i, ZMod (m i)

noncomputable def complexTensorBasis (s : Finset ι) (x : ComplexSieveCube m) : ℂ :=
  ∏ i, if i ∈ s then complexSieveLocal (m i) (x i) else 1

noncomputable def tensorAdditiveChar (k x : ComplexSieveCube m) : ℂ :=
  ∏ i, localAdditiveChar (k i) (x i)

noncomputable def tensorFourier (f : ComplexSieveCube m → ℂ) (k : ComplexSieveCube m) : ℂ :=
  finiteMean (fun x => f x * tensorAdditiveChar m k x)

noncomputable def frequencySupport (k : ComplexSieveCube m) : Finset ι :=
  Finset.univ.filter (fun i => k i ≠ 0)

noncomputable def sieveCubeToZMod : SieveCube m ≃ ComplexSieveCube m :=
  Equiv.piCongrRight (fun i => (ZMod.finEquiv (m i)).toEquiv)

theorem complexTensorBasis_equiv (s : Finset ι) (x : SieveCube m) :
    complexTensorBasis m s (sieveCubeToZMod m x) =
      (tensorBasis (fun i => sieveLocal (m i)) s x : ℂ) := by
  unfold complexTensorBasis tensorBasis
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [ite_eq_left hi]
    change complexSieveLocal (m i) (ZMod.finEquiv (m i) (x i)) = _
    exact complexSieveLocal_fin (x i)
  · simp [hi]

theorem tensorFourier_basis_product (hm : ∀ i, 1 < m i)
    (s t : Finset ι) (k : ComplexSieveCube m) :
    tensorFourier m (fun x => complexTensorBasis m s x * complexTensorBasis m t x) k =
      (tensorSieveCoefficient (fun i => sieveLocalWeight (m i)) (frequencySupport m k) s t : ℂ) := by
  have hfactor : tensorFourier m
      (fun x => complexTensorBasis m s x * complexTensorBasis m t x) k =
      ∏ i, finiteMean (fun x : ZMod (m i) =>
        (if i ∈ s then complexSieveLocal (m i) x else 1) *
        (if i ∈ t then complexSieveLocal (m i) x else 1) * localAdditiveChar (k i) x) := by
    simpa only [tensorFourier, complexTensorBasis, tensorAdditiveChar,
      Finset.prod_mul_distrib] using finiteMean_prod (fun i x =>
        (if i ∈ s then complexSieveLocal (m i) x else 1) *
        (if i ∈ t then complexSieveLocal (m i) x else 1) * localAdditiveChar (k i) x)
  rw [hfactor]
  unfold tensorSieveCoefficient
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  simpa only [frequencySupport, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] using
    complexSieveLocal_product_fourier (hm i) (k i) (decide (i ∈ s)) (decide (i ∈ t))

theorem tensorFourier_sum {κ : Type*} (F : Finset κ) (f : κ → ComplexSieveCube m → ℂ)
    (k : ComplexSieveCube m) :
    tensorFourier m (fun x => ∑ s ∈ F, f s x) k = ∑ s ∈ F, tensorFourier m (f s) k := by
  unfold tensorFourier
  simp only [Finset.sum_mul]
  exact finiteMean_sum F _

theorem tensorFourier_div_const (f : ComplexSieveCube m → ℂ) (c : ℂ)
    (k : ComplexSieveCube m) :
    tensorFourier m (fun x => f x / c) k = tensorFourier m f k / c := by
  unfold tensorFourier
  simp only [div_eq_mul_inv]
  calc
    _ = finiteMean (fun x => (f x * tensorAdditiveChar m k x) * c⁻¹) := by
      congr 1
      funext x
      ring
    _ = _ := finiteMean_mul_const _ _

noncomputable def complexSelbergSum (z : ℝ) (x : ComplexSieveCube m) : ℂ :=
  ∑ s ∈ sieveSupport m z, complexTensorBasis m s x

noncomputable def complexSelbergMajorant (z : ℝ) (x : ComplexSieveCube m) : ℂ :=
  complexSelbergSum m z x ^ 2 / (sieveMass m z : ℂ) ^ 2

theorem complexSelbergMajorant_equiv (z : ℝ) (x : SieveCube m) :
    complexSelbergMajorant m z (sieveCubeToZMod m x) = (sieveMajorant m z x : ℂ) := by
  have hsum : complexSelbergSum m z (sieveCubeToZMod m x) =
      (selbergSum (fun i => sieveLocal (m i)) (sieveSupport m z) x : ℂ) := by
    unfold complexSelbergSum selbergSum
    simp only [Complex.ofReal_sum, complexTensorBasis_equiv]
  unfold complexSelbergMajorant
  rw [hsum]
  unfold sieveMajorant selbergMajorant sieveMass
  push_cast
  rfl

theorem complexSelbergMajorant_fourier (hm : ∀ i, 1 < m i)
    (z : ℝ) (k : ComplexSieveCube m) :
    tensorFourier m (complexSelbergMajorant m z) k =
      (normalizedSieveCoefficient (fun i => sieveLocalWeight (m i))
        (sieveSupport m z) (frequencySupport m k) : ℂ) := by
  change tensorFourier m (fun x => complexSelbergSum m z x ^ 2 / (sieveMass m z : ℂ) ^ 2) k = _
  rw [tensorFourier_div_const]
  have hsum : (fun x => complexSelbergSum m z x ^ 2) =
      fun x => ∑ s ∈ sieveSupport m z, ∑ t ∈ sieveSupport m z,
        complexTensorBasis m s x * complexTensorBasis m t x := by
    funext x
    simp only [complexSelbergSum, pow_two, Finset.sum_mul_sum]
  rw [hsum, tensorFourier_sum]
  simp_rw [tensorFourier_sum, tensorFourier_basis_product m hm]
  unfold normalizedSieveCoefficient sieveMass
  push_cast
  rfl

theorem complexSelbergMajorant_fourier_decay (hm : ∀ i, 25 ≤ m i)
    (z : ℝ) (hz : 1 < z) (k : ComplexSieveCube m) :
    ‖tensorFourier m (complexSelbergMajorant m z) k‖ ≤
      1 / (sieveMass m z *
        Real.sqrt ((∏ i ∈ frequencySupport m k, m i : ℕ) : ℝ)) := by
  rw [complexSelbergMajorant_fourier m (by intro i; have := hm i; omega),
    Complex.norm_real, Real.norm_eq_abs]
  exact normalizedSieveCoefficient_decay m hm z hz (frequencySupport m k)

theorem complexSelbergMajorant_fourier_zero_of_large_support (hm : ∀ i, 1 < m i)
    (z : ℝ) (hz : 0 < z) (k : ComplexSieveCube m)
    (hk : z ^ 2 ≤ ((∏ i ∈ frequencySupport m k, m i : ℕ) : ℝ)) :
    tensorFourier m (complexSelbergMajorant m z) k = 0 := by
  rw [complexSelbergMajorant_fourier m hm]
  rw [normalizedSieveCoefficient_zero_of_large_support m (fun i => (hm i).le) z hz _ hk]
  rfl

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem localAdditiveChar_mul_neg {p : ℕ} [NeZero p] (k x y : ZMod p) :
    localAdditiveChar k x * localAdditiveChar (-k) y = localAdditiveChar k (x - y) := by
  unfold localAdditiveChar
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem localAdditiveChar_symm {p : ℕ} [NeZero p] (k x : ZMod p) :
    localAdditiveChar k x = localAdditiveChar x k := by
  unfold localAdditiveChar
  congr 1
  ring

theorem localAdditiveChar_orthogonality {p : ℕ} [NeZero p] (x y : ZMod p) :
    (∑ k : ZMod p, localAdditiveChar k x * localAdditiveChar (-k) y) =
      if x = y then (p : ℂ) else 0 := by
  calc
    _ = ∑ k : ZMod p, localAdditiveChar (x - y) k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [localAdditiveChar_mul_neg, localAdditiveChar_symm]
    _ = _ := by rw [localAdditiveChar_sum]; simp only [sub_eq_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

theorem tensorAdditiveChar_orthogonality (x y : ComplexSieveCube m) :
    (∑ k : ComplexSieveCube m, tensorAdditiveChar m k x * tensorAdditiveChar m (-k) y) =
      if x = y then (Fintype.card (ComplexSieveCube m) : ℂ) else 0 := by
  have hprod : (∑ k : ComplexSieveCube m,
      tensorAdditiveChar m k x * tensorAdditiveChar m (-k) y) =
      ∏ i, ∑ k : ZMod (m i), localAdditiveChar k (x i) * localAdditiveChar (-k) (y i) := by
    simpa only [tensorAdditiveChar, Pi.neg_apply, Finset.prod_mul_distrib] using
      (Fintype.prod_sum (fun i k => localAdditiveChar k (x i) * localAdditiveChar (-k) (y i))).symm
  rw [hprod]
  simp_rw [localAdditiveChar_orthogonality]
  by_cases hxy : x = y
  · subst y
    simp [ComplexSieveCube, Fintype.card_pi, ZMod.card, Nat.cast_prod]
  · rw [ite_eq_right hxy]
    have hnot : ¬∀ i, x i = y i := fun h => hxy (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem tensorFourier_inversion (f : ComplexSieveCube m → ℂ) (y : ComplexSieveCube m) :
    (∑ k : ComplexSieveCube m, tensorFourier m f k * tensorAdditiveChar m (-k) y) = f y := by
  calc
    _ = finiteMean (fun x => ∑ k : ComplexSieveCube m,
        (f x * tensorAdditiveChar m k x) * tensorAdditiveChar m (-k) y) := by
      simp only [finiteMean_sum, finiteMean_mul_const, tensorFourier]
    _ = finiteMean (fun x => f x * ∑ k : ComplexSieveCube m,
        tensorAdditiveChar m k x * tensorAdditiveChar m (-k) y) := by
      congr 1
      funext x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = finiteMean (fun x => f x *
        if x = y then (Fintype.card (ComplexSieveCube m) : ℂ) else 0) := by
      simp only [tensorAdditiveChar_orthogonality]
    _ = f y := by
      unfold finiteMean
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_div_cancel_right₀ _ (by exact_mod_cast Fintype.card_ne_zero)

theorem complexSelbergMajorant_spectral_expansion (hm : ∀ i, 1 < m i)
    (z : ℝ) (hz : 0 < z) (x : ComplexSieveCube m) :
    complexSelbergMajorant m z x =
      ∑ k : ComplexSieveCube m with
        ((∏ i ∈ frequencySupport m k, m i : ℕ) : ℝ) < z ^ 2,
        tensorFourier m (complexSelbergMajorant m z) k * tensorAdditiveChar m (-k) x := by
  rw [← tensorFourier_inversion m (complexSelbergMajorant m z) x]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  have hlarge : z ^ 2 ≤ ((∏ i ∈ frequencySupport m k, m i : ℕ) : ℝ) := by
    by_contra h
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
  rw [complexSelbergMajorant_fourier_zero_of_large_support m hm z hz k hlarge, zero_mul]

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def unitExp (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem unitExp_add (s t : ℝ) : unitExp (s + t) = unitExp s * unitExp t := by
  unfold unitExp
  push_cast
  rw [mul_add, Complex.exp_add]

theorem unitExp_int (n : ℤ) : unitExp n = 1 := by
  unfold unitExp
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨n, by push_cast; ring⟩

theorem unitExp_nat_mul (t : ℝ) (n : ℕ) : unitExp (n * t) = unitExp t ^ n := by
  unfold unitExp
  push_cast
  rw [show 2 * Real.pi * Complex.I * ((n : ℂ) * t) =
    (n : ℂ) * (2 * Real.pi * Complex.I * t) by ring]
  exact Complex.exp_nat_mul _ _

theorem unitExp_int_mul (t : ℝ) (n : ℤ) : unitExp (n * t) = unitExp t ^ n := by
  unfold unitExp
  push_cast
  rw [show 2 * Real.pi * Complex.I * ((n : ℂ) * t) =
    (n : ℂ) * (2 * Real.pi * Complex.I * t) by ring]
  exact Complex.exp_int_mul _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

noncomputable def integerCube (n : ℕ) : ComplexSieveCube m := fun i => (n : ZMod (m i))

noncomputable def integerCubeZ (n : ℤ) : ComplexSieveCube m := fun i => (n : ZMod (m i))

noncomputable def generatorCharacter (k : ComplexSieveCube m) : ℂ :=
  tensorAdditiveChar m (-k) (fun _ => 1)

omit [DecidableEq ι] in
theorem tensorAdditiveChar_symm (x y : ComplexSieveCube m) :
    tensorAdditiveChar m x y = tensorAdditiveChar m y x := by
  unfold tensorAdditiveChar
  apply Finset.prod_congr rfl
  intro i _
  exact localAdditiveChar_symm _ _

omit [DecidableEq ι] in
theorem tensorCharacter_nat (k : ComplexSieveCube m) (n : ℕ) :
    tensorAdditiveChar m (-k) (integerCube m n) = generatorCharacter m k ^ n := by
  simp only [generatorCharacter, tensorAdditiveChar, integerCube]
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply, localAdditiveChar, neg_neg, mul_one]
  calc
    ZMod.stdAddChar (k i * (n : ZMod (m i))) = ZMod.stdAddChar (n • k i) := by
      congr 1
      simp only [nsmul_eq_mul, mul_comm]
    _ = ZMod.stdAddChar (k i) ^ n := AddChar.map_nsmul_eq_pow _ _ _

omit [DecidableEq ι] in
theorem tensorCharacter_int (k : ComplexSieveCube m) (n : ℤ) :
    tensorAdditiveChar m (-k) (integerCubeZ m n) = generatorCharacter m k ^ n := by
  simp only [generatorCharacter, tensorAdditiveChar, integerCubeZ]
  rw [← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply, localAdditiveChar, neg_neg, mul_one]
  calc
    ZMod.stdAddChar (k i * (n : ZMod (m i))) = ZMod.stdAddChar (n • k i) := by
      congr 1
      simp only [zsmul_eq_mul, mul_comm]
    _ = ZMod.stdAddChar (k i) ^ n := AddChar.map_zsmul_eq_zpow _ _ _

omit [DecidableEq ι] in
theorem integerCube_surjective (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j)) : Function.Surjective (integerCube m) := by
  intro x
  have hpair : Set.Pairwise (↑(Finset.univ : Finset ι)) (fun i j => (m i).Coprime (m j)) := by
    intro i _ j _ hij
    exact hcop i j hij
  let n := Nat.chineseRemainderOfFinset (fun i => (x i).val) m Finset.univ
    (fun i _ => Nat.ne_of_gt (hm i)) hpair
  refine ⟨n.val, ?_⟩
  funext i
  have hi : n.val % m i = (x i).val % m i := n.property i (Finset.mem_univ i)
  have hmod : n.val % m i = (x i).val := hi.trans (Nat.mod_eq_of_lt (ZMod.val_lt _))
  change (n.val : ZMod (m i)) = x i
  rw [← ZMod.natCast_mod n.val (m i), hmod, ZMod.natCast_zmod_val]

theorem tensorCharacter_injective (k l : ComplexSieveCube m)
    (h : ∀ x, tensorAdditiveChar m k x = tensorAdditiveChar m l x) : k = l := by
  by_contra hkl
  have hsum : (∑ x : ComplexSieveCube m,
      tensorAdditiveChar m x k * tensorAdditiveChar m (-x) l) =
      ∑ x : ComplexSieveCube m, tensorAdditiveChar m x k * tensorAdditiveChar m (-x) k := by
    apply Finset.sum_congr rfl
    intro x _
    rw [tensorAdditiveChar_symm m (-x) l, ← h (-x), tensorAdditiveChar_symm m k (-x)]
  have hz : (Fintype.card (ComplexSieveCube m) : ℂ) = 0 := by
    calc
      _ = ∑ x : ComplexSieveCube m,
          tensorAdditiveChar m x k * tensorAdditiveChar m (-x) k := by
        simpa using (tensorAdditiveChar_orthogonality m k k).symm
      _ = ∑ x : ComplexSieveCube m,
          tensorAdditiveChar m x k * tensorAdditiveChar m (-x) l := hsum.symm
      _ = 0 := by simpa [hkl] using tensorAdditiveChar_orthogonality m k l
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hz

theorem generatorCharacter_injective (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    Function.Injective (generatorCharacter m) := by
  intro k l hkl
  have hneg : -k = -l := by
    apply tensorCharacter_injective m
    intro x
    obtain ⟨n, rfl⟩ := integerCube_surjective m hm hcop x
    rw [tensorCharacter_nat, tensorCharacter_nat, hkl]
  exact neg_injective hneg

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem unitExp_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    unitExp (∑ i ∈ S, f i) = ∏ i ∈ S, unitExp (f i) := by
  unfold unitExp
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]

theorem local_generator_unitExp {p : ℕ} [NeZero p] (k : ZMod p) :
    localAdditiveChar (-k) 1 = unitExp ((k.val : ℝ) / p) := by
  simp only [localAdditiveChar, neg_neg, mul_one]
  calc
    ZMod.stdAddChar k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / p) := by
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
        (ZMod.stdAddChar_coe (N := p) (k.val : ℤ))
    _ = unitExp ((k.val : ℝ) / p) := by
      unfold unitExp
      push_cast
      congr 1
      ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

noncomputable def sieveFrequency (k : ComplexSieveCube m) : ℝ :=
  ∑ i, (k i).val / (m i : ℝ)

omit [DecidableEq ι] in
theorem generatorCharacter_unitExp (k : ComplexSieveCube m) :
    generatorCharacter m k = unitExp (sieveFrequency m k) := by
  unfold generatorCharacter tensorAdditiveChar sieveFrequency
  simp only [Pi.neg_apply, local_generator_unitExp]
  exact (unitExp_sum Finset.univ (fun i => (k i).val / (m i : ℝ))).symm

omit [DecidableEq ι] in
theorem integer_character_unitExp (k : ComplexSieveCube m) (n : ℕ) :
    tensorAdditiveChar m (-k) (integerCube m n) = unitExp (n * sieveFrequency m k) := by
  rw [tensorCharacter_nat, generatorCharacter_unitExp, unitExp_nat_mul]

omit [DecidableEq ι] in
theorem integer_character_unitExp_int (k : ComplexSieveCube m) (n : ℤ) :
    tensorAdditiveChar m (-k) (integerCubeZ m n) = unitExp (n * sieveFrequency m k) := by
  rw [tensorCharacter_int, generatorCharacter_unitExp, unitExp_int_mul]

theorem frequency_exponential_injective (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    Function.Injective (fun k => unitExp (sieveFrequency m k)) := by
  intro k l h
  apply generatorCharacter_injective m hm hcop
  simpa only [generatorCharacter_unitExp] using h

theorem frequency_difference_not_int (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    {k l : ComplexSieveCube m} (hkl : k ≠ l) (n : ℤ) :
    sieveFrequency m k - sieveFrequency m l ≠ (n : ℝ) := by
  intro h
  have heq : sieveFrequency m k = sieveFrequency m l + n := by linarith
  apply hkl
  apply frequency_exponential_injective m hm hcop
  change unitExp (sieveFrequency m k) = unitExp (sieveFrequency m l)
  rw [heq, unitExp_add, unitExp_int, mul_one]

noncomputable def spectralDenominator (k : ComplexSieveCube m) : ℕ :=
  ∏ i ∈ frequencySupport m k, m i

noncomputable def spectralNumerator (k : ComplexSieveCube m) : ℕ :=
  ∑ i, (k i).val * (spectralDenominator m k / m i)

omit [DecidableEq ι] in
theorem spectralDenominator_pos (k : ComplexSieveCube m) : 0 < spectralDenominator m k :=
  Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (m i)))

omit [DecidableEq ι] in
theorem sieveFrequency_eq_fraction (k : ComplexSieveCube m) :
    sieveFrequency m k = (spectralNumerator m k : ℝ) / spectralDenominator m k := by
  have hD : (spectralDenominator m k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (spectralDenominator_pos m k))
  apply (eq_div_iff hD).mpr
  unfold sieveFrequency spectralNumerator
  rw [Finset.sum_mul, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hk : k i = 0
  · simp [hk]
  · have hi : i ∈ frequencySupport m k := by simp [frequencySupport, hk]
    have hdiv : m i ∣ spectralDenominator m k := Finset.dvd_prod_of_mem m hi
    have hfactor : ((spectralDenominator m k / m i : ℕ) : ℝ) * (m i : ℝ) =
        spectralDenominator m k := by exact_mod_cast Nat.div_mul_cancel hdiv
    have hm0 : (m i : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (m i))
    rw [Nat.cast_mul]
    calc
      ((k i).val / (m i : ℝ)) * spectralDenominator m k =
          ((k i).val / (m i : ℝ)) * (((spectralDenominator m k / m i : ℕ) : ℝ) * m i) :=
        by rw [hfactor]
      _ = _ := by field_simp

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem fraction_integer_separation (a b d e : ℕ) (hd : 0 < d) (he : 0 < e) (n : ℤ)
    (hne : (a : ℝ) / d - (b : ℝ) / e ≠ (n : ℝ)) :
    1 / ((d : ℝ) * e) ≤ |(a : ℝ) / d - (b : ℝ) / e - n| := by
  let z : ℤ := (a : ℤ) * e - (b : ℤ) * d - n * d * e
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he)
  have hprod : 0 < (d : ℝ) * e := mul_pos (by exact_mod_cast hd) (by exact_mod_cast he)
  have hratio : (a : ℝ) / d - (b : ℝ) / e - n = (z : ℝ) / ((d : ℝ) * e) := by
    dsimp only [z]
    push_cast
    field_simp
  have hz : z ≠ 0 := by
    intro hz0
    have hzero : (a : ℝ) / d - (b : ℝ) / e - n = 0 := by rw [hratio, hz0]; simp
    exact hne (sub_eq_zero.mp hzero)
  have hzR : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [hratio, abs_div, abs_of_pos hprod]
  exact div_le_div_of_nonneg_right hzR hprod.le

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

theorem sieveFrequency_integer_separation (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    {k l : ComplexSieveCube m} (hkl : k ≠ l) (n : ℤ) :
    1 / ((spectralDenominator m k : ℝ) * spectralDenominator m l) ≤
      |sieveFrequency m k - sieveFrequency m l - n| := by
  rw [sieveFrequency_eq_fraction m k, sieveFrequency_eq_fraction m l]
  apply fraction_integer_separation _ _ _ _
    (spectralDenominator_pos m k) (spectralDenominator_pos m l) n
  simpa only [← sieveFrequency_eq_fraction m k, ← sieveFrequency_eq_fraction m l] using
    frequency_difference_not_int m hm hcop hkl n

theorem sieveFrequency_separated (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j)) {Z : ℝ} (_hZ : 0 < Z)
    {k l : ComplexSieveCube m} (hkl : k ≠ l)
    (hk : (spectralDenominator m k : ℝ) < Z ^ 2)
    (hl : (spectralDenominator m l : ℝ) < Z ^ 2) (n : ℤ) :
    1 / Z ^ 4 ≤ |sieveFrequency m k - sieveFrequency m l - n| := by
  have hD : 0 < (spectralDenominator m k : ℝ) * spectralDenominator m l :=
    mul_pos (by exact_mod_cast spectralDenominator_pos m k)
      (by exact_mod_cast spectralDenominator_pos m l)
  have hupper : (spectralDenominator m k : ℝ) * spectralDenominator m l ≤ Z ^ 4 := by
    calc
      _ ≤ Z ^ 2 * Z ^ 2 := mul_le_mul hk.le hl.le
        (by exact_mod_cast (spectralDenominator_pos m l).le) (sq_nonneg Z)
      _ = Z ^ 4 := by ring
  exact (one_div_le_one_div_of_le hD hupper).trans
    (sieveFrequency_integer_separation m hm hcop hkl n)

theorem sieveFrequency_circle_separated (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j)) {Z : ℝ} (hZ : 0 < Z)
    {k l : ComplexSieveCube m} (hkl : k ≠ l)
    (hk : (spectralDenominator m k : ℝ) < Z ^ 2)
    (hl : (spectralDenominator m l : ℝ) < Z ^ 2) :
    1 / Z ^ 4 ≤ dist (sieveFrequency m k : UnitAddCircle) (sieveFrequency m l : UnitAddCircle) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  exact sieveFrequency_separated m hm hcop hZ hkl hk hl _

theorem sieveFrequency_unique_near (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j)) {Z η : ℝ} (hZ : 0 < Z)
    (hη : 2 * η < 1 / Z ^ 4) (x : UnitAddCircle) {k l : ComplexSieveCube m}
    (hk : (spectralDenominator m k : ℝ) < Z ^ 2)
    (hl : (spectralDenominator m l : ℝ) < Z ^ 2)
    (hkx : dist (sieveFrequency m k : UnitAddCircle) x ≤ η)
    (hlx : dist x (sieveFrequency m l : UnitAddCircle) ≤ η) : k = l := by
  by_contra hkl
  have hsep := sieveFrequency_circle_separated m hm hcop hZ hkl hk hl
  have htri := dist_triangle (sieveFrequency m k : UnitAddCircle) x
    (sieveFrequency m l : UnitAddCircle)
  linarith

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem finiteMean_complexCast {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    finiteMean (fun x => (f x : ℂ)) = ((finiteMean f : ℝ) : ℂ) := by
  unfold finiteMean
  push_cast
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

omit [∀ i, NeZero (m i)] in
theorem complexTensorBasis_on_survivor (s : Finset ι) (x : ComplexSieveCube m)
    (hx : ∀ i, x i ≠ 0) :
    complexTensorBasis m s x = (tensorWeight (fun i => sieveLocalWeight (m i)) s : ℂ) := by
  unfold complexTensorBasis
  simp only [complexSieveLocal, ite_eq_right (hx _)]
  rw [Fintype.prod_ite_mem]
  unfold tensorWeight sieveLocalWeight
  push_cast
  rfl

omit [∀ i, NeZero (m i)] in
theorem complexSelbergMajorant_on_survivor (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 1 < z)
    (x : ComplexSieveCube m) (hx : ∀ i, x i ≠ 0) : complexSelbergMajorant m z x = 1 := by
  have hsum : complexSelbergSum m z x = (sieveMass m z : ℂ) := by
    unfold complexSelbergSum sieveMass selbergMass
    simp only [complexTensorBasis_on_survivor m _ x hx, Complex.ofReal_sum]
  unfold complexSelbergMajorant
  rw [hsum]
  exact div_self (pow_ne_zero _ (by exact_mod_cast (ne_of_gt (sieveMass_pos hm hz))))

theorem tensorFourier_zero (f : ComplexSieveCube m → ℂ) : tensorFourier m f 0 = finiteMean f := by
  unfold tensorFourier tensorAdditiveChar
  simp only [Pi.zero_apply, localAdditiveChar, neg_zero, zero_mul,
    AddChar.map_zero_eq_one, Finset.prod_const_one, mul_one]

theorem complexSelbergMajorant_zero_coefficient (hm : ∀ i, 1 < m i)
    (z : ℝ) (hz : 1 < z) :
    tensorFourier m (complexSelbergMajorant m z) 0 = (1 / sieveMass m z : ℂ) := by
  rw [tensorFourier_zero]
  have hmean := finiteMean_equiv (sieveCubeToZMod m) (complexSelbergMajorant m z)
  rw [← hmean]
  simp only [complexSelbergMajorant_equiv, finiteMean_complexCast, sieveMajorant_mean hm hz]
  push_cast
  rfl

noncomputable def integerSieveMajorant (z : ℝ) (n : ℤ) : ℝ :=
  sieveMajorant m z ((sieveCubeToZMod m).symm (integerCubeZ m n))

noncomputable def integerSieveCoefficient (z : ℝ) (k : ComplexSieveCube m) : ℝ :=
  normalizedSieveCoefficient (fun i => sieveLocalWeight (m i)) (sieveSupport m z)
    (frequencySupport m k)

theorem integerSieveMajorant_nonneg (z : ℝ) (n : ℤ) : 0 ≤ integerSieveMajorant m z n :=
  sieveMajorant_nonneg _ _ _

theorem integerSieveMajorant_complex (z : ℝ) (n : ℤ) :
    (integerSieveMajorant m z n : ℂ) = complexSelbergMajorant m z (integerCubeZ m n) := by
  have h := complexSelbergMajorant_equiv m z ((sieveCubeToZMod m).symm (integerCubeZ m n))
  simpa only [integerSieveMajorant, Equiv.apply_symm_apply] using h.symm

theorem integerSieveMajorant_eq_one (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 1 < z)
    (n : ℤ) (hn : ∀ i, (n : ZMod (m i)) ≠ 0) : integerSieveMajorant m z n = 1 := by
  apply Complex.ofReal_injective
  rw [integerSieveMajorant_complex]
  exact complexSelbergMajorant_on_survivor m hm z hz (integerCubeZ m n) hn

theorem integerSieveMajorant_expansion (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 0 < z) (n : ℤ) :
    (integerSieveMajorant m z n : ℂ) =
      ∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < z ^ 2,
        (integerSieveCoefficient m z k : ℂ) * unitExp (n * sieveFrequency m k) := by
  rw [integerSieveMajorant_complex, complexSelbergMajorant_spectral_expansion m hm z hz]
  simp only [spectralDenominator, integer_character_unitExp_int,
    complexSelbergMajorant_fourier m hm z, integerSieveCoefficient]
  rfl

theorem integerSieveCoefficient_zero (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 1 < z) :
    integerSieveCoefficient m z 0 = 1 / sieveMass m z := by
  apply Complex.ofReal_injective
  have h := complexSelbergMajorant_zero_coefficient m hm z hz
  rw [complexSelbergMajorant_fourier m hm z] at h
  simpa only [integerSieveCoefficient, Complex.ofReal_div, Complex.ofReal_one] using h

omit [∀ i, NeZero (m i)] in
theorem integerSieveCoefficient_bound (hm : ∀ i, 25 ≤ m i) (z : ℝ) (hz : 1 < z)
    (k : ComplexSieveCube m) :
    |integerSieveCoefficient m z k| ≤
      1 / (sieveMass m z * Real.sqrt (spectralDenominator m k : ℝ)) :=
  normalizedSieveCoefficient_decay m hm z hz (frequencySupport m k)

end Erdos12Proof
end

section

open scoped ComplexConjugate

namespace Erdos12Proof

variable {M : ℕ} [NeZero M]

noncomputable def cyclicFourier (f : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  (M : ℂ)⁻¹ * ZMod.dft f k

theorem cyclicFourier_unscaled (f : ZMod M → ℂ) (k : ZMod M) :
    (∑ x : ZMod M, f x * ZMod.stdAddChar (-(x * k))) = (M : ℂ) * cyclicFourier f k := by
  unfold cyclicFourier
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (NeZero.ne M)), one_mul, ZMod.dft_apply]
  simp only [smul_eq_mul, mul_comm]

theorem cyclicFourier_zero (f : ZMod M → ℂ) : cyclicFourier f 0 = finiteMean f := by
  unfold cyclicFourier finiteMean
  rw [ZMod.dft_apply_zero]
  simp only [ZMod.card]
  ring

theorem cyclicFourier_inversion (f : ZMod M → ℂ) (x : ZMod M) :
    (∑ k : ZMod M, cyclicFourier f k * ZMod.stdAddChar (k * x)) = f x := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at h
  calc
    _ = (M : ℂ)⁻¹ * ∑ k : ZMod M, ZMod.stdAddChar (k * x) * ZMod.dft f k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold cyclicFourier
      ring
    _ = f x := by simpa only [smul_eq_mul] using h

theorem cyclicFourier_inner (f g : ZMod M → ℂ) :
    (∑ k : ZMod M, cyclicFourier f k * conj (cyclicFourier g k)) =
      finiteMean (fun x => f x * conj (g x)) := by
  have hsum : (∑ x : ZMod M, f x * conj (g x)) =
      (M : ℂ) * ∑ k : ZMod M, cyclicFourier f k * conj (cyclicFourier g k) := by
    calc
      _ = ∑ x : ZMod M, ∑ k : ZMod M,
          f x * (conj (cyclicFourier g k) * conj (ZMod.stdAddChar (k * x))) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← cyclicFourier_inversion g x, map_sum, Finset.mul_sum]
        simp only [map_mul]
      _ = ∑ k : ZMod M, conj (cyclicFourier g k) *
          ∑ x : ZMod M, f x * ZMod.stdAddChar (-(x * k)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [← AddChar.map_neg_eq_conj, mul_comm k x]
        ring
      _ = _ := by
        simp only [cyclicFourier_unscaled]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
  symm
  unfold finiteMean
  rw [ZMod.card, hsum]
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  field_simp

theorem cyclicFourier_parseval (f : ZMod M → ℂ) :
    (∑ k : ZMod M, ‖cyclicFourier f k‖ ^ 2) = finiteMean (fun x => ‖f x‖ ^ 2) := by
  have h := cyclicFourier_inner f f
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, finiteMean_complexCast] at h
  exact_mod_cast h

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {M : ℕ} [NeZero M]

theorem cyclicFourier_asMean (f : ZMod M → ℂ) (k : ZMod M) :
    cyclicFourier f k = finiteMean (fun x => f x * ZMod.stdAddChar (-(x * k))) := by
  symm
  unfold finiteMean
  rw [ZMod.card, cyclicFourier_unscaled]
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  field_simp

theorem cyclicFourier_positiveMean (f : ZMod M → ℂ) (k : ZMod M) :
    finiteMean (fun x => f x * ZMod.stdAddChar (k * x)) = cyclicFourier f (-k) := by
  rw [cyclicFourier_asMean]
  congr 1
  funext x
  rw [mul_neg, neg_neg, mul_comm x k]

noncomputable def cyclicCorrelation (f g h : ZMod M → ℂ) : ℂ :=
  finiteMean (fun x => finiteMean (fun y => f x * g y * h (x + y)))

theorem cyclicCorrelation_fourier (f g h : ZMod M → ℂ) :
    cyclicCorrelation f g h = ∑ k : ZMod M,
      cyclicFourier h k * cyclicFourier f (-k) * cyclicFourier g (-k) := by
  have hpoint (x y : ZMod M) : f x * g y * h (x + y) =
      ∑ k : ZMod M, cyclicFourier h k *
        (f x * ZMod.stdAddChar (k * x)) * (g y * ZMod.stdAddChar (k * y)) := by
    rw [← cyclicFourier_inversion h (x + y), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_add, AddChar.map_add_eq_mul]
    ring
  unfold cyclicCorrelation
  simp_rw [hpoint, finiteMean_sum, finiteMean_const_mul, finiteMean_mul_const,
    cyclicFourier_positiveMean]
  simp_rw [finiteMean_const_mul, cyclicFourier_positiveMean]

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def finitePushforward {α β : Type*} [Fintype α] [DecidableEq β]
    (u : α → β) (f : α → ℂ) (y : β) : ℂ :=
  ∑ x : α with u x = y, f x

theorem finitePushforward_weighted_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (u : α → β) (f : α → ℂ) (w : β → ℂ) :
    (∑ y : β, w y * finitePushforward u f y) = ∑ x : α, w (u x) * f x := by
  classical
  simp only [finitePushforward, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

variable {M : ℕ} [NeZero M]

theorem cyclicFourier_const_mul (c : ℂ) (f : ZMod M → ℂ) (k : ZMod M) :
    cyclicFourier (fun x => c * f x) k = c * cyclicFourier f k := by
  unfold cyclicFourier
  rw [ZMod.dft_const_mul]
  ring

theorem cyclicFourier_sum {κ : Type*} (S : Finset κ) (f : κ → ZMod M → ℂ) (k : ZMod M) :
    cyclicFourier (fun x => ∑ i ∈ S, f i x) k = ∑ i ∈ S, cyclicFourier (f i) k := by
  simp only [cyclicFourier_asMean, Finset.sum_mul, finiteMean_sum]

set_option maxHeartbeats 1600000 in
theorem cyclicFourier_push_dilate (d : ZMod M) (f : ZMod M → ℂ) (k : ZMod M) :
    cyclicFourier (finitePushforward (fun x => d * x) f) k = cyclicFourier f (d * k) := by
  unfold cyclicFourier
  rw [ZMod.dft_apply, ZMod.dft_apply]
  simp only [smul_eq_mul]
  rw [finitePushforward_weighted_sum]
  have hx : ∀ x : ZMod M, -(d * x * k) = -(x * (d * k)) := fun x => by ring
  simp only [hx]

noncomputable def cyclicDilateAverage (J : Finset ℕ) (f : ZMod M → ℂ) (x : ZMod M) : ℂ :=
  (J.card : ℂ)⁻¹ * ∑ j ∈ J, finitePushforward (fun y => (2 * j : ZMod M) * y) f x

theorem cyclicDilateAverage_fourier (J : Finset ℕ) (f : ZMod M → ℂ) (k : ZMod M) :
    cyclicFourier (cyclicDilateAverage J f) k =
      (J.card : ℂ)⁻¹ * ∑ j ∈ J, cyclicFourier f ((2 * j : ZMod M) * k) := by
  change cyclicFourier (fun x => (J.card : ℂ)⁻¹ *
    ∑ j ∈ J, finitePushforward (fun y => (2 * j : ZMod M) * y) f x) k = _
  rw [cyclicFourier_const_mul, cyclicFourier_sum]
  simp only [cyclicFourier_push_dilate]

theorem cyclicDilateAverage_mean (J : Finset ℕ) (hJ : J.Nonempty) (f : ZMod M → ℂ) :
    finiteMean (cyclicDilateAverage J f) = finiteMean f := by
  rw [← cyclicFourier_zero, cyclicDilateAverage_fourier]
  simp only [mul_zero, cyclicFourier_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (J.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hJ
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap Convolution ComplexConjugate

namespace Erdos12Proof

noncomputable def reflectedConjugate (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv) f).postcompCLM
      Complex.conjCLE.toContinuousLinearMap

theorem reflectedConjugate_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    reflectedConjugate f x = conj (f (-x)) := rfl

theorem fourier_conjugate (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕 f (-ξ)) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul, map_neg, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg]
  congr 2
  ring

theorem fourier_reflectedConjugate (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (reflectedConjugate f) ξ = conj (𝓕 f ξ) := by
  rw [SchwartzMap.fourier_coe]
  change 𝓕 (fun x => conj (f (-x))) ξ = conj (𝓕 f ξ)
  rw [fourier_conjugate]
  change conj (𝓕 ((f : ℝ → ℂ) ∘ LinearIsometryEquiv.neg ℝ) (-ξ)) = _
  rw [Real.fourier_comp_linearIsometry]
  change conj (𝓕 (f : ℝ → ℂ) (- -ξ)) = conj (𝓕 (f : ℝ → ℂ) ξ)
  rw [neg_neg]

noncomputable def schwartzAutocorrelation (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f (reflectedConjugate f)

noncomputable def bandlimitedKernel (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  𝓕 (schwartzAutocorrelation f)

theorem bandlimitedKernel_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bandlimitedKernel f x = (Complex.normSq (𝓕 f x) : ℂ) := by
  unfold bandlimitedKernel schwartzAutocorrelation
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.mul_apply', fourier_reflectedConjugate]
  exact Complex.mul_conj _

theorem bandlimitedKernel_real (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (bandlimitedKernel f x).im = 0 := by
  rw [bandlimitedKernel_apply]
  rfl

theorem bandlimitedKernel_nonneg (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    0 ≤ (bandlimitedKernel f x).re := by
  rw [bandlimitedKernel_apply, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem fourier_twice_schwartz (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    𝓕 (𝓕 f) x = f (-x) := by
  have hinv : (𝓕⁻ (𝓕 f) : 𝓢(ℝ, ℂ)) = f := fourierInv_fourier_eq f
  have h := congrArg (fun g : 𝓢(ℝ, ℂ) => g (-x)) hinv
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg] at h
  exact h

theorem fourier_bandlimitedKernel (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    𝓕 (bandlimitedKernel f) x = schwartzAutocorrelation f (-x) :=
  fourier_twice_schwartz _ _

theorem schwartzAutocorrelation_zero (f : 𝓢(ℝ, ℂ)) {a x : ℝ}
    (hf : ∀ y, a < |y| → f y = 0) (hx : 2 * a < |x|) :
    schwartzAutocorrelation f x = 0 := by
  rw [schwartzAutocorrelation, SchwartzMap.convolution_apply]
  rw [convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change f y * conj (f (-(x - y))) = 0
  by_cases hy : a < |y|
  · rw [hf y hy, zero_mul]
  · have hxy : a < |-(x - y)| := by
      have htriangle := abs_add_le y (x - y)
      rw [add_sub_cancel] at htriangle
      rw [abs_neg]
      linarith
    rw [hf (-(x - y)) hxy, map_zero, mul_zero]

theorem bandlimitedKernel_fourier_support (f : 𝓢(ℝ, ℂ)) {a : ℝ}
    (hf : ∀ y, a < |y| → f y = 0) {ξ : ℝ} (hξ : 2 * a < |ξ|) :
    𝓕 (bandlimitedKernel f) ξ = 0 := by
  rw [fourier_bandlimitedKernel]
  exact schwartzAutocorrelation_zero f hf (by simpa only [abs_neg] using hξ)

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace Erdos12Proof

noncomputable def schwartzDilate (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : a ≠ 0) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x : ℝ => a * x)
    (by fun_prop) (antilipschitzWith_mul_left ha) f

theorem schwartzDilate_apply (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : a ≠ 0) (x : ℝ) :
    schwartzDilate f a ha x = f (a * x) := rfl

theorem fourier_comp_mul (f : ℝ → ℂ) (a : ℝ) (ha : a ≠ 0) (ξ : ℝ) :
    𝓕 (fun x => f (a * x)) ξ = |a⁻¹| • 𝓕 f (ξ / a) := by
  simp only [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * (a * x) * (ξ / a)) * Complex.I) •
        f (a * x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [show -2 * Real.pi * (a * x) * (ξ / a) = -2 * Real.pi * x * ξ by
        field_simp]
    _ = _ := Measure.integral_comp_mul_left
      (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * (ξ / a)) * Complex.I) • f y) a

theorem fourier_translate (f : ℝ → ℂ) (b ξ : ℝ) :
    𝓕 (fun x => f (x - b)) ξ = Real.fourierChar (-b * ξ) • 𝓕 f ξ := by
  have h := congrFun
    (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume f (-b)) ξ
  simpa only [Fourier.fourierIntegral_def, Function.comp_apply, Real.fourier_real_eq,
    sub_eq_add_neg] using h

noncomputable def schwartzAffine (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    𝓢(ℝ, ℂ) :=
  schwartzDilate (f.compSubConstCLM ℂ b) a ha

theorem schwartzAffine_apply (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : a ≠ 0) (b x : ℝ) :
    schwartzAffine f a ha b x = f (a * x - b) := rfl

theorem schwartzAffine_fourier (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : a ≠ 0) (b ξ : ℝ) :
    𝓕 (schwartzAffine f a ha b) ξ =
      |a⁻¹| • (Real.fourierChar (-b * (ξ / a)) • 𝓕 f (ξ / a)) := by
  rw [SchwartzMap.fourier_coe]
  change 𝓕 (fun x => f (a * x - b)) ξ = _
  rw [fourier_comp_mul (fun x => f (x - b)) a ha, fourier_translate]
  rfl

theorem schwartzAffine_fourier_support (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 0 < a)
    (b : ℝ) (hf : ∀ ξ, 1 < |ξ| → 𝓕 f ξ = 0) {ξ : ℝ} (hξ : a < |ξ|) :
    𝓕 (schwartzAffine f a ha.ne' b) ξ = 0 := by
  rw [schwartzAffine_fourier, hf, smul_zero, smul_zero]
  rw [abs_div, abs_of_pos ha]
  exact (lt_div_iff₀ ha).mpr (by simpa only [one_mul] using hξ)

theorem schwartzAffine_integral (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    (∫ x, schwartzAffine f a ha b x) = |a⁻¹| • ∫ x, f x := by
  change (∫ x, (fun y => f (y - b)) (a * x)) = _
  rw [Measure.integral_comp_mul_left (fun y : ℝ => f (y - b)) a,
    integral_sub_right_eq_self]

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap Topology ContDiff

namespace Erdos12Proof

theorem schwartz_fourier_zero (f : 𝓢(ℝ, ℂ)) :
    𝓕 f 0 = ∫ x, f x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]

theorem exists_positive_bandlimited_kernel :
    ∃ K : 𝓢(ℝ, ℂ),
      (∀ x, (K x).im = 0) ∧
      (∀ x, 0 ≤ (K x).re) ∧
      0 < (K 0).re ∧
      (∀ ξ, 1 < |ξ| → 𝓕 K ξ = 0) := by
  obtain ⟨φ, hsupport, hcompact, hsmooth, hrange, hzero⟩ :=
    exists_contDiff_tsupport_subset
      (n := ⊤) (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  let f : 𝓢(ℝ, ℂ) :=
    (hcompact.toSchwartzMap hsmooth).postcompCLM Complex.ofRealCLM
  have hnonneg : ∀ x, 0 ≤ φ x := fun x => (hrange ⟨x, rfl⟩).1
  have hintegral : 0 < ∫ x, φ x :=
    hsmooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      hcompact hnonneg (by rw [hzero]; norm_num)
  have hfzero : 𝓕 f 0 ≠ 0 := by
    rw [schwartz_fourier_zero]
    change (∫ x, (φ x : ℂ)) ≠ 0
    rw [integral_complex_ofReal]
    exact_mod_cast ne_of_gt hintegral
  have hfsupport : ∀ y, (1 / 2 : ℝ) < |y| → f y = 0 := by
    intro y hy
    change (φ y : ℂ) = 0
    apply Complex.ofReal_eq_zero.mpr
    by_contra hφ
    have hmem := hsupport (subset_tsupport φ (show y ∈ Function.support φ from hφ))
    have hbound : |y| < (1 / 2 : ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hmem
    exact (not_lt_of_ge hy.le) hbound
  refine ⟨bandlimitedKernel f, bandlimitedKernel_real f, bandlimitedKernel_nonneg f, ?_, ?_⟩
  · rw [bandlimitedKernel_apply, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hfzero
  · intro ξ hξ
    exact bandlimitedKernel_fourier_support f hfsupport (by norm_num; exact hξ)

theorem positive_schwartz_window (K : 𝓢(ℝ, ℂ)) (hK : 0 < (K 0).re) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x, |x| ≤ r → (K 0).re / 2 ≤ (K x).re := by
  have hcont : ContinuousAt (fun x => (K x).re) 0 :=
    (Complex.continuous_re.comp K.continuous).continuousAt
  have hevent : ∀ᶠ x in 𝓝 (0 : ℝ), (K 0).re / 2 < (K x).re :=
    hcont.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) zero_lt_one, min_le_right _ _, ?_⟩
  intro x hx
  apply le_of_lt (hball ?_)
  rw [dist_zero_right, Real.norm_eq_abs]
  exact hx.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap BigOperators

namespace Erdos12Proof

theorem interval_grid_covers (r η N t : ℝ) (hr : 0 < r) (hη : 0 < η)
    (ht : 0 ≤ t) (htN : t ≤ N) :
    ∃ j ∈ Finset.range (⌊N * η / r⌋₊ + 1), |η * t - r * j| ≤ r := by
  refine ⟨⌊η * t / r⌋₊, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.lt_add_one_iff]
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_right _ hr.le
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left htN hη.le
  · have hu : 0 ≤ η * t / r := div_nonneg (mul_nonneg hη.le ht) hr.le
    have habs := Nat.abs_sub_floor_le hu
    calc
      |η * t - r * (⌊η * t / r⌋₊ : ℝ)| =
          |r * (η * t / r - (⌊η * t / r⌋₊ : ℝ))| := by
        congr 1
        field_simp
      _ = r * |η * t / r - (⌊η * t / r⌋₊ : ℝ)| := by
        rw [abs_mul, abs_of_pos hr]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left habs hr.le
      _ = r := mul_one r

noncomputable def intervalMajorant (K : 𝓢(ℝ, ℂ)) (r η : ℝ) (hη : η ≠ 0) (N : ℝ) :
    𝓢(ℝ, ℂ) :=
  (2 / (K 0).re : ℝ) •
    ∑ j ∈ Finset.range (⌊N * η / r⌋₊ + 1), schwartzAffine K η hη (r * j)

theorem intervalMajorant_re (K : 𝓢(ℝ, ℂ)) (r η : ℝ) (hη : η ≠ 0) (N t : ℝ) :
    (intervalMajorant K r η hη N t).re = (2 / (K 0).re) *
      ∑ j ∈ Finset.range (⌊N * η / r⌋₊ + 1), (K (η * t - r * j)).re := by
  simp [intervalMajorant, sum_apply, smul_apply, schwartzAffine_apply]

theorem intervalMajorant_real (K : 𝓢(ℝ, ℂ)) (r η : ℝ) (hη : η ≠ 0) (N : ℝ)
    (hK : ∀ x, (K x).im = 0) (t : ℝ) :
    (intervalMajorant K r η hη N t).im = 0 := by
  simp [intervalMajorant, sum_apply, smul_apply, schwartzAffine_apply, hK]

theorem intervalMajorant_nonneg (K : 𝓢(ℝ, ℂ)) (r η : ℝ) (hη : η ≠ 0) (N : ℝ)
    (hK : ∀ x, 0 ≤ (K x).re) (t : ℝ) :
    0 ≤ (intervalMajorant K r η hη N t).re := by
  rw [intervalMajorant_re]
  exact mul_nonneg (div_nonneg (by norm_num) (hK 0)) (Finset.sum_nonneg fun j _ => hK _)

theorem intervalMajorant_ge_one (K : 𝓢(ℝ, ℂ)) (r η N : ℝ) (hr : 0 < r) (hη : 0 < η)
    (hK : ∀ x, 0 ≤ (K x).re) (hK0 : 0 < (K 0).re)
    (hwindow : ∀ x, |x| ≤ r → (K 0).re / 2 ≤ (K x).re)
    {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ N) :
    1 ≤ (intervalMajorant K r η hη.ne' N t).re := by
  obtain ⟨j, hj, hjclose⟩ := interval_grid_covers r η N t hr hη ht htN
  rw [intervalMajorant_re]
  have hsum := (hwindow _ hjclose).trans
    (Finset.single_le_sum (fun (k : ℕ) _ => hK (η * t - r * k)) hj)
  have h := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 2 / (K 0).re from div_nonneg (by norm_num) hK0.le)
  have hnorm : (2 / (K 0).re) * ((K 0).re / 2) = 1 := by field_simp
  rwa [hnorm] at h

theorem intervalMajorant_fourier_support (K : 𝓢(ℝ, ℂ)) (r η N : ℝ) (hη : 0 < η)
    (hK : ∀ ξ, 1 < |ξ| → 𝓕 K ξ = 0) {ξ : ℝ} (hξ : η < |ξ|) :
    𝓕 (intervalMajorant K r η hη.ne' N) ξ = 0 := by
  simp only [intervalMajorant, fourier_smul, fourier_sum, smul_apply, sum_apply]
  have hsum : ∑ j ∈ Finset.range (⌊N * η / r⌋₊ + 1),
      𝓕 (schwartzAffine K η hη.ne' (r * j)) ξ = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact schwartzAffine_fourier_support K η hη (r * j) hK hξ
  rw [hsum, smul_zero]

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap BigOperators

namespace Erdos12Proof

theorem schwartzAffine_integral_re (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    (∫ x, (schwartzAffine f a ha b x).re) = |a⁻¹| * ∫ x, (f x).re := by
  calc
    _ = (∫ x, schwartzAffine f a ha b x).re :=
      integral_re (schwartzAffine f a ha b).integrable
    _ = (|a⁻¹| • ∫ x, f x).re := congrArg Complex.re (schwartzAffine_integral f a ha b)
    _ = |a⁻¹| * (∫ x, f x).re := by rw [Complex.smul_re, smul_eq_mul]
    _ = |a⁻¹| * ∫ x, (f x).re :=
      congrArg (fun v : ℝ => |a⁻¹| * v) (integral_re f.integrable).symm

theorem intervalMajorant_integral (K : 𝓢(ℝ, ℂ)) (r η : ℝ) (hη : η ≠ 0) (N : ℝ) :
    (∫ x, (intervalMajorant K r η hη N x).re) =
      (2 / (K 0).re) * ((⌊N * η / r⌋₊ + 1 : ℕ) : ℝ) * |η⁻¹| * ∫ x, (K x).re := by
  simp_rw [intervalMajorant_re]
  rw [integral_const_mul, integral_finsetSum]
  · change (2 / (K 0).re) *
      (∑ j ∈ Finset.range (⌊N * η / r⌋₊ + 1),
        ∫ x, (schwartzAffine K η hη (r * j) x).re) = _
    simp_rw [schwartzAffine_integral_re]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · intro j _
    exact (schwartzAffine K η hη (r * j)).integrable.re

theorem intervalMajorant_integral_bound (K : 𝓢(ℝ, ℂ)) (r η N : ℝ)
    (hr : 0 < r) (hη : 0 < η) (hN : 0 ≤ N) (hK : ∀ x, 0 ≤ (K x).re) :
    (∫ x, (intervalMajorant K r η hη.ne' N x).re) ≤
      ((2 / (K 0).re) * (∫ x, (K x).re) * (r⁻¹ + 1) + 1) * (N + η⁻¹) := by
  have hI : 0 ≤ ∫ x, (K x).re := integral_nonneg hK
  have hc : 0 ≤ 2 / (K 0).re := div_nonneg (by norm_num) (hK 0)
  have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hN hη.le) hr.le)
  have hmass :
      (∫ x, (intervalMajorant K r η hη.ne' N x).re) ≤
        (2 / (K 0).re) * (∫ x, (K x).re) * (N / r + η⁻¹) := by
    rw [intervalMajorant_integral, abs_of_pos (inv_pos.mpr hη)]
    calc
      _ ≤ (2 / (K 0).re) * (N * η / r + 1) * η⁻¹ * ∫ x, (K x).re := by
        gcongr
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
      _ = _ := by field_simp
  have hfactor : N / r + η⁻¹ ≤ (r⁻¹ + 1) * (N + η⁻¹) := by
    have hcross : 0 ≤ r⁻¹ * η⁻¹ := mul_nonneg (inv_nonneg.mpr hr.le) (inv_nonneg.mpr hη.le)
    rw [div_eq_mul_inv]
    nlinarith
  calc
    _ ≤ (2 / (K 0).re) * (∫ x, (K x).re) * (N / r + η⁻¹) := hmass
    _ ≤ (2 / (K 0).re) * (∫ x, (K x).re) * ((r⁻¹ + 1) * (N + η⁻¹)) :=
      mul_le_mul_of_nonneg_left hfactor (mul_nonneg hc hI)
    _ ≤ _ := by
      have : 0 ≤ N + η⁻¹ := add_nonneg hN (inv_nonneg.mpr hη.le)
      nlinarith

theorem exists_interval_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ N η : ℝ, 0 ≤ N → 0 < η →
      ∃ ψ : 𝓢(ℝ, ℂ),
        (∀ x, (ψ x).im = 0) ∧
        (∀ x, 0 ≤ (ψ x).re) ∧
        (∀ x, 0 ≤ x → x ≤ N → 1 ≤ (ψ x).re) ∧
        (∀ ξ, η < |ξ| → 𝓕 ψ ξ = 0) ∧
        (∫ x, (ψ x).re) ≤ C * (N + η⁻¹) := by
  obtain ⟨K, hreal, hnonneg, hzero, hsupport⟩ := exists_positive_bandlimited_kernel
  obtain ⟨r, hr, _, hwindow⟩ := positive_schwartz_window K hzero
  refine ⟨(2 / (K 0).re) * (∫ x, (K x).re) * (r⁻¹ + 1) + 1, ?_, ?_⟩
  · have hI : 0 ≤ ∫ x, (K x).re := integral_nonneg hnonneg
    positivity
  · intro N η hN hη
    refine ⟨intervalMajorant K r η hη.ne' N,
      intervalMajorant_real K r η hη.ne' N hreal,
      intervalMajorant_nonneg K r η hη.ne' N hnonneg,
      ?_, (fun ξ hξ => intervalMajorant_fourier_support K r η N hη hsupport hξ), ?_⟩
    · intro x hx hxN
      exact intervalMajorant_ge_one K r η N hr hη hnonneg hzero hwindow hx hxN
    · exact intervalMajorant_integral_bound K r η N hr hη hN hnonneg

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace Erdos12Proof

noncomputable def schwartzModulate (f : 𝓢(ℝ, ℂ)) (a : ℝ) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ ((𝓕 f).compSubConstCLM ℂ a)

theorem schwartzModulate_fourier (f : 𝓢(ℝ, ℂ)) (a ξ : ℝ) :
    𝓕 (schwartzModulate f a) ξ = 𝓕 f (ξ - a) := by
  simp [schwartzModulate]

theorem schwartzModulate_apply (f : 𝓢(ℝ, ℂ)) (a x : ℝ) :
    schwartzModulate f a x = Real.fourierChar (a * x) • f x := by
  rw [schwartzModulate, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  change 𝓕 (fun y => 𝓕 f (y - a)) (-x) = _
  rw [fourier_translate]
  have hdouble : 𝓕 (fun y => 𝓕 f y) (-x) = f x := by
    rw [← SchwartzMap.fourier_coe, fourier_twice_schwartz, neg_neg]
  rw [hdouble]
  congr 2
  ring

theorem schwartz_twisted_poisson (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (∑' n : ℤ, (Real.fourierChar (a * n) : ℂ) * f n) =
      ∑' m : ℤ, 𝓕 f (m - a) := by
  have h := (schwartzModulate f a).tsum_eq_tsum_fourier 0
  simpa [schwartzModulate_apply, Circle.smul_def, schwartzModulate_fourier] using h

theorem norm_eq_re_of_real_nonneg (z : ℂ) (hz : z.im = 0) (hpos : 0 ≤ z.re) :
    ‖z‖ = z.re := by
  have hreal : z = (z.re : ℂ) := Complex.ext rfl hz
  exact (congrArg norm hreal).trans (Complex.norm_of_nonneg hpos)

theorem nonnegative_schwartz_fourier_bound (f : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, (f x).im = 0) (hpos : ∀ x, 0 ≤ (f x).re) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ ∫ x, (f x).re := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  calc
    _ ≤ ∫ x, ‖Real.fourierChar (-inner ℝ x ξ) • f x‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ x, (f x).re := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Circle.norm_smul, norm_eq_re_of_real_nonneg (f x) (hreal x) (hpos x)]

theorem integer_away_from_round (a : ℝ) {m : ℤ} (hm : m ≠ round a) :
    (1 / 2 : ℝ) ≤ |m - a| := by
  by_contra h
  have habs := abs_lt.mp (lt_of_not_ge h)
  apply hm
  symm
  apply round_eq_iff.mpr
  exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

theorem bandlimited_poisson_single (f : 𝓢(ℝ, ℂ)) (a η : ℝ) (hη : η < 1 / 2)
    (hsupport : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0) :
    (∑' n : ℤ, (Real.fourierChar (a * n) : ℂ) * f n) =
      𝓕 f ((round a : ℤ) - a) := by
  rw [schwartz_twisted_poisson]
  apply tsum_eq_single (round a)
  intro m hm
  exact hsupport _ (hη.trans_le (integer_away_from_round a hm))

theorem bandlimited_poisson_bound (f : 𝓢(ℝ, ℂ)) (a η : ℝ) (hη : η < 1 / 2)
    (hsupport : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0)
    (hreal : ∀ x, (f x).im = 0) (hpos : ∀ x, 0 ≤ (f x).re) :
    ‖∑' n : ℤ, (Real.fourierChar (a * n) : ℂ) * f n‖ ≤ ∫ x, (f x).re := by
  rw [bandlimited_poisson_single f a η hη hsupport]
  exact nonnegative_schwartz_fourier_bound f hreal hpos _

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace Erdos12Proof

theorem unitExp_eq_fourierChar (t : ℝ) : unitExp t = (Real.fourierChar t : ℂ) := by
  unfold unitExp
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

theorem schwartz_summable_int (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ => f n) := by
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

theorem schwartz_twist_summable (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    Summable (fun n : ℤ => unitExp (a * n) * f n) := by
  have h := schwartz_summable_int (schwartzModulate f a)
  simpa only [schwartzModulate_apply, unitExp_eq_fourierChar, Circle.smul_def,
    smul_eq_mul] using h

noncomputable def integerFourierSum (f : 𝓢(ℝ, ℂ)) (a : ℝ) : ℂ :=
  ∑' n : ℤ, unitExp (a * n) * f n

theorem integerFourierSum_poisson (f : 𝓢(ℝ, ℂ)) (a η : ℝ) (hη : η < 1 / 2)
    (hsupport : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0) :
    integerFourierSum f a = 𝓕 f ((round a : ℤ) - a) := by
  simpa only [integerFourierSum, unitExp_eq_fourierChar] using
    bandlimited_poisson_single f a η hη hsupport

theorem integerFourierSum_bound (f : 𝓢(ℝ, ℂ)) (a η : ℝ) (hη : η < 1 / 2)
    (hsupport : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0)
    (hreal : ∀ x, (f x).im = 0) (hpos : ∀ x, 0 ≤ (f x).re) :
    ‖integerFourierSum f a‖ ≤ ∫ x, (f x).re := by
  simpa only [integerFourierSum, unitExp_eq_fourierChar] using
    bandlimited_poisson_bound f a η hη hsupport hreal hpos

theorem integerFourierSum_zero (f : 𝓢(ℝ, ℂ)) (η : ℝ) (hη : η < 1 / 2)
    (hsupport : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0) :
    integerFourierSum f 0 = ∫ x, f x := by
  rw [integerFourierSum_poisson f 0 η hη hsupport]
  simpa only [round_zero, Int.cast_zero, sub_zero] using schwartz_fourier_zero f

theorem integerFourierSum_vanish (f : 𝓢(ℝ, ℂ)) (a η : ℝ) (hη : η < 1 / 2)
    (hsupport : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0) (ha : η < ‖(a : UnitAddCircle)‖) :
    integerFourierSum f a = 0 := by
  rw [integerFourierSum_poisson f a η hη hsupport]
  apply hsupport
  rw [UnitAddCircle.norm_eq, abs_sub_comm] at ha
  exact ha

theorem integerFourierSum_finite_expansion {κ : Type*} (S : Finset κ)
    (c : κ → ℂ) (r : κ → ℝ) (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (∑' n : ℤ, (∑ k ∈ S, c k * unitExp (n * r k)) * unitExp (a * n) * f n) =
      ∑ k ∈ S, c k * integerFourierSum f (a + r k) := by
  have hpoint (n : ℤ) :
      (∑ k ∈ S, c k * unitExp (n * r k)) * unitExp (a * n) * f n =
        ∑ k ∈ S, c k * (unitExp ((a + r k) * n) * f n) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [add_mul, unitExp_add, mul_comm (r k) (n : ℝ)]
    ring
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum (fun k _ => (schwartz_twist_summable f (a + r k)).mul_left (c k))]
  simp only [tsum_mul_left, integerFourierSum]

end Erdos12Proof
end

section

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

noncomputable section

theorem fract_nonneg (x : ℝ) : 0 ≤ Int.fract x :=
  Int.fract_nonneg x

theorem fract_lt_one (x : ℝ) : Int.fract x < 1 :=
  Int.fract_lt_one x

noncomputable def distToInt (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  dsimp [distToInt]
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · have h' : 1 - Int.fract x ≤ 1 / 2 := by linarith
    exact le_trans (min_le_right _ _) h'

noncomputable def charReal (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (x : ℂ)) * Complex.I)

private lemma norm_charReal (x : ℝ) : ‖charReal x‖ = 1 := by
  dsimp [charReal]
  simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

theorem charReal_nat_mul (n : ℕ) (x : ℝ) : charReal (n * x) = (charReal x) ^ n := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((n * x : ℝ) : ℂ)) * Complex.I =
      n • ((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [nsmul_eq_mul]
        norm_num [Complex.ofReal_mul]
        ring]
  rw [Complex.exp_nsmul]

theorem charReal_add (a b : ℝ) : charReal (a + b) = charReal a * charReal b := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((a + b : ℝ) : ℂ)) * Complex.I =
      (2 * Real.pi * (a : ℂ)) * Complex.I + (2 * Real.pi * (b : ℂ)) * Complex.I by
        rw [Complex.ofReal_add]
        ring]
  rw [Complex.exp_add]

theorem mul_charReal_arg (c : ℂ) :
    (2 * Real.pi * c) * Complex.I = c * (2 * Real.pi * Complex.I) := by
  ring

theorem charReal_eq_charReal_fract (x : ℝ) : charReal x = charReal (Int.fract x) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  conv_lhs => rw [hx]
  rw [charReal_add]
  have he : charReal ((⌊x⌋ : ℝ)) = 1 := by
    dsimp [charReal]
    rw [show (2 * Real.pi * (⌊x⌋ : ℂ)) * Complex.I =
        (⌊x⌋ : ℂ) * (2 * Real.pi * Complex.I) by
          exact mul_charReal_arg (⌊x⌋ : ℂ)]
    rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [he, mul_one]

theorem geomSum_exp_eq_geomSeries (N : ℕ) {x : ℝ} (hz : charReal x ≠ 1) :
    (∑ n ∈ Finset.range N, charReal (n * x)) = (charReal (N * x) - 1) / (charReal x - 1) := by
  rw [Finset.sum_congr rfl (fun n hn => charReal_nat_mul n x)]
  rw [charReal_nat_mul N x]
  exact geom_sum_eq hz N

theorem geomSum_exp_bound_trivial (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ N := by
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ ∑ n ∈ Finset.range N, ‖charReal (n * x)‖ :=
      norm_sum_le _ _
    _ = N := by simp only [norm_charReal, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

theorem abs_charReal_sub_one (x : ℝ) :
    ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : charReal x = (Complex.exp (Real.pi * (x : ℂ) * Complex.I)) ^ 2 := by
    dsimp [charReal]
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have h2 : (1 : ℂ) = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    simp
  have hsq : charReal x - 1 = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
        Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))) := by
    rw [h1, h2]
    ring
  have hsub : Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) =
      2 * Complex.I * Complex.sin (Real.pi * (x : ℂ)) := by
    rw [Complex.exp_mul_I]
    rw [show -(Real.pi * (x : ℂ) * Complex.I) = -(Real.pi * (x : ℂ)) * Complex.I by ring]
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  calc
    ‖charReal x - 1‖ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
        (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
          Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)))‖ := by rw [hsq]
    _ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I)‖ *
          ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
            Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))‖ := by rw [norm_mul]
    _ = 1 * ‖2 * Complex.I * Complex.sin (Real.pi * (x : ℂ))‖ := by
          rw [hsub]
          congr 1
          simpa using Complex.norm_exp_ofReal_mul_I (Real.pi * x)
    _ = 2 * |Real.sin (Real.pi * x)| := by
          have hsin : Complex.sin (Real.pi * (x : ℂ)) = (Real.sin (Real.pi * x) : ℂ) := by
            have harg : Real.pi * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul]
            rw [harg, ← Complex.ofReal_sin]
          rw [norm_mul, norm_mul, Complex.norm_I, hsin, Complex.norm_real]
          norm_num

theorem abs_sin_pi_mul_ge_two_min (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ |Real.sin (Real.pi * t)| := by

  have hsmall (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
      2 * u ≤ Real.sin (Real.pi * u) := by
    have hangle0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
    have hangle1 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin hangle0 hangle1
    field_simp [Real.pi_ne_zero] at hsin ⊢
    exact hsin
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith : t ≤ 1 - t)]
    exact (hsmall t ht0 ht).trans (le_abs_self _)
  · rw [min_eq_right (by linarith : 1 - t ≤ t)]
    have hreflect : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [show Real.pi * t = Real.pi - Real.pi * (1 - t) by ring, Real.sin_pi_sub]
    rw [hreflect]
    exact (hsmall (1 - t) (sub_nonneg.mpr ht1) (by linarith)).trans (le_abs_self _)

theorem charReal_ne_one_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    charReal x ≠ 1 := by
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hpos : 0 < ‖charReal x - 1‖ := by
    rw [charReal_eq_charReal_fract, abs_charReal_sub_one]
    have ht0 : 0 < Int.fract x := lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx')
    have hs : 0 < Real.sin (Real.pi * Int.fract x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
        (by nlinarith [fract_lt_one x, Real.pi_pos])
    have hsinabs : 0 < |Real.sin (Real.pi * Int.fract x)| := abs_pos.mpr (ne_of_gt hs)
    nlinarith [hsinabs]
  intro h
  have hzero : ‖charReal x - 1‖ = 0 := by simp [h]
  exact (ne_of_gt hpos) hzero

theorem geomSum_exp_bound_far (N : ℕ) {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ 1 / (2 * distToInt x) := by
  have hz : charReal x ≠ 1 := charReal_ne_one_of_not_int hx
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hd : 0 < 2 * distToInt x := by
    have hd0 : 0 < distToInt x := by
      dsimp [distToInt]
      exact lt_min (lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx'))
        (by linarith [fract_lt_one x])
    nlinarith
  have hsin : 2 * distToInt x ≤ |Real.sin (Real.pi * Int.fract x)| := by
    dsimp [distToInt]
    exact abs_sin_pi_mul_ge_two_min (Int.fract x) (fract_nonneg x) (le_of_lt (fract_lt_one x))
  have hs : 0 < |Real.sin (Real.pi * Int.fract x)| := hd.trans_le hsin
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖
        = ‖(charReal (N * x) - 1) / (charReal x - 1)‖ := by
          rw [geomSum_exp_eq_geomSeries N hz]
    _ = ‖charReal (N * x) - 1‖ / ‖charReal x - 1‖ := by rw [norm_div]
    _ ≤ 2 / ‖charReal x - 1‖ := by
          have htop : ‖charReal (N * x) - 1‖ ≤ 2 := by
            simpa only [norm_charReal, norm_one, one_add_one_eq_two] using
              norm_sub_le (charReal (N * x)) (1 : ℂ)
          exact div_le_div_of_nonneg_right htop (norm_nonneg _)
    _ = 1 / |Real.sin (Real.pi * Int.fract x)| := by
          have hz1' : ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * Int.fract x)| := by
            rw [charReal_eq_charReal_fract x, abs_charReal_sub_one]
          rw [hz1']
          field_simp [hs]
    _ ≤ 1 / (2 * distToInt x) := by
          exact one_div_le_one_div_of_le hd hsin

theorem charReal_neg (x : ℝ) : charReal (-x) = star (charReal x) := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((-x : ℝ) : ℂ)) * Complex.I =
      -((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [Complex.ofReal_neg]
        ring]
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [Complex.conj_ofNat]
  rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem charReal_sub (a b : ℝ) : charReal (a - b) = charReal a * star (charReal b) := by
  rw [sub_eq_add_neg, charReal_add, charReal_neg]

noncomputable def charRealSubIcc (M : ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * x)

lemma charRealSubIcc_succ (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M (N + 1) x =
      charRealSubIcc M N x + charReal (((M + N + 1 : ℤ) : ℝ) * x) := by
  dsimp [charRealSubIcc]
  have hIcc : Finset.Icc (M + 1) (M + (N + 1) : ℤ) =
      insert (M + N + 1) (Finset.Icc (M + 1) (M + N)) := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem : M + N + 1 ∉ Finset.Icc (M + 1) (M + N) := by
    rw [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hmem]
  simp [add_comm]

theorem charRealSubIcc_eq_shift (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M N x =
      charReal (((M + 1 : ℤ) : ℝ) * x) * ∑ k ∈ Finset.range N, charReal ((k : ℝ) * x) := by
  induction N with
  | zero =>
      dsimp [charRealSubIcc]
      simp
  | succ N ih =>
      rw [charRealSubIcc_succ, ih]
      rw [Finset.sum_range_succ]
      have htop : charReal (((M + N + 1 : ℤ) : ℝ) * x) =
          charReal (((M + 1 : ℤ) : ℝ) * x) * charReal ((N : ℝ) * x) := by
        have hz : (((M + N + 1 : ℤ) : ℝ) * x) =
            (((M + 1 : ℤ) : ℝ) * x) + ((N : ℝ) * x) := by
          have hzℤ : (M + N + 1 : ℤ) = (M + 1) + (N : ℤ) := by omega
          rw [hzℤ]
          push_cast
          ring
        rw [hz, charReal_add]
      rw [htop]
      ring

theorem geomSum_exp_bound_Icc_trivial (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N := by
  rw [charRealSubIcc_eq_shift, norm_mul, norm_charReal, one_mul]
  exact geomSum_exp_bound_trivial N x

theorem geomSum_exp_bound_Icc_far (M : ℤ) (N : ℕ) {x : ℝ}
    (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x) := by
  rw [charRealSubIcc_eq_shift, norm_mul, norm_charReal, one_mul]
  exact geomSum_exp_bound_far N hx

theorem geomSum_exp_bound_Icc (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N ∧
      ((¬ ∃ k : ℤ, (k : ℝ) = x) →
        ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x)) := by
  constructor
  · exact geomSum_exp_bound_Icc_trivial M N x
  · intro hx
    exact geomSum_exp_bound_Icc_far M N hx

end

end AnalyticNumberTheory.LargeSieve
end

section

namespace Erdos12Proof

theorem unitExp_norm (t : ℝ) : ‖unitExp t‖ = 1 := by
  simp [unitExp_eq_fourierChar]

theorem unitExp_eq_charReal (t : ℝ) : unitExp t = AnalyticNumberTheory.LargeSieve.charReal t := by
  unfold unitExp AnalyticNumberTheory.LargeSieve.charReal
  congr 1
  ring

theorem unitExp_sub_one_bound (t : ℝ) : ‖unitExp t - 1‖ ≤ 2 * Real.pi * |t| := by
  have hexp : unitExp t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold unitExp
    push_cast
    congr 1
    ring
  rw [hexp]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using h

theorem unitExp_difference_bound (s t : ℝ) : ‖unitExp s - unitExp t‖ ≤ 2 * Real.pi * |s - t| := by
  have hfactor : unitExp s - unitExp t = unitExp t * (unitExp (s - t) - 1) := by
    have hs : s = t + (s - t) := by ring
    conv_lhs => rw [hs, unitExp_add]
    ring
  rw [hfactor, norm_mul, unitExp_norm, one_mul]
  exact unitExp_sub_one_bound _

theorem distToInt_eq_circle_norm (t : ℝ) :
    AnalyticNumberTheory.LargeSieve.distToInt t = ‖(t : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min]
  rfl

noncomputable def exponentialSumInterval (a : ℤ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (a + 1) (a + N), unitExp ((n : ℝ) * t)

theorem exponentialSumInterval_trivial (a : ℤ) (N : ℕ) (t : ℝ) :
    ‖exponentialSumInterval a N t‖ ≤ N := by
  simpa only [exponentialSumInterval, AnalyticNumberTheory.LargeSieve.charRealSubIcc,
    ← unitExp_eq_charReal] using AnalyticNumberTheory.LargeSieve.geomSum_exp_bound_Icc_trivial a N t

theorem exponentialSumInterval_far (a : ℤ) (N : ℕ) (t : ℝ) (ht : 0 < ‖(t : UnitAddCircle)‖) :
    ‖exponentialSumInterval a N t‖ ≤ 1 / (2 * ‖(t : UnitAddCircle)‖) := by
  have hnot : ¬∃ n : ℤ, (n : ℝ) = t := by
    rintro ⟨n, hn⟩
    have hdist : 0 < AnalyticNumberTheory.LargeSieve.distToInt t := by
      simpa only [distToInt_eq_circle_norm] using ht
    rw [← hn] at hdist
    simp [AnalyticNumberTheory.LargeSieve.distToInt] at hdist
  simpa only [exponentialSumInterval, AnalyticNumberTheory.LargeSieve.charRealSubIcc,
    ← unitExp_eq_charReal, distToInt_eq_circle_norm] using
      AnalyticNumberTheory.LargeSieve.geomSum_exp_bound_Icc_far a N hnot

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem circle_norm_nat_fraction {a d : ℕ} (hd : 0 < d) (hnot : ¬d ∣ a) :
    1 / (d : ℝ) ≤ ‖(((a : ℝ) / d : ℝ) : UnitAddCircle)‖ := by
  have hmod : 0 < a % d := Nat.pos_of_ne_zero (fun h => hnot (Nat.dvd_of_mod_eq_zero h))
  have hmodlt := Nat.mod_lt a hd
  have hmin : 1 ≤ min (a % d) (d - a % d) := by omega
  have hnorm := AddCircle.norm_div_natCast (p := 1) (m := a) (n := d)
  simp only [mul_one, one_mul] at hnorm
  rw [hnorm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  exact_mod_cast hmin

theorem circle_norm_perturbation (x y : ℝ) :
    ‖(x : UnitAddCircle)‖ ≤ ‖((x + y : ℝ) : UnitAddCircle)‖ + |y| := by
  have hy : ‖(y : UnitAddCircle)‖ ≤ |y| := by
    have h : ‖(y : UnitAddCircle)‖ ≤ ‖y‖ := QuotientAddGroup.norm_mk_le_norm
    simpa only [Real.norm_eq_abs] using h
  calc
    _ = ‖((x + y : ℝ) : UnitAddCircle) - (y : UnitAddCircle)‖ := by
      rw [← AddCircle.coe_sub]
      congr 1
      ring
    _ ≤ ‖((x + y : ℝ) : UnitAddCircle)‖ + ‖(y : UnitAddCircle)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add_right hy _

theorem coprime_rational_orbit_spacing {r d h : ℕ} (hd : 0 < d) (hrd : r.Coprime d)
    (hh : 0 < h) (hhd : h < d) {β : ℝ} (hβ : |β| ≤ 1 / (2 * (d : ℝ) ^ 2)) :
    1 / (2 * (d : ℝ)) ≤ ‖(((h : ℝ) * ((r : ℝ) / d + β) : ℝ) : UnitAddCircle)‖ := by
  have hnot : ¬d ∣ h * r := by
    intro hdiv
    have hdh := hrd.symm.dvd_of_dvd_mul_right hdiv
    exact (Nat.not_dvd_of_pos_of_lt hh hhd) hdh
  have hbase := circle_norm_nat_fraction hd hnot
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have herror : |(h : ℝ) * β| ≤ 1 / (2 * (d : ℝ)) := by
    calc
      _ = (h : ℝ) * |β| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
      _ ≤ (d : ℝ) * (1 / (2 * (d : ℝ) ^ 2)) :=
        mul_le_mul (by exact_mod_cast hhd.le) hβ (abs_nonneg _) hdR.le
      _ = _ := by field_simp
  have htri := circle_norm_perturbation ((h * r : ℕ) / (d : ℝ)) ((h : ℝ) * β)
  have hphase : (h * r : ℕ) / (d : ℝ) + (h : ℝ) * β = (h : ℝ) * ((r : ℝ) / d + β) := by
    push_cast
    ring
  rw [hphase] at htri
  have hhalf : (1 / (d : ℝ)) = 2 * (1 / (2 * (d : ℝ))) := by ring
  rw [hhalf] at hbase
  linarith

end Erdos12Proof
end

section

open scoped ComplexConjugate

namespace Erdos12Proof

theorem unitExp_conj (t : ℝ) : conj (unitExp t) = unitExp (-t) := by
  unfold unitExp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

noncomputable def trigPolynomial {κ : Type*} (S : Finset κ)
    (c : κ → ℂ) (a : κ → ℝ) (x : ℝ) : ℂ :=
  ∑ i ∈ S, c i * unitExp (a i * x)

theorem trigPolynomial_norm_sq {κ : Type*} (S : Finset κ)
    (c : κ → ℂ) (a : κ → ℝ) (x : ℝ) :
    ((‖trigPolynomial S c a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, c i * conj (c j) * unitExp ((a i - a j) * x) := by
  have hnorm := Complex.mul_conj (trigPolynomial S c a x)
  rw [Complex.normSq_eq_norm_sq] at hnorm
  rw [← hnorm]
  unfold trigPolynomial
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [unitExp_conj, sub_mul, sub_eq_add_neg, unitExp_add]
  ring

end Erdos12Proof
end

section

open scoped SchwartzMap ComplexConjugate

namespace Erdos12Proof

noncomputable def schwartzTrigProduct {κ : Type*} (S : Finset κ)
    (c : κ → ℂ) (a : κ → ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ∑ i ∈ S, c i • schwartzModulate f (a i)

theorem schwartzTrigProduct_apply {κ : Type*} (S : Finset κ)
    (c : κ → ℂ) (a : κ → ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzTrigProduct S c a f x = trigPolynomial S c a x * f x := by
  simp only [schwartzTrigProduct, sum_apply, smul_apply, schwartzModulate_apply,
    Circle.smul_def, smul_eq_mul, ← unitExp_eq_fourierChar, trigPolynomial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem schwartz_sum_integer {κ : Type*} (S : Finset κ) (g : κ → 𝓢(ℝ, ℂ)) :
    (∑' n : ℤ, (∑ i ∈ S, g i) n) = ∑ i ∈ S, ∑' n : ℤ, g i n := by
  simp only [sum_apply]
  exact Summable.tsum_finsetSum (fun i _ => schwartz_summable_int (g i))

theorem schwartz_smul_modulate_integer (f : 𝓢(ℝ, ℂ)) (c : ℂ) (a : ℝ) :
    (∑' n : ℤ, (c • schwartzModulate f a) n) = c * integerFourierSum f a := by
  simp only [smul_apply, schwartzModulate_apply, Circle.smul_def, smul_eq_mul,
    ← unitExp_eq_fourierChar, tsum_mul_left, integerFourierSum]

noncomputable def schwartzSquareProduct {κ : Type*} (S : Finset κ)
    (c : κ → ℂ) (a : κ → ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ∑ i ∈ S, ∑ j ∈ S, (c i * conj (c j)) • schwartzModulate f (a i - a j)

theorem schwartzSquareProduct_apply {κ : Type*} (S : Finset κ)
    (c : κ → ℂ) (a : κ → ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzSquareProduct S c a f x = ((‖trigPolynomial S c a x‖ ^ 2 : ℝ) : ℂ) * f x := by
  simp only [schwartzSquareProduct, sum_apply, smul_apply, schwartzModulate_apply,
    Circle.smul_def, smul_eq_mul, ← unitExp_eq_fourierChar,
    trigPolynomial_norm_sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem schwartzSquareProduct_integer_sum {κ : Type*} (S : Finset κ)
    (c : κ → ℂ) (a : κ → ℝ) (f : 𝓢(ℝ, ℂ)) :
    (∑' n : ℤ, schwartzSquareProduct S c a f n) =
      ∑ i ∈ S, ∑ j ∈ S, c i * conj (c j) * integerFourierSum f (a i - a j) := by
  unfold schwartzSquareProduct
  rw [schwartz_sum_integer]
  apply Finset.sum_congr rfl
  intro i _
  rw [schwartz_sum_integer]
  simp only [schwartz_smul_modulate_integer]

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace Erdos12Proof

theorem norm_sum_le_of_unique_nonzero {κ : Type*} [DecidableEq κ]
    (S : Finset κ) (g : κ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i ∈ S, ‖g i‖ ≤ B)
    (hunique : ∀ i ∈ S, ∀ j ∈ S, g i ≠ 0 → g j ≠ 0 → i = j) :
    ‖∑ i ∈ S, g i‖ ≤ B := by
  classical
  by_cases hex : ∃ i ∈ S, g i ≠ 0
  · obtain ⟨i, hi, hgi⟩ := hex
    have hsum : ∑ j ∈ S, g j = g i := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        by_contra hgj
        exact hji (hunique j hj i hi hgj hgi)
      · intro hnot
        exact (hnot hi).elim
    rw [hsum]
    exact hbound i hi
  · have hsum : ∑ i ∈ S, g i = 0 := Finset.sum_eq_zero (by
      intro i hi
      by_contra hgi
      exact hex ⟨i, hi, hgi⟩)
    rw [hsum, norm_zero]
    exact hB

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

noncomputable def selbergSpectrum (z : ℝ) : Finset (ComplexSieveCube m) :=
  Finset.univ.filter (fun k => (spectralDenominator m k : ℝ) < z ^ 2)

noncomputable def weightedSelbergSum (z : ℝ) (f : 𝓢(ℝ, ℂ)) (a : ℝ) : ℂ :=
  ∑' n : ℤ, (integerSieveMajorant m z n : ℂ) * unitExp (a * n) * f n

theorem weightedSelbergSum_expansion (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 0 < z)
    (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    weightedSelbergSum m z f a =
      ∑ k ∈ selbergSpectrum m z, (integerSieveCoefficient m z k : ℂ) *
        integerFourierSum f (a + sieveFrequency m k) := by
  unfold weightedSelbergSum
  simp_rw [integerSieveMajorant_expansion m hm z hz]
  exact integerFourierSum_finite_expansion (selbergSpectrum m z)
    (fun k => (integerSieveCoefficient m z k : ℂ)) (sieveFrequency m) f a

theorem selberg_twist_unique_active (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (z η : ℝ) (hz : 0 < z) (hη : η < 1 / 2) (hspacing : 2 * η < 1 / z ^ 4)
    (f : 𝓢(ℝ, ℂ)) (hband : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0) (a : ℝ)
    {k l : ComplexSieveCube m} (hk : k ∈ selbergSpectrum m z)
    (hl : l ∈ selbergSpectrum m z)
    (hkNZ : integerFourierSum f (a + sieveFrequency m k) ≠ 0)
    (hlNZ : integerFourierSum f (a + sieveFrequency m l) ≠ 0) : k = l := by
  have hnear (j : ComplexSieveCube m)
      (hjNZ : integerFourierSum f (a + sieveFrequency m j) ≠ 0) :
      dist (sieveFrequency m j : UnitAddCircle) ((-a : ℝ) : UnitAddCircle) ≤ η := by
    have hnorm : ‖((a + sieveFrequency m j : ℝ) : UnitAddCircle)‖ ≤ η := by
      by_contra h
      exact hjNZ (integerFourierSum_vanish f _ η hη hband (lt_of_not_ge h))
    rw [dist_eq_norm, ← AddCircle.coe_sub, sub_neg_eq_add, add_comm]
    exact hnorm
  apply sieveFrequency_unique_near m hm hcop hz hspacing ((-a : ℝ) : UnitAddCircle)
  · exact (Finset.mem_filter.mp hk).2
  · exact (Finset.mem_filter.mp hl).2
  · exact hnear k hkNZ
  · simpa only [dist_comm] using hnear l hlNZ

theorem weightedSelbergSum_bound (hm : ∀ i, 1 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (z η : ℝ) (hz : 0 < z) (hη : η < 1 / 2) (hspacing : 2 * η < 1 / z ^ 4)
    (f : 𝓢(ℝ, ℂ)) (hband : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0)
    (hreal : ∀ x, (f x).im = 0) (hpos : ∀ x, 0 ≤ (f x).re)
    (a B : ℝ) (hB : 0 ≤ B)
    (hcoeff : ∀ k ∈ selbergSpectrum m z,
      integerFourierSum f (a + sieveFrequency m k) ≠ 0 →
        |integerSieveCoefficient m z k| ≤ B) :
    ‖weightedSelbergSum m z f a‖ ≤ B * ∫ x, (f x).re := by
  rw [weightedSelbergSum_expansion m hm z hz]
  apply norm_sum_le_of_unique_nonzero
  · exact mul_nonneg hB (integral_nonneg hpos)
  · intro k hk
    by_cases hzero : integerFourierSum f (a + sieveFrequency m k) = 0
    · rw [hzero, mul_zero, norm_zero]
      exact mul_nonneg hB (integral_nonneg hpos)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hcoeff k hk hzero)
        (integerFourierSum_bound f _ η hη hband hreal hpos) (norm_nonneg _) hB
  · intro k hk l hl hkNZ hlNZ
    apply selberg_twist_unique_active m (fun i => lt_trans Nat.zero_lt_one (hm i))
      hcop z η hz hη hspacing f hband a hk hl
    · intro hzero
      exact hkNZ (by rw [hzero, mul_zero])
    · intro hzero
      exact hlNZ (by rw [hzero, mul_zero])

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

omit [DecidableEq ι] [∀ i, NeZero (m i)] in
theorem sieveFrequency_zero : sieveFrequency m 0 = 0 := by
  simp [sieveFrequency]

omit [DecidableEq ι] [∀ i, NeZero (m i)] in
theorem spectralDenominator_zero : spectralDenominator m 0 = 1 := by
  simp [spectralDenominator, frequencySupport]

theorem zero_mem_selbergSpectrum (z : ℝ) (hz : 1 < z) :
    0 ∈ selbergSpectrum m z := by
  simp only [selbergSpectrum, Finset.mem_filter, Finset.mem_univ, true_and,
    spectralDenominator_zero, Nat.cast_one]
  nlinarith

omit [DecidableEq ι] in
theorem spectralDenominator_contains (k : ComplexSieveCube m) (i : ι) (hi : k i ≠ 0) :
    m i ≤ spectralDenominator m k := by
  apply Nat.le_of_dvd (spectralDenominator_pos m k)
  apply Finset.dvd_prod_of_mem
  simp [frequencySupport, hi]

omit [DecidableEq ι] in
theorem nonzero_spectralDenominator_lower_bound (q : ℝ) (hm : ∀ i, q ^ 2 ≤ (m i : ℝ))
    (k : ComplexSieveCube m) (hk : k ≠ 0) : q ^ 2 ≤ (spectralDenominator m k : ℝ) := by
  have hex : ∃ i, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  obtain ⟨i, hi⟩ := hex
  exact (hm i).trans (by exact_mod_cast spectralDenominator_contains m k i hi)

theorem integerSieveCoefficient_uniform (hm : ∀ i, 25 ≤ m i) (z : ℝ) (hz : 1 < z)
    (k : ComplexSieveCube m) : |integerSieveCoefficient m z k| ≤ 1 / sieveMass m z := by
  have hm1 : ∀ i, 1 < m i := by intro i; have := hm i; omega
  have hG := sieveMass_pos hm1 hz
  have hD : (1 : ℝ) ≤ (spectralDenominator m k : ℝ) := by
    exact_mod_cast spectralDenominator_pos m k
  have hs : 1 ≤ Real.sqrt (spectralDenominator m k : ℝ) :=
    Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hD)
  apply (integerSieveCoefficient_bound m hm z hz k).trans
  exact one_div_le_one_div_of_le hG (by nlinarith)

theorem integerSieveCoefficient_nonzero_bound (hm : ∀ i, 25 ≤ m i)
    (q : ℝ) (hq : 0 < q) (hmq : ∀ i, q ^ 2 ≤ (m i : ℝ))
    (z : ℝ) (hz : 1 < z) (k : ComplexSieveCube m) (hk : k ≠ 0) :
    |integerSieveCoefficient m z k| ≤ 1 / (sieveMass m z * q) := by
  have hm1 : ∀ i, 1 < m i := by intro i; have := hm i; omega
  have hG := sieveMass_pos hm1 hz
  have hs : q ≤ Real.sqrt (spectralDenominator m k : ℝ) :=
    Real.le_sqrt_of_sq_le (nonzero_spectralDenominator_lower_bound m q hmq k hk)
  apply (integerSieveCoefficient_bound m hm z hz k).trans
  exact one_div_le_one_div_of_le (mul_pos hG hq) (mul_le_mul_of_nonneg_left hs hG.le)

theorem weightedSelbergSum_zero (hm : ∀ i, 1 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (z η : ℝ) (hz : 1 < z) (hη : η < 1 / 2) (hspacing : 2 * η < 1 / z ^ 4)
    (f : 𝓢(ℝ, ℂ)) (hband : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0) :
    weightedSelbergSum m z f 0 = (1 / (sieveMass m z : ℂ)) * ∫ x, f x := by
  rw [weightedSelbergSum_expansion m hm z (by linarith)]
  have hsum : (∑ k ∈ selbergSpectrum m z, (integerSieveCoefficient m z k : ℂ) *
        integerFourierSum f (0 + sieveFrequency m k)) =
      (integerSieveCoefficient m z 0 : ℂ) * integerFourierSum f 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [sieveFrequency_zero, zero_add]
    · intro k hk hk0
      have hsep := sieveFrequency_circle_separated m
        (fun i => lt_trans Nat.zero_lt_one (hm i)) hcop (by linarith : 0 < z) hk0
        (Finset.mem_filter.mp hk).2
        (Finset.mem_filter.mp (zero_mem_selbergSpectrum m z hz)).2
      rw [sieveFrequency_zero, AddCircle.coe_zero, dist_zero_right] at hsep
      have hgap : η < 1 / z ^ 4 := by
        have : 0 < 1 / z ^ 4 := by positivity
        linarith
      rw [zero_add, integerFourierSum_vanish f _ η hη hband (hgap.trans_le hsep), mul_zero]
    · intro hnot
      exact (hnot (zero_mem_selbergSpectrum m z hz)).elim
  rw [hsum, integerSieveCoefficient_zero m hm z hz, integerFourierSum_zero f η hη hband]
  push_cast
  rfl

theorem weightedSelbergSum_off_diagonal (hm : ∀ i, 25 ≤ m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 0 < q) (hmq : ∀ i, q ^ 2 ≤ (m i : ℝ))
    (z η : ℝ) (hz : 1 < z) (hη : η < 1 / 2) (hspacing : 2 * η < 1 / z ^ 4)
    (f : 𝓢(ℝ, ℂ)) (hband : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0)
    (hreal : ∀ x, (f x).im = 0) (hpos : ∀ x, 0 ≤ (f x).re)
    (a : ℝ) (ha : η < ‖(a : UnitAddCircle)‖) :
    ‖weightedSelbergSum m z f a‖ ≤ (∫ x, (f x).re) / (sieveMass m z * q) := by
  have hm1 : ∀ i, 1 < m i := by intro i; have := hm i; omega
  have hG := sieveMass_pos hm1 hz
  have hbound := weightedSelbergSum_bound m hm1 hcop z η (by linarith)
    hη hspacing f hband hreal hpos a (1 / (sieveMass m z * q))
      (by positivity) (by
        intro k _ hactive
        have hk : k ≠ 0 := by
          intro hk
          subst k
          rw [sieveFrequency_zero, add_zero] at hactive
          exact hactive (integerFourierSum_vanish f a η hη hband ha)
        exact integerSieveCoefficient_nonzero_bound m hm q hq hmq z hz k hk)
  simpa only [one_div_mul_eq_div] using hbound

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap ComplexConjugate

namespace Erdos12Proof

theorem integral_eq_ofReal_re (f : 𝓢(ℝ, ℂ)) (hreal : ∀ x, (f x).im = 0) :
    (∫ x, f x) = ((∫ x, (f x).re : ℝ) : ℂ) := by
  have hpoint : (f : ℝ → ℂ) = fun x => ((f x).re : ℂ) := by
    funext x
    exact Complex.ext rfl (hreal x)
  conv_lhs => rw [hpoint]
  exact integral_complex_ofReal

theorem finite_gram_bound {κ : Type*} [DecidableEq κ] (S : Finset κ)
    (c : κ → ℂ) (a : κ → ℝ) (K : ℝ → ℂ) (M B : ℝ) (hB : 0 ≤ B)
    (hdiag : K 0 = (M : ℂ))
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖K (a i - a j)‖ ≤ B) :
    (∑ i ∈ S, ∑ j ∈ S, c i * conj (c j) * K (a i - a j)).re ≤
      M * (∑ i ∈ S, ‖c i‖ ^ 2) + B * (∑ i ∈ S, ‖c i‖) ^ 2 := by
  have hpoint (i : κ) (hi : i ∈ S) (j : κ) (hj : j ∈ S) :
      (c i * conj (c j) * K (a i - a j)).re ≤
        (if i = j then M * ‖c i‖ ^ 2 else 0) + B * ‖c i‖ * ‖c j‖ := by
    by_cases hij : i = j
    · subst j
      rw [sub_self, hdiag, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, ite_true]
      nlinarith [mul_nonneg hB (sq_nonneg ‖c i‖)]
    · calc
        _ ≤ ‖c i * conj (c j) * K (a i - a j)‖ := Complex.re_le_norm _
        _ = ‖c i‖ * ‖c j‖ * ‖K (a i - a j)‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
        _ ≤ ‖c i‖ * ‖c j‖ * B :=
          mul_le_mul_of_nonneg_left (hoff i hi j hj hij) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by rw [ite_eq_right hij]; ring
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (c i * conj (c j) * K (a i - a j)).re := by simp
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((if i = j then M * ‖c i‖ ^ 2 else 0) + B * ‖c i‖ * ‖c j‖) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpoint i hi j hj
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      have hdiagSum : (∑ i ∈ S, ∑ j ∈ S, if i = j then M * ‖c i‖ ^ 2 else 0) =
          M * ∑ i ∈ S, ‖c i‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      rw [hdiagSum]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

theorem weightedSelbergSum_zero_real (hm : ∀ i, 1 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (z η : ℝ) (hz : 1 < z) (hη : η < 1 / 2) (hspacing : 2 * η < 1 / z ^ 4)
    (f : 𝓢(ℝ, ℂ)) (hband : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0)
    (hreal : ∀ x, (f x).im = 0) :
    weightedSelbergSum m z f 0 = ((∫ x, (f x).re) / sieveMass m z : ℝ) := by
  rw [weightedSelbergSum_zero m hm hcop z η hz hη hspacing f hband,
    integral_eq_ofReal_re f hreal]
  push_cast
  ring

theorem selberg_dual_gram_bound {κ : Type*} [DecidableEq κ] (S : Finset κ)
    (c : κ → ℂ) (a : κ → ℝ) (hm : ∀ i, 25 ≤ m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 0 < q) (hmq : ∀ i, q ^ 2 ≤ (m i : ℝ))
    (z η : ℝ) (hz : 1 < z) (hη : η < 1 / 2) (hspacing : 2 * η < 1 / z ^ 4)
    (f : 𝓢(ℝ, ℂ)) (hband : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0)
    (hreal : ∀ x, (f x).im = 0) (hpos : ∀ x, 0 ≤ (f x).re)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      η < dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ i ∈ S, ∑ j ∈ S,
      c i * conj (c j) * weightedSelbergSum m z f (a i - a j)).re ≤
        ((∫ x, (f x).re) / sieveMass m z) *
          ((∑ i ∈ S, ‖c i‖ ^ 2) + (∑ i ∈ S, ‖c i‖) ^ 2 / q) := by
  have hm1 : ∀ i, 1 < m i := by intro i; have := hm i; omega
  have hG := sieveMass_pos hm1 hz
  have hI : 0 ≤ ∫ x, (f x).re := integral_nonneg hpos
  have hoff (i : κ) (hi : i ∈ S) (j : κ) (hj : j ∈ S) (hij : i ≠ j) :
      ‖weightedSelbergSum m z f (a i - a j)‖ ≤
        (∫ x, (f x).re) / (sieveMass m z * q) := by
    apply weightedSelbergSum_off_diagonal m hm hcop q hq hmq z η hz hη hspacing
      f hband hreal hpos
    have h := hsep i hi j hj hij
    simpa only [dist_eq_norm, ← AddCircle.coe_sub] using h
  have h := finite_gram_bound S c a (weightedSelbergSum m z f)
    ((∫ x, (f x).re) / sieveMass m z)
    ((∫ x, (f x).re) / (sieveMass m z * q)) (by positivity)
    (weightedSelbergSum_zero_real m hm1 hcop z η hz hη hspacing f hband hreal) hoff
  convert h using 1
  ring

end Erdos12Proof
end

section

open MeasureTheory
open scoped SchwartzMap ComplexConjugate

namespace Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
variable [∀ i, NeZero (m i)]

noncomputable def selbergSchwartzWeight (z : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  schwartzTrigProduct (selbergSpectrum m z)
    (fun k => (integerSieveCoefficient m z k : ℂ)) (sieveFrequency m) f

set_option maxHeartbeats 1600000 in
theorem selbergSchwartzWeight_integer (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 0 < z)
    (f : 𝓢(ℝ, ℂ)) (n : ℤ) :
    selbergSchwartzWeight m z f n = (integerSieveMajorant m z n : ℂ) * f n := by
  rw [selbergSchwartzWeight, schwartzTrigProduct_apply,
    integerSieveMajorant_expansion m hm z hz]
  unfold trigPolynomial
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (sieveFrequency m k) (n : ℝ)]

theorem selbergSchwartzWeight_fourierSum (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 0 < z)
    (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    integerFourierSum (selbergSchwartzWeight m z f) a = weightedSelbergSum m z f a := by
  unfold integerFourierSum weightedSelbergSum
  apply tsum_congr
  intro n
  rw [selbergSchwartzWeight_integer m hm z hz]
  ring

theorem selbergSquareProduct_re {κ : Type*} (S : Finset κ) (c : κ → ℂ) (a : κ → ℝ)
    (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 0 < z) (f : 𝓢(ℝ, ℂ)) (n : ℤ) :
    (schwartzSquareProduct S c a (selbergSchwartzWeight m z f) n).re =
      integerSieveMajorant m z n * (f n).re * ‖trigPolynomial S c a n‖ ^ 2 := by
  rw [schwartzSquareProduct_apply, selbergSchwartzWeight_integer m hm z hz]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem selberg_weighted_square_summable {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (a : κ → ℝ) (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 0 < z) (f : 𝓢(ℝ, ℂ)) :
    Summable (fun n : ℤ =>
      integerSieveMajorant m z n * (f n).re * ‖trigPolynomial S c a n‖ ^ 2) := by
  have h := (Complex.hasSum_re
    (schwartz_summable_int (schwartzSquareProduct S c a (selbergSchwartzWeight m z f))).hasSum).summable
  exact h.congr (fun n => selbergSquareProduct_re m S c a hm z hz f n)

theorem selberg_weighted_square_identity {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (a : κ → ℝ) (hm : ∀ i, 1 < m i) (z : ℝ) (hz : 0 < z) (f : 𝓢(ℝ, ℂ)) :
    (∑' n : ℤ, integerSieveMajorant m z n * (f n).re * ‖trigPolynomial S c a n‖ ^ 2) =
      (∑ i ∈ S, ∑ j ∈ S,
        c i * conj (c j) * weightedSelbergSum m z f (a i - a j)).re := by
  calc
    _ = ∑' n : ℤ, (schwartzSquareProduct S c a (selbergSchwartzWeight m z f) n).re := by
      apply tsum_congr
      intro n
      exact (selbergSquareProduct_re m S c a hm z hz f n).symm
    _ = (∑' n : ℤ, schwartzSquareProduct S c a (selbergSchwartzWeight m z f) n).re :=
      (Complex.re_tsum (schwartz_summable_int _)).symm
    _ = _ := by
      rw [schwartzSquareProduct_integer_sum]
      simp only [selbergSchwartzWeight_fourierSum m hm z hz]

theorem sifted_dual_sum_le_weighted {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (a : κ → ℝ) (T : Finset ℤ) (hm : ∀ i, 1 < m i)
    (z : ℝ) (hz : 1 < z) (f : 𝓢(ℝ, ℂ)) (hpos : ∀ x, 0 ≤ (f x).re)
    (hmajorant : ∀ n ∈ T, 1 ≤ (f n).re)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0) :
    (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      ∑' n : ℤ, integerSieveMajorant m z n * (f n).re * ‖trigPolynomial S c a n‖ ^ 2 := by
  calc
    _ ≤ ∑ n ∈ T, integerSieveMajorant m z n * (f n).re *
        ‖trigPolynomial S c a n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [integerSieveMajorant_eq_one m hm z hz n (hsifted n hn), one_mul]
      have h := mul_le_mul_of_nonneg_right (hmajorant n hn) (sq_nonneg ‖trigPolynomial S c a n‖)
      simpa only [one_mul] using h
    _ ≤ _ := (selberg_weighted_square_summable m S c a hm z (by linarith) f).sum_le_tsum T
      (fun n _ => mul_nonneg
        (mul_nonneg (integerSieveMajorant_nonneg m z n) (hpos n)) (sq_nonneg _))

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap ComplexConjugate

namespace Erdos12Proof

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

theorem sifted_dual_bound (S : Finset κ) (c : κ → ℂ) (a : κ → ℝ) (T : Finset ℤ)
    (hm : ∀ i, 25 ≤ m i) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 0 < q) (hmq : ∀ i, q ^ 2 ≤ (m i : ℝ))
    (z η : ℝ) (hz : 1 < z) (hη : η < 1 / 2) (hspacing : 2 * η < 1 / z ^ 4)
    (f : 𝓢(ℝ, ℂ)) (hband : ∀ ξ, η < |ξ| → 𝓕 f ξ = 0)
    (hreal : ∀ x, (f x).im = 0) (hpos : ∀ x, 0 ≤ (f x).re)
    (hmajorant : ∀ n ∈ T, 1 ≤ (f n).re)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      η < dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      ((∫ x, (f x).re) / sieveMass m z) *
        ((∑ i ∈ S, ‖c i‖ ^ 2) + (∑ i ∈ S, ‖c i‖) ^ 2 / q) := by
  have hm1 : ∀ i, 1 < m i := by intro i; have := hm i; omega
  calc
    _ ≤ ∑' n : ℤ, integerSieveMajorant m z n * (f n).re *
        ‖trigPolynomial S c a n‖ ^ 2 :=
      sifted_dual_sum_le_weighted m S c a T hm1 z hz f hpos hmajorant hsifted
    _ = (∑ i ∈ S, ∑ j ∈ S,
        c i * conj (c j) * weightedSelbergSum m z f (a i - a j)).re :=
      selberg_weighted_square_identity m S c a hm1 z (by linarith) f
    _ ≤ _ := selberg_dual_gram_bound m S c a hm hcop q hq hmq z η hz hη hspacing
      f hband hreal hpos hsep

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace Erdos12Proof

noncomputable def intervalMajorantConstant : ℝ := Classical.choose exists_interval_majorant

theorem intervalMajorantConstant_pos : 0 < intervalMajorantConstant :=
  (Classical.choose_spec exists_interval_majorant).1

theorem exists_dual_bandwidth (N δ z : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ 2 * η < 1 / z ^ 4 ∧ η < δ ∧
      N + η⁻¹ ≤ 5 * (N + δ⁻¹) := by
  let η := 1 / (4 * (N + δ⁻¹))
  have hz0 : 0 < z := by linarith
  have hz4 : 1 < z ^ 4 := one_lt_pow₀ hz (by norm_num)
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos hz0 4) hN
  have hsum : 0 < N + δ⁻¹ := add_pos hN0 (inv_pos.mpr hδ)
  have hη : 0 < η := one_div_pos.mpr (mul_pos (by norm_num) hsum)
  have hidentity : η * (4 * (N + δ⁻¹)) = 1 := by
    dsimp [η]
    field_simp
  have hηN : η * z ^ 4 ≤ η * N := mul_le_mul_of_nonneg_left hN hη.le
  have hηinv : 0 < η * δ⁻¹ := mul_pos hη (inv_pos.mpr hδ)
  refine ⟨η, hη, ?_, ?_, ?_, ?_⟩
  · have : 1 < N + δ⁻¹ := by linarith [inv_pos.mpr hδ]
    dsimp [η]
    apply (div_lt_iff₀ (mul_pos (by norm_num) hsum)).mpr
    nlinarith
  · apply (lt_div_iff₀ (pow_pos hz0 4)).mpr
    nlinarith
  · have hsmall : η * δ⁻¹ < 1 := by nlinarith [mul_pos hη hN0]
    have : η / δ < 1 := by simpa only [div_eq_mul_inv] using hsmall
    exact (div_lt_one hδ).mp this
  · have hinv : η⁻¹ = 4 * (N + δ⁻¹) := by simp [η]
    rw [hinv]
    nlinarith [inv_pos.mpr hδ]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

theorem quantitative_sifted_dual_bound (S : Finset κ) (c : κ → ℂ) (a : κ → ℝ)
    (T : Finset ℤ) (hm : ∀ i, 25 ≤ m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 0 < q) (hmq : ∀ i, q ^ 2 ≤ (m i : ℝ))
    (N δ z : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      (5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass m z) *
        ((∑ i ∈ S, ‖c i‖ ^ 2) + (∑ i ∈ S, ‖c i‖) ^ 2 / q) := by
  obtain ⟨η, hη, hηhalf, hspacing, hηδ, hmass⟩ := exists_dual_bandwidth N δ z hδ hz hN
  have hN0 : 0 ≤ N := (pow_nonneg (by linarith : (0 : ℝ) ≤ z) 4).trans hN
  obtain ⟨f, hreal, hpos, hmajorant, hband, hintegral⟩ :=
    (Classical.choose_spec exists_interval_majorant).2 N η hN0 hη
  have hbase := sifted_dual_bound m S c a T hm hcop q hq hmq z η hz hηhalf hspacing
    f hband hreal hpos (fun n hn => hmajorant n (hinterval n hn).1 (hinterval n hn).2)
      hsifted (fun i hi j hj hij => hηδ.trans_le (hsep i hi j hj hij))
  have hm1 : ∀ i, 1 < m i := by intro i; have := hm i; omega
  have hG := sieveMass_pos hm1 hz
  have hI : (∫ x, (f x).re) ≤ 5 * intervalMajorantConstant * (N + δ⁻¹) := by
    calc
      _ ≤ intervalMajorantConstant * (N + η⁻¹) := hintegral
      _ ≤ intervalMajorantConstant * (5 * (N + δ⁻¹)) :=
        mul_le_mul_of_nonneg_left hmass intervalMajorantConstant_pos.le
      _ = _ := by ring
  apply hbase.trans
  apply mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hG).mpr hI)
  exact add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg ‖c i‖)
    (div_nonneg (sq_nonneg _) hq.le)

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def coefficientEnergy {κ : Type*} (S : Finset κ) (c : κ → ℂ) : ℝ :=
  ∑ i ∈ S, ‖c i‖ ^ 2

noncomputable def coefficientMass {κ : Type*} (S : Finset κ) (c : κ → ℂ) : ℝ :=
  ∑ i ∈ S, ‖c i‖

noncomputable def coefficientRatio {κ : Type*} (S : Finset κ) (c : κ → ℂ) : ℝ :=
  coefficientMass S c ^ 2 / coefficientEnergy S c

theorem coefficientEnergy_nonneg {κ : Type*} (S : Finset κ) (c : κ → ℂ) :
    0 ≤ coefficientEnergy S c := Finset.sum_nonneg (fun i _ => sq_nonneg ‖c i‖)

theorem coefficientRatio_ge_one {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (hc : 0 < coefficientEnergy S c) : 1 ≤ coefficientRatio S c := by
  unfold coefficientRatio
  apply (le_div_iff₀ hc).mpr
  simpa only [one_mul, coefficientEnergy, coefficientMass] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := S) (fun i _ => norm_nonneg (c i))

theorem coefficientRatio_identity {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (hc : 0 < coefficientEnergy S c) :
    coefficientRatio S c * coefficientEnergy S c = coefficientMass S c ^ 2 := by
  unfold coefficientRatio
  exact div_mul_cancel₀ _ hc.ne'

theorem coefficient_correction_bound {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (hc : 0 < coefficientEnergy S c) :
    coefficientEnergy S c + coefficientMass S c ^ 2 / (2 * coefficientRatio S c) ≤
      2 * coefficientEnergy S c := by
  have hR := coefficientRatio_ge_one S c hc
  have hidentity := coefficientRatio_identity S c hc
  have hq : 0 < 2 * coefficientRatio S c := by linarith
  have hterm : coefficientMass S c ^ 2 / (2 * coefficientRatio S c) ≤ coefficientEnergy S c := by
    apply (div_le_iff₀ hq).mpr
    nlinarith
  linarith

noncomputable def sieveRemovalCutoff (R : ℝ) : ℝ := max 25 ((2 * R) ^ 2)

theorem sieveRemovalCutoff_pos (R : ℝ) : 0 < sieveRemovalCutoff R := by
  unfold sieveRemovalCutoff
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 25) (le_max_left _ _)

theorem sieveRemovalCutoff_log_bound {R : ℝ} (hR : 1 ≤ R) :
    Real.log (sieveRemovalCutoff R) ≤ 5 * Real.log (2 * R) := by
  have hb : 1 ≤ 2 * R := by linarith
  have h25 : (25 : ℝ) ≤ (2 * R) ^ 5 := by
    calc
      (25 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ (2 * R) ^ 5 := by gcongr; linarith
  have h2 : (2 * R) ^ 2 ≤ (2 * R) ^ 5 := pow_le_pow_right₀ hb (by norm_num)
  have hbound : sieveRemovalCutoff R ≤ (2 * R) ^ 5 := by
    unfold sieveRemovalCutoff
    exact max_le h25 h2
  have h := Real.log_le_log (sieveRemovalCutoff_pos R) hbound
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def dualRestrictionConstant : ℝ :=
  50 * intervalMajorantConstant * primeRemovalConstant

theorem dualRestrictionConstant_pos : 0 < dualRestrictionConstant :=
  mul_pos (mul_pos (by norm_num) intervalMajorantConstant_pos) primeRemovalConstant_pos

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

omit [DecidableEq ι] [DecidableEq κ] [∀ i, NeZero (m i)] in
theorem logarithmic_sifted_dual_bound (S : Finset κ) (c : κ → ℂ) (a : κ → ℝ)
    (T : Finset ℤ) (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hc : 0 < coefficientEnergy S c)
    (N δ z : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      dualRestrictionConstant * ((N + δ⁻¹) / sieveMass m z) *
        Real.log (2 * coefficientRatio S c) * coefficientEnergy S c := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨(hprime i).ne_zero⟩
  have hC := intervalMajorantConstant_pos
  let R := coefficientRatio S c
  let x := sieveRemovalCutoff R
  let small := Finset.univ.filter (fun i => (m i : ℝ) ≤ x)
  let mBig : {i // i ∉ small} → ℕ := fun i => m i
  have hR : 1 ≤ R := coefficientRatio_ge_one S c hc
  have hx25 : 25 ≤ x := by exact le_max_left 25 ((2 * R) ^ 2)
  have hxq : (2 * R) ^ 2 ≤ x := by exact le_max_right 25 ((2 * R) ^ 2)
  have hq : 0 < 2 * R := by linarith
  have hm1 : ∀ i, 1 < m i := fun i => (hprime i).one_lt
  have hinj : Function.Injective m := by
    intro i j hij
    by_contra hne
    have hself := hcop i j hne
    rw [← hij] at hself
    have hone : m i = 1 := by simpa only [Nat.coprime_self] using hself
    have := hm1 i
    omega
  have hbig (i : {i // i ∉ small}) : x < (mBig i : ℝ) := by
    have hi := i.property
    simpa only [small, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hi
  have hbig25 : ∀ i, 25 ≤ mBig i := by
    intro i
    exact_mod_cast hx25.trans (hbig i).le
  have hbigq : ∀ i, (2 * R) ^ 2 ≤ (mBig i : ℝ) := fun i => hxq.trans (hbig i).le
  have hbigcop : ∀ i j, i ≠ j → (mBig i).Coprime (mBig j) := by
    intro i j hij
    exact hcop i j (fun hval => hij (Subtype.ext hval))
  have hbase := quantitative_sifted_dual_bound mBig S c a T hbig25 hbigcop
    (2 * R) hq hbigq N δ z hδ hz hN hinterval (fun n hn i => hsifted n hn i) hsep
  have hG := sieveMass_pos hm1 hz
  have hGbig := sieveMass_pos (m := mBig) (fun i => hm1 i) hz
  have hremove := sieveMass_small_prime_removal m hm1 small hinj.injOn
    (fun i _ => hprime i) x z (by linarith) hz
      (fun i hi => (Finset.mem_filter.mp hi).2)
  have hlog := sieveRemovalCutoff_log_bound hR
  have hcompare : sieveMass m z ≤
      (5 * primeRemovalConstant * Real.log (2 * R)) * sieveMass mBig z := by
    apply hremove.trans
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog primeRemovalConstant_pos.le) hGbig.le
    convert h using 1
    ring
  have hinverse : 1 / sieveMass mBig z ≤
      (5 * primeRemovalConstant * Real.log (2 * R)) / sieveMass m z := by
    apply (div_le_div_iff₀ hGbig hG).mpr
    simpa only [one_mul] using hcompare
  have hA : 0 ≤ N + δ⁻¹ := by
    have hN0 := (pow_nonneg (by linarith : (0 : ℝ) ≤ z) 4).trans hN
    exact add_nonneg hN0 (inv_nonneg.mpr hδ.le)
  have hfactor : 0 ≤ 5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass mBig z := by
    positivity
  have hbase2 : (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      (5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass mBig z) *
        (2 * coefficientEnergy S c) := by
    apply hbase.trans
    exact mul_le_mul_of_nonneg_left (coefficient_correction_bound S c hc) hfactor
  calc
    _ ≤ (5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass mBig z) *
        (2 * coefficientEnergy S c) := hbase2
    _ = (5 * intervalMajorantConstant * (N + δ⁻¹) * (2 * coefficientEnergy S c)) *
        (1 / sieveMass mBig z) := by ring
    _ ≤ (5 * intervalMajorantConstant * (N + δ⁻¹) * (2 * coefficientEnergy S c)) *
        ((5 * primeRemovalConstant * Real.log (2 * R)) / sieveMass m z) :=
      mul_le_mul_of_nonneg_left hinverse (by positivity)
    _ = _ := by unfold dualRestrictionConstant R; ring

end Erdos12Proof
end

section

open scoped ComplexConjugate

namespace Erdos12Proof

noncomputable def finiteFourierSum (T : Finset ℤ) (b : ℤ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ n ∈ T, b n * unitExp (ξ * n)

theorem finiteFourier_pairing {κ : Type*} (S : Finset κ) (c : κ → ℂ) (a : κ → ℝ)
    (T : Finset ℤ) (b : ℤ → ℂ) :
    (∑ i ∈ S, c i * finiteFourierSum T b (a i)) =
      ∑ n ∈ T, b n * trigPolynomial S c a n := by
  unfold finiteFourierSum trigPolynomial
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem finite_pairing_cauchy_sq (T : Finset ℤ) (b P : ℤ → ℂ) :
    ‖∑ n ∈ T, b n * P n‖ ^ 2 ≤
      (∑ n ∈ T, ‖b n‖ ^ 2) * (∑ n ∈ T, ‖P n‖ ^ 2) := by
  have hnorm := norm_sum_le T (fun n => b n * P n)
  simp only [norm_mul] at hnorm
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq T (fun n => ‖b n‖) (fun n => ‖P n‖))

noncomputable def aligningPhase (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

theorem aligningPhase_mul (z : ℂ) : aligningPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [aligningPhase, hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    calc
      _ = z * conj z / (‖z‖ : ℂ) := by unfold aligningPhase; ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = _ := by push_cast; field_simp

theorem aligningPhase_norm {z : ℂ} (hz : z ≠ 0) : ‖aligningPhase z‖ = 1 := by
  unfold aligningPhase
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

end Erdos12Proof
end
