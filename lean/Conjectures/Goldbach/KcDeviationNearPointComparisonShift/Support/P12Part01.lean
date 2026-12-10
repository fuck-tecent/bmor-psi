import Mathlib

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

def PropertyP (A : Set ℕ) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → ∀ ⦃c⦄, c ∈ A →
    a ∣ b + c → a < b → a < c → b = c

def Primitive (A : Set ℕ) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ∣ b → a = b

def Positive (A : Set ℕ) : Prop := ∀ ⦃a⦄, a ∈ A → 0 < a

abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧ PropertyP A

noncomputable def harmonic (B : Finset ℕ) : ℝ := ∑ a ∈ B, (1 / a : ℝ)

theorem PropertyP.mono {A B : Set ℕ} (hA : PropertyP A) (hBA : B ⊆ A) :
    PropertyP B := by
  intro a ha b hb c hc hdiv hab hac
  exact hA (hBA ha) (hBA hb) (hBA hc) hdiv hab hac

theorem Primitive.mono {A B : Set ℕ} (hA : Primitive A) (hBA : B ⊆ A) :
    Primitive B := by
  intro a ha b hb hdiv
  exact hA (hBA ha) (hBA hb) hdiv

theorem PropertyP.dilate {A : Set ℕ} (hA : PropertyP A) {d : ℕ} (hd : 0 < d) :
    PropertyP ((fun n => d * n) '' A) := by
  rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩ c ⟨c', hc', rfl⟩ hdiv hab hac
  have hdiv' : a' ∣ b' + c' := by
    rw [← Nat.mul_add, Nat.mul_dvd_mul_iff_left hd] at hdiv
    exact hdiv
  have heq := hA ha' hb' hc' hdiv'
    ((Nat.mul_lt_mul_left hd).mp hab) ((Nat.mul_lt_mul_left hd).mp hac)
  rw [heq]

theorem PropertyP.of_dilate {A : Set ℕ} {d : ℕ} (hd : 0 < d)
    (hA : PropertyP ((fun n => d * n) '' A)) : PropertyP A := by
  intro a ha b hb c hc hdiv hab hac
  have heq : d * b = d * c := hA ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    (by simpa only [Nat.mul_add] using Nat.mul_dvd_mul_left d hdiv)
    ((Nat.mul_lt_mul_left hd).mpr hab) ((Nat.mul_lt_mul_left hd).mpr hac)
  exact Nat.eq_of_mul_eq_mul_left hd heq

theorem Primitive.of_dilate {A : Set ℕ} {d : ℕ} (hd : 0 < d)
    (hA : Primitive ((fun n => d * n) '' A)) : Primitive A := by
  intro a ha b hb hdiv
  exact Nat.eq_of_mul_eq_mul_left hd
    (hA ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (Nat.mul_dvd_mul_left d hdiv))

theorem PropertyP.unique_larger_multiple {A : Set ℕ} (hA : PropertyP A)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a < b) (hac : a < c) (hdivb : a ∣ b) (hdivc : a ∣ c) : b = c :=
  hA ha hb hc (dvd_add hdivb hdivc) hab hac

theorem harmonic_nonneg (B : Finset ℕ) : 0 ≤ harmonic B := by
  exact Finset.sum_nonneg (fun a _ => by positivity)

theorem harmonic_mono {B C : Finset ℕ} (hBC : B ⊆ C) : harmonic B ≤ harmonic C := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hBC (fun _ _ _ => by positivity)

end Erdos12Proof
end

section

namespace Erdos12Proof

section Field

variable {K : Type*} [Field K]

noncomputable def finiteMean {Ω : Type*} [Fintype Ω] (f : Ω → K) : K :=
  (∑ x, f x) / Fintype.card Ω

theorem finiteMean_const [CharZero K] {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : K) :
    finiteMean (fun _ : Ω => c) = c := by
  unfold finiteMean
  simp [Fintype.card_ne_zero]

theorem finiteMean_zero {Ω : Type*} [Fintype Ω] :
    finiteMean (fun _ : Ω => (0 : K)) = 0 := by
  simp [finiteMean]

theorem finiteMean_add {Ω : Type*} [Fintype Ω] (f g : Ω → K) :
    finiteMean (fun x => f x + g x) = finiteMean f + finiteMean g := by
  simp only [finiteMean, Finset.sum_add_distrib, add_div]

theorem finiteMean_mul_const {Ω : Type*} [Fintype Ω] (f : Ω → K) (c : K) :
    finiteMean (fun x => f x * c) = finiteMean f * c := by
  simp only [finiteMean, ← Finset.sum_mul]
  ring

theorem finiteMean_const_mul {Ω : Type*} [Fintype Ω] (c : K) (f : Ω → K) :
    finiteMean (fun x => c * f x) = c * finiteMean f := by
  simp only [finiteMean, ← Finset.mul_sum]
  ring

theorem finiteMean_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → K) :
    finiteMean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, finiteMean (f i) := by
  simp only [finiteMean, Finset.sum_div]
  rw [Finset.sum_comm]

theorem finiteMean_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (f : ∀ i, Ω i → K) :
    finiteMean (fun x : ∀ i, Ω i => ∏ i, f i (x i)) = ∏ i, finiteMean (f i) := by
  unfold finiteMean
  rw [← Fintype.prod_sum, Finset.prod_div_distrib, Fintype.card_pi]
  simp only [Nat.cast_prod]

end Field

theorem finiteMean_nonneg {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ finiteMean f := by
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)

theorem finiteMean_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    finiteMean f ≤ finiteMean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

noncomputable def productWeight (w : ∀ i, Ω i → ℝ) (ω : ∀ i, Ω i) : ℝ :=
  ∏ i, w i (ω i)

omit [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem productWeight_nonneg (w : ∀ i, Ω i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (ω : ∀ i, Ω i) :
    0 ≤ productWeight w ω := Finset.prod_nonneg (fun i _ => hw i (ω i))

theorem productWeight_sum (w : ∀ i, Ω i → ℝ) :
    (∑ ω : ∀ i, Ω i, productWeight w ω) = ∏ i, ∑ x, w i x := by
  unfold productWeight
  rw [← Fintype.prod_sum]

theorem productWeight_mass (w : ∀ i, Ω i → ℝ) (hw : ∀ i, (∑ x, w i x) = 1) :
    (∑ ω : ∀ i, Ω i, productWeight w ω) = 1 := by
  rw [productWeight_sum]
  simp only [hw, Finset.prod_const_one]

theorem productWeight_factorization (w f : ∀ i, Ω i → ℝ) :
    (∑ ω : ∀ i, Ω i, productWeight w ω * ∏ i, f i (ω i)) =
      ∏ i, ∑ x, w i x * f i x := by
  simp only [productWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => w i x * f i x)).symm

theorem productWeight_restricted_sum (w : ∀ i, Ω i → ℝ) (P : ∀ i, Ω i → Prop)
    [∀ i, DecidablePred (P i)] :
    (∑ ω : ∀ i, Ω i, if ∀ i, P i (ω i) then productWeight w ω else 0) =
      ∏ i, ∑ x, if P i x then w i x else 0 := by
  classical
  have hpoint (ω : ∀ i, Ω i) :
      (if ∀ i, P i (ω i) then productWeight w ω else 0) =
        ∏ i, if P i (ω i) then w i (ω i) else 0 := by
    by_cases h : ∀ i, P i (ω i)
    · rw [ite_eq_left h]
      unfold productWeight
      apply Finset.prod_congr rfl
      intro i _
      rw [ite_eq_left (h i)]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simp only [hpoint]
  exact (Fintype.prod_sum (fun i x => if P i x then w i x else 0)).symm

noncomputable def weightedSum {X : Type*} [Fintype X] (w f : X → ℝ) : ℝ :=
  ∑ x, w x * f x

theorem weightedSum_mono {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) : weightedSum w f ≤ weightedSum w g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x))

theorem weightedSum_finite_sum {X κ : Type*} [Fintype X] (w : X → ℝ)
    (S : Finset κ) (f : κ → X → ℝ) :
    weightedSum w (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, weightedSum w (f i) := by
  simp only [weightedSum, Finset.mul_sum]
  rw [Finset.sum_comm]

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

omit [∀ i, Fintype (Ω i)] in
theorem productWeight_splitAt (w : ∀ i, Ω i → ℝ) (i : ι) (x : Ω i)
    (r : ∀ j : {j // j ≠ i}, Ω j) :
    productWeight w ((Equiv.piSplitAt i Ω).symm (x, r)) =
      w i x * productWeight (fun j : {j // j ≠ i} => w j.val) r := by
  unfold productWeight
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  have hcoord : (Equiv.piSplitAt i Ω).symm (x, r) i = x := by simp [Equiv.piSplitAt]
  rw [hcoord]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp [Equiv.piSplitAt, j.property]

theorem weightedSum_splitAt (w : ∀ i, Ω i → ℝ) (F : (∀ i, Ω i) → ℝ) (i : ι) :
    weightedSum (productWeight w) F = ∑ x : Ω i, w i x *
      ∑ r : (∀ j : {j // j ≠ i}, Ω j),
        productWeight (fun j : {j // j ≠ i} => w j.val) r * F ((Equiv.piSplitAt i Ω).symm (x, r)) := by
  classical
  unfold weightedSum
  rw [← (Equiv.piSplitAt i Ω).symm.sum_comp
    (fun ω => productWeight w ω * F ω), Fintype.sum_prod_type]
  simp only [productWeight_splitAt, Finset.mul_sum, mul_assoc]

theorem weightedSum_coordinate_pairing (w : ∀ i, Ω i → ℝ) (i : ι) [Nonempty (Ω i)]
    (hw : (∑ x, w i x) = 1) (g : Ω i → ℝ) (F : (∀ i, Ω i) → ℝ)
    (hF : ∀ ω x, F (Function.update ω i x) = F ω) :
    weightedSum (productWeight w) (fun ω => g (ω i) * F ω) =
      (∑ x, w i x * g x) * weightedSum (productWeight w) F := by
  classical
  let x₀ : Ω i := Classical.choice ‹Nonempty (Ω i)›
  let e := Equiv.piSplitAt i Ω
  let V := ∑ r : (∀ j : {j // j ≠ i}, Ω j),
    productWeight (fun j : {j // j ≠ i} => w j.val) r * F (e.symm (x₀, r))
  have hcoord (x : Ω i) (r : ∀ j : {j // j ≠ i}, Ω j) : e.symm (x, r) i = x := by
    simp [e, Equiv.piSplitAt]
  have hsame (x : Ω i) (r : ∀ j : {j // j ≠ i}, Ω j) : F (e.symm (x, r)) = F (e.symm (x₀, r)) := by
    have heq : e.symm (x, r) = Function.update (e.symm (x₀, r)) i x := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [hcoord]
      · simp [e, Equiv.piSplitAt, hji]
    rw [heq, hF]
  have hbase : weightedSum (productWeight w) F = V := by
    rw [weightedSum_splitAt w F i]
    change (∑ x : Ω i, w i x * ∑ r, productWeight (fun j : {j // j ≠ i} => w j.val) r *
      F (e.symm (x, r))) = V
    simp_rw [hsame]
    change (∑ x : Ω i, w i x * V) = V
    rw [← Finset.sum_mul, hw, one_mul]
  rw [hbase, weightedSum_splitAt w (fun ω => g (ω i) * F ω) i]
  change (∑ x : Ω i, w i x * ∑ r, productWeight (fun j : {j // j ≠ i} => w j.val) r *
    (g (e.symm (x, r) i) * F (e.symm (x, r)))) = _
  simp_rw [hcoord, hsame]
  calc
    _ = ∑ x : Ω i, (w i x * g x) * V := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [V]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := (Finset.sum_mul _ _ _).symm

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def geometricWeight (p : ℝ) (j : ℕ) : ℝ :=
  (1 - 1 / p) * (1 / p) ^ j

theorem geometric_ratio_bounds {p : ℝ} (hp : 1 < p) :
    0 ≤ 1 / p ∧ 1 / p < 1 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  exact ⟨le_of_lt (one_div_pos.mpr hp0), (div_lt_one hp0).mpr hp⟩

theorem geometricWeight_nonneg {p : ℝ} (hp : 1 < p) (j : ℕ) :
    0 ≤ geometricWeight p j := by
  obtain ⟨h0, h1⟩ := geometric_ratio_bounds hp
  exact mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg h0 j)

theorem hasSum_geometricWeight {p : ℝ} (hp : 1 < p) :
    HasSum (geometricWeight p) 1 := by
  obtain ⟨h0, h1⟩ := geometric_ratio_bounds hp
  have hs := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - 1 / p)
  convert hs using 1
  · rfl
  · have hne : 1 - 1 / p ≠ 0 := ne_of_gt (sub_pos.mpr h1)
    exact (mul_inv_cancel₀ hne).symm

theorem hasSum_geometricWeight_tail {p : ℝ} (hp : 1 < p) (k : ℕ) :
    HasSum (fun j => geometricWeight p (j + k)) ((1 / p) ^ k) := by
  have hs := (hasSum_geometricWeight hp).mul_right ((1 / p) ^ k)
  convert hs using 1
  · funext j
    simp only [geometricWeight, pow_add]
    ring
  · ring

theorem hasSum_repeated_copy_cost {p : ℝ} (hp : 1 < p) :
    HasSum (fun j : ℕ => (j : ℝ) * geometricWeight p (j + 1)) (1 / (p * (p - 1))) := by
  obtain ⟨h0, h1⟩ := geometric_ratio_bounds hp
  have hnorm : ‖1 / p‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hs := (hasSum_descFactorial_mul_geometric_of_norm_lt_one
    (𝕜 := ℝ) 1 hnorm).mul_left ((1 - 1 / p) * (1 / p))
  convert hs using 1
  · funext j
    simp only [geometricWeight, Nat.descFactorial_one, pow_succ]
    ring
  · norm_num
    have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
    have hp1 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
    field_simp

theorem hasSum_stage_budget :
    HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 + (k : ℝ))) 4 := by
  have h0 : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs0 := hasSum_geometric_of_norm_lt_one h0
  have hs1 := hasSum_descFactorial_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 h0
  have hs := hs0.add hs1
  convert hs using 1
  · funext k
    simp only [Nat.descFactorial_one]
    ring
  · norm_num

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem sum_geometricWeight_range (p : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, geometricWeight p j) = 1 - (1 / p) ^ N := by
  have h := geom_sum_mul (1 / p : ℝ) N
  unfold geometricWeight
  rw [← Finset.mul_sum]
  nlinarith

noncomputable def truncatedGeometricWeight (p : ℝ) (cap : ℕ) (j : Fin (cap + 1)) : ℝ :=
  if j.val < cap then geometricWeight p j.val else (1 / p) ^ cap

theorem truncatedGeometricWeight_nonneg {p : ℝ} (hp : 1 < p) (cap : ℕ) (j : Fin (cap + 1)) :
    0 ≤ truncatedGeometricWeight p cap j := by
  unfold truncatedGeometricWeight
  split_ifs
  · exact geometricWeight_nonneg hp _
  · exact pow_nonneg (geometric_ratio_bounds hp).1 _

theorem truncatedGeometricWeight_below {cap : ℕ} (p : ℝ) (j : Fin (cap + 1)) (hj : j.val < cap) :
    truncatedGeometricWeight p cap j = geometricWeight p j.val := by
  exact ite_eq_left hj

theorem truncatedGeometricWeight_last (p : ℝ) (cap : ℕ) :
    truncatedGeometricWeight p cap (Fin.last cap) = (1 / p) ^ cap := by
  simp only [truncatedGeometricWeight, Fin.val_last, lt_self_iff_false, ite_false]

theorem truncatedGeometricWeight_sum (p : ℝ) (cap : ℕ) :
    (∑ j : Fin (cap + 1), truncatedGeometricWeight p cap j) = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hbelow (j : Fin cap) : truncatedGeometricWeight p cap j.castSucc = geometricWeight p j.val :=
    truncatedGeometricWeight_below p j.castSucc j.isLt
  simp only [hbelow, truncatedGeometricWeight_last]
  rw [Fin.sum_univ_eq_sum_range, sum_geometricWeight_range]
  ring

theorem truncatedGeometricWeight_tail (p : ℝ) (cap a : ℕ) (ha : a ≤ cap) :
    (∑ j : Fin (cap + 1), if a ≤ j.val then truncatedGeometricWeight p cap j else 0) =
      (1 / p) ^ a := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (cap + 1)))
    (fun j => j.val < a) (truncatedGeometricWeight p cap)
  have hlow : (∑ j ∈ (Finset.univ : Finset (Fin (cap + 1))).filter (fun j => j.val < a),
      truncatedGeometricWeight p cap j) = 1 - (1 / p) ^ a := by
    calc
      _ = ∑ j ∈ Finset.range a, geometricWeight p j := by
        apply Finset.sum_bij (fun j _ => j.val)
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro i _ j _ hij
          exact Fin.ext hij
        · intro j hj
          refine ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩
        · intro j hj
          exact truncatedGeometricWeight_below p j ((Finset.mem_filter.mp hj).2.trans_le ha)
      _ = _ := sum_geometricWeight_range p a
  rw [hlow, truncatedGeometricWeight_sum] at hsplit
  have hhigh : (∑ j : Fin (cap + 1), if a ≤ j.val then truncatedGeometricWeight p cap j else 0) =
      ∑ j ∈ (Finset.univ : Finset (Fin (cap + 1))).filter (fun j => ¬j.val < a),
        truncatedGeometricWeight p cap j := by
    rw [Finset.sum_filter]
    simp only [not_lt]
  rw [hhigh]
  linarith

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem truncatedGeometricWeight_atom (p : ℝ) (cap a : ℕ) (ha : a < cap) :
    (∑ x : Fin (cap + 1), if x.val = a then truncatedGeometricWeight p cap x else 0) =
      geometricWeight p a := by
  classical
  let x : Fin (cap + 1) := ⟨a, by omega⟩
  have hcond (y : Fin (cap + 1)) : y.val = a ↔ y = x := by
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp only [hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact truncatedGeometricWeight_below p x ha

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def finiteGeometricProductWeight (p : ι → ℝ) (cap : ℕ)
    (ω : ι → Fin (cap + 1)) : ℝ :=
  productWeight (fun i => truncatedGeometricWeight (p i) cap) ω

theorem finiteGeometricProductWeight_mass (p : ι → ℝ) (cap : ℕ) :
    (∑ ω : ι → Fin (cap + 1), finiteGeometricProductWeight p cap ω) = 1 :=
  productWeight_mass _ (fun i => truncatedGeometricWeight_sum (p i) cap)

omit [DecidableEq ι] in
theorem finiteGeometricProductWeight_nonneg (p : ι → ℝ) (hp : ∀ i, 1 < p i)
    (cap : ℕ) (ω : ι → Fin (cap + 1)) : 0 ≤ finiteGeometricProductWeight p cap ω :=
  productWeight_nonneg _ (fun i x => truncatedGeometricWeight_nonneg (hp i) cap x) ω

theorem finiteGeometric_tail_pairing (p : ι → ℝ) (cap : ℕ) (i : ι) (a : ℕ) (ha : a ≤ cap)
    (F : (ι → Fin (cap + 1)) → ℝ)
    (hF : ∀ ω x, F (Function.update ω i x) = F ω) :
    weightedSum (finiteGeometricProductWeight p cap)
      (fun ω => if a ≤ (ω i).val then F ω else 0) =
        (1 / p i) ^ a * weightedSum (finiteGeometricProductWeight p cap) F := by
  have h := weightedSum_coordinate_pairing (fun i => truncatedGeometricWeight (p i) cap) i
    (truncatedGeometricWeight_sum (p i) cap) (fun x => if a ≤ x.val then 1 else 0) F hF
  have hlocal : (∑ x : Fin (cap + 1), truncatedGeometricWeight (p i) cap x *
      (if a ≤ x.val then 1 else 0)) = (1 / p i) ^ a := by
    simp only [mul_ite, mul_one, mul_zero]
    exact truncatedGeometricWeight_tail (p i) cap a ha
  rw [hlocal] at h
  simpa only [weightedSum, finiteGeometricProductWeight, ite_mul, one_mul, zero_mul] using h

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*}

noncomputable def tensorBasis (u : ∀ i, Ω i → ℝ) (s : Finset ι) (x : ∀ i, Ω i) : ℝ :=
  ∏ i, if i ∈ s then u i (x i) else 1

noncomputable def tensorWeight (w : ι → ℝ) (s : Finset ι) : ℝ := ∏ i ∈ s, w i

theorem tensorBasis_empty (u : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) :
    tensorBasis u ∅ x = 1 := by
  simp [tensorBasis]

theorem tensorBasis_mean_product [∀ i, Fintype (Ω i)]
    (u : ∀ i, Ω i → ℝ) (s t : Finset ι) :
    finiteMean (fun x => tensorBasis u s x * tensorBasis u t x) =
      ∏ i, finiteMean (fun x => (if i ∈ s then u i x else 1) *
        (if i ∈ t then u i x else 1)) := by
  simpa only [tensorBasis, Finset.prod_mul_distrib] using
    (finiteMean_prod (fun i x => (if i ∈ s then u i x else 1) *
      (if i ∈ t then u i x else 1)))

theorem tensorBasis_orthogonal [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (u : ∀ i, Ω i → ℝ) (w : ι → ℝ)
    (hzero : ∀ i, finiteMean (u i) = 0)
    (hsquare : ∀ i, finiteMean (fun x => u i x ^ 2) = w i) (s t : Finset ι) :
    finiteMean (fun x => tensorBasis u s x * tensorBasis u t x) =
      if s = t then tensorWeight w s else 0 := by
  rw [tensorBasis_mean_product]
  by_cases hst : s = t
  · subst t
    rw [ite_eq_left rfl]
    calc
      _ = ∏ i, if i ∈ s then w i else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ s
        · simpa only [ite_eq_left hi, ← pow_two] using hsquare i
        · simp only [ite_eq_right hi, one_mul, finiteMean_const]
      _ = tensorWeight w s := by simp only [Fintype.prod_ite_mem, tensorWeight]
  · rw [ite_eq_right hst]
    have hnot : ¬∀ i, i ∈ s ↔ i ∈ t := by
      intro h
      exact hst (Finset.ext h)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases his : i ∈ s
    · have hit : i ∉ t := by
        intro ht
        exact hi (iff_of_true his ht)
      simpa only [ite_eq_left his, ite_eq_right hit, mul_one] using hzero i
    · have hit : i ∈ t := by
        by_contra ht
        exact hi (iff_of_false his ht)
      simpa only [ite_eq_right his, ite_eq_left hit, one_mul] using hzero i

noncomputable def selbergMass (w : ι → ℝ) (F : Finset (Finset ι)) : ℝ :=
  ∑ s ∈ F, tensorWeight w s

noncomputable def selbergSum (u : ∀ i, Ω i → ℝ) (F : Finset (Finset ι))
    (x : ∀ i, Ω i) : ℝ := ∑ s ∈ F, tensorBasis u s x

theorem selbergSum_mean_square [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (u : ∀ i, Ω i → ℝ) (w : ι → ℝ)
    (hzero : ∀ i, finiteMean (u i) = 0)
    (hsquare : ∀ i, finiteMean (fun x => u i x ^ 2) = w i) (F : Finset (Finset ι)) :
    finiteMean (fun x => selbergSum u F x ^ 2) = selbergMass w F := by
  calc
    _ = finiteMean (fun x => ∑ s ∈ F, ∑ t ∈ F, tensorBasis u s x * tensorBasis u t x) := by
      congr 1
      funext x
      simp only [selbergSum, pow_two, Finset.sum_mul_sum]
    _ = ∑ s ∈ F, ∑ t ∈ F,
        finiteMean (fun x => tensorBasis u s x * tensorBasis u t x) := by
      rw [finiteMean_sum]
      apply Finset.sum_congr rfl
      intro s _
      exact finiteMean_sum F _
    _ = selbergMass w F := by
      unfold selbergMass
      apply Finset.sum_congr rfl
      intro s hs
      simp_rw [tensorBasis_orthogonal u w hzero hsquare]
      simp [hs]

omit [Fintype ι] [DecidableEq ι] in
theorem selbergMass_pos (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F : Finset (Finset ι)) (hF : ∅ ∈ F) : 0 < selbergMass w F := by
  apply lt_of_lt_of_le (show (0 : ℝ) < 1 from zero_lt_one)
  calc
    1 = tensorWeight w ∅ := by simp [tensorWeight]
    _ ≤ selbergMass w F :=
      Finset.single_le_sum (f := tensorWeight w)
        (fun s _ => Finset.prod_nonneg (fun i _ => hw i)) hF

theorem tensorBasis_on_survivor (u : ∀ i, Ω i → ℝ) (w : ι → ℝ)
    (x : ∀ i, Ω i) (hx : ∀ i, u i (x i) = w i) (s : Finset ι) :
    tensorBasis u s x = tensorWeight w s := by
  simp only [tensorBasis, hx, Fintype.prod_ite_mem, tensorWeight]

theorem selbergSum_on_survivor (u : ∀ i, Ω i → ℝ) (w : ι → ℝ)
    (x : ∀ i, Ω i) (hx : ∀ i, u i (x i) = w i) (F : Finset (Finset ι)) :
    selbergSum u F x = selbergMass w F := by
  apply Finset.sum_congr rfl
  intro s _
  exact tensorBasis_on_survivor u w x hx s

noncomputable def selbergMajorant (u : ∀ i, Ω i → ℝ) (w : ι → ℝ)
    (F : Finset (Finset ι)) (x : ∀ i, Ω i) : ℝ :=
  selbergSum u F x ^ 2 / selbergMass w F ^ 2

theorem selbergMajorant_nonneg (u : ∀ i, Ω i → ℝ) (w : ι → ℝ)
    (F : Finset (Finset ι)) (x : ∀ i, Ω i) : 0 ≤ selbergMajorant u w F x :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem selbergMajorant_on_survivor (u : ∀ i, Ω i → ℝ) (w : ι → ℝ)
    (F : Finset (Finset ι)) (hF : selbergMass w F ≠ 0)
    (x : ∀ i, Ω i) (hx : ∀ i, u i (x i) = w i) : selbergMajorant u w F x = 1 := by
  unfold selbergMajorant
  rw [selbergSum_on_survivor u w x hx F]
  exact div_self (pow_ne_zero _ hF)

theorem selbergMajorant_mean [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (u : ∀ i, Ω i → ℝ) (w : ι → ℝ)
    (hzero : ∀ i, finiteMean (u i) = 0)
    (hsquare : ∀ i, finiteMean (fun x => u i x ^ 2) = w i)
    (F : Finset (Finset ι)) (hF : selbergMass w F ≠ 0) :
    finiteMean (selbergMajorant u w F) = 1 / selbergMass w F := by
  change finiteMean (fun x => selbergSum u F x ^ 2 / selbergMass w F ^ 2) = _
  simp only [div_eq_mul_inv, finiteMean_mul_const,
    selbergSum_mean_square u w hzero hsquare F]
  field_simp

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {ι : Type*} [DecidableEq ι]

noncomputable def subsetMoment (w a : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ t ∈ S.powerset, tensorWeight w t * ∑ i ∈ t, a i

omit [DecidableEq ι] in
theorem subsetWeight_sum (w : ι → ℝ) (S : Finset ι) :
    (∑ t ∈ S.powerset, tensorWeight w t) = ∏ i ∈ S, (1 + w i) := by
  simpa only [tensorWeight] using (Finset.prod_one_add (f := w) S).symm

theorem subsetMoment_insert (w a : ι → ℝ) (S : Finset ι) {i : ι} (hi : i ∉ S) :
    subsetMoment w a (insert i S) =
      (1 + w i) * subsetMoment w a S + w i * a i * ∏ j ∈ S, (1 + w j) := by
  unfold subsetMoment
  rw [Finset.sum_powerset_insert hi]
  have hsum : (∑ t ∈ S.powerset, tensorWeight w (insert i t) * ∑ j ∈ insert i t, a j) =
      ∑ t ∈ S.powerset, w i * tensorWeight w t * (a i + ∑ j ∈ t, a j) := by
    apply Finset.sum_congr rfl
    intro t ht
    have hit : i ∉ t := fun h => hi ((Finset.mem_powerset.mp ht) h)
    simp only [tensorWeight, Finset.prod_insert hit, Finset.sum_insert hit]
  rw [hsum]
  have hterm (t : Finset ι) : w i * tensorWeight w t * (a i + ∑ j ∈ t, a j) =
      w i * a i * tensorWeight w t + w i * (tensorWeight w t * ∑ j ∈ t, a j) := by ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, subsetWeight_sum]
  ring

theorem subsetMoment_eq (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset ι) :
    subsetMoment w a S =
      (∏ i ∈ S, (1 + w i)) * ∑ i ∈ S, (w i / (1 + w i)) * a i := by
  induction S using Finset.induction_on with
  | empty => simp [subsetMoment, tensorWeight]
  | @insert i S hi ih =>
    rw [subsetMoment_insert w a S hi, ih, Finset.prod_insert hi, Finset.sum_insert hi]
    have hne : 1 + w i ≠ 0 := by have := hw i; linarith
    field_simp
    ring

theorem finite_weighted_markov {α : Type*} (S : Finset α) (w c : α → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hc : ∀ x ∈ S, 0 ≤ c x) {L : ℝ} (hL : 0 < L)
    (hmean : (∑ x ∈ S, w x * c x) ≤ (L / 2) * ∑ x ∈ S, w x) :
    (∑ x ∈ S with c x < L, w x) ≥ (1 / 2 : ℝ) * ∑ x ∈ S, w x := by
  classical
  have htail : L * (∑ x ∈ S with ¬c x < L, w x) ≤ ∑ x ∈ S, w x * c x := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    by_cases hbad : ¬c x < L
    · rw [ite_eq_left hbad]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hbad) (hw x hx)]
    · rw [ite_eq_right hbad, mul_zero]
      exact mul_nonneg (hw x hx) (hc x hx)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun x => c x < L) w
  nlinarith

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def sieveLocalWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

noncomputable def sieveLocal (p : ℕ) (x : Fin p) : ℝ :=
  if x.val = 0 then -1 else sieveLocalWeight p

theorem sieveLocalWeight_pos {p : ℕ} (hp : 1 < p) : 0 < sieveLocalWeight p := by
  unfold sieveLocalWeight
  have : (1 : ℝ) < p := by exact_mod_cast hp
  positivity

theorem sieveLocalWeight_le_one {p : ℕ} (hp : 1 < p) : sieveLocalWeight p ≤ 1 := by
  unfold sieveLocalWeight
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  apply (div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr
  linarith

theorem sieveLocal_square (p : ℕ) (x : Fin p) :
    sieveLocal p x ^ 2 = sieveLocalWeight p + (sieveLocalWeight p - 1) * sieveLocal p x := by
  unfold sieveLocal
  split_ifs <;> ring

theorem sieveLocal_eq_weight {p : ℕ} {x : Fin p} (hx : x.val ≠ 0) :
    sieveLocal p x = sieveLocalWeight p := by
  simp only [sieveLocal, ite_eq_right hx]

theorem sieveLocal_sum {p : ℕ} (hp : 1 < p) : ∑ x : Fin p, sieveLocal p x = 0 := by
  let _ : NeZero p := ⟨by omega⟩
  have hzero (x : Fin p) : x.val = 0 ↔ x = 0 := by
    constructor
    · intro h
      exact Fin.ext h
    · intro h
      simp [h]
  have hform : (fun x : Fin p => sieveLocal p x) =
      fun x => sieveLocalWeight p + if x = 0 then (-1 - sieveLocalWeight p) else 0 := by
    funext x
    unfold sieveLocal
    simp only [hzero]
    split_ifs <;> ring
  rw [hform, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold sieveLocalWeight
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp
    linarith
  field_simp
  ring

theorem sieveLocal_mean {p : ℕ} (hp : 1 < p) : finiteMean (sieveLocal p) = 0 := by
  simp only [finiteMean, sieveLocal_sum hp, zero_div]

theorem sieveLocal_square_mean {p : ℕ} (hp : 1 < p) :
    finiteMean (fun x => sieveLocal p x ^ 2) = sieveLocalWeight p := by
  let _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  simp only [sieveLocal_square, finiteMean_add, finiteMean_const_mul, sieveLocal_mean hp,
    finiteMean_const, mul_zero, add_zero]

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SieveCube (m : ι → ℕ) := ∀ i, Fin (m i)

noncomputable def sieveSupport (m : ι → ℕ) (z : ℝ) : Finset (Finset ι) :=
  Finset.univ.filter (fun s => ((∏ i ∈ s, m i : ℕ) : ℝ) < z)

noncomputable def sieveMass (m : ι → ℕ) (z : ℝ) : ℝ :=
  selbergMass (fun i => sieveLocalWeight (m i)) (sieveSupport m z)

noncomputable def sieveMajorant (m : ι → ℕ) (z : ℝ) (x : SieveCube m) : ℝ :=
  selbergMajorant (fun i => sieveLocal (m i)) (fun i => sieveLocalWeight (m i))
    (sieveSupport m z) x

omit [DecidableEq ι] in
theorem sieveSupport_empty {m : ι → ℕ} {z : ℝ} (hz : 1 < z) :
    ∅ ∈ sieveSupport m z := by
  simp [sieveSupport, hz]

omit [DecidableEq ι] in
theorem sieveMass_pos {m : ι → ℕ} (hm : ∀ i, 1 < m i) {z : ℝ} (hz : 1 < z) :
    0 < sieveMass m z := by
  exact selbergMass_pos _ (fun i => (sieveLocalWeight_pos (hm i)).le)
    _ (sieveSupport_empty hz)

theorem sieveMajorant_nonneg (m : ι → ℕ) (z : ℝ) (x : SieveCube m) :
    0 ≤ sieveMajorant m z x :=
  selbergMajorant_nonneg _ _ _ _

theorem sieveMajorant_eq_one {m : ι → ℕ} (hm : ∀ i, 1 < m i) {z : ℝ} (hz : 1 < z)
    {x : SieveCube m} (hx : ∀ i, (x i).val ≠ 0) : sieveMajorant m z x = 1 := by
  apply selbergMajorant_on_survivor _ _ _ (ne_of_gt (sieveMass_pos hm hz))
  exact fun i => sieveLocal_eq_weight (hx i)

theorem sieveMajorant_mean {m : ι → ℕ} (hm : ∀ i, 1 < m i) {z : ℝ} (hz : 1 < z) :
    finiteMean (sieveMajorant m z) = 1 / sieveMass m z := by
  let _ : ∀ i, Nonempty (Fin (m i)) := fun i => ⟨⟨0, by have := hm i; omega⟩⟩
  exact selbergMajorant_mean _ _ (fun i => sieveLocal_mean (hm i))
    (fun i => sieveLocal_square_mean (hm i)) _ (ne_of_gt (sieveMass_pos hm hz))

def residueCube (m : ι → ℕ) (hm : ∀ i, 0 < m i) (n : ℕ) : SieveCube m :=
  fun i => ⟨n % m i, Nat.mod_lt n (hm i)⟩

theorem sieveMajorant_residue_eq_one {m : ι → ℕ} (hm : ∀ i, 1 < m i)
    {z : ℝ} (hz : 1 < z) {n : ℕ} (hn : ∀ i, ¬m i ∣ n) :
    sieveMajorant m z (residueCube m (fun i => Nat.zero_lt_of_lt (hm i)) n) = 1 := by
  apply sieveMajorant_eq_one hm hz
  intro i hzero
  exact hn i (Nat.dvd_of_mod_eq_zero hzero)

omit [Fintype ι] [DecidableEq ι] in
theorem residueCube_periodic (m : ι → ℕ) (hm : ∀ i, 0 < m i) {L : ℕ}
    (hL : ∀ i, m i ∣ L) (n : ℕ) : residueCube m hm (n + L) = residueCube m hm n := by
  funext i
  apply Fin.ext
  change (n + L) % m i = n % m i
  simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hL i)]

omit [DecidableEq ι] in
theorem sieveMass_mono {m : ι → ℕ} (hm : ∀ i, 1 < m i) {z Z : ℝ} (hzZ : z ≤ Z) :
    sieveMass m z ≤ sieveMass m Z := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hs).2 hzZ⟩
  · intro s _ _
    exact Finset.prod_nonneg (fun i _ => (sieveLocalWeight_pos (hm i)).le)

omit [DecidableEq ι] in
theorem sieveSupport_downwardClosed {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) (z : ℝ) :
    ∀ s ∈ sieveSupport m z, ∀ t : Finset ι, t ⊆ s → t ∈ sieveSupport m z := by
  intro s hs t hts
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hprod : (∏ i ∈ t, m i) ≤ ∏ i ∈ s, m i :=
    Finset.prod_le_prod_of_subset_of_one_le hts (fun i _ _ => hm i)
  exact lt_of_le_of_lt (by exact_mod_cast hprod) (Finset.mem_filter.mp hs).2

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {ι : Type*} [DecidableEq ι]

theorem tensorWeight_split (w : ι → ℝ) (s R : Finset ι) :
    tensorWeight w s = tensorWeight w (s \ R) * tensorWeight w (s ∩ R) := by
  have hdis : Disjoint (s \ R) (s ∩ R) := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hit).2
  unfold tensorWeight
  rw [← Finset.prod_union hdis, Finset.sdiff_union_inter]

theorem selbergMass_remove_bound (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F : Finset (Finset ι)) (R : Finset ι)
    (hdown : ∀ s ∈ F, ∀ t : Finset ι, t ⊆ s → t ∈ F) :
    selbergMass w F ≤
      selbergMass w (F.filter (fun s => Disjoint s R)) * ∏ i ∈ R, (1 + w i) := by
  let D := F.filter (fun s => Disjoint s R)
  let T := D ×ˢ R.powerset
  let code : Finset ι → Finset ι × Finset ι := fun s => (s \ R, s ∩ R)
  have hinj : Set.InjOn code F := by
    intro s _ t _ hst
    have hout := congrArg Prod.fst hst
    have hin := congrArg Prod.snd hst
    dsimp only [code] at hout hin
    calc
      s = s \ R ∪ s ∩ R := (Finset.sdiff_union_inter _ _).symm
      _ = t \ R ∪ t ∩ R := by rw [hout, hin]
      _ = t := Finset.sdiff_union_inter _ _
  have hcode : F.image code ⊆ T := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_filter.mpr ⟨hdown s hs _ Finset.sdiff_subset, Finset.sdiff_disjoint⟩
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
  have hsum : selbergMass w F ≤ ∑ p ∈ T, tensorWeight w p.1 * tensorWeight w p.2 := by
    apply Finset.sum_le_sum_of_injOn code hinj hcode
    · intro s _
      exact (tensorWeight_split w s R).le
    · intro p _ _
      exact mul_nonneg (Finset.prod_nonneg (fun i _ => hw i))
        (Finset.prod_nonneg (fun i _ => hw i))
  calc
    _ ≤ ∑ p ∈ T, tensorWeight w p.1 * tensorWeight w p.2 := hsum
    _ = _ := by
      dsimp only [T, D, selbergMass]
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, subsetWeight_sum]

variable [Fintype ι]

theorem sieveMass_subtype (m : ι → ℕ) (P : ι → Prop) [DecidablePred P] (z : ℝ) :
    sieveMass (fun i : Subtype P => m i) z =
      selbergMass (fun i => sieveLocalWeight (m i))
        ((sieveSupport m z).filter (fun s => ∀ i ∈ s, P i)) := by
  unfold sieveMass selbergMass
  apply Finset.sum_bij (fun s _ => s.map (Function.Embedding.subtype P))
  · intro s hs
    apply Finset.mem_filter.mpr
    constructor
    · simpa only [sieveSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.prod_map, Function.Embedding.subtype_apply] using hs
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.property
  · intro s _ t _ hst
    exact Finset.map_injective _ hst
  · intro s hs
    obtain ⟨hsF, hsP⟩ := Finset.mem_filter.mp hs
    refine ⟨s.subtype P, ?_, Finset.subtype_map_of_mem hsP⟩
    simp only [sieveSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hsF ⊢
    rw [Finset.prod_subtype_of_mem m hsP]
    exact hsF
  · intro s _
    simp only [tensorWeight, Finset.prod_map, Function.Embedding.subtype_apply]

theorem sieveMass_remove_bound (m : ι → ℕ) (hm : ∀ i, 1 < m i) (z : ℝ) (R : Finset ι) :
    sieveMass m z ≤
      sieveMass (fun i : {i // i ∉ R} => m i) z *
        ∏ i ∈ R, (1 + sieveLocalWeight (m i)) := by
  have h := selbergMass_remove_bound (fun i => sieveLocalWeight (m i))
    (fun i => (sieveLocalWeight_pos (hm i)).le) (sieveSupport m z) R
    (sieveSupport_downwardClosed (fun i => (hm i).le) z)
  have hfilter : (sieveSupport m z).filter (fun s => ∀ i ∈ s, i ∉ R) =
      (sieveSupport m z).filter (fun s => Disjoint s R) := by
    ext s
    simp only [Finset.mem_filter, Finset.disjoint_left]
  rw [sieveMass_subtype, hfilter]
  exact h

end Erdos12Proof
end

section

open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  have hB1 : AEStronglyMeasurable B1 := aestronglyMeasurable_B1
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end
