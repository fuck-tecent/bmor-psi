import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Polynomial differences, growth and support maps adapted from goldbach-proofs,
commit 48b981705abed30f2307a678669b732b45fab49d, file
lean/Conjectures/Cuts/Taskf7c18a375028fb1ff2783f5b.lean.
We retain only the indicated steps and rename their namespaces.
The divisor estimate here is proved directly using prime factorization.
-/
namespace TripleIntegerDifference

open Finset Polynomial
open scoped BigOperators

noncomputable def differencePolynomial (P : Polynomial ℤ) (h u : ℤ) : Polynomial ℤ :=
  P.taylor h - P - Polynomial.C u

theorem differencePolynomial_ne_zero (P : Polynomial ℤ) (h u : ℤ)
    (hdegree : 2 ≤ P.natDegree) (hh : h ≠ 0) :
    differencePolynomial P h u ≠ 0 := by
  let k := P.natDegree - 1
  let H := P.hasseDeriv k
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have h1k : 1 + k = P.natDegree := by dsimp [k]; omega
  have hHdeg : H.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_hasseDeriv_le P k).trans
    dsimp [k]
    omega
  have hH_eval : H.eval h = H.coeff 1 * h + H.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hHdeg]
    simp
  have hP0 : P ≠ 0 := by
    intro he
    simp [he] at hdegree
  have hH1 : H.coeff 1 ≠ 0 := by
    change (P.hasseDeriv k).coeff 1 ≠ 0
    rw [Polynomial.hasseDeriv_coeff, h1k, Polynomial.coeff_natDegree]
    apply mul_ne_zero
    · exact_mod_cast (Nat.choose_pos (show k ≤ P.natDegree by dsimp [k]; omega)).ne'
    · exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hH0 : H.coeff 0 = P.coeff k := by
    change (P.hasseDeriv k).coeff 0 = P.coeff k
    rw [Polynomial.hasseDeriv_coeff]
    simp
  have hC : ((Polynomial.C u : Polynomial ℤ).coeff k) = 0 := by
    exact Polynomial.coeff_C_of_ne_zero hk0
  have hq : (differencePolynomial P h u).coeff k = H.coeff 1 * h := by
    simp only [differencePolynomial, Polynomial.coeff_sub, Polynomial.taylor_coeff, hC]
    change H.eval h - P.coeff k - 0 = H.coeff 1 * h
    rw [hH_eval, hH0]
    ring
  intro he
  rw [he, Polynomial.coeff_zero] at hq
  exact (mul_ne_zero hH1 hh) hq.symm

theorem differencePolynomial_natDegree_le (P : Polynomial ℤ) (h u : ℤ) :
    (differencePolynomial P h u).natDegree ≤ P.natDegree := by
  unfold differencePolynomial
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp

theorem differencePolynomial_eval (P : Polynomial ℤ) (h u x : ℤ) :
    (differencePolynomial P h u).eval x = P.eval (x+h) - P.eval x - u := by
  simp [differencePolynomial, Polynomial.taylor_apply, Polynomial.eval_comp]

def differencePairs (P : Polynomial ℤ) (A : Finset ℤ) (u : ℤ) : Finset (ℤ × ℤ) :=
  (A.product A).filter fun v => P.eval v.2 - P.eval v.1 = u

private def signedDivisors (u : ℤ) : Finset ℤ :=
  (u.natAbs.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (u.natAbs.divisors.image fun d : ℕ => -(d : ℤ))

private theorem signedDivisors_card (u : ℤ) :
    (signedDivisors u).card ≤ 2 * u.natAbs.divisors.card := by
  unfold signedDivisors
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem signedDivisors_mem {u h : ℤ} (hu : u ≠ 0) (hd : h ∣ u) :
    h ∈ signedDivisors u := by
  have habs : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu
  have hh : h.natAbs ∈ u.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, habs⟩
  unfold signedDivisors
  by_cases hn : 0 ≤ h
  · exact mem_union_left _ (mem_image.mpr ⟨h.natAbs, hh, Int.natAbs_of_nonneg hn⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨h.natAbs, hh,
      (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)).symm⟩)

private theorem signedDivisors_ne_zero {u h : ℤ} (hh : h ∈ signedDivisors u) : h ≠ 0 := by
  have hpos {n : ℕ} (hn : n ∈ u.natAbs.divisors) : 0 < n := Nat.pos_of_mem_divisors hn
  unfold signedDivisors at hh
  rcases mem_union.mp hh with hh | hh
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact Int.ofNat_ne_zero.mpr (hpos hn).ne'
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr (hpos hn).ne')

theorem differencePairs_card_le (P : Polynomial ℤ) (A : Finset ℤ) (u : ℤ)
    (hdegree : 2 ≤ P.natDegree) (hu : u ≠ 0) :
    (differencePairs P A u).card ≤ 2 * P.natDegree * u.natAbs.divisors.card := by
  classical
  let B := signedDivisors u
  let R (h : ℤ) := (differencePolynomial P h u).roots.toFinset
  let f (x : ℤ × ℤ) : Σ _ : ℤ, ℤ := ⟨x.2-x.1, x.1⟩
  have hmaps (x : ℤ × ℤ) (hx : x ∈ differencePairs P A u) : f x ∈ B.sigma R := by
    rcases x with ⟨b,d⟩
    have hd := (mem_filter.mp hx).2
    change P.eval d - P.eval b = u at hd
    have hdvd : d-b ∣ u := hd ▸ Polynomial.sub_dvd_eval_sub d b P
    have hmem : d-b ∈ B := signedDivisors_mem hu hdvd
    have hne := differencePolynomial_ne_zero P (d-b) u hdegree (signedDivisors_ne_zero hmem)
    apply Finset.mem_sigma.mpr
    refine ⟨hmem, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)⟩
    change (differencePolynomial P (d-b) u).eval b = 0
    rw [differencePolynomial_eval, show b+(d-b)=d by omega, hd, sub_self]
  have hf : Set.InjOn f (↑(differencePairs P A u) : Set (ℤ × ℤ)) := by
    intro x _ y _ h
    have h1 := congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h
    have h2 := congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h
    change x.1 = y.1 at h1
    change x.2-x.1 = y.2-y.1 at h2
    exact Prod.ext h1 (by omega)
  calc
    _ ≤ (B.sigma R).card := Finset.card_le_card_of_injOn f hmaps hf
    _ = ∑ h ∈ B, (R h).card := Finset.card_sigma _ _
    _ ≤ ∑ _h ∈ B, P.natDegree := by
      apply Finset.sum_le_sum
      intro h _
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (differencePolynomial_natDegree_le P h u))
    _ = B.card * P.natDegree := by simp
    _ ≤ (2*u.natAbs.divisors.card) * P.natDegree :=
      Nat.mul_le_mul_right _ (signedDivisors_card u)
    _ = _ := by ring

theorem evalFiber_card_le (P : Polynomial ℤ) (A : Finset ℤ) (v : ℤ)
    (hdegree : 0 < P.natDegree) :
    (A.filter fun x => P.eval x = v).card ≤ P.natDegree := by
  let Q := P - Polynomial.C v
  have hn : Q ≠ 0 := by
    intro h
    have he : P = Polynomial.C v := sub_eq_zero.mp h
    rw [he, Polynomial.natDegree_C] at hdegree
    exact (lt_irrefl _ hdegree)
  have hQdeg : Q.natDegree ≤ P.natDegree := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hsub : (A.filter fun x => P.eval x = v) ⊆ Q.roots.toFinset := by
    intro x hx
    have hxv := (Finset.mem_filter.mp hx).2
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hn).mpr
    change (P - Polynomial.C v).eval x = 0
    simp [hxv]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hQdeg))

theorem differencePairs_zero_le (P : Polynomial ℤ) (A : Finset ℤ)
    (hdegree : 0 < P.natDegree) :
    (differencePairs P A 0).card ≤ A.card * P.natDegree := by
  let T (b : ℤ) := A.filter fun d => P.eval d = P.eval b
  let f (x : ℤ × ℤ) : Σ _ : ℤ, ℤ := ⟨x.1,x.2⟩
  have hm (x : ℤ × ℤ) (hx : x ∈ differencePairs P A 0) : f x ∈ A.sigma T := by
    have h := Finset.mem_filter.mp hx
    obtain ⟨hb, hd⟩ := Finset.mem_product.mp h.1
    exact Finset.mem_sigma.mpr ⟨hb, Finset.mem_filter.mpr ⟨hd, sub_eq_zero.mp h.2⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h)
      (congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h)
  calc
    _ ≤ (A.sigma T).card := Finset.card_le_card_of_injOn f hm hi.injOn
    _ = ∑ b ∈ A, (T b).card := Finset.card_sigma _ _
    _ ≤ ∑ _b ∈ A, P.natDegree :=
      Finset.sum_le_sum fun b _ => evalFiber_card_le P A (P.eval b) hdegree
    _ = _ := by simp

end TripleIntegerDifference



namespace TripleIntegerSize

open Finset

noncomputable def coefficientBound (P : Polynomial ℤ) : ℝ :=
  2 * (1 + ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|)

theorem coefficientBound_pos (P : Polynomial ℤ) : 0 < coefficientBound P := by
  unfold coefficientBound
  positivity

private theorem eval_magnitude (P : Polynomial ℤ) (M a : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) :
    |(((P.eval (a : ℤ) : ℤ) : ℝ))| ≤
      (∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|) * (M : ℝ)^P.natDegree := by
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have haR : (a : ℝ) ≤ M := by exact_mod_cast ha
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  calc
    |∑ i ∈ range (P.natDegree+1), (P.coeff i : ℝ) * (a : ℝ)^i|
      ≤ ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ) * (a : ℝ)^i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)| * (M : ℝ)^P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ)^i)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.cast_nonneg a) haR i).trans
          (pow_le_pow_right₀ hMR (by simpa using mem_range.mp hi))) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]

theorem natAbs_eval_sub_le (P : Polynomial ℤ) (M a c : ℕ)
    (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M) :
    ((P.eval (a : ℤ) - P.eval (c : ℤ)).natAbs : ℝ) ≤
      coefficientBound P * (M : ℝ)^P.natDegree := by
  let S : ℝ := ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|
  have haMag : |(((P.eval (a : ℤ) : ℤ) : ℝ))| ≤ S * (M : ℝ)^P.natDegree := eval_magnitude P M a hM ha
  have hcMag : |(((P.eval (c : ℤ) : ℤ) : ℝ))| ≤ S * (M : ℝ)^P.natDegree := eval_magnitude P M c hM hc
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  calc
    _ ≤ |(((P.eval (a : ℤ) : ℤ) : ℝ))| + |(((P.eval (c : ℤ) : ℤ) : ℝ))| := abs_sub _ _
    _ ≤ S * (M : ℝ)^P.natDegree + S * (M : ℝ)^P.natDegree := add_le_add haMag hcMag
    _ ≤ _ := by
      change _ ≤ 2*(1+S) * (M : ℝ)^P.natDegree
      nlinarith only [show 0 ≤ (M : ℝ)^P.natDegree by positivity]

theorem rpow_natAbs_eval_sub_le (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (ε : ℝ) (hε : 0 < ε) (M a c : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M) :
    ((P.eval (a : ℤ) - P.eval (c : ℤ)).natAbs : ℝ)^(ε/(P.natDegree : ℝ)) ≤
      (coefficientBound P)^(ε/(P.natDegree : ℝ)) * (M : ℝ)^ε := by
  have hD : 0 < (P.natDegree : ℝ) := by exact_mod_cast hP
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 ≤ δ := div_nonneg hε.le hD.le
  change _ ^ δ ≤ (coefficientBound P)^δ * (M : ℝ)^ε
  calc
    _ ≤ (coefficientBound P * (M : ℝ)^P.natDegree)^δ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (natAbs_eval_sub_le P M a c hM ha hc) hδ
    _ = _ := by
      rw [Real.mul_rpow (coefficientBound_pos P).le (by positivity)]
      congr 1
      rw [← Real.rpow_natCast_mul (by positivity)]
      congr 1
      dsimp [δ]
      field_simp

end TripleIntegerSize



namespace TripleIntegerSupport

open Finset Polynomial

/-- View the finite natural support inside the integer polynomial domain. -/
def liftSupport (A : Finset ℕ) : Finset ℤ :=
  A.map ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

theorem mem_liftSupport {A : Finset ℕ} {z : ℤ} :
    z ∈ liftSupport A ↔ ∃ a ∈ A, (a : ℤ) = z :=
  mem_map

theorem liftSupport_card (A : Finset ℕ) : (liftSupport A).card = A.card :=
  card_map _
end TripleIntegerSupport


/- Elementary divisor bound for the nonzero polynomial differences.
Only small primes use a uniform constant in this estimate. -/
namespace TripleIntegerDivisors
open Finset Filter

private theorem powerProduct (s : Finset ℕ) (a : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ s, ((p : ℝ) ^ δ) ^ a p) =
      ((↑(∏ p ∈ s, p ^ a p) : ℝ) ^ δ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, prod_insert hp, ih, Nat.cast_mul, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity),
      mul_comm δ]

private theorem smallExponent {b : ℝ} (hb : 1 < b) (r : ℕ) :
    (r : ℝ) + 1 ≤ (1 + (b-1)⁻¹) * b ^ r := by
  have h₁ : 1 + (r : ℝ) * (b - 1) ≤ b ^ r := by
    simpa only [show 1 + (b-1) = b by ring] using one_add_mul_le_pow (a := b-1) (by linarith) r
  have h₂ : (r : ℝ) ≤ (b-1)⁻¹ * b ^ r := by
    rw [le_inv_mul_iff₀ (by linarith : 0 < b-1)]
    linarith
  rw [add_mul, one_mul]
  linarith [one_le_pow₀ hb.le (n := r)]

theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ δ := by
  let b : ℝ := 2 ^ δ
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hδ
  let B := 1 + (b - 1)⁻¹
  have hB : 1 ≤ B := le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr hb.le))
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2))
  refine ⟨B ^ k, lt_of_lt_of_le zero_lt_one (one_le_pow₀ hB), fun n hn => ?_⟩
  let S := n.primeFactors
  let a := n.factorization
  have point (p : ℕ) (hp : p ∈ S) :
      (a p : ℝ) + 1 ≤ (if p < k then B else 1) * ((p : ℝ) ^ δ) ^ a p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split
    · exact (smallExponent hb (a p)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity)
            (Real.rpow_le_rpow (by norm_num) hp2 hδ.le) _) (zero_le_one.trans hB))
    · rename_i hpk
      rw [one_mul]
      have hδp : (2 : ℝ) ≤ (p : ℝ) ^ δ := hk p (le_of_not_gt hpk)
      have h : (a p : ℝ)+1 ≤ (2 : ℝ)^a p := by exact_mod_cast (Nat.lt_two_pow_self (n := a p))
      exact h.trans (pow_le_pow_left₀ (by norm_num) hδp _)
  have count : (S.filter (· < k)).card ≤ k := by
    simpa only [card_range] using card_le_card
      (show S.filter (· < k) ⊆ range k from fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have constants : (∏ p ∈ S, if p < k then B else 1) ≤ B ^ k := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    exact pow_le_pow_right₀ hB count
  have identity : (∏ p ∈ S, p ^ a p) = n :=
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  push_cast
  refine (Finset.prod_le_prod₀ (s := S) (f := fun p => (a p : ℝ) + 1) (fun i _ => by positivity) point).trans ?_
  rw [prod_mul_distrib, powerProduct, identity]
  exact mul_le_mul_of_nonneg_right constants (by positivity)

end TripleIntegerDivisors

-- FrozenNames
section
namespace FrozenDisjointTargets
def Six : Prop := by
  classical
  exact ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    let weight := fun x : Fin 3 → (↥A) => ∑ j : Fin 3, P.eval ((x j : ℕ) : ℤ)
    (((Finset.univ : Finset ((Fin 3 → (↥A)) × (Fin 3 → (↥A)))).filter (fun z => weight z.1 = weight z.2)).card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^3

end FrozenDisjointTargets
end

-- ShortChord
section
namespace PolynomialChordEnergy

open Finset
open scoped Pointwise

variable {X : Type*} [Fintype X]

abbrev Chord (X : Type*) := X × X
abbrev Three (X : Type*) := Chord X × Chord X × Chord X

def delta (f : X → ℤ) (c : Chord X) := f c.1 - f c.2

def fiber (f : X → ℤ) (k : ℤ) := (univ : Finset (Chord X)).filter fun c => delta f c = k
def r (f : X → ℤ) (k : ℤ) := (fiber f k).card
end PolynomialChordEnergy
end

-- ShortSlices
section
namespace PolynomialOutputSlices

open Finset

variable {A K I : Type*} [Fintype A] [Fintype K] [Fintype I]

def frequency (f : I → ℤ) (n : ℤ) : ℕ := (univ.filter fun i => f i = n).card

def crossDifference (f : A → ℤ) (g : K → ℤ) (n : ℤ) : ℕ :=
  frequency (fun p : K × A => g p.1 - f p.2) n
end PolynomialOutputSlices
namespace PolynomialOutputSlices

open Finset TripleIntegerDifference TripleIntegerSize TripleIntegerSupport

def evalOn (P : Polynomial ℤ) (A : Finset ℕ) (a : ↥A) : ℤ := P.eval ((a : ℕ) : ℤ)

theorem evalOn_frequency_le (P : Polynomial ℤ) (hd : 0 < P.natDegree) (A : Finset ℕ) (n : ℤ) :
    frequency (evalOn P A) n ≤ P.natDegree := by
  apply le_trans _ (evalFiber_card_le P (liftSupport A) n hd)
  let emb := fun a : ↥A => ((a : ℕ) : ℤ)
  apply Finset.card_le_card_of_injOn emb
  · intro a ha
    exact Finset.mem_filter.mpr ⟨mem_liftSupport.mpr ⟨(a : ℕ), a.property, rfl⟩,
      (Finset.mem_filter.mp ha).2⟩
  · intro a _ b _ h
    exact Subtype.ext (Int.ofNat.inj h)

theorem crossDifference_le_ambient (P : Polynomial ℤ) (A K B : Finset ℕ)
    (hA : A ⊆ B) (hK : K ⊆ B) (n : ℤ) :
    crossDifference (evalOn P A) (evalOn P K) n ≤ (differencePairs P (liftSupport B) n).card := by
  let emb := fun p : ↥K × ↥A => (((p.2 : ℕ) : ℤ), ((p.1 : ℕ) : ℤ))
  apply Finset.card_le_card_of_injOn emb
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_liftSupport.mpr ⟨_, hA p.2.property, rfl⟩, mem_liftSupport.mpr ⟨_,hK p.1.property,rfl⟩⟩,
      (Finset.mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Prod.ext (Subtype.ext (Int.ofNat.inj (congrArg Prod.snd h)))
      (Subtype.ext (Int.ofNat.inj (congrArg Prod.fst h)))

theorem polynomial_cross_difference_bound (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ K ⊆ Finset.Icc 1 M,
      ∀ n : ℤ, n ≠ 0 → (crossDifference (evalOn P A) (evalOn P K) n : ℝ) ≤ B*(M : ℝ)^η := by
  classical
  let d : ℝ := P.natDegree
  have hdpos : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < P.natDegree)
  let δ := η/d
  have hδ : 0 < δ := div_pos hη hdpos
  obtain ⟨C, hC, divs⟩ := TripleIntegerDivisors.divisor_bound hδ
  have hcoef := coefficientBound_pos P
  refine ⟨2*d*C*(coefficientBound P)^δ, by positivity, fun M hM A hA K hK n hn => ?_⟩
  by_cases attained : ∃ p : ↥K × ↥A, evalOn P K p.1 - evalOn P A p.2 = n
  · obtain ⟨p, he⟩ := attained
    have mag : (n.natAbs : ℝ)^δ ≤ (coefficientBound P)^δ * (M : ℝ)^η := by
      rw [← he]
      exact rpow_natAbs_eval_sub_le P (by omega) η hη M (p.1 : ℕ) (p.2 : ℕ) (by omega)
        (Finset.mem_Icc.mp (hK p.1.property)).2 (Finset.mem_Icc.mp (hA p.2.property)).2
    have cnt := (crossDifference_le_ambient P A K (Finset.Icc 1 M) hA hK n).trans
      (differencePairs_card_le P _ n hd hn)
    calc
      _ ≤ 2*d*(n.natAbs.divisors.card : ℝ) := by dsimp [d]; exact_mod_cast cnt
      _ ≤ 2*d*(C*(n.natAbs : ℝ)^δ) := by gcongr; exact divs _ (Int.natAbs_pos.mpr hn)
      _ ≤ 2*d*(C*((coefficientBound P)^δ*(M : ℝ)^η)) := by gcongr
      _ = _ := by ring
  · have empty : crossDifference (evalOn P A) (evalOn P K) n = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => attained ⟨p,(Finset.mem_filter.mp hp).2⟩)
    rw [empty, Nat.cast_zero]
    positivity
end PolynomialOutputSlices
end

-- ShortShapes
section
namespace JointMomentShapes
open Finset PolynomialOutputSlices
abbrev Tuples (n : ℕ) (X : Type*) := (Fin n → X) × (Fin n → X)
def pinnedThree {X : Type*} (f : X → ℤ) (p : Fin 3 → X) := f (p 0)+f (p 1)-f (p 2)
def pairs (P : Polynomial ℤ) (A : Finset ℕ) (n : ℕ) :=
  (univ : Finset (Tuples n ↥A)).filter fun z =>
    (∑ i, evalOn P A (z.1 i))=∑ i, evalOn P A (z.2 i)
end JointMomentShapes
end

-- ShortMixedImage
section
namespace PolynomialMixedImage

open Finset PolynomialChordEnergy PolynomialOutputSlices TripleIntegerDifference

abbrev Triple (X : Type*) := X × X × X
def mixed {X : Type*} (f : X → ℤ) (p : Triple X) := f p.1 + f p.2.1 - f p.2.2
private theorem count_by {U V : Type*} (F : Finset U) (T : Finset V) (k : U → V)
    [DecidableEq V] (maps : (F:Set U).MapsTo k ↑T) (B : ℕ)
    (bound : ∀ v ∈ T, (F.filter (fun u => k u=v)).card ≤ B) : F.card ≤ T.card*B := by
  rw [card_eq_sum_card_fiberwise maps]
  simpa using sum_le_sum bound
def mixedFiber {X : Type*} [Fintype X] (f : X → ℤ) (m : ℤ) :=
  (univ : Finset (Triple X)).filter fun p => mixed f p=m

private theorem mixed_fiber_le {X : Type*} [Fintype X] (f : X → ℤ) (m : ℤ) (D d : ℕ)
    (diff : ∀ n : ℤ, n≠0 → r f n≤D)
    (values : ∀ n, frequency f n≤d) (zero : r f 0≤Fintype.card X*d) :
    (mixedFiber f m).card ≤ Fintype.card X*(D+d^2) := by
  classical
  let S := mixedFiber f m
  let same := S.filter (fun p => f p.1=m)
  let other := S.filter (fun p => f p.1≠m)
  have part : same.card+other.card=S.card := card_filter_add_card_filter_not _
  have inc : same ⊆ (univ.filter (fun a => f a=m)) ×ˢ fiber f 0 := by
    intro p hp
    have ⟨hs,ha⟩ := mem_filter.mp hp
    have h := (mem_filter.mp hs).2
    change f p.1+f p.2.1-f p.2.2=m at h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,by
      dsimp [delta]; omega⟩⟩
  have hs : same.card≤d*(Fintype.card X*d) :=
    (card_le_card inc).trans (by rw [card_product]; exact Nat.mul_le_mul (values m) zero)
  have ho : other.card≤Fintype.card X*D := by
    apply (count_by other univ Prod.fst (fun _ _ => mem_univ _) D ?_).trans_eq
    · simp
    · intro a _
      by_cases he : f a=m
      · have empty : (other.filter (fun p => p.1=a))=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro p hp
          obtain ⟨hr,ha⟩ := mem_filter.mp hp
          exact (mem_filter.mp hr).2 (ha ▸ he)
        simp [empty]
      apply le_trans _ (diff (m-f a) (sub_ne_zero.mpr (Ne.symm he)))
      apply card_le_card_of_injOn Prod.snd
      · intro p hp
        obtain ⟨hr,ha⟩ := mem_filter.mp hp
        have h := (mem_filter.mp (mem_filter.mp hr).1).2
        change f p.1+f p.2.1-f p.2.2=m at h
        rw [ha] at h
        exact mem_filter.mpr ⟨mem_univ _,by dsimp [delta]; omega⟩
      · intro p hp q hq h
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
  change S.card≤_
  rw [←part]
  exact (Nat.add_le_add hs ho).trans_eq (by ring)
open TripleIntegerSupport

theorem caps (P : Polynomial ℤ) (hd : 2≤P.natDegree) (θ : ℝ) (hθ : 0<θ) :
    ∃ U : ℝ, 0<U ∧ ∀ M : ℕ, 2≤M → ∀ A⊆Icc 1 M,
      ∃ B : ℕ, ((B:ℝ)≤U*(M:ℝ)^θ*(A.card:ℝ)) ∧
        (∀ m, (mixedFiber (evalOn P A) m).card≤B) := by
  classical
  let d : ℝ := P.natDegree
  obtain ⟨C,hC,diffs⟩ := polynomial_cross_difference_bound P hd θ hθ
  refine ⟨C+d^2,by positivity,fun M hM A hA => ?_⟩
  let R := (M:ℝ)^θ
  have mp : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
  have rp : 0<R := Real.rpow_pos_of_pos mp _
  have r1 : 1≤R := Real.one_le_rpow (by exact_mod_cast (by omega : 1≤M)) hθ.le
  let f := evalOn P A
  let D := ⌊C*R⌋₊
  refine ⟨A.card*(D+P.natDegree^2),?_,?_⟩
  · have bd : (D:ℝ)≤C*R := Nat.floor_le (by positivity)
    have bd' := le_mul_of_one_le_right (sq_nonneg d) r1
    push_cast
    change (A.card:ℝ)*((D:ℝ)+d^2)≤(C+d^2)*R*A.card
    rw [mul_comm (A.card:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith only [bd,bd']
  · have z := (crossDifference_le_ambient P A A A Subset.rfl Subset.rfl 0).trans
        (differencePairs_zero_le P (liftSupport A) (by omega))
    rw [liftSupport_card] at z
    intro m
    simpa only [Fintype.card_coe] using mixed_fiber_le f m D P.natDegree
      (fun n hn => Nat.le_floor (diffs M hM A hA A hA n hn))
      (evalOn_frequency_le P (by omega) A) (by rw [Fintype.card_coe]; exact z)
end PolynomialMixedImage
end

-- CollisionMixedException
section
namespace CollisionMixedException
open Polynomial Finset JointMomentShapes PolynomialOutputSlices

abbrev Triple (A : Finset ℕ) := Fin 3 → ↥A

def mix (P : ℤ[X]) {A : Finset ℕ} (x : Triple A) : ℤ :=
  pinnedThree (evalOn P A) x

private def switch (A : Finset ℕ) : Tuples 3 ↥A ≃ Triple A × Triple A where
  toFun z := (![z.1 0,z.1 1,z.2 2], ![z.2 0,z.2 1,z.1 2])
  invFun z := (![z.1 0,z.1 1,z.2 2], ![z.2 0,z.2 1,z.1 2])
  left_inv z := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv z := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private theorem count (P : ℤ[X]) (A : Finset ℕ) :
    (pairs P A 3).card =
      ((univ : Finset (Triple A × Triple A)).filter
        (fun z => mix P z.1=mix P z.2)).card := by
  apply card_equiv (switch A)
  intro z
  simp only [pairs,mem_filter,mem_univ,true_and,Fin.sum_univ_three]
  let f := evalOn P A
  change (f (z.1 0)+f (z.1 1)+f (z.1 2)=f (z.2 0)+f (z.2 1)+f (z.2 2)) ↔
    f (z.1 0)+f (z.1 1)-f (z.2 2)=f (z.2 0)+f (z.2 1)-f (z.1 2)
  omega

private theorem group {X Y : Type*} [DecidableEq Y] (S : Finset X) (T : Finset Y)
    (f : X → Y) (maps : (S : Set X).MapsTo f ↑T) (K : ℝ)
    (cap : ∀ y∈T, ((S.filter (fun x => f x=y)).card:ℝ) ≤ K) :
    (S.card:ℝ) ≤ T.card*K := by
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum cap

theorem bound (P : ℤ[X]) (A : Finset ℕ) (bad : Finset (Triple A))
    (L : ℕ) (K D : ℝ) (hD : 0≤D)
    (small : bad.card ≤ L*A.card^2)
    (good : ∀ n : ℤ, (((univ : Finset (Triple A)).filter
      (fun x => x∉bad ∧ mix P x=n)).card:ℝ) ≤ K)
    (full : ∀ n : ℤ, (((univ : Finset (Triple A)).filter
      (fun x => mix P x=n)).card:ℝ) ≤ D*A.card) :
    ((pairs P A 3).card:ℝ) ≤ (K+L*D)*(A.card:ℝ)^3 := by
  let S := (univ : Finset (Triple A × Triple A)).filter (fun z => mix P z.1=mix P z.2)
  let B := S.filter (fun z => z.1∈bad)
  let G := S.filter (fun z => z.1∉bad)
  have split : B.card+G.card=S.card := card_filter_add_card_filter_not _
  have b : (B.card:ℝ) ≤ bad.card*(D*A.card) := by
    apply group B bad Prod.fst (fun _ hz => (mem_filter.mp hz).2)
    intro x _
    apply le_trans _ (full (mix P x))
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hb,hx⟩ := mem_filter.mp hz
      have eq := (mem_filter.mp (mem_filter.mp hb).1).2
      exact mem_filter.mpr ⟨mem_univ _,eq.symm.trans (congrArg (mix P) hx)⟩
    · intro z hz w hw h
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) h
  have g : (G.card:ℝ) ≤ (A.card:ℝ)^3*K := by
    have card : ((univ : Finset (Triple A)).card:ℝ)=(A.card:ℝ)^3 := by
      simp [Triple]
    rw [←card]
    apply group G univ Prod.snd (fun _ _ => mem_univ _)
    intro x _
    apply le_trans _ (good (mix P x))
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨hg,hx⟩ := mem_filter.mp hz
      obtain ⟨hs,notbad⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨mem_univ _,notbad,(mem_filter.mp hs).2.trans (congrArg (mix P) hx)⟩
    · intro z hz w hw h
      exact Prod.ext h ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
  have le : (bad.card:ℝ) ≤ L*(A.card:ℝ)^2 := by exact_mod_cast small
  rw [count,←split,Nat.cast_add]
  apply (add_le_add (b.trans (mul_le_mul_of_nonneg_right le (by positivity))) g).trans_eq
  ring

theorem uniform (P : ℤ[X]) (hd : 3≤P.natDegree) (ε : ℝ) (he : 0<ε) :
    ∃ D : ℝ, 0<D ∧ ∀ M : ℕ, 2≤M → ∀ A⊆Icc 1 M, ∀ bad : Finset (Triple A),
      ∀ (L : ℕ) (K : ℝ), bad.card ≤ L*A.card^2 →
      (∀ n : ℤ, (((univ : Finset (Triple A)).filter
        (fun x => x∉bad ∧ mix P x=n)).card:ℝ) ≤ K) →
      ((pairs P A 3).card:ℝ) ≤ (K+L*D*(M:ℝ)^ε)*(A.card:ℝ)^3 := by
  obtain ⟨D,hd',caps⟩ := PolynomialMixedImage.caps P (by omega) ε he
  refine ⟨D,hd',fun M hm A ha bad L K small good => ?_⟩
  obtain ⟨B,hb,cap⟩ := caps M hm A ha
  rw [mul_assoc (L:ℝ) D]
  apply bound P A bad L K (D*(M:ℝ)^ε) (by positivity) small good
  intro n
  apply le_trans _ hb
  apply Nat.cast_le.mpr
  apply le_trans _ (cap n)
  apply card_le_card_of_injOn (fun x : Triple A => (x 0,x 1,x 2))
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x _ y _ h
    have h0 := (Prod.mk.inj h).1
    obtain ⟨h1,h2⟩ := Prod.mk.inj (Prod.mk.inj h).2
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

end CollisionMixedException
end

-- CollisionExceptionGrid
section
namespace CollisionExceptionGrid
open Finset
open scoped NNRat

def point {A : Finset ℕ} (x : Fin 3 → ↥A) : Fin 3 → ℚ := fun i => (x i).val

noncomputable def bad (A : Finset ℕ) (G : MvPolynomial (Fin 3) ℚ) :=
  (univ : Finset (Fin 3 → ↥A)).filter (fun x => MvPolynomial.eval (point x) G=0)

theorem count (A : Finset ℕ) (G : MvPolynomial (Fin 3) ℚ) (ne : G≠0) :
    (bad A G).card ≤ G.totalDegree*A.card^2 := by
  let V := A.image (fun x : ℕ => (x:ℚ))
  let Z := (Fintype.piFinset (fun _ : Fin 3 => V)).filter (fun x => MvPolynomial.eval x G=0)
  have size : V.card=A.card := card_image_of_injective A Nat.cast_injective
  have inj : Function.Injective (@point A) := by
    intro x y h
    funext i
    apply Subtype.ext
    exact Nat.cast_injective (R:=ℚ) (congrFun h i)
  have sub : (bad A G).image point ⊆ Z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
      mem_image.mpr ⟨(x i).val,(x i).property,rfl⟩),(mem_filter.mp hx).2⟩
  rw [←card_image_of_injective _ inj]
  apply (card_le_card sub).trans
  rw [←size]
  have z := MvPolynomial.schwartz_zippel_totalDegree ne V
  change (Z.card:ℚ≥0)/(V.card:ℚ≥0)^(2+1) ≤ (G.totalDegree:ℚ≥0)/V.card at z
  by_cases empty : V=∅
  · simp [Z,empty]
  have pos : (0:ℚ≥0)<V.card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  rw [div_le_div_iff₀ (pow_pos pos _) pos,pow_succ,mul_left_comm (G.totalDegree:ℚ≥0),
    ←mul_assoc] at z
  have bound := (mul_le_mul_iff_left₀ pos).mp z
  rw [mul_comm _ (G.totalDegree:ℚ≥0)] at bound
  exact_mod_cast bound

end CollisionExceptionGrid
end

-- BLAvoid
section
namespace BLAvoid
open MvPolynomial Filter

variable {X B σ : Type}

def Bound (f : X → B) (good : X → Prop) (k : ℕ) : Prop :=
  ∀ b, ∃ T : Finset X, T.card ≤ k ∧ ∀ x, f x = b → good x → x ∈ T

theorem sample (n : ℕ) (P : X → Prop)
    (grow : ∀ T : Finset X, T.card < n → ∃ x, P x ∧ x ∉ T) :
    ∃ u : Fin n → X, Function.Injective u ∧ ∀ j, P (u j) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, Function.injective_of_subsingleton _, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨u,inj,h⟩ := ih (fun T hT => grow T (by omega))
    obtain ⟨x,hx,fresh⟩ := grow (Finset.univ.image u) (by
      simpa using (Finset.card_image_le (f := u) (s := Finset.univ)).trans_lt
        (by simp : (Finset.univ : Finset (Fin n)).card < n+1))
    have ne : x ∉ Set.range u := by
      rintro ⟨i,hi⟩
      exact fresh (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
    refine ⟨Fin.cons x u, Fin.cons_injective_of_injective ne inj, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact hx
    | succ j => simpa using h j

theorem many (f : X → B) (good : X → Prop) (k : ℕ)
    (h : ¬ Bound f good k) :
    ∃ u : ℕ → X, (∀ i j, f (u i) = f (u j)) ∧
      (∀ i, good (u i)) ∧ ∀ i j, i ≤ k → j ≤ k → u i = u j → i = j := by
  classical
  unfold Bound at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨v,hv,ok⟩ := sample (k+1) (fun x => f x = b ∧ good x) (by
    intro T hT
    obtain ⟨x,e,y,z⟩ := hb T (by omega)
    exact ⟨x,⟨e,y⟩,z⟩)
  let index (i : ℕ) : Fin (k+1) := ⟨min i k,by omega⟩
  refine ⟨fun i => v (index i),fun i j => (ok _).1.trans (ok _).1.symm,fun i => (ok _).2,?_⟩
  intro i j hi hj he
  have : min i k = min j k := congrArg Fin.val (hv he)
  omega

abbrev Test (σ : Type) := {g : MvPolynomial σ ℚ // g ≠ 0}
abbrev Stage (σ : Type) := ℕ × Finset (Test σ)

def Unbounded (f : X → B) (coord : X → σ → ℚ) : Prop :=
  ∀ g : MvPolynomial σ ℚ, g ≠ 0 → ∀ k : ℕ, ¬ Bound f (fun x => eval (coord x) g ≠ 0) k

theorem rows (f : X → B) (coord : X → σ → ℚ) (h : Unbounded f coord) :
    ∃ (l : Ultrafilter (Stage σ)) (a : ℕ → Stage σ → X),
      (∀ i j s, f (a i s) = f (a j s)) ∧
      (∀ i j, i ≠ j → ∀ᶠ s in (l : Filter (Stage σ)), a i s ≠ a j s) ∧
      ∀ i (g : MvPolynomial σ ℚ), g ≠ 0 →
        ∀ᶠ s in (l : Filter (Stage σ)), eval (coord (a i s)) g ≠ 0 := by
  classical
  let g (s : Stage σ) := ∏ p ∈ s.2, p.val
  have hn (s : Stage σ) : g s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => p.2)
  choose u same good inj using fun s : Stage σ => many f _ s.1 (h _ (hn s) s.1)
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter (Stage σ))
  refine ⟨l,fun i s => u s i,fun i j s => same s i j,?_,?_⟩
  · intro i j hij
    refine ((eventually_ge_atTop ((max i j,∅) : Stage σ)).filter_mono hl).mono ?_
    intro s hs e
    have hmax : max i j ≤ s.1 := hs.1
    exact hij (inj s i j (by omega) (by omega) e)
  · intro i p hp
    let t : Test σ := ⟨p,hp⟩
    refine ((eventually_ge_atTop ((0,{t}) : Stage σ)).filter_mono hl).mono ?_
    intro s hs
    have hmem : t ∈ s.2 := (show ({t} : Finset (Test σ)) ⊆ s.2 from hs.2) (by simp)
    have haveAll := good s i
    simp only [g, map_prod, ne_eq, Finset.prod_eq_zero_iff] at haveAll
    exact fun hu => haveAll ⟨t,hmem,hu⟩

end BLAvoid
end

-- BLBadLevel
section
namespace BLBadLevel
open Polynomial

variable {R K : Type} [CommRing R] [IsDomain R] [CharZero R]
  [Field K] [Algebra R K]
noncomputable def mix (P : ℤ[X]) (x : Fin 3 → K) : K :=
  aeval (x 0) P + aeval (x 1) P - aeval (x 2) P

omit [CharZero R] in
theorem algebraic_apply (P : ℤ[X]) {y : K} (h : IsAlgebraic R y) :
    IsAlgebraic R (aeval y P) := by
  rw [← aeval_map_algebraMap R]
  generalize P.map (algebraMap ℤ R) = Q
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
    exact (isAlgebraic_algebraMap a).mul (h.pow n)

theorem transcendental_apply (P : ℤ[X]) (hd : 0 < P.natDegree) {y : K}
    (h : Transcendental R y) : Transcendental R (aeval y P) := by
  rw [← aeval_map_algebraMap R]
  have hh : 0 < (P.map (algebraMap ℤ R)).natDegree := by
    rw [natDegree_map_eq_of_injective (f := algebraMap ℤ R) Int.cast_injective]
    exact hd
  exact h.aeval _ hh.ne' (mem_nonZeroDivisors_of_ne_zero
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hh)))

omit [IsDomain R] in
theorem critical (P : ℤ[X]) (hd : 0 < P.natDegree) {y : K}
    (h : aeval y (derivative P) = 0) : IsAlgebraic R y := by
  refine ⟨(derivative P).map (algebraMap ℤ R), ?_, ?_⟩
  · apply (map_ne_zero_iff (mapRingHom (algebraMap ℤ R))
      (Polynomial.map_injective _ (Int.cast_injective (α:=R)))).mpr
    exact mt derivative_eq_zero.mp hd.ne'
  · rwa [aeval_map_algebraMap]

theorem outside (P : ℤ[X]) (hd : 0 < P.natDegree) (x c y : Fin 3 → K)
    (h0 : Transcendental R (x 0)) (h1 : IsAlgebraic R (x 1)) (h2 : IsAlgebraic R (x 2))
    (hc : ∀ i, IsAlgebraic R (c i)) (e : mix P y = mix P x) :
    ∃ i, y i ≠ c i ∧ aeval (y i) (derivative P) ≠ 0 := by
  by_contra! bad
  have hy (i) : IsAlgebraic R (y i) := by
    by_cases he : y i = c i
    · rw [he]; exact hc i
    · exact critical P hd (bad i he)
  have hm : IsAlgebraic R (mix P y) :=
    ((algebraic_apply P (hy 0)).add (algebraic_apply P (hy 1))).sub (algebraic_apply P (hy 2))
  rw [e, mix] at hm
  have hs := (hm.add (algebraic_apply P h2)).sub (algebraic_apply P h1)
  rw [sub_add_cancel, add_sub_cancel_right] at hs
  exact transcendental_apply P hd h0 hs

end BLBadLevel
end

-- BLPower
section
namespace BLPower
open Finset MvPolynomial CollisionMixedException CollisionExceptionGrid
open FrozenDisjointTargets Filter
abbrev Coord := Fin 3 → ℚ
abbrev Stage := BLAvoid.Stage (Fin 3)
abbrev Test := BLAvoid.Test (Fin 3)

noncomputable def good (P : Polynomial ℤ) (A : Finset ℕ)
    (g : MvPolynomial (Fin 3) ℚ) (n : ℤ) :=
  (univ : Finset (Triple A)).filter (fun x => x ∉ bad A g ∧ mix P x = n)

theorem power (d : ℕ) (hd : 0 < d) (ε : ℝ) (he : 1 ≤ ε*d)
    (m M : ℕ) (hm : 2 ≤ M) (h : m^d < M) : (m : ℝ) ≤ (M:ℝ)^ε := by
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  have H : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  rw [←Real.rpow_mul_natCast (by positivity)]
  calc
    _ ≤ (M:ℝ) := by exact_mod_cast h.le
    _ = (M:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le H he

theorem small {P : Polynomial ℤ} {A : Finset ℕ} {g : MvPolynomial (Fin 3) ℚ}
    {n : ℤ} {M : ℕ} (ha : A ⊆ Icc 1 M) : (good P A g n).card ≤ M^3 := by
  apply (card_filter_le _ _).trans
  have hc : A.card ≤ M := (card_le_card ha).trans (by simp)
  simpa [Triple] using Nat.pow_le_pow_left hc 3

def Subpower (P : Polynomial ℤ) (d : ℕ) : Prop :=
  ∃ (b : ℕ) (g : Test), ∀ M : ℕ, 2 ≤ M → b < M →
    ∀ A ⊆ Icc 1 M, ∀ n : ℤ, (good P A g.1 n).card ^ d < M

theorem six (h : ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ d : ℕ, 0 < d → Subpower P d) :
    Six := by
  intro P hd ε he
  obtain ⟨d,hde⟩ := exists_nat_gt (1/ε)
  have dpos : 0 < d := by exact_mod_cast (show (0:ℝ) < d by exact lt_trans (by positivity) hde)
  have hedge : 1 ≤ ε * (d:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hde |>.le
  obtain ⟨b,g,hb⟩ := h P hd d dpos
  obtain ⟨D,hD,remove⟩ := CollisionMixedException.uniform P hd ε he
  let C := (b:ℝ)^3+1
  refine ⟨C+(g.1.totalDegree:ℝ)*D,by unfold C; positivity,fun M hm A ha => ?_⟩
  have hM : 1 ≤ (M:ℝ)^ε :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) he.le
  have bound (n : ℤ) : ((good P A g.1 n).card:ℝ) ≤ C*(M:ℝ)^ε := by
    by_cases hbm : b < M
    · apply (power d dpos ε hedge _ M hm (hb M hm hbm A ha n)).trans
      exact le_mul_of_one_le_left (by positivity) (by unfold C; simp)
    · have H : (good P A g.1 n).card ≤ b^3 :=
        (small ha).trans (Nat.pow_le_pow_left (le_of_not_gt hbm) 3)
      have H' : ((good P A g.1 n).card:ℝ) ≤ (b:ℝ)^3 := by exact_mod_cast H
      exact H'.trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans
        (le_mul_of_one_le_right (by positivity) hM))
  apply (remove M hm A ha _ _ _ (CollisionExceptionGrid.count A _ g.2) bound).trans
  rw [add_mul C]

def Rows (P : Polynomial ℤ) (d : ℕ) (l : Ultrafilter Stage)
    (M : Stage → ℕ) (n : Stage → ℤ) (S : Stage → Finset Coord) : Prop :=
  Tendsto M (l : Filter Stage) atTop ∧
  (∀ i, 2 ≤ M i ∧ M i ≤ (S i).card ^ d) ∧
  (∀ i, ∀ x ∈ S i, BLBadLevel.mix P x = (n i : ℚ) ∧
    ∀ k, ∃ a : ℕ, 1 ≤ a ∧ a ≤ M i ∧ x k = (a : ℚ)) ∧
  ∀ p : Test, ∀ᶠ i in (l : Filter Stage), ∀ x ∈ S i, eval x p.1 ≠ 0

theorem cast_mix (P : Polynomial ℤ) {A : Finset ℕ} (x : Triple A) :
    BLBadLevel.mix P (point x) = (mix P x : ℚ) := by
  change _ = ((P.eval ((x 0).val:ℤ) + P.eval ((x 1).val:ℤ) - P.eval ((x 2).val:ℤ) : ℤ) : ℚ)
  have hh (i : Fin 3) : Polynomial.aeval (point x i) P = Int.cast (R:=ℚ) (P.eval ((x i).val:ℤ)) := by
    change _ = algebraMap ℤ ℚ (P.eval ((x i).val:ℤ))
    rw [←Polynomial.aeval_map_algebraMap ℚ]
    change (P.map (algebraMap ℤ ℚ)).eval (point x i) = _
    simp [point]
  simp only [BLBadLevel.mix, hh, Int.cast_add, Int.cast_sub]

theorem rows (P : Polynomial ℤ) (d : ℕ) (h : ¬Subpower P d) :
    ∃ l M n S, Rows P d l M n S := by
  classical
  let G (s : Stage) : Test := ⟨∏ p ∈ s.2, p.val,prod_ne_zero_iff.mpr (fun p _ => p.2)⟩
  unfold Subpower at h
  push Not at h
  choose M hm hbig A ha n hn using fun s : Stage => h s.1 (G s)
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter Stage)
  let S (s : Stage) := (good P (A s) (G s).val (n s)).image point
  refine ⟨l,M,n,S,?_,?_,?_,?_⟩
  · apply tendsto_atTop.2
    intro b
    refine ((eventually_ge_atTop ((b,∅) : Stage)).filter_mono hl).mono (fun s hs => ?_)
    exact le_trans hs.1 (hbig s).le
  · intro i
    refine ⟨hm i,?_⟩
    have hi : Function.Injective (@point (A i)) := by
      intro x y he
      funext k
      exact Subtype.ext (Nat.cast_injective (R:=ℚ) (congrFun he k))
    unfold S
    rw [card_image_of_injective _ hi]
    exact hn i
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine ⟨(cast_mix P y).trans (congrArg (Int.cast (R:=ℚ)) (mem_filter.mp hy).2.2), ?_⟩
    intro k
    obtain ⟨a,b⟩ := mem_Icc.mp (ha i (y k).property)
    exact ⟨_,a,b,rfl⟩
  · intro p
    refine ((eventually_ge_atTop ((0,{p}) : Stage)).filter_mono hl).mono ?_
    intro i hi x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have keep : eval (point y) (G i).val ≠ 0 :=
      fun e => (mem_filter.mp hy).2.1 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have mem : p ∈ i.2 := (show ({p} : Finset Test) ⊆ i.2 from hi.2) (by simp)
    simp only [G,map_prod,ne_eq,prod_eq_zero_iff] at keep
    exact fun e => keep ⟨p,mem,e⟩

theorem viaRows (exclude : ∀ P : Polynomial ℤ, 3 ≤ P.natDegree →
    ∀ d : ℕ, 0 < d → ∀ l M n S, ¬ Rows P d l M n S) : Six := by
  have res := six (fun P hd d hd' => by
    by_contra bad
    obtain ⟨l,M,n,S,h⟩ := rows P d bad
    exact exclude P hd d hd' l M n S h)
  exact res

end BLPower
end
