import Mathlib

/-!
Goldbach community proof, distributed under Apache-2.0.
Source revision a072e191a07007f91e275db3e3d1749b639c61e7 in CGandGameEngineLearner/goldbach-proofs.
Original file lean/Conjectures/Goldbach/PostgrhPolyaVinogradovBurgessShortChars/WeilLFunction.lean.
The module header has been adapted to this proof package.
-/

/-!
# Weil L-Function and Power-Sum Radius Lemma for Polynomial Character Sums

Over a prime field `F = ZMod q`, for a nontrivial character `χ'` of order `d' ≥ 2` and a
polynomial `f'(X) = ∏ a ∈ A, (X - a) ^ (e' a)` (not a `d'`-th power on `A`), this file
proves:
1. Polynomiality of the L-function `L(T)` of degree `< A.card` (via Lagrange interpolation).
2. Log-derivative relation `S_k = -∑ α ∈ αs, α ^ k` matching character sums over
   `GaloisField q k` with the reciprocal roots of `L(T)`.
3. Elementary ray-limit radius lemma: `‖S_{2k}‖ ≤ C * q ^ k` for all sufficiently large `k`
   forces `‖α‖ ≤ √q` for all reciprocal roots `α`, hence `‖S_1‖ ≤ (A.card - 1) * √q`.
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Polynomial Finset BigOperators
open scoped Classical IntermediateField

lemma multiset_norm_sum_le_card_mul (s : Multiset ℂ) {B : ℝ} (_hB : 0 ≤ B)
    (hs : ∀ x ∈ s, ‖x‖ ≤ B) : ‖s.sum‖ ≤ (s.card : ℝ) * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have ha : ‖a‖ ≤ B := hs a (Multiset.mem_cons_self a s)
    have ih' : ‖s.sum‖ ≤ (s.card : ℝ) * B := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hstep : ‖a‖ + ‖s.sum‖ ≤ (s.card : ℝ) * B + B := by linarith
    exact (norm_add_le _ _).trans hstep

lemma natDegree_pos_of_monic_irred {F : Type*} [Field F] {P : F[X]} (hm : P.Monic)
    (hi : Irreducible P) : 0 < P.natDegree := by
  by_contra h0
  have hd0 : P.natDegree = 0 := by omega
  have hlead : P.leadingCoeff = 1 := hm.leadingCoeff
  rw [← coeff_natDegree, hd0] at hlead
  have hP1 : P = 1 := by rw [eq_C_of_natDegree_eq_zero hd0, hlead, C_1]
  exact hi.not_isUnit (hP1 ▸ isUnit_one)

section MonicEquidistribution

lemma coeff_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

lemma eval_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Construct a monic polynomial of degree `n` over a ring `F` from its lower `n` coefficients. -/
def monicOfVec {F : Type*} [CommRing F] (n : ℕ) (v : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, C (v i) * X ^ (i : ℕ)

lemma monicOfVec_natDegree_low {F : Type*} [CommRing F] (n : ℕ) (v : Fin n → F) :
    (∑ i : Fin n, C (v i) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, degree_zero]
    exact WithBot.bot_lt_coe 0
  · refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
    intro i _
    exact (degree_C_mul_X_pow_le (i : ℕ) (v i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

lemma monicOfVec_monic {F : Type*} [CommRing F] [Nontrivial F] (n : ℕ) (v : Fin n → F) :
    (monicOfVec n v).Monic := by
  unfold monicOfVec
  have hlt : (∑ i : Fin n, C (v i) * X ^ (i : ℕ)).degree < (X ^ n : F[X]).degree := by
    rw [degree_X_pow n]
    exact monicOfVec_natDegree_low n v
  exact (monic_X_pow n).add_of_left hlt

lemma monicOfVec_natDegree {F : Type*} [CommRing F] [Nontrivial F] (n : ℕ) (v : Fin n → F) :
    (monicOfVec n v).natDegree = n := by
  have hlt := monicOfVec_natDegree_low n v
  have hdegX : (X ^ n : F[X]).degree = (n : WithBot ℕ) := degree_X_pow n
  have hdeg : (monicOfVec n v).degree = (n : WithBot ℕ) := by
    unfold monicOfVec
    rw [degree_add_eq_left_of_degree_lt (hlt.trans_eq hdegX.symm), hdegX]
  exact natDegree_eq_of_degree_eq_some hdeg

lemma monicOfVec_coeff {F : Type*} [CommRing F] (n : ℕ) (v : Fin n → F) (i : Fin n) :
    (monicOfVec n v).coeff (i : ℕ) = v i := by
  unfold monicOfVec
  rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h i.isLt.ne), zero_add,
    coeff_finset_sum']
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right_iff.mpr fun h => absurd h (Fin.val_ne_of_ne hji.symm)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma monicOfVec_injective {F : Type*} [CommRing F] (n : ℕ) :
    Function.Injective (monicOfVec n : (Fin n → F) → F[X]) := by
  intro v w h
  ext i
  have := congrArg (fun p : F[X] => p.coeff (i : ℕ)) h
  simpa [monicOfVec_coeff] using this

lemma eq_monicOfVec {F : Type*} [CommRing F] [Nontrivial F] {g : F[X]} (hg : g.Monic) :
    g = monicOfVec g.natDegree (fun i => g.coeff (i : ℕ)) := by
  ext k
  by_cases hk : k < g.natDegree
  · let i : Fin g.natDegree := ⟨k, hk⟩
    exact (monicOfVec_coeff g.natDegree (fun j => g.coeff (j : ℕ)) i).symm
  · have hge : g.natDegree ≤ k := Nat.le_of_not_lt hk
    have hgm : (monicOfVec g.natDegree (fun j => g.coeff (j : ℕ))).Monic :=
      monicOfVec_monic _ _
    have hgd : (monicOfVec g.natDegree (fun j => g.coeff (j : ℕ))).natDegree = g.natDegree :=
      monicOfVec_natDegree _ _
    rcases eq_or_lt_of_le hge with rfl | hgt
    · have h1 : g.coeff g.natDegree = 1 := hg.leadingCoeff
      have h2 : (monicOfVec g.natDegree (fun j => g.coeff (j : ℕ))).coeff g.natDegree = 1 := by
        have h2' : (monicOfVec g.natDegree (fun j => g.coeff (j : ℕ))).leadingCoeff = 1 :=
          hgm.leadingCoeff
        rwa [leadingCoeff, hgd] at h2'
      rw [h1, h2]
    · rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_eq_zero_of_natDegree_lt (hgd.symm ▸ hgt)]

/-- Lagrange interpolation polynomial matching `y : A → F` on `A` of degree `< A.card`. -/
def lagrangeInterp {F : Type*} [Field F] [DecidableEq F] (A : Finset F) (y : A → F) : F[X] :=
  ∑ a : A, C (y a) * ∏ b ∈ Finset.univ.filter (fun b : A => b ≠ a),
    C (((a : F) - (b : F))⁻¹) * (X - C (b : F))

lemma eval_lagrangeInterp {F : Type*} [Field F] [DecidableEq F] (A : Finset F) (y : A → F)
    (a : A) : (lagrangeInterp A y).eval (a : F) = y a := by
  unfold lagrangeInterp
  rw [eval_finset_sum']
  rw [Finset.sum_eq_single a]
  · rw [eval_mul, eval_C, eval_prod]
    have hprod : (∏ b ∈ Finset.univ.filter (fun b : A => b ≠ a),
        (C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).eval (a : F)) = 1 := by
      refine Finset.prod_eq_one fun b hb => ?_
      have hne : (a : F) - (b : F) ≠ 0 :=
        sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (Finset.mem_filter.mp hb).2.symm)
      simp [eval_mul, eval_C, eval_sub, eval_X, inv_mul_cancel₀ hne]
    rw [hprod, mul_one]
  · intro c _ hca
    rw [eval_mul, eval_C, eval_prod]
    have hmem : a ∈ Finset.univ.filter (fun b : A => b ≠ c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca.symm⟩
    rw [Finset.prod_eq_zero hmem (by simp [eval_mul, eval_sub, eval_X, eval_C]), mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

lemma degree_lagrangeInterp_lt {F : Type*} [Field F] [DecidableEq F] (A : Finset F)
    (hA : A.Nonempty) (y : A → F) :
    (lagrangeInterp A y).degree < (A.card : WithBot ℕ) := by
  unfold lagrangeInterp
  refine (degree_sum_le Finset.univ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe A.card)).mpr ?_
  intro a _
  have h1 : (C (y a)).degree ≤ (0 : WithBot ℕ) := degree_C_le
  let S_a : Finset A := Finset.univ.filter (fun b : A => b ≠ a)
  have hS_card : S_a.card = A.card - 1 := by
    have hflt : S_a = Finset.univ.erase a := by
      ext b; simp [S_a, Finset.mem_erase]
    rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_coe]
  have hterm : ∀ b ∈ S_a,
      (C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).degree ≤ (1 : WithBot ℕ) := by
    intro b _
    exact (degree_mul_le _ _).trans (by
      simpa using add_le_add (degree_C_le (a := ((a : F) - (b : F))⁻¹))
        (degree_X_sub_C (b : F)).le)
  have hsum_le : (∑ b ∈ S_a, (C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).degree) ≤
      ((S_a.card : ℕ) : WithBot ℕ) := by
    have hle := Finset.sum_le_sum (s := S_a)
      (f := fun b : A => (C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).degree)
      (g := fun _ : A => (1 : WithBot ℕ)) hterm
    simpa [Finset.sum_const] using hle
  have h2 : (∏ b ∈ S_a, C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).degree ≤
      ((A.card - 1 : ℕ) : WithBot ℕ) := by
    refine (degree_prod_le S_a _).trans ?_
    rwa [hS_card] at hsum_le
  have hlt : (0 : WithBot ℕ) + ((A.card - 1 : ℕ) : WithBot ℕ) < (A.card : WithBot ℕ) := by
    rw [zero_add]
    exact_mod_cast Nat.sub_lt hA.card_pos Nat.one_pos
  exact (degree_mul_le (C (y a)) _).trans_lt ((add_le_add h1 h2).trans_lt hlt)

/-- Character `ψ` on monic polynomials over `ZMod q` induced by `χ'` and `∏ (X - a)^(e' a)`. -/
def polyChar {q : ℕ} (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q))
    (e' : ZMod q → ℕ) (g : (ZMod q)[X]) : ℂ :=
  if g.Monic then
    χ' ((-1) ^ ((∑ a ∈ A, e' a) * g.natDegree) * ∏ a ∈ A, (g.eval a) ^ (e' a))
  else 0

lemma polyChar_one {q : ℕ} (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q)) (e' : ZMod q → ℕ) :
    polyChar χ' A e' 1 = 1 := by
  simp [polyChar, monic_one, natDegree_one, eval_one, map_one]

lemma polyChar_mul {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : Finset (ZMod q)) (e' : ZMod q → ℕ) {g h : (ZMod q)[X]}
    (hg : g.Monic) (hh : h.Monic) :
    polyChar χ' A e' (g * h) = polyChar χ' A e' g * polyChar χ' A e' h := by
  have : Fact q.Prime := ⟨hq⟩
  have hgh : (g * h).Monic := hg.mul hh
  have hdeg : (g * h).natDegree = g.natDegree + h.natDegree := hg.natDegree_mul hh
  simp only [polyChar, hgh, hg, hh, ↓reduceIte, hdeg, eval_mul, mul_pow, Finset.prod_mul_distrib,
    mul_add, pow_add]
  rw [← map_mul]
  congr 1
  ring

lemma polyChar_pow {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : Finset (ZMod q)) (e' : ZMod q → ℕ) {g : (ZMod q)[X]} (hg : g.Monic) (r : ℕ) :
    polyChar χ' A e' (g ^ r) = (polyChar χ' A e' g) ^ r := by
  induction r with
  | zero => simp [polyChar_one]
  | succ r ih =>
    rw [pow_succ, polyChar_mul hq χ' A e' (hg.pow r) hg, ih, pow_succ]

lemma polyChar_multisetProd {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : Finset (ZMod q)) (e' : ZMod q → ℕ) (s : Multiset (ZMod q)[X])
    (hs : ∀ g ∈ s, g.Monic) :
    polyChar χ' A e' s.prod = (s.map (polyChar χ' A e')).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [polyChar_one]
  | @cons a s ih =>
    have ha : a.Monic := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ g ∈ s, g.Monic := fun g hg => hs g (Multiset.mem_cons_of_mem hg)
    have hsm : s.prod.Monic := by
      have hm := monic_multiset_prod_of_monic s id hs'
      simpa using hm
    rw [Multiset.prod_cons, polyChar_mul hq χ' A e' ha hsm, Multiset.map_cons,
      Multiset.prod_cons, ih hs']

/-- `n`-th L-function coefficient summing `polyChar` over all monic polynomials of degree `n`. -/
def Lcoeff {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q))
    (e' : ZMod q → ℕ) (n : ℕ) : ℂ :=
  ∑ v : Fin n → ZMod q, polyChar χ' A e' (monicOfVec n v)

lemma Lcoeff_zero {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : Finset (ZMod q)) (e' : ZMod q → ℕ) :
    Lcoeff χ' A e' 0 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  unfold Lcoeff
  have h0 : monicOfVec 0 (finZeroElim : Fin 0 → ZMod q) = 1 := by
    simp [monicOfVec]
  have huniq : (Finset.univ : Finset (Fin 0 → ZMod q)) = {finZeroElim} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim v finZeroElim
  rw [huniq, Finset.sum_singleton, h0, polyChar_one]

lemma Lcoeff_eq_zero_of_ge {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : Finset (ZMod q)) (hA : A.Nonempty) (e' : ZMod q → ℕ)
    (hnot : ¬ (∀ a ∈ A, orderOf χ' ∣ e' a)) {n : ℕ} (hn : A.card ≤ n) :
    Lcoeff χ' A e' n = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  set P_A : (ZMod q)[X] := ∏ a ∈ A, (X - C a)
  have hPA_monic : P_A.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hPA_deg : P_A.natDegree = A.card := by
    rw [natDegree_prod _ _ fun a _ => X_sub_C_ne_zero a]
    simp
  set k : ℕ := n - A.card
  have hkn : k + A.card = n := Nat.sub_add_cancel hn
  let phi : (A → ZMod q) × (Fin k → ZMod q) → (Fin n → ZMod q) := fun p =>
    let g := monicOfVec k p.2 * P_A + lagrangeInterp A p.1
    fun i => g.coeff (i : ℕ)
  have hphi_deg : ∀ p : (A → ZMod q) × (Fin k → ZMod q),
      (monicOfVec k p.2 * P_A + lagrangeInterp A p.1).Monic ∧
      (monicOfVec k p.2 * P_A + lagrangeInterp A p.1).natDegree = n := by
    intro ⟨y, w⟩
    have hm1 : (monicOfVec k w * P_A).Monic := (monicOfVec_monic k w).mul hPA_monic
    have hd1 : (monicOfVec k w * P_A).natDegree = n := by
      rw [(monicOfVec_monic k w).natDegree_mul hPA_monic, monicOfVec_natDegree, hPA_deg, hkn]
    have hlt : (lagrangeInterp A y).degree < (monicOfVec k w * P_A).degree := by
      refine (degree_lagrangeInterp_lt A hA y).trans_le ?_
      rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1]
      exact_mod_cast hn
    have hm2 := hm1.add_of_left hlt
    have hd2 : (monicOfVec k w * P_A + lagrangeInterp A y).natDegree = n := by
      have hdeg := degree_add_eq_left_of_degree_lt hlt
      rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1] at hdeg
      exact natDegree_eq_of_degree_eq_some hdeg
    exact ⟨hm2, hd2⟩
  have hphi_poly : ∀ p : (A → ZMod q) × (Fin k → ZMod q),
      monicOfVec n (phi p) = monicOfVec k p.2 * P_A + lagrangeInterp A p.1 := by
    intro p
    obtain ⟨hm, hd⟩ := hphi_deg p
    have heq := eq_monicOfVec hm
    rw [hd] at heq
    exact heq.symm
  have hphi_eval : ∀ (p : (A → ZMod q) × (Fin k → ZMod q)) (a : A),
      (monicOfVec n (phi p)).eval (a : ZMod q) = p.1 a := by
    intro ⟨y, w⟩ a
    rw [hphi_poly ⟨y, w⟩, eval_add, eval_mul]
    have hpa0 : P_A.eval (a : ZMod q) = 0 := by
      dsimp [P_A]
      rw [eval_prod]
      exact Finset.prod_eq_zero a.2 (by simp)
    rw [hpa0, mul_zero, zero_add, eval_lagrangeInterp]
  have hphi_bij : Function.Bijective phi := by
    have hcard_eq : Fintype.card ((A → ZMod q) × (Fin k → ZMod q)) =
        Fintype.card (Fin n → ZMod q) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, ← pow_add, add_comm, hkn]
    refine (Fintype.bijective_iff_injective_and_card phi).mpr ⟨?_, hcard_eq⟩
    intro ⟨y₁, w₁⟩ ⟨y₂, w₂⟩ h
    have hpol : monicOfVec k w₁ * P_A + lagrangeInterp A y₁ =
        monicOfVec k w₂ * P_A + lagrangeInterp A y₂ := by
      rw [← hphi_poly ⟨y₁, w₁⟩, ← hphi_poly ⟨y₂, w₂⟩, h]
    have hy : y₁ = y₂ := by
      ext a
      have ha1 := hphi_eval ⟨y₁, w₁⟩ a
      have ha2 := hphi_eval ⟨y₂, w₂⟩ a
      rw [h] at ha1
      exact ha1.symm.trans ha2
    subst hy
    have hmul : monicOfVec k w₁ * P_A = monicOfVec k w₂ * P_A := add_right_cancel hpol
    have hs : monicOfVec k w₁ = monicOfVec k w₂ := mul_right_cancel₀ hPA_monic.ne_zero hmul
    exact Prod.ext rfl (monicOfVec_injective k hs)
  unfold Lcoeff
  rw [← Equiv.sum_comp (Equiv.ofBijective phi hphi_bij)]
  have hterm : ∀ p : (A → ZMod q) × (Fin k → ZMod q),
      polyChar χ' A e' (monicOfVec n (phi p)) =
        χ' ((-1) ^ ((∑ a ∈ A, e' a) * n)) *
          ∏ a : A, χ' ((p.1 a) ^ (e' a)) := by
    intro p
    simp only [polyChar, monicOfVec_monic, monicOfVec_natDegree, ↓reduceIte, map_mul]
    congr 1
    rw [← Finset.prod_coe_sort A (fun a => ((monicOfVec n (phi p)).eval a) ^ (e' a))]
    have hsub : (∏ a : A, ((monicOfVec n (phi p)).eval (a : ZMod q)) ^ (e' a)) =
        ∏ a : A, (p.1 a) ^ (e' a) := by
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [hphi_eval p a]
    rw [hsub, map_prod]
  simp_rw [Equiv.ofBijective_apply, hterm, Fintype.sum_prod_type, ← Finset.sum_mul,
    ← Finset.mul_sum]
  suffices hzero : (∑ y : A → ZMod q, ∏ a : A, χ' ((y a) ^ (e' a))) = 0 by
    rw [hzero, mul_zero]
  rw [← Fintype.prod_sum (fun (a : A) (z : ZMod q) => χ' (z ^ (e' a)))]
  push Not at hnot
  obtain ⟨a₀, ha₀A, ha₀_ndvd⟩ := hnot
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨a₀, ha₀A⟩ : A)) ?_
  have hchar_ne : χ' ^ (e' a₀) ≠ 1 := fun h1 =>
    ha₀_ndvd (orderOf_dvd_iff_pow_eq_one.mpr h1)
  have he_ne0 : e' a₀ ≠ 0 := fun h0 => by rw [h0] at ha₀_ndvd; exact ha₀_ndvd (dvd_zero _)
  have hpow_succ : ∀ (m : ℕ) (z : ZMod q), χ' (z ^ (m + 1)) = (χ' ^ (m + 1)) z := by
    intro m z
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ z (m + 1), map_mul, ih, pow_succ χ' (m + 1), MulChar.mul_apply]
  have hpow_eq : ∀ z : ZMod q, χ' (z ^ (e' a₀)) = (χ' ^ (e' a₀)) z := fun z => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero he_ne0
    rw [hm]
    exact hpow_succ m z
  simp_rw [hpow_eq]
  exact MulChar.sum_eq_zero_of_ne_one hchar_ne

end MonicEquidistribution

section GaloisFieldAndPowerSums

local instance instFintypeGaloisField (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) :=
  Fintype.ofFinite _

lemma adjoinRoot_pow_card_pow {q : ℕ} [NeZero q] (hq : Nat.Prime q) {P : (ZMod q)[X]}
    (hP_irred : Irreducible P) {k : ℕ} (hd_dvd : P.natDegree ∣ k) :
    P ∣ (X ^ (q ^ k) - X : (ZMod q)[X]) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  let pb := AdjoinRoot.powerBasis hP_irred.ne_zero
  have : Finite (AdjoinRoot P) := Finite.of_equiv _ pb.basis.equivFun.toEquiv.symm
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot P) = q ^ P.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim]
  rcases hd_dvd with ⟨r, hr⟩
  have hroot : (AdjoinRoot.root P) ^ (q ^ k) = AdjoinRoot.root P := by
    rw [hr, pow_mul, ← hcard]
    exact FiniteField.pow_card_pow r (AdjoinRoot.root P)
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hroot, sub_self]

lemma norm_sub_algebraMap_eq {q : ℕ} [NeZero q] (_hq : Nat.Prime q) (k : ℕ) (hk : k ≠ 0)
    [Fact q.Prime] (x : GaloisField q k) (a : ZMod q) :
    Algebra.norm (ZMod q) (x - algebraMap (ZMod q) (GaloisField q k) a) =
      ((-1) ^ (minpoly (ZMod q) x).natDegree * (minpoly (ZMod q) x).eval a) ^
        (k / (minpoly (ZMod q) x).natDegree) := by
  let F := ZMod q
  let L := GaloisField q k
  let y : L := x - algebraMap F L a
  have hsub_field : F⟮y⟯ = F⟮x⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact sub_mem (IntermediateField.subset_adjoin F {x} rfl)
        (algebraMap_mem F⟮x⟯ a)
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      have hsum : x = y + algebraMap F L a := by dsimp [y]; ring
      rw [hz, hsum]
      exact add_mem (IntermediateField.subset_adjoin F {y} rfl)
        (algebraMap_mem F⟮y⟯ a)
  have hx_int : IsIntegral F x := IsIntegral.of_finite F x
  have hy_int : IsIntegral F y := IsIntegral.of_finite F y
  let P : F[X] := minpoly F x
  let Q : F[X] := P.comp (X + C a)
  have hQ_monic : Q.Monic := (minpoly.monic hx_int).comp (monic_X_add_C a) (by simp)
  have hQ_deg : Q.natDegree = P.natDegree := by
    simp [Q, natDegree_comp]
  have hQ_eval_y : aeval y Q = 0 := by
    simp [Q, aeval_comp, y]
    exact minpoly.aeval F x
  have hQ_irred : Irreducible Q := by
    have hP_irred : Irreducible P := minpoly.irreducible hx_int
    refine ⟨?_, ?_⟩
    · intro hu
      have hd0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hQ_deg] at hd0
      exact (minpoly.natDegree_pos hx_int).ne' hd0
    · intro u v huv
      have hP_eq : P = u.comp (X - C a) * v.comp (X - C a) := by
        have h1 : P = Q.comp (X - C a) := by
          simp [Q, comp_assoc]
        rw [h1, huv, mul_comp]
      rcases hP_irred.isUnit_or_isUnit hP_eq with hu | hv
      · left
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
        have hw1 := congrArg (fun p : F[X] => p.comp (X + C a)) hw
        rw [mul_comp, one_comp, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right,
          comp_X] at hw1
        exact isUnit_iff_exists_inv.mpr ⟨w.comp (X + C a), hw1⟩
      · right
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hv
        have hw1 := congrArg (fun p : F[X] => p.comp (X + C a)) hw
        rw [mul_comp, one_comp, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right,
          comp_X] at hw1
        exact isUnit_iff_exists_inv.mpr ⟨w.comp (X + C a), hw1⟩
  have hmin_y : minpoly F y = Q :=
    (minpoly.eq_of_irreducible_of_monic hQ_irred hQ_eval_y hQ_monic).symm
  have hfinrank_x : Module.finrank F F⟮x⟯ = P.natDegree :=
    IntermediateField.adjoin.finrank hx_int
  have hfinrank_mul : Module.finrank F F⟮x⟯ * Module.finrank F⟮x⟯ L = k := by
    rw [Module.finrank_mul_finrank F F⟮x⟯ L, GaloisField.finrank q hk]
  have hfinrank_top : Module.finrank F⟮y⟯ L = k / P.natDegree := by
    rw [hsub_field]
    have hd_pos : 0 < P.natDegree := minpoly.natDegree_pos hx_int
    calc
      Module.finrank F⟮x⟯ L
        = (Module.finrank F F⟮x⟯ * Module.finrank F⟮x⟯ L) / Module.finrank F F⟮x⟯ :=
            (Nat.mul_div_cancel_left _ (by rw [hfinrank_x]; exact hd_pos)).symm
      _ = k / P.natDegree := by rw [hfinrank_mul, hfinrank_x]
  let E := AlgebraicClosure F
  have hsplit : ((minpoly F y).map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have hnorm_E := Algebra.norm_eq_prod_roots (K := F) (L := L) E hsplit
  have hroots_prod : ((minpoly F y).aroots E).prod =
      algebraMap F E ((-1) ^ P.natDegree * P.eval a) := by
    have hm : (minpoly F y).map (algebraMap F E) =
        (((minpoly F y).aroots E).map (fun r => X - C r)).prod := by
      have hm_monic : ((minpoly F y).map (algebraMap F E)).Monic :=
        (minpoly.monic hy_int).map _
      exact Splits.eq_prod_roots_of_monic hsplit hm_monic
    have hev0 := congrArg (eval (0 : E)) hm
    rw [eval_map, eval₂_at_zero, eval_multiset_prod] at hev0
    have hcoeff0 : (minpoly F y).coeff 0 = P.eval a := by
      rw [hmin_y, coeff_zero_eq_eval_zero]
      simp [Q]
    rw [hcoeff0] at hev0
    have hneg : (Multiset.map (fun r : E => (X - C r).eval 0) ((minpoly F y).aroots E)).prod =
        (-1 : E) ^ ((minpoly F y).aroots E).card * ((minpoly F y).aroots E).prod := by
      have hmap : Multiset.map (fun r : E => (X - C r).eval 0) ((minpoly F y).aroots E) =
          Multiset.map (fun r : E => (-1 : E) * r) ((minpoly F y).aroots E) := by
        refine Multiset.map_congr rfl fun r _ => by simp
      rw [hmap, Multiset.prod_map_mul]
      have hmap1 : Multiset.map (fun _ : E => (-1 : E)) ((minpoly F y).aroots E) =
          Multiset.replicate ((minpoly F y).aroots E).card (-1 : E) := by
        simp
      have hid_map : Multiset.map (fun r : E => r) ((minpoly F y).aroots E) =
          (minpoly F y).aroots E := by
        simp
      rw [hmap1, Multiset.prod_replicate, hid_map]
    have hcard : ((minpoly F y).aroots E).card = P.natDegree := by
      have hs := splits_iff_card_roots.mp hsplit
      change ((minpoly F y).map (algebraMap F E)).roots.card = ((minpoly F y).map (algebraMap F E)).natDegree at hs
      rw [hs, Polynomial.natDegree_map, hmin_y, hQ_deg]
    rw [Multiset.map_map] at hev0
    dsimp only [Function.comp_def] at hev0
    rw [hneg, hcard] at hev0
    have hsign : (-1 : E) ^ P.natDegree * (-1 : E) ^ P.natDegree = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      ((minpoly F y).aroots E).prod
        = (-1 : E) ^ P.natDegree * ((-1 : E) ^ P.natDegree * ((minpoly F y).aroots E).prod) := by
            rw [← mul_assoc, hsign, one_mul]
      _ = (-1 : E) ^ P.natDegree * algebraMap F E (P.eval a) := by rw [← hev0]
      _ = algebraMap F E ((-1) ^ P.natDegree * P.eval a) := by simp
  rw [hroots_prod, hfinrank_top, ← map_pow] at hnorm_E
  exact FaithfulSMul.algebraMap_injective F E hnorm_E

/-- Monic irreducible polynomials in `(ZMod q)[X]` of degree dividing `k`. -/
def irredMonicsDividing (q k : ℕ) [NeZero q] : Finset (ZMod q)[X] :=
  ((Finset.Icc 1 k).biUnion fun d =>
    (Finset.univ : Finset (Fin d → ZMod q)).image (monicOfVec d)).filter
    fun P => Irreducible P ∧ P.natDegree ∣ k

lemma mem_irredMonicsDividing {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    {P : (ZMod q)[X]} :
    P ∈ irredMonicsDividing q k ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∣ k := by
  have : Fact q.Prime := ⟨hq⟩
  simp only [irredMonicsDividing, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨d, _, v, rfl⟩, hP, hd⟩
    exact ⟨monicOfVec_monic d v, hP, hd⟩
  · rintro ⟨hPm, hPi, hd⟩
    have hpos : 0 < P.natDegree := natDegree_pos_of_monic_irred hPm hPi
    have hle : P.natDegree ≤ k := Nat.le_of_dvd hk hd
    refine ⟨⟨P.natDegree, ⟨hpos, hle⟩, fun i => P.coeff (i : ℕ), (eq_monicOfVec hPm).symm⟩,
      hPi, hd⟩

lemma card_aroots_eq_natDegree_of_irred_dvd {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {k : ℕ} (hk : 1 ≤ k) [Fact q.Prime] {P : (ZMod q)[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hd : P.natDegree ∣ k) :
    (P.aroots (GaloisField q k)).toFinset.card = P.natDegree ∧
      (∀ x : GaloisField q k, minpoly (ZMod q) x = P ↔ x ∈ P.aroots (GaloisField q k)) := by
  let L := GaloisField q k
  have hP_dvd : P ∣ X ^ (q ^ k) - X := adjoinRoot_pow_card_pow hq hPi hd
  have hmap_dvd : P.map (algebraMap (ZMod q) L) ∣ (X ^ (q ^ k) - X : L[X]) := by
    have := Polynomial.map_dvd (algebraMap (ZMod q) L) hP_dvd
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using this
  have hsep_big : Separable (X ^ (q ^ k) - X : L[X]) :=
    galois_poly_separable q (q ^ k) (dvd_pow_self q (by omega))
  have hsep_P : Separable (P.map (algebraMap (ZMod q) L)) := hsep_big.of_dvd hmap_dvd
  have hsplit_big : Splits (X ^ (q ^ k) - X : L[X]) := by
    have hs := Polynomial.splits_X_pow_nat_card_sub_X (K := L)
    have hc : Nat.card L = q ^ k := GaloisField.card q k (by omega)
    rwa [hc] at hs
  have hsplit_P : Splits (P.map (algebraMap (ZMod q) L)) :=
    hsplit_big.of_dvd (X_pow_sub_X_ne_zero (one_lt_pow₀ hq.one_lt (by omega))) hmap_dvd
  have hnodup : (P.aroots L).Nodup := nodup_roots hsep_P
  have hcard : (P.aroots L).toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup]
    have := (splits_iff_card_roots.mp hsplit_P)
    simpa [Polynomial.natDegree_map] using this
  refine ⟨hcard, fun x => ?_⟩
  rw [mem_aroots]
  have hx_int : IsIntegral (ZMod q) x := IsIntegral.of_finite _ _
  constructor
  · intro hmin
    refine ⟨hPm.ne_zero, ?_⟩
    rw [← hmin]
    exact minpoly.aeval _ _
  · rintro ⟨_, hx_eval⟩
    exact (minpoly.eq_of_irreducible_of_monic hPi hx_eval hPm).symm

/-- `S_k` character sum over `GaloisField q k`. -/
def galoisCharSum (q k : ℕ) [NeZero q] [Fact q.Prime] (χ' : DirichletCharacter ℂ q)
    (A : Finset (ZMod q)) (e' : ZMod q → ℕ) : ℂ :=
  ∑ x : GaloisField q k,
    χ' (Algebra.norm (ZMod q) (∏ a ∈ A, (x - algebraMap (ZMod q) _ a) ^ e' a))

lemma galoisCharSum_one {q : ℕ} [NeZero q] (_hq : Nat.Prime q) [Fact q.Prime]
    (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q)) (e' : ZMod q → ℕ) :
    galoisCharSum q 1 χ' A e' = ∑ x : ZMod q, χ' (∏ a ∈ A, (x - a) ^ e' a) := by
  unfold galoisCharSum
  refine Fintype.sum_equiv (GaloisField.equivZmodP q).toEquiv _ _ fun x => ?_
  congr 1
  let σ := GaloisField.equivZmodP q
  let u : ZMod q := ∏ a ∈ A, (σ x - a) ^ e' a
  have hprod_eq : (∏ a ∈ A, (x - algebraMap (ZMod q) (GaloisField q 1) a) ^ e' a) =
      algebraMap (ZMod q) (GaloisField q 1) u := by
    apply σ.injective
    simp only [map_prod, map_pow, map_sub, AlgEquiv.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, u, σ]
  rw [hprod_eq, Algebra.norm_algebraMap, GaloisField.finrank q one_ne_zero, pow_one]
  dsimp only [u, σ]
  rfl

lemma galoisCharSum_eq_sum_irred {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q)) (e' : ZMod q → ℕ) :
    galoisCharSum q k χ' A e' =
      ∑ P ∈ irredMonicsDividing q k,
        (P.natDegree : ℂ) * (polyChar χ' A e' P) ^ (k / P.natDegree) := by
  let L := GaloisField q k
  have hval : ∀ (P : (ZMod q)[X]) (x : L), minpoly (ZMod q) x = P →
      χ' (Algebra.norm (ZMod q) (∏ a ∈ A, (x - algebraMap (ZMod q) L a) ^ e' a)) =
        (polyChar χ' A e' P) ^ (k / P.natDegree) := by
    intro P x hmin
    have hPm : P.Monic := hmin ▸ minpoly.monic (IsIntegral.of_finite _ _)
    rw [map_prod]
    have hprod_norm : (∏ a ∈ A, Algebra.norm (ZMod q) ((x - algebraMap (ZMod q) L a) ^ e' a)) =
        ((-1) ^ ((∑ a ∈ A, e' a) * P.natDegree) * ∏ a ∈ A, (P.eval a) ^ e' a) ^ (k / P.natDegree) := by
      have hterm : ∀ a ∈ A, Algebra.norm (ZMod q) ((x - algebraMap (ZMod q) L a) ^ e' a) =
          (((-1) ^ P.natDegree * P.eval a) ^ e' a) ^ (k / P.natDegree) := by
        intro a _
        rw [map_pow, norm_sub_algebraMap_eq hq k (by omega) x a, hmin, ← pow_mul,
          mul_comm (k / P.natDegree) (e' a), pow_mul]
      rw [Finset.prod_congr rfl hterm]
      rw [Finset.prod_pow (s := A) (f := fun a => ((-1) ^ P.natDegree * P.eval a) ^ e' a)
        (n := k / P.natDegree)]
      congr 1
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm P.natDegree _]
    rw [hprod_norm, map_pow]
    simp [polyChar, hPm]
  have hpart : ∀ x ∈ (Finset.univ : Finset L),
      minpoly (ZMod q) x ∈ irredMonicsDividing q k := by
    intro x _
    have hx_int : IsIntegral (ZMod q) x := IsIntegral.of_finite _ _
    rw [mem_irredMonicsDividing hq hk]
    refine ⟨minpoly.monic hx_int, minpoly.irreducible hx_int, ?_⟩
    have hfr := IntermediateField.adjoin.finrank hx_int
    have hmul := Module.finrank_mul_finrank (ZMod q) (ZMod q)⟮x⟯ L
    rw [GaloisField.finrank q (by omega), hfr] at hmul
    exact ⟨Module.finrank (ZMod q)⟮x⟯ L, hmul.symm⟩
  unfold galoisCharSum
  dsimp only [L] at hpart ⊢
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [mem_irredMonicsDividing hq hk] at hP
  obtain ⟨hPm, hPi, hd⟩ := hP
  obtain ⟨hcard, hmem⟩ := card_aroots_eq_natDegree_of_irred_dvd hq hk hPm hPi hd
  have hflt_eq : (Finset.univ : Finset L).filter (fun x => minpoly (ZMod q) x = P) =
      (P.aroots L).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset]
    exact hmem x
  have hconst : ∀ x ∈ (Finset.univ : Finset L).filter (fun x => minpoly (ZMod q) x = P),
      χ' (Algebra.norm (ZMod q) (∏ a ∈ A, (x - algebraMap (ZMod q) L a) ^ e' a)) =
        (polyChar χ' A e' P) ^ (k / P.natDegree) := by
    intro x hx
    exact hval P x (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hflt_eq, hcard, nsmul_eq_mul]

end GaloisFieldAndPowerSums

section PowerSeriesLogDeriv

lemma logDeriv_mul_eq {A B : PowerSeries ℂ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (hB : PowerSeries.constantCoeff B ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (A * B) * (A * B)⁻¹ =
      PowerSeries.X * PowerSeries.derivative A * A⁻¹ +
        PowerSeries.X * PowerSeries.derivative B * B⁻¹ := by
  rw [Derivation.leibniz, PowerSeries.mul_inv_rev]
  simp only [smul_eq_mul]
  have hAA : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hA
  have hBB : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B hB
  calc
    PowerSeries.X * (A * PowerSeries.derivative B + B * PowerSeries.derivative A) *
        (B⁻¹ * A⁻¹)
      = (PowerSeries.X * PowerSeries.derivative A * A⁻¹) * (B * B⁻¹) +
          (PowerSeries.X * PowerSeries.derivative B * B⁻¹) * (A * A⁻¹) := by ring
    _ = PowerSeries.X * PowerSeries.derivative A * A⁻¹ +
          PowerSeries.X * PowerSeries.derivative B * B⁻¹ := by rw [hAA, hBB, mul_one, mul_one]

lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ =
      ∑ i ∈ s, PowerSeries.X * PowerSeries.derivative (f i) * (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : PowerSeries.constantCoeff (f a) ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : PowerSeries.constantCoeff (∏ i ∈ s, f i) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [logDeriv_mul_eq ha0 hs0, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma logDeriv_multiset_prod (s : Multiset (PowerSeries ℂ))
    (hf : ∀ f ∈ s, PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.X * PowerSeries.derivative s.prod * s.prod⁻¹ =
      (s.map (fun f => PowerSeries.X * PowerSeries.derivative f * f⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha0 : PowerSeries.constantCoeff a ≠ 0 := hf a (Multiset.mem_cons_self a s)
    have hs0 : PowerSeries.constantCoeff s.prod ≠ 0 := by
      rw [map_multiset_prod]
      exact Multiset.prod_ne_zero fun h0 => by
        obtain ⟨f, hfmem, hfc0⟩ := Multiset.mem_map.mp h0
        exact hf f (Multiset.mem_cons_of_mem hfmem) hfc0
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      logDeriv_mul_eq ha0 hs0, ih fun f hfm => hf f (Multiset.mem_cons_of_mem hfm)]

lemma logDeriv_inv_eq {A : PowerSeries ℂ} (hA : PowerSeries.constantCoeff A ≠ 0) :
    PowerSeries.X * PowerSeries.derivative A⁻¹ * (A⁻¹)⁻¹ =
      -(PowerSeries.X * PowerSeries.derivative A * A⁻¹) := by
  have h1 : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hA
  have hAinv0 : PowerSeries.constantCoeff A⁻¹ ≠ 0 := by
    rw [PowerSeries.constantCoeff_inv]
    exact inv_ne_zero hA
  have hzero : PowerSeries.X * PowerSeries.derivative (A * A⁻¹) * (A * A⁻¹)⁻¹ = 0 := by
    rw [h1, PowerSeries.derivative_one, mul_zero, zero_mul]
  rw [logDeriv_mul_eq hA hAinv0] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

lemma geom_series_mul_one_sub (c : ℂ) {d K : ℕ} (_hd : 1 ≤ d) :
    (1 - PowerSeries.C c * PowerSeries.X ^ d) *
        (∑ r ∈ Finset.range (K + 1), PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)) =
      1 - PowerSeries.C (c ^ (K + 1)) * PowerSeries.X ^ ((K + 1) * d) := by
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hshift : (∑ r ∈ Finset.range (K + 1),
      PowerSeries.C c * PowerSeries.X ^ d * (PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d))) =
      ∑ r ∈ Finset.range (K + 1),
        PowerSeries.C (c ^ (r + 1)) * PowerSeries.X ^ ((r + 1) * d) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_mul_mul_comm, ← map_mul, ← pow_succ', ← pow_add, add_mul, one_mul, add_comm d (r * d)]
  rw [hshift, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun r => PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)) (K + 1)]
  simp

lemma one_sub_inv_sub_trunc (c : ℂ) {d K : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X ^ (K + 1) ∣
      ((1 - PowerSeries.C c * PowerSeries.X ^ d)⁻¹ -
        ∑ r ∈ Finset.range (K + 1), PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)) := by
  let U : PowerSeries ℂ := 1 - PowerSeries.C c * PowerSeries.X ^ d
  let G : PowerSeries ℂ :=
    ∑ r ∈ Finset.range (K + 1), PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)
  have hU0 : PowerSeries.constantCoeff U ≠ 0 := by
    have hd0 : d ≠ 0 := by omega
    simp [U, hd0]
  have hid : U⁻¹ - G = U⁻¹ * (1 - U * G) := by
    calc U⁻¹ - G = U⁻¹ * 1 - U⁻¹ * (U * G) := by
          rw [mul_one, ← mul_assoc, PowerSeries.inv_mul_cancel U hU0, one_mul]
      _ = U⁻¹ * (1 - U * G) := by ring
  rw [hid, geom_series_mul_one_sub c hd]
  have hsub : 1 - (1 - PowerSeries.C (c ^ (K + 1)) * PowerSeries.X ^ ((K + 1) * d)) =
      PowerSeries.C (c ^ (K + 1)) * PowerSeries.X ^ ((K + 1) * d) := by ring
  rw [hsub]
  have hdvd : (PowerSeries.X : PowerSeries ℂ) ^ (K + 1) ∣ PowerSeries.X ^ ((K + 1) * d) :=
    pow_dvd_pow (PowerSeries.X : PowerSeries ℂ) (Nat.le_mul_of_pos_right (K + 1) hd)
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd _) _

lemma coeff_one_sub_inv_mul_deriv (c : ℂ) {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    PowerSeries.coeff k
        (-(PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) *
          (1 - PowerSeries.C c * PowerSeries.X ^ d)⁻¹)) =
      if d ∣ k then (d : ℂ) * c ^ (k / d) else 0 := by
  have hd_sub : PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) =
      -(PowerSeries.C (c * (d : ℂ)) * PowerSeries.X ^ (d - 1)) := by
    rw [map_sub, PowerSeries.derivative_one, zero_sub, PowerSeries.derivative_C_mul_X_pow]
  have hprod_X : (PowerSeries.X : PowerSeries ℂ) *
      (-(PowerSeries.C (c * (d : ℂ)) * PowerSeries.X ^ (d - 1))) =
      -(PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d)) := by
    have hpow : (PowerSeries.X : PowerSeries ℂ) * PowerSeries.X ^ (d - 1) = PowerSeries.X ^ d := by
      have h1 : d - 1 + 1 = d := by omega
      rw [mul_comm, ← pow_succ, h1]
    rw [mul_neg, map_mul, mul_left_comm (PowerSeries.X : PowerSeries ℂ), hpow]
    ring
  rw [hd_sub, hprod_X, neg_mul, neg_neg]
  let U : PowerSeries ℂ := 1 - PowerSeries.C c * PowerSeries.X ^ d
  let G : PowerSeries ℂ :=
    ∑ r ∈ Finset.range (k + 1), PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)
  have hdvd : PowerSeries.X ^ (k + 1) ∣ (U⁻¹ - G) := one_sub_inv_sub_trunc c (K := k) hd
  have hmod : PowerSeries.coeff k
      (PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * U⁻¹) =
      PowerSeries.coeff k (PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * G) := by
    have hsub_dvd : PowerSeries.X ^ (k + 1) ∣
        (PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * U⁻¹ -
          PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * G) := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hdvd _
    have h0 := (PowerSeries.X_pow_dvd_iff.mp hsub_dvd) k (Nat.lt_succ_self k)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [hmod]
  have hG_expand : PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * G =
      ∑ r ∈ Finset.range (k + 1),
        PowerSeries.C ((d : ℂ) * c ^ (r + 1)) * PowerSeries.X ^ ((r + 1) * d) := by
    dsimp [G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc (PowerSeries.C (d : ℂ)), mul_mul_mul_comm (PowerSeries.C c)]
    rw [← map_mul, ← pow_succ', ← pow_add, add_mul, one_mul, add_comm d (r * d),
      ← mul_assoc, ← map_mul]
  rw [hG_expand, map_sum]
  simp_rw [← PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.coeff_monomial]
  split_ifs with hdiv
  · obtain ⟨m, hm⟩ := hdiv
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; omega
    have hm_le : m - 1 < k + 1 := by
      have : m ≤ k := by nlinarith
      omega
    rw [Finset.sum_eq_single (m - 1)]
    · have hmd : ((m - 1) + 1) * d = k := by
        rw [Nat.sub_add_cancel hm_pos, hm, mul_comm]
      have hdiv_eq : k / d = m := by rw [hm, Nat.mul_div_cancel_left m hd]
      rw [ite_eq_left_iff.mpr fun h => absurd hmd.symm h, Nat.sub_add_cancel hm_pos, hdiv_eq]
    · intro r _ hrne
      have hne : (r + 1) * d ≠ k := by
        intro hkr
        have hrm : (r + 1) * d = m * d := by rw [hkr, hm, mul_comm]
        have : r + 1 = m := Nat.eq_of_mul_eq_mul_right hd hrm
        omega
      rw [ite_eq_right_iff.mpr fun h => absurd h.symm hne]
    · intro hm_mem
      exact absurd (Finset.mem_range.mpr hm_le) hm_mem
  · refine Finset.sum_eq_zero fun r _ => ?_
    have hne : (r + 1) * d ≠ k := by
      intro hkr
      exact hdiv ⟨r + 1, by rw [← hkr, mul_comm]⟩
    rw [ite_eq_right_iff.mpr fun h => absurd h.symm hne]

lemma coeff_logDeriv_congr_of_X_pow_dvd {A B : PowerSeries ℂ} {K : ℕ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (hB : PowerSeries.constantCoeff B ≠ 0)
    (hdvd : PowerSeries.X ^ (K + 1) ∣ (A - B)) :
    ∀ k ≤ K,
      PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative A * A⁻¹) =
        PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative B * B⁻¹) := by
  intro k hk
  obtain ⟨Q, hQ⟩ := hdvd
  have hderiv_dvd : PowerSeries.X ^ (K + 1) ∣
      (PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B) := by
    have hAB : A - B = PowerSeries.X ^ (K + 1) * Q := hQ
    have hd : PowerSeries.derivative (A - B) =
        PowerSeries.derivative (PowerSeries.X ^ (K + 1) * Q) := congrArg _ hAB
    rw [map_sub, Derivation.leibniz, PowerSeries.derivative_X_pow] at hd
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hd
    have hmulX : PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B =
        PowerSeries.X ^ (K + 1) *
          (PowerSeries.X * PowerSeries.derivative Q + (((K + 1 : ℕ) : ℂ)) • Q) := by
      have h1 : PowerSeries.X * (PowerSeries.derivative A - PowerSeries.derivative B) =
          PowerSeries.X * (PowerSeries.X ^ (K + 1) * PowerSeries.derivative Q +
            Q * (PowerSeries.C (((K + 1 : ℕ) : ℂ)) * PowerSeries.X ^ K)) := by
        rw [← hd]
      calc
        PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B
          = PowerSeries.X * (PowerSeries.derivative A - PowerSeries.derivative B) := by ring
        _ = PowerSeries.X * (PowerSeries.X ^ (K + 1) * PowerSeries.derivative Q +
              Q * (PowerSeries.C (((K + 1 : ℕ) : ℂ)) * PowerSeries.X ^ K)) := h1
        _ = PowerSeries.X ^ (K + 1) * PowerSeries.X * PowerSeries.derivative Q +
              PowerSeries.C (((K + 1 : ℕ) : ℂ)) * Q * (PowerSeries.X ^ K * PowerSeries.X) := by ring
        _ = PowerSeries.X ^ (K + 1) *
              (PowerSeries.X * PowerSeries.derivative Q + (((K + 1 : ℕ) : ℂ)) • Q) := by
              rw [← pow_succ, Algebra.smul_def, PowerSeries.algebraMap_eq]
              ring
    exact ⟨_, hmulX⟩
  have hinv_dvd : PowerSeries.X ^ (K + 1) ∣ (A⁻¹ - B⁻¹) := by
    have heq : A⁻¹ - B⁻¹ = -(A⁻¹ * B⁻¹ * (A - B)) := by
      calc A⁻¹ - B⁻¹ = A⁻¹ * 1 - 1 * B⁻¹ := by ring
        _ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
              rw [PowerSeries.mul_inv_cancel B hB, PowerSeries.inv_mul_cancel A hA]
        _ = -(A⁻¹ * B⁻¹ * (A - B)) := by ring
    rw [heq]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right ⟨Q, hQ⟩ _)
  have hfull_dvd : PowerSeries.X ^ (K + 1) ∣
      (PowerSeries.X * PowerSeries.derivative A * A⁻¹ -
        PowerSeries.X * PowerSeries.derivative B * B⁻¹) := by
    have hdiff : PowerSeries.X * PowerSeries.derivative A * A⁻¹ -
        PowerSeries.X * PowerSeries.derivative B * B⁻¹ =
        (PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B) * A⁻¹ +
          (PowerSeries.X * PowerSeries.derivative B) * (A⁻¹ - B⁻¹) := by ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_left hderiv_dvd _) (dvd_mul_of_dvd_right hinv_dvd _)
  have h0 := (PowerSeries.X_pow_dvd_iff.mp hfull_dvd) k (Nat.lt_succ_of_le hk)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- All monic irreducible polynomials in `(ZMod q)[X]` of degree `≤ K`. -/
def irredMonicsUpTo (q K : ℕ) [NeZero q] : Finset (ZMod q)[X] :=
  ((Finset.Icc 1 K).biUnion fun d =>
    (Finset.univ : Finset (Fin d → ZMod q)).image (monicOfVec d)).filter Irreducible

lemma mem_irredMonicsUpTo {q K : ℕ} [NeZero q] (hq : Nat.Prime q) {P : (ZMod q)[X]} :
    P ∈ irredMonicsUpTo q K ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ K := by
  have : Fact q.Prime := ⟨hq⟩
  simp only [irredMonicsUpTo, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨d, hd, v, rfl⟩, hPi⟩
    exact ⟨monicOfVec_monic d v, hPi, (monicOfVec_natDegree d v).symm ▸ hd.2⟩
  · rintro ⟨hPm, hPi, hle⟩
    have hpos : 0 < P.natDegree := natDegree_pos_of_monic_irred hPm hPi
    exact ⟨⟨P.natDegree, ⟨hpos, hle⟩, fun i => P.coeff (i : ℕ), (eq_monicOfVec hPm).symm⟩, hPi⟩

lemma dvd_X_pow_prod_congr {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries ℂ) (K : ℕ)
    (hfg : ∀ i ∈ s, PowerSeries.X ^ (K + 1) ∣ (f i - g i)) :
    PowerSeries.X ^ (K + 1) ∣ (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hrew : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    exact dvd_add
      (dvd_mul_of_dvd_left (hfg a (Finset.mem_insert_self a s)) _)
      (dvd_mul_of_dvd_right (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi)) _)

lemma polyChar_finsetProd {ι : Type*} {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q)) (e' : ZMod q → ℕ)
    (s : Finset ι) (f : ι → (ZMod q)[X]) (hf : ∀ i ∈ s, (f i).Monic) :
    polyChar χ' A e' (∏ i ∈ s, f i) = ∏ i ∈ s, polyChar χ' A e' (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyChar_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_m : (f a).Monic := hf a (Finset.mem_insert_self a s)
    have hs_m : (∏ i ∈ s, f i).Monic :=
      monic_prod_of_monic _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [polyChar_mul hq χ' A e' ha_m hs_m, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma prod_irred_coeff_eq_Lcoeff {q K : ℕ} [NeZero q] (hq : Nat.Prime q)
    (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q)) (e' : ZMod q → ℕ) :
    ∀ n ≤ K,
      PowerSeries.coeff n
          (∏ P ∈ irredMonicsUpTo q K,
            (1 - PowerSeries.C (polyChar χ' A e' P) * PowerSeries.X ^ P.natDegree)⁻¹) =
        Lcoeff χ' A e' n := by
  have : Fact q.Prime := ⟨hq⟩
  let I := irredMonicsUpTo q K
  let f : (ZMod q)[X] → PowerSeries ℂ := fun P =>
    (1 - PowerSeries.C (polyChar χ' A e' P) * PowerSeries.X ^ P.natDegree)⁻¹
  let g : (ZMod q)[X] → PowerSeries ℂ := fun P =>
    ∑ r ∈ Finset.range (K + 1),
      PowerSeries.C ((polyChar χ' A e' P) ^ r) * PowerSeries.X ^ (r * P.natDegree)
  have hdvd : PowerSeries.X ^ (K + 1) ∣ (∏ P ∈ I, f P - ∏ P ∈ I, g P) := by
    refine dvd_X_pow_prod_congr I f g K fun P hP => ?_
    rw [mem_irredMonicsUpTo hq] at hP
    have hPpos : 1 ≤ P.natDegree := natDegree_pos_of_monic_irred hP.1 hP.2.1
    exact one_sub_inv_sub_trunc (polyChar χ' A e' P) hPpos
  intro n hn
  have hcoeff_eq : PowerSeries.coeff n (∏ P ∈ I, f P) = PowerSeries.coeff n (∏ P ∈ I, g P) := by
    have h0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_of_le hn)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [hcoeff_eq]
  have hprod_g : (∏ P ∈ I, g P) =
      (∏ P : I, ∑ r : Fin (K + 1),
        PowerSeries.C ((polyChar χ' A e' P.1) ^ (r : ℕ)) *
          PowerSeries.X ^ ((r : ℕ) * P.1.natDegree)) := by
    rw [← Finset.prod_coe_sort I]
    refine Finset.prod_congr rfl fun P _ => ?_
    dsimp [g]
    exact (Fin.sum_univ_eq_sum_range _ (K + 1)).symm
  rw [hprod_g, Fintype.prod_sum]
  have hterm : ∀ r : I → Fin (K + 1),
      (∏ P : I, PowerSeries.C ((polyChar χ' A e' P.1) ^ (r P : ℕ)) *
          PowerSeries.X ^ ((r P : ℕ) * P.1.natDegree)) =
        PowerSeries.monomial (∑ P : I, (r P : ℕ) * P.1.natDegree)
          (polyChar χ' A e' (∏ P : I, P.1 ^ (r P : ℕ))) := by
    intro r
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    have hP_prod : (∏ P : I, (polyChar χ' A e' P.1) ^ (r P : ℕ)) =
        polyChar χ' A e' (∏ P : I, P.1 ^ (r P : ℕ)) := by
      have hm1 : ∀ P ∈ (Finset.univ : Finset I), (P.1 ^ (r P : ℕ)).Monic := fun P _ =>
        ((mem_irredMonicsUpTo hq).mp P.2).1.pow _
      rw [polyChar_finsetProd hq χ' A e' _ _ hm1]
      refine Finset.prod_congr rfl fun P _ => ?_
      exact (polyChar_pow hq χ' A e' ((mem_irredMonicsUpTo hq).mp P.2).1 (r P : ℕ)).symm
    rw [hP_prod, ← PowerSeries.monomial_eq_C_mul_X_pow]
  simp_rw [hterm, map_sum, PowerSeries.coeff_monomial, eq_comm (a := n)]
  let S_r := (Finset.univ : Finset (I → Fin (K + 1))).filter
    fun r => ∑ P : I, (r P : ℕ) * P.1.natDegree = n
  have hsum_flt : (∑ r : I → Fin (K + 1),
      if ∑ P : I, (r P : ℕ) * P.1.natDegree = n then
        polyChar χ' A e' (∏ P : I, P.1 ^ (r P : ℕ))
      else 0) = ∑ r ∈ S_r, polyChar χ' A e' (∏ P : I, P.1 ^ (r P : ℕ)) := by
    rw [← Finset.sum_filter]
  rw [hsum_flt]
  unfold Lcoeff
  refine Finset.sum_bij (fun r hr => fun i : Fin n => (∏ P : I, P.1 ^ (r P : ℕ)).coeff (i : ℕ))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ hcoeff
    have hd1 : (∏ P : I, P.1 ^ (r₁ P : ℕ)).natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r₁ P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo hq).mp P.2).1.pow _).ne_zero
      rw [natDegree_prod _ _ hm]
      simp only [natDegree_pow]
      exact (Finset.mem_filter.mp hr₁).2
    have hd2 : (∏ P : I, P.1 ^ (r₂ P : ℕ)).natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r₂ P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo hq).mp P.2).1.pow _).ne_zero
      rw [natDegree_prod _ _ hm]
      simp only [natDegree_pow]
      exact (Finset.mem_filter.mp hr₂).2
    have hm1 : (∏ P : I, P.1 ^ (r₁ P : ℕ)).Monic := monic_prod_of_monic _ _ fun P _ =>
      ((mem_irredMonicsUpTo hq).mp P.2).1.pow _
    have hm2 : (∏ P : I, P.1 ^ (r₂ P : ℕ)).Monic := monic_prod_of_monic _ _ fun P _ =>
      ((mem_irredMonicsUpTo hq).mp P.2).1.pow _
    have hpol_eq : (∏ P : I, P.1 ^ (r₁ P : ℕ)) = (∏ P : I, P.1 ^ (r₂ P : ℕ)) := by
      have he1 := eq_monicOfVec hm1
      have he2 := eq_monicOfVec hm2
      rw [hd1] at he1
      rw [hd2] at he2
      rw [he1, he2, hcoeff]
    have hnf : ∀ (r : I → Fin (K + 1)) (P : I),
        (UniqueFactorizationMonoid.normalizedFactors (∏ Q : I, Q.1 ^ (r Q : ℕ))).count P.1 =
          (r P : ℕ) := by
      intro r P
      let M : Multiset (ZMod q)[X] :=
        ∑ Q ∈ (Finset.univ : Finset I), Multiset.replicate (r Q : ℕ) Q.1
      have hM_prod : M.prod = ∏ Q : I, Q.1 ^ (r Q : ℕ) := by
        dsimp [M]
        rw [Multiset.prod_sum]
        simp [Multiset.prod_replicate]
      have hM_irred : ∀ R ∈ M, Irreducible R := by
        intro R hR
        rw [Multiset.mem_sum] at hR
        obtain ⟨Q, _, hRQ⟩ := hR
        rw [Multiset.mem_replicate] at hRQ
        rw [hRQ.2]
        exact ((mem_irredMonicsUpTo hq).mp Q.2).2.1
      have hM_nf : UniqueFactorizationMonoid.normalizedFactors M.prod = M := by
        rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq M hM_irred]
        conv_rhs => rw [← Multiset.map_id M]
        refine Multiset.map_congr rfl fun R hR => ?_
        rw [Multiset.mem_sum] at hR
        obtain ⟨Q, _, hRQ⟩ := hR
        rw [Multiset.mem_replicate] at hRQ
        rw [hRQ.2, ((mem_irredMonicsUpTo hq).mp Q.2).1.normalize_eq_self]
        rfl
      rw [← hM_prod, hM_nf]
      dsimp [M]
      rw [Multiset.count_sum']
      rw [Finset.sum_eq_single P]
      · simp
      · intro Q _ hQP
        have hQne : Q.1 ≠ P.1 := fun heq => hQP (Subtype.ext heq)
        simp [Multiset.count_replicate, hQne]
      · intro hP_mem
        exact absurd (Finset.mem_univ P) hP_mem
    ext P
    rw [← hnf r₁ P, hpol_eq, hnf r₂ P]
  · intro v _
    set g := monicOfVec n v
    have hgm : g.Monic := monicOfVec_monic n v
    have hgd : g.natDegree = n := monicOfVec_natDegree n v
    let nf := UniqueFactorizationMonoid.normalizedFactors g
    have hnf_prod : nf.prod = g := by
      rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hgm.ne_zero, hgm.normalize_eq_self]
    have hnf_in : ∀ P ∈ nf, P ∈ I := by
      intro P hP
      have hPi : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      have hPn : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
      have hPm : P.Monic := (Polynomial.normalize_eq_self_iff_monic hPi.ne_zero).mp hPn
      have hPdvd : P ∣ g := by
        rw [← hnf_prod]
        exact Multiset.dvd_prod hP
      have hPle : P.natDegree ≤ n := by
        rw [← hgd]
        exact Polynomial.natDegree_le_of_dvd hPdvd hgm.ne_zero
      exact (mem_irredMonicsUpTo hq).mpr ⟨hPm, hPi, hPle.trans hn⟩
    have hcount_le : ∀ P : I, nf.count P.1 < K + 1 := by
      intro P
      have hPpos : 1 ≤ P.1.natDegree :=
        natDegree_pos_of_monic_irred ((mem_irredMonicsUpTo hq).mp P.2).1
          ((mem_irredMonicsUpTo hq).mp P.2).2.1
      have hpow_dvd : P.1 ^ (nf.count P.1) ∣ g := by
        rw [← hnf_prod, ← Multiset.prod_replicate]
        exact Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp le_rfl)
      have hdeg_le : (nf.count P.1) * P.1.natDegree ≤ n := by
        rw [← natDegree_pow, ← hgd]
        exact Polynomial.natDegree_le_of_dvd hpow_dvd hgm.ne_zero
      have hle_n : nf.count P.1 ≤ n :=
        (Nat.le_mul_of_pos_right _ hPpos).trans hdeg_le
      omega
    let r : I → Fin (K + 1) := fun P => ⟨nf.count P.1, hcount_le P⟩
    have hr_nf : (∏ P : I, P.1 ^ (r P : ℕ)) = g := by
      have hM_eq : nf = ∑ P ∈ (Finset.univ : Finset I), Multiset.replicate (r P : ℕ) P.1 := by
        ext R
        rw [Multiset.count_sum']
        by_cases hR : R ∈ nf
        · let P₀ : I := ⟨R, hnf_in R hR⟩
          rw [Finset.sum_eq_single P₀]
          · simp [r, P₀]
          · intro Q _ hQP
            have hQne : Q.1 ≠ R := fun heq => hQP (Subtype.ext heq)
            simp [Multiset.count_replicate, hQne]
          · intro h0
            exact absurd (Finset.mem_univ P₀) h0
        · rw [Multiset.count_eq_zero.mpr hR]
          symm
          refine Finset.sum_eq_zero fun Q _ => ?_
          by_cases hQR : Q.1 = R
          · subst hQR
            simp [r, Multiset.count_eq_zero.mpr hR]
          · simp [Multiset.count_replicate, hQR]
      rw [← hnf_prod, hM_eq, Multiset.prod_sum]
      simp [Multiset.prod_replicate]
    have hr_deg : ∑ P : I, (r P : ℕ) * P.1.natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo hq).mp P.2).1.pow _).ne_zero
      rw [← hgd, ← hr_nf, natDegree_prod _ _ hm]
      simp only [natDegree_pow]
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_deg⟩, ?_⟩
    rw [hr_nf]
    ext i
    exact monicOfVec_coeff n v i
  · intro r hr
    have hm1 : (∏ P : I, P.1 ^ (r P : ℕ)).Monic := monic_prod_of_monic _ _ fun P _ =>
      ((mem_irredMonicsUpTo hq).mp P.2).1.pow _
    have hd1 : (∏ P : I, P.1 ^ (r P : ℕ)).natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo hq).mp P.2).1.pow _).ne_zero
      rw [natDegree_prod _ _ hm]
      simp only [natDegree_pow]
      exact (Finset.mem_filter.mp hr).2
    have heq := eq_monicOfVec hm1
    rw [hd1] at heq
    rw [← heq]

/-- The L-polynomial `L(T) = ∑_{n < A.card} Lcoeff n * T^n ∈ ℂ[T]`. -/
def Lpoly {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q))
    (e' : ZMod q → ℕ) : ℂ[X] :=
  ∑ n ∈ Finset.range A.card, C (Lcoeff χ' A e' n) * X ^ n

lemma coeff_Lpoly_of_lt {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q))
    (e' : ZMod q → ℕ) {n : ℕ} (hn : n < A.card) :
    (Lpoly χ' A e').coeff n = Lcoeff χ' A e' n := by
  unfold Lpoly
  rw [coeff_finset_sum']
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    exact ite_eq_right_iff.mpr fun h => absurd h hm.symm
  · intro hn_mem
    exact absurd (Finset.mem_range.mpr hn) hn_mem

lemma coeff_Lpoly_of_ge {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q))
    (e' : ZMod q → ℕ) {n : ℕ} (hn : A.card ≤ n) :
    (Lpoly χ' A e').coeff n = 0 := by
  unfold Lpoly
  rw [coeff_finset_sum']
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_C_mul_X_pow]
  have hm_lt : m < A.card := Finset.mem_range.mp hm
  exact ite_eq_right_iff.mpr fun h => absurd h (by omega)

lemma natDegree_Lpoly_lt {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q))
    (hA : A.Nonempty) (e' : ZMod q → ℕ) :
    (Lpoly χ' A e').natDegree ≤ A.card - 1 := by
  unfold Lpoly
  refine (natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le ?_
  intro m hm
  have hm_lt : m < A.card := Finset.mem_range.mp hm
  refine (natDegree_C_mul_X_pow_le _ m).trans ?_
  have := hA.card_pos
  omega

lemma eval_zero_Lpoly {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : Finset (ZMod q)) (hA : A.Nonempty) (e' : ZMod q → ℕ) :
    (Lpoly χ' A e').eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_Lpoly_of_lt χ' A e' hA.card_pos]
  exact Lcoeff_zero hq χ' A e'

lemma Lpoly_eq_prod_roots {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : Finset (ZMod q)) (hA : A.Nonempty) (e' : ZMod q → ℕ) :
    Lpoly χ' A e' =
      (((Lpoly χ' A e').roots.map (fun r => r⁻¹)).map (fun α => 1 - C α * X)).prod := by
  set L := Lpoly χ' A e'
  have hL0 : L.eval 0 = 1 := eval_zero_Lpoly hq χ' A hA e'
  have hsplit : L.Splits := IsAlgClosed.splits L
  have hprod := hsplit.eq_prod_roots
  have hnonzero : ∀ r ∈ L.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hL_ne : L ≠ 0 := fun hL => by
      have h0 : L.eval 0 = 0 := by rw [hL, eval_zero]
      rw [hL0] at h0
      exact one_ne_zero h0
    have hroot : L.IsRoot 0 := (mem_roots hL_ne).mp hr
    rw [IsRoot, hL0] at hroot
    exact one_ne_zero hroot
  have hlin : (L.roots.map (fun r => X - C r)).prod =
      (L.roots.map (fun r => C (-r))).prod *
        (L.roots.map (fun r => 1 - C r⁻¹ * X)).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun r hr => ?_
    have hr0 := hnonzero r hr
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
    simp [hr0]
    ring
  have hL_fac : L = C (L.leadingCoeff * (L.roots.map (fun r => -r)).prod) *
      (L.roots.map (fun r => 1 - C r⁻¹ * X)).prod := by
    conv_lhs => rw [hprod, hlin]
    have hc : (L.roots.map (fun r => C (-r))).prod = C (L.roots.map (fun r => -r)).prod := by
      have hmap : L.roots.map (fun r => C (-r)) = (L.roots.map (fun x => -x)).map C := by
        rw [Multiset.map_map]; rfl
      rw [hmap, map_multiset_prod]
    rw [hc, C_mul, mul_assoc]
  have hev := congrArg (eval (0 : ℂ)) hL_fac
  rw [hL0, eval_mul, eval_C, eval_multiset_prod] at hev
  have hev1 : (Multiset.map (eval 0) (L.roots.map (fun r => 1 - C r⁻¹ * X))).prod = 1 := by
    rw [Multiset.map_map]
    have h1 : Multiset.map ((eval 0) ∘ (fun r : ℂ => 1 - C r⁻¹ * X)) L.roots =
        Multiset.map (fun _ => (1 : ℂ)) L.roots :=
      Multiset.map_congr rfl fun r _ => by simp
    rw [h1, Multiset.prod_map_one]
  rw [hev1, mul_one] at hev
  conv_lhs => rw [hL_fac, ← hev, C_1, one_mul]
  rw [Multiset.map_map]
  rfl

lemma galoisCharSum_eq_neg_sum_pow_roots {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q)) (hA : A.Nonempty)
    (e' : ZMod q → ℕ) (hnot : ¬ (∀ a ∈ A, orderOf χ' ∣ e' a)) :
    galoisCharSum q k χ' A e' =
      -((Lpoly χ' A e').roots.map (fun r => (r⁻¹) ^ k)).sum := by
  let L := Lpoly χ' A e'
  let αs : Multiset ℂ := L.roots.map (·⁻¹)
  let Lps : PowerSeries ℂ := (L : PowerSeries ℂ)
  let Eps : PowerSeries ℂ := ∏ P ∈ irredMonicsUpTo q k,
    (1 - PowerSeries.C (polyChar χ' A e' P) * PowerSeries.X ^ P.natDegree)⁻¹
  have hLps0 : PowerSeries.constantCoeff Lps ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_zero_Lpoly hq χ' A hA e']
    exact one_ne_zero
  have hEps0 : PowerSeries.constantCoeff Eps ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
    rw [mem_irredMonicsUpTo hq] at hP
    have hPpos : P.natDegree ≠ 0 := (natDegree_pos_of_monic_irred hP.1 hP.2.1).ne'
    rw [PowerSeries.constantCoeff_inv]
    simp [hPpos]
  have hdvd : PowerSeries.X ^ (k + 1) ∣ (Eps - Lps) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, sub_eq_zero]
    rw [prod_irred_coeff_eq_Lcoeff hq χ' A e' n (Nat.lt_succ_iff.mp hn)]
    have hcoeff_ps : PowerSeries.coeff n Lps = L.coeff n := by
      dsimp [Lps]
      exact Polynomial.coeff_coe L n
    rw [hcoeff_ps]
    by_cases hnA : n < A.card
    · exact (coeff_Lpoly_of_lt χ' A e' hnA).symm
    · have hge : A.card ≤ n := Nat.le_of_not_lt hnA
      rw [coeff_Lpoly_of_ge χ' A e' hge, Lcoeff_eq_zero_of_ge hq χ' A hA e' hnot hge]
  have hlog_eq := coeff_logDeriv_congr_of_X_pow_dvd hEps0 hLps0 hdvd k le_rfl
  have hLHS : PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative Eps * Eps⁻¹) =
      galoisCharSum q k χ' A e' := by
    dsimp [Eps]
    rw [logDeriv_finset_prod]
    · have hinv : ∀ P ∈ irredMonicsUpTo q k,
          PowerSeries.X *
              PowerSeries.derivative
                (1 - PowerSeries.C (polyChar χ' A e' P) * PowerSeries.X ^ P.natDegree)⁻¹ *
              ((1 - PowerSeries.C (polyChar χ' A e' P) * PowerSeries.X ^ P.natDegree)⁻¹)⁻¹ =
            -(PowerSeries.X *
              PowerSeries.derivative
                (1 - PowerSeries.C (polyChar χ' A e' P) * PowerSeries.X ^ P.natDegree) *
              (1 - PowerSeries.C (polyChar χ' A e' P) * PowerSeries.X ^ P.natDegree)⁻¹) := by
        intro P hP
        rw [mem_irredMonicsUpTo hq] at hP
        have hPpos : P.natDegree ≠ 0 := (natDegree_pos_of_monic_irred hP.1 hP.2.1).ne'
        refine logDeriv_inv_eq ?_
        simp [hPpos]
      rw [Finset.sum_congr rfl hinv, map_sum]
      have hterm : ∀ P ∈ irredMonicsUpTo q k,
          PowerSeries.coeff k
              (-(PowerSeries.X *
                PowerSeries.derivative
                  (1 - PowerSeries.C (polyChar χ' A e' P) * PowerSeries.X ^ P.natDegree) *
                (1 - PowerSeries.C (polyChar χ' A e' P) * PowerSeries.X ^ P.natDegree)⁻¹)) =
            if P.natDegree ∣ k then
              (P.natDegree : ℂ) * (polyChar χ' A e' P) ^ (k / P.natDegree)
            else 0 := by
        intro P hP
        rw [mem_irredMonicsUpTo hq] at hP
        have hPpos : 1 ≤ P.natDegree := natDegree_pos_of_monic_irred hP.1 hP.2.1
        exact coeff_one_sub_inv_mul_deriv (polyChar χ' A e' P) hPpos hk
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, galoisCharSum_eq_sum_irred hq hk]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext P
      rw [Finset.mem_filter, mem_irredMonicsUpTo hq, mem_irredMonicsDividing hq hk]
      constructor
      · rintro ⟨⟨hm, hi, _⟩, hd⟩; exact ⟨hm, hi, hd⟩
      · rintro ⟨hm, hi, hd⟩; exact ⟨⟨hm, hi, Nat.le_of_dvd hk hd⟩, hd⟩
    · intro P hP
      rw [mem_irredMonicsUpTo hq] at hP
      have hPpos : P.natDegree ≠ 0 := (natDegree_pos_of_monic_irred hP.1 hP.2.1).ne'
      rw [PowerSeries.constantCoeff_inv]
      simp [hPpos]
  have hRHS : PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative Lps * Lps⁻¹) =
      -(L.roots.map (fun r => (r⁻¹) ^ k)).sum := by
    have hLps_eq : Lps =
        (αs.map (fun α => 1 - PowerSeries.C α * PowerSeries.X)).prod := by
      dsimp [Lps, L, αs]
      have hlp := Lpoly_eq_prod_roots hq χ' A hA e'
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      conv_lhs => rw [hlp]
      rw [map_multiset_prod, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => ?_)
      simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rw [hLps_eq, logDeriv_multiset_prod]
    · rw [map_multiset_sum, Multiset.map_map]
      have hterm : ∀ α ∈ αs,
          PowerSeries.coeff k
              (PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C α * PowerSeries.X) *
                (1 - PowerSeries.C α * PowerSeries.X)⁻¹) =
            -(α ^ k) := by
        intro α _
        have h1 := coeff_one_sub_inv_mul_deriv α (d := 1) (k := k) le_rfl hk
        simp only [one_dvd, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one, pow_one] at h1
        rw [← neg_eq_iff_eq_neg, ← map_neg]
        simpa [pow_one] using h1
      have hsum : (Multiset.map (PowerSeries.coeff k ∘
          fun f => PowerSeries.X * PowerSeries.derivative f * f⁻¹)
          (αs.map fun α => 1 - PowerSeries.C α * PowerSeries.X)).sum =
          (αs.map (fun α => -(α ^ k))).sum := by
        congr 1
        rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun α hα => hterm α hα
      rw [hsum]
      have hneg_sum : (αs.map (fun α => -(α ^ k))).sum = -(αs.map (fun α => α ^ k)).sum := by
        have hneg_map : αs.map (fun α => -(α ^ k)) = (αs.map (fun α => α ^ k)).map Neg.neg :=
          (Multiset.map_map Neg.neg (fun α => α ^ k) αs).symm
        rw [hneg_map, Multiset.sum_map_neg]
        simp
      rw [hneg_sum]
      congr 1
      dsimp [αs]
      rw [Multiset.map_map]
      rfl
    · intro f hf
      rw [Multiset.mem_map] at hf
      obtain ⟨α, _, rfl⟩ := hf
      simp
  rw [← hLHS, hlog_eq, hRHS]

end PowerSeriesLogDeriv

section RayLimitLemma

lemma sum_multiset_map_eq_sum_count {M : Multiset ℂ} {T : Finset ℂ}
    (hMT : ∀ x ∈ M, x ∈ T) (f : ℂ → ℂ) :
    (M.map f).sum = ∑ x ∈ T, (M.count x : ℂ) * f x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have haT : a ∈ T := hMT a (Multiset.mem_cons_self a s)
    have hsT : ∀ x ∈ s, x ∈ T := fun x hx => hMT x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, ih hsT]
    have hsplit : ∀ x ∈ T, (((Multiset.count x (a ::ₘ s)) : ℂ) * f x) =
        (if x = a then f a else 0) + (s.count x : ℂ) * f x := by
      intro x _
      by_cases hxa : x = a
      · subst hxa; simp [Multiset.count_cons_self]; ring
      · simp [Multiset.count_cons_of_ne hxa, hxa]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [haT]

lemma ray_limit_norm_le_sqrt (αs : Multiset ℂ) {q : ℝ} (hq : 0 < q)
    (hbound : ∃ (k₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k ≥ k₀,
      ‖(αs.map (fun α => α ^ (2 * k))).sum‖ ≤ C * q ^ k) :
    ∀ α ∈ αs, ‖α‖ ≤ Real.sqrt q := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨α₀, hα₀_mem, hα₀_gt⟩ := hcontra
  obtain ⟨k₀, C, hC0, hk_bound⟩ := hbound
  let βs : Multiset ℂ := αs.map (fun α => α ^ 2)
  let S : Finset ℂ := βs.toFinset
  let γ₀ : ℂ := α₀ ^ 2
  have hγ₀_mem : γ₀ ∈ S := Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hα₀_mem)
  have hS_ne : S.Nonempty := ⟨γ₀, hγ₀_mem⟩
  obtain ⟨γ₁, hγ₁_mem, hγ₁_max⟩ := Finset.exists_max_image S (fun γ => ‖γ‖) hS_ne
  let M : ℝ := ‖γ₁‖
  have hq_lt_γ₀ : q < ‖γ₀‖ := by
    have h1 : Real.sqrt q < ‖α₀‖ := hα₀_gt
    have h2 : (Real.sqrt q) ^ 2 < ‖α₀‖ ^ 2 := by nlinarith [Real.sqrt_nonneg q]
    rw [Real.sq_sqrt hq.le] at h2
    simpa [γ₀, norm_pow] using h2
  have hq_lt_M : q < M := hq_lt_γ₀.trans_le (hγ₁_max γ₀ hγ₀_mem)
  have hM_pos : 0 < M := hq.trans hq_lt_M
  have hγ₁_ne0 : γ₁ ≠ 0 := norm_pos_iff.mp hM_pos
  have hsum_eq : ∀ k : ℕ, (αs.map (fun α => α ^ (2 * k))).sum =
      ∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k := by
    intro k
    have hmap : αs.map (fun α => α ^ (2 * k)) = βs.map (fun γ => γ ^ k) := by
      dsimp [βs]
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun α _ => ?_
      change α ^ (2 * k) = (α ^ 2) ^ k
      rw [pow_mul]
    rw [hmap]
    exact sum_multiset_map_eq_sum_count (fun γ hγ => Multiset.mem_toFinset.mpr hγ) (fun γ => γ ^ k)
  let m₁ : ℕ := βs.count γ₁
  have hm₁_pos : 1 ≤ m₁ := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hγ₁_mem)
  have hm₁_ge1 : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁_pos
  have hdiff_ne : ∀ γ ∈ S.erase γ₁, ‖1 - γ * γ₁⁻¹‖ ≠ 0 := by
    intro γ hγ
    rw [Finset.mem_erase] at hγ
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro heq
    have : γ = γ₁ := by
      have := congrArg (· * γ₁) heq.symm
      simpa [mul_assoc, inv_mul_cancel₀ hγ₁_ne0] using this
    exact hγ.1 this
  let K₀ : ℝ := ∑ k ∈ Finset.range k₀, ‖∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k‖ * M⁻¹ ^ k
  have hK₀_nn : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity)
  have hqM_lt : q / M < 1 := (div_lt_one hM_pos).mpr hq_lt_M
  have h1qM_pos : 0 < 1 - q / M := sub_pos.mpr hqM_lt
  let B₀ : ℝ := K₀ + C / (1 - q / M)
  have hB₀_nn : 0 ≤ B₀ := add_nonneg hK₀_nn (div_nonneg hC0 h1qM_pos.le)
  let E_sum : ℝ := ∑ γ ∈ S.erase γ₁, 4 * (βs.count γ : ℝ) / ‖1 - γ * γ₁⁻¹‖
  have hE_nn : 0 ≤ E_sum := Finset.sum_nonneg fun γ _ => div_nonneg (by positivity) (norm_nonneg _)
  let T_inv : ℝ := ∑ γ ∈ S.erase γ₁, 1 / ‖1 - γ * γ₁⁻¹‖
  have hT_nn : 0 ≤ T_inv := Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (norm_nonneg _)
  let η : ℝ := 1 / (4 + 2 * T_inv + 4 * (B₀ + E_sum + 2))
  have hden_pos : 0 < 4 + 2 * T_inv + 4 * (B₀ + E_sum + 2) := by positivity
  have hden_ge4 : 4 ≤ 4 + 2 * T_inv + 4 * (B₀ + E_sum + 2) := by linarith
  have hη_pos : 0 < η := div_pos zero_lt_one hden_pos
  have hη_le_half : η ≤ 1 / 2 := by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let r : ℝ := 1 - η
  have hr_pos : 0 < r := by
    have : η < 1 := hη_le_half.trans_lt (by norm_num)
    exact sub_pos.mpr this
  have hr_lt : r < 1 := sub_lt_self 1 hη_pos
  have hη_le_half_diff : ∀ γ ∈ S.erase γ₁, η ≤ ‖1 - γ * γ₁⁻¹‖ / 2 := by
    intro γ hγ
    have hpos_d : 0 < ‖1 - γ * γ₁⁻¹‖ := lt_of_le_of_ne (norm_nonneg _) (hdiff_ne γ hγ).symm
    have hle_T : 1 / ‖1 - γ * γ₁⁻¹‖ ≤ T_inv :=
      Finset.single_le_sum (fun _ _ => div_nonneg zero_le_one (norm_nonneg _)) hγ
    have h2 : 2 / ‖1 - γ * γ₁⁻¹‖ ≤ 4 + 2 * T_inv + 4 * (B₀ + E_sum + 2) := by
      have : 2 / ‖1 - γ * γ₁⁻¹‖ = 2 * (1 / ‖1 - γ * γ₁⁻¹‖) := by ring
      rw [this]
      linarith
    dsimp [η]
    calc
      1 / (4 + 2 * T_inv + 4 * (B₀ + E_sum + 2))
        ≤ 1 / (2 / ‖1 - γ * γ₁⁻¹‖) := one_div_le_one_div_of_le (by positivity) h2
      _ = ‖1 - γ * γ₁⁻¹‖ / 2 := by rw [one_div_div]
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hr_lt
  let N : ℕ := max k₀ N₀
  have hk₀_le_N : k₀ ≤ N := le_max_left _ _
  have hrN_lt : r ^ N ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt.le (le_max_right k₀ N₀)).trans hN₀.le
  let z : ℂ := (r : ℂ) * γ₁⁻¹
  have hz_norm : ‖z‖ = r * M⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_inv]
  have hγz_lt : ∀ γ ∈ S, ‖γ * z‖ ≤ r := by
    intro γ hγ
    rw [norm_mul, hz_norm]
    have hleM : ‖γ‖ ≤ M := hγ₁_max γ hγ
    have hdiv1 : ‖γ‖ * M⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hM_pos).mpr hleM
    calc
      ‖γ‖ * (r * M⁻¹) = (‖γ‖ * M⁻¹) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hdiv1 hr_pos.le
      _ = r := one_mul r
  have hid : (∑ k ∈ Finset.range N, (∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k) =
      ∑ γ ∈ S, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have hne1 : 1 - γ * z ≠ 0 := by
      intro h0
      have h1 : ‖γ * z‖ = 1 := by
        have := sub_eq_zero.mp h0
        rw [← this, norm_one]
      have hle := hγz_lt γ hγ
      linarith
    have hmul_pow : (∑ x ∈ Finset.range N, (βs.count γ : ℂ) * γ ^ x * z ^ x) =
        (βs.count γ : ℂ) * ∑ x ∈ Finset.range N, (γ * z) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [z]
      ring
    rw [hmul_pow]
    congr 1
    exact eq_div_of_mul_eq hne1 (geom_sum_mul_neg (γ * z) N)
  have hLHS_ub : ‖∑ k ∈ Finset.range N, (∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k‖ ≤ B₀ := by
    have hsplit_range : Finset.range N = Finset.range k₀ ∪ Finset.Ico k₀ N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_range : Disjoint (Finset.range k₀) (Finset.Ico k₀ N) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [hsplit_range, Finset.sum_union hdisj_range]
    refine (norm_add_le _ _).trans ?_
    have hpart1 : ‖∑ k ∈ Finset.range k₀, (∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k‖ ≤ K₀ := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_pow, hz_norm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) hr_lt.le) k
    have hpart2 : ‖∑ k ∈ Finset.Ico k₀ N, (∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k‖ ≤
        C / (1 - q / M) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm2 : ∀ k ∈ Finset.Ico k₀ N,
          ‖(∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k‖ ≤ C * (q / M) ^ k := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [norm_mul, norm_pow, hz_norm, ← hsum_eq k]
        have h1 := hk_bound k hk.1
        have h2 : (r * M⁻¹) ^ k ≤ (M⁻¹) ^ k :=
          pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) hr_lt.le) k
        calc
          ‖(αs.map (fun α => α ^ (2 * k))).sum‖ * (r * M⁻¹) ^ k
            ≤ (C * q ^ k) * (M⁻¹) ^ k := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = C * (q / M) ^ k := by rw [div_eq_mul_inv, mul_pow]; ring
      refine (Finset.sum_le_sum hterm2).trans ?_
      rw [← Finset.mul_sum]
      have hsub_sum : ∑ k ∈ Finset.Ico k₀ N, (q / M) ^ k ≤ ∑ k ∈ Finset.range N, (q / M) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun _ _ _ => by positivity
      have hbound_geom : ∑ k ∈ Finset.range N, (q / M) ^ k ≤ 1 / (1 - q / M) := by
        have hgeom : (∑ k ∈ Finset.range N, (q / M) ^ k) * (1 - q / M) = 1 - (q / M) ^ N :=
          geom_sum_mul_neg (q / M) N
        rw [le_div_iff₀ h1qM_pos, hgeom]
        exact sub_le_self 1 (pow_nonneg (by positivity) N)
      calc
        C * ∑ k ∈ Finset.Ico k₀ N, (q / M) ^ k
          ≤ C * ∑ k ∈ Finset.range N, (q / M) ^ k :=
              mul_le_mul_of_nonneg_left hsub_sum hC0
        _ ≤ C * (1 / (1 - q / M)) := mul_le_mul_of_nonneg_left hbound_geom hC0
        _ = C / (1 - q / M) := mul_one_div C (1 - q / M)
    exact add_le_add hpart1 hpart2
  have hRHS_lb : B₀ + 1 < ‖∑ γ ∈ S, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ := by
    rw [← Finset.add_sum_erase S _ hγ₁_mem]
    have hmain : (m₁ : ℝ) / (2 * η) ≤
        ‖(m₁ : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z))‖ := by
      have hγ₁z : γ₁ * z = (r : ℂ) := by
        dsimp [z]; rw [mul_left_comm, mul_inv_cancel₀ hγ₁_ne0, mul_one]
      rw [hγ₁z, norm_mul, Complex.norm_natCast, norm_div]
      have hnum : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - (r : ℂ) ^ N‖ := by
        have hrew : (1 : ℂ) - (r : ℂ) ^ N = ((1 - r ^ N : ℝ) : ℂ) := by push_cast; rfl
        rw [hrew, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr_pos.le hr_lt.le))]
        linarith [hrN_lt]
      have hden : ‖(1 : ℂ) - (r : ℂ)‖ = η := by
        have hrew : (1 : ℂ) - (r : ℂ) = (η : ℂ) := by dsimp [r]; push_cast; ring
        rw [hrew, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      rw [hden]
      calc
        (m₁ : ℝ) / (2 * η) = (m₁ : ℝ) * ((1 / 2) / η) := by ring
        _ ≤ (m₁ : ℝ) * (‖(1 : ℂ) - (r : ℂ) ^ N‖ / η) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hη_pos.le) (by positivity)
    have herr : ‖∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ ≤ E_sum := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun γ hγ => ?_
      rw [norm_mul, Complex.norm_natCast, norm_div]
      have hnum_ub : ‖1 - (γ * z) ^ N‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_pow]
        have hpow_le : ‖γ * z‖ ^ N ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) ((hγz_lt γ (Finset.erase_subset _ _ hγ)).trans hr_lt.le)
        linarith
      have hden_lb : ‖1 - γ * γ₁⁻¹‖ / 2 ≤ ‖1 - γ * z‖ := by
        have hrew : (1 : ℂ) - γ * γ₁⁻¹ = (1 - γ * z) - (η : ℂ) * (γ * γ₁⁻¹) := by
          dsimp [z, r]
          push_cast
          ring
        have htri : ‖1 - γ * γ₁⁻¹‖ ≤ ‖1 - γ * z‖ + η * ‖γ * γ₁⁻¹‖ := by
          rw [hrew]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
        have hgg₁ : ‖γ * γ₁⁻¹‖ ≤ 1 := by
          rw [norm_mul, norm_inv, ← div_eq_mul_inv]
          exact (div_le_one hM_pos).mpr (hγ₁_max γ (Finset.erase_subset _ _ hγ))
        have hη_h := hη_le_half_diff γ hγ
        have hmul_η : η * ‖γ * γ₁⁻¹‖ ≤ η := mul_le_of_le_one_right hη_pos.le hgg₁
        linarith
      have hpos_d : 0 < ‖1 - γ * γ₁⁻¹‖ / 2 :=
        half_pos (lt_of_le_of_ne (norm_nonneg _) (hdiff_ne γ hγ).symm)
      calc
        (βs.count γ : ℝ) * (‖1 - (γ * z) ^ N‖ / ‖1 - γ * z‖)
          ≤ (βs.count γ : ℝ) * (2 / (‖1 - γ * γ₁⁻¹‖ / 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div₀ (by norm_num) hnum_ub hpos_d hden_lb
        _ = 4 * (βs.count γ : ℝ) / ‖1 - γ * γ₁⁻¹‖ := by ring
    have hm_div : B₀ + E_sum + 1 < (m₁ : ℝ) / (2 * η) := by
      have hden_eq : 1 / (2 * η) = 2 + T_inv + 2 * (B₀ + E_sum + 2) := by
        dsimp [η]; field_simp [hden_pos.ne']; ring
      have h1 : B₀ + E_sum + 1 < 1 / (2 * η) := by
        rw [hden_eq]
        have : 0 ≤ B₀ := hB₀_nn
        have : 0 ≤ E_sum := hE_nn
        have : 0 ≤ T_inv := hT_nn
        linarith
      have h2 : 1 / (2 * η) ≤ (m₁ : ℝ) / (2 * η) :=
        div_le_div_of_nonneg_right hm₁_ge1 (by positivity)
      exact h1.trans_le h2
    have hrev := norm_sub_le_norm_add
      ((m₁ : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z)))
      (∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z)))
    have hmain' : (m₁ : ℝ) / (2 * η) ≤
        ‖(↑(βs.count γ₁) : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z))‖ := hmain
    have hlt1 : B₀ + 1 < (m₁ : ℝ) / (2 * η) - E_sum := by linarith
    have hle1 : (m₁ : ℝ) / (2 * η) - E_sum ≤
        ‖(↑(βs.count γ₁) : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z))‖ -
          ‖∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ := by
      linarith
    have hle2 : ‖(↑(βs.count γ₁) : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z))‖ -
        ‖∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ ≤
        ‖(↑(βs.count γ₁) : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z)) +
          ∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ := by
      linarith
    exact hlt1.trans_le (hle1.trans hle2)
  rw [hid] at hLHS_ub
  exact absurd (hRHS_lb.trans_le hLHS_ub) (by linarith)

theorem norm_charSum_le_of_even_power_bound {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (A : Finset (ZMod q)) (hA : A.Nonempty)
    (e' : ZMod q → ℕ) (hnot : ¬ (∀ a ∈ A, orderOf χ' ∣ e' a))
    (hbound : ∃ (k₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k ≥ k₀,
      ‖galoisCharSum q (2 * k) χ' A e'‖ ≤ C * (q : ℝ) ^ k) :
    ‖∑ x : ZMod q, χ' (∏ a ∈ A, (x - a) ^ e' a)‖ ≤
      ((A.card : ℝ) - 1) * Real.sqrt (q : ℝ) := by
  let L := Lpoly χ' A e'
  let αs : Multiset ℂ := L.roots.map (·⁻¹)
  obtain ⟨k₀, C, hC0, hk_bound⟩ := hbound
  have hα_bound : ∃ (k₀' : ℕ) (C' : ℝ), 0 ≤ C' ∧ ∀ k ≥ k₀',
      ‖(αs.map (fun α => α ^ (2 * k))).sum‖ ≤ C' * (q : ℝ) ^ k := by
    refine ⟨max k₀ 1, C, hC0, fun k hk => ?_⟩
    have hk1 : 1 ≤ 2 * k := by omega
    have hpow := galoisCharSum_eq_neg_sum_pow_roots hq hk1 χ' A hA e' hnot
    have hrew : (αs.map (fun α => α ^ (2 * k))).sum =
        (L.roots.map (fun r => (r⁻¹) ^ (2 * k))).sum := by
      dsimp [αs]
      rw [Multiset.map_map]
      rfl
    have hpow' : -(L.roots.map (fun r => (r⁻¹) ^ (2 * k))).sum = galoisCharSum q (2 * k) χ' A e' :=
      hpow.symm
    rw [hrew, ← norm_neg, hpow']
    exact hk_bound k ((le_max_left _ _).trans hk)
  have hroot_le : ∀ α ∈ αs, ‖α‖ ≤ Real.sqrt (q : ℝ) :=
    ray_limit_norm_le_sqrt αs (by exact_mod_cast hq.pos) hα_bound
  have hS1 : galoisCharSum q 1 χ' A e' = -(αs.map (fun α => α ^ 1)).sum := by
    simpa [αs] using galoisCharSum_eq_neg_sum_pow_roots hq le_rfl χ' A hA e' hnot
  rw [← galoisCharSum_one hq χ' A e', hS1, norm_neg]
  have hsum_le : ‖(αs.map (fun α => α ^ 1)).sum‖ ≤ (αs.card : ℝ) * Real.sqrt (q : ℝ) := by
    have hle1 := multiset_norm_sum_le_card_mul (αs.map (fun α => α ^ 1)) (Real.sqrt_nonneg _)
      (fun x hx => by
        rw [Multiset.mem_map] at hx
        obtain ⟨α, hα, rfl⟩ := hx
        simpa using hroot_le α hα)
    simpa [Multiset.card_map] using hle1
  have hcard_le : (αs.card : ℝ) ≤ (A.card : ℝ) - 1 := by
    have h1 : αs.card ≤ L.natDegree := by
      dsimp [αs]
      rw [Multiset.card_map]
      exact Polynomial.card_roots' L
    have h2 : L.natDegree ≤ A.card - 1 := natDegree_Lpoly_lt χ' A hA e'
    have h3 : (αs.card : ℕ) ≤ A.card - 1 := h1.trans h2
    have hpos : 1 ≤ A.card := hA.card_pos
    have : (αs.card : ℝ) ≤ ((A.card - 1 : ℕ) : ℝ) := by exact_mod_cast h3
    rwa [Nat.cast_sub hpos, Nat.cast_one] at this
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (Real.sqrt_nonneg _))

end RayLimitLemma

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
