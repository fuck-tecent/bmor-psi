import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Algebraic Independence of Generic Linear Forms

For a field extension `L / K` and `ξ : Fin 3 → L` with an algebraically independent subset
`ξ ∘ f` of size `m`, the `m` generic linear forms `w_j = -∑ i, u_{j, i} ξ_i` together with all
entries `u_{j, i}` (`j : Fin (m + 1), i : Fin 3`) are algebraically independent over `K`.
Moreover, if `ξ ∘ f` is a transcendence basis of `L / K`, then `L(u)` is algebraic (and finite)
over `K(u, w_0, ..., w_{m-1})`.
-/

namespace Nesterenko1996.ChowForm

open MvPolynomial

/-- The `j`-th generic linear form `-∑ i : Fin 3, X (j, i) * C (ξ i)` in `L[u_{j, i}]`. -/
noncomputable def linForm (L : Type*) [CommRing L] (ξ : Fin 3 → L) (r : ℕ) (j : Fin r) :
    MvPolynomial (Fin r × Fin 3) L :=
  -∑ i : Fin 3, MvPolynomial.X (j, i) * MvPolynomial.C (ξ i)

/-- The `4 m + 3` base variables: all `u_{j, i}` (`j : Fin (m+1), i : Fin 3`) plus `u_{j, 0}`
for `j : Fin m`. -/
abbrev baseVar (m : ℕ) := (Fin (m + 1) × Fin 3) ⊕ Fin m

/-- The generic-hyperplane evaluation on the `4 m + 3` base variables. -/
noncomputable def phiBase (K L : Type*) [CommRing K] [CommRing L] [Algebra K L]
    (ξ : Fin 3 → L) (m : ℕ) :
    MvPolynomial (baseVar m) K →ₐ[K] MvPolynomial (Fin (m + 1) × Fin 3) L :=
  MvPolynomial.aeval
    (Sum.elim MvPolynomial.X (fun j : Fin m => linForm L ξ (m + 1) j.castSucc))

section ScalingHelpers

private lemma poly_natDegree_X_mul_C_add_C_pow_le {R : Type*} [CommRing R]
    (a b : R) (k : ℕ) :
    ((Polynomial.X * Polynomial.C a + Polynomial.C b) ^ k).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.X * Polynomial.C a + Polynomial.C b).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp only [Polynomial.natDegree_C, max_le_iff, Nat.zero_le, and_true]
      exact (Polynomial.natDegree_mul_le).trans (by
        simpa [Polynomial.natDegree_C] using Polynomial.natDegree_X_le (R := R))
    omega

private lemma poly_coeff_X_mul_C_add_C_pow {R : Type*} [CommRing R]
    (a b : R) (k : ℕ) :
    ((Polynomial.X * Polynomial.C a + Polynomial.C b) ^ k).coeff k = a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, Polynomial.coeff_add, pow_succ]
    have h1 : (((Polynomial.X * Polynomial.C a + Polynomial.C b) ^ k) *
        Polynomial.C b).coeff (k + 1) = 0 := by
      rw [Polynomial.coeff_mul_C]
      have hdeg : ((Polynomial.X * Polynomial.C a + Polynomial.C b) ^ k).natDegree < k + 1 :=
        Nat.lt_succ_of_le (poly_natDegree_X_mul_C_add_C_pow_le a b k)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]
    rw [h1, add_zero, ← mul_assoc, Polynomial.coeff_mul_C,
      mul_comm _ Polynomial.X, Polynomial.coeff_X_mul, ih]

private lemma poly_coeff_prod_eq_prod_coeff {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (p : ι → Polynomial R) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) ∧
    (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hd_a : (p a).natDegree ≤ d a := hd a (Finset.mem_insert_self a s)
    have hd_s : ∀ i ∈ s, (p i).natDegree ≤ d i := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    obtain ⟨hcoeff_s, hdeg_s⟩ := ih hd_s
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨?_, (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hd_a hdeg_s)⟩
    rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (d a, ∑ i ∈ s, d i)]
    · rw [hcoeff_s]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : d a < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd_a h1), zero_mul]
      · have h2 : ∑ i ∈ s, d i < x.2 := by
          by_contra hle
          have hx1 : x.1 = d a := by omega
          have hx2 : x.2 = ∑ i ∈ s, d i := by omega
          exact hne (Prod.ext hx1 hx2)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_s h2), mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_antidiagonal.mpr rfl)).elim

end ScalingHelpers

/-- The diagonal predicate on `Fin (m + 1) × Fin 3` determined by `f : Fin m ↪ Fin 3`. -/
private def isDiag {m : ℕ} (f : Fin m ↪ Fin 3) (p : Fin (m + 1) × Fin 3) : Prop :=
  ∃ j : Fin m, p = (j.castSucc, f j)

private noncomputable instance {m : ℕ} (f : Fin m ↪ Fin 3) : DecidablePred (isDiag f) :=
  fun _ => Classical.propDecidable _

/-- Weight on `baseVar m`: diagonal entries `(j.castSucc, f j)` and `Sum.inr j` have weight `1`. -/
private noncomputable def wBase {m : ℕ} (f : Fin m ↪ Fin 3) (v : baseVar m) : ℕ :=
  match v with
  | Sum.inl p => if isDiag f p then 1 else 0
  | Sum.inr _ => 1

/-- Total diagonal weight of a monomial exponent `e : baseVar m →₀ ℕ`. -/
private noncomputable def wExp {m : ℕ} (f : Fin m ↪ Fin 3) (e : baseVar m →₀ ℕ) : ℕ :=
  ∑ v ∈ e.support, e v * wBase f v

private lemma wExp_eq_sum {m : ℕ} (f : Fin m ↪ Fin 3) (e : baseVar m →₀ ℕ) :
    wExp f e = ∑ j : Fin m, (e (Sum.inl (j.castSucc, f j)) + e (Sum.inr j)) := by
  classical
  unfold wExp
  have hsup : ∑ v ∈ e.support, e v * wBase f v = ∑ v : baseVar m, e v * wBase f v := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro v _ hv
    simp [Finsupp.notMem_support_iff.mp hv]
  rw [hsup, Fintype.sum_sum_type, Finset.sum_add_distrib]
  congr 1
  · simp only [wBase, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp => Classical.choose (Finset.mem_filter.mp hp).2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : isDiag f p₁ := (Finset.mem_filter.mp hp₁).2
      have h2 : isDiag f p₂ := (Finset.mem_filter.mp hp₂).2
      rw [Classical.choose_spec h1, Classical.choose_spec h2, heq]
    · intro j _
      refine ⟨(j.castSucc, f j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩, ?_⟩
      have hspec := Classical.choose_spec (show isDiag f (j.castSucc, f j) from ⟨j, rfl⟩)
      have hfst := congr_arg Prod.fst hspec
      exact Fin.castSucc_injective m hfst.symm
    · intro p hp
      have h1 : isDiag f p := (Finset.mem_filter.mp hp).2
      conv_lhs => rw [Classical.choose_spec h1]
  · simp [wBase]

/-- Key theorem: the `4 m + 3` base elements `u_{j, i}` and `w_0, ..., w_{m-1}` are algebraically
independent over `K` whenever `ξ ∘ f` (`f : Fin m ↪ Fin 3`) is algebraically independent over `K`.
-/
theorem phiBase_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ξ : Fin 3 → L} {m : ℕ} (f : Fin m ↪ Fin 3)
    (hξ : AlgebraicIndependent K (ξ ∘ f)) :
    Function.Injective (phiBase K L ξ m) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  set S_u := MvPolynomial (Fin (m + 1) × Fin 3) L
  -- Scaling algebra hom `scaleT : S_u →ₐ[L] Polynomial S_u` multiplying diagonal X's by T
  let scaleT : S_u →ₐ[L] Polynomial S_u :=
    MvPolynomial.aeval fun p =>
      if isDiag f p then Polynomial.X * Polynomial.C (MvPolynomial.X p)
      else Polynomial.C (MvPolynomial.X p)
  have hscale_zero : scaleT (phiBase K L ξ m P) = 0 := by rw [hP, map_zero]
  -- Evaluate `scaleT ∘ phiBase` on each variable `v : baseVar m`
  let topVal : baseVar m → S_u := fun v =>
    match v with
    | Sum.inl p => MvPolynomial.X p
    | Sum.inr j => -(MvPolynomial.X (j.castSucc, f j) * MvPolynomial.C (ξ (f j)))
  let restVal : baseVar m → S_u := fun v =>
    match v with
    | Sum.inl _ => 0
    | Sum.inr j =>
      -∑ i ∈ Finset.univ.erase (f j), MvPolynomial.X (j.castSucc, i) * MvPolynomial.C (ξ i)
  have halgC : ∀ r : L, algebraMap L (Polynomial S_u) r = Polynomial.C (MvPolynomial.C r) := fun r => by
    rw [IsScalarTower.algebraMap_apply L S_u (Polynomial S_u), Polynomial.algebraMap_eq]
    rfl
  have hvar : ∀ v : baseVar m,
      scaleT (phiBase K L ξ m (MvPolynomial.X v)) =
        if wBase f v = 1 then Polynomial.X * Polynomial.C (topVal v) + Polynomial.C (restVal v)
        else Polynomial.C (topVal v) := by
    intro v
    cases v with
    | inl p =>
      simp only [phiBase, aeval_X, Sum.elim_inl, scaleT, topVal, restVal, wBase]
      rw [aeval_X]
      by_cases hp : isDiag f p <;> simp [hp]
    | inr j =>
      simp only [phiBase, aeval_X, Sum.elim_inr, linForm, wBase, ↓reduceIte, topVal, restVal]
      rw [map_neg, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (f j)), neg_add]
      congr 1
      · rw [map_mul, aeval_X, aeval_C, halgC]
        have hdiag : isDiag f (j.castSucc, f j) := ⟨j, rfl⟩
        simp only [hdiag, ↓reduceIte]
        rw [mul_assoc, ← map_mul, map_neg]
        ring
      · rw [map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_mul, aeval_X, aeval_C, halgC]
        have hndiag : ¬isDiag f (j.castSucc, i) := by
          rintro ⟨j', hj'⟩
          have hj : j' = j := Fin.castSucc_injective m (congr_arg Prod.fst hj').symm
          subst hj
          exact (Finset.mem_erase.mp hi).1 (congr_arg Prod.snd hj')
        simp only [hndiag, ↓reduceIte, ← map_mul]
  -- For any monomial `e`, compute `natDegree` bound and top `T`-coefficient of `scaleT (phiBase (monomial e c))`
  have hmon : ∀ (e : baseVar m →₀ ℕ) (c : K),
      (scaleT (phiBase K L ξ m (MvPolynomial.monomial e c))).natDegree ≤ wExp f e ∧
      (scaleT (phiBase K L ξ m (MvPolynomial.monomial e c))).coeff (wExp f e) =
        MvPolynomial.C (algebraMap K L c) * ∏ v ∈ e.support, (topVal v) ^ (e v) := by
    intro e c
    rw [MvPolynomial.monomial_eq, map_mul, map_mul]
    have hCc : scaleT (phiBase K L ξ m (MvPolynomial.C c)) =
        Polynomial.C (MvPolynomial.C (algebraMap K L c)) := by
      rw [phiBase, aeval_C, IsScalarTower.algebraMap_apply K L S_u, AlgHom.commutes, halgC]
    rw [hCc]
    rw [Finsupp.prod, map_prod, map_prod]
    have hfac : ∀ v ∈ e.support,
        (scaleT (phiBase K L ξ m (MvPolynomial.X v)) ^ e v).natDegree ≤ e v * wBase f v ∧
        (scaleT (phiBase K L ξ m (MvPolynomial.X v)) ^ e v).coeff (e v * wBase f v) =
          (topVal v) ^ e v := by
      intro v _
      rw [hvar v]
      split_ifs with hw
      · rw [hw, mul_one]
        exact ⟨poly_natDegree_X_mul_C_add_C_pow_le _ _ _, poly_coeff_X_mul_C_add_C_pow _ _ _⟩
      · have hw0 : wBase f v = 0 := by
          cases v with
          | inl p => dsimp only [wBase] at hw ⊢; split_ifs at hw ⊢ <;> omega
          | inr j => simp [wBase] at hw
        rw [hw0, mul_zero, ← map_pow, Polynomial.natDegree_C, Polynomial.coeff_C_zero]
        exact ⟨Nat.zero_le _, rfl⟩
    obtain ⟨hprod_c, hprod_d⟩ :=
      poly_coeff_prod_eq_prod_coeff e.support
        (fun v => scaleT (phiBase K L ξ m (MvPolynomial.X v)) ^ e v)
        (fun v => e v * wBase f v) (fun v hv => (hfac v hv).1)
    have hprod_eq : (∏ v ∈ e.support, scaleT (phiBase K L ξ m (MvPolynomial.X v ^ e v))) =
        ∏ v ∈ e.support, scaleT (phiBase K L ξ m (MvPolynomial.X v)) ^ e v := by
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, map_pow]
    rw [hprod_eq]
    constructor
    · refine (Polynomial.natDegree_mul_le).trans ?_
      simpa [Polynomial.natDegree_C, wExp] using hprod_d
    · rw [Polynomial.coeff_C_mul]
      change MvPolynomial.C (algebraMap K L c) *
        (∏ v ∈ e.support, scaleT (phiBase K L ξ m (MvPolynomial.X v)) ^ e v).coeff
          (∑ v ∈ e.support, e v * wBase f v) = _
      rw [hprod_c]
      congr 1
      exact Finset.prod_congr rfl fun v hv => (hfac v hv).2
  -- Pick max weight `N` over `P.support`
  have hsup_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
  obtain ⟨e0, he0, he0_max⟩ := Finset.exists_max_image P.support (wExp f) hsup_ne
  set N := wExp f e0
  -- The `T^N` coefficient of `scaleT (phiBase P)` is 0
  have hcoeffN : (scaleT (phiBase K L ξ m P)).coeff N = 0 := by
    rw [hscale_zero, Polynomial.coeff_zero]
  rw [P.as_sum, map_sum, map_sum] at hcoeffN
  change (Polynomial.lcoeff S_u N) (∑ x ∈ P.support, _) = 0 at hcoeffN
  rw [map_sum] at hcoeffN
  change ∑ x ∈ P.support, (scaleT (phiBase K L ξ m (MvPolynomial.monomial x (P.coeff x)))).coeff N = 0 at hcoeffN
  -- Split off terms with `wExp f e = N` vs `< N`
  have hsumN :
      ∑ e ∈ P.support.filter (fun e => wExp f e = N),
        MvPolynomial.C (algebraMap K L (P.coeff e)) * ∏ v ∈ e.support, (topVal v) ^ (e v) = 0 := by
    rw [← hcoeffN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    split_ifs with hwe
    · rw [← hwe, (hmon e (P.coeff e)).2]
    · have hlt : wExp f e < N := lt_of_le_of_ne (he0_max e he) hwe
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hmon e (P.coeff e)).1 hlt)).symm
  -- Simplify each summand `∏ v ∈ e.support, (topVal v) ^ (e v)` into a single monomial in `S_u`!
  -- Define exponent map `projExp e : (Fin (m+1) × Fin 3) →₀ ℕ`:
  -- non-diag `p` gets `e (inl p)`, diag `(j.castSucc, f j)` gets `e (inl (j.castSucc, f j)) + e (inr j)`.
  let projExp : (baseVar m →₀ ℕ) → ((Fin (m + 1) × Fin 3) →₀ ℕ) := fun e =>
    Finsupp.equivFunOnFinite.symm fun p =>
      if h : isDiag f p then
        let j := Classical.choose h
        e (Sum.inl (j.castSucc, f j)) + e (Sum.inr j)
      else e (Sum.inl p)
  have hprod_mon : ∀ (e : baseVar m →₀ ℕ),
      ∏ v ∈ e.support, (topVal v) ^ (e v) =
        MvPolynomial.monomial (projExp e) (∏ j : Fin m, (-(ξ (f j))) ^ (e (Sum.inr j))) := by
    intro e
    have hsup1 : ∏ v ∈ e.support, (topVal v) ^ (e v) = ∏ v : baseVar m, (topVal v) ^ (e v) := by
      refine Finset.prod_subset (Finset.subset_univ _) ?_
      intro v _ hv
      simp [Finsupp.notMem_support_iff.mp hv]
    rw [hsup1, Fintype.prod_sum_type]
    have hrhs : (∏ j : Fin m, (topVal (Sum.inr j)) ^ e (Sum.inr j)) =
        (∏ j : Fin m, (MvPolynomial.X (j.castSucc, f j)) ^ e (Sum.inr j)) *
        MvPolynomial.C (∏ j : Fin m, (-(ξ (f j))) ^ e (Sum.inr j)) := by
      simp only [topVal]
      have : ∀ j : Fin m,
          (-(MvPolynomial.X (j.castSucc, f j) * MvPolynomial.C (ξ (f j)))) ^ e (Sum.inr j) =
          (MvPolynomial.X (j.castSucc, f j)) ^ e (Sum.inr j) *
          MvPolynomial.C ((-(ξ (f j))) ^ e (Sum.inr j)) := by
        intro j
        rw [← mul_neg, ← map_neg, mul_pow, map_pow]
      simp_rw [this, Finset.prod_mul_distrib, map_prod]
    rw [hrhs, ← mul_assoc, mul_comm _ (MvPolynomial.C _),
      MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
    congr 1
    -- Compare product over `p : Fin (m+1) × Fin 3` of `X p ^ (projExp e p)`
    have hdiag_prod :
        ∏ p : Fin (m + 1) × Fin 3, (MvPolynomial.X p : S_u) ^ (projExp e p) =
        (∏ p : Fin (m + 1) × Fin 3, (MvPolynomial.X p : S_u) ^ (e (Sum.inl p))) *
        (∏ j : Fin m, (MvPolynomial.X (j.castSucc, f j) : S_u) ^ (e (Sum.inr j))) := by
      have hsplit : ∀ p : Fin (m + 1) × Fin 3,
          (MvPolynomial.X p : S_u) ^ (projExp e p) =
          (MvPolynomial.X p : S_u) ^ (e (Sum.inl p)) *
          (if h : isDiag f p then (MvPolynomial.X p : S_u) ^ (e (Sum.inr (Classical.choose h))) else 1) := by
        intro p
        have hproj_p : projExp e p =
            if h : isDiag f p then
              e (Sum.inl ((Classical.choose h).castSucc, f (Classical.choose h))) +
              e (Sum.inr (Classical.choose h))
            else e (Sum.inl p) := rfl
        rw [hproj_p]
        split_ifs with h
        · have hp : p = ((Classical.choose h).castSucc, f (Classical.choose h)) := Classical.choose_spec h
          rw [← hp, pow_add]
        · rw [mul_one]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (isDiag f)]
      have hnot : ∏ p ∈ Finset.univ.filter (fun p => ¬isDiag f p),
          (if h : isDiag f p then (MvPolynomial.X p : S_u) ^ e (Sum.inr (Classical.choose h)) else 1) = 1 :=
        Finset.prod_eq_one fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      rw [hnot, mul_one]
      refine Finset.prod_bij (fun p hp => Classical.choose (Finset.mem_filter.mp hp).2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Classical.choose_spec (Finset.mem_filter.mp hp₁).2,
          Classical.choose_spec (Finset.mem_filter.mp hp₂).2, heq]
      · intro j _
        refine ⟨(j.castSucc, f j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩, ?_⟩
        have hs := Classical.choose_spec (show isDiag f (j.castSucc, f j) from ⟨j, rfl⟩)
        exact Fin.castSucc_injective m (congr_arg Prod.fst hs).symm
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        rw [dite_eq_left_of_eq_true (eq_true h1)]
        have hp_eq : p = ((Classical.choose h1).castSucc, f (Classical.choose h1)) :=
          Classical.choose_spec h1
        rw [← hp_eq]
    exact hdiag_prod.symm
  -- Now extract the `projExp e0`-coefficient of `hsumN`!
  have hcoeff_u0 := congr_arg (MvPolynomial.lcoeff L (projExp e0)) hsumN
  rw [map_zero, map_sum] at hcoeff_u0
  simp only [MvPolynomial.lcoeff_apply] at hcoeff_u0
  -- Build a nonzero polynomial `Q : MvPolynomial (Fin m) K` vanishing at `fun j => -(ξ (f j))`!
  let βOf : (baseVar m →₀ ℕ) → (Fin m →₀ ℕ) := fun e =>
    Finsupp.equivFunOnFinite.symm fun j => e (Sum.inr j)
  -- Key injectivity: on `{e | projExp e = projExp e0}`, `e` is uniquely determined by `βOf e`!
  have hβ_inj : ∀ e₁ e₂ : baseVar m →₀ ℕ,
      projExp e₁ = projExp e₂ → βOf e₁ = βOf e₂ → e₁ = e₂ := by
    intro e₁ e₂ hproj hβ
    ext v
    cases v with
    | inr j =>
      have := DFunLike.congr_fun hβ j
      simpa [βOf] using this
    | inl p =>
      have hp := DFunLike.congr_fun hproj p
      change (if h : isDiag f p then
          e₁ (Sum.inl ((Classical.choose h).castSucc, f (Classical.choose h))) +
          e₁ (Sum.inr (Classical.choose h))
        else e₁ (Sum.inl p)) =
        (if h : isDiag f p then
          e₂ (Sum.inl ((Classical.choose h).castSucc, f (Classical.choose h))) +
          e₂ (Sum.inr (Classical.choose h))
        else e₂ (Sum.inl p)) at hp
      split_ifs at hp with h
      · set j := Classical.choose h
        have hp_eq : p = (j.castSucc, f j) := Classical.choose_spec h
        have hj : e₁ (Sum.inr j) = e₂ (Sum.inr j) := by
          have := DFunLike.congr_fun hβ j
          simpa [βOf] using this
        rw [hp_eq]
        omega
      · exact hp
  set S_fiber := P.support.filter (fun e => wExp f e = N ∧ projExp e = projExp e0)
  let Q : MvPolynomial (Fin m) K :=
    ∑ e ∈ S_fiber, MvPolynomial.monomial (βOf e) (P.coeff e)
  have hQ_eval : MvPolynomial.aeval (fun j : Fin m => -(ξ (f j))) Q = 0 := by
    rw [map_sum]
    rw [← hcoeff_u0]
    have hfilt : S_fiber = (P.support.filter (fun e => wExp f e = N)).filter
        (fun e => projExp e = projExp e0) := by
      ext e; simp [S_fiber, and_assoc]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hprod_mon e, C_mul_monomial, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · rw [aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
      simp [βOf]
    · rfl
  -- `fun j => -(ξ (f j))` is algebraically independent over `K` since `ξ ∘ f` is!
  have hξ_neg : AlgebraicIndependent K (fun j : Fin m => -(ξ (f j))) := by
    rw [algebraicIndependent_iff] at hξ ⊢
    intro q hq
    let negHom : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
      MvPolynomial.aeval (fun j => -MvPolynomial.X j)
    have hcomp : MvPolynomial.aeval (ξ ∘ f) (negHom q) = 0 := by
      have : (MvPolynomial.aeval (ξ ∘ f)).comp negHom =
          MvPolynomial.aeval (fun j : Fin m => -(ξ (f j))) := by
        ext j; simp [negHom]
      exact (AlgHom.congr_fun this q).trans hq
    have hneg0 : negHom q = 0 := hξ (negHom q) hcomp
    have hinv : negHom (negHom q) = q := by
      have : negHom.comp negHom = AlgHom.id K _ := by ext j; simp [negHom]
      exact AlgHom.congr_fun this q
    rw [← hinv, hneg0, map_zero]
  have hQ_zero : Q = 0 := (algebraicIndependent_iff.mp hξ_neg) Q hQ_eval
  -- Yet `Q.coeff (βOf e0) = P.coeff e0 ≠ 0`!
  have hQ_coeff : Q.coeff (βOf e0) = P.coeff e0 := by
    change MvPolynomial.lcoeff K (βOf e0) Q = P.coeff e0
    simp only [Q, map_sum, MvPolynomial.lcoeff_apply]
    rw [Finset.sum_eq_single e0]
    · simp
    · intro e he hne
      have he_eq : projExp e = projExp e0 := (Finset.mem_filter.mp he).2.2
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun hβ => (hne (hβ_inj e e0 he_eq hβ)).elim
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨he0, rfl, rfl⟩)).elim
  rw [hQ_zero] at hQ_coeff
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hQ_coeff
  exact (MvPolynomial.mem_support_iff.mp he0) hQ_coeff.symm

/-- If `ξ ∘ f` (`f : Fin m ↪ Fin 3`) is a transcendence basis of `L / K` (i.e. `AlgebraicIndependent`
and `L` is algebraic over `K[ξ ∘ f]`), then in `L_u := FractionRing (L[u_{j, i}])`, every element
is algebraic over the image of `E := FractionRing (K[baseVar m])`. -/
theorem isAlgebraic_fractionRing_over_phiBase
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ξ : Fin 3 → L} {m : ℕ} (f : Fin m ↪ Fin 3)
    (hξ_ind : AlgebraicIndependent K (ξ ∘ f))
    (hξ_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (ξ ∘ f))) L) :
    let Lu := FractionRing (MvPolynomial (Fin (m + 1) × Fin 3) L)
    let x : baseVar m → Lu := fun v =>
      algebraMap (MvPolynomial (Fin (m + 1) × Fin 3) L) Lu
        (phiBase K L ξ m (MvPolynomial.X v))
    IsTranscendenceBasis K x := by
  classical
  intro Lu x
  -- Step 1: `x` is algebraically independent over `K`
  have hx_ind : AlgebraicIndependent K x := by
    rw [algebraicIndependent_iff]
    intro p hp
    have hcomp : MvPolynomial.aeval x =
        (IsScalarTower.toAlgHom K (MvPolynomial (Fin (m + 1) × Fin 3) L) Lu).comp
          (phiBase K L ξ m) := by
      ext v; simp [x]
    rw [hcomp, AlgHom.comp_apply] at hp
    have hinj_loc : Function.Injective
        (algebraMap (MvPolynomial (Fin (m + 1) × Fin 3) L) Lu) :=
      IsFractionRing.injective _ _
    have h0 : phiBase K L ξ m p = 0 := hinj_loc (by simpa using hp)
    exact (injective_iff_map_eq_zero _).mp (phiBase_injective f hξ_ind) p h0
  -- Step 2: `trdeg K Lu ≤ # (baseVar m)` because `Lu` is algebraic over `K[U, ξ ∘ f]`
  let y : baseVar m → Lu := Sum.elim
    (fun p => algebraMap (MvPolynomial (Fin (m + 1) × Fin 3) L) Lu (MvPolynomial.X p))
    (fun j => algebraMap L Lu (ξ (f j)))
  have hy_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) Lu := by
    -- First show every element of `MvPolynomial (Fin (m+1) × Fin 3) L` is algebraic over `adjoin K (range y)`
    set A := Algebra.adjoin K (Set.range y)
    have hL_alg : ∀ a : L, IsAlgebraic A (algebraMap L Lu a) := by
      intro a
      obtain ⟨p, hp0, hpa⟩ := hξ_alg.isAlgebraic a
      -- Lift `p` from `adjoin K (range (ξ ∘ f))` to `A` via the inclusion `adjoin K (range (ξ ∘ f)) → A`
      have hsub : Algebra.adjoin K (Set.range (ξ ∘ f)) ≤
          Subalgebra.comap (IsScalarTower.toAlgHom K L Lu) A := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        exact Algebra.subset_adjoin ⟨Sum.inr j, rfl⟩
      let ι : Algebra.adjoin K (Set.range (ξ ∘ f)) →+* A :=
        { toFun := fun z => ⟨algebraMap L Lu z.1, hsub z.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
      have hι_inj : Function.Injective ι := by
        intro z₁ z₂ hz
        exact Subtype.ext ((algebraMap L Lu).injective (congr_arg Subtype.val hz))
      refine ⟨p.map ι, ?_, ?_⟩
      · intro h0
        exact hp0 ((Polynomial.map_injective ι hι_inj) (by simpa using h0))
      have hcompat : Polynomial.aeval (algebraMap L Lu a) (p.map ι) =
          algebraMap L Lu (Polynomial.aeval a p) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
        rfl
      rw [hcompat, hpa, map_zero]
    have hPoly_alg : ∀ g : MvPolynomial (Fin (m + 1) × Fin 3) L,
        IsAlgebraic A (algebraMap (MvPolynomial (Fin (m + 1) × Fin 3) L) Lu g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        change IsAlgebraic A
          (algebraMap (MvPolynomial (Fin (m + 1) × Fin 3) L) Lu
            (algebraMap L (MvPolynomial (Fin (m + 1) × Fin 3) L) a))
        rw [← IsScalarTower.algebraMap_apply L (MvPolynomial (Fin (m + 1) × Fin 3) L) Lu]
        exact hL_alg a
      | add g₁ g₂ ih₁ ih₂ =>
        rw [map_add]
        exact ih₁.add ih₂
      | mul_X g p ih =>
        rw [map_mul]
        refine ih.mul ?_
        have hmem : algebraMap (MvPolynomial (Fin (m + 1) × Fin 3) L) Lu (MvPolynomial.X p) ∈ A :=
          Algebra.subset_adjoin ⟨Sum.inl p, rfl⟩
        exact isAlgebraic_algebraMap (⟨_, hmem⟩ : A)
    -- Helper: inverse of a nonzero algebraic element over a subring of a field is algebraic
    have hAlg_inv : ∀ b : Lu, b ≠ 0 → IsAlgebraic A b → IsAlgebraic A b⁻¹ := by
      intro b hb ⟨p, hp0, hpb⟩
      -- Factor `p = X ^ k * q` with `q.coeff 0 ≠ 0`
      have hfac : ∀ r : Polynomial A, r ≠ 0 → ∃ (k : ℕ) (q : Polynomial A),
          q.coeff 0 ≠ 0 ∧ r = Polynomial.X ^ k * q := by
        intro r
        induction r using Polynomial.recOnHorner with
        | M0 => intro hr; exact (hr rfl).elim
        | MC r a hr0 ha0 _ =>
          intro _
          exact ⟨0, r + Polynomial.C a, by simp [hr0, ha0], by simp⟩
        | MX r hr0 ih =>
          intro _
          obtain ⟨k, q, hq0, rfl⟩ := ih hr0
          exact ⟨k + 1, q, hq0, by ring⟩
      obtain ⟨k, q, hq0, hp_eq⟩ := hfac p hp0
      have hqb : Polynomial.aeval b q = 0 := by
        rw [hp_eq, map_mul, map_pow, Polynomial.aeval_X] at hpb
        exact (mul_eq_zero.mp hpb).resolve_left (pow_ne_zero k hb)
      refine ⟨q.reverse, ?_, ?_⟩
      · intro hrev0
        have := congr_arg (fun r : Polynomial A => r.coeff q.natDegree) hrev0
        simp only [Polynomial.coeff_zero, Polynomial.coeff_reverse,
          Polynomial.revAt_le (le_refl q.natDegree), Nat.sub_self] at this
        exact hq0 this
      · have : Invertible b := invertibleOfNonzero hb
        rw [Polynomial.aeval_def, ← invOf_eq_inv, Polynomial.eval₂_reverse_eq_zero_iff]
        exact hqb
    -- Every element of `Lu = FractionRing (...)` is a quotient of two elements of `MvPolynomial`
    constructor
    intro z
    obtain ⟨⟨num, den⟩, hz⟩ := IsLocalization.mk'_surjective
      (nonZeroDivisors (MvPolynomial (Fin (m + 1) × Fin 3) L)) z
    dsimp only at hz
    rw [← hz, IsFractionRing.mk'_eq_div, div_eq_mul_inv]
    have hden0 : algebraMap (MvPolynomial (Fin (m + 1) × Fin 3) L) Lu den ≠ 0 := by
      intro h0
      have : (den : MvPolynomial (Fin (m + 1) × Fin 3) L) = 0 :=
        IsFractionRing.injective _ _ (by rw [h0, map_zero])
      exact nonZeroDivisors.ne_zero den.2 this
    exact (hPoly_alg num).mul (hAlg_inv _ hden0 (hPoly_alg den))
  have htrdeg : Algebra.trdeg K Lu ≤ Cardinal.mk (Set.range y) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range y)
  have hle : Cardinal.lift.{0} (Algebra.trdeg K Lu) ≤ Cardinal.lift (Cardinal.mk (baseVar m)) :=
    (Cardinal.lift_le.mpr htrdeg).trans Cardinal.mk_range_le_lift
  exact hx_ind.isTranscendenceBasis_of_lift_trdeg_le_of_finite hle

end Nesterenko1996.ChowForm
