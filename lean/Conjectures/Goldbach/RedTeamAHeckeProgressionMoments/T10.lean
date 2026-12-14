import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Finsupp.Lex
import Mathlib.Order.Fin.Tuple
import Mathlib.Algebra.MvPolynomial.Eval
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T09

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.RingTheory.RootsOfUnity.Basic
section
section
noncomputable section
section
namespace TauCeti
end TauCeti
open TauCeti
theorem TauCeti.restrictRootsOfUnity_injective {R S F : Type*} [CommMonoid R] [CommMonoid S]
    [FunLike F R S] [MonoidHomClass F R S] (f : F) (n : ℕ) (hf : Function.Injective f) :
    Function.Injective (restrictRootsOfUnity f n) :=
  fun _ _ h ↦ Subtype.ext (Units.map_injective hf (congrArg Subtype.val h))
variable {R : Type*} [CommRing R]
theorem IsOfFinOrder.isIntegral {x : R} (hx : IsOfFinOrder x) : IsIntegral ℤ x :=
  (IsPrimitiveRoot.orderOf x).isIntegral hx.orderOf_pos
theorem MonoidHom.isIntegral_coe_apply {G : Type*} [Group G] [Finite G] (χ : G →* Rˣ)
    (g : G) : IsIntegral ℤ ((χ g : Rˣ) : R) :=
  (((Units.coeHom R).comp χ).isOfFinOrder (isOfFinOrder_of_finite g)).isIntegral
theorem TauCeti.mul_sub_one_ne_zero_of_pow_eq_one {n : ℕ} {ζ y : R}
    (hζ : ζ ^ n = 1) (hy : y ^ n ≠ 1) :
    ζ * y - 1 ≠ 0 := by
  intro h
  apply hy
  have hpow := congrArg (fun z : R ↦ z ^ n) (sub_eq_zero.mp h)
  simpa [mul_pow, hζ] using hpow
theorem TauCeti.eq_one_of_pow_eq_one_of_sub_one_mem [NoZeroDivisors R] {I : Ideal R} {n : ℕ}
    (hn : (n : R) ∉ I) {ζ : R} (hζ : ζ ^ n = 1) (hmem : ζ - 1 ∈ I) : ζ = 1 := by
  by_contra hne
  have : Nontrivial R := ⟨⟨ζ, 1, hne⟩⟩
  let : IsDomain R := NoZeroDivisors.to_isDomain R
  exact hn (I.mem_of_dvd (sub_one_dvd_natCast_of_pow_eq_one hζ hne) hmem)
theorem IsPrimitiveRoot.neg_one_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    IsPrimitiveRoot (-1 : R) 2 :=
  have : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
  IsPrimitiveRoot.neg_one (ringChar R) fun h ↦
    h2 (by simpa [h] using ringChar.Nat.cast_ringChar (R := R))
theorem TauCeti.card_rootsOfUnity_two [IsDomain R] (h2 : (2 : R) ≠ 0) :
    Nat.card (rootsOfUnity 2 R) = 2 :=
  (IsPrimitiveRoot.neg_one_of_two_ne_zero h2).card_rootsOfUnity
def TauCeti.negOneRootsOfUnity : rootsOfUnity 2 R :=
  ⟨-1, (mem_rootsOfUnity 2 _).mpr (by simp)⟩
@[simp]
theorem TauCeti.coe_negOneRootsOfUnity :
    ((negOneRootsOfUnity : rootsOfUnity 2 R) : Rˣ) = -1 :=
  (rfl)
theorem rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity [NoZeroDivisors R]
    (ζ : rootsOfUnity 2 R) :
    ζ = 1 ∨ ζ = negOneRootsOfUnity := by
  have h : ((ζ : Rˣ) : R) ∈ ({1, -1} : Set R) :=
    Units.val_set_image_rootsOfUnity_two (R := R) ▸ Set.mem_image_of_mem _ ζ.2
  rcases h with h | h
  · exact Or.inl (Subtype.ext (Units.ext h))
  · exact Or.inr (Subtype.ext (Units.ext h))
theorem TauCeti.negOneRootsOfUnity_ne_one (h2 : (2 : R) ≠ 0) :
    (negOneRootsOfUnity : rootsOfUnity 2 R) ≠ 1 := by
  intro h
  have h' : (-1 : R) = 1 := congrArg (fun ζ : rootsOfUnity 2 R ↦ ((ζ : Rˣ) : R)) h
  exact h2 (by simpa [one_add_one_eq_two] using (congrArg (fun x : R ↦ x + 1) h').symm)
theorem TauCeti.card_rootsOfUnity_dvd [IsDomain R] (n : ℕ) : Nat.card (rootsOfUnity n R) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  have : NeZero n := ⟨hn⟩
  rw [← IsCyclic.exponent_eq_card]
  exact Monoid.exponent_dvd_of_forall_pow_eq_one fun ζ ↦ OneMemClass.coe_eq_one.mp ζ.prop
theorem IsPrimitiveRoot.neg_of_odd {ζ : R} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : Odd n)
    (h2 : (2 : R) ≠ 0) : IsPrimitiveRoot (-ζ) (2 * n) := by
  have hneg := IsPrimitiveRoot.neg_one_of_two_ne_zero h2
  rw [IsPrimitiveRoot.iff_orderOf, neg_eq_neg_one_mul,
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, ← hneg.eq_orderOf, ← hζ.eq_orderOf]
  rwa [← hneg.eq_orderOf, ← hζ.eq_orderOf, Nat.coprime_two_left]
theorem IsPrimitiveRoot.sq_eq_neg_one [NoZeroDivisors R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 4) : ζ ^ 2 = -1 :=
  (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
theorem IsPrimitiveRoot.sum_pow_pow_eq [IsDomain R] {ζ : R} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if m ∣ e then (m : R) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ (ζ ^ e) ^ a)]
  split_ifs with h
  · simp [(hζ.pow_eq_one_iff_dvd e).mpr h]
  · have h1 : ζ ^ e - 1 ≠ 0 := sub_ne_zero.mpr fun h' ↦ h ((hζ.pow_eq_one_iff_dvd e).mp h')
    refine (mul_eq_zero.mp ?_).resolve_left h1
    rw [mul_geom_sum, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
theorem IsPrimitiveRoot.sum_zpow_pow_eq {K : Type*} [Field K] {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ℤ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if (m : ℤ) ∣ e then (m : K) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hr : (e % m).toNat = e % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have he : ζ ^ e = ζ ^ (e % m).toNat := by
    conv_lhs => rw [← Int.mul_ediv_add_emod e m]
    rw [zpow_add₀ (hζ.ne_zero hm.ne'), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul]
    nth_rw 1 [← hr]
    rw [zpow_natCast]
  rw [he, hζ.sum_pow_pow_eq]
  simp only [← Int.natCast_dvd_natCast, hr, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
theorem IsPrimitiveRoot.sum_prod_pow_pow_eq [IsDomain R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ζ : R} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (e : ι → ℕ) :
    ∑ j : ι → Fin m, ∏ i, (ζ ^ e i) ^ (j i : ℕ) = ∏ i, if m ∣ e i then (m : R) else 0 := by
  simp only [← hζ.sum_pow_pow_eq, Fintype.prod_sum]
theorem HasEnoughRootsOfUnity.of_injective {M : Type*} [CommMonoid M] [IsDomain R]
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n] {f : M →* R} (hf : Function.Injective f) :
    HasEnoughRootsOfUnity R n where
  prim := have ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.prim (M := M) (n := n)
    ⟨f ζ, hζ.map_of_injective hf⟩
  cyc := rootsOfUnity.isCyclic R n
variable (R) in
theorem HasEnoughRootsOfUnity.primitiveRoots_nonempty [IsDomain R] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity R n] : (primitiveRoots n R).Nonempty :=
  have ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.prim (M := R) (n := n)
  ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mpr hζ⟩
theorem HasEnoughRootsOfUnity.primitiveRoots_nonempty_of_injective {M : Type*}
    [CommMonoid M] [IsDomain R] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] {f : M →* R}
    (hf : Function.Injective f) : (primitiveRoots n R).Nonempty :=
  have := HasEnoughRootsOfUnity.of_injective (n := n) hf
  HasEnoughRootsOfUnity.primitiveRoots_nonempty R n
theorem TauCeti.rootsOfUnity_eq_bot_iff {M : Type*} [CommMonoid M] {p : ℕ} [Fact p.Prime] :
    rootsOfUnity p M = ⊥ ↔ ¬ ∃ ζ : M, IsPrimitiveRoot ζ p := by
  refine ⟨fun h ⟨ζ, hζ⟩ ↦ ?_, fun h ↦ eq_bot_iff.2 fun u hu ↦ Subgroup.mem_bot.2 <|
    by_contra fun hu1 ↦ h ⟨u, IsPrimitiveRoot.coe_units_iff.2 <|
      IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime ((mem_rootsOfUnity p u).1 hu) hu1)⟩⟩
  have hp := (Fact.out : p.Prime).one_lt
  have hu : (hζ.isUnit (by omega)).unit ∈ rootsOfUnity p M :=
    (mem_rootsOfUnity p _).2 (Units.ext (by simp [hζ.pow_eq_one]))
  rw [h, Subgroup.mem_bot, Units.ext_iff, IsUnit.unit_spec, Units.val_one] at hu
  rw [hζ.eq_orderOf, hu, orderOf_one] at hp
  exact lt_irrefl 1 hp
def TauCeti.torsionByUnitsEquivRootsOfUnity {M : Type*} [CommMonoid M] (n : ℕ) :
    Submodule.torsionBy ℤ (Additive Mˣ) (n : ℤ) ≃+ Additive (rootsOfUnity n M) where
  toFun x := Additive.ofMul ⟨x.1.toMul, (mem_rootsOfUnity _ _).2 <| by
    have hx := congrArg Additive.toMul ((Submodule.mem_torsionBy_iff _ _).1 x.2)
    rwa [natCast_zsmul, toMul_nsmul, toMul_zero] at hx⟩
  invFun ζ := ⟨Additive.ofMul (ζ.toMul : Mˣ), (Submodule.mem_torsionBy_iff _ _).2 <|
    Additive.toMul.injective <| by
      rw [natCast_zsmul, toMul_nsmul, toMul_ofMul, toMul_zero]
      exact (mem_rootsOfUnity _ _).1 ζ.toMul.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
@[simp]
theorem TauCeti.coe_torsionByUnitsEquivRootsOfUnity_apply {M : Type*} [CommMonoid M] (n : ℕ)
    (x : Submodule.torsionBy ℤ (Additive Mˣ) (n : ℤ)) :
    ((torsionByUnitsEquivRootsOfUnity n x).toMul : Mˣ) = x.1.toMul :=
  (rfl)
@[simp]
theorem TauCeti.coe_torsionByUnitsEquivRootsOfUnity_symm_apply {M : Type*} [CommMonoid M] (n : ℕ)
    (ζ : Additive (rootsOfUnity n M)) :
    ((torsionByUnitsEquivRootsOfUnity n).symm ζ : Additive Mˣ) = Additive.ofMul (ζ.toMul : Mˣ) :=
  (rfl)
instance TauCeti.finite_torsionBy_additive_units {M : Type*} [CommMonoid M] (n : ℕ)
    [Finite (rootsOfUnity n M)] : Finite (Submodule.torsionBy ℤ (Additive Mˣ) (n : ℤ)) :=
  .of_equiv _ ((torsionByUnitsEquivRootsOfUnity n).toEquiv.trans Additive.toMul).symm
def TauCeti.rootsOfUnityPowOfDvd {M : Type*} [CommMonoid M] {n m : ℕ} (h : n ∣ m) :
    rootsOfUnity m M →* rootsOfUnity n M :=
  ((powMonoidHom (m / n)).comp (rootsOfUnity m M).subtype).codRestrict _ fun η ↦ by
    rw [mem_rootsOfUnity, MonoidHom.comp_apply, powMonoidHom_apply, ← pow_mul,
      Nat.div_mul_cancel h]
    exact (mem_rootsOfUnity _ _).mp η.prop
@[simp]
theorem TauCeti.coe_rootsOfUnityPowOfDvd_apply {M : Type*} [CommMonoid M] {n m : ℕ} (h : n ∣ m)
    (η : rootsOfUnity m M) : (rootsOfUnityPowOfDvd h η : Mˣ) = (η : Mˣ) ^ (m / n) :=
  (rfl)
@[simp]
theorem TauCeti.rootsOfUnityPowOfDvd_refl {M : Type*} [CommMonoid M] {n : ℕ} [NeZero n] :
    rootsOfUnityPowOfDvd (M := M) (dvd_refl n) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro η
  apply Subtype.ext
  simp [Nat.div_self (NeZero.pos n)]
@[simp]
theorem TauCeti.rootsOfUnityPowOfDvd_comp {M : Type*} [CommMonoid M] {n m l : ℕ}
    (h₁ : n ∣ m) (h₂ : m ∣ l) :
    (rootsOfUnityPowOfDvd (M := M) h₁).comp (rootsOfUnityPowOfDvd h₂) =
      rootsOfUnityPowOfDvd (h₁.trans h₂) := by
  apply MonoidHom.ext
  intro η
  apply Subtype.ext
  simp only [MonoidHom.comp_apply, coe_rootsOfUnityPowOfDvd_apply]
  rw [← pow_mul, Nat.div_mul_div h₂ h₁]
end
end
end
end

-- TauCeti.RingTheory.MvPolynomial.Homogeneous
section
section
namespace MvPolynomial.IsHomogeneous
theorem eval₂_const_mul' {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (f : R →+* S) (g : σ → S) (a : S) :
    MvPolynomial.eval₂ f (fun i ↦ a * g i) p =
      a ^ n * MvPolynomial.eval₂ f g p := by
  classical
  simp only [MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i ∈ d.support, d i = n := (hp.degree_eq_sum_deg_support hd).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring
theorem aeval_smul_of_algebra {σ R S A : Type*}
    [CommSemiring R] [CommSemiring S] [CommSemiring A] [Algebra R A] [Algebra S A]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (g : σ → A) (a : S) :
    MvPolynomial.aeval (a • g) p = a ^ n • MvPolynomial.aeval g p := by
  rw [Pi.smul_def]
  simpa only [MvPolynomial.aeval_def, Algebra.smul_def, map_pow] using
    hp.eval₂_const_mul' (algebraMap R A) g (algebraMap S A a)
theorem coeff_single_eq_eval {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (j : σ) :
    p.coeff (Finsupp.single j n) = MvPolynomial.eval (Pi.single j 1) p := by
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.sum_eq_single (Finsupp.single j n)]
  · simp [MvPolynomial.eval_monomial]
  · intro s hs hne
    obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ s i ≠ 0 := by
      by_contra! h
      have hs' : s = Finsupp.single j (s j) := Finsupp.ext fun i ↦ by
        by_cases hi : i = j
        · simp [hi]
        · simp [hi, h i hi]
      have hdeg := hp (MvPolynomial.mem_support_iff.mp hs)
      rw [hs'] at hdeg
      simp only [Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, smul_eq_mul,
        mul_one] at hdeg
      exact hne (hs'.trans (by rw [hdeg]))
    rw [MvPolynomial.eval_monomial, Finsupp.prod,
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
        (by rw [Pi.single_eq_of_ne hij, zero_pow hi]), mul_zero]
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]
theorem constantCoeff_eq_zero {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (hn : n ≠ 0) :
    MvPolynomial.constantCoeff p = 0 := by
  rw [MvPolynomial.constantCoeff_eq]
  exact hp.coeff_eq_zero (by simpa using hn.symm)
theorem natDegree_aeval_le {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) {v : σ → Polynomial R}
    (hv : ∀ i, (v i).natDegree ≤ 1) : (MvPolynomial.aeval v p).natDegree ≤ n := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [← hp (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_pow_le).trans ?_
  simpa using Nat.mul_le_mul_left (s i) (hv i)
noncomputable local instance instGradedalgebraAt570L60 {I0 R0 : Type*} [CommSemiring R0] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule I0 R0) :=
  MvPolynomial.gradedAlgebra
theorem homogeneousComponent_mul_right {σ R : Type*} [CommSemiring R]
    {t : MvPolynomial σ R} {d : ℕ} (ht : t.IsHomogeneous d) (a : MvPolynomial σ R) (n : ℕ) :
    homogeneousComponent n (a * t) =
      if d ≤ n then homogeneousComponent (n - d) a * t else 0 := by
  have key (φ : MvPolynomial σ R) (i : ℕ) :
      (DirectSum.decompose (homogeneousSubmodule σ R) φ i : MvPolynomial σ R) =
        homogeneousComponent i φ :=
    decomposition.decompose'_apply φ i
  simpa only [key] using DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule σ R) n
    (a := a) ((mem_homogeneousSubmodule d t).mpr ht)
theorem aeval_eq_sum_finsuppAntidiag {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (f : σ → S) :
    MvPolynomial.aeval f p = ∑ l ∈ Finset.univ.finsuppAntidiag n,
      algebraMap R S (p.coeff l) * ∏ i, f i ^ l i := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_subset (fun l hl => Finset.mem_finsuppAntidiag.mpr
    ⟨?_, Finset.subset_univ _⟩) fun l _ hl => ?_
  · rw [← Finsupp.degree_eq_sum]
    exact (hp.degree_eq_sum_deg_support hl).symm
  · rw [notMem_support_iff.mp hl, map_zero, zero_mul]
theorem not_dvd_X {σ R : Type*} [CommRing R] [IsDomain R] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : 2 ≤ n) (i : σ) : ¬ p ∣ MvPolynomial.X i := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hq
  have := congrArg MvPolynomial.totalDegree hq
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0,
    hp.totalDegree hp0] at this
  omega
theorem of_mul_left {σ R : Type*} [CommSemiring R] [NoZeroDivisors R] {p q : MvPolynomial σ R}
    {n : ℕ} (h : (p * q).IsHomogeneous n) (hpq : p * q ≠ 0) : p.IsHomogeneous p.totalDegree := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq
  have hweight (s : σ →₀ ℕ) : Finsupp.weight 1 s = s.degree := by
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  have horder {r : MvPolynomial σ R} {s : σ →₀ ℕ} (hs : s ∈ r.support) :
      (r : MvPowerSeries σ R).order ≤ s.degree :=
    MvPowerSeries.order_le (by rwa [MvPolynomial.coeff_coe, ← mem_support_iff])
  have hle {r : MvPolynomial σ R} (hr : r ≠ 0) :
      (r : MvPowerSeries σ R).order ≤ r.totalDegree := by
    obtain ⟨s, hs⟩ := support_nonempty.mpr hr
    exact (horder hs).trans (by exact_mod_cast le_totalDegree hs)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp ((hle hp).trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp ((hle hq).trans_lt (ENat.natCast_lt_top _)).ne
  have hn : ((p * q : MvPolynomial σ R) : MvPowerSeries σ R).order = n := by
    obtain ⟨s, hs⟩ := support_nonempty.mpr hpq
    have hdeg {s : σ →₀ ℕ} (hs : s ∈ (p * q).support) : s.degree = n :=
      hweight s ▸ h (mem_support_iff.mp hs)
    rw [MvPowerSeries.order_eq_nat]
    refine ⟨⟨s, by rwa [MvPolynomial.coeff_coe, ← mem_support_iff], hdeg hs⟩,
      fun s hs' ↦ ?_⟩
    rw [MvPolynomial.coeff_coe, ← notMem_support_iff]
    exact fun hs ↦ hs'.ne (hdeg hs)
  rw [MvPolynomial.coe_mul, MvPowerSeries.order_mul, ← ha, ← hb] at hn
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hp hq
  rw [h.totalDegree hpq] at hdeg
  have hap := ha ▸ hle hp
  have hbq := hb ▸ hle hq
  norm_cast at hn hap hbq
  intro s hs
  have h₁ := ha ▸ horder (mem_support_iff.mpr hs)
  have h₂ := le_totalDegree (mem_support_iff.mpr hs)
  rw [Finsupp.sum, ← Finsupp.degree_apply] at h₂
  norm_cast at h₁
  rw [hweight]
  omega
theorem of_mul_right {σ R : Type*} [CommSemiring R] [NoZeroDivisors R] {p q : MvPolynomial σ R}
    {n : ℕ} (h : (p * q).IsHomogeneous n) (hpq : p * q ≠ 0) : q.IsHomogeneous q.totalDegree :=
  of_mul_left (mul_comm p q ▸ h) (mul_comm p q ▸ hpq)
end MvPolynomial.IsHomogeneous
namespace TauCeti
open MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem eval_coe_homogeneousSubmodule_eq_sum [Fintype σ] [DecidableEq σ] {n : ℕ}
    (p : homogeneousSubmodule σ R n) (v : σ → R) :
    eval v (p : MvPolynomial σ R) = ∑ l ∈ Finset.univ.finsuppAntidiag n,
      (p : MvPolynomial σ R).coeff l * ∏ i, v i ^ l i := by
  simpa using ((mem_homogeneousSubmodule n _).mp p.2).aeval_eq_sum_finsuppAntidiag v
end TauCeti
namespace MvPolynomial
variable {σ R : Type*}
section CommSemiring
variable [CommSemiring R]
theorem homogeneousComponent_one_eq_sum [Fintype σ] (φ : MvPolynomial σ R) :
    homogeneousComponent 1 φ = ∑ i, φ.coeff (Finsupp.single i 1) • X i := by
  classical
  ext d
  simp only [coeff_homogeneousComponent, coeff_sum, AddMonoidAlgebra.coeff_smul_apply, coeff_X,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).1 <| by
      rw [Finsupp.sum, ← Finsupp.degree_apply]
      exact hd
    simp [Finsupp.single_left_inj one_ne_zero]
  · refine (Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_).symm
    rintro rfl
    simp at hd
end CommSemiring
section Field
theorem eval_eq_sum_homogeneousComponent_of_eval_smul {K : Type*} [Field K]
    (P : MvPolynomial σ K) {n : ℕ} [NeZero (n : K)] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a : ℤ)
    (x : σ → K) (hx : ∀ j : ℕ, eval ((ζ ^ j) • x) P = (ζ ^ j) ^ a * eval x P) :
    eval x P = ∑ d ∈ (Finset.range (P.totalDegree + 1)).filter (fun d : ℕ => (n : ℤ) ∣ d - a),
      eval x (homogeneousComponent d P) := by
  have : NeZero n := .of_neZero_natCast K
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne n)
  have hn : (n : K) ≠ 0 := NeZero.ne _
  set E : ℕ → K := fun d => eval x (homogeneousComponent d P)
  have hexp : ∀ j : ℕ, eval ((ζ ^ j) • x) P =
      ∑ d ∈ Finset.range (P.totalDegree + 1), (ζ ^ j) ^ (d : ℤ) * E d := fun j => by
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [(homogeneousComponent_isHomogeneous d P).eval_smul, zpow_natCast]
  have hweight : ∀ (j : ℕ) (d : ℕ), (ζ ^ j) ^ (-a) * (ζ ^ j) ^ (d : ℤ) = (ζ ^ ((d : ℤ) - a)) ^ j :=
    fun j d => by
      rw [← zpow_add₀ (pow_ne_zero _ hζ0), neg_add_eq_sub, ← zpow_natCast, ← zpow_mul,
        ← zpow_natCast, ← zpow_mul, mul_comm]
  refine mul_left_cancel₀ hn ?_
  calc (n : K) * eval x P
      = ∑ j : Fin n, (ζ ^ (j : ℕ)) ^ (-a) * eval ((ζ ^ (j : ℕ)) • x) P := by
        simp_rw [hx, ← mul_assoc, ← zpow_add₀ (pow_ne_zero _ hζ0), neg_add_cancel, zpow_zero,
          one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ d ∈ Finset.range (P.totalDegree + 1),
          (∑ j : Fin n, (ζ ^ ((d : ℤ) - a)) ^ (j : ℕ)) * E d := by
        simp_rw [hexp, Finset.mul_sum, ← mul_assoc, hweight, Finset.sum_mul]
        exact Finset.sum_comm
    _ = (n : K) * ∑ d ∈ (Finset.range (P.totalDegree + 1)).filter
          (fun d : ℕ => (n : ℤ) ∣ d - a), E d := by
        simp_rw [hζ.sum_zpow_pow_eq, Finset.sum_filter, Finset.mul_sum, ite_mul, zero_mul,
          mul_ite, mul_zero]
end Field
section CommRing
variable [CommRing R]
theorem isHomogeneous_coeff_prod_X_sub_C {ι : Type*} (s : Finset ι)
    (Ψ : ι → MvPolynomial σ R) {m : ℕ} (hΨ : ∀ i ∈ s, (Ψ i).IsHomogeneous m) (k : ℕ) :
    ((∏ i ∈ s, (Polynomial.X - Polynomial.C (Ψ i))).coeff k).IsHomogeneous
      (m * (s.card - k)) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · simpa using isHomogeneous_one σ R
    · exact isHomogeneous_zero σ R _
  | insert a s ha ih =>
    have hs (k : ℕ) := ih (fun i hi => hΨ i (Finset.mem_insert_of_mem hi)) k
    have ha' := hΨ a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_comm]
    rcases k with _ | j
    · rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub, Nat.sub_zero, mul_add_one]
      have h0 := hs 0
      rw [Nat.sub_zero] at h0
      exact h0.mul ha'.neg
    · rw [Polynomial.coeff_mul_X_sub_C, Nat.add_sub_add_right]
      refine (hs j).sub ?_
      by_cases hj : j + 1 ≤ s.card
      · have hdeg : s.card - j = s.card - (j + 1) + 1 := by omega
        rw [hdeg, mul_add_one]
        exact (hs (j + 1)).mul ha'
      · have hle : (∏ i ∈ s, (Polynomial.X - Polynomial.C (Ψ i))).natDegree ≤ s.card := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          simpa using Finset.sum_le_card_nsmul s _ 1 fun i _ =>
            Polynomial.natDegree_X_sub_C_le (Ψ i)
        have hlt : (∏ i ∈ s, (Polynomial.X - Polynomial.C (Ψ i))).natDegree < j + 1 := by
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
        exact isHomogeneous_zero σ R _
end CommRing
end MvPolynomial
namespace TauCeti
open MvPolynomial
theorem sum_smul_X_pow_mem_homogeneousSubmodule {σ R : Type*} [Fintype σ] [CommSemiring R]
    (x : σ → R) (n : ℕ) :
    (∑ i, x i • X i : MvPolynomial σ R) ^ n ∈ homogeneousSubmodule σ R n := by
  have h1 : (∑ i, x i • X i : MvPolynomial σ R) ∈ homogeneousSubmodule σ R 1 :=
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R i))
  simpa using ((mem_homogeneousSubmodule 1 _).mp h1).pow n
end TauCeti
end
end

-- TauCeti.RingTheory.Nullstellensatz
section
section
namespace MvPolynomial
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]
theorem zeroLocus_eq_empty_iff {I : Ideal (MvPolynomial σ k)} :
    zeroLocus K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hI
  obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hI
  obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hx : x ∈ zeroLocus K I := fun p hp ↦ (mem_vanishingIdeal_singleton_iff x p).mp (hIM hp)
  simp [h] at hx
theorem span_eq_top_iff_forall_exists_aeval_ne_zero {S : Set (MvPolynomial σ k)} :
    Ideal.span S = ⊤ ↔ ∀ x : σ → K, ∃ p ∈ S, aeval x p ≠ 0 := by
  rw [← zeroLocus_eq_empty_iff (K := K), zeroLocus_span, Set.eq_empty_iff_forall_notMem]
  simp
end MvPolynomial
end
end

-- TauCeti.RingTheory.MvPolynomial.Dehomogenization
section
section
namespace TauCeti
open MvPolynomial
variable {n : ℕ}
section CommSemiring
variable {R : Type*} [CommSemiring R]
noncomputable def dehomogenize (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (i.insertNth 1 X)
@[simp]
theorem dehomogenize_X (i j : Fin (n + 1)) :
    dehomogenize (R := R) i (X j) =
      Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin n) R) i 1 X j := by
  simp [dehomogenize]
theorem dehomogenize_monomial (i : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) (c : R) :
    dehomogenize i (monomial s c) =
      monomial (Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove)) c := by
  rw [monomial_eq, monomial_eq, map_mul, dehomogenize, algHom_C,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), map_prod,
    Fin.prod_univ_succAbove _ i]
  simp
@[simp]
theorem dehomogenize_rename_succAbove (i : Fin (n + 1)) (p : MvPolynomial (Fin n) R) :
    dehomogenize i (rename i.succAbove p) = p := by
  rw [dehomogenize, aeval_rename, Fin.insertNth_comp_succAbove, aeval_X_left_apply]
@[simp]
theorem aeval_dehomogenize {S : Type*} [CommSemiring S] [Algebra R S] (i : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) R) (a : Fin n → S) :
    aeval a (dehomogenize i p) = aeval (i.insertNth 1 a) p := by
  have h : (aeval a).comp (dehomogenize (R := R) i) = aeval (i.insertNth 1 a) := by
    ext j
    refine Fin.succAboveCases i ?_ (fun l ↦ ?_) j <;> simp
  exact AlgHom.congr_fun h p
@[simp]
theorem eval_dehomogenize (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R)
    (a : Fin n → R) :
    eval a (dehomogenize i p) = eval (i.insertNth 1 a) p :=
  aeval_dehomogenize i p a
theorem totalDegree_dehomogenize_le (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R) :
    (dehomogenize i p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [dehomogenize_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hs))
  simp [Finsupp.sum_fintype, Fin.sum_univ_succAbove _ i]
theorem coeff_dehomogenize_of_isHomogeneous {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (i : Fin (n + 1)) {s : Fin (n + 1) →₀ ℕ} (hs : s.degree = d) :
    (dehomogenize i p).coeff (Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove)) = p.coeff s := by
  classical
  have hdeg (t : Fin (n + 1) →₀ ℕ) : t.degree = t i + ∑ m, t (i.succAbove m) := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ i]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [dehomogenize_monomial, coeff_monomial]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t ht hne
    refine ite_eq_right fun h ↦ hne ?_
    have hts : ∀ m, t (i.succAbove m) = s (i.succAbove m) := fun m ↦ by
      simpa using DFunLike.congr_fun h m
    have ht' : t.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp ht)
    have hti : t i = s i := by
      have h1 := hdeg t
      have h2 := hdeg s
      simp only [hts] at h1
      omega
    ext l
    exact Fin.succAboveCases i hti hts l
  · intro h
    simp [notMem_support_iff.mp h]
theorem coeff_dehomogenize_single {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (i : Fin (n + 1)) (j : Fin n) :
    (dehomogenize i p).coeff (Finsupp.single j d) =
      p.coeff (Finsupp.single (i.succAbove j) d) := by
  rw [← coeff_dehomogenize_of_isHomogeneous hp i (by simp)]
  congr 1
  ext l
  simp [Finsupp.single_apply, Fin.succAbove_right_injective.eq_iff]
theorem dehomogenize_injOn (i : Fin (n + 1)) (d : ℕ) :
    Set.InjOn (dehomogenize (R := R) i) {p | p.IsHomogeneous d} := by
  intro p hp q hq h
  ext s
  by_cases hs : s.degree = d
  · rw [← coeff_dehomogenize_of_isHomogeneous hp i hs,
      ← coeff_dehomogenize_of_isHomogeneous hq i hs, h]
  · rw [hp.coeff_eq_zero hs, hq.coeff_eq_zero hs]
theorem exists_isHomogeneous_dehomogenize_eq (i : Fin (n + 1)) {p : MvPolynomial (Fin n) R}
    {N : ℕ} (hp : p.totalDegree ≤ N) :
    ∃ q : MvPolynomial (Fin (n + 1)) R, q.IsHomogeneous N ∧ dehomogenize i q = p := by
  set p' := rename i.succAbove p
  have hp' : p'.totalDegree ≤ N := (totalDegree_rename_le _ _).trans hp
  refine ⟨∑ j ∈ Finset.range (N + 1), homogeneousComponent j p' * X i ^ (N - j),
    IsHomogeneous.sum _ _ _ fun j hj ↦ ?_, ?_⟩
  · have := (homogeneousComponent_isHomogeneous j p').mul (isHomogeneous_X_pow i (N - j))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] at this
  · simp only [map_sum, map_mul, map_pow, dehomogenize_X, Fin.insertNth_apply_same, one_pow,
      mul_one]
    rw [← map_sum, ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hp')),
      sum_homogeneousComponent, dehomogenize_rename_succAbove]
    intro j _ hj
    exact homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using hj)
@[simp]
theorem map_dehomogenize {S : Type*} [CommSemiring S] (f : R →+* S)
    (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R) :
    map f (dehomogenize i p) = dehomogenize i (map f p) := by
  simp only [dehomogenize, aeval_def, algebraMap_eq]
  rw [map_eval₂]
  congr 1
  ext l
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) l <;> simp
@[simp]
theorem pderiv_dehomogenize (i : Fin (n + 1)) (j : Fin n)
    (p : MvPolynomial (Fin (n + 1)) R) :
    pderiv j (dehomogenize i p) = dehomogenize i (pderiv (i.succAbove j) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [dehomogenize]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l h =>
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) l
    · simp [h, dehomogenize_X]
    · simp [h, dehomogenize_X, Pi.single_apply, apply_ite,
        Fin.succAbove_right_injective.eq_iff]
theorem eval_pderiv_add_sum_dehomogenize (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : Fin n → R) (ha : eval a (dehomogenize i p) = 0) :
    eval (i.insertNth 1 a) (pderiv i p) +
      ∑ j : Fin n, a j * eval a (pderiv j (dehomogenize i p)) = 0 := by
  have he := congrArg (eval (i.insertNth 1 a)) hp.sum_X_mul_pderiv
  rw [map_sum, Fin.sum_univ_succAbove _ i] at he
  simp only [map_mul, eval_X, Fin.insertNth_apply_same, one_mul,
    Fin.insertNth_apply_succAbove, map_nsmul] at he
  rw [← eval_dehomogenize i p a, ha, nsmul_zero] at he
  simpa only [pderiv_dehomogenize, eval_dehomogenize] using he
theorem forall_eval_pderiv_eq_zero_iff_dehomogenize (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : Fin n → R) (ha : eval a (dehomogenize i p) = 0) :
    (∀ l, eval (i.insertNth 1 a) (pderiv l p) = 0) ↔
      ∀ j, eval a (pderiv j (dehomogenize i p)) = 0 := by
  constructor
  · intro h j
    rw [pderiv_dehomogenize, eval_dehomogenize]
    exact h _
  · intro h l
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) l
    · simpa only [h, mul_zero, Finset.sum_const_zero, add_zero] using
        eval_pderiv_add_sum_dehomogenize i hp a ha
    · rw [← eval_dehomogenize, ← pderiv_dehomogenize]
      exact h j
theorem exists_eval_pderiv_ne_zero_iff_dehomogenize (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : Fin n → R) (ha : eval a (dehomogenize i p) = 0) :
    (∃ l, eval (i.insertNth 1 a) (pderiv l p) ≠ 0) ↔
      ∃ j, eval a (pderiv j (dehomogenize i p)) ≠ 0 := by
  simpa only [not_forall] using not_congr
    (forall_eval_pderiv_eq_zero_iff_dehomogenize i hp a ha)
end CommSemiring
section CommRing
variable {R : Type*} [CommRing R]
theorem eval_pderiv_eq_neg_sum_dehomogenize (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : Fin n → R) (ha : eval a (dehomogenize i p) = 0) :
    eval (i.insertNth 1 a) (pderiv i p) =
      -∑ j : Fin n, a j * eval a (pderiv j (dehomogenize i p)) := by
  exact eq_neg_of_add_eq_zero_left (eval_pderiv_add_sum_dehomogenize i hp a ha)
end CommRing
section Semifield
variable {k : Type*} [Semifield k]
theorem eval_dehomogenize_div (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hp : p.IsHomogeneous d)
    (b : Fin (n + 1) → k) (hi : b i ≠ 0) :
    eval (fun j ↦ b (i.succAbove j) / b i) (dehomogenize i p) =
      (b i)⁻¹ ^ d * eval b p := by
  rw [eval_dehomogenize, Fin.insertNth_one_div_eq_inv_smul i b hi, hp.eval_smul]
theorem forall_eval_pderiv_eq_zero_iff_dehomogenize_div (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hp : p.IsHomogeneous d)
    (b : Fin (n + 1) → k) (hi : b i ≠ 0) (hb : eval b p = 0) :
    (∀ l, eval b (pderiv l p) = 0) ↔
      ∀ j, eval (fun j ↦ b (i.succAbove j) / b i) (pderiv j (dehomogenize i p)) = 0 := by
  let a : Fin n → k := fun j ↦ b (i.succAbove j) / b i
  have ha : eval a (dehomogenize i p) = 0 := by
    rw [eval_dehomogenize_div i hp b hi, hb, mul_zero]
  rw [← forall_eval_pderiv_eq_zero_iff_dehomogenize i hp a ha]
  refine forall_congr' fun l ↦ ?_
  rw [← eval_dehomogenize, eval_dehomogenize_div i hp.pderiv b hi]
  simp [hi]
theorem exists_eval_pderiv_ne_zero_iff_dehomogenize_div (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hp : p.IsHomogeneous d)
    (b : Fin (n + 1) → k) (hi : b i ≠ 0) (hb : eval b p = 0) :
    (∃ l, eval b (pderiv l p) ≠ 0) ↔
      ∃ j, eval (fun j ↦ b (i.succAbove j) / b i) (pderiv j (dehomogenize i p)) ≠ 0 := by
  simpa only [not_forall] using not_congr
    (forall_eval_pderiv_eq_zero_iff_dehomogenize_div i hp b hi hb)
end Semifield
section Field
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
theorem span_insert_range_pderiv_dehomogenize_eq_top {p : MvPolynomial (Fin (n + 1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) (i : Fin (n + 1))
    (hsm : ∀ a : Fin n → K, aeval (i.insertNth 1 a) p = 0 →
      ∃ l, aeval (i.insertNth 1 a) (pderiv l p) ≠ 0) :
    Ideal.span (insert (dehomogenize i p) (Set.range fun j ↦ pderiv j (dehomogenize i p))) =
      ⊤ := by
  refine (span_eq_top_iff_forall_exists_aeval_ne_zero (K := K)).mpr fun a ↦ ?_
  by_cases ha : aeval a (dehomogenize i p) = 0
  · obtain ⟨l, hl⟩ := hsm a (by rwa [← aeval_dehomogenize])
    have hK : ∀ q : MvPolynomial (Fin (n + 1)) k, ∀ b : Fin (n + 1) → K,
        eval b (map (algebraMap k K) q) = aeval b q := fun q b ↦ by
      rw [eval_map, aeval_def]
    have hK' : ∀ q : MvPolynomial (Fin n) k, eval a (map (algebraMap k K) q) = aeval a q :=
      fun q ↦ by rw [eval_map, aeval_def]
    obtain ⟨j, hj⟩ := (exists_eval_pderiv_ne_zero_iff_dehomogenize i (hp.map (algebraMap k K)) a
      (by rwa [← map_dehomogenize, hK'])).mp ⟨l, by rwa [pderiv_map, hK]⟩
    refine ⟨_, Set.mem_insert_of_mem _ ⟨j, rfl⟩, ?_⟩
    rwa [← map_dehomogenize, pderiv_map, hK'] at hj
  · exact ⟨_, Set.mem_insert _ _, ha⟩
end Field
end TauCeti
end
end

-- TauCeti.Algebra.MvPolynomial.Monomial
section
section
namespace TauCeti
open MvPolynomial
theorem prod_map_X_eq_monomial {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R]
    (s : Multiset σ) :
    (s.map (X : σ → MvPolynomial σ R)).prod = monomial s.toFinsupp (1 : R) := by
  rw [Finset.prod_multiset_map_count, ← prod_X_pow_eq_monomial, Multiset.toFinsupp_support]
  exact Finset.prod_congr rfl fun a _ => by rw [Multiset.toFinsupp_apply]
end TauCeti
namespace MvPolynomial
variable {ι A : Type*} [CommSemiring A]
theorem coeff_prod_univ_X_pow [Fintype ι] (L : ι → ℕ) (K : ι →₀ ℕ) :
    (∏ i, (X i : MvPolynomial ι A) ^ L i).coeff K = if ∀ i, L i = K i then 1 else 0 := by
  classical
  simp [coeff_prod_X_pow, Finsupp.ext_iff, eq_comm]
theorem coeff_prod_X_pow_mul_prod_X_pow {κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℕ)
    (b : κ → ℕ) (e : ι ⊕ κ →₀ ℕ) :
    ((∏ i, (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) A) ^ a i) *
        ∏ j, (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) A) ^ b j).coeff e =
      if (∀ i, a i = e (Sum.inl i)) ∧ ∀ j, b j = e (Sum.inr j) then 1 else 0 := by
  have h := Fintype.prod_sum_type (fun k ↦ (X k : MvPolynomial (ι ⊕ κ) A) ^ Sum.elim a b k)
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [← h, coeff_prod_univ_X_pow]
  simp [Sum.forall]
theorem eval₂_monomial_sumElim_of_eq_one {σ τ R T : Type*} [CommSemiring R] [CommSemiring T]
    (φ : R →+* T) (x : τ ⊕ σ → T) (hx : ∀ h, x (.inl h) = 1) (a : τ →₀ ℕ) (e : σ →₀ ℕ)
    (c : R) :
    eval₂ φ x (monomial (a.sumElim e) c) = eval₂ φ (x ∘ Sum.inr) (monomial e c) := by
  simp [eval₂_monomial, Finsupp.prod_sumElim, Function.comp_def, hx]
end MvPolynomial
namespace Polynomial
@[simp]
theorem toMvPolynomial_monomial {R σ : Type*} [CommSemiring R] (i : σ) (n : ℕ) (a : R) :
    (monomial n a).toMvPolynomial i = MvPolynomial.monomial (Finsupp.single i n) a := by
  simp [toMvPolynomial, MvPolynomial.X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial]
end Polynomial
end
end

-- TauCeti.Algebra.MvPolynomial.Fin.Two
section
section
namespace MvPolynomial
variable {R : Type*} [CommSemiring R]
theorem aeval_fin_two_eq_sum {A : Type*} [CommSemiring A] [Algebra R A]
    (φ : MvPolynomial (Fin 2) R) (a b : A) :
    aeval ![a, b] φ = ∑ s ∈ φ.support, algebraMap R A (φ.coeff s) * (a ^ s 0 * b ^ s 1) := by
  rw [aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two]
theorem aeval_monomial_fin_two {A : Type*} [CommSemiring A] [Algebra R A] (a b : A)
    (s : Fin 2 →₀ ℕ) (c : R) :
    aeval ![a, b] (monomial s c) = algebraMap R A c * (a ^ s 0 * b ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
@[simp]
theorem coeff_X_zero_pow_mul_X_one_pow (i j r m : ℕ) :
    (X 0 ^ r * X 1 ^ m : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 i + Finsupp.single 1 j) =
      if r = i ∧ m = j then 1 else 0 := by
  have h := coeff_prod_univ_X_pow (A := R) ![r, m] (Finsupp.single 0 i + Finsupp.single 1 j)
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h
  simpa [Fin.prod_univ_two, Fin.forall_fin_two] using h
theorem IsHomogeneous.add_eq_of_mem_support {φ : MvPolynomial (Fin 2) R} {n : ℕ}
    (hφ : φ.IsHomogeneous n) {s : Fin 2 →₀ ℕ} (hs : s ∈ φ.support) : s 0 + s 1 = n := by
  by_contra h
  refine mem_support_iff.mp hs (hφ.coeff_eq_zero ?_)
  rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
theorem add_le_totalDegree_of_mem_support {φ : MvPolynomial (Fin 2) R} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ φ.support) : s 0 + s 1 ≤ φ.totalDegree := by
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using le_totalDegree hs
theorem exists_mem_support_add_eq_totalDegree {φ : MvPolynomial (Fin 2) R} (hφ : φ ≠ 0) :
    ∃ s ∈ φ.support, s 0 + s 1 = φ.totalDegree := by
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup φ.support
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hφ)) fun s ↦ s.sum fun _ e ↦ e
  exact ⟨s, hs, by simpa [totalDegree, Finsupp.sum_fintype, Fin.sum_univ_two] using hsup.symm⟩
theorem eq_single_one_of_mem_support {φ : MvPolynomial (Fin 2) R} {n : ℕ}
    (hφ : φ.totalDegree ≤ n) {s : Fin 2 →₀ ℕ} (hs : s ∈ φ.support) (h1 : s 1 = n) :
    s = Finsupp.single 1 n := by
  have := (add_le_totalDegree_of_mem_support hs).trans hφ
  ext i
  fin_cases i <;> simp <;> omega
theorem totalDegree_pos_of_aeval_eq_zero {φ : MvPolynomial (Fin 2) R}
    (hc : φ.coeff (Finsupp.single 1 φ.totalDegree) = 1) {A : Type*} [CommSemiring A]
    [Nontrivial A] [Algebra R A] {v : Fin 2 → A} (hv : aeval v φ = 0) : 0 < φ.totalDegree := by
  refine Nat.pos_of_ne_zero fun h0 ↦ one_ne_zero (α := A) ?_
  rw [h0, Finsupp.single_zero] at hc
  rw [← hv, totalDegree_eq_zero_iff_eq_C.mp h0, hc, map_one, map_one]
noncomputable def inftyChart (n : ℕ) (φ : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  ∑ s ∈ φ.support, monomial (Finsupp.single 0 (n - (s 0 + s 1)) + Finsupp.single 1 (s 1))
    (φ.coeff s)
theorem inftyChart_add (n : ℕ) (φ ψ : MvPolynomial (Fin 2) R) :
    inftyChart n (φ + ψ) = inftyChart n φ + inftyChart n ψ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
@[simp]
theorem inftyChart_monomial (n : ℕ) (s : Fin 2 →₀ ℕ) (c : R) :
    inftyChart n (monomial s c) =
      monomial (Finsupp.single 0 (n - (s 0 + s 1)) + Finsupp.single 1 (s 1)) c := by
  classical
  by_cases hc : c = 0
  · simp [hc, inftyChart]
  · simp [inftyChart, support_monomial, hc]
theorem coeff_inftyChart {φ : MvPolynomial (Fin 2) R} {n : ℕ} (hφ : φ.totalDegree ≤ n)
    (s : Fin 2 →₀ ℕ) :
    (inftyChart n φ).coeff s = if s 0 + s 1 ≤ n then
      φ.coeff (Finsupp.single 0 (n - (s 0 + s 1)) + Finsupp.single 1 (s 1)) else 0 := by
  classical
  rw [inftyChart, coeff_sum]
  simp_rw [coeff_monomial]
  split_ifs with hs
  · rw [Finset.sum_eq_single (Finsupp.single 0 (n - (s 0 + s 1)) + Finsupp.single 1 (s 1))]
    · rw [ite_eq_left_iff]
      intro h
      exact (h (by ext i; fin_cases i <;> simp; omega)).elim
    · refine fun t ht hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne ?_).elim
      have := (add_le_totalDegree_of_mem_support ht).trans hφ
      have h0 := congrArg (· 0) h
      have h1 := congrArg (· 1) h
      simp at h0 h1
      ext i
      fin_cases i <;> simp <;> omega
    · intro h
      rw [notMem_support_iff.mp h]
      simp
  · refine Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ (hs ?_).elim
    have := (add_le_totalDegree_of_mem_support ht).trans hφ
    rw [← h]
    simp
    omega
theorem inftyChart_dehomogenize {G : MvPolynomial (Fin 3) R} {n : ℕ} (hG : G.IsHomogeneous n) :
    inftyChart n (TauCeti.dehomogenize 2 G) =
      rename (Equiv.swap 0 1) (TauCeti.dehomogenize 0 G) := by
  let L : MvPolynomial (Fin 2) R →+ MvPolynomial (Fin 2) R :=
    { toFun := inftyChart n, map_zero' := by simp [inftyChart], map_add' := inftyChart_add n }
  change L _ = _
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs : s 0 + s 1 + s 2 = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
      hG (mem_support_iff.mp hs)
  simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, TauCeti.dehomogenize_monomial,
    inftyChart_monomial, rename_monomial]
  refine congrArg (fun t ↦ monomial t (G.coeff s)) ?_
  have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  ext i
  fin_cases i <;> simp [Finsupp.mapDomain_equiv_apply, h21]
  omega
theorem totalDegree_inftyChart_le {φ : MvPolynomial (Fin 2) R} {n : ℕ}
    (hφ : φ.totalDegree ≤ n) : (inftyChart n φ).totalDegree ≤ n := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl, id_eq, id_eq]
  have := (add_le_totalDegree_of_mem_support hs).trans hφ
  omega
@[simp]
theorem coeff_single_one_inftyChart {φ : MvPolynomial (Fin 2) R} {n : ℕ}
    (hφ : φ.totalDegree ≤ n) :
    (inftyChart n φ).coeff (Finsupp.single 1 n) = φ.coeff (Finsupp.single 1 n) := by
  simpa using coeff_inftyChart hφ (Finsupp.single 1 n)
section Semifield
variable {L : Type*} [Semifield L] [Algebra R L] {φ : MvPolynomial (Fin 2) R} {n : ℕ}
theorem aeval_inftyChart (hφ : φ.totalDegree ≤ n) {x : L} (hx : x ≠ 0) (y : L) :
    aeval ![x⁻¹, y * x⁻¹] (inftyChart n φ) = x⁻¹ ^ n * aeval ![x, y] φ := by
  rw [inftyChart, map_sum, aeval_fin_two_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((add_le_totalDegree_of_mem_support hs).trans hφ)
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), hm,
    Nat.add_sub_cancel_left]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [mul_pow, pow_add, inv_pow]
  field_simp [hx]
theorem aeval_pderiv_one_inftyChart (hφ : φ.totalDegree ≤ n) {x : L} (hx : x ≠ 0) (y : L) :
    aeval ![x⁻¹, y * x⁻¹] (pderiv 1 (inftyChart n φ)) =
      x⁻¹ ^ (n - 1) * aeval ![x, y] (pderiv 1 φ) := by
  conv_rhs => rw [φ.as_sum]
  rw [inftyChart, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((add_le_totalDegree_of_mem_support hs).trans hφ)
  simp only [pderiv_monomial, aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero, zero_add, tsub_zero, map_mul, map_natCast]
  rcases Nat.eq_zero_or_eq_succ_pred (s 1) with h0 | hj
  · simp [h0]
  · set j := (s 1).pred
    rw [hm, hj, Nat.succ_sub_one, show s 0 + j.succ + m - 1 = s 0 + j + m by omega,
      show s 0 + j.succ + m - (s 0 + j.succ) = m by omega]
    simp only [mul_pow, pow_add, inv_pow]
    field_simp [hx]
end Semifield
section Algebra
variable {k : Type*}
open scoped Polynomial
theorem exists_sum_coeff_mul_pow_ne_zero [CommRing k] [IsDomain k]
    {φ : MvPolynomial (Fin 2) k} (hφ : φ ≠ 0)
    (hcard : (φ.totalDegree : ℕ∞) < ENat.card k) :
    ∃ c : k, ∑ s ∈ φ.support with s 0 + s 1 = φ.totalDegree, φ.coeff s * c ^ s 0 ≠ 0 := by
  classical
  set n := φ.totalDegree
  let g : k[X] := ∑ s ∈ φ.support with s 0 + s 1 = n, Polynomial.C (φ.coeff s) * Polynomial.X ^ s 0
  have hdeg : g.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := (Finset.mem_filter.1 hs).2; omega)
  obtain ⟨s₀, hs₀, hs₀n⟩ := exists_mem_support_add_eq_totalDegree hφ
  have hs₀S : s₀ ∈ φ.support.filter fun s ↦ s 0 + s 1 = n := Finset.mem_filter.2 ⟨hs₀, hs₀n⟩
  have hg : g ≠ 0 := by
    intro h0
    have := congrArg (fun p : k[X] ↦ p.coeff (s₀ 0)) h0
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single s₀ (fun s hs hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne ?_).elim)
      (fun h ↦ (h hs₀S).elim)] at this
    · simp only [↓reduceIte] at this
      exact (MvPolynomial.mem_support_iff.mp hs₀) this
    · have h1 := (Finset.mem_filter.1 hs).2
      ext i
      fin_cases i <;> simp <;> omega
  obtain ⟨c, hc⟩ := g.exists_eval_ne_zero_of_natDegree_lt_card hg
    (lt_of_le_of_lt (Nat.cast_le.mpr hdeg) (Cardinal.natCast_lt_toENat.mp hcard))
  exact ⟨c, by simpa [g, Polynomial.eval_finsetSum] using hc⟩
theorem natDegree_minpoly_le_totalDegree [CommSemiring k] {K F : Type*} [Field K] [CommRing F]
    [Algebra k K] [FaithfulSMul k K] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
    {φ : MvPolynomial (Fin 2) k} {u : K} {y : F}
    {c : k} (hφ : aeval ![algebraMap K F u + algebraMap k F c * y, y] φ = 0)
    (hc : ∑ s ∈ φ.support with s 0 + s 1 = φ.totalDegree, φ.coeff s * c ^ s 0 ≠ 0) :
    (minpoly K y).natDegree ≤ φ.totalDegree := by
  classical
  set n := φ.totalDegree
  let L : K[X] := Polynomial.C (algebraMap k K c) * Polynomial.X +
    Polynomial.C u
  let ψ : K[X] := ∑ s ∈ φ.support,
    Polynomial.C (algebraMap k K (φ.coeff s)) * (L ^ s 0 * Polynomial.X ^ s 1)
  have hL : L.natDegree ≤ 1 := Polynomial.natDegree_linear_le
  have hterm : ∀ s : Fin 2 →₀ ℕ, (L ^ s 0 * Polynomial.X ^ s 1).natDegree ≤ s 0 + s 1 :=
    fun s ↦ Polynomial.natDegree_mul_le.trans (add_le_add
      ((Polynomial.natDegree_pow_le_of_le _ hL).trans (by rw [mul_one]))
      (Polynomial.natDegree_X_pow_le _))
  have hψdeg : ψ.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((hterm s).trans (add_le_totalDegree_of_mem_support hs))
  have hcoeff : ψ.coeff n =
      algebraMap k K (∑ s ∈ φ.support with s 0 + s 1 = n, φ.coeff s * c ^ s 0) := by
    rw [Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Polynomial.coeff_C_mul]
    split_ifs with hsn
    · have hpow := Polynomial.coeff_pow_of_natDegree_le (m := s 0) hL
      rw [mul_one] at hpow
      rw [← hsn, Polynomial.coeff_mul_X_pow, hpow]
      simp [L]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hterm s).trans_lt
        (lt_of_le_of_ne (add_le_totalDegree_of_mem_support hs) hsn)), mul_zero]
  have hψ0 : ψ ≠ 0 := fun h ↦ hc <| FaithfulSMul.algebraMap_injective k K <| by
    rw [← hcoeff, h, Polynomial.coeff_zero, map_zero]
  have hψy : Polynomial.aeval y ψ = 0 := by
    rw [← hφ, aeval_fin_two_eq_sum]
    simp [ψ, L, ← IsScalarTower.algebraMap_apply, add_comm]
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ y hψ0 hψy)).trans hψdeg
end Algebra
end MvPolynomial
namespace Polynomial.Bivariate
open scoped Polynomial
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Algebra R[X] A]
  [IsScalarTower R R[X] A]
@[simp]
theorem aeval_equivMvPolynomial (y : A) (p : R[X][Y]) :
    MvPolynomial.aeval ![algebraMap R[X] A X, y] (equivMvPolynomial R p) = aeval y p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp_all
    | monomial m c =>
      simp_rw [← C_mul_X_pow_eq_monomial]
      simp [equivMvPolynomial, IsScalarTower.algebraMap_apply R R[X] A]
theorem aeval_map_eq_aeval_equivMvPolynomial {K F : Type*} [CommSemiring K] [CommSemiring F]
    [Algebra R K] [Algebra R[X] K] [IsScalarTower R R[X] K] [Algebra K F] [Algebra R F]
    [IsScalarTower R K F] (p : R[X][X]) (y : F) :
    aeval y (p.map (algebraMap R[X] K)) =
      MvPolynomial.aeval ![algebraMap K F (algebraMap R[X] K X), y] (equivMvPolynomial R p) := by
  let _ : Algebra R[X] F := ((algebraMap K F).comp (algebraMap R[X] K)).toAlgebra
  have : IsScalarTower R[X] K F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R[X] F := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply R[X] K F, ← IsScalarTower.algebraMap_apply R R[X] K,
      ← IsScalarTower.algebraMap_apply R K F]
  rw [aeval_map_algebraMap, ← aeval_equivMvPolynomial, IsScalarTower.algebraMap_apply R[X] K F]
section MvPolynomial
variable {R : Type*} [CommSemiring R]
@[simp]
theorem equivMvPolynomial_symm_monomial (s : Fin 2 →₀ ℕ) (c : R) :
    (equivMvPolynomial R).symm (MvPolynomial.monomial s c) = C (C c * X ^ s 0) * X ^ s 1 := by
  rw [MvPolynomial.monomial_eq]
  simp [Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
theorem natDegree_equivMvPolynomial_symm_le {φ : MvPolynomial (Fin 2) R} {n : ℕ}
    (hφ : φ.totalDegree ≤ n) : ((equivMvPolynomial R).symm φ).natDegree ≤ n := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [equivMvPolynomial_symm_monomial]
  exact (natDegree_C_mul_X_pow_le _ _).trans
    (by have := (MvPolynomial.add_le_totalDegree_of_mem_support hs).trans hφ; omega)
theorem coeff_equivMvPolynomial_symm_of_totalDegree_le {φ : MvPolynomial (Fin 2) R} {n : ℕ}
    (hφ : φ.totalDegree ≤ n) :
    ((equivMvPolynomial R).symm φ).coeff n = C (φ.coeff (Finsupp.single 1 n)) := by
  classical
  conv_lhs => rw [φ.as_sum]
  rw [map_sum, finsetSum_coeff]
  simp_rw [equivMvPolynomial_symm_monomial, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Finsupp.single 1 n)]
  · simp
  · exact fun s hs hne ↦ ite_eq_right_iff.mpr fun h ↦
      (hne (MvPolynomial.eq_single_one_of_mem_support hφ hs h.symm)).elim
  · intro h
    rw [MvPolynomial.notMem_support_iff.mp h]
    simp
theorem monic_equivMvPolynomial_symm {φ : MvPolynomial (Fin 2) R} {n : ℕ}
    (hφ : φ.totalDegree ≤ n) (hc : φ.coeff (Finsupp.single 1 n) = 1) :
    ((equivMvPolynomial R).symm φ).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n (natDegree_equivMvPolynomial_symm_le hφ)
    (by rw [coeff_equivMvPolynomial_symm_of_totalDegree_le hφ, hc, map_one])
theorem natDegree_equivMvPolynomial_symm [Nontrivial R] {φ : MvPolynomial (Fin 2) R} {n : ℕ}
    (hφ : φ.totalDegree ≤ n) (hc : φ.coeff (Finsupp.single 1 n) = 1) :
    ((equivMvPolynomial R).symm φ).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_equivMvPolynomial_symm_le hφ)
    (by rw [coeff_equivMvPolynomial_symm_of_totalDegree_le hφ, hc, map_one]; exact one_ne_zero)
end MvPolynomial
theorem isAlgebraic_of_aeval_algebraMap_eq_zero {k F : Type*} [CommRing k] [CommRing F]
    [Algebra k F] {φ : MvPolynomial (Fin 2) k} {a : k}
    (hq : ((equivMvPolynomial k).symm φ).map (evalRingHom a) ≠ 0) {y : F}
    (hy : MvPolynomial.aeval ![algebraMap k F a, y] φ = 0) : IsAlgebraic k y := by
  set q := (equivMvPolynomial k).symm φ
  refine ⟨q.map (evalRingHom a), hq, ?_⟩
  let _ : Algebra k[X] F := (aeval (algebraMap k F a)).toRingHom.toAlgebra
  have : IsScalarTower k k[X] F := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have h := aeval_equivMvPolynomial (R := k) (A := F) y q
  rw [AlgEquiv.apply_symm_apply, RingHom.algebraMap_toAlgebra] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hy] at h
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at h
  convert h.symm using 2
  (refine ringHom_ext (fun r ↦ ?_) ?_ <;> simp [RingHom.algebraMap_toAlgebra])
end Polynomial.Bivariate
end
end

-- TauCeti.Data.Finsupp.Fin
section
section
namespace Finsupp
variable {n : ℕ} {M : Type*}
theorem cons_add_cons [AddZeroClass M] (x y : M) (s t : Fin n →₀ M) :
    cons x s + cons y t = cons (x + y) (s + t) := by
  ext i
  cases i using Fin.cases <;> simp
theorem toLex_cons_lt_toLex_cons_iff [Zero M] [LT M] {x y : M} {s t : Fin n →₀ M} :
    toLex (cons x s) < toLex (cons y t) ↔ x < y ∨ x = y ∧ toLex s < toLex t := by
  simp only [Lex.lt_iff, ofLex_toLex]
  exact Fin.pi_lex_lt_cons_cons (α := fun _ ↦ M) (s := fun {_} ↦ (· < ·))
section Snoc
variable [Zero M]
noncomputable def snoc (s : Fin n →₀ M) (y : M) : Fin (n + 1) →₀ M :=
  equivFunOnFinite.symm (Fin.snoc (s : Fin n → M) y)
noncomputable def init (t : Fin (n + 1) →₀ M) : Fin n →₀ M :=
  equivFunOnFinite.symm (Fin.init t)
@[simp]
theorem coe_snoc (s : Fin n →₀ M) (y : M) : ⇑(snoc s y) = Fin.snoc (s : Fin n → M) y :=
  (rfl)
@[simp]
theorem coe_init (t : Fin (n + 1) →₀ M) : ⇑(init t) = Fin.init t :=
  (rfl)
theorem snoc_castSucc (s : Fin n →₀ M) (y : M) (i : Fin n) : snoc s y i.castSucc = s i := by
  simp
theorem snoc_last (s : Fin n →₀ M) (y : M) : snoc s y (Fin.last n) = y := by
  simp
theorem init_apply (t : Fin (n + 1) →₀ M) (i : Fin n) : init t i = t i.castSucc :=
  (rfl)
@[simp]
theorem init_snoc (s : Fin n →₀ M) (y : M) : init (snoc s y) = s := by
  ext i
  simp
@[simp]
theorem snoc_init_self (t : Fin (n + 1) →₀ M) : snoc (init t) (t (Fin.last n)) = t := by
  ext i
  simp
@[simp]
theorem snoc_zero_zero : snoc (0 : Fin n →₀ M) 0 = 0 := by
  ext i
  cases i using Fin.lastCases <;> simp
theorem snoc_injective2 : Function.Injective2 (snoc (n := n) (M := M)) := by
  intro s s' y y' h
  exact ⟨by simpa using congrArg init h, by simpa using DFunLike.congr_fun h (Fin.last n)⟩
@[simp]
theorem snoc_inj {s s' : Fin n →₀ M} {y y' : M} : snoc s y = snoc s' y' ↔ s = s' ∧ y = y' :=
  snoc_injective2.eq_iff
theorem eq_snoc_iff {t : Fin (n + 1) →₀ M} {s : Fin n →₀ M} {y : M} :
    t = snoc s y ↔ init t = s ∧ t (Fin.last n) = y := by
  conv_lhs => rw [← snoc_init_self t]
  exact snoc_inj
theorem toLex_snoc_lt_toLex_snoc_iff [LT M] {x y : M} {s t : Fin n →₀ M} :
    toLex (snoc s x) < toLex (snoc t y) ↔ toLex s < toLex t ∨ s = t ∧ x < y := by
  simp only [Lex.lt_iff, ofLex_toLex, coe_snoc]
  constructor
  · rintro ⟨i, hlt, hi⟩
    cases i using Fin.lastCases with
    | last =>
      refine .inr ⟨ext fun j ↦ ?_, by simpa using hi⟩
      simpa using hlt j.castSucc (Fin.castSucc_lt_last j)
    | cast i =>
      refine .inl ⟨i, fun j hj ↦ ?_, by simpa using hi⟩
      simpa using hlt j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj)
  · rintro (⟨i, hlt, hi⟩ | ⟨rfl, h⟩)
    · refine ⟨i.castSucc, fun j hj ↦ ?_, by simpa using hi⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj (Fin.castSucc_lt_last i).not_gt
      | cast j => simpa using hlt j (Fin.castSucc_lt_castSucc_iff.1 hj)
    · refine ⟨Fin.last n, fun j hj ↦ ?_, by simpa using h⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj (lt_irrefl _)
      | cast j => simp
end Snoc
theorem snoc_add_snoc [AddZeroClass M] (s t : Fin n →₀ M) (x y : M) :
    snoc s x + snoc t y = snoc (s + t) (x + y) := by
  ext i
  cases i using Fin.lastCases <;> simp
theorem ext_iff_of_fin_three [Zero M] {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {d d' : Fin 3 →₀ M} : d = d' ↔ d a = d' a ∧ d b = d' b ∧ d c = d' c := by
  refine ⟨by rintro rfl; simp, fun ⟨h₁, h₂, h₃⟩ => Finsupp.ext fun x => ?_⟩
  rcases (by omega : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl <;> assumption
end Finsupp
end
end

-- TauCeti.Algebra.MvPolynomial.Fin.Three
section
section
namespace MvPolynomial
variable {R : Type*} [CommSemiring R]
theorem coeff_add_pow_mul_X_pow_fin_three {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (m k : ℕ) (d : Fin 3 →₀ ℕ) :
    ((X a + X b) ^ m * X c ^ k : MvPolynomial (Fin 3) R).coeff d =
      if d a + d b = m ∧ d c = k then (m.choose (d a) : R) else 0 := by
  classical
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have key (l : ℕ) : (X a ^ l * X b ^ (m - l) * (m.choose l : MvPolynomial (Fin 3) R) *
      X c ^ k).coeff d = if d a = l ∧ d b = m - l ∧ d c = k then (m.choose l : R) else 0 := by
    rw [← map_natCast (C : R →+* _)]
    simp only [C_apply, X_pow_eq_monomial, monomial_mul_monomial, add_zero, mul_one, one_mul,
      coeff_monomial, Finsupp.ext_iff_of_fin_three hab hac hbc]
    simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, eq_comm]
  simp only [key]
  split_ifs with h
  · rw [Finset.sum_eq_single (d a)]
    · rw [ite_eq_left ⟨rfl, by omega, h.2⟩]
    · intro l _ hl
      rw [ite_eq_right (by omega)]
    · intro hd
      simp at hd
      omega
  · refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [ite_eq_right (by omega)]
theorem coeff_X_pow_mul_X_pow_fin_three {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (m k : ℕ) (d : Fin 3 →₀ ℕ) :
    (X a ^ m * X c ^ k : MvPolynomial (Fin 3) R).coeff d =
      if d a = m ∧ d b = 0 ∧ d c = k then 1 else 0 := by
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial]
  simp only [Finsupp.ext_iff_of_fin_three hab hac hbc]
  simp [hac, hbc, hab.symm, hac.symm, eq_comm]
theorem coeff_aeval_X_add_X_X (g : MvPolynomial (Fin 2) R) (d : Fin 3 →₀ ℕ) :
    (aeval ![X 0 + X 1, X 2] g).coeff d =
      (d 0 + d 1).choose (d 0) *
        g.coeff (Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (d 2)) := by
  induction g using MvPolynomial.induction_on' with
  | monomial u c =>
    classical
    rw [aeval_monomial_fin_two, algebraMap_eq, coeff_C_mul,
      coeff_add_pow_mul_X_pow_fin_three (by decide) (by decide) (by decide), coeff_monomial]
    simp only [Finsupp.ext_iff, Fin.forall_fin_two]
    split_ifs <;> simp_all [mul_comm]
  | add p q hp hq => simpa [mul_add] using congrArg₂ (· + ·) hp hq
theorem coeff_aeval_X_X_add_X (g : MvPolynomial (Fin 2) R) (d : Fin 3 →₀ ℕ) :
    (aeval ![X 0, X 1 + X 2] g).coeff d =
      (d 1 + d 2).choose (d 1) *
        g.coeff (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1 + d 2)) := by
  induction g using MvPolynomial.induction_on' with
  | monomial u c =>
    classical
    rw [aeval_monomial_fin_two, algebraMap_eq, mul_comm (X 0 ^ _), coeff_C_mul,
      coeff_add_pow_mul_X_pow_fin_three (by decide) (by decide) (by decide), coeff_monomial]
    simp only [Finsupp.ext_iff, Fin.forall_fin_two]
    split_ifs <;> simp_all [mul_comm]
  | add p q hp hq => simpa [mul_add] using congrArg₂ (· + ·) hp hq
theorem coeff_aeval_X_zero_X_one (g : MvPolynomial (Fin 2) R) (d : Fin 3 →₀ ℕ) :
    (aeval ![X 0, X 1] g).coeff d =
      if d 2 = 0 then g.coeff (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) else 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial u c =>
    classical
    rw [aeval_monomial_fin_two, algebraMap_eq, coeff_C_mul,
      coeff_X_pow_mul_X_pow_fin_three (b := 2) (by decide) (by decide) (by decide), coeff_monomial]
    simp only [Finsupp.ext_iff, Fin.forall_fin_two]
    split_ifs <;> simp_all
  | add p q hp hq => simpa [ite_add_ite] using congrArg₂ (· + ·) hp hq
theorem coeff_aeval_X_one_X_two (g : MvPolynomial (Fin 2) R) (d : Fin 3 →₀ ℕ) :
    (aeval ![X 1, X 2] g).coeff d =
      if d 0 = 0 then g.coeff (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)) else 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial u c =>
    classical
    rw [aeval_monomial_fin_two, algebraMap_eq, coeff_C_mul,
      coeff_X_pow_mul_X_pow_fin_three (b := 0) (by decide) (by decide) (by decide), coeff_monomial]
    simp only [Finsupp.ext_iff, Fin.forall_fin_two]
    split_ifs <;> simp_all
  | add p q hp hq => simpa [ite_add_ite] using congrArg₂ (· + ·) hp hq
end MvPolynomial
end
end
