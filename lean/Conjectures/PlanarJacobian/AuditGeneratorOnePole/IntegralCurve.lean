import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Conjectures.PlanarJacobian.AuditGeneratorOnePole.LocalAlgebra

/-
Copyright 2026 Daniil Kiselev. Licensed under Apache-2.0.
Adapted from Plane Keller maps whose first coordinate is a field generator,
https://doi.org/10.5281/zenodo.24946576, revision 06d7838.
Modified for the 4.36 toolchain. Selected and regrouped auxiliary results, expanded
local symbols and adjusted proofs. Original files are identified below.
-/

-- RationalFibre/IC/Poly.lean
section
open Polynomial

namespace PJOnePole.IC

noncomputable def bev {k S : Type*} [CommRing k] [CommRing S] (ι : k →+* S) (a b : S) :
    k[X][X] →+* S :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom ι a) b

lemma bev_apply {k S : Type*} [CommRing k] [CommRing S] (ι : k →+* S) (a b : S) (h : k[X][X]) :
    bev ι a b h = h.eval₂ (Polynomial.eval₂RingHom ι a) b := rfl

lemma bev_map {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S'] (ι : k →+* S) (ψ : S →+* S')
    (a b : S) (h : k[X][X]) : ψ (bev ι a b h) = bev (ψ.comp ι) (ψ a) (ψ b) h := by
  rw [bev_apply, bev_apply, Polynomial.hom_eval₂]
  congr 1
  ext c
  · simp
  · simp

lemma bev_C_C {k S : Type*} [CommRing k] [CommRing S] (ι : k →+* S) (a b : S) (c : k) :
    bev ι a b (C (C c)) = ι c := by
  simp [bev_apply]

def Tgt (k : Type*) [Field k] := k[X]

noncomputable instance (k : Type*) [Field k] : CommRing (Tgt k) := inferInstanceAs (CommRing k[X])
instance (k : Type*) [Field k] : IsDomain (Tgt k) := inferInstanceAs (IsDomain k[X])

def toT {k : Type*} [Field k] (p : k[X]) : Tgt k := p

lemma toT_mul {k : Type*} [Field k] (p q : k[X]) : toT (p * q) = toT p * toT q := rfl
lemma toT_add {k : Type*} [Field k] (p q : k[X]) : toT (p + q) = toT p + toT q := rfl
lemma toT_pow {k : Type*} [Field k] (p : k[X]) (n : ℕ) : toT (p ^ n) = toT p ^ n := rfl

theorem isUnit_leadingCoeff_of_curve {k : Type*} [Field k] {h : k[X][X]} (hh : Irreducible h)
    {l₁ l₂ : k[X]} (hl₁ : 0 < l₁.natDegree) (he : bev (C : k →+* k[X]) l₁ l₂ h = 0) :
    IsUnit h.leadingCoeff := by
  letI : Algebra k[X] (Tgt k) :=
    RingHom.toAlgebra ((Polynomial.eval₂RingHom (C : k →+* k[X]) l₁ : k[X] →+* k[X]) : k[X] →+* Tgt k)
  have halg : ∀ q : k[X], algebraMap k[X] (Tgt k) q = toT (q.comp l₁) := fun q => rfl
  have hinj : Function.Injective (algebraMap k[X] (Tgt k)) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [halg] at hq
    have hq' : q.comp l₁ = 0 := hq
    rw [comp_eq_zero_iff] at hq'
    rcases hq' with hq' | ⟨-, hq'⟩
    · exact hq'
    · exfalso
      have := congrArg natDegree hq'
      rw [natDegree_C] at this
      omega
  haveI : Module.IsTorsionFree k[X] (Tgt k) := (Module.isTorsionFree_iff_algebraMap_injective).2 hinj
  have hcompC : (algebraMap k[X] (Tgt k)).comp (C : k →+* k[X]) =
      ((C : k →+* k[X]) : k →+* Tgt k) := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, halg, C_comp]; rfl

  have hev : ∀ l : k[X], (l.map (C : k →+* k[X])).eval₂ (algebraMap k[X] (Tgt k)) (toT X) = toT l := by
    intro l
    rw [eval₂_map, hcompC]
    exact eval₂_C_X
  have hlc : l₁.leadingCoeff ≠ 0 := by
    intro h0; rw [leadingCoeff_eq_zero] at h0; rw [h0] at hl₁; simp at hl₁

  have hXint : IsIntegral k[X] (toT (X : k[X])) := by
    let P : k[X][X] := C (C l₁.leadingCoeff⁻¹) * (l₁.map C - C X)
    have hdeg : (C X : k[X][X]).natDegree < (l₁.map C).natDegree := by
      rw [natDegree_C, natDegree_map_eq_of_injective C_injective]; exact hl₁
    have hlcP : (l₁.map C - C X : k[X][X]).leadingCoeff = C l₁.leadingCoeff := by
      rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hdeg),
        leadingCoeff_map_of_injective C_injective]
    refine ⟨P, ?_, ?_⟩
    · apply monic_C_mul_of_mul_leadingCoeff_eq_one
      rw [hlcP, ← C_mul, inv_mul_cancel₀ hlc, C_1]
    · simp only [P, eval₂_mul, eval₂_C, eval₂_sub, hev]
      rw [halg X, X_comp, sub_self, mul_zero]
  have hint : ∀ l : k[X], IsIntegral k[X] (toT l) := by
    intro l
    induction l using Polynomial.induction_on with
    | C c =>
      have : toT (C c) = algebraMap k[X] (Tgt k) (C c) := by rw [halg, C_comp]
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [toT_add]; exact IsIntegral.add hp hq
    | monomial n c _ =>
      rw [toT_mul, toT_pow]
      refine IsIntegral.mul ?_ (IsIntegral.pow hXint _)
      have : toT (C c) = algebraMap k[X] (Tgt k) (C c) := by rw [halg, C_comp]
      rw [this]; exact isIntegral_algebraMap
  have hl₂int := hint l₂
  have hae : Polynomial.aeval (toT l₂) h = 0 := he
  obtain ⟨N, hN⟩ := minpoly.isIntegrallyClosed_dvd hl₂int hae
  have hM : ¬ IsUnit (minpoly k[X] (toT l₂)) := by
    intro hu
    have := minpoly.natDegree_pos hl₂int
    rw [natDegree_eq_zero_of_isUnit hu] at this
    exact lt_irrefl 0 this
  have hNu : IsUnit N := (hh.isUnit_or_isUnit hN).resolve_left hM
  rw [hN, leadingCoeff_mul, (minpoly.monic hl₂int).leadingCoeff, one_mul]
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hNu
  rw [leadingCoeff_C]
  exact hr

theorem exists_curve_over_base {k κ : Type*} [Field k] [IsAlgClosed k] [Field κ] [Algebra k κ]
    {h : k[X][X]} {l₁ l₂ : κ[X]} (hl₁ : 0 < l₁.natDegree)
    (he : bev ((C : κ →+* κ[X]).comp (algebraMap k κ)) l₁ l₂ h = 0) :
    ∃ m₁ m₂ : k[X], 0 < m₁.natDegree ∧ bev (C : k →+* k[X]) m₁ m₂ h = 0 := by
  classical
  set D : Subalgebra k κ :=
    Algebra.adjoin k ((↑(l₁.coeffs ∪ l₂.coeffs ∪ {l₁.leadingCoeff⁻¹}) : Set κ)) with hD
  have hfg : D.FG := Subalgebra.fg_adjoin_finset _
  haveI : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).mp hfg

  obtain ⟨m, hm⟩ := Ideal.exists_maximal D
  letI : Field (D ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (D ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  haveI : Module.Finite k (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (D ⧸ m)
  haveI : Algebra.IsAlgebraic k (D ⧸ m) := Algebra.IsAlgebraic.of_finite k _
  let φ : D →ₐ[k] k := (IsAlgClosed.lift (R := k) (S := D ⧸ m) (M := k)).comp (Ideal.Quotient.mkₐ k m)

  have hmem : ∀ x ∈ (↑(l₁.coeffs ∪ l₂.coeffs ∪ {l₁.leadingCoeff⁻¹}) : Set κ), x ∈ D :=
    fun x hx => Algebra.subset_adjoin hx
  have hlift : ∀ l : κ[X], (∀ n, l.coeff n ≠ 0 → l.coeff n ∈ D) →
      ∃ L : D[X], L.map (algebraMap D κ) = l := by
    intro l hl
    have : l ∈ Polynomial.lifts (algebraMap D κ) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      by_cases h0 : l.coeff n = 0
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨⟨l.coeff n, hl n h0⟩, rfl⟩
    obtain ⟨L, hL⟩ := this
    exact ⟨L, by simpa using hL⟩
  obtain ⟨L₁, hL₁⟩ := hlift l₁ (fun n hn => hmem _ (by
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe]
    exact Or.inl (Or.inl (coeff_mem_coeffs hn))))
  obtain ⟨L₂, hL₂⟩ := hlift l₂ (fun n hn => hmem _ (by
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe]
    exact Or.inl (Or.inr (coeff_mem_coeffs hn))))
  have hDinj : Function.Injective (algebraMap D κ) := Subtype.val_injective
  have hdegL : L₁.natDegree = l₁.natDegree := by
    rw [← hL₁, natDegree_map_eq_of_injective hDinj]

  have hlc : l₁.leadingCoeff ≠ 0 := by
    intro h0; rw [leadingCoeff_eq_zero] at h0; rw [h0] at hl₁; simp at hl₁
  have hinvD : l₁.leadingCoeff⁻¹ ∈ D := hmem _ (by simp)
  have hlcL : algebraMap D κ L₁.leadingCoeff = l₁.leadingCoeff := by
    rw [← hL₁, leadingCoeff_map_of_injective hDinj]
  have hunit : L₁.leadingCoeff * ⟨l₁.leadingCoeff⁻¹, hinvD⟩ = 1 := by
    apply hDinj
    rw [map_mul, hlcL, map_one]
    exact mul_inv_cancel₀ hlc
  have hφlc : φ L₁.leadingCoeff ≠ 0 := by
    intro h0
    have := congrArg φ hunit
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hφlc' : (φ : D →+* k) L₁.leadingCoeff ≠ 0 := hφlc
  refine ⟨L₁.map (φ : D →+* k), L₂.map (φ : D →+* k), ?_, ?_⟩
  · rw [natDegree_map_of_leadingCoeff_ne_zero _ hφlc', hdegL]; exact hl₁
  ·
    have key := bev_map ((C : D →+* D[X]).comp (algebraMap k D)) (mapRingHom (algebraMap D κ)) L₁ L₂ h
    simp only [coe_mapRingHom] at key
    rw [hL₁, hL₂] at key
    have hι : (mapRingHom (algebraMap D κ)).comp ((C : D →+* D[X]).comp (algebraMap k D))
        = (C : κ →+* κ[X]).comp (algebraMap k κ) := by
      refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C]
      rfl
    rw [hι, he] at key
    have hD0 : bev ((C : D →+* D[X]).comp (algebraMap k D)) L₁ L₂ h = 0 :=
      map_injective _ hDinj (by rw [key, Polynomial.map_zero])
    have key2 := bev_map ((C : D →+* D[X]).comp (algebraMap k D)) (mapRingHom (φ : D →+* k)) L₁ L₂ h
    rw [hD0, map_zero] at key2
    have hι2 : (mapRingHom (φ : D →+* k)).comp ((C : D →+* D[X]).comp (algebraMap k D))
        = (C : k →+* k[X]) := by
      refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C, AlgHom.coe_toRingHom, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [hι2] at key2
    simp only [coe_mapRingHom] at key2
    exact key2.symm

theorem lemmaP {k κ : Type*} [Field k] [IsAlgClosed k] [Field κ] [Algebra k κ] {a : k[X][X]}
    (ha : a ≠ 0) {l₁ l₂ : κ[X]} (hnc : 0 < l₁.natDegree ∨ 0 < l₂.natDegree)
    (he : bev ((C : κ →+* κ[X]).comp (algebraMap k κ)) l₁ l₂ a = 0)
    (htr : Transcendental k (l₁.eval 0)) :
    ∃ p : k[X][X], p.Monic ∧ bev (algebraMap k κ) (l₁.eval 0) (l₂.eval 0) p = 0 := by
  classical
  set ι := (C : κ →+* κ[X]).comp (algebraMap k κ)

  have hdvd : a ∣ (UniqueFactorizationMonoid.factors a).prod :=
    (UniqueFactorizationMonoid.factors_prod ha).symm.dvd
  obtain ⟨w, hw⟩ := hdvd
  have hprod : bev ι l₁ l₂ (UniqueFactorizationMonoid.factors a).prod = 0 := by
    rw [hw, map_mul, he, zero_mul]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
  obtain ⟨h, hfac, hh0⟩ := hprod
  have hirr : Irreducible h := UniqueFactorizationMonoid.irreducible_of_factor h hfac

  have hl₁ : 0 < l₁.natDegree := by
    by_contra hc
    have hc0 : l₁.natDegree = 0 := by omega
    have hl₂ : 0 < l₂.natDegree := hnc.resolve_left hc
    have hl₁C : l₁ = C (l₁.eval 0) := by
      rw [eq_C_of_natDegree_eq_zero hc0]; simp
    set u := l₁.eval 0
    set h' : κ[X] := h.map (Polynomial.eval₂RingHom (algebraMap k κ) u)
    have hcomp : h'.comp l₂ = 0 := by
      rw [← hh0, hl₁C, bev_apply]
      change (h.map (Polynomial.eval₂RingHom (algebraMap k κ) u)).eval₂ C l₂ = _
      rw [eval₂_map]
      congr 1
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp [ι]
      · simp
    rw [comp_eq_zero_iff] at hcomp
    have hh' : h' = 0 := by
      rcases hcomp with h0 | ⟨-, h0⟩
      · exact h0
      · exfalso
        have := congrArg natDegree h0
        rw [natDegree_C] at this
        omega
    apply hirr.ne_zero
    apply Polynomial.ext
    intro j
    have := congrArg (fun q => q.coeff j) hh'
    simp only [h', coeff_map, coeff_zero] at this
    by_contra hj
    exact htr ⟨h.coeff j, hj, by simpa [Polynomial.aeval_def] using this⟩

  obtain ⟨m₁, m₂, hm₁, hm⟩ := exists_curve_over_base hl₁ hh0
  obtain ⟨c, hc⟩ := isUnit_leadingCoeff_of_curve hirr hm₁ hm
  refine ⟨C (↑c⁻¹ : k[X]) * h, ?_, ?_⟩
  · apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [← hc]; simp
  · have h0 : bev (algebraMap k κ) (l₁.eval 0) (l₂.eval 0) h = 0 := by
      have key := bev_map ι (Polynomial.evalRingHom (0 : κ)) l₁ l₂ h
      rw [hh0, map_zero] at key
      have hι : (Polynomial.evalRingHom (0 : κ)).comp ι = algebraMap k κ :=
        RingHom.ext fun c => by simp [ι]
      rw [hι] at key
      simp only [coe_evalRingHom] at key
      exact key.symm
    rw [map_mul, h0, mul_zero]

end PJOnePole.IC
end

-- RationalFibre/IC/Valued.lean
section
open Polynomial

namespace PJOnePole.IC

variable {L Ω : Type*} [Field L] [Field Ω]

theorem exists_comap_eq (f : L →+* Ω) (V : ValuationSubring L) :
    ∃ 𝒱 : ValuationSubring Ω, ∀ a : L, f a ∈ 𝒱 ↔ a ∈ V := by
  obtain ⟨𝒱, hle, hloc⟩ := (LocalSubring.map f V.toLocalSubring).exists_le_valuationSubring
  refine ⟨𝒱, fun a => ⟨fun h => ?_, fun h => hle (Subring.mem_map.mpr ⟨a, h, rfl⟩)⟩⟩
  by_contra ha
  have ha0 : a ≠ 0 := by rintro rfl; exact ha V.zero_mem
  have hinv : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left ha
  have hb : f a⁻¹ ∈ (LocalSubring.map f V.toLocalSubring).toSubring :=
    Subring.mem_map.mpr ⟨a⁻¹, hinv, rfl⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f a⁻¹, hb⟩) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f a, h⟩, ?_⟩
    apply Subtype.ext
    change f a⁻¹ * f a = 1
    rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
  have hu2 : IsUnit (⟨f a⁻¹, hb⟩ : (LocalSubring.map f V.toLocalSubring).toSubring) :=
    hloc.map_nonunit _ hu
  obtain ⟨c, hc⟩ := hu2.exists_right_inv
  obtain ⟨d, hd, hdc⟩ := Subring.mem_map.mp c.2
  have h1 : f (a⁻¹ * d) = f 1 := by
    rw [map_mul, hdc, map_one]
    exact congrArg Subtype.val hc
  have h2 : a⁻¹ * d = 1 := f.injective h1
  have h3 : d = a := by
    have := congrArg (a * ·) h2
    simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at this
    exact this
  exact ha (h3 ▸ hd)

theorem valuation_lt_one_iff' (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]

theorem lt_one_comap_iff (f : L →+* Ω) {V : ValuationSubring L} {𝒱 : ValuationSubring Ω}
    (h𝒱 : ∀ a : L, f a ∈ 𝒱 ↔ a ∈ V) (a : L) : 𝒱.valuation (f a) < 1 ↔ V.valuation a < 1 := by
  rw [valuation_lt_one_iff', valuation_lt_one_iff', ← map_inv₀, h𝒱, map_eq_zero]

theorem valuation_eq_one_of_mem_of_inv_mem (A : ValuationSubring L) {x : L} (hx0 : x ≠ 0)
    (hx : x ∈ A) (hxi : x⁻¹ ∈ A) : A.valuation x = 1 := by
  have h1 := (A.valuation_le_one_iff x).2 hx
  rcases lt_or_eq_of_le h1 with h | h
  · exfalso
    rcases (valuation_lt_one_iff' A x).1 h with h0 | h0
    · exact hx0 h0
    · exact h0 hxi
  · exact h

theorem coeff_lt_one_of_root (A : ValuationSubring L) {p : L[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : p.natDegree ≤ n) (hc : ∀ j, A.valuation (p.coeff j) ≤ 1) {z : L}
    (hz : 1 < A.valuation z) (hroot : p.eval z = 0) : A.valuation (p.coeff n) < 1 := by
  set v := A.valuation
  by_contra hlt
  have h1 : v (p.coeff n) = 1 := le_antisymm (hc n) (not_lt.mp hlt)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ] at hroot
  have hz0 : (0 : _) < v z := lt_trans zero_lt_one hz
  have hlow : v (∑ j ∈ Finset.range n, p.coeff j * z ^ j) < v z ^ n := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hz0.ne')
    intro j hj
    rw [Finset.mem_range] at hj
    rw [map_mul, map_pow]
    calc v (p.coeff j) * v z ^ j ≤ 1 * v z ^ j := by gcongr; exact hc j
      _ = v z ^ j := one_mul _
      _ < v z ^ n := pow_lt_pow_right₀ hz hj
  have htop : v (p.coeff n * z ^ n) = v z ^ n := by rw [map_mul, map_pow, h1, one_mul]
  have hsum : v ((∑ j ∈ Finset.range n, p.coeff j * z ^ j) + p.coeff n * z ^ n) = v z ^ n := by
    rw [Valuation.map_add_eq_of_lt_right _ (htop ▸ hlow), htop]
  rw [hroot, map_zero] at hsum
  exact (pow_ne_zero _ hz0.ne') hsum.symm

theorem not_two_bad (A : ValuationSubring L) (lam s₀ s₁ : L) (hs₀ : A.valuation s₀ ≤ 1)
    (hs : A.valuation (s₀ - s₁) = 1) (h0 : A.valuation (1 + lam * s₀) < 1)
    (h1 : A.valuation (1 + lam * s₁) < 1) : False := by
  set v := A.valuation
  have hlam1 : v (lam * (s₀ - s₁)) < 1 := by
    have : lam * (s₀ - s₁) = (1 + lam * s₀) - (1 + lam * s₁) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h0 h1)
  have hlam : v lam < 1 := by rwa [map_mul, hs, mul_one] at hlam1
  have hls : v (lam * s₀) < 1 := by
    rw [map_mul]
    calc v lam * v s₀ ≤ v lam * 1 := by gcongr
      _ = v lam := mul_one _
      _ < 1 := hlam
  have : (1 : L) = (1 + lam * s₀) - lam * s₀ := by ring
  have h := lt_of_le_of_lt (Valuation.map_sub v (1 + lam * s₀) (lam * s₀)) (max_lt h0 hls)
  rw [← this, map_one] at h
  exact lt_irrefl _ h

theorem exists_scaling [IsAlgClosed L] (A : ValuationSubring L) {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (e : ι → ℕ) (he : ∀ i ∈ s, 0 < e i) (c : ι → L) (hc : ∀ i ∈ s, c i ≠ 0) :
    ∃ lam : L, (∀ i ∈ s, A.valuation (c i * lam ^ e i) ≤ 1) ∧
      ∃ i ∈ s, A.valuation (c i * lam ^ e i) = 1 := by
  classical
  have hμ : ∀ i, ∃ μ : L, i ∈ s → μ ^ e i = (c i)⁻¹ := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c i)⁻¹ (he i hi)
      exact ⟨μ, fun _ => hμ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose μ hμ using hμ
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image (fun i => A.valuation (μ i)) hs
  refine ⟨μ i₀, fun i hi => ?_, i₀, hi₀, ?_⟩
  · rw [map_mul, map_pow]
    calc A.valuation (c i) * A.valuation (μ i₀) ^ e i
        ≤ A.valuation (c i) * A.valuation (μ i) ^ e i :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le' (hmin i hi) _) _
      _ = 1 := by rw [← map_pow, hμ i hi, ← map_mul, mul_inv_cancel₀ (hc i hi), map_one]
  · rw [hμ i₀ hi₀, mul_inv_cancel₀ (hc i₀ hi₀), map_one]

end PJOnePole.IC
end

-- RationalFibre/IC/Curve.lean
section
open Polynomial

namespace PJOnePole.IC

variable {k : Type*} [Field k]

noncomputable def ray : Poly2 k →+* (Poly2 k)[X] :=
  MvPolynomial.eval₂Hom ((C : Poly2 k →+* (Poly2 k)[X]).comp MvPolynomial.C)
    (fun i => C (MvPolynomial.X i) * (1 + X))

lemma ray_eval_zero (P : Poly2 k) : (ray P).eval 0 = P := by
  have : (evalRingHom (0 : Poly2 k)).comp ray = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ray]
    · intro i; simp [ray]
  exact congrArg (fun φ : Poly2 k →+* Poly2 k => φ P) this

lemma ray_eval_neg_one (P : Poly2 k) :
    (ray P).eval (-1) = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
  have : (evalRingHom (-1 : Poly2 k)).comp ray =
      (MvPolynomial.C : k →+* Poly2 k).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ray]
    · intro i; simp [ray]
  exact congrArg (fun φ : Poly2 k →+* Poly2 k => φ P) this

variable {Ω : Type*} [Field Ω]

lemma ray_map_eval (ι : Poly2 k →+* Ω) (w : Ω) (P : Poly2 k) :
    ((ray P).map ι).eval w =
      MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C) (fun i => ι (MvPolynomial.X i) * (1 + w)) P := by
  have : (evalRingHom w).comp ((mapRingHom ι).comp ray) =
      MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C) (fun i => ι (MvPolynomial.X i) * (1 + w)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ray]
    · intro i; simp [ray]
  exact congrArg (fun φ : Poly2 k →+* Ω => φ P) this

lemma exists_ray_coeff_ne_zero {P : Poly2 k} (hP : ∀ c, P ≠ MvPolynomial.C c) :
    ∃ n, 1 ≤ n ∧ (ray P).coeff n ≠ 0 := by
  by_contra h
  push Not at h
  have hC : ray P = C ((ray P).coeff 0) := by
    refine Polynomial.ext fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [coeff_C, if_neg (Nat.pos_iff_ne_zero.mp hn)]; exact h n hn
  have h1 := ray_eval_neg_one P
  rw [hC, eval_C, coeff_zero_eq_eval_zero, ray_eval_zero] at h1
  exact hP _ h1

noncomputable def kToV (ι : Poly2 k →+* Ω) (𝒱 : ValuationSubring Ω)
    (hk : ∀ c : k, ι (MvPolynomial.C c) ∈ 𝒱) : k →+* 𝒱 :=
  (ι.comp MvPolynomial.C).codRestrict 𝒱 hk

@[simp] lemma kToV_coe (ι : Poly2 k →+* Ω) (𝒱 : ValuationSubring Ω)
    (hk : ∀ c : k, ι (MvPolynomial.C c) ∈ 𝒱) (c : k) :
    ((kToV ι 𝒱 hk c : 𝒱) : Ω) = ι (MvPolynomial.C c) := rfl

lemma exists_lift (𝒱 : ValuationSubring Ω) (p : Ω[X]) (hp : ∀ n, p.coeff n ∈ 𝒱) :
    ∃ q : 𝒱[X], q.map (algebraMap 𝒱 Ω) = p := by
  have : p ∈ Polynomial.lifts (algebraMap 𝒱 Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := this
  exact ⟨q, by simpa using hq⟩

theorem lemmaJ [IsAlgClosed Ω] [Infinite k] (ι : Poly2 k →+* Ω) (hι : Function.Injective ι)
    (𝒱 : ValuationSubring Ω) (hk : ∀ c : k, ι (MvPolynomial.C c) ∈ 𝒱)
    {F G : Poly2 k} (hF𝒱 : ι F ∈ 𝒱) (hG𝒱 : ι G ∈ 𝒱) (hFc : ∀ c, F ≠ MvPolynomial.C c)
    (i : Fin 2) (hx : ι (MvPolynomial.X i) ∉ 𝒱)
    (A : (k[X][X])[X]) (hAdeg : 1 ≤ A.natDegree)
    (hA : (A.map (bev MvPolynomial.C F G)).eval (MvPolynomial.X i) = 0) :
    ∃ l₁ l₂ : (IsLocalRing.ResidueField 𝒱)[X], (0 < l₁.natDegree ∨ 0 < l₂.natDegree) ∧
      l₁.eval 0 = IsLocalRing.residue 𝒱 ⟨ι F, hF𝒱⟩ ∧
      l₂.eval 0 = IsLocalRing.residue 𝒱 ⟨ι G, hG𝒱⟩ ∧
      bev ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp
        ((IsLocalRing.residue 𝒱).comp (kToV ι 𝒱 hk))) l₁ l₂ A.leadingCoeff = 0 := by
  classical
  set v := 𝒱.valuation
  set res := IsLocalRing.residue 𝒱
  set ρ := kToV ι 𝒱 hk
  let P : Fin 2 → Poly2 k := ![F, G]
  have hP𝒱 : ∀ j, ι (P j) ∈ 𝒱 := by intro j; fin_cases j <;> simpa [P]
  let c : Fin 2 → ℕ → Ω := fun j n => ι ((ray (P j)).coeff n)
  set N := max (ray F).natDegree (ray G).natDegree
  have hcN : ∀ j n, c j n ≠ 0 → n ≤ N := by
    intro j n hn
    have h1 : (ray (P j)).coeff n ≠ 0 := fun h => hn (by simp [c, h])
    have h2 := le_natDegree_of_ne_zero h1
    fin_cases j
    · exact le_trans h2 (le_max_left _ _)
    · exact le_trans h2 (le_max_right _ _)
  let s : Finset (Fin 2 × ℕ) :=
    (Finset.univ ×ˢ Finset.Icc 1 N).filter (fun p => c p.1 p.2 ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨n, hn1, hn⟩ := exists_ray_coeff_ne_zero hFc
    have hcn : c 0 n ≠ 0 := by
      simp only [c, P, Matrix.cons_val_zero]
      exact fun h => hn (hι (by rw [h, map_zero]))
    exact ⟨(0, n), by simp [s, hcn, hn1, hcN 0 n hcn]⟩
  obtain ⟨lam, hlam1, ⟨j₀, n₀⟩, hj₀s, hlam2⟩ := exists_scaling 𝒱 s hs (fun p => p.2)
    (fun p hp => by simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp; omega)
    (fun p => c p.1 p.2) (fun p hp => by simp only [s, Finset.mem_filter] at hp; exact hp.2)

  let Φ : Fin 2 → Ω[X] := fun j => ((ray (P j)).map ι).comp (C lam * X)
  have hΦcoeff : ∀ j n, (Φ j).coeff n = c j n * lam ^ n := by
    intro j n; simp [Φ, c, comp_C_mul_X_coeff]
  have hΦ𝒱 : ∀ j n, (Φ j).coeff n ∈ 𝒱 := by
    intro j n
    rw [hΦcoeff]
    by_cases h0 : c j n = 0
    · rw [h0, zero_mul]; exact 𝒱.zero_mem
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, mul_one, c]
      rw [coeff_zero_eq_eval_zero, ray_eval_zero]; exact hP𝒱 j
    · apply (𝒱.valuation_le_one_iff _).1
      exact hlam1 (j, n) (by simp [s, h0, Nat.one_le_iff_ne_zero.mpr hn.ne', hcN j n h0])
  choose Ψ hΨ using fun j => exists_lift 𝒱 (Φ j) (hΦ𝒱 j)
  let l : Fin 2 → (IsLocalRing.ResidueField 𝒱)[X] := fun j => (Ψ j).map res
  have hΨcoeff : ∀ j n, ((Ψ j).coeff n : Ω) = (Φ j).coeff n := by
    intro j n; rw [← hΨ j, coeff_map]; rfl
  have hl_eval : ∀ j (a : 𝒱), (l j).eval (res a) = res ((Ψ j).eval a) := by
    intro j a; simp only [l, eval_map, eval₂_at_apply]
  have hΨ_eval : ∀ j (a : 𝒱), (((Ψ j).eval a : 𝒱) : Ω) = (Φ j).eval (a : Ω) := by
    intro j a
    rw [← hΨ j, eval_map]
    exact (eval₂_at_apply (p := Ψ j) (algebraMap 𝒱 Ω) a).symm
  have hΦ0 : ∀ j, (Φ j).eval 0 = ι (P j) := by
    intro j
    rw [← coeff_zero_eq_eval_zero, hΦcoeff, pow_zero, mul_one]
    simp only [c]
    rw [coeff_zero_eq_eval_zero, ray_eval_zero]
  have hbase : ∀ j, (l j).eval 0 = res ⟨ι (P j), hP𝒱 j⟩ := by
    intro j
    have h1 := hl_eval j 0
    rw [map_zero] at h1
    rw [h1]
    have h2 : (Ψ j).eval 0 = ⟨ι (P j), hP𝒱 j⟩ := by
      apply Subtype.ext
      rw [hΨ_eval]
      exact hΦ0 j
    rw [h2]
  refine ⟨l 0, l 1, ?_, ?_, ?_, ?_⟩
  ·
    have hj₀ : n₀ ≠ 0 := by
      simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hj₀s; omega
    have hunit : IsUnit ((Ψ j₀).coeff n₀) := by
      rw [ValuationSubring.valuation_eq_one_iff]
      change v (((Ψ j₀).coeff n₀ : 𝒱) : Ω) = 1
      rw [hΨcoeff, hΦcoeff]; exact hlam2
    have hne : (l j₀).coeff n₀ ≠ 0 := by
      simp only [l, coeff_map]; exact (hunit.map res).ne_zero
    have hpos : 0 < (l j₀).natDegree :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hj₀) (le_natDegree_of_ne_zero hne)
    fin_cases j₀
    · exact Or.inl hpos
    · exact Or.inr hpos
  · exact hbase 0
  · exact hbase 1
  ·
    set Q := bev ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp (res.comp ρ)) (l 0) (l 1)
      A.leadingCoeff

    let bad : Set k := {s₀ | v (1 + lam * ι (MvPolynomial.C s₀)) < 1}
    have hbad : bad.Subsingleton := by
      intro s₀ h₀ s₁ h₁
      by_contra hne
      have hd : ι (MvPolynomial.C s₀) - ι (MvPolynomial.C s₁) = ι (MvPolynomial.C (s₀ - s₁)) := by
        simp [map_sub]
      have hsub0 : s₀ - s₁ ≠ 0 := sub_ne_zero.mpr hne
      have hv1 : v (ι (MvPolynomial.C (s₀ - s₁))) = 1 := by
        apply valuation_eq_one_of_mem_of_inv_mem
        · intro h0; apply hsub0; apply MvPolynomial.C_injective (Fin 2) k; apply hι; simpa using h0
        · exact hk _
        · have hinv : (ι (MvPolynomial.C (s₀ - s₁)))⁻¹ = ι (MvPolynomial.C (s₀ - s₁)⁻¹) := by
            symm
            apply eq_inv_of_mul_eq_one_left
            rw [← map_mul, ← map_mul, inv_mul_cancel₀ hsub0, map_one, map_one]
          rw [hinv]; exact hk _
      exact not_two_bad 𝒱 lam _ _ ((𝒱.valuation_le_one_iff _).2 (hk s₀)) (hd ▸ hv1) h₀ h₁

    have hroot : ∀ s₀ : k, s₀ ∉ bad → Q.IsRoot (res (ρ s₀)) := by
      intro s₀ hgood
      set σ : 𝒱 := ρ s₀
      set w : Ω := lam * ι (MvPolynomial.C s₀)
      set E := MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C)
        (fun i => ι (MvPolynomial.X i) * (1 + w))
      have hEP : ∀ j, E (P j) = (((Ψ j).eval σ : 𝒱) : Ω) := by
        intro j
        rw [hΨ_eval]
        simp only [Φ, eval_comp, eval_mul, eval_C, eval_X, kToV_coe, σ, ρ]
        exact (ray_map_eval ι w (P j)).symm

      have hEC : E.comp MvPolynomial.C = ι.comp MvPolynomial.C := by
        ext r; simp [E]
      set a₀ := A.leadingCoeff
      set y : 𝒱 := bev ρ ((Ψ 0).eval σ) ((Ψ 1).eval σ) a₀
      have hcoef : ∀ b : k[X][X], E (bev MvPolynomial.C F G b) =
          ((bev ρ ((Ψ 0).eval σ) ((Ψ 1).eval σ) b : 𝒱) : Ω) := by
        intro b
        rw [bev_map, hEC]
        have h2 := bev_map ρ (algebraMap 𝒱 Ω) ((Ψ 0).eval σ) ((Ψ 1).eval σ) b
        change _ = algebraMap 𝒱 Ω _
        rw [h2]
        have hF' := hEP 0; have hG' := hEP 1
        simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hF' hG'
        rw [hF', hG']
        rfl
      set p : Ω[X] := A.map ((E.comp (bev MvPolynomial.C F G)))
      have hpeval : p.eval (E (MvPolynomial.X i)) = 0 := by
        have := congrArg E hA
        rw [map_zero, ← eval₂_at_apply, eval₂_map] at this
        rw [eval_map]; exact this
      have hpc : ∀ n, v (p.coeff n) ≤ 1 := by
        intro n
        rw [coeff_map, RingHom.comp_apply, hcoef, 𝒱.valuation_le_one_iff]
        exact SetLike.coe_mem _
      have hz : 1 < v (E (MvPolynomial.X i)) := by
        have hEX : E (MvPolynomial.X i) = ι (MvPolynomial.X i) * (1 + w) := by simp [E]
        rw [hEX, map_mul]
        have hx1 : 1 < v (ι (MvPolynomial.X i)) := by
          rw [← not_le, 𝒱.valuation_le_one_iff]; exact hx
        have hw1 : 1 ≤ v (1 + w) := not_lt.mp hgood
        calc (1 : _) < v (ι (MvPolynomial.X i)) := hx1
          _ = v (ι (MvPolynomial.X i)) * 1 := (mul_one _).symm
          _ ≤ v (ι (MvPolynomial.X i)) * v (1 + w) := by gcongr
      have hlt := coeff_lt_one_of_root 𝒱 hAdeg (natDegree_map_le) hpc hz hpeval
      rw [coeff_map, RingHom.comp_apply, hcoef] at hlt
      have hy : res y = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
        exact hlt
      have hQ : Q.eval (res σ) = res y := by
        have h1 := bev_map ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp (res.comp ρ))
          (evalRingHom (res σ)) (l 0) (l 1) a₀
        have h2 := bev_map ρ res ((Ψ 0).eval σ) ((Ψ 1).eval σ) a₀
        have hc : (evalRingHom (res σ)).comp
            ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp (res.comp ρ)) = res.comp ρ := by
          ext r; simp
        rw [hc, coe_evalRingHom, hl_eval, hl_eval] at h1
        exact h1.trans h2.symm
      rw [IsRoot, hQ, hy]
    have hinf : Set.Infinite {x | Q.IsRoot x} := by
      have hgood : Set.Infinite badᶜ := (hbad.finite).infinite_compl
      refine Set.Infinite.mono ?_ (hgood.image ((res.comp ρ).injective.injOn))
      rintro _ ⟨s₀, hs₀, rfl⟩
      exact hroot s₀ hs₀
    exact eq_zero_of_infinite_isRoot Q hinf

end PJOnePole.IC
end

-- RationalFibre/IC/Theorem.lean
section
open Polynomial

namespace PJOnePole

open IC

variable {k : Type*} [Field k]

def NonPlane (V : ValuationSubring (FunField k)) : Prop :=
  ¬ ∀ P : Poly2 k, algebraMap (Poly2 k) (FunField k) P ∈ V

def InputIC (F G : Poly2 k) : Prop :=
  ∀ V : ValuationSubring (FunField k),
    (∀ z ∈ baseField F, z ∈ V) → algebraMap (Poly2 k) (FunField k) G ∈ V → NonPlane V →
    ∃ p : k[X][X], p.Monic ∧
      V.valuation (bev (algebraMap k (FunField k)) (algebraMap (Poly2 k) (FunField k) F)
        (algebraMap (Poly2 k) (FunField k) G) p) < 1

namespace IC

theorem exists_relation {F G : Poly2 k} (hind : AlgebraicIndependent k ![F, G]) (i : Fin 2) :
    ∃ A : (k[X][X])[X], A ≠ 0 ∧ 1 ≤ A.natDegree ∧
      (A.map (bev MvPolynomial.C F G)).eval (MvPolynomial.X i) = 0 := by
  have hb : IsTranscendenceBasis k ![F, G] := by
    apply hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  haveI := hb.isAlgebraic
  set S := Algebra.adjoin k (Set.range ![F, G])
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := S) (MvPolynomial.X i : Poly2 k)

  have hsurj : ∀ y ∈ S, ∃ b : k[X][X], bev MvPolynomial.C F G b = y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      fin_cases j
      · exact ⟨C X, by simp [bev_apply]⟩
      · exact ⟨X, by simp [bev_apply]⟩
    | algebraMap r => exact ⟨C (C r), by rw [bev_C_C]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, map_mul _ _ _⟩
  set q : (Poly2 k)[X] := p.map (algebraMap S (Poly2 k))
  have hqlift : q ∈ Polynomial.lifts (bev MvPolynomial.C F G) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨b, hb⟩ := hsurj _ (p.coeff n).2
    exact ⟨b, by rw [hb, coeff_map]; rfl⟩
  obtain ⟨A, hA, hAdeg⟩ := exists_natDegree_eq_of_mem_lifts hqlift
  have hinj : Function.Injective (algebraMap S (Poly2 k)) := Subtype.val_injective
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp0
  have hqe : q.eval (MvPolynomial.X i) = 0 := by rw [eval_map, ← aeval_def]; exact hp
  have hqdeg : 1 ≤ q.natDegree := by
    by_contra h
    have h0 : q.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h0, eval_C] at hqe
    apply hq0
    rw [eq_C_of_natDegree_eq_zero h0, hqe, C_0]
  refine ⟨A, ?_, by rw [hAdeg]; exact hqdeg, by rw [hA]; exact hqe⟩
  rintro rfl
  rw [Polynomial.map_zero] at hA
  exact hq0 hA.symm

end IC

lemma algebraMap_C_eq (c : k) :
    algebraMap (Poly2 k) (FunField k) (MvPolynomial.C c) = algebraMap k (FunField k) c := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem inputIC_of_algebraicIndependent [IsAlgClosed k] {F G : Poly2 k}
    (hind : AlgebraicIndependent k ![F, G]) : InputIC F G := by
  classical
  intro V hKV hGV hNP
  set L := FunField k
  set Ω := AlgebraicClosure L
  set f : L →+* Ω := algebraMap L Ω
  set ι : Poly2 k →+* Ω := f.comp (algebraMap (Poly2 k) L)
  have hι : Function.Injective ι :=
    f.injective.comp (IsFractionRing.injective (Poly2 k) L)
  obtain ⟨𝒱, h𝒱⟩ := exists_comap_eq f V
  have hFL : algebraMap (Poly2 k) L F ∈ baseField F :=
    IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have hkL : ∀ c : k, algebraMap k L c ∈ baseField F := fun c => (baseField F).algebraMap_mem c
  have hk : ∀ c : k, ι (MvPolynomial.C c) ∈ 𝒱 := by
    intro c
    change f (algebraMap (Poly2 k) L (MvPolynomial.C c)) ∈ 𝒱
    rw [h𝒱, algebraMap_C_eq]; exact hKV _ (hkL c)
  have hF𝒱 : ι F ∈ 𝒱 := (h𝒱 _).2 (hKV _ hFL)
  have hG𝒱 : ι G ∈ 𝒱 := (h𝒱 _).2 hGV
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  have hFc : ∀ c, F ≠ MvPolynomial.C c := by
    intro c hc
    apply hFtr
    rw [hc, ← MvPolynomial.algebraMap_eq]
    exact isAlgebraic_algebraMap c

  obtain ⟨i, hi⟩ : ∃ i : Fin 2, algebraMap (Poly2 k) L (MvPolynomial.X i) ∉ V := by
    by_contra h
    push Not at h
    apply hNP
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [algebraMap_C_eq]; exact hKV _ (hkL c)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul]; exact mul_mem hp (h j)
  have hx : ι (MvPolynomial.X i) ∉ 𝒱 := fun h => hi ((h𝒱 _).1 h)
  obtain ⟨A, hA0, hAdeg, hA⟩ := exists_relation hind i
  obtain ⟨l₁, l₂, hnc, hl₁, hl₂, hQ⟩ := lemmaJ ι hι 𝒱 hk hF𝒱 hG𝒱 hFc i hx A hAdeg hA
  set res := IsLocalRing.residue 𝒱
  set ρ := kToV ι 𝒱 hk
  letI : Algebra k (IsLocalRing.ResidueField 𝒱) := (res.comp ρ).toAlgebra
  have halg : algebraMap k (IsLocalRing.ResidueField 𝒱) = res.comp ρ := rfl
  have hcomp : (algebraMap 𝒱 Ω).comp ρ = f.comp (algebraMap k L) := by
    refine RingHom.ext fun c => ?_
    change f (algebraMap (Poly2 k) L (MvPolynomial.C c)) = f (algebraMap k L c)
    rw [algebraMap_C_eq]

  have hmax : ∀ (y : 𝒱) (z : L), (y : Ω) = f z → res y = 0 → V.valuation z < 1 := by
    intro y z hyz hy
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at hy
    rw [← lt_one_comap_iff f h𝒱, ← hyz]; exact hy
  have hmemK : ∀ q : k[X], Polynomial.aeval (algebraMap (Poly2 k) L F) q ∈ baseField F := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (Polynomial.aeval_mem_adjoin_singleton k _)

  have htr : Transcendental k (l₁.eval 0) := by
    rw [hl₁]
    rintro ⟨q, hq0, hq⟩
    rw [aeval_def, halg, ← hom_eval₂] at hq
    set z : L := Polynomial.aeval (algebraMap (Poly2 k) L F) q
    have hz := hmax _ z (by
      change algebraMap 𝒱 Ω _ = _
      rw [hom_eval₂, hcomp]
      simp only [z, aeval_def]
      rw [hom_eval₂]
      rfl) hq
    rcases (valuation_lt_one_iff' V z).1 hz with h0 | h0
    · apply hFtr
      refine ⟨q, hq0, ?_⟩
      apply IsFractionRing.injective (Poly2 k) L
      rw [map_zero, ← h0]
      simp only [z]
      rw [Polynomial.aeval_algebraMap_apply]
    · exact h0 (hKV _ (inv_mem (hmemK q)))
  have hQ' : bev ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp
      (algebraMap k (IsLocalRing.ResidueField 𝒱))) l₁ l₂ A.leadingCoeff = 0 := hQ
  obtain ⟨p, hpm, hp⟩ := lemmaP (leadingCoeff_ne_zero.mpr hA0) hnc hQ' htr
  refine ⟨p, hpm, ?_⟩
  rw [hl₁, hl₂, halg, ← bev_map] at hp
  refine hmax _ _ ?_ hp
  change algebraMap 𝒱 Ω _ = _
  rw [bev_map, bev_map, hcomp]
  rfl

theorem inputIC_of_isKeller [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G) :
    InputIC F G :=
  inputIC_of_algebraicIndependent (algebraicIndependent_of_isKeller hK)

end PJOnePole
end
