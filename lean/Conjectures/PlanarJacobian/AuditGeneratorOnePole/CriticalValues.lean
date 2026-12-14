import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Conjectures.PlanarJacobian.AuditGeneratorOnePole.IntegralCurve

/-
Copyright 2026 Daniil Kiselev. Licensed under Apache-2.0.
Adapted from Plane Keller maps whose first coordinate is a field generator,
https://doi.org/10.5281/zenodo.24946576, revision 06d7838.
Modified for the 4.36 toolchain. Selected and regrouped auxiliary results, expanded
local symbols and adjusted proofs. Original files are identified below.
-/

-- RationalFibre/OnePole/CritValue.lean
section
open Polynomial PJOnePole.IC

namespace PJOnePole

variable {k : Type*} [Field k]

noncomputable def Fk (F : Poly2 k) : baseField F :=
  ⟨(algebraMap (Poly2 k) (FunField k)) F, IntermediateField.mem_adjoin_simple_self k ((algebraMap (Poly2 k) (FunField k)) F)⟩

noncomputable def liftP (F : Poly2 k) (g : (baseField F)[X]) (p : k[X][X]) : (baseField F)[X] :=
  bev (algebraMap k (baseField F)[X]) (Polynomial.C (Fk F)) g p

lemma aeval_liftP {F : Poly2 k} (g : (baseField F)[X]) (p : k[X][X]) {Ω : Type*} [CommRing Ω]
    [Algebra (baseField F) Ω] (z : Ω) :
    aeval z (liftP F g p) = bev ((algebraMap (baseField F) Ω).comp (algebraMap k (baseField F)))
      (algebraMap (baseField F) Ω (Fk F)) (aeval z g) p := by
  have h1 : (aeval z : (baseField F)[X] →ₐ[baseField F] Ω).toRingHom.comp
      (algebraMap k (baseField F)[X]) = (algebraMap (baseField F) Ω).comp (algebraMap k (baseField F)) := by
    ext c
    change aeval z (Polynomial.C (algebraMap k (baseField F) c)) = algebraMap (baseField F) Ω (algebraMap k (baseField F) c)
    exact aeval_C _ _
  have h2 := bev_map (algebraMap k (baseField F)[X])
    (aeval z : (baseField F)[X] →ₐ[baseField F] Ω).toRingHom (Polynomial.C (Fk F)) g p
  rw [h1] at h2
  rw [liftP]
  refine h2.trans ?_
  congr 2
  all_goals first | rfl | exact aeval_C _ _

variable [IsAlgClosed k] [CharZero k]

theorem crit_value_root {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htop : IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, t} = ⊤) {g : (baseField F)[X]} (hg : aeval t g = (algebraMap (Poly2 k) (FunField k)) G)
    {Ω : Type*} [Field Ω] [Algebra (baseField F) Ω] {θ : Ω} (hθa : IsAlgebraic (baseField F) θ)
    (hθ : aeval θ (derivative g) = 0) :
    ∃ p : k[X][X], p.Monic ∧ aeval θ (liftP F g p) = 0 := by
  classical
  have hind := algebraicIndependent_of_isKeller hK
  have hGtr : Transcendental (baseField F) ((algebraMap (Poly2 k) (FunField k)) G) :=
    transcendental_baseField_of_algebraicIndependent hind
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  have htop' := adjoin_generator_eq_top htop
  have htr : Transcendental (baseField F) t := transcendental_generator htop' hGtr
  have ht0 : t ≠ 0 := by rintro rfl; exact htr isAlgebraic_zero
  have hg' : (algebraMap (Poly2 k) (FunField k)) G = aeval t g := hg.symm
  have hgdeg : 1 ≤ g.natDegree := by
    by_contra hlt
    have h0 : g.natDegree = 0 := by omega
    have e := hg'
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at e
    rw [e] at hGtr
    exact hGtr (isAlgebraic_algebraMap _)
  obtain ⟨a, N, hN, htN⟩ := AS_generator ht0 hg' hgdeg
  have hNι := aeval_ne_zero_of_transcendental hFtr hN
  set h := (algebraMap (Poly2 k) (FunField k)) (jac F a) / (algebraMap (Poly2 k) (FunField k)) (aeval F N) with hdef
  have hh : h * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F a) := div_mul_cancel₀ _ hNι
  have hJ := jac_eq_derivative_mul hFtr hN htN hh hg'
  have hinj : Function.Injective (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) :=
    (transcendental_iff_injective).1 htr

  set μ := minpoly (baseField F) θ with hμ
  have hμirr : Irreducible μ := minpoly.irreducible hθa.isIntegral
  have hμdvd : μ ∣ derivative g := minpoly.dvd _ _ hθ

  let A : Subring (FunField k) := (Algebra.adjoin (baseField F) {t}).toSubring
  have hA : ∀ q : (baseField F)[X], aeval t q ∈ A := fun q => by
    show aeval t q ∈ Algebra.adjoin (baseField F) {t}
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨q, rfl⟩
  let I : Ideal A := Ideal.span {⟨aeval t μ, hA μ⟩}
  have hI : I ≠ ⊤ := by
    intro htopI
    rw [Ideal.span_singleton_eq_top] at htopI
    obtain ⟨⟨w, hw⟩, hwu⟩ := isUnit_iff_exists_inv.1 htopI
    have hw' : w ∈ Algebra.adjoin (baseField F) {t} := hw
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw'
    obtain ⟨q, hq⟩ := hw'
    have h1 : (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) (μ * q) = 1 := by
      have hq' : (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) q = w := hq
      rw [map_mul, hq']
      exact congrArg Subtype.val hwu
    exact hμirr.not_isUnit (IsUnit.of_mul_eq_one _ (hinj (h1.trans (map_one _).symm)))
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hVt : ∀ q : (baseField F)[X], aeval t q ∈ V := fun q => hAV (hA q)
  have hKV : ∀ z ∈ baseField F, z ∈ V := fun z hz => by
    have := hVt (Polynomial.C ⟨z, hz⟩); rwa [aeval_C] at this
  have hGV : (algebraMap (Poly2 k) (FunField k)) G ∈ V := hg ▸ hVt g
  have hμV : V.valuation (aeval t μ) < 1 := by
    have h' : aeval t μ ∈ V.nonunits := hIV ⟨⟨aeval t μ, hA μ⟩, Ideal.subset_span rfl, rfl⟩
    rwa [ValuationSubring.mem_nonunits_iff] at h'

  have hNK : (algebraMap (Poly2 k) (FunField k)) (aeval F N) ∈ baseField F := by
    have e : (algebraMap (Poly2 k) (FunField k)) (aeval F N) = algebraMap (baseField F) (FunField k) (aeval (Fk F) N) := by
      rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply]; rfl
    rw [e]; exact SetLike.coe_mem _
  have hNP : NonPlane V := by
    intro hall
    obtain ⟨w, hw⟩ := hμdvd
    obtain ⟨j, hj0, hj⟩ := (isKeller_iff F G).1 hK
    have hNinv : ((algebraMap (Poly2 k) (FunField k)) (aeval F N))⁻¹ ∈ V := hKV _ (inv_mem hNK)
    have e : (algebraMap (Poly2 k) (FunField k)) (jac F G) = aeval t μ * (aeval t w * ((algebraMap (Poly2 k) (FunField k)) (jac F a) * ((algebraMap (Poly2 k) (FunField k)) (aeval F N))⁻¹)) := by
      rw [hJ, hdef, hw, map_mul, div_eq_mul_inv]; ring
    have hlt : V.valuation ((algebraMap (Poly2 k) (FunField k)) (jac F G)) < 1 := by
      rw [e, Valuation.map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) hμV
      rw [V.valuation_le_one_iff]
      exact mul_mem (hVt w) (mul_mem (hall _) hNinv)
    have hc : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C j) = algebraMap k (FunField k) j := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [hj, hc] at hlt
    have hk : ∀ c : k, algebraMap k (FunField k) c ∈ V := fun c =>
      hKV _ (IntermediateField.algebraMap_mem _ c)
    have h1 := valuation_eq_one_of_mul_eq_one V ((V.valuation_le_one_iff _).2 (hk j))
      ((V.valuation_le_one_iff _).2 (hk j⁻¹)) (by rw [← map_mul, mul_inv_cancel₀ hj0, map_one])
    rw [h1] at hlt
    exact lt_irrefl _ hlt

  obtain ⟨p, hpm, hpv⟩ := inputIC_of_isKeller hK V hKV hGV hNP
  refine ⟨p, hpm, ?_⟩
  by_contra hne
  have hndvd : ¬ μ ∣ liftP F g p := by
    rintro ⟨q, hq⟩
    apply hne
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  obtain ⟨u, w, huw⟩ := (hμirr.coprime_iff_not_dvd).2 hndvd
  have hb : aeval t (liftP F g p) = bev (algebraMap k (FunField k)) ((algebraMap (Poly2 k) (FunField k)) F) ((algebraMap (Poly2 k) (FunField k)) G) p := by
    rw [aeval_liftP, ← IsScalarTower.algebraMap_eq, hg]; rfl
  have e : aeval t u * aeval t μ + aeval t w * aeval t (liftP F g p) = 1 := by
    have := congrArg (aeval t) huw
    simpa only [map_add, map_mul, map_one] using this
  have h1 : V.valuation (aeval t u * aeval t μ + aeval t w * aeval t (liftP F g p)) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hVt u))) hμV
    · rw [Valuation.map_mul, hb]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hVt w))) hpv
  rw [e, map_one] at h1
  exact lt_irrefl _ h1

theorem crit_value_mem {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htop : IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, t} = ⊤) {g : (baseField F)[X]} (hg : aeval t g = (algebraMap (Poly2 k) (FunField k)) G)
    {Ω : Type*} [Field Ω] [Algebra (baseField F) Ω] (𝒪 : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap (baseField F) Ω (algebraMap k (baseField F) c) ∈ 𝒪)
    (hF𝒪 : algebraMap (baseField F) Ω (Fk F) ∈ 𝒪) {θ : Ω} (hθa : IsAlgebraic (baseField F) θ)
    (hθ : aeval θ (derivative g) = 0) : aeval θ g ∈ 𝒪 := by
  classical
  obtain ⟨p, hpm, hroot⟩ := crit_value_root hK htop hg hθa hθ
  rw [aeval_liftP] at hroot
  set φ := (algebraMap (baseField F) Ω).comp (algebraMap k (baseField F)) with hφ
  set a := algebraMap (baseField F) Ω (Fk F)
  set z := aeval θ g
  set q : Ω[X] := p.map (eval₂RingHom φ a) with hq
  have hqroot : q.eval z = 0 := by rw [hq, eval_map, ← bev_apply]; exact hroot
  have hmem : ∀ r : k[X], eval₂ φ a r ∈ 𝒪 := fun r => by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hk _) (pow_mem hF𝒪 _)
  have hcoef : ∀ j, 𝒪.valuation (q.coeff j) ≤ 1 := fun j => by
    rw [hq, coeff_map, 𝒪.valuation_le_one_iff]; exact hmem _
  by_contra hz
  have hv : 1 < 𝒪.valuation z := by rw [← not_le, 𝒪.valuation_le_one_iff]; exact hz
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [eq_one_of_monic_natDegree_zero hpm h0, map_one] at hroot
    exact one_ne_zero hroot
  have hqdeg : q.natDegree ≤ p.natDegree := natDegree_map_le
  have hlt := coeff_lt_one_of_root 𝒪 (p := q) (n := p.natDegree) hpos hqdeg hcoef hv hqroot
  rw [hq, coeff_map, hpm.coeff_natDegree, map_one, map_one] at hlt
  exact lt_irrefl _ hlt

end PJOnePole
end

-- RationalFibre/OnePole/Residue.lean
section
open Polynomial IsLocalRing

namespace PJOnePole.OnePole

section Generic

variable {L : Type*} [Field L]

theorem exists_map_eq (A : ValuationSubring L) {p : L[X]} (hp : ∀ i, p.coeff i ∈ A) :
    ∃ p₀ : A[X], p₀.map (algebraMap A L) = p := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact fun n => ⟨⟨_, hp n⟩, rfl⟩

theorem coeff_comp_mem (A : ValuationSubring L) {p q : L[X]} (hp : ∀ i, p.coeff i ∈ A)
    (hq : ∀ i, q.coeff i ∈ A) (i : ℕ) : (p.comp q).coeff i ∈ A := by
  obtain ⟨p₀, rfl⟩ := exists_map_eq A hp
  obtain ⟨q₀, rfl⟩ := exists_map_eq A hq
  rw [← Polynomial.map_comp, coeff_map]
  exact Subtype.prop _

theorem mem_of_monic_root (A : ValuationSubring L) {q : A[X]} (hq : q.Monic) (hdeg : 1 ≤ q.natDegree)
    {z : L} (hz : (q.map (algebraMap A L)).eval z = 0) : z ∈ A := by
  by_contra hzA
  have hv : 1 < A.valuation z := by
    rw [← not_le, A.valuation_le_one_iff]; exact hzA
  have hnd : (q.map (algebraMap A L)).natDegree = q.natDegree := hq.natDegree_map _
  have h := IC.coeff_lt_one_of_root A (n := q.natDegree) hdeg hnd.le
    (fun j => by rw [coeff_map]; exact (A.valuation_le_one_iff _).2 (q.coeff j).2) hv hz
  rw [coeff_map, hq.coeff_natDegree, map_one, map_one] at h
  exact lt_irrefl _ h

theorem charZero_residueField {k : Type*} [Field k] [CharZero k] (A : ValuationSubring L) (f : k →+* L)
    (hf : ∀ a, f a ∈ A) : CharZero (ResidueField A) := by
  refine charZero_of_inj_zero fun n hn => by_contra fun hn0 => ?_
  have hk : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hL : ((n : A) : L) = f n := by simp
  have hu : IsUnit (n : A) := by
    rw [A.valuation_eq_one_iff]
    refine IC.valuation_eq_one_of_mem_of_inv_mem A ?_ (Subtype.prop _) ?_
    · rw [hL]; exact (map_ne_zero f).2 hk
    · rw [hL, ← map_inv₀]; exact hf _
  exact (residue_ne_zero_iff_isUnit _).2 hu (by rw [map_natCast]; exact hn)

end Generic

variable {Ω : Type*} [Field Ω]

theorem isAlgClosed_residueField [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) :
    IsAlgClosed (ResidueField 𝒪) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  have hlift : p ∈ lifts (residue 𝒪) := by
    rw [lifts_iff_coeff_lifts]; intro n; exact residue_surjective _
  obtain ⟨q, hqp, hqdeg, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift hp
  have hdeg : 1 ≤ q.natDegree := by
    rw [hqdeg]
    refine Nat.one_le_iff_ne_zero.2 fun h => hirr.not_isUnit ?_
    rw [Polynomial.eq_one_of_monic_natDegree_zero hp h]
    exact isUnit_one
  have hdeg' : (q.map (algebraMap 𝒪 Ω)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hqm.map _).ne_zero, hqm.natDegree_map]
    exact_mod_cast (by omega : q.natDegree ≠ 0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg'
  have hz𝒪 : z ∈ 𝒪 := mem_of_monic_root 𝒪 hqm hdeg hz.eq_zero
  refine ⟨residue 𝒪 ⟨z, hz𝒪⟩, ?_⟩
  have h0 : q.eval (⟨z, hz𝒪⟩ : 𝒪) = 0 := by
    apply Subtype.val_injective
    have := hz.eq_zero
    rw [show z = algebraMap 𝒪 Ω ⟨z, hz𝒪⟩ from rfl, eval_map_apply] at this
    exact this
  rw [← hqp, eval_map_apply, h0, map_zero]

theorem exists_root_derivative_not_root {κ : Type*} [Field κ] [IsAlgClosed κ] [CharZero κ]
    {f : κ[X]} (hf : f ≠ 0) {α β : κ} (hαβ : α ≠ β) (hα : f.IsRoot α) (hβ : f.IsRoot β) :
    ∃ γ, f.derivative.IsRoot γ ∧ ¬ f.IsRoot γ := by
  classical
  by_contra H
  push Not at H
  have hle : f.derivative.roots ≤ f.roots - f.roots.dedup := by
    rw [Multiset.le_iff_count]
    intro γ
    rw [Multiset.count_sub, count_roots, count_roots]
    by_cases hγ : f.derivative.IsRoot γ
    · have hfγ := H γ hγ
      rw [derivative_rootMultiplicity_of_root hfγ, Multiset.count_eq_one_of_mem (Multiset.nodup_dedup _)
        (Multiset.mem_dedup.2 ((mem_roots hf).2 hfγ))]
    · rw [rootMultiplicity_eq_zero hγ]
      exact Nat.zero_le _
  have hcard2 : 2 ≤ Multiset.card f.roots.dedup := by
    have hsub : ({α, β} : Finset κ) ⊆ f.roots.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Multiset.mem_toFinset, mem_roots hf]
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hαβ, Multiset.card_toFinset] at this
    exact this
  have hdl : f.roots.dedup ≤ f.roots := Multiset.dedup_le _
  have hc := Multiset.card_le_card hle
  rw [Multiset.card_sub hdl, IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_derivative] at hc
  have hn : 2 ≤ f.natDegree := by
    calc 2 ≤ Multiset.card f.roots.dedup := hcard2
      _ ≤ Multiset.card f.roots := Multiset.card_le_card hdl
      _ = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  omega

theorem exists_root_lift [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) (P : 𝒪[X])
    (hP : P.map (residue 𝒪) ≠ 0) {γ : ResidueField 𝒪} (hγ : (P.map (residue 𝒪)).IsRoot γ) :
    ∃ σ : 𝒪, (P.map (algebraMap 𝒪 Ω)).IsRoot σ ∧ residue 𝒪 σ = γ := by
  classical
  obtain ⟨c, rfl⟩ := residue_surjective γ
  by_contra H
  push Not at H

  have hroots : ∀ δ ∈ (P.map (algebraMap 𝒪 Ω)).roots, δ - (c : Ω) ≠ 0 ∧ (δ - (c : Ω))⁻¹ ∈ 𝒪 := by
    intro δ hδ
    by_contra hbad
    have hlt : 𝒪.valuation (δ - c) < 1 := by
      rw [IC.valuation_lt_one_iff']
      by_cases h0 : δ - (c : Ω) = 0
      · exact Or.inl h0
      · exact Or.inr fun h => hbad ⟨h0, h⟩
    have hδc : δ - (c : Ω) ∈ 𝒪 := (𝒪.valuation_le_one_iff _).1 hlt.le
    have hδ𝒪 : δ ∈ 𝒪 := by simpa using add_mem hδc c.2
    apply H ⟨δ, hδ𝒪⟩ (isRoot_of_mem_roots hδ)
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff]
    exact hlt
  set Q := P.map (algebraMap 𝒪 Ω) with hQ
  have hsplit : C Q.leadingCoeff * (Q.roots.map fun a => X - C a).prod = Q :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hfac : ∀ δ ∈ Q.roots,
      X - C δ = C ((c : Ω) - δ) * (1 - C (δ - (c : Ω))⁻¹ * (X - C (c : Ω))) := by
    intro δ hδ
    have h0 := (hroots δ hδ).1
    have h : ((c : Ω) - δ) * (δ - c)⁻¹ = -1 := by rw [← neg_sub, neg_mul, mul_inv_cancel₀ h0]
    have e : C ((c : Ω) - δ) * (1 - C (δ - (c : Ω))⁻¹ * (X - C (c : Ω))) =
        C ((c : Ω) - δ) - C (((c : Ω) - δ) * (δ - c)⁻¹) * (X - C (c : Ω)) := by
      rw [C_mul]; ring
    rw [e, h]
    simp only [map_neg, map_one, map_sub]
    ring
  set R := (Q.roots.map fun a => (1 - C (a - (c : Ω))⁻¹ * (X - C (c : Ω)))).prod with hR
  set κ0 := Q.leadingCoeff * (Q.roots.map fun a => (c : Ω) - a).prod with hκ0
  have hQR : Q = C κ0 * R := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.map_congr rfl hfac, Multiset.prod_map_mul, hκ0, hR, C_mul, map_multiset_prod,
      Multiset.map_map, mul_assoc]
    rfl
  have hRl : R ∈ lifts (algebraMap 𝒪 Ω) := by
    apply Subsemiring.multiset_prod_mem
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [mem_lifts]
    refine ⟨1 - C ⟨_, (hroots a ha).2⟩ * (X - C c), ?_⟩
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, map_C, map_X]
    rfl
  have hR1 : R.eval (c : Ω) = 1 := by
    rw [hR, eval_multiset_prod]
    apply Multiset.prod_eq_one
    intro x hx
    rw [Multiset.map_map, Multiset.mem_map] at hx
    obtain ⟨a, -, rfl⟩ := hx
    simp
  have hQc : Q.eval (c : Ω) = κ0 := by
    rw [hQR, eval_mul, eval_C, hR1, mul_one]
  have hPc : Q.eval (c : Ω) = ((P.eval c : 𝒪) : Ω) := by
    rw [hQ, show (c : Ω) = algebraMap 𝒪 Ω c from rfl, eval_map_apply]
    rfl
  have hvc : 𝒪.valuation κ0 < 1 := by
    have := hγ.eq_zero
    rw [eval_map_apply, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff] at this
    rw [← hQc, hPc]
    exact this
  apply hP
  ext n
  rw [coeff_map, coeff_zero, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff]
  have hn : ((P.coeff n : 𝒪) : Ω) = Q.coeff n := by rw [hQ, coeff_map]; rfl
  rw [hn, hQR, coeff_C_mul, map_mul]
  obtain ⟨r, hr⟩ := (lifts_iff_coeff_lifts R).1 hRl n
  have hr1 : 𝒪.valuation (R.coeff n) ≤ 1 := by
    rw [← hr]; exact (𝒪.valuation_le_one_iff _).2 r.2
  calc 𝒪.valuation κ0 * 𝒪.valuation (R.coeff n) ≤ 𝒪.valuation κ0 * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact hvc

theorem exists_crit_unit [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) [CharZero (ResidueField 𝒪)]
    {P : Ω[X]} (hP : ∀ i, P.coeff i ∈ 𝒪) (hu : ∃ i, 𝒪.valuation (P.coeff i) = 1)
    (h0 : 𝒪.valuation (P.eval 0) < 1) {s₁ : Ω} (hs₁ : 𝒪.valuation s₁ = 1)
    (h1 : 𝒪.valuation (P.eval s₁) < 1) :
    ∃ σ ∈ 𝒪, P.derivative.eval σ = 0 ∧ 𝒪.valuation (P.eval σ) = 1 := by
  haveI := isAlgClosed_residueField 𝒪
  obtain ⟨P₀, rfl⟩ := exists_map_eq 𝒪 hP
  have hev : ∀ x : 𝒪, (P₀.map (algebraMap 𝒪 Ω)).eval (x : Ω) = ((P₀.eval x : 𝒪) : Ω) := by
    intro x
    rw [show (x : Ω) = algebraMap 𝒪 Ω x from rfl, eval_map_apply]
    rfl
  have hres : ∀ x : 𝒪, (P₀.map (residue 𝒪)).eval (residue 𝒪 x) = residue 𝒪 (P₀.eval x) :=
    fun x => eval_map_apply _ x

  have hne : P₀.map (residue 𝒪) ≠ 0 := by
    obtain ⟨i, hi⟩ := hu
    rw [coeff_map] at hi
    have hunit : IsUnit (P₀.coeff i) := (𝒪.valuation_eq_one_iff _).2 hi
    intro h
    have := congrArg (fun p => p.coeff i) h
    simp only [coeff_map, coeff_zero] at this
    exact (residue_ne_zero_iff_isUnit _).2 hunit this

  have hs𝒪 : s₁ ∈ 𝒪 := (𝒪.valuation_le_one_iff _).1 hs₁.le
  set s : 𝒪 := ⟨s₁, hs𝒪⟩
  have hsu : residue 𝒪 s ≠ 0 :=
    (residue_ne_zero_iff_isUnit _).2 ((𝒪.valuation_eq_one_iff _).2 hs₁)
  have hroot0 : (P₀.map (residue 𝒪)).IsRoot (residue 𝒪 0) := by
    rw [IsRoot.def, hres, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff, ← hev]
    exact h0
  have hroot1 : (P₀.map (residue 𝒪)).IsRoot (residue 𝒪 s) := by
    rw [IsRoot.def, hres, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff, ← hev]
    exact h1
  have hneq : residue 𝒪 0 ≠ residue 𝒪 s := by rw [map_zero]; exact hsu.symm
  obtain ⟨γ, hγ', hγ⟩ := exists_root_derivative_not_root hne hneq hroot0 hroot1
  rw [derivative_map] at hγ'

  have hne' : (derivative P₀).map (residue 𝒪) ≠ 0 := by
    intro h
    rw [← derivative_map] at h
    have hC := eq_C_of_derivative_eq_zero h
    have hc0 : (P₀.map (residue 𝒪)).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]
      have := hroot0.eq_zero
      rwa [map_zero] at this
    rw [hc0, map_zero] at hC
    exact hne hC
  obtain ⟨σ, hσ, hσγ⟩ := exists_root_lift 𝒪 (derivative P₀) hne' hγ'
  refine ⟨σ, σ.2, ?_, ?_⟩
  · rw [derivative_map]; exact hσ.eq_zero
  · rw [hev, ← 𝒪.valuation_eq_one_iff, ← residue_ne_zero_iff_isUnit, ← hres, hσγ]
    exact hγ

end PJOnePole.OnePole
end

-- RationalFibre/OnePole/TwoDisc.lean
section
open Polynomial IsLocalRing

namespace PJOnePole.OnePole

variable {K' Ω : Type*} [Field K'] [Field Ω] [Algebra K' Ω]

def GoodCoord (O : ValuationSubring K') (g : K'[X]) (a lam : K') : Prop :=
  (∀ i, (g.comp (C a + C lam * X)).coeff i ∈ O) ∧
    ∃ i, 1 ≤ i ∧ O.valuation ((g.comp (C a + C lam * X)).coeff i) = 1

theorem not_goodCoord_of_integral (O : ValuationSubring K') {g : K'[X]} {a μ lam : K'} (hμ : μ ≠ 0)
    (hP : ∀ i, (g.comp (C a + C μ * X)).coeff i ∈ O) (hr : O.valuation (lam / μ) < 1)
    (h : GoodCoord O g a lam) : False := by
  obtain ⟨-, i, hi, hv⟩ := h
  have hμl : μ * (lam / μ) = lam := by field_simp
  have hcomp : g.comp (C a + C lam * X) = (g.comp (C a + C μ * X)).comp (C (lam / μ) * X) := by
    rw [comp_assoc]
    congr 1
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, hμl]
  rw [hcomp, comp_C_mul_X_coeff, map_mul, map_pow] at hv
  have h1 : O.valuation ((g.comp (C a + C μ * X)).coeff i) ≤ 1 := (O.valuation_le_one_iff _).2 (hP i)
  have h2 : O.valuation (lam / μ) ^ i < 1 := pow_lt_one₀ zero_le' hr (by omega)
  have h3 : O.valuation ((g.comp (C a + C μ * X)).coeff i) * O.valuation (lam / μ) ^ i < 1 :=
    calc _ ≤ 1 * O.valuation (lam / μ) ^ i := by gcongr
      _ < 1 := by rw [one_mul]; exact h2
  rw [hv] at h3
  exact lt_irrefl _ h3

theorem false_of_not_integral [IsAlgClosed Ω] (O : ValuationSubring K') (𝒪 : ValuationSubring Ω)
    [CharZero (ResidueField 𝒪)] (h𝒪 : ∀ z, algebraMap K' Ω z ∈ 𝒪 ↔ z ∈ O) {g : K'[X]}
    (hcrit : ∀ θ : Ω, aeval θ (derivative g) = 0 → aeval θ g ∈ 𝒪) {a μ : K'} (hμ : μ ≠ 0)
    (hnot : ∃ i, (g.comp (C a + C μ * X)).coeff i ∉ O)
    (h0 : g.eval a ∈ O) (h1 : g.eval (a + μ) ∈ O) : False := by
  set ι := algebraMap K' Ω with hι
  set P := g.comp (C a + C μ * X) with hPdef
  have hPne : P ≠ 0 := by
    rintro h
    obtain ⟨i, hi⟩ := hnot
    rw [h, coeff_zero] at hi
    exact hi O.zero_mem
  obtain ⟨j, hj, hmax⟩ :=
    P.support.exists_max_image (fun i => O.valuation (P.coeff i)) (nonempty_support_iff.2 hPne)
  set β := P.coeff j with hβdef
  have hβ0 : β ≠ 0 := mem_support_iff.1 hj
  have hβ : 1 < O.valuation β := by
    obtain ⟨i, hi⟩ := hnot
    have hi0 : P.coeff i ≠ 0 := fun h => hi (h ▸ O.zero_mem)
    have : 1 < O.valuation (P.coeff i) := by rw [← not_le, O.valuation_le_one_iff]; exact hi
    exact lt_of_lt_of_le this (hmax i (mem_support_iff.2 hi0))
  have hβi : O.valuation β⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hβ

  have hsmall : ∀ x ∈ O, O.valuation (β⁻¹ * x) < 1 := by
    intro x hx
    rw [map_mul]
    calc O.valuation β⁻¹ * O.valuation x ≤ O.valuation β⁻¹ * 1 := by
          gcongr; exact (O.valuation_le_one_iff _).2 hx
      _ < 1 := by rw [mul_one]; exact hβi
  set P₀ := C β⁻¹ * P with hP₀def
  have hP₀ : ∀ i, P₀.coeff i ∈ O := by
    intro i
    rw [hP₀def, coeff_C_mul, ← O.valuation_le_one_iff, map_mul]
    by_cases hi : P.coeff i = 0
    · rw [hi, map_zero, mul_zero]; exact zero_le'
    · calc O.valuation β⁻¹ * O.valuation (P.coeff i) ≤ O.valuation β⁻¹ * O.valuation β := by
            gcongr; exact hmax i (mem_support_iff.2 hi)
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hβ0, map_one]
  set Pm := P₀.map ι with hPm
  have hev : ∀ y : K', Pm.eval (ι y) = ι (P₀.eval y) := fun y => eval_map_apply _ y
  have hP₀ev : ∀ y : K', P₀.eval y = β⁻¹ * g.eval (a + μ * y) := by
    intro y; rw [hP₀def, hPdef]; simp [eval_comp]

  have hPmc : ∀ i, Pm.coeff i ∈ 𝒪 := by
    intro i; rw [hPm, coeff_map, h𝒪]; exact hP₀ i
  have hPmu : ∃ i, 𝒪.valuation (Pm.coeff i) = 1 := by
    refine ⟨j, ?_⟩
    rw [hPm, coeff_map, hP₀def, coeff_C_mul, ← hβdef, inv_mul_cancel₀ hβ0, map_one, map_one]
  have hPm0 : 𝒪.valuation (Pm.eval 0) < 1 := by
    have := hev 0
    rw [map_zero] at this
    rw [this, IC.lt_one_comap_iff ι h𝒪, hP₀ev, mul_zero, add_zero]
    exact hsmall _ h0
  have hPm1 : 𝒪.valuation (Pm.eval 1) < 1 := by
    have := hev 1
    rw [map_one] at this
    rw [this, IC.lt_one_comap_iff ι h𝒪, hP₀ev, mul_one]
    exact hsmall _ h1
  obtain ⟨σ, -, hσd, hσv⟩ := exists_crit_unit 𝒪 hPmc hPmu hPm0 (map_one _) hPm1

  set θ := ι a + ι μ * σ with hθ
  have hPmσ : Pm.eval σ = ι β⁻¹ * aeval θ g := by
    rw [hPm, hι, eval_map_algebraMap, hP₀def, hPdef, map_mul, aeval_C, aeval_comp]
    congr 2
    simp [hθ, hι]
  have hdσ : Pm.derivative.eval σ = ι β⁻¹ * (ι μ * aeval θ (derivative g)) := by
    rw [hPm, derivative_map, hι, eval_map_algebraMap, hP₀def, hPdef, derivative_C_mul, derivative_comp,
      map_mul, map_mul, aeval_C, aeval_comp]
    simp [hθ, hι]
  have hβι : ι β⁻¹ ≠ 0 := (map_ne_zero ι).2 (inv_ne_zero hβ0)
  have hμι : ι μ ≠ 0 := (map_ne_zero ι).2 hμ
  have hcθ : aeval θ (derivative g) = 0 := by
    rw [hσd] at hdσ
    rcases mul_eq_zero.1 hdσ.symm with h | h
    · exact absurd h hβι
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hμι
      · exact h'
  have hg𝒪 := (𝒪.valuation_le_one_iff _).2 (hcrit θ hcθ)
  have hlt : 𝒪.valuation (ι β⁻¹) < 1 := (IC.lt_one_comap_iff ι h𝒪 _).2 hβi
  have : 𝒪.valuation (Pm.eval σ) < 1 := by
    rw [hPmσ, map_mul]
    calc 𝒪.valuation (ι β⁻¹) * 𝒪.valuation (aeval θ g) ≤ 𝒪.valuation (ι β⁻¹) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  rw [hσv] at this
  exact lt_irrefl _ this

theorem GoodCoord.eval_mem {O : ValuationSubring K'} {g : K'[X]} {a lam : K'} (h : GoodCoord O g a lam) :
    g.eval a ∈ O := by
  have := h.1 0
  rw [coeff_zero_eq_eval_zero, eval_comp] at this
  simpa using this

theorem two_disc_aux [IsAlgClosed Ω] (O : ValuationSubring K') (𝒪 : ValuationSubring Ω)
    [CharZero (ResidueField 𝒪)] (h𝒪 : ∀ z, algebraMap K' Ω z ∈ 𝒪 ↔ z ∈ O) {g : K'[X]}
    (hcrit : ∀ θ : Ω, aeval θ (derivative g) = 0 → aeval θ g ∈ 𝒪) {a₁ a₂ lam₁ lam₂ : K'}
    (hl₁ : lam₁ ≠ 0) (h₁ : GoodCoord O g a₁ lam₁) (h₂ : GoodCoord O g a₂ lam₂)
    (h21 : lam₂ / lam₁ ∈ O) : lam₁ / lam₂ ∈ O ∧ (a₁ - a₂) / lam₁ ∈ O := by
  by_cases hδ : (a₁ - a₂) / lam₁ ∈ O
  · by_cases h12 : lam₁ / lam₂ ∈ O
    · exact ⟨h12, hδ⟩
    · exfalso

      have hr : O.valuation (lam₂ / lam₁) < 1 := by
        rw [IC.valuation_lt_one_iff']; right; rwa [inv_div]
      refine not_goodCoord_of_integral O hl₁ ?_ hr h₂
      have hs : g.comp (C a₂ + C lam₁ * X) =
          (g.comp (C a₁ + C lam₁ * X)).comp (X - C ((a₁ - a₂) / lam₁)) := by
        rw [comp_assoc]
        congr 1
        simp only [add_comp, mul_comp, C_comp, X_comp]
        have e : a₂ = a₁ - lam₁ * ((a₁ - a₂) / lam₁) := by field_simp; ring
        conv_lhs => rw [e]
        rw [C_sub, C_mul]
        ring
      intro i
      rw [hs]
      refine coeff_comp_mem O h₁.1 (fun n => ?_) i
      rw [coeff_sub]
      refine sub_mem ?_ ?_
      · rw [coeff_X]
        split_ifs
        exacts [O.one_mem, O.zero_mem]
      · rw [coeff_C]
        split_ifs
        exacts [hδ, O.zero_mem]
  · exfalso

    have hδ0 : a₁ - a₂ ≠ 0 := by
      intro h; apply hδ; rw [h, zero_div]; exact O.zero_mem
    have hsm : O.valuation (lam₁ / (a₁ - a₂)) < 1 := by
      rw [IC.valuation_lt_one_iff']; right; rwa [inv_div]
    have hr : O.valuation (lam₂ / (a₁ - a₂)) < 1 := by
      have e : lam₂ / (a₁ - a₂) = (lam₂ / lam₁) * (lam₁ / (a₁ - a₂)) := by field_simp
      rw [e, map_mul]
      calc O.valuation (lam₂ / lam₁) * O.valuation (lam₁ / (a₁ - a₂))
          ≤ 1 * O.valuation (lam₁ / (a₁ - a₂)) := by
            gcongr; exact (O.valuation_le_one_iff _).2 h21
        _ < 1 := by rw [one_mul]; exact hsm
    by_cases hint : ∀ i, (g.comp (C a₂ + C (a₁ - a₂) * X)).coeff i ∈ O
    · exact not_goodCoord_of_integral O hδ0 hint hr h₂
    · push Not at hint
      refine false_of_not_integral O 𝒪 h𝒪 hcrit hδ0 hint h₂.eval_mem ?_
      have e : a₂ + (a₁ - a₂) = a₁ := by ring
      rw [e]
      exact h₁.eval_mem

theorem two_disc [IsAlgClosed Ω] (O : ValuationSubring K') (𝒪 : ValuationSubring Ω)
    [CharZero (ResidueField 𝒪)] (h𝒪 : ∀ z, algebraMap K' Ω z ∈ 𝒪 ↔ z ∈ O) {g : K'[X]}
    (hcrit : ∀ θ : Ω, aeval θ (derivative g) = 0 → aeval θ g ∈ 𝒪) {a₁ a₂ lam₁ lam₂ : K'}
    (hl₁ : lam₁ ≠ 0) (hl₂ : lam₂ ≠ 0) (h₁ : GoodCoord O g a₁ lam₁) (h₂ : GoodCoord O g a₂ lam₂) :
    O.valuation (lam₁ / lam₂) = 1 ∧ (a₁ - a₂) / lam₁ ∈ O := by
  rcases O.mem_or_inv_mem (lam₂ / lam₁) with h | h
  · obtain ⟨h12, hδ⟩ := two_disc_aux O 𝒪 h𝒪 hcrit hl₁ h₁ h₂ h
    exact ⟨IC.valuation_eq_one_of_mem_of_inv_mem O (div_ne_zero hl₁ hl₂) h12 (by rwa [inv_div]), hδ⟩
  · rw [inv_div] at h
    obtain ⟨h21, hδ⟩ := two_disc_aux O 𝒪 h𝒪 hcrit hl₂ h₂ h₁ h
    refine ⟨IC.valuation_eq_one_of_mem_of_inv_mem O (div_ne_zero hl₁ hl₂) h (by rwa [inv_div]), ?_⟩
    have e : (a₁ - a₂) / lam₁ = -((a₂ - a₁) / lam₂) * (lam₂ / lam₁) := by
      field_simp
      ring
    rw [e]
    exact O.mul_mem _ _ (O.neg_mem _ hδ) h21

end PJOnePole.OnePole
end
