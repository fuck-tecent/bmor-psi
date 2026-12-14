import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.UniformComponentsDomain

/- UniformComponentsPrime -/
section

/-!
Prime-base univariate polynomial minimal-prime bound (`PrimeBound` from `DomainBound`).
Adapted from standard quotient-polynomial minimal-prime pullback patterns in
`Mathlib.RingTheory.Ideal.MinimalPrime.Localization` and `Mathlib.RingTheory.Ideal.MonicSpan`.
-/

namespace MixPow.Uniform
open Polynomial

theorem prime_bound (hd : DomainBound) : PrimeBound := by
  intro R _ _ P hP f
  have : P.IsPrime := hP
  let q : R →+* R ⧸ P := Ideal.Quotient.mk P
  let φ : R[X] →+* (R ⧸ P)[X] := Polynomial.mapRingHom q
  have hφ : Function.Surjective φ := by
    rw [Polynomial.coe_mapRingHom]
    exact Polynomial.map_surjective q Ideal.Quotient.mk_surjective
  have hcomap :
      P.map C ⊔ Ideal.span ({f} : Set R[X]) =
        Ideal.comap φ (Ideal.span ({φ f} : Set (R ⧸ P)[X])) := by
    have hmap : (Ideal.span ({f} : Set R[X])).map φ = Ideal.span ({φ f} : Set (R ⧸ P)[X]) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← hmap, Ideal.comap_map_of_surjective' φ hφ, sup_comm,
      Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hmin :
      (P.map C ⊔ Ideal.span ({f} : Set R[X])).minimalPrimes =
        Ideal.comap φ '' (Ideal.span ({φ f} : Set (R ⧸ P)[X])).minimalPrimes := by
    rw [hcomap, Ideal.comap_minimalPrimes_eq_of_surjective hφ]
  let S : Set (Ideal R[X]) :=
    {Q : Ideal R[X] |
      Q ∈ (P.map C ⊔ Ideal.span ({f} : Set R[X])).minimalPrimes ∧
      (f = 0 ∨ C f.leadingCoeff ∉ Q)}
  change S.ncard ≤ f.natDegree + 1
  by_cases hf : f = 0
  · have hsub : S ⊆ {Ideal.comap φ ⊥} := by
      intro Q hQ
      have hQ1 : Q ∈ Ideal.comap φ '' (Ideal.span ({φ f} : Set (R ⧸ P)[X])).minimalPrimes := by
        rw [← hmin]
        exact hQ.1
      rcases hQ1 with ⟨Qbar, hQbar, rfl⟩
      have hspan : Ideal.span ({φ f} : Set (R ⧸ P)[X]) = ⊥ := by
        simp [hf]
      rw [hspan, Ideal.minimalPrimes_eq_subsingleton_self] at hQbar
      rcases Set.mem_singleton_iff.mp hQbar with rfl
      exact Set.mem_singleton _
    calc
      S.ncard ≤ ({Ideal.comap φ ⊥} : Set (Ideal R[X])).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
      _ ≤ f.natDegree + 1 := Nat.le_add_left 1 f.natDegree
  · by_cases hlc : f.leadingCoeff ∈ P
    · have hemp : S = ∅ := by
        ext Q
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hQmin, hQlc⟩
        have hnot : C f.leadingCoeff ∉ Q := hQlc.resolve_left hf
        have hmemP : C f.leadingCoeff ∈ P.map C := Ideal.mem_map_of_mem C hlc
        exact hnot (hQmin.le (Ideal.mem_sup_left hmemP))
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
    · have hqlc : q f.leadingCoeff ≠ 0 := by
        rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      have hfbar_lc : (φ f).leadingCoeff = q f.leadingCoeff := by
        change (f.map q).leadingCoeff = q f.leadingCoeff
        exact Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero q hqlc
      have hfbar : φ f ≠ 0 := by
        intro h0
        apply hqlc
        rw [← hfbar_lc, h0, Polynomial.leadingCoeff_zero]
      let T : Set (Ideal (R ⧸ P)[X]) :=
        {Qbar : Ideal (R ⧸ P)[X] |
          Qbar ∈ (Ideal.span ({φ f} : Set (R ⧸ P)[X])).minimalPrimes ∧
          C (φ f).leadingCoeff ∉ Qbar}
      have hTfin : T.Finite :=
        (Ideal.finite_minimalPrimes_of_isNoetherianRing ((R ⧸ P)[X])
          (Ideal.span ({φ f} : Set (R ⧸ P)[X]))).subset (fun _ h => h.1)
      have hsub : S ⊆ Ideal.comap φ '' T := by
        intro Q ⟨hQmin, hQlc⟩
        rw [hmin] at hQmin
        rcases hQmin with ⟨Qbar, hQbar, rfl⟩
        refine ⟨Qbar, ⟨hQbar, ?_⟩, rfl⟩
        have hnot : C f.leadingCoeff ∉ Ideal.comap φ Qbar := hQlc.resolve_left hf
        intro hmem
        apply hnot
        show φ (C f.leadingCoeff) ∈ Qbar
        have hφC : φ (C f.leadingCoeff) = C (φ f).leadingCoeff := by
          rw [hfbar_lc]
          simp [φ]
        rwa [hφC]
      have hdeg : (φ f).natDegree ≤ f.natDegree := by
        change (f.map q).natDegree ≤ f.natDegree
        exact Polynomial.natDegree_map_le
      calc
        S.ncard ≤ (Ideal.comap φ '' T).ncard := Set.ncard_le_ncard hsub (hTfin.image _)
        _ ≤ T.ncard := Set.ncard_image_le hTfin
        _ ≤ (φ f).natDegree := hd (φ f) hfbar
        _ ≤ f.natDegree := hdeg
        _ ≤ f.natDegree + 1 := Nat.le_succ f.natDegree

end MixPow.Uniform

end

/- UniformComponentsLeading -/
section

/-!
Leading-coefficient reduction for ideals in `R[X]`.
Standard polynomial-reduction argument (no domain hypothesis on `R`).
-/

namespace MixPow.Uniform
open Polynomial

private lemma mem_of_lt {R : Type} [CommRing R] {I Q : Ideal R[X]}
    (hJQ : I.comap C ≤ Q.comap C) {n : ℕ}
    (hlead : ∀ h ∈ I, h.natDegree < n → C h.leadingCoeff ∈ I) :
    ∀ m : ℕ, ∀ h ∈ I, h.natDegree = m → m < n → h ∈ Q := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro h hh hm hmn
    have hCI : C h.leadingCoeff ∈ I := hlead h hh (hm ▸ hmn)
    have hCQ : C h.leadingCoeff ∈ Q := Ideal.mem_comap.mp (hJQ (Ideal.mem_comap.mpr hCI))
    have htI : monomial h.natDegree h.leadingCoeff ∈ I := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact I.mul_mem_right _ hCI
    have htQ : monomial h.natDegree h.leadingCoeff ∈ Q := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact Q.mul_mem_right _ hCQ
    have hsum : h.eraseLead + monomial h.natDegree h.leadingCoeff = h :=
      Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff h
    have heI : h.eraseLead ∈ I := by
      have he_eq : h.eraseLead = h - monomial h.natDegree h.leadingCoeff :=
        eq_sub_of_add_eq hsum
      rw [he_eq]
      exact I.sub_mem hh htI
    have heQ : h.eraseLead ∈ Q := by
      rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero h with hlt | hzero
      · exact ih h.eraseLead.natDegree (hm ▸ hlt) h.eraseLead heI rfl
          (lt_trans (hm ▸ hlt) hmn)
      · rw [hzero]
        exact Q.zero_mem
    rw [← hsum]
    exact Q.add_mem heQ htQ

theorem leading (hd : Pseudo) : Leading := by
  intro R _ I hI
  by_cases hall : ∀ g ∈ I, C g.leadingCoeff ∈ I
  · refine ⟨0, I.zero_mem, 1, ?_, ?_⟩
    · rw [map_one]
      exact (Ideal.ne_top_iff_one I).mp hI
    · intro Q _ hJQ _ _
      refine ⟨?_, Or.inl rfl⟩
      intro g hg
      exact mem_of_lt hJQ (fun h hh _ => hall h hh) g.natDegree g hg rfl (Nat.lt_succ_self _)
  · push Not at hall
    classical
    have hex : ∃ d : ℕ, ∃ f ∈ I, C f.leadingCoeff ∉ I ∧ f.natDegree = d := by
      rcases hall with ⟨g, hgI, hglc⟩
      exact ⟨g.natDegree, g, hgI, hglc, rfl⟩
    rcases Nat.find_spec hex with ⟨f, hfI, hflc, hfdeg⟩
    have hmin : ∀ h ∈ I, h.natDegree < f.natDegree → C h.leadingCoeff ∈ I := by
      intro h hh hlt
      by_contra hnot
      exact Nat.find_min hex (hfdeg ▸ hlt) ⟨h, hh, hnot, rfl⟩
    have hfne : f ≠ 0 := by
      intro h0
      apply hflc
      rw [h0, leadingCoeff_zero, map_zero]
      exact I.zero_mem
    refine ⟨f, hfI, f.leadingCoeff, hflc, ?_⟩
    intro Q hQ hJQ hfQ hyQ
    refine ⟨?_, Or.inr hyQ⟩
    intro g hgI
    rcases hd f g hfne with ⟨k, q, r, heq, hr⟩
    have hrI : r ∈ I := by
      have hr_eq : r = C f.leadingCoeff ^ k * g - f * q := eq_sub_of_add_eq' heq.symm
      rw [hr_eq]
      exact I.sub_mem (I.mul_mem_left _ hgI) (I.mul_mem_right _ hfI)
    have hrQ : r ∈ Q := by
      rcases hr with rfl | hlt
      · exact Q.zero_mem
      · exact mem_of_lt hJQ hmin r.natDegree r hrI rfl hlt
    have hmulQ : C f.leadingCoeff ^ k * g ∈ Q := by
      rw [heq]
      exact Q.add_mem (Q.mul_mem_right _ hfQ) hrQ
    rcases hQ.mem_or_mem hmulQ with hpow | hgQ
    · exact absurd (hQ.mem_of_pow_mem k hpow) hyQ
    · exact hgQ

end MixPow.Uniform

end

/- UniformComponentsStep -/
section

/-! Uniform control after adjoining one indeterminate. We bound components even
after imposing a fixed ideal I. Off a single leading coefficient, the fibers
reduce to principal ideals over the minimal primes in the base. The closed
remainder is handled by Noetherian induction on I. -/

namespace MixPow.Uniform
open Polynomial

variable {R : Type} {α : Type*} [CommRing R]

def Bounded {S : Type*} [CommRing S] (F : α → Ideal S) : Prop :=
  ∀ I : Ideal S, ∃ N : ℕ, ∀ c : α, (I ⊔ F c).minimalPrimes.ncard ≤ N

private def above (f : R[X]) (P : Ideal R) : Set (Ideal R[X]) :=
  {Q | Q ∈ (P.map C ⊔ Ideal.span ({f} : Set R[X])).minimalPrimes ∧
    (f = 0 ∨ C f.leadingCoeff ∉ Q)}

private theorem cover (I : Ideal R[X]) (f : R[X]) (hf : f ∈ I) (y : R)
    (hy : ∀ Q : Ideal R[X], Q.IsPrime → I.comap C ≤ Q.comap C → f ∈ Q → C y ∉ Q →
      I ≤ Q ∧ (f = 0 ∨ C f.leadingCoeff ∉ Q)) (J : Ideal R) :
    (I ⊔ J.map C).minimalPrimes ⊆
      (I ⊔ Ideal.span {C y} ⊔ J.map C).minimalPrimes ∪
      ⋃ P ∈ (I.comap C ⊔ J).minimalPrimes, above f P := by
  intro Q hQ
  have hIQ : I ≤ Q := le_sup_left.trans hQ.le
  have hJQ : J.map C ≤ Q := le_sup_right.trans hQ.le
  by_cases hmem : C y ∈ Q
  · left
    refine ⟨⟨hQ.isPrime, sup_le (sup_le hIQ ((Ideal.span_singleton_le_iff_mem Q).mpr hmem))
      hJQ⟩, ?_⟩
    intro q hq hle
    exact hQ.2 ⟨hq.1, (sup_le_sup_right le_sup_left _).trans hq.2⟩ hle
  right
  have hcom : I.comap C ≤ Q.comap C := Ideal.comap_mono hIQ
  have : Q.IsPrime := hQ.isPrime
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le
    (sup_le hcom (Ideal.map_le_iff_le_comap.mp hJQ))
  refine Set.mem_iUnion₂.mpr ⟨P,hP,?_, (hy Q this hcom (hIQ hf) hmem).2⟩
  have hPQ' : P.map C ≤ Q := Ideal.map_le_iff_le_comap.mpr hPQ
  refine ⟨⟨this, sup_le hPQ' ((Ideal.span_singleton_le_iff_mem Q).mpr (hIQ hf))⟩, ?_⟩
  intro q hq hle
  have hPq : P ≤ q.comap C := Ideal.map_le_iff_le_comap.mp (le_sup_left.trans hq.2)
  have hqf : f ∈ q := (Ideal.span_singleton_le_iff_mem q).mp (le_sup_right.trans hq.2)
  have hIq := (hy q hq.1 (le_sup_left.trans (hP.le.trans hPq)) hqf
    (fun hh => hmem (hle hh))).1
  have hJq := Ideal.map_le_iff_le_comap.mpr (le_sup_right.trans (hP.le.trans hPq))
  exact hQ.2 ⟨hq.1, sup_le hIq hJq⟩ hle

variable [IsNoetherianRing R]

private theorem finiteAbove (f : R[X]) (P : Ideal R) : (above f P).Finite :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (P.map C ⊔ Ideal.span {f})).subset
    (fun _ h => h.1)

private theorem countAbove (hb : PrimeBound) (f : R[X]) (K : Ideal R) :
    (⋃ P ∈ K.minimalPrimes, above f P).ncard ≤
      K.minimalPrimes.ncard * (f.natDegree + 1) := by
  classical
  have hK := Ideal.finite_minimalPrimes_of_isNoetherianRing _ K
  rw [Set.ncard_eq_toFinset_card _ hK]
  have heq : (⋃ P ∈ K.minimalPrimes, above f P) = ⋃ P ∈ hK.toFinset, above f P := by
    simp only [Set.Finite.mem_toFinset]
  rw [heq]
  refine (Finset.set_ncard_biUnion_le hK.toFinset (above f)).trans ?_
  calc
    _ ≤ ∑ _P ∈ hK.toFinset, (f.natDegree + 1) := Finset.sum_le_sum fun P hP =>
      hb P (hK.mem_toFinset.mp hP).isPrime f
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

theorem Bounded.poly (hb : PrimeBound) (hl : Leading) {F : α → Ideal R} (h : Bounded F) :
    Bounded (fun c => (F c).map C) := by
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases ht : I = ⊤
    · exact ⟨0, fun c => by simp [ht, Ideal.minimalPrimes_top]⟩
    obtain ⟨f,hf,y,hy,hy'⟩ := hl I ht
    have hlt : I < I ⊔ Ideal.span {C y} := lt_of_le_not_ge le_sup_left
      (fun hh => hy ((Ideal.span_singleton_le_iff_mem I).mp (le_sup_right.trans hh)))
    obtain ⟨N,hN⟩ := ih _ hlt
    obtain ⟨M,hM⟩ := h (I.comap C)
    refine ⟨N + M*(f.natDegree+1), fun c => ?_⟩
    have hu := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (I.comap C ⊔ F c)).biUnion
      (fun P _ => finiteAbove f P)
    have hv := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (I ⊔ Ideal.span {C y} ⊔ (F c).map C)
    exact (Set.ncard_le_ncard (cover I f hf y hy' (F c)) (hv.union hu)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add (hN c) ((countAbove hb f _).trans
        (Nat.mul_le_mul_right _ (hM c)))))

end MixPow.Uniform

end

/- UniformComponentsFinite -/
section

/-! Stability of the bound under quotients and finite type extensions. -/
namespace MixPow.Uniform

variable {α : Type*} {R : Type} [CommRing R]

theorem Bounded.surj {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A]
    {F : α → Ideal A} (h : Bounded F) (f : A →+* B) (hf : Function.Surjective f) :
    Bounded (fun c => (F c).map f) := by
  intro J
  obtain ⟨N,hN⟩ := h (J.comap f ⊔ RingHom.ker f)
  refine ⟨N, fun c => ?_⟩
  have heq : J ⊔ (F c).map f = (J.comap f ⊔ F c).map f := by
    rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf]
  rw [heq, Ideal.minimalPrimes_map_of_surjective hf, sup_right_comm]
  exact (Set.ncard_image_le (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)).trans (hN c)

private theorem push {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A]
    [Algebra R A] [Algebra R B] {F : α → Ideal R}
    (h : Bounded (fun c => (F c).map (algebraMap R A)))
    (f : A →ₐ[R] B) (hf : Function.Surjective f) :
    Bounded (fun c => (F c).map (algebraMap R B)) := by
  have heq : f.toRingHom.comp (algebraMap R A) = algebraMap R B :=
    RingHom.ext fun r => f.commutes r
  simpa only [Ideal.map_map, heq] using h.surj f.toRingHom hf

variable [IsNoetherianRing R]

theorem Bounded.mv (hb : PrimeBound) (hl : Leading) {F : α → Ideal R}
    (h : Bounded F) (n : ℕ) :
    Bounded (fun c => (F c).map (algebraMap R (MvPolynomial (Fin n) R))) := by
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm
    have heq : e.toAlgHom.toRingHom = algebraMap R (MvPolynomial (Fin 0) R) :=
      RingHom.ext fun r => e.commutes r
    rw [← heq]
    exact h.surj e.toAlgHom.toRingHom e.surjective
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv R n).symm
    refine push ?_ e.toAlgHom e.surjective
    have heq : Polynomial.C.comp (algebraMap R (MvPolynomial (Fin n) R)) =
        algebraMap R (Polynomial (MvPolynomial (Fin n) R)) :=
      RingHom.ext fun r => (Polynomial.algebraMap_apply r).symm
    simpa only [Ideal.map_map, heq] using ih.poly hb hl

theorem Bounded.finiteType (hb : PrimeBound) (hl : Leading) {F : α → Ideal R}
    (h : Bounded F) (A : Type*) [CommRing A] [Algebra R A] [Algebra.FiniteType R A] :
    Bounded (fun c => (F c).map (algebraMap R A)) := by
  obtain ⟨n,f,hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp
    inferInstance
  exact push (h.mv hb hl n) f hf

omit [IsNoetherianRing R] in
theorem Bounded.maximal {F : α → Ideal R} (h : ∀ c, (F c).IsMaximal) : Bounded F := by
  intro I
  refine ⟨1, fun c => ?_⟩
  by_cases ht : I ⊔ F c = ⊤
  · simp [ht,Ideal.minimalPrimes_top]
  have : (F c).IsMaximal := h c
  rw [← this.eq_of_le ht le_sup_right, Ideal.minimalPrimes_eq_subsingleton_self,
    Set.ncard_singleton]

end MixPow.Uniform

end

/- UniformComponents -/
section

/-! A finite type algebra has a uniform bound on the number of components of
the fibers obtained by prescribing the values of a fixed finite family. -/

namespace MixPow
open MixPow.Uniform

variable {ι : Type} {K : Type} [Field K] {A : Type*} [CommRing A]

private theorem image_eval_ker [Algebra K A] (u : ι → A) (c : ι → K) :
    (RingHom.ker (MvPolynomial.eval c)).map (MvPolynomial.aeval u).toRingHom =
       Ideal.span (Set.range fun i => u i - algebraMap K A (c i)) := by
  let J : Ideal A := Ideal.span (Set.range fun i => u i - algebraMap K A (c i))
  have heq : (Ideal.Quotient.mk J).comp (MvPolynomial.aeval u).toRingHom =
      ((Ideal.Quotient.mk J).comp (algebraMap K A)).comp (MvPolynomial.eval c) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_X, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i,rfl⟩)
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr ?_
    intro f hf
    change (MvPolynomial.aeval u).toRingHom f ∈ J
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mk J).comp (MvPolynomial.aeval u).toRingHom f = 0
    rw [heq,RingHom.comp_apply,RingHom.mem_ker.mp hf,map_zero]
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have hx : MvPolynomial.X i - MvPolynomial.C (c i) ∈ RingHom.ker (MvPolynomial.eval c) := by
      simp
    simpa using Ideal.mem_map_of_mem (MvPolynomial.aeval u).toRingHom hx

theorem uniform_minimalPrimes_field [Finite ι] [Algebra K A] [Algebra.FiniteType K A]
    (u : ι → A) : ∃ N : ℕ, ∀ c : ι → K,
    (Ideal.span (Set.range fun i => u i - algebraMap K A (c i))).minimalPrimes.ncard ≤ N := by
  let φ : MvPolynomial ι K →ₐ[K] A := MvPolynomial.aeval u
  let : Algebra (MvPolynomial ι K) A := φ.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial ι K) A :=
    IsScalarTower.of_algebraMap_eq (fun k => (φ.commutes k).symm)
  have : Algebra.FiniteType (MvPolynomial ι K) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  have hker : Bounded (fun c : ι → K => RingHom.ker (MvPolynomial.eval c)) :=
    Bounded.maximal (fun _ => RingHom.ker_isMaximal_of_surjective _
      (fun k => ⟨MvPolynomial.C k, MvPolynomial.eval_C k⟩))
  obtain ⟨N,hN⟩ := hker.finiteType (prime_bound (domain_bound (horizontal pseudo) field_bound))
    (leading pseudo) A ⊥
  refine ⟨N, fun c => ?_⟩
  have hh := hN c
  rw [bot_sup_eq] at hh
  rw [← image_eval_ker u c]
  exact hh

theorem uniform_minimalPrimes_bound {ι : Type} [Finite ι] {A : Type*} [CommRing A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (u : ι → A) : ∃ N : ℕ, ∀ c : ι → ℂ,
    (Ideal.span (Set.range fun i => u i - algebraMap ℂ A (c i))).minimalPrimes.ncard ≤ N :=
  uniform_minimalPrimes_field (K := ℂ) u

end MixPow

end
