import Mathlib

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.NumberTheory.PiExponent.LocalAlgebra.QuotientLengthEquivalence
noncomputable section
namespace OAI
namespace PiExponentJets.W22
theorem length_eq_of_semilinear_bijective
    {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N]
    (σ : R →+* S) [RingHomSurjective σ]
    (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Module.length R M = Module.length S N := by
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]
theorem quotient_length_eq_of_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (hIJ : J = I.map e.toRingHom) :
    Module.length R (R ⧸ I) = Module.length S (S ⧸ J) := by
  let eQ : R ⧸ I ≃+* S ⧸ J := Ideal.quotientEquiv I J e hIJ
  let f : (R ⧸ I) →ₛₗ[e.toRingHom] (S ⧸ J) :=
    { toFun := eQ
      map_add' := eQ.map_add
      map_smul' := by
        intro r x
        change eQ ((Ideal.Quotient.mk I r) * x) =
          Ideal.Quotient.mk J (e r) * eQ x
        rw [map_mul]
        change Ideal.quotientEquiv I J e hIJ (Ideal.Quotient.mk I r) * eQ x = _
        rfl }
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  exact length_eq_of_semilinear_bijective e.toRingHom f eQ.bijective
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedLengthEquivalence
noncomputable section
namespace OAI
namespace PiExponentJets.W22
variable {R S : Type*} [CommRing R] [CommRing S]
theorem primeCompl_map_eq_of_comap
    (e : R ≃+* S) (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hPQ : P = Q.comap e.toRingHom) :
    P.primeCompl.map e.toMonoidHom = Q.primeCompl := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    change e r ∉ Q
    intro h
    apply hr
    rw [hPQ]
    exact h
  · intro hx
    change x ∉ Q at hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change e.symm x ∉ P
    rw [hPQ]
    change e (e.symm x) ∉ Q
    simpa only [e.apply_symm_apply] using hx
noncomputable def primeLocalizationEquiv
    (e : R ≃+* S) (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hPQ : P = Q.comap e.toRingHom) :
    Localization.AtPrime P ≃+* Localization.AtPrime Q :=
  IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime Q)
    e (primeCompl_map_eq_of_comap e P Q hPQ)
theorem primeLocalizationEquiv_map_ideal
    (e : R ≃+* S) (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hPQ : P = Q.comap e.toRingHom) (I : Ideal R) :
    (I.map (algebraMap R (Localization.AtPrime P))).map
      (primeLocalizationEquiv e P Q hPQ).toRingHom =
    (I.map e.toRingHom).map (algebraMap S (Localization.AtPrime Q)) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (primeCompl_map_eq_of_comap e P Q hPQ) r
theorem localized_quotient_length_eq_of_ringEquiv
    (e : R ≃+* S) (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hPQ : P = Q.comap e.toRingHom) (I : Ideal R) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) =
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ (I.map e.toRingHom).map
        (algebraMap S (Localization.AtPrime Q))) :=
  quotient_length_eq_of_ringEquiv (primeLocalizationEquiv e P Q hPQ)
    (I.map (algebraMap R (Localization.AtPrime P)))
    ((I.map e.toRingHom).map (algebraMap S (Localization.AtPrime Q)))
    (primeLocalizationEquiv_map_ideal e P Q hPQ I).symm
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.RegularDegreePositivity
noncomputable section
namespace OAI
namespace PiExponentSiegel.W20
open scoped BigOperators
section Ring
variable {R : Type*} [CommRing R]
theorem regular_sequence_ideal_ne_top (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) : Ideal.ofList rs ≠ ⊤ := by
  intro htop
  apply hreg.top_ne_smul
  have hmul : (Ideal.ofList rs • (⊤ : Submodule R R)) = Ideal.ofList rs :=
    (Ideal.ofList rs).mul_top
  rw [hmul, htop]
theorem regular_sequence_term_not_isUnit (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (i : Fin rs.length) :
    ¬ IsUnit rs[i] := by
  intro hunit
  apply regular_sequence_ideal_ne_top rs hreg
  exact (Ideal.ofList rs).eq_top_of_isUnit_mem
    (Ideal.subset_span (List.getElem_mem i.isLt)) hunit
theorem regular_sequence_term_ne_zero (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (i : Fin rs.length) : rs[i] ≠ 0 := by
  let I : Ideal R := Ideal.ofList (rs.take i.val)
  have hle : I ≤ Ideal.ofList rs :=
    Ideal.span_mono (List.take_subset i.val rs)
  have hproper : I ≠ ⊤ := ne_top_of_le_ne_top
    (regular_sequence_ideal_ne_top rs hreg) hle
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hproper
  have hsmul := hreg.toIsWeaklyRegular.regular_mod_prev i.val i.isLt
  have hmul : (Ideal.ofList (rs.take i.val) • (⊤ : Submodule R R)) = I := I.mul_top
  rw [hmul] at hsmul
  intro hz
  have hz' : rs[i.val] = 0 := by simpa only [Fin.getElem_fin] using hz
  have hsmulzero : IsSMulRegular (R ⧸ I) (0 : R) := hz' ▸ hsmul
  exact IsSMulRegular.not_zero hsmulzero
end Ring
variable {k σ : Type*} [Field k]
theorem regular_homogeneous_degrees_pos
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs) :
    ∀ i, 0 < degrees i := by
  intro i
  by_contra hpos
  have hzero : degrees i = 0 := Nat.eq_zero_of_not_pos hpos
  have hhomzero : rs[i].IsHomogeneous 0 := by simpa only [hzero] using hhom i
  have hdegzero : (rs[i]).totalDegree = 0 :=
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := σ)).mpr hhomzero
  have hconstant : rs[i] = MvPolynomial.C ((rs[i]).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegzero
  have hcoeff : (rs[i]).coeff 0 ≠ 0 := by
    intro hz
    apply regular_sequence_term_ne_zero rs hreg i
    rw [hconstant, hz, map_zero]
  apply regular_sequence_term_not_isUnit rs hreg i
  rw [hconstant]
  exact (isUnit_iff_ne_zero.mpr hcoeff).map MvPolynomial.C
theorem regular_homogeneous_degree_product_ne_zero
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs) :
    (∏ i : Fin rs.length, degrees i) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact Nat.ne_of_gt (regular_homogeneous_degrees_pos rs degrees hhom hreg i)
end PiExponentSiegel.W20
end OAI
end

-- OAI.NumberTheory.PiExponent.Ampleness.LocalHomogeneousDegrees
noncomputable section
namespace OAI
namespace PiExponentJets.W22
variable {k σ : Type*} [Field k]
theorem homogeneous_degrees_pos_of_local_regular
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime]
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T)))) :
    ∀ i, 0 < degrees i := by
  intro i
  let μ := algebraMap (MvPolynomial σ k) (Localization.AtPrime T)
  let imap : Fin (gs.map μ).length := ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
  have hn : μ gs[i] ≠ 0 := by
    simpa only [List.getElem_map, Fin.getElem_fin] using
      PiExponentSiegel.W20.regular_sequence_term_ne_zero (gs.map μ) hreg imap
  have hu : ¬ IsUnit (μ gs[i]) := by
    simpa only [List.getElem_map, Fin.getElem_fin] using
      PiExponentSiegel.W20.regular_sequence_term_not_isUnit (gs.map μ) hreg imap
  by_contra hpos
  have hd : degrees i = 0 := Nat.eq_zero_of_not_pos hpos
  have hh : gs[i].IsHomogeneous 0 := by simpa only [hd] using hhom i
  have hg : gs[i] = MvPolynomial.C ((gs[i]).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := σ)).mpr hh)
  have hc : (gs[i]).coeff 0 ≠ 0 := by
    intro hc
    apply hn
    rw [hg, hc, map_zero, map_zero]
  apply hu
  rw [hg]
  exact ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C).map μ
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.CyclicPrimeFactor
noncomputable section
namespace OAI
namespace PiExponentJets.W22
variable {R : Type*} [CommRing R]
noncomputable def cyclicFactorEquiv (I : Ideal R) (f : R) :
    (R ⧸ I.colon {f}) ≃ₗ[R]
      (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) := by
  let J : Ideal R := I ⊔ Ideal.span {f}
  have hfJ : f ∈ J := (show Ideal.span {f} ≤ J from le_sup_right)
    (Ideal.subset_span (by simp))
  let F : R →ₗ[R] J ⧸ I.submoduleOf J :=
    (I.submoduleOf J).mkQ.comp (LinearMap.toSpanSingleton R J ⟨f, hfJ⟩)
  have hker : LinearMap.ker F = I.colon {f} := by
    ext a
    change ((Submodule.Quotient.mk (a • (⟨f, hfJ⟩ : J)) : J ⧸ I.submoduleOf J) = 0) ↔
      a ∈ I.colon {f}
    rw [Submodule.Quotient.mk_eq_zero]
    change a * f ∈ I ↔ a ∈ I.colon {f}
    simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨x, rfl⟩ := (I.submoduleOf J).mkQ_surjective y
    have hx : (x : R) ∈ Ideal.span {f} ⊔ I := by
      simpa only [J, sup_comm] using x.property
    obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hx
    refine ⟨a, ?_⟩
    change (Submodule.Quotient.mk (a • (⟨f, hfJ⟩ : J)) : J ⧸ I.submoduleOf J) =
      Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    change a * f - (x : R) ∈ I
    rw [← hab]
    simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using I.neg_mem hb
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (F.quotKerEquivOfSurjective hsurj)
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.FiniteFreeExtTransfer
noncomputable section
namespace OAI
noncomputable section
universe w v u
namespace PiExponentSiegelAux.W31
open Module
open CategoryTheory CategoryTheory.Abelian
open scoped BigOperators
section General
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
theorem ext_subsingleton_of_finite_identity_factorization
    {ι : Type*} [Fintype ι] (X F G : C) (n : ℕ)
    (p : ι → (F ⟶ G)) (j : ι → (G ⟶ F))
    (htotal : (∑ i, p i ≫ j i) = 𝟙 F)
    (h : Subsingleton (Ext X G n)) : Subsingleton (Ext X F n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  have he : (∑ i, (e.comp (Ext.mk₀ (p i)) (add_zero n)).comp
      (Ext.mk₀ (j i)) (add_zero n)) = e := by
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      ← Ext.comp_sum, ← Ext.mk₀_sum, htotal, Ext.comp_mk₀_id]
  calc
    e = _ := he.symm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [h.elim (e.comp (Ext.mk₀ (p i)) (add_zero n)) 0, Ext.zero_comp]
end General
variable {R : Type u} [CommRing R]
variable {F : Type u} [AddCommGroup F] [Module R F]
theorem ext_subsingleton_of_finite_basis {ι : Type*} [Fintype ι]
    (b : Basis ι R F) (X : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext X (ModuleCat.of R R) n)) :
    Subsingleton (Ext X (ModuleCat.of R F) n) := by
  apply ext_subsingleton_of_finite_identity_factorization X (ModuleCat.of R F)
    (ModuleCat.of R R) n
    (fun i => ModuleCat.ofHom (b.coord i))
    (fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton R F (b i))) ?_ h
  apply ModuleCat.hom_ext
  ext x
  simpa only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, Basis.coord_apply, LinearMap.id_apply] using
    b.sum_repr x
theorem ext_subsingleton_of_finite_free [Module.Free R F] [Module.Finite R F]
    (X : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext X (ModuleCat.of R R) n)) :
    Subsingleton (Ext X (ModuleCat.of R F) n) :=
  ext_subsingleton_of_finite_basis (Module.Free.chooseBasis R F) X n h
end PiExponentSiegelAux.W31
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.FreeResolutionAssociatedHeight
noncomputable section
namespace OAI
noncomputable section
universe w v u
namespace PiExponentJets.W18
open CategoryTheory CategoryTheory.Abelian
section ExactDimensionShifting
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
theorem ext_subsingleton_of_shortExact
    (X : C) (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (hmid : Subsingleton (Ext X S.X₂ n))
    (hleft : Subsingleton (Ext X S.X₁ (n + 1))) :
    Subsingleton (Ext X S.X₃ n) := by
  let := hmid
  let := hleft
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ X hS e rfl
    (Subsingleton.elim _ 0)
  rw [Subsingleton.elim a 0, Ext.zero_comp] at ha
  exact ha.symm
theorem ext_zero_of_finite_exact_resolution
    (X : C) (K F : ℕ → C) (r : ℕ)
    (i : ∀ n, K (n + 1) ⟶ F n) (p : ∀ n, F n ⟶ K n)
    (hzero : ∀ n, i n ≫ p n = 0)
    (hexact : ∀ n < r, (ShortComplex.mk (i n) (p n) (hzero n)).ShortExact)
    (hmid : ∀ n < r, Subsingleton (Ext X (F n) n))
    (hend : Subsingleton (Ext X (K r) r)) :
    Subsingleton (Ext X (K 0) 0) := by
  exact Nat.decreasingInduction
    (motive := fun n _ => Subsingleton (Ext X (K n) n))
    (fun n hn ih => ext_subsingleton_of_shortExact X
      (ShortComplex.mk (i n) (p n) (hzero n)) (hexact n hn) n (hmid n hn) ih)
    hend (Nat.zero_le r)
theorem nonzero_ext_forces_resolution_obstruction
    (X : C) (K F : ℕ → C) (r : ℕ)
    (i : ∀ n, K (n + 1) ⟶ F n) (p : ∀ n, F n ⟶ K n)
    (hzero : ∀ n, i n ≫ p n = 0)
    (hexact : ∀ n < r, (ShortComplex.mk (i n) (p n) (hzero n)).ShortExact)
    (e : Ext X (K 0) 0) (he : e ≠ 0) :
    ¬ ((∀ n < r, Subsingleton (Ext X (F n) n)) ∧
      Subsingleton (Ext X (K r) r)) := by
  rintro ⟨hmid, hend⟩
  let := ext_zero_of_finite_exact_resolution X K F r i p hzero hexact hmid hend
  exact he (Subsingleton.elim _ _)
theorem lengthTwo_ext_zero
    (X : C) (S T : ShortComplex C) (hS : S.ShortExact) (hT : T.ShortExact)
    (hlink : T.X₃ = S.X₁)
    (hF₀ : Subsingleton (Ext X S.X₂ 0))
    (hF₁ : Subsingleton (Ext X T.X₂ 1))
    (hF₂ : Subsingleton (Ext X T.X₁ 2)) :
    Subsingleton (Ext X S.X₃ 0) := by
  have hK : Subsingleton (Ext X T.X₃ 1) :=
    ext_subsingleton_of_shortExact X T hT 1 hF₁ hF₂
  rw [hlink] at hK
  exact ext_subsingleton_of_shortExact X S hS 0 hF₀ hK
end ExactDimensionShifting
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type u} [AddCommGroup M] [Module R M]
theorem associatedPrime_nonzero_quotient_hom (P : Ideal R)
    (hP : IsAssociatedPrime P M) :
    ∃ f : R ⧸ P →ₗ[R] M, f ≠ 0 := by
  obtain ⟨hprime, f, hf⟩ :=
    (isAssociatedPrime_iff_exists_injective_linearMap P M).mp hP
  let := hprime
  refine ⟨f, ?_⟩
  intro hz
  have h10 : (1 : R ⧸ P) = 0 := hf (by simp [hz])
  exact one_ne_zero h10
theorem associatedPrime_nonzero_ext_zero (P : Ideal R)
    (hP : IsAssociatedPrime P M) :
    ∃ e : Ext (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R M) 0, e ≠ 0 := by
  obtain ⟨f, hf⟩ := associatedPrime_nonzero_quotient_hom P hP
  refine ⟨Ext.mk₀ (ModuleCat.ofHom f), ?_⟩
  intro he
  have hh := (Ext.mk₀_eq_zero_iff (ModuleCat.ofHom f)).mp he
  exact hf (congrArg (fun g : ModuleCat.of R (R ⧸ P) ⟶ ModuleCat.of R M => g.hom) hh)
theorem not_isAssociatedPrime_of_ext_zero (P : Ideal R)
    (h : Subsingleton (Ext (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R M) 0)) :
    ¬ IsAssociatedPrime P M := by
  intro hP
  obtain ⟨e, he⟩ := associatedPrime_nonzero_ext_zero P hP
  exact he (h.elim e 0)
theorem associatedPrime_local_nonzero_ext_zero (P : Ideal R) [P.IsPrime]
    (hP : IsAssociatedPrime P M) :
    ∃ e : Ext
      (ModuleCat.of (Localization.AtPrime P)
        (IsLocalRing.ResidueField (Localization.AtPrime P)))
      (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M)) 0,
      e ≠ 0 := by
  have hlocal : IsAssociatedPrime (IsLocalRing.maximalIdeal (Localization.AtPrime P))
      (LocalizedModule.AtPrime P M) :=
    Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hP
  exact associatedPrime_nonzero_ext_zero
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)) hlocal
end PiExponentJets.W18
end
end OAI
end

-- OAI.NumberTheory.PiExponent.Polynomials.PolynomialLocalUnmixedness
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalUnmixedness
section RegularPair
variable {S : Type*} [CommRing S]
def pairRelation (f g : S) : (S × S) →ₗ[S] S where
  toFun z := f * z.1 + g * z.2
  map_add' x y := by dsimp; ring
  map_smul' r x := by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring
def pairBoundary (f g : S) : S →ₗ[S] S × S where
  toFun t := (-g * t, f * t)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' r x := by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring
theorem regular_pair_components (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    IsSMulRegular S f ∧ IsSMulRegular (S ⧸ Ideal.span {f}) g := by
  refine ⟨((RingTheory.Sequence.isRegular_cons_iff S f [g]).mp hreg).1, ?_⟩
  have hg := hreg.toIsWeaklyRegular.regular_mod_prev 1 (by simp)
  change IsSMulRegular (S ⧸ (Ideal.ofList [f] • (⊤ : Submodule S S))) g at hg
  have hideal : (Ideal.ofList [f] • (⊤ : Submodule S S)) = Ideal.span {f} := by
    change Ideal.ofList [f] * (⊤ : Ideal S) = Ideal.span {f}
    rw [Ideal.mul_top, Ideal.ofList_singleton]
  exact ((Submodule.quotEquivOfEq _ _ hideal).isSMulRegular_congr g).mp hg
theorem regular_pair_syzygy (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) (a b : S)
    (hab : f * a + g * b = 0) :
    ∃ t : S, a = -g * t ∧ b = f * t := by
  obtain ⟨hf, hg⟩ := regular_pair_components f g hreg
  have hgb : g * b ∈ Ideal.span ({f} : Set S) := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-a, ?_⟩
    linear_combination hab
  have hb : b ∈ Ideal.span ({f} : Set S) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hg hgb
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨t, ?_, rfl⟩
  apply hf
  change f * a = f * (-g * t)
  linear_combination hab
theorem regular_pair_range_boundary_eq_kernel (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    LinearMap.range (pairBoundary f g) = LinearMap.ker (pairRelation f g) := by
  ext z
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨t, rfl⟩
    change f * (-g * t) + g * (f * t) = 0
    ring
  · intro hz
    obtain ⟨t, ha, hb⟩ := regular_pair_syzygy f g hreg z.1 z.2 hz
    exact ⟨t, Prod.ext ha.symm hb.symm⟩
theorem regular_pair_boundary_injective (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    Function.Injective (pairBoundary f g) := by
  intro x y hxy
  apply (regular_pair_components f g hreg).1
  exact congrArg Prod.snd hxy
theorem pair_relation_range (f g : S) :
    LinearMap.range (pairRelation f g) = Ideal.ofList [f, g] := by
  apply le_antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    have hf : f ∈ Ideal.ofList [f, g] := Ideal.subset_span (by simp)
    have hg : g ∈ Ideal.ofList [f, g] := Ideal.subset_span (by simp)
    change f * a + g * b ∈ Ideal.ofList [f, g]
    exact Ideal.add_mem _ (by simpa [mul_comm] using (Ideal.ofList [f, g]).smul_mem a hf)
      (by simpa [mul_comm] using (Ideal.ofList [f, g]).smul_mem b hg)
  · apply Ideal.span_le.mpr
    intro r hr
    have hr : r = f ∨ r = g := by simpa using hr
    rcases hr with rfl | rfl
    · exact ⟨(1, 0), by simp [pairRelation]⟩
    · exact ⟨(0, 1), by simp [pairRelation]⟩
theorem pair_relation_range_eq_quotient_kernel (f g : S) :
    LinearMap.range (pairRelation f g) = LinearMap.ker (Ideal.ofList [f, g]).mkQ := by
  rw [Submodule.ker_mkQ, pair_relation_range]
def pairToIdeal (f g : S) : (S × S) →ₗ[S] Ideal.ofList [f, g] :=
  (pairRelation f g).codRestrict (Ideal.ofList [f, g]) (fun z => by
    rw [← pair_relation_range]
    exact LinearMap.mem_range_self _ _)
theorem pairToIdeal_surjective (f g : S) : Function.Surjective (pairToIdeal f g) := by
  intro x
  obtain ⟨z, hz⟩ : ∃ z, pairRelation f g z = (x : S) := by
    apply LinearMap.mem_range.mp
    rw [pair_relation_range]
    exact x.property
  exact ⟨z, Subtype.ext hz⟩
theorem regular_pair_range_boundary_eq_kernel_toIdeal (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    LinearMap.range (pairBoundary f g) = LinearMap.ker (pairToIdeal f g) := by
  simpa only [pairToIdeal, LinearMap.ker_codRestrict] using
    regular_pair_range_boundary_eq_kernel f g hreg
theorem ideal_subtype_range_eq_quotient_kernel (f g : S) :
    LinearMap.range (Ideal.ofList [f, g]).subtype =
      LinearMap.ker (Ideal.ofList [f, g]).mkQ := by
  rw [Submodule.range_subtype, Submodule.ker_mkQ]
end RegularPair
variable (k : Type*) [Field k] (n : ℕ)
variable (Q : Ideal (MvPolynomial (Fin n) k)) [Q.IsPrime]
abbrev PolynomialLocal := Localization.AtPrime Q
theorem polynomial_local_regular_pair_resolution
    (f g : PolynomialLocal k n Q)
    (hreg : RingTheory.Sequence.IsRegular (PolynomialLocal k n Q) [f, g]) :
    Function.Injective (pairBoundary f g) ∧
    LinearMap.range (pairBoundary f g) = LinearMap.ker (pairRelation f g) ∧
    LinearMap.range (pairRelation f g) = LinearMap.ker (Ideal.ofList [f, g]).mkQ ∧
    Function.Surjective (Ideal.ofList [f, g]).mkQ :=
  ⟨regular_pair_boundary_injective f g hreg,
    regular_pair_range_boundary_eq_kernel f g hreg,
    pair_relation_range_eq_quotient_kernel f g, Submodule.mkQ_surjective _⟩
theorem polynomial_local_regular_pair_dimension_drop
    (f g : PolynomialLocal k n Q)
    (hreg : RingTheory.Sequence.IsRegular (PolynomialLocal k n Q) [f, g]) :
    ringKrullDim (PolynomialLocal k n Q ⧸ Ideal.ofList [f, g]) + 2 =
      ringKrullDim (PolynomialLocal k n Q) := by
  simpa using ringKrullDim_add_length_eq_ringKrullDim_of_isRegular [f, g] hreg
def PolynomialLocalPairUnmixednessTarget : Prop :=
  ∀ f g : PolynomialLocal k n Q,
    RingTheory.Sequence.IsRegular (PolynomialLocal k n Q) [f, g] →
    ∀ P : Ideal (PolynomialLocal k n Q),
      IsAssociatedPrime P (PolynomialLocal k n Q ⧸ Ideal.ofList [f, g]) →
        P.height = 2
end PiExponentJets.PolynomialLocalUnmixedness
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.PairResolutionShortComplex
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalUnmixedness
open CategoryTheory
variable {S : Type*} [CommRing S]
def pairQuotientShortComplex (f g : S) : ShortComplex (ModuleCat S) :=
  ShortComplex.moduleCatMk (Ideal.ofList [f, g]).subtype (Ideal.ofList [f, g]).mkQ
    (by
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero (Ideal.ofList [f, g])).mpr x.property)
def pairSyzygyShortComplex (f g : S) : ShortComplex (ModuleCat S) :=
  ShortComplex.moduleCatMk (pairBoundary f g) (pairToIdeal f g) (by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    change f * (-g * t) + g * (f * t) = 0
    ring)
theorem pairQuotientShortComplex_shortExact (f g : S) :
    (pairQuotientShortComplex f g).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact ideal_subtype_range_eq_quotient_kernel f g
  · exact (ModuleCat.mono_iff_injective _).mpr (Ideal.ofList [f, g]).injective_subtype
  · exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
theorem pairSyzygyShortComplex_shortExact (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    (pairSyzygyShortComplex f g).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact regular_pair_range_boundary_eq_kernel_toIdeal f g hreg
  · exact (ModuleCat.mono_iff_injective _).mpr (regular_pair_boundary_injective f g hreg)
  · exact (ModuleCat.epi_iff_surjective _).mpr (pairToIdeal_surjective f g)
theorem pair_resolution_shortComplex_link (f g : S) :
    (pairSyzygyShortComplex f g).X₃ = (pairQuotientShortComplex f g).X₁ := rfl
end PiExponentJets.PolynomialLocalUnmixedness
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.RegularPairExtObstruction
noncomputable section
namespace OAI
noncomputable section
universe u
namespace PiExponentJets.W18
open CategoryTheory CategoryTheory.Abelian
open PiExponentJets.PolynomialLocalUnmixedness
variable {S : Type u} [CommRing S]
theorem regular_pair_ext_zero (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) (X : ModuleCat.{u} S)
    (h₀ : Subsingleton (Ext X (ModuleCat.of S S) 0))
    (h₁ : Subsingleton (Ext X (ModuleCat.of S S) 1))
    (h₂ : Subsingleton (Ext X (ModuleCat.of S S) 2)) :
    Subsingleton (Ext X (ModuleCat.of S (S ⧸ Ideal.ofList [f, g])) 0) := by
  exact lengthTwo_ext_zero X (pairQuotientShortComplex f g)
    (pairSyzygyShortComplex f g) (pairQuotientShortComplex_shortExact f g)
    (pairSyzygyShortComplex_shortExact f g hreg)
    (pair_resolution_shortComplex_link f g) h₀
    (PiExponentSiegelAux.W31.ext_subsingleton_of_finite_free (F := S × S) X 1 h₁) h₂
theorem regular_pair_associatedPrime_ext_obstruction [IsNoetherianRing S]
    (f g : S) (hreg : RingTheory.Sequence.IsRegular S [f, g])
    (P : Ideal S) (hP : IsAssociatedPrime P (S ⧸ Ideal.ofList [f, g])) :
    ∃ i : ℕ, i ≤ 2 ∧
      ¬ Subsingleton (Ext (ModuleCat.of S (S ⧸ P)) (ModuleCat.of S S) i) := by
  classical
  by_contra h
  have hv (i : ℕ) (hi : i ≤ 2) :
      Subsingleton (Ext (ModuleCat.of S (S ⧸ P)) (ModuleCat.of S S) i) := by
    by_contra hv
    exact h ⟨i, hi, hv⟩
  have he := regular_pair_ext_zero f g hreg (ModuleCat.of S (S ⧸ P))
    (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide))
  exact not_isAssociatedPrime_of_ext_zero P he hP
end PiExponentJets.W18
end
end OAI
end

-- OAI.NumberTheory.PiExponent.Polynomials.PolynomialAssociatedLocalization
noncomputable section
namespace OAI
noncomputable section
universe u
open IsLocalRing RingTheory.Sequence
namespace PiExponentSiegel.W58
section Flat
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem weaklyRegular_map_of_flat [Module.Flat R S] (rs : List R)
    (h : IsWeaklyRegular R rs) :
    IsWeaklyRegular S (rs.map (algebraMap R S)) := by
  apply (isWeaklyRegular_map_algebraMap_iff S S rs).mpr
  exact ((TensorProduct.rid R S).isWeaklyRegular_congr rs).mp
    (h.isWeaklyRegular_lTensor (M₂ := S))
theorem regular_map_of_flat_of_mem_maximalIdeal [Module.Flat R S]
    [IsLocalRing S] (rs : List R) (h : IsRegular R rs)
    (hm : ∀ r ∈ rs, algebraMap R S r ∈ maximalIdeal S) :
    IsRegular S (rs.map (algebraMap R S)) := by
  apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (M := S) (rs := rs.map (algebraMap R S)) ?_).mpr
  · exact weaklyRegular_map_of_flat rs h.toIsWeaklyRegular
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact hm r hr
end Flat
section LocalQuotient
variable {R : Type*} [CommRing R]
variable (L : Type*) [CommRing L] [Algebra R L]
variable (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime L P] [IsLocalRing L]
omit [IsLocalRing L] in
theorem localized_ideal_eq_map (I : Ideal R) :
    I.localized' L P.primeCompl (Algebra.linearMap R L) =
      I.map (algebraMap R L) := by
  rw [Submodule.localized'_eq_span]
  rfl
def localizedIdealQuotientEquiv (I : Ideal R) :
    (L ⧸ I.localized' L P.primeCompl (Algebra.linearMap R L)) ≃ₗ[L]
      L ⧸ I.map (algebraMap R L) :=
  Submodule.quotEquivOfEq _ _ (localized_ideal_eq_map L P I)
theorem associatedPrime_quotient_atPrime (I : Ideal R)
    (hP : IsAssociatedPrime P (R ⧸ I)) :
    IsAssociatedPrime (maximalIdeal L) (L ⧸ I.map (algebraMap R L)) := by
  apply (localizedIdealQuotientEquiv L P I).isAssociatedPrime_iff.mp
  apply Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      P.primeCompl (I.toLocalizedQuotient' L P.primeCompl (Algebra.linearMap R L))
  change IsAssociatedPrime ((maximalIdeal L).under R) (R ⧸ I)
  rwa [IsLocalization.AtPrime.under_maximalIdeal L P]
omit [P.IsPrime] in
theorem ideal_le_of_quotient_associatedPrime (I : Ideal R)
    (hP : IsAssociatedPrime P (R ⧸ I)) : I ≤ P := by
  simpa only [Submodule.annihilator_top, Ideal.annihilator_quotient] using
    hP.annihilator_le
theorem regular_list_at_associatedPrime
    (rs : List R) (hreg : IsRegular R rs)
    (hP : IsAssociatedPrime P (R ⧸ Ideal.ofList rs)) :
    IsRegular L (rs.map (algebraMap R L)) := by
  let : Module.Flat R L := IsLocalization.flat L P.primeCompl
  apply regular_map_of_flat_of_mem_maximalIdeal rs hreg
  intro r hr
  have hmem := ideal_le_of_quotient_associatedPrime P (Ideal.ofList rs) hP
    (Ideal.subset_span hr)
  change r ∈ (maximalIdeal L).under R
  rwa [IsLocalization.AtPrime.under_maximalIdeal L P]
end LocalQuotient
variable {R : Type u} [CommRing R]
variable (L : Type u) [CommRing L] [Algebra R L] [IsNoetherianRing L]
variable (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime L P]
variable [IsLocalRing L]
theorem regular_pair_localized_ext_obstruction (f g : R)
    (hreg : IsRegular R [f, g])
    (hP : IsAssociatedPrime P (R ⧸ Ideal.ofList [f, g])) :
    ∃ i : ℕ, i ≤ 2 ∧ ¬ Subsingleton
      (CategoryTheory.Abelian.Ext
        (ModuleCat.of L (L ⧸ maximalIdeal L)) (ModuleCat.of L L) i) := by
  have hr := regular_list_at_associatedPrime L P [f, g] hreg hP
  have ha := associatedPrime_quotient_atPrime L P (Ideal.ofList [f, g]) hP
  rw [Ideal.map_ofList] at ha
  simp only [List.map_cons, List.map_nil] at hr ha
  exact PiExponentJets.W18.regular_pair_associatedPrime_ext_obstruction
    (algebraMap R L f) (algebraMap R L g) hr (maximalIdeal L) ha
end PiExponentSiegel.W58
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHypersurfaceDimension
noncomputable section
namespace OAI
namespace PiExponentJets.W24
open scoped nonZeroDivisors
section QuotientDimension
variable {R : Type*} [CommRing R]
theorem proper_prime_cut_dimension_succ_le
    (P Q : Ideal R) [P.IsPrime] (f : R)
    (hfP : f ∉ P) (hPQ : P ≤ Q) (hfQ : f ∈ Q) :
    ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim (R ⧸ P) := by
  let g : (R ⧸ P) →+* (R ⧸ Q) := Ideal.Quotient.factor hPQ
  have hf0 : Ideal.Quotient.mk P f ≠ 0 := by
    exact fun h => hfP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hreg : Ideal.Quotient.mk P f ∈ (R ⧸ P)⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hf0
  apply ringKrullDim_succ_le_of_surjective g (Ideal.Quotient.factor_surjective hPQ) hreg
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hfQ
theorem proper_prime_cut_dimension_le
    (P Q : Ideal R) [P.IsPrime] (f : R)
    (hfP : f ∉ P) (hPQ : P ≤ Q) (hfQ : f ∈ Q)
    (s : ℕ) (hdim : ringKrullDim (R ⧸ P) = (s : WithBot ℕ∞) + 2) :
    ringKrullDim (R ⧸ Q) ≤ (s : WithBot ℕ∞) + 1 := by
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  have h := proper_prime_cut_dimension_succ_le P Q f hfP hPQ hfQ
  simpa only [hdim, add_assoc, one_add_one_eq_two] using h
end QuotientDimension
variable {R : Type*} [CommRing R] [IsNoetherianRing R]
theorem proper_prime_cut_relative_height_eq_one
    (P Q : Ideal R) [P.IsPrime] (f : R) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) :
    (Q.map (Ideal.Quotient.mk P)).height = 1 := by
  have : Q.IsPrime := hQ.1.1
  have hPQ : P ≤ Q := le_sup_left.trans hQ.1.2
  have hfQ : f ∈ Q :=
    (Ideal.span_singleton_le_iff_mem Q).mp (le_sup_right.trans hQ.1.2)
  have : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rwa [Ideal.mk_ker])
  have hne : Q.map (Ideal.Quotient.mk P) ≠ ⊥ := by
    intro h
    have hQP : Q ≤ P := by
      simpa only [Ideal.mk_ker] using
        (Ideal.map_eq_bot_iff_le_ker (Ideal.Quotient.mk P)).mp h
    exact hfP (hQP hfQ)
  have hlo : 1 ≤ (Q.map (Ideal.Quotient.mk P)).height := by
    have hlt : (⊥ : Ideal (R ⧸ P)) < Q.map (Ideal.Quotient.mk P) :=
      bot_lt_iff_ne_bot.mpr hne
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    simpa only [Ideal.height_bot, zero_add] using h
  exact le_antisymm (Ideal.map_height_le_one_of_mem_minimalPrimes hQ) hlo
theorem proper_prime_cut_relative_local_dimension
    (P Q : Ideal R) [P.IsPrime] (f : R) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) :
    letI : Q.IsPrime := hQ.1.1
    letI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact le_sup_left.trans hQ.1.2)
    ringKrullDim (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))) = 1 := by
  let : Q.IsPrime := hQ.1.1
  let : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact le_sup_left.trans hQ.1.2)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
      (Q.map (Ideal.Quotient.mk P))
      (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))),
    proper_prime_cut_relative_height_eq_one P Q f hfP hQ]
  rfl
omit [IsNoetherianRing R] in
theorem minimal_proper_prime_cut_dimension_le
    (P Q : Ideal R) [P.IsPrime] (f : R) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (s : ℕ) (hdim : ringKrullDim (R ⧸ P) = (s : WithBot ℕ∞) + 2) :
    ringKrullDim (R ⧸ Q) ≤ (s : WithBot ℕ∞) + 1 :=
  proper_prime_cut_dimension_le P Q f hfP (le_sup_left.trans hQ.1.2)
    ((Ideal.span_singleton_le_iff_mem Q).mp (le_sup_right.trans hQ.1.2)) s hdim
end PiExponentJets.W24
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizationQuotientParameters
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentSiegel.W23
variable {A : Type*} [CommRing A]
def quotientParameterPrime (I m : Ideal A) (_hI : I ≤ m) : Ideal (A ⧸ I) :=
  m.map (Ideal.Quotient.mk I)
instance quotientParameterPrime_isPrime (I m : Ideal A) [m.IsPrime] (hI : I ≤ m) :
    (quotientParameterPrime I m hI).IsPrime :=
  Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk I) (I := m)
    Ideal.Quotient.mk_surjective
    (by simpa only [Ideal.mk_ker] using hI)
instance quotientParameterPrime_isMaximal (I m : Ideal A) [m.IsMaximal] (hI : I ≤ m) :
    (quotientParameterPrime I m hI).IsMaximal :=
  Ideal.IsMaximal.map_of_surjective_of_ker_le (f := Ideal.Quotient.mk I) (m := m)
    Ideal.Quotient.mk_surjective
    (by simpa only [Ideal.mk_ker] using hI)
@[simp] theorem mem_quotientParameterPrime_mk (I m : Ideal A) (hI : I ≤ m) (a : A) :
    Ideal.Quotient.mk I a ∈ quotientParameterPrime I m hI ↔ a ∈ m :=
  Ideal.mem_quotient_iff_mem hI
def parameterLocalizedIdeal (I m : Ideal A) [m.IsPrime] :
    Ideal (Localization.AtPrime m) :=
  I.map (algebraMap A (Localization.AtPrime m))
variable (I m : Ideal A) [m.IsPrime] (hI : I ≤ m)
def parameterLocalizationMap :
    Localization.AtPrime m →+* Localization.AtPrime (quotientParameterPrime I m hI) :=
  IsLocalization.map (Localization.AtPrime (quotientParameterPrime I m hI))
    (Ideal.Quotient.mk I) (M := m.primeCompl)
    (S := Localization.AtPrime m)
    (T := (quotientParameterPrime I m hI).primeCompl) (by
      intro a ha
      change Ideal.Quotient.mk I a ∉ quotientParameterPrime I m hI
      exact fun h => ha ((mem_quotientParameterPrime_mk I m hI a).mp h))
@[simp] theorem parameterLocalizationMap_algebraMap (a : A) :
    parameterLocalizationMap I m hI (algebraMap A (Localization.AtPrime m) a) =
      algebraMap (A ⧸ I) (Localization.AtPrime (quotientParameterPrime I m hI))
        (Ideal.Quotient.mk I a) :=
  IsLocalization.map_eq _ a
theorem parameterLocalizedIdeal_le_ker :
    parameterLocalizedIdeal I m ≤ RingHom.ker (parameterLocalizationMap I m hI) := by
  rw [parameterLocalizedIdeal, Ideal.map_le_iff_le_comap]
  intro a ha
  change parameterLocalizationMap I m hI (algebraMap A (Localization.AtPrime m) a) = 0
  rw [parameterLocalizationMap_algebraMap,
    (Ideal.Quotient.eq_zero_iff_mem).mpr ha, map_zero]
def parameterLocalQuotientForward :
    (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) →+*
      Localization.AtPrime (quotientParameterPrime I m hI) :=
  Ideal.Quotient.lift _ (parameterLocalizationMap I m hI)
    (fun x hx => (RingHom.mem_ker (f := parameterLocalizationMap I m hI) (r := x)).mp
      (parameterLocalizedIdeal_le_ker I m hI hx))
@[simp] theorem parameterLocalQuotientForward_mk (x : Localization.AtPrime m) :
    parameterLocalQuotientForward I m hI (Ideal.Quotient.mk _ x) =
      parameterLocalizationMap I m hI x := rfl
def parameterQuotientToLocalQuotient :
    (A ⧸ I) →+* (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) :=
  Ideal.Quotient.lift I
    ((Ideal.Quotient.mk (parameterLocalizedIdeal I m)).comp
      (algebraMap A (Localization.AtPrime m)))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
@[simp] theorem parameterQuotientToLocalQuotient_mk (a : A) :
    parameterQuotientToLocalQuotient I m (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (parameterLocalizedIdeal I m)
        (algebraMap A (Localization.AtPrime m) a) := rfl
theorem parameterQuotientToLocalQuotient_units
    (s : (quotientParameterPrime I m hI).primeCompl) :
    IsUnit (parameterQuotientToLocalQuotient I m (s : A ⧸ I)) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (s : A ⧸ I)
  have ham : a ∉ m := by
    intro ham
    apply s.property
    change (s : A ⧸ I) ∈ m.map (Ideal.Quotient.mk I)
    rw [← ha]
    exact Ideal.mem_map_of_mem _ ham
  rw [← ha, parameterQuotientToLocalQuotient_mk]
  exact (IsLocalization.map_units (Localization.AtPrime m) (⟨a, ham⟩ : m.primeCompl)).map
    (Ideal.Quotient.mk (parameterLocalizedIdeal I m))
def parameterLocalQuotientReverse :
    Localization.AtPrime (quotientParameterPrime I m hI) →+*
      (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) :=
  IsLocalization.lift (M := (quotientParameterPrime I m hI).primeCompl)
    (S := Localization.AtPrime (quotientParameterPrime I m hI))
    (parameterQuotientToLocalQuotient_units I m hI)
@[simp] theorem parameterLocalQuotientReverse_algebraMap (x : A ⧸ I) :
    parameterLocalQuotientReverse I m hI
      (algebraMap (A ⧸ I) (Localization.AtPrime (quotientParameterPrime I m hI)) x) =
      parameterQuotientToLocalQuotient I m x :=
  IsLocalization.lift_eq _ x
theorem parameterLocalQuotient_reverse_forward :
    (parameterLocalQuotientReverse I m hI).comp (parameterLocalQuotientForward I m hI) =
      RingHom.id (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext m.primeCompl
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, RingHom.id_apply, parameterLocalQuotientForward_mk,
    parameterLocalizationMap_algebraMap, parameterLocalQuotientReverse_algebraMap,
    parameterQuotientToLocalQuotient_mk]
theorem parameterLocalQuotient_forward_reverse :
    (parameterLocalQuotientForward I m hI).comp (parameterLocalQuotientReverse I m hI) =
      RingHom.id (Localization.AtPrime (quotientParameterPrime I m hI)) := by
  apply IsLocalization.ringHom_ext (quotientParameterPrime I m hI).primeCompl
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, RingHom.id_apply, parameterLocalQuotientReverse_algebraMap,
    parameterQuotientToLocalQuotient_mk, parameterLocalQuotientForward_mk,
    parameterLocalizationMap_algebraMap]
def localizationQuotientParametersEquiv :
    (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) ≃+*
      Localization.AtPrime (quotientParameterPrime I m hI) where
  toFun := parameterLocalQuotientForward I m hI
  invFun := parameterLocalQuotientReverse I m hI
  left_inv x := RingHom.congr_fun (parameterLocalQuotient_reverse_forward I m hI) x
  right_inv x := RingHom.congr_fun (parameterLocalQuotient_forward_reverse I m hI) x
  map_mul' := (parameterLocalQuotientForward I m hI).map_mul
  map_add' := (parameterLocalQuotientForward I m hI).map_add
@[simp] theorem localizationQuotientParametersEquiv_mk_algebraMap (a : A) :
    localizationQuotientParametersEquiv I m hI
      (Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime m) a)) =
    algebraMap (A ⧸ I) (Localization.AtPrime (quotientParameterPrime I m hI))
      (Ideal.Quotient.mk I a) :=
  parameterLocalizationMap_algebraMap I m hI a
include hI in
theorem parameterLocalQuotient_isLocalRing :
    IsLocalRing (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) :=
  (localizationQuotientParametersEquiv I m hI).symm.isLocalRing
theorem localizationQuotientParametersEquiv_maximalIdeal :
    letI := parameterLocalQuotient_isLocalRing I m hI
    (IsLocalRing.maximalIdeal (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m)).map
      (localizationQuotientParametersEquiv I m hI).toRingHom =
      IsLocalRing.maximalIdeal (Localization.AtPrime (quotientParameterPrime I m hI)) := by
  let := parameterLocalQuotient_isLocalRing I m hI
  exact IsLocalRing.map_ringEquiv_maximalIdeal (localizationQuotientParametersEquiv I m hI)
def localizationQuotientParametersResidueEquiv :
    letI := parameterLocalQuotient_isLocalRing I m hI
    IsLocalRing.ResidueField (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime (quotientParameterPrime I m hI)) := by
  letI := parameterLocalQuotient_isLocalRing I m hI
  exact IsLocalRing.ResidueField.mapEquiv (localizationQuotientParametersEquiv I m hI)
theorem localizationQuotientParametersResidueEquiv_residue
    (x : Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) :
    letI := parameterLocalQuotient_isLocalRing I m hI
    localizationQuotientParametersResidueEquiv I m hI (IsLocalRing.residue _ x) =
      IsLocalRing.residue _ (localizationQuotientParametersEquiv I m hI x) := by
  let := parameterLocalQuotient_isLocalRing I m hI
  let : IsLocalHom (localizationQuotientParametersEquiv I m hI).toRingHom :=
    IsLocalHom.of_surjective (localizationQuotientParametersEquiv I m hI).toRingHom
      (localizationQuotientParametersEquiv I m hI).surjective
  exact IsLocalRing.ResidueField.map_residue
    (localizationQuotientParametersEquiv I m hI).toRingHom x
theorem parameterLocalizedIdeal_span_singleton (x : A) :
    parameterLocalizedIdeal (Ideal.span {x}) m =
      Ideal.span {algebraMap A (Localization.AtPrime m) x} := by
  simp only [parameterLocalizedIdeal, Ideal.map_span, Set.image_singleton]
variable {B : Type*} [CommRing B]
local instance parameterEquivImage_isPrime (e : A ≃+* B) (P : Ideal A) [P.IsPrime] :
    (P.map e.toRingHom).IsPrime :=
  Ideal.map_isPrime_of_equiv e
theorem atPrimeImage_comap (e : A ≃+* B) (P : Ideal A) :
    P = (P.map e.toRingHom).comap e.toRingHom := by
  ext a
  change a ∈ P ↔ e a ∈ P.map e.toRingHom
  exact Ideal.apply_mem_of_equiv_iff.symm
def atPrimeEquivOfRingEquiv (e : A ≃+* B) (P : Ideal A) [P.IsPrime] :
    Localization.AtPrime P ≃+* Localization.AtPrime (P.map e.toRingHom) :=
  PiExponentJets.W22.primeLocalizationEquiv e P (P.map e.toRingHom)
    (atPrimeImage_comap e P)
@[simp] theorem atPrimeEquivOfRingEquiv_algebraMap
    (e : A ≃+* B) (P : Ideal A) [P.IsPrime] (a : A) :
    atPrimeEquivOfRingEquiv e P (algebraMap A (Localization.AtPrime P) a) =
      algebraMap B (Localization.AtPrime (P.map e.toRingHom)) (e a) :=
  IsLocalization.ringEquivOfRingEquiv_eq
    (PiExponentJets.W22.primeCompl_map_eq_of_comap e P (P.map e.toRingHom)
      (atPrimeImage_comap e P)) a
def localizationQuotientParametersEquivTrans (e : (A ⧸ I) ≃+* B) :
    (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) ≃+*
      Localization.AtPrime ((quotientParameterPrime I m hI).map e.toRingHom) :=
  (localizationQuotientParametersEquiv I m hI).trans
    (atPrimeEquivOfRingEquiv e (quotientParameterPrime I m hI))
@[simp] theorem localizationQuotientParametersEquivTrans_mk_algebraMap
    (e : (A ⧸ I) ≃+* B) (a : A) :
    localizationQuotientParametersEquivTrans I m hI e
      (Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime m) a)) =
      algebraMap B
        (Localization.AtPrime ((quotientParameterPrime I m hI).map e.toRingHom))
        (e (Ideal.Quotient.mk I a)) := by
  simp only [localizationQuotientParametersEquivTrans, RingEquiv.trans_apply,
    localizationQuotientParametersEquiv_mk_algebraMap, atPrimeEquivOfRingEquiv_algebraMap]
end PiExponentSiegel.W23
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.QuotientLocalizedLength
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentSiegel.W23
theorem intrinsic_length_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Module.length R R = Module.length S S := by
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : R →ₛₗ[e.toRingHom] S :=
    { toFun := e
      map_add' := e.map_add'
      map_smul' := by
        intro r x
        exact e.map_mul' r x }
  exact PiExponentJets.W22.length_eq_of_semilinear_bijective
    e.toRingHom f e.bijective
theorem quotient_module_length_eq_intrinsic {R : Type*} [CommRing R] (I : Ideal R) :
    Module.length R (R ⧸ I) = Module.length (R ⧸ I) (R ⧸ I) := by
  have hq : Function.Surjective (algebraMap R (R ⧸ I)) := Ideal.Quotient.mk_surjective
  exact Module.length_eq_of_surjective (M := R ⧸ I) hq
variable {A : Type*} [CommRing A] (I P : Ideal A) [P.IsPrime] (hI : I ≤ P)
theorem parameterLocalizationMap_surjective :
    Function.Surjective (parameterLocalizationMap I P hI) := by
  intro y
  obtain ⟨x, hx⟩ := (localizationQuotientParametersEquiv I P hI).surjective y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨z, hx⟩
theorem quotient_localized_length_eq :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P) =
    Module.length (Localization.AtPrime (quotientParameterPrime I P hI))
      (Localization.AtPrime (quotientParameterPrime I P hI)) := by
  calc
    Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P) =
      Module.length (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P)
        (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P) :=
      quotient_module_length_eq_intrinsic (parameterLocalizedIdeal I P)
    _ = Module.length (Localization.AtPrime (quotientParameterPrime I P hI))
        (Localization.AtPrime (quotientParameterPrime I P hI)) :=
      intrinsic_length_eq_of_ringEquiv (localizationQuotientParametersEquiv I P hI)
theorem quotient_localized_length_eq_explicit :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))) =
    Module.length (Localization.AtPrime (quotientParameterPrime I P hI))
      (Localization.AtPrime (quotientParameterPrime I P hI)) :=
  quotient_localized_length_eq I P hI
end PiExponentSiegel.W23
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeResidueAlgebraEquiv
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
variable {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
variable [Algebra K R] [Algebra K S]
variable (e : R ≃ₐ[K] S) (P : Ideal R) [P.IsPrime]
instance primeResidueImage_isPrime : (P.map e.toRingHom).IsPrime :=
  Ideal.map_isPrime_of_equiv e
def primeResidueRingEquiv : P.ResidueField ≃+* (P.map e.toRingHom).ResidueField :=
  IsLocalRing.ResidueField.mapEquiv
    (PiExponentSiegel.W23.atPrimeEquivOfRingEquiv e.toRingEquiv P)
@[simp] theorem primeResidueRingEquiv_algebraMap (r : R) :
    primeResidueRingEquiv e P (algebraMap R P.ResidueField r) =
      algebraMap S (P.map e.toRingHom).ResidueField (e r) := by
  change IsLocalRing.residue (Localization.AtPrime (P.map e.toRingHom))
      (PiExponentSiegel.W23.atPrimeEquivOfRingEquiv e.toRingEquiv P
        (algebraMap R (Localization.AtPrime P) r)) =
    IsLocalRing.residue (Localization.AtPrime (P.map e.toRingHom))
      (algebraMap S (Localization.AtPrime (P.map e.toRingHom)) (e r))
  exact congrArg (IsLocalRing.residue (Localization.AtPrime (P.map e.toRingHom)))
    (PiExponentSiegel.W23.atPrimeEquivOfRingEquiv_algebraMap e.toRingEquiv P r)
def primeResidueAlgEquiv : P.ResidueField ≃ₐ[K] (P.map e.toRingHom).ResidueField where
  __ := primeResidueRingEquiv e P
  commutes' a := by
    change primeResidueRingEquiv e P (algebraMap K P.ResidueField a) = _
    rw [IsScalarTower.algebraMap_apply K R P.ResidueField,
      primeResidueRingEquiv_algebraMap, e.commutes]
    exact (IsScalarTower.algebraMap_apply K S (P.map e.toRingHom).ResidueField a).symm
@[simp] theorem primeResidueAlgEquiv_algebraMap (r : R) :
    primeResidueAlgEquiv e P (algebraMap R P.ResidueField r) =
      algebraMap S (P.map e.toRingHom).ResidueField (e r) :=
  primeResidueRingEquiv_algebraMap e P r
theorem primeResidueAlgEquiv_transcendenceBasis {ι : Type*} (x : ι → P.ResidueField)
    (hx : IsTranscendenceBasis K x) :
    IsTranscendenceBasis K (fun i => primeResidueAlgEquiv e P (x i)) :=
  (primeResidueAlgEquiv e P).isTranscendenceBasis hx
end PiExponentJets.PolynomialLocalResidueResolution
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalPrimeTower
noncomputable section
namespace OAI
namespace PiExponentJets.W22
variable {A : Type*} [CommRing A]
noncomputable def localPrimeTowerEquiv
    (Q : Ideal A) [Q.IsPrime] (p : Ideal (Localization.AtPrime Q)) [p.IsPrime] :
    Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q))) ≃ₐ[A]
      Localization.AtPrime p :=
  IsLocalization.localizationLocalizationAtPrimeIsoLocalization Q.primeCompl p
@[simp] theorem localPrimeTowerEquiv_algebraMap
    (Q : Ideal A) [Q.IsPrime] (p : Ideal (Localization.AtPrime Q)) [p.IsPrime] (a : A) :
    localPrimeTowerEquiv Q p
      (algebraMap A (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q)))) a) =
      algebraMap A (Localization.AtPrime p) a :=
  (localPrimeTowerEquiv Q p).commutes a
theorem localPrimeTower_map_ideal
    (Q : Ideal A) [Q.IsPrime] (p : Ideal (Localization.AtPrime Q)) [p.IsPrime] (I : Ideal A) :
    (I.map (algebraMap A (Localization.AtPrime Q))).map
      (algebraMap (Localization.AtPrime Q) (Localization.AtPrime p)) =
    (I.map (algebraMap A
      (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q)))))).map
        (localPrimeTowerEquiv Q p).toRingEquiv.toRingHom := by
  have he : (localPrimeTowerEquiv Q p).toRingEquiv.toRingHom.comp
      (algebraMap A (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q))))) =
      algebraMap A (Localization.AtPrime p) := by
    ext a
    exact localPrimeTowerEquiv_algebraMap Q p a
  rw [Ideal.map_map, Ideal.map_map, he,
    ← IsScalarTower.algebraMap_eq A (Localization.AtPrime Q) (Localization.AtPrime p)]
theorem localPrimeTower_quotient_length
    (Q : Ideal A) [Q.IsPrime] (p : Ideal (Localization.AtPrime Q)) [p.IsPrime] (I : Ideal A) :
    Module.length (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q))))
      (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q))) ⧸
        I.map (algebraMap A
          (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q)))))) =
    Module.length (Localization.AtPrime p)
      (Localization.AtPrime p ⧸ (I.map (algebraMap A (Localization.AtPrime Q))).map
        (algebraMap (Localization.AtPrime Q) (Localization.AtPrime p))) :=
  quotient_length_eq_of_ringEquiv (localPrimeTowerEquiv Q p).toRingEquiv _ _
    (localPrimeTower_map_ideal Q p I)
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedMinimalPrimeFamily
noncomputable section
namespace OAI
namespace PiExponentJets.W22
variable {A : Type*} [CommRing A]
def MinimalParentsBelow (I Q : Ideal A) := {P : Ideal A // P ∈ I.minimalPrimes ∧ P ≤ Q}
noncomputable instance minimalParentsBelow_fintype [IsNoetherianRing A] (I Q : Ideal A) :
    Fintype (MinimalParentsBelow I Q) := by
  have hfinite : {P : Ideal A | P ∈ I.minimalPrimes ∧ P ≤ Q}.Finite :=
    (I.finite_minimalPrimes_of_isNoetherianRing A).subset (fun _ h => h.1)
  exact hfinite.fintype
instance {I Q : Ideal A} (P : MinimalParentsBelow I Q) : P.val.IsPrime := P.property.1.1.1
noncomputable def localizedMinimalPrimesEquiv (I Q : Ideal A) [Q.IsPrime] :
    (I.map (algebraMap A (Localization.AtPrime Q))).minimalPrimes ≃ MinimalParentsBelow I Q := by
  classical
  let L := Localization.AtPrime Q
  let e := IsLocalization.AtPrime.orderIsoOfPrime L Q
  let f : (I.map (algebraMap A L)).minimalPrimes → MinimalParentsBelow I Q := fun p =>
    ⟨p.val.comap (algebraMap A L), by
      have hmin : p.val.comap (algebraMap A L) ∈ I.minimalPrimes :=
        (Set.ext_iff.mp (IsLocalization.minimalPrimes_map Q.primeCompl L I) p.val).mp p.property
      exact ⟨hmin, (e ⟨p.val, p.property.1.1⟩).property.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    apply Subtype.ext
    apply (IsLocalization.orderEmbedding Q.primeCompl L).injective
    exact congrArg Subtype.val h
  · intro P
    let p := e.symm ⟨P.val, P.property.1.1.1, P.property.2⟩
    have heq : p.val.comap (algebraMap A L) = P.val :=
      congrArg Subtype.val (e.apply_symm_apply ⟨P.val, P.property.1.1.1, P.property.2⟩)
    have hp : p.val ∈ (I.map (algebraMap A L)).minimalPrimes := by
      rw [IsLocalization.minimalPrimes_map Q.primeCompl L I]
      change p.val.comap (algebraMap A L) ∈ I.minimalPrimes
      rw [heq]
      exact P.property.1
    exact ⟨⟨p.val, hp⟩, Subtype.ext heq⟩
@[simp] theorem localizedMinimalPrimesEquiv_apply
    (I Q : Ideal A) [Q.IsPrime]
    (p : (I.map (algebraMap A (Localization.AtPrime Q))).minimalPrimes) :
    (localizedMinimalPrimesEquiv I Q p).val =
      p.val.comap (algebraMap A (Localization.AtPrime Q)) := rfl
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceResolution
noncomputable section
namespace OAI
namespace PiExponentSiegelAux.W30
variable {R X Y Z W Q : Type*} [CommRing R]
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable [AddCommGroup W] [AddCommGroup Q]
variable [Module R X] [Module R Y] [Module R Z] [Module R W] [Module R Q]
def coneDifferential (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (r : R) :
    (X × Y) →ₗ[R] (Y × Z) :=
  ((f.comp (LinearMap.fst R X Y)) + r • LinearMap.snd R X Y).prod
    (-(g.comp (LinearMap.snd R X Y)))
@[simp] theorem coneDifferential_apply (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (r : R) (x : X) (y : Y) :
    coneDifferential f g r (x, y) = (f x + r • y, -g y) := rfl
def coneBottom (g : Y →ₗ[R] Z) (r : R) : (Y × Z) →ₗ[R] Z :=
  g.comp (LinearMap.fst R Y Z) + r • LinearMap.snd R Y Z
@[simp] theorem coneBottom_apply (g : Y →ₗ[R] Z) (r : R) (y : Y) (z : Z) :
    coneBottom g r (y, z) = g y + r • z := rfl
lemma comp_zero_of_range_eq_ker (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : LinearMap.range f = LinearMap.ker g) : g.comp f = 0 := by
  apply LinearMap.ext
  intro x
  change g (f x) = 0
  apply LinearMap.mem_ker.mp
  rw [← h]
  exact LinearMap.mem_range_self f x
theorem coneDifferential_comp (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Z →ₗ[R] W) (r : R) (hgf : g.comp f = 0) (hhg : h.comp g = 0) :
    (coneDifferential g h r).comp (coneDifferential f g r) = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change g (f x.1 + r • x.2) + r • (-g x.2) = 0
    have hz : g (f x.1) = 0 := LinearMap.congr_fun hgf x.1
    simp [map_add, map_smul, hz]
  · change -h (-g x.2) = 0
    have hz : h (g x.2) = 0 := LinearMap.congr_fun hhg x.2
    simp [hz]
theorem coneDifferential_exact (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Z →ₗ[R] W) (r : R)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hgh : LinearMap.range g = LinearMap.ker h) :
    LinearMap.range (coneDifferential f g r) =
      LinearMap.ker (coneDifferential g h r) := by
  ext yz
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨xy, rfl⟩
    exact LinearMap.congr_fun
      (coneDifferential_comp f g h r (comp_zero_of_range_eq_ker f g hfg)
        (comp_zero_of_range_eq_ker g h hgh)) xy
  · intro hyz
    have hfirst : g yz.1 + r • yz.2 = 0 := congrArg Prod.fst hyz
    have hsecond : h yz.2 = 0 := by
      have hn : -h yz.2 = 0 := congrArg Prod.snd hyz
      exact neg_eq_zero.mp hn
    have hzrange : yz.2 ∈ LinearMap.range g := by
      rw [hgh]
      exact hsecond
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hzrange
    have hcycle : g (yz.1 + r • t) = 0 := by
      simpa only [map_add, map_smul, ht] using hfirst
    have hyrange : yz.1 + r • t ∈ LinearMap.range f := by
      rw [hfg]
      exact hcycle
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hyrange
    refine ⟨(x, -t), ?_⟩
    apply Prod.ext
    · change f x + r • (-t) = yz.1
      rw [hx, smul_neg]
      abel
    · change -g (-t) = yz.2
      simp [ht]
theorem coneBottom_exact (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (π : Z →ₗ[R] Q) (r : R)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hgπ : LinearMap.range g = LinearMap.ker π)
    (hr : IsSMulRegular Q r) :
    LinearMap.range (coneDifferential f g r) = LinearMap.ker (coneBottom g r) := by
  ext yz
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    have hz : g (f x) = 0 := LinearMap.congr_fun (comp_zero_of_range_eq_ker f g hfg) x
    change g (f x + r • y) + r • (-g y) = 0
    simp [map_add, map_smul, hz]
  · intro hyz
    have hfirst : g yz.1 + r • yz.2 = 0 := hyz
    have hπg : π (g yz.1) = 0 :=
      LinearMap.congr_fun (comp_zero_of_range_eq_ker g π hgπ) yz.1
    have hrπ : r • π yz.2 = 0 := by
      have heq := congrArg π hfirst
      simpa only [map_add, map_smul, hπg, zero_add, map_zero] using heq
    have hz : π yz.2 = 0 := hr (by simpa only [smul_zero] using hrπ)
    have hzrange : yz.2 ∈ LinearMap.range g := by
      rw [hgπ]
      exact hz
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hzrange
    have hcycle : g (yz.1 + r • t) = 0 := by
      simpa only [map_add, map_smul, ht] using hfirst
    have hyrange : yz.1 + r • t ∈ LinearMap.range f := by
      rw [hfg]
      exact hcycle
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hyrange
    refine ⟨(x, -t), ?_⟩
    apply Prod.ext
    · change f x + r • (-t) = yz.1
      rw [hx, smul_neg]
      abel
    · change -g (-t) = yz.2
      simp [ht]
end PiExponentSiegelAux.W30
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.ConeQuotientAugmentation
noncomputable section
namespace OAI
namespace PiExponentSiegelAux.W30
open scoped Pointwise
variable {R Y Z Q : Type*} [CommRing R] [AddCommGroup Y] [AddCommGroup Z]
  [AddCommGroup Q] [Module R Y] [Module R Z] [Module R Q]
def coneQuotientAugmentation (π : Z →ₗ[R] Q) (r : R) : Z →ₗ[R] QuotSMulTop r Q :=
  (r • (⊤ : Submodule R Q)).mkQ.comp π
theorem coneQuotientAugmentation_exact (g : Y →ₗ[R] Z) (π : Z →ₗ[R] Q) (r : R)
    (hπ : Function.Surjective π) (hg : LinearMap.range g = LinearMap.ker π) :
    LinearMap.range (coneBottom g r) = LinearMap.ker (coneQuotientAugmentation π r) := by
  ext z
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨y, w⟩, rfl⟩
    have hz : π (g y) = 0 := LinearMap.congr_fun (comp_zero_of_range_eq_ker g π hg) y
    change (Submodule.Quotient.mk (π (g y + r • w)) : QuotSMulTop r Q) = 0
    apply (Submodule.Quotient.mk_eq_zero (r • (⊤ : Submodule R Q))).mpr
    simp only [map_add, map_smul, hz, zero_add]
    exact Submodule.smul_mem_pointwise_smul (π w) r ⊤ (Submodule.mem_top)
  · intro hz
    have hmem : π z ∈ r • (⊤ : Submodule R Q) :=
      (Submodule.Quotient.mk_eq_zero (r • (⊤ : Submodule R Q))).mp hz
    obtain ⟨q, _, hq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
    obtain ⟨w, hw⟩ := hπ q
    have hcycle : π (z - r • w) = 0 := by
      simp only [map_sub, map_smul, hw, hq, sub_self]
    have hrange : z - r • w ∈ LinearMap.range g := by
      rw [hg]
      exact hcycle
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hrange
    refine ⟨(y, w), ?_⟩
    change g y + r • w = z
    rw [hy]
    abel
theorem coneQuotientAugmentation_surjective (π : Z →ₗ[R] Q) (r : R)
    (hπ : Function.Surjective π) : Function.Surjective (coneQuotientAugmentation π r) :=
  (Submodule.mkQ_surjective _).comp hπ
end PiExponentSiegelAux.W30
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.ConeComplex
noncomputable section
namespace OAI
namespace PiExponentSiegelAux.W30
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]
lemma coneBottom_comp {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (r : R) (hgf : g.comp f = 0) :
    (coneBottom g r).comp (coneDifferential f g r) = 0 := by
  apply LinearMap.ext
  intro xy
  have hz : g (f xy.1) = 0 := LinearMap.congr_fun hgf xy.1
  change g (f xy.1 + r • xy.2) + r • (-g xy.2) = 0
  simp [map_add, map_smul, hz]
def scalarConeObject (C : ChainComplex (ModuleCat.{u} R) ℕ) : ℕ → ModuleCat.{u} R
  | 0 => C.X 0
  | n + 1 => ModuleCat.of R (C.X (n + 1) × C.X n)
def scalarConeMap (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) :
    ∀ n, scalarConeObject C (n + 1) ⟶ scalarConeObject C n
  | 0 => ModuleCat.ofHom (coneBottom (C.d 1 0).hom r)
  | n + 1 => ModuleCat.ofHom
      (coneDifferential (C.d (n + 2) (n + 1)).hom (C.d (n + 1) n).hom r)
lemma chain_linear_comp_zero (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (C.d (n + 1) n).hom.comp (C.d (n + 2) (n + 1)).hom = 0 := by
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero] using
    congrArg (fun f => f.hom) (C.d_comp_d (n + 2) (n + 1) n)
theorem scalarConeMap_comp (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) (n : ℕ) :
    scalarConeMap C r (n + 1) ≫ scalarConeMap C r n = 0 := by
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    exact coneBottom_comp _ _ r (chain_linear_comp_zero C 0)
  | succ n =>
    apply ModuleCat.hom_ext
    exact coneDifferential_comp _ _ _ r
      (chain_linear_comp_zero C (n + 1)) (chain_linear_comp_zero C n)
def scalarConeComplex (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (scalarConeObject C) (scalarConeMap C r) (scalarConeMap_comp C r)
theorem scalarCone_interior_exact (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R)
    (n : ℕ)
    (hnext : LinearMap.range (C.d (n + 3) (n + 2)).hom =
      LinearMap.ker (C.d (n + 2) (n + 1)).hom)
    (hprev : LinearMap.range (C.d (n + 2) (n + 1)).hom =
      LinearMap.ker (C.d (n + 1) n).hom) :
    LinearMap.range (scalarConeMap C r (n + 2)).hom =
      LinearMap.ker (scalarConeMap C r (n + 1)).hom :=
  coneDifferential_exact _ _ _ r hnext hprev
end PiExponentSiegelAux.W30
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulFiniteFree
noncomputable section
namespace OAI
namespace PiExponentSiegelAux.W30
universe u
variable {R : Type u} [CommRing R]
def emptyKoszulObject : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R R
  | _ + 1 => ModuleCat.of R (Fin 0 → R)
def emptyKoszulComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of emptyKoszulObject (fun _ => 0) (fun _ => by simp)
def iterateScalarCones (C : ChainComplex (ModuleCat.{u} R) ℕ) :
    List R → ChainComplex (ModuleCat.{u} R) ℕ
  | [] => C
  | r :: rs => iterateScalarCones (scalarConeComplex C r) rs
def regularSequenceComplex (rs : List R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  iterateScalarCones emptyKoszulComplex rs
lemma scalarCone_free (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R)
    (hfree : ∀ n, Module.Free R (C.X n)) (n : ℕ) :
    Module.Free R ((scalarConeComplex C r).X n) := by
  cases n with
  | zero => exact hfree 0
  | succ n =>
    let := hfree (n + 1)
    let := hfree n
    change Module.Free R (C.X (n + 1) × C.X n)
    infer_instance
lemma scalarCone_finite (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R)
    (hfinite : ∀ n, Module.Finite R (C.X n)) (n : ℕ) :
    Module.Finite R ((scalarConeComplex C r).X n) := by
  cases n with
  | zero => exact hfinite 0
  | succ n =>
    let := hfinite (n + 1)
    let := hfinite n
    change Module.Finite R (C.X (n + 1) × C.X n)
    infer_instance
lemma iterateScalarCones_free (rs : List R) (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (hfree : ∀ n, Module.Free R (C.X n)) (n : ℕ) :
    Module.Free R ((iterateScalarCones C rs).X n) := by
  induction rs generalizing C with
  | nil => exact hfree n
  | cons r rs ih => exact ih (scalarConeComplex C r) (scalarCone_free C r hfree)
lemma iterateScalarCones_finite (rs : List R) (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (hfinite : ∀ n, Module.Finite R (C.X n)) (n : ℕ) :
    Module.Finite R ((iterateScalarCones C rs).X n) := by
  induction rs generalizing C with
  | nil => exact hfinite n
  | cons r rs ih => exact ih (scalarConeComplex C r) (scalarCone_finite C r hfinite)
theorem regularSequenceComplex_free (rs : List R) (n : ℕ) :
    Module.Free R ((regularSequenceComplex rs).X n) := by
  apply iterateScalarCones_free
  intro k
  cases k with
  | zero =>
    change Module.Free R R
    exact Module.Free.self R
  | succ k =>
    change Module.Free R (Fin 0 → R)
    infer_instance
theorem regularSequenceComplex_finite (rs : List R) (n : ℕ) :
    Module.Finite R ((regularSequenceComplex rs).X n) := by
  apply iterateScalarCones_finite
  intro k
  cases k with
  | zero =>
    change Module.Finite R R
    exact Module.Finite.self R
  | succ k =>
    change Module.Finite R (Fin 0 → R)
    infer_instance
end PiExponentSiegelAux.W30
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulBounded
noncomputable section
namespace OAI
namespace PiExponentSiegelAux.W30
universe u
variable {R : Type u} [CommRing R]
lemma scalarCone_bounded (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) (d : ℕ)
    (hbound : ∀ n, d < n → Subsingleton (C.X n)) (n : ℕ) (hn : d + 1 < n) :
    Subsingleton ((scalarConeComplex C r).X n) := by
  cases n with
  | zero => omega
  | succ n =>
    let := hbound n (by omega)
    let := hbound (n + 1) (by omega)
    change Subsingleton (C.X (n + 1) × C.X n)
    infer_instance
lemma iterateScalarCones_bounded (rs : List R) (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (d : ℕ) (hbound : ∀ n, d < n → Subsingleton (C.X n))
    (n : ℕ) (hn : d + rs.length < n) :
    Subsingleton ((iterateScalarCones C rs).X n) := by
  induction rs generalizing C d with
  | nil => exact hbound n (by simpa using hn)
  | cons r rs ih =>
    apply ih (scalarConeComplex C r) (d + 1) (scalarCone_bounded C r d hbound)
    simp only [List.length_cons] at hn
    omega
theorem regularSequenceComplex_bounded (rs : List R) (n : ℕ) (hn : rs.length < n) :
    Subsingleton ((regularSequenceComplex rs).X n) := by
  apply iterateScalarCones_bounded rs emptyKoszulComplex 0 ?_ n (by simpa using hn)
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    change Subsingleton (Fin 0 → R)
    infer_instance
theorem iterateScalarCones_zero (rs : List R) (C : ChainComplex (ModuleCat.{u} R) ℕ) :
    (iterateScalarCones C rs).X 0 = C.X 0 := by
  induction rs generalizing C with
  | nil => rfl
  | cons r rs ih => exact (ih (scalarConeComplex C r)).trans rfl
@[simp] theorem regularSequenceComplex_zero (rs : List R) :
    (regularSequenceComplex rs).X 0 = ModuleCat.of R R :=
  iterateScalarCones_zero rs emptyKoszulComplex
end PiExponentSiegelAux.W30
end OAI
end
