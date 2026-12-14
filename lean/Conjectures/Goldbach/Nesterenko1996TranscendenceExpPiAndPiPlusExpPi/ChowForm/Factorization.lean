import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Intersection

/-!
# Chow Form Resultant Factorization Theorem

Over a char-0 PID `R₀`, for an admissible prime `𝔭 ⊂ R₀[X₀, X₁, X₂, X₃]` of dimension `m' + 1`
and a homogeneous polynomial `Q ∈ R₀[X₀, X₁, X₂, X₃]` of degree `D` with `Q ∉ 𝔭`:
1. `irreducible_dvd_resultant_cases`: every irreducible factor `G` of `resultant h𝔭 hdim hQ_hom`
   in `R1 R₀ (m' + 1)` either lies in `R₀`, divides `chowLead h𝔭 hdim`, or is associated to
   `chowForm h𝔮 hdim_q` for an admissible prime `𝔮` of dimension `m'` with `𝔭 ≤ 𝔮` and `Q ∈ 𝔮`.
2. `resultant_factorization`: UFD decomposition of `resultant h𝔭 hdim hQ_hom` into a nonzero
   constant `C a`, a `u_{j,0}`-independent factor `H_lead`, and a finite product of powers of
   distinct codimension-1 Chow forms `chowForm h𝔮_k hdim_k`, with exact row-degree Bézout and
   (for `R₀ = Polynomial K`) `z`-degree Bézout bounds.
-/

namespace Nesterenko1996.ChowForm

universe u

open MvPolynomial

section IrreducibleFactorCases

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]

omit [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀] in
/-- Scaling the evaluation point of a homogeneous polynomial of degree `d` multiplies the value
by `c ^ d`. -/
private lemma eval₂_smul_of_isHomogeneous {A : Type*} [CommRing A] (f : R₀ →+* A)
    {n d : ℕ} {H : MvPolynomial (Fin n) R₀} (hHd : H.IsHomogeneous d)
    (c : A) (v : Fin n → A) :
    MvPolynomial.eval₂ f (fun k => c * v k) H = c ^ d * MvPolynomial.eval₂ f v H := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ k : Fin n, e k = d := by
    have h1 := hHd (Finsupp.mem_support_iff.mp he)
    have h2 : Finsupp.weight (fun _ : Fin n => (1 : ℕ)) e = ∑ k : Fin n, e k := by
      rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ => by simp)]
      simp
    exact h2.symm.trans h1
  have hprod : (∏ k : Fin n, (c * v k) ^ e k) = c ^ d * ∏ k : Fin n, v k ^ e k := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
/-- If `G : MvPolynomial σ R₀` has positive degree in `p₀` and `Θ : MvPolynomial σ R₀ →+* F` into
a field `F` has kernel `Ideal.span {G}` and is injective on `R₀`, then `{Θ (X q) | q ≠ p₀}` are
`FractionRing R₀`-algebraically independent in `F`. -/
private lemma indep_ne_var_of_ker_span {σ : Type*} [DecidableEq σ] {F : Type*} [Field F]
    {G : MvPolynomial σ R₀} {p₀ : σ} (hp₀ : ∃ e ∈ G.support, 0 < e p₀)
    (Θ : MvPolynomial σ R₀ →+* F) (hker : RingHom.ker Θ = Ideal.span {G})
    (k0F : FractionRing R₀ →+* F)
    (hk0 : ∀ c : R₀, k0F (algebraMap R₀ (FractionRing R₀) c) = Θ (MvPolynomial.C c)) :
    letI : Algebra (FractionRing R₀) F := k0F.toAlgebra
    AlgebraicIndependent (FractionRing R₀) (fun q : {q : σ // q ≠ p₀} => Θ (MvPolynomial.X q.1)) := by
  classical
  let _ : Algebra (FractionRing R₀) F := k0F.toAlgebra
  let _ : Algebra R₀ F := (Θ.comp MvPolynomial.C).toAlgebra
  have : IsScalarTower R₀ (FractionRing R₀) F :=
    IsScalarTower.of_algebraMap_eq fun c => (hk0 c).symm
  refine algebraicIndependent_fractionRing_of_base (F := F) ?_
  rw [algebraicIndependent_iff]
  intro P hP
  let emb : MvPolynomial {q : σ // q ≠ p₀} R₀ →ₐ[R₀] MvPolynomial σ R₀ :=
    MvPolynomial.rename Subtype.val
  have hemb_inj : Function.Injective emb := MvPolynomial.rename_injective Subtype.val Subtype.val_injective
  have hΘ_emb : Θ (emb P) = 0 := by
    have hcomp : Θ.comp emb.toRingHom =
        (MvPolynomial.aeval (R := R₀) (fun q : {q : σ // q ≠ p₀} => Θ (MvPolynomial.X q.1))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        change Θ (MvPolynomial.rename Subtype.val (MvPolynomial.C c)) = Θ (MvPolynomial.C c)
        rw [MvPolynomial.rename_C]
      · intro q
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        change Θ (MvPolynomial.rename Subtype.val (MvPolynomial.X q)) = Θ (MvPolynomial.X q.1)
        rw [MvPolynomial.rename_X]
    exact (RingHom.congr_fun hcomp P).trans hP
  have hdvd : G ∣ emb P := by
    have hmem : emb P ∈ Ideal.span {G} := by
      rw [← hker, RingHom.mem_ker]; exact hΘ_emb
    exact Ideal.mem_span_singleton.mp hmem
  by_contra hPne
  have hemb_ne : emb P ≠ 0 := fun h0 => hPne (hemb_inj (by rw [h0, map_zero]))
  have hindep_emb : ∀ e ∈ (emb P).support, e p₀ = 0 := by
    intro e he
    change e ∈ (MvPolynomial.rename Subtype.val P).support at he
    rw [MvPolynomial.support_rename_of_injective Subtype.val_injective] at he
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨⟨q, hq⟩, h⟩
    exact hq h
  obtain ⟨e₀, he₀, hpos⟩ := hp₀
  have h0 := indep_var_of_dvd hemb_ne hdvd hindep_emb e₀ he₀
  omega

/-- Abstract field-level step: given a field `F`, a ring hom `Θ : R₁ →+* F` with kernel
`Ideal.span {G}` (`G` irreducible non-constant), an admissible prime `𝔮` of dimension `k < m' + 1`,
and a point `z : Fin 3 → F` realizing `affPrime 𝔮` and satisfying the `m' + 1` hyperplane
relations `Θ(u_{j,0}) = -∑_i z_i Θ(u_{j,i+1})`, we have `k = m'` and `Associated (chowForm 𝔮) G`. -/
private lemma associated_chowForm_of_row_rel {F : Type u} [Field F]
    {m' k : ℕ} (hk_lt : k < m' + 1)
    {𝔮 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔮 : AdmissiblePrime 𝔮) (hdim_q0 : HasDim h𝔮 k)
    {G : R1 R₀ (m' + 1)} (hGirr : Irreducible G) (hC : ¬ ∃ c : R₀, G = MvPolynomial.C c)
    (Θ : R1 R₀ (m' + 1) →+* F) (hkerΘ : RingHom.ker Θ = Ideal.span {G})
    (k0F : FractionRing R₀ →+* F)
    (hk0_eq : ∀ c : R₀, k0F (algebraMap R₀ (FractionRing R₀) c) = Θ (MvPolynomial.C c))
    (z : Fin 3 → F)
    (heval_z_iff : ∀ g : MvPolynomial (Fin 3) R₀,
      MvPolynomial.eval₂Hom (Θ.comp MvPolynomial.C) z g = 0 ↔ g ∈ affPrime 𝔮)
    (hrow_rel : ∀ j : Fin (m' + 1),
      Θ (MvPolynomial.X (j, 0)) = - ∑ i : Fin 3, z i * Θ (MvPolynomial.X (j, i.succ))) :
    ∃ hdim_q : HasDim h𝔮 m', Associated (chowForm h𝔮 hdim_q) G := by
  classical
  let _ : Algebra (FractionRing R₀) F := k0F.toAlgebra
  have : IsDomain (CoordRing 𝔮) := coordRing_isDomain h𝔮
  let _ : Algebra (FractionRing R₀) (FuncField 𝔮) := (baseFieldMap h𝔮).toAlgebra
  let embCoordQ : CoordRing 𝔮 →+* F :=
    Ideal.Quotient.lift (affPrime 𝔮) (MvPolynomial.eval₂Hom (Θ.comp MvPolynomial.C) z)
      fun g hg => (heval_z_iff g).mpr hg
  have hembCoordQ_inj : Function.Injective embCoordQ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((heval_z_iff g).mp hx)
  let embQ_rh : FuncField 𝔮 →+* F :=
    IsLocalization.lift (M := nonZeroDivisors (CoordRing 𝔮)) (g := embCoordQ) fun d =>
      isUnit_iff_ne_zero.mpr fun h0 =>
        nonZeroDivisors.ne_zero d.2 (hembCoordQ_inj (by rw [h0, map_zero]))
  have hembQ_xi : ∀ i : Fin 3, embQ_rh (xiAff 𝔮 i) = z i := fun i => by
    dsimp only [embQ_rh, xiAff]
    rw [IsLocalization.lift_eq]
    dsimp only [embCoordQ]
    rw [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']
  have hembQ_K0 : ∀ r : FractionRing R₀, embQ_rh (baseFieldMap h𝔮 r) = k0F r := by
    intro r
    obtain ⟨⟨a, d⟩, hr⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) r
    dsimp only at hr
    rw [← hr, IsFractionRing.mk'_eq_div, map_div₀, map_div₀, map_div₀]
    have hmap : ∀ c : R₀, embQ_rh (baseFieldMap h𝔮 (algebraMap R₀ (FractionRing R₀) c)) =
        k0F (algebraMap R₀ (FractionRing R₀) c) := fun c => by
      rw [hk0_eq c, baseFieldMap, IsLocalization.lift_eq]
      change embQ_rh (algebraMap (CoordRing 𝔮) (FuncField 𝔮)
        (Ideal.Quotient.mk (affPrime 𝔮) (MvPolynomial.C c))) = _
      dsimp only [embQ_rh]
      rw [IsLocalization.lift_eq]
      dsimp only [embCoordQ]
      rw [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    rw [hmap a, hmap d]
  let embQ : FuncField 𝔮 →ₐ[FractionRing R₀] F :=
    { embQ_rh with commutes' := hembQ_K0 }
  -- Pick a variable `p₀ : Fin (m' + 1) × Fin 4` appearing in `G` (since `¬ ∃ c, G = C c`)!
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin (m' + 1) × Fin 4, ∃ e ∈ G.support, 0 < e p₀ := by
    by_contra hall
    push Not at hall
    refine hC ⟨G.coeff 0, ?_⟩
    ext e
    rw [MvPolynomial.coeff_C]
    by_cases he0 : e = 0
    · subst he0; simp
    · rw [ite_eq_right_iff.mpr fun h => (he0 h.symm).elim]
      by_contra hne
      obtain ⟨p, hp⟩ : ∃ p, e p ≠ 0 := by
        by_contra h0; push Not at h0; exact he0 (Finsupp.ext h0)
      have := hall p e (Finsupp.mem_support_iff.mpr hne)
      omega
  have hindep_ne : AlgebraicIndependent (FractionRing R₀)
      (fun q : {q : Fin (m' + 1) × Fin 4 // q ≠ p₀} => Θ (MvPolynomial.X q.1)) :=
    indep_ne_var_of_ker_span hp₀ Θ hkerΘ k0F hk0_eq
  -- Build intermediate field `M := K₀(z_i, Θ(X (j, i.succ))) ⊆ F` and compare `trdeg K₀ M`!
  let u : Fin (m' + 1) × Fin 3 → F := fun p => Θ (MvPolynomial.X (p.1, p.2.succ))
  let M : IntermediateField (FractionRing R₀) F :=
    IntermediateField.adjoin (FractionRing R₀) (Set.range z ∪ Set.range u)
  have hΘX_mem : ∀ p : Fin (m' + 1) × Fin 4, Θ (MvPolynomial.X p) ∈ M := by
    rintro ⟨j, r⟩
    refine Fin.cases ?_ (fun i => ?_) r
    · rw [hrow_rel j]
      refine M.neg_mem (M.sum_mem fun i _ => M.mul_mem ?_ ?_)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨(j, i), rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨(j, i), rfl⟩)
  obtain ⟨fq, hfq⟩ := hdim_q0
  let genF : Fin k ⊕ (Fin (m' + 1) × Fin 3) → F := Sum.elim (fun r => z (fq r)) u
  have hgenF_mem : ∀ idx, genF idx ∈ M := by
    rintro (r | p)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨fq r, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨p, rfl⟩)
  let genM : Fin k ⊕ (Fin (m' + 1) × Fin 3) → M := fun idx => ⟨genF idx, hgenF_mem idx⟩
  have hembQ_alg : ∀ x : FuncField 𝔮,
      IsAlgebraic (IntermediateField.adjoin (FractionRing R₀) (Set.range (fun r : Fin k => z (fq r))))
        (embQ x) := by
    intro x
    obtain ⟨p, hp_ne, hp_eval⟩ := hfq.isAlgebraic.isAlgebraic x
    let Kq := IntermediateField.adjoin (FractionRing R₀) (Set.range (fun r : Fin k => z (fq r)))
    have hcoeff_mem : ∀ y : Algebra.adjoin (FractionRing R₀) (Set.range (xiAff 𝔮 ∘ fq)),
        embQ y.1 ∈ Kq := by
      intro y
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ y.2
      · rintro _ ⟨r, rfl⟩
        change embQ_rh (xiAff 𝔮 (fq r)) ∈ Kq
        rw [hembQ_xi]
        exact IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩
      · intro r
        rw [embQ.commutes]
        exact Kq.algebraMap_mem r
      · rintro _ _ _ _ h₁ h₂; rw [map_add]; exact Kq.add_mem h₁ h₂
      · rintro _ _ _ _ h₁ h₂; rw [map_mul]; exact Kq.mul_mem h₁ h₂
    let mapC : Algebra.adjoin (FractionRing R₀) (Set.range (xiAff 𝔮 ∘ fq)) →+* Kq :=
      { toFun := fun y => ⟨embQ y.1, hcoeff_mem y⟩
        map_one' := Subtype.ext (map_one embQ)
        map_mul' := fun y₁ y₂ => Subtype.ext (map_mul embQ y₁.1 y₂.1)
        map_zero' := Subtype.ext (map_zero embQ)
        map_add' := fun y₁ y₂ => Subtype.ext (map_add embQ y₁.1 y₂.1) }
    have hmapC_inj : Function.Injective mapC := fun y₁ y₂ h =>
      Subtype.ext (embQ.injective (congr_arg Subtype.val h))
    refine ⟨p.map mapC, fun h0 => hp_ne (Polynomial.map_injective mapC hmapC_inj (by simpa using h0)), ?_⟩
    have hcalc : Polynomial.aeval (embQ x) (p.map mapC) = embQ (Polynomial.aeval x p) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
        Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
        map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]
      rfl
    rw [hcalc, hp_eval, map_zero]
  have hM_alg : Algebra.IsAlgebraic (Algebra.adjoin (FractionRing R₀) (Set.range genM)) M := by
    let Egen : IntermediateField (FractionRing R₀) F :=
      IntermediateField.adjoin (FractionRing R₀) (Set.range genF)
    have hKq_le_Egen : IntermediateField.adjoin (FractionRing R₀)
        (Set.range (fun r : Fin k => z (fq r))) ≤ Egen := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl r, rfl⟩
    let M_over : IntermediateField Egen F := IntermediateField.adjoin Egen (Set.range z)
    have hM_over_fin : FiniteDimensional Egen M_over := by
      refine IntermediateField.finiteDimensional_adjoin ?_
      rintro _ ⟨i, rfl⟩
      have h1 : IsAlgebraic (IntermediateField.adjoin (FractionRing R₀)
          (Set.range (fun r : Fin k => z (fq r)))) (z i) := by
        simpa [embQ, hembQ_xi i] using hembQ_alg (xiAff 𝔮 i)
      obtain ⟨p, hp_ne, hp_eval⟩ := h1
      let incl : IntermediateField.adjoin (FractionRing R₀)
          (Set.range (fun r : Fin k => z (fq r))) →+* Egen :=
        (IntermediateField.inclusion hKq_le_Egen).toRingHom
      have hincl_inj : Function.Injective incl := IntermediateField.inclusion_injective hKq_le_Egen
      exact isAlgebraic_iff_isIntegral.mp ⟨p.map incl,
        fun h0 => hp_ne (Polynomial.map_injective incl hincl_inj (by simpa using h0)),
        by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp_eval⟩
    have hM_le_over : ∀ x : M, (x : F) ∈ M_over := by
      intro x
      let sub : IntermediateField (FractionRing R₀) F :=
        { carrier := (M_over : Set F)
          mul_mem' := M_over.mul_mem'
          one_mem' := M_over.one_mem', add_mem' := M_over.add_mem'
          zero_mem' := M_over.zero_mem'
          inv_mem' := M_over.inv_mem'
          algebraMap_mem' := fun r =>
            M_over.algebraMap_mem ⟨algebraMap (FractionRing R₀) F r, Egen.algebraMap_mem r⟩ }
      have hle : M ≤ sub := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ (⟨i, rfl⟩ | ⟨p, rfl⟩)
        · exact IntermediateField.subset_adjoin Egen (Set.range z) ⟨i, rfl⟩
        · exact M_over.algebraMap_mem
            ⟨genF (Sum.inr p), IntermediateField.subset_adjoin (FractionRing R₀) (Set.range genF)
              ⟨Sum.inr p, rfl⟩⟩
      exact hle x.2
    refine ⟨fun x => ?_⟩
    have : Algebra.IsIntegral Egen M_over := Algebra.IsIntegral.of_finite Egen M_over
    have hx_int : IsIntegral Egen (x : F) := by
      have h1 := Algebra.IsIntegral.isIntegral (R := Egen) (⟨x.1, hM_le_over x⟩ : M_over)
      exact h1.map M_over.val
    have hx_alg_F : IsAlgebraic (Algebra.adjoin (FractionRing R₀) (Set.range genF)) (x : F) :=
      isAlgebraic_adjoin_of_isAlgebraic_intermediateField (Set.range genF) hx_int.isAlgebraic
    obtain ⟨p, hp_ne, hp_eval⟩ := hx_alg_F
    have hmem_M : ∀ y : Algebra.adjoin (FractionRing R₀) (Set.range genF),
        (⟨y.1, by
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ y.2
          · rintro _ ⟨idx, rfl⟩; exact hgenF_mem idx
          · intro r; exact M.algebraMap_mem r
          · rintro _ _ _ _ h₁ h₂; exact M.add_mem h₁ h₂
          · rintro _ _ _ _ h₁ h₂; exact M.mul_mem h₁ h₂⟩ : M) ∈
        Algebra.adjoin (FractionRing R₀) (Set.range genM) := by
      intro y
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ y.2
      · rintro _ ⟨idx, rfl⟩; exact Algebra.subset_adjoin ⟨idx, rfl⟩
      · intro r; exact (Algebra.adjoin _ _).algebraMap_mem r
      · rintro _ _ _ _ h₁ h₂; exact (Algebra.adjoin _ _).add_mem h₁ h₂
      · rintro _ _ _ _ h₁ h₂; exact (Algebra.adjoin _ _).mul_mem h₁ h₂
    let pull : Algebra.adjoin (FractionRing R₀) (Set.range genF) →+*
        Algebra.adjoin (FractionRing R₀) (Set.range genM) :=
      { toFun := fun y => ⟨⟨y.1, _⟩, hmem_M y⟩
        map_one' := Subtype.ext (Subtype.ext rfl)
        map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
        map_zero' := Subtype.ext (Subtype.ext rfl)
        map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
    have hpull_inj : Function.Injective pull := fun y₁ y₂ h =>
      Subtype.ext (congr_arg (fun t => t.1.1) h)
    refine ⟨p.map pull, fun h0 => hp_ne (Polynomial.map_injective pull hpull_inj (by simpa using h0)), ?_⟩
    apply Subtype.val_injective
    change M.val (Polynomial.aeval x (p.map pull)) = 0
    have hcalc : M.val (Polynomial.aeval x (p.map pull)) = Polynomial.aeval (x : F) p := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
        Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
        map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]
      rfl
    rw [hcalc, hp_eval]
  have hindep_M : AlgebraicIndependent (FractionRing R₀)
      (fun q : {q : Fin (m' + 1) × Fin 4 // q ≠ p₀} =>
        (⟨Θ (MvPolynomial.X q.1), hΘX_mem q.1⟩ : M)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    have hF : MvPolynomial.aeval (fun q : {q : Fin (m' + 1) × Fin 4 // q ≠ p₀} =>
        Θ (MvPolynomial.X q.1)) P = 0 := by
      have h1 := congr_arg M.val.toRingHom hP
      rw [map_zero, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂] at h1
      exact h1
    exact algebraicIndependent_iff.mp hindep_ne P hF
  have htrdeg_lower : (3 * (m' + 1) + m' : Cardinal.{u}) ≤ Algebra.trdeg (FractionRing R₀) M := by
    have h1 := hindep_M.lift_cardinalMk_le_trdeg
    have hcard : Fintype.card {q : Fin (m' + 1) × Fin 4 // q ≠ p₀} = 3 * (m' + 1) + m' := by
      rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_unique]
      omega
    rw [Cardinal.mk_fintype, hcard] at h1
    exact Cardinal.lift_le.{0, u}.mp (by simpa [Cardinal.lift_natCast] using h1)
  have htrdeg_upper : Algebra.trdeg (FractionRing R₀) M ≤ (k + 3 * (m' + 1) : Cardinal.{u}) := by
    have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (FractionRing R₀) (Set.range genM)
    have hcard : Fintype.card (Fin k ⊕ (Fin (m' + 1) × Fin 3)) = k + 3 * (m' + 1) := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      ring
    have hmk : Cardinal.mk (Fin k ⊕ (Fin (m' + 1) × Fin 3)) = (k + 3 * (m' + 1) : Cardinal.{0}) := by
      rw [Cardinal.mk_fintype, hcard]; push_cast; rfl
    have h3 : Cardinal.mk (Set.range genM) ≤ (k + 3 * (m' + 1) : Cardinal.{u}) := by
      have h2' := Cardinal.mk_range_le_lift (f := genM)
      rw [hmk] at h2'
      exact Cardinal.lift_le.{0, u}.mp (by simpa [Cardinal.lift_natCast] using h2')
    exact h1.trans h3
  have hle_mk : 3 * (m' + 1) + m' ≤ k + 3 * (m' + 1) := by
    exact_mod_cast (htrdeg_lower.trans htrdeg_upper)
  have hkm' : k = m' := by omega
  have hdim_q : HasDim h𝔮 m' := hkm' ▸ ⟨fq, hfq⟩
  have htb_genM : IsTranscendenceBasis (FractionRing R₀) genM := by
    refine Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
      (FractionRing R₀) genM ?_
    have hcard : Fintype.card (Fin k ⊕ (Fin (m' + 1) × Fin 3)) = 3 * (m' + 1) + m' := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, hkm']
      ring
    rw [Cardinal.mk_fintype, hcard]
    simpa [Cardinal.lift_natCast] using Cardinal.lift_le.{0, u}.mpr htrdeg_lower
  have hindep_genF : AlgebraicIndependent (FractionRing R₀) genF := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply algebraicIndependent_iff.mp htb_genM.1 P
    apply Subtype.val_injective
    change M.val.toRingHom (MvPolynomial.aeval genM P) = 0
    rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    exact hP
  let evQ : MvPolynomial (Fin (m' + 1) × Fin 3) (FuncField 𝔮) →+* F :=
    MvPolynomial.eval₂Hom embQ.toRingHom u
  have hevQ_inj : Function.Injective evQ :=
    eval₂Hom_injective_of_algIndep_sum (fun r : Fin k => z (fq r)) u hindep_genF embQ hembQ_alg
  have hevQ_phi : ∀ H : R1 R₀ (m' + 1), evQ (phiChow 𝔮 m' H) = Θ H := by
    intro H
    have hcomp : evQ.comp (phiChow 𝔮 m').toRingHom = Θ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, phiChow,
          MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R₀ (FuncField 𝔮) _,
          MvPolynomial.algebraMap_eq]
        dsimp only [evQ]
        rw [MvPolynomial.eval₂Hom_C]
        have hbase : algebraMap R₀ (FuncField 𝔮) c =
            baseFieldMap h𝔮 (algebraMap R₀ (FractionRing R₀) c) := by
          rw [baseFieldMap, IsLocalization.lift_eq]; rfl
        rw [hbase]
        exact (hembQ_K0 _).trans (hk0_eq c)
      · rintro ⟨j, r⟩
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, phiChow,
          MvPolynomial.aeval_X]
        refine Fin.cases ?_ (fun i => ?_) r
        · rw [Fin.cases_zero, linForm, map_neg, map_sum, hrow_rel j]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul]
          dsimp only [evQ]
          rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, mul_comm]
          change embQ_rh (xiAff 𝔮 i) * u (j, i) = z i * Θ (MvPolynomial.X (j, i.succ))
          rw [hembQ_xi i]
        · rw [Fin.cases_succ]
          dsimp only [evQ]
          rw [MvPolynomial.eval₂Hom_X']
    exact RingHom.congr_fun hcomp H
  have hphiG : phiChow 𝔮 m' G = 0 := by
    apply hevQ_inj
    rw [map_zero, hevQ_phi G]
    have hmem : G ∈ RingHom.ker Θ := by rw [hkerΘ]; exact Ideal.subset_span (Set.mem_singleton G)
    exact RingHom.mem_ker.mp hmem
  exact ⟨hdim_q, chowForm_unique h𝔮 hdim_q hGirr hphiG⟩

omit [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀] in
/-- Abstract affine specialization lemma over an arbitrary field `F`: if a homogeneous ideal
`𝔮 ⊂ R₀[X₀, X₁, X₂, X₃]` consists of the polynomials whose homogeneous components vanish at
`w : Fin 4 → F` with `w 0 ≠ 0`, then `g ∈ affPrime 𝔮 ↔ eval₂Hom f (fun i => w i.succ / w 0) g = 0`. -/
private lemma eval₂_div_eq_zero_iff_mem_affPrime {F : Type*} [Field F]
    (f : R₀ →+* F) (w : Fin 4 → F) (hw0 : w 0 ≠ 0)
    {𝔮 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔮_hom : IsHomogIdeal 𝔮)
    (hmem_homog : ∀ {d : ℕ} {H : MvPolynomial (Fin 4) R₀}, H.IsHomogeneous d →
      (H ∈ 𝔮 ↔ MvPolynomial.eval₂ f w H = 0))
    (g : MvPolynomial (Fin 3) R₀) :
    MvPolynomial.eval₂Hom f (fun i : Fin 3 => w i.succ / w 0) g = 0 ↔ g ∈ affPrime 𝔮 := by
  classical
  let z : Fin 3 → F := fun i => w i.succ / w 0
  change MvPolynomial.eval₂Hom f z g = 0 ↔ g ∈ affPrime 𝔮
  rw [MvPolynomial.coe_eval₂Hom]
  constructor
  · intro h0
    set dg := g.totalDegree
    let homExp : (Fin 3 →₀ ℕ) → (Fin 4 →₀ ℕ) := fun e =>
      Finsupp.onFinset Finset.univ
        (Fin.cases (dg - e.sum (fun _ n => n)) (fun i => e i))
        (fun _ _ => Finset.mem_univ _)
    let Hhom : MvPolynomial (Fin 4) R₀ := ∑ e ∈ g.support,
      MvPolynomial.monomial (homExp e) (g.coeff e)
    have hHhom_deg : Hhom.IsHomogeneous dg := by
      refine (MvPolynomial.homogeneousSubmodule (Fin 4) R₀ dg).sum_mem fun e he => ?_
      change (MvPolynomial.monomial (homExp e) (g.coeff e)).IsHomogeneous dg
      intro u hu
      rw [MvPolynomial.coeff_monomial] at hu
      split_ifs at hu with h
      · rw [← h]
        have hsum_le : e.sum (fun _ n => n) ≤ dg := by
          dsimp only [dg]; rw [MvPolynomial.totalDegree]
          exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ n => n) he
        rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ => by simp)]
        simp only [Pi.one_apply, smul_eq_mul, mul_one]
        rw [Fin.sum_univ_succ]
        simp only [homExp, Finsupp.onFinset_apply, Fin.cases_zero, Fin.cases_succ]
        have he_sum : ∑ i : Fin 3, e i = e.sum (fun _ n => n) := by
          rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
        rw [he_sum]
        exact Nat.sub_add_cancel hsum_le
      · exact (hu rfl).elim
    have hHhom_dehomog : dehomogR R₀ Hhom = g := by
      dsimp only [Hhom]
      rw [map_sum]
      conv_rhs => rw [g.as_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, dehomogR,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
        map_prod, Fin.prod_univ_succ]
      simp only [map_pow, MvPolynomial.aeval_X, Fin.cases_zero, Fin.cases_succ,
        one_pow, one_mul, homExp, Finsupp.onFinset_apply]
    have hHhom_eval : MvPolynomial.eval₂ f w Hhom = w 0 ^ dg * MvPolynomial.eval₂ f z g := by
      dsimp only [Hhom]
      rw [← MvPolynomial.coe_eval₂Hom, map_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hsum_le : e.sum (fun _ n => n) ≤ dg := by
        dsimp only [dg]; rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ n => n) he
      have he_sum : ∑ i : Fin 3, e i = e.sum (fun _ n => n) := by
        rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
        Fin.prod_univ_succ]
      simp only [homExp, Finsupp.onFinset_apply, Fin.cases_zero, Fin.cases_succ]
      have hprod_z : ∏ i : Fin 3, z i ^ e i =
          (∏ i : Fin 3, w i.succ ^ e i) / w 0 ^ (e.sum fun _ n => n) := by
        simp_rw [z, div_pow]
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, he_sum]
      rw [hprod_z]
      have hpow_split : w 0 ^ dg = w 0 ^ (dg - e.sum fun _ n => n) * w 0 ^ (e.sum fun _ n => n) := by
        rw [← pow_add, Nat.sub_add_cancel hsum_le]
      have hden_ne : w 0 ^ (e.sum fun _ n => n) ≠ 0 := pow_ne_zero _ hw0
      rw [hpow_split]
      field_simp [hden_ne]
    rw [h0, mul_zero] at hHhom_eval
    have hHhom_in : Hhom ∈ 𝔮 := (hmem_homog hHhom_deg).mpr hHhom_eval
    rw [← hHhom_dehomog]
    exact Ideal.mem_map_of_mem (dehomogR R₀).toRingHom hHhom_in
  · intro hmem
    have hle_ker : affPrime 𝔮 ≤ RingHom.ker (MvPolynomial.eval₂Hom f z) := by
      rw [affPrime, Ideal.map_le_iff_le_comap]
      intro H hH
      rw [Ideal.mem_comap, RingHom.mem_ker]
      rw [← MvPolynomial.sum_homogeneousComponent H, map_sum, map_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      have hHd_in : H.homogeneousComponent d ∈ 𝔮 := h𝔮_hom H hH d
      have hHd_hom : (H.homogeneousComponent d).IsHomogeneous d :=
        MvPolynomial.homogeneousComponent_isHomogeneous d H
      have hHd_val : MvPolynomial.eval₂ f w (H.homogeneousComponent d) = 0 :=
        (hmem_homog hHd_hom).mp hHd_in
      have hscale : w 0 ^ d *
          MvPolynomial.eval₂Hom f z (dehomogR R₀ (H.homogeneousComponent d)) =
          MvPolynomial.eval₂ f w (H.homogeneousComponent d) := by
        have hcomp : (MvPolynomial.eval₂Hom f z).comp (dehomogR R₀).toRingHom =
            MvPolynomial.eval₂Hom f (Fin.cases 1 z) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [dehomogR]
          · intro r; refine Fin.cases ?_ (fun i => ?_) r <;> simp [dehomogR]
        rw [show MvPolynomial.eval₂Hom f z (dehomogR R₀ (H.homogeneousComponent d)) =
            MvPolynomial.eval₂ f (Fin.cases 1 z) (H.homogeneousComponent d) from
            RingHom.congr_fun hcomp _]
        rw [← eval₂_smul_of_isHomogeneous f hHd_hom (w 0) (Fin.cases 1 z)]
        congr 1
        ext r
        refine Fin.cases ?_ (fun i => ?_) r
        · simp
        · simp only [Fin.cases_succ, z]
          exact mul_div_cancel₀ _ hw0
      rw [hHd_val] at hscale
      exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero d hw0)
    exact hle_ker hmem

private lemma row_rel_of_mul_eq {F : Type*} [Field F] {a₀ c : F} (hc : c ≠ 0)
    {v w : Fin 3 → F} (h : a₀ * c = - ∑ i : Fin 3, w i * v i) :
    a₀ = - ∑ i : Fin 3, (w i / c) * v i := by
  refine mul_right_cancel₀ hc ?_
  rw [h, neg_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by field_simp [hc]

/-- Abstract ring-level bridge: given a domain `B`, a ring hom `ι : R₁ →+* B`, a prime ideal
`𝔓 ⊂ B` lying over `Ideal.span {G}`, and a point `y : Fin 4 → B` with `y 0 ∉ 𝔓` vanishing on
homogeneous elements of `𝔭`, sending `Q` into `𝔓`, and satisfying the `m' + 1` hyperplane
relations `ι(u_{j,0}) * y 0 = - ∑_i y (i+1) * ι(u_{j,i+1})`, construct the admissible prime `𝔮`
of dimension `m'` with `𝔭 ≤ 𝔮`, `Q ∈ 𝔮`, and `Associated (chowForm 𝔮) G`. -/
private lemma exists_chow_of_prime_over_ring {B : Type u} [CommRing B] [IsDomain B]
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m' : ℕ} (hdim : HasDim h𝔭 (m' + 1))
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {G : R1 R₀ (m' + 1)} (hGirr : Irreducible G) (hC : ¬ ∃ c : R₀, G = MvPolynomial.C c)
    (ι : R1 R₀ (m' + 1) →+* B) (𝔓 : Ideal B) (h𝔓_prime : 𝔓.IsPrime)
    (h𝔓_under : Ideal.comap ι 𝔓 = Ideal.span {G})
    (y : Fin 4 → B) (hy0_not : y 0 ∉ 𝔓)
    (hy_vanish : ∀ {d : ℕ} {H : MvPolynomial (Fin 4) R₀}, H.IsHomogeneous d → H ∈ 𝔭 →
      MvPolynomial.eval₂ (ι.comp MvPolynomial.C) y H = 0)
    (hy_Q : MvPolynomial.eval₂ (ι.comp MvPolynomial.C) y Q ∈ 𝔓)
    (hy_rel : ∀ j : Fin (m' + 1),
      ι (MvPolynomial.X (j, 0)) * y 0 = - ∑ i : Fin 3, y i.succ * ι (MvPolynomial.X (j, i.succ))) :
    ∃ (𝔮 : Ideal (MvPolynomial (Fin 4) R₀)) (h𝔮 : AdmissiblePrime 𝔮)
      (hdim_q : HasDim h𝔮 m'),
      𝔭 ≤ 𝔮 ∧ Q ∈ 𝔮 ∧ Associated (chowForm h𝔮 hdim_q) G := by
  classical
  let r0B : R₀ →+* B := ι.comp MvPolynomial.C
  let mkP : B →+* B ⧸ 𝔓 := Ideal.Quotient.mk 𝔓
  have : IsDomain (B ⧸ 𝔓) := Ideal.Quotient.isDomain 𝔓
  let ψ : MvPolynomial (Fin 4) R₀ →+* Polynomial (B ⧸ 𝔓) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (mkP.comp r0B))
      (fun k => Polynomial.C (mkP (y k)) * Polynomial.X)
  have hψ_homog : ∀ {d : ℕ} {H : MvPolynomial (Fin 4) R₀}, H.IsHomogeneous d →
      ψ H = Polynomial.C (mkP (MvPolynomial.eval₂ r0B y H)) * Polynomial.X ^ d := by
    intro d H hHd
    dsimp only [ψ]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq',
      map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have hdeg : ∑ k : Fin 4, e k = d := by
      have h1 := hHd (Finsupp.mem_support_iff.mp he)
      have h2 : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) e = ∑ k : Fin 4, e k := by
        rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ => by simp)]
        simp
      exact h2.symm.trans h1
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg,
      map_mul, map_mul, map_prod, map_prod]
    simp_rw [map_pow, RingHom.comp_apply]
    ring
  have hψ_coeff : ∀ (H : MvPolynomial (Fin 4) R₀) (d : ℕ),
      (ψ H).coeff d = mkP (MvPolynomial.eval₂ r0B y (H.homogeneousComponent d)) := by
    intro H d
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent H]
    change (Polynomial.lcoeff (B ⧸ 𝔓) d) (ψ (∑ i ∈ Finset.range (H.totalDegree + 1),
      H.homogeneousComponent i)) = _
    rw [map_sum, map_sum]
    by_cases hd : d ∈ Finset.range (H.totalDegree + 1)
    · rw [Finset.sum_eq_single d]
      · rw [Polynomial.lcoeff_apply, hψ_homog (MvPolynomial.homogeneousComponent_isHomogeneous d H),
          Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h => (h rfl).elim]
      · intro i _ hne
        rw [Polynomial.lcoeff_apply, hψ_homog (MvPolynomial.homogeneousComponent_isHomogeneous i H),
          Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => (hne h.symm).elim]
      · intro hnot; exact (hnot hd).elim
    · rw [Finset.sum_eq_zero]
      · have hzero : H.homogeneousComponent d = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero d H (by simp at hd; omega)
        rw [hzero, MvPolynomial.eval₂_zero, map_zero]
      · intro i hi
        have hne : i ≠ d := fun h => hd (h ▸ hi)
        rw [Polynomial.lcoeff_apply, hψ_homog (MvPolynomial.homogeneousComponent_isHomogeneous i H),
          Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => (hne h.symm).elim]
  let 𝔮 : Ideal (MvPolynomial (Fin 4) R₀) := RingHom.ker ψ
  have h𝔮_prime : 𝔮.IsPrime := RingHom.ker_isPrime ψ
  have h𝔮_homog : IsHomogIdeal 𝔮 := by
    intro H hH d
    have h0 : (ψ H).coeff d = 0 := by rw [RingHom.mem_ker.mp hH, Polynomial.coeff_zero]
    rw [hψ_coeff H d] at h0
    rw [RingHom.mem_ker, hψ_homog (MvPolynomial.homogeneousComponent_isHomogeneous d H),
      h0, map_zero, zero_mul]
  have h𝔮_X0 : MvPolynomial.X 0 ∉ 𝔮 := by
    intro hmem
    have h0 : (ψ (MvPolynomial.X 0)).coeff 1 = 0 := by
      rw [RingHom.mem_ker.mp hmem, Polynomial.coeff_zero]
    have h1 : ψ (MvPolynomial.X 0) = Polynomial.C (mkP (y 0)) * Polynomial.X := by
      dsimp only [ψ]; rw [MvPolynomial.eval₂Hom_X']
    rw [h1, Polynomial.coeff_C_mul_X] at h0
    exact hy0_not (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have h𝔮_comapC : ∀ c : R₀, MvPolynomial.C c ∈ 𝔮 → c = 0 := by
    intro c hc
    have h0 : (ψ (MvPolynomial.C c)).coeff 0 = 0 := by
      rw [RingHom.mem_ker.mp hc, Polynomial.coeff_zero]
    have h1 : ψ (MvPolynomial.C c) = Polynomial.C (mkP (r0B c)) := by
      dsimp only [ψ]; rw [MvPolynomial.eval₂Hom_C]; rfl
    rw [h1, Polynomial.coeff_C_zero] at h0
    have hmemP : r0B c ∈ 𝔓 := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hmem : MvPolynomial.C c ∈ Ideal.comap ι 𝔓 := hmemP
    rw [h𝔓_under, Ideal.mem_span_singleton] at hmem
    by_contra hc0
    exact hC (isConst_of_dvd_C hc0 hmem)
  have h𝔮 : AdmissiblePrime 𝔮 :=
    { isPrime := h𝔮_prime
      isHomog := h𝔮_homog
      X0_not_mem := h𝔮_X0
      comap_C := h𝔮_comapC }
  have hle_pq : 𝔭 ≤ 𝔮 := by
    intro H hH
    rw [RingHom.mem_ker]
    ext d
    rw [hψ_coeff H d, Polynomial.coeff_zero]
    have hHd : H.homogeneousComponent d ∈ 𝔭 := h𝔭.isHomog H hH d
    rw [hy_vanish (MvPolynomial.homogeneousComponent_isHomogeneous d H) hHd, map_zero]
  have hQ_in_q : Q ∈ 𝔮 := by
    rw [RingHom.mem_ker, hψ_homog hQ_hom, Ideal.Quotient.eq_zero_iff_mem.mpr hy_Q,
      map_zero, zero_mul]
  obtain ⟨k, _, hdim_q0⟩ := exists_hasDim h𝔮
  have hk_lt : k < m' + 1 := hasDim_lt_of_lt h𝔭 h𝔮 hle_pq hQ_hom hQ_in_q hQ hdim hdim_q0
  let F := FractionRing (B ⧸ 𝔓)
  let mkF : B →+* F := (algebraMap (B ⧸ 𝔓) F).comp mkP
  let Θ : R1 R₀ (m' + 1) →+* F := mkF.comp ι
  have hkerΘ : RingHom.ker Θ = Ideal.span {G} := by
    ext x
    rw [RingHom.mem_ker, ← h𝔓_under]
    change algebraMap (B ⧸ 𝔓) F (mkP (ι x)) = 0 ↔ ι x ∈ 𝔓
    constructor
    · intro h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective (B ⧸ 𝔓) F (by rw [h0, map_zero]))
    · intro hmem
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hΘC_inj : Function.Injective (Θ.comp MvPolynomial.C) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hmem : MvPolynomial.C c ∈ Ideal.span {G} := by
      rw [← hkerΘ, RingHom.mem_ker]; exact hc
    rw [Ideal.mem_span_singleton] at hmem
    by_contra hc0
    exact hC (isConst_of_dvd_C hc0 hmem)
  let k0F : FractionRing R₀ →+* F :=
    IsLocalization.lift (M := nonZeroDivisors R₀) (g := Θ.comp MvPolynomial.C) fun d =>
      isUnit_iff_ne_zero.mpr fun h0 =>
        nonZeroDivisors.ne_zero d.2 (hΘC_inj (by rw [h0, map_zero]))
  have hk0_eq : ∀ c : R₀, k0F (algebraMap R₀ (FractionRing R₀) c) = Θ (MvPolynomial.C c) := fun c => by
    dsimp only [k0F]; rw [IsLocalization.lift_eq]; rfl
  have hmkFy0_ne : mkF (y 0) ≠ 0 := by
    intro h0
    have h1 : mkP (y 0) = 0 :=
      IsFractionRing.injective (B ⧸ 𝔓) F (h0.trans (map_zero _).symm)
    exact hy0_not (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  let z : Fin 3 → F := fun i => mkF (y i.succ) / mkF (y 0)
  have heval_z_iff : ∀ g : MvPolynomial (Fin 3) R₀,
      MvPolynomial.eval₂Hom (Θ.comp MvPolynomial.C) z g = 0 ↔ g ∈ affPrime 𝔮 := by
    refine eval₂_div_eq_zero_iff_mem_affPrime (Θ.comp MvPolynomial.C) (fun k => mkF (y k))
      hmkFy0_ne h𝔮_homog ?_
    intro d H hHd
    have heval_mkF : MvPolynomial.eval₂ (Θ.comp MvPolynomial.C) (fun k => mkF (y k)) H =
        mkF (MvPolynomial.eval₂ r0B y H) := by
      rw [MvPolynomial.hom_eval₂]; rfl
    rw [heval_mkF]
    constructor
    · intro hH
      have h1 : (ψ H).coeff d = 0 := by rw [RingHom.mem_ker.mp hH, Polynomial.coeff_zero]
      rw [hψ_homog hHd, Polynomial.coeff_C_mul_X_pow,
        ite_eq_left_iff.mpr fun h => (h rfl).elim] at h1
      change algebraMap (B ⧸ 𝔓) F (mkP _) = 0
      rw [h1, map_zero]
    · intro h0
      rw [RingHom.mem_ker, hψ_homog hHd]
      have hP0 : mkP (MvPolynomial.eval₂ r0B y H) = 0 :=
        IsFractionRing.injective (B ⧸ 𝔓) F (h0.trans (map_zero _).symm)
      rw [hP0, map_zero, zero_mul]
  have hrow_rel : ∀ j : Fin (m' + 1),
      Θ (MvPolynomial.X (j, 0)) = - ∑ i : Fin 3, z i * Θ (MvPolynomial.X (j, i.succ)) := by
    intro j
    have hF_rel := congr_arg mkF (hy_rel j)
    rw [map_mul, map_neg, map_sum] at hF_rel
    have hF_rel' : Θ (MvPolynomial.X (j, 0)) * mkF (y 0) =
        - ∑ i : Fin 3, mkF (y i.succ) * Θ (MvPolynomial.X (j, i.succ)) := by
      simpa only [Θ, RingHom.comp_apply, map_mul] using hF_rel
    exact row_rel_of_mul_eq hmkFy0_ne hF_rel'
  obtain ⟨hdim_q, hassoc⟩ :=
    associated_chowForm_of_row_rel hk_lt h𝔮 hdim_q0 hGirr hC Θ hkerΘ k0F hk0_eq z heval_z_iff hrow_rel
  exact ⟨𝔮, h𝔮, hdim_q, hle_pq, hQ_in_q, hassoc⟩

/-- Key geometric intersection theorem: every irreducible factor `G` of `resultant h𝔭 hdim hQ_hom`
in `R1 R₀ (m' + 1)` either is a constant in `R₀`, divides `chowLead h𝔭 hdim`, or is associated to
the Chow form of an admissible prime `𝔮` of dimension `m'` with `𝔭 ≤ 𝔮` and `Q ∈ 𝔮`. -/
theorem irreducible_dvd_resultant_cases {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m' : ℕ} (hdim : HasDim h𝔭 (m' + 1))
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {G : R1 R₀ (m' + 1)} (hGirr : Irreducible G) (hdvd : G ∣ resultant h𝔭 hdim hQ_hom) :
    (∃ c : R₀, G = MvPolynomial.C c) ∨
      (G ∣ chowLead h𝔭 hdim) ∨
      ∃ (𝔮 : Ideal (MvPolynomial (Fin 4) R₀)) (h𝔮 : AdmissiblePrime 𝔮)
        (hdim_q : HasDim h𝔮 m'),
        𝔭 ≤ 𝔮 ∧ Q ∈ 𝔮 ∧ Associated (chowForm h𝔮 hdim_q) G := by
  classical
  by_cases hC : ∃ c : R₀, G = MvPolynomial.C c
  · exact Or.inl hC
  by_cases hlead : G ∣ chowLead h𝔭 hdim
  · exact Or.inr (Or.inl hlead)
  right; right
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ (m' + 1)) (L1 𝔭 (m' + 1)) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ (m' + 1)) (L1 𝔭 (m' + 1)) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 R₀ (m' + 1)) (L1 𝔭 (m' + 1)) := L1_isSeparable h𝔭 hdim
  let R₁ := R1 R₀ (m' + 1)
  let Ω := Omega R₀ (m' + 1)
  let B := integralClosure R₁ Ω
  have hR₁_inj_Ω : Function.Injective (algebraMap R₁ Ω) := by
    rw [IsScalarTower.algebraMap_eq R₁ (E1 R₀ (m' + 1)) Ω]
    exact (algebraMap (E1 R₀ (m' + 1)) Ω).injective.comp (IsFractionRing.injective R₁ (E1 R₀ (m' + 1)))
  have hR₁_inj_B : Function.Injective (algebraMap R₁ B) := fun a b h =>
    hR₁_inj_Ω (congr_arg Subtype.val h)
  have hG_prime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hGirr
  have hspan_prime : (Ideal.span ({G} : Set R₁)).IsPrime :=
    (Ideal.span_singleton_prime hG_prime.ne_zero).mpr hG_prime
  have hker_le : RingHom.ker (algebraMap R₁ B) ≤ Ideal.span {G} := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hR₁_inj_B]; exact bot_le
  have : Algebra.IsIntegral R₁ B := ⟨fun x =>
    (isIntegral_algHom_iff B.val Subtype.val_injective).mp x.2⟩
  obtain ⟨𝔓, h𝔓_prime, h𝔓_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (Ideal.span ({G} : Set R₁)) hker_le
  let r0B : R₀ →+* B := (algebraMap R₁ B).comp MvPolynomial.C
  let cB : B := algebraMap R₁ B (chowLead h𝔭 hdim)
  have hcB_not_mem : cB ∉ 𝔓 := by
    intro hmem
    have h1 : chowLead h𝔭 hdim ∈ 𝔓.under R₁ := hmem
    rw [h𝔓_under, Ideal.mem_span_singleton] at h1
    exact hlead h1
  let y : (L1 𝔭 (m' + 1) →ₐ[E1 R₀ (m' + 1)] Ω) → Fin 4 → B := fun σ k =>
    ⟨algebraMap R₁ Ω (chowLead h𝔭 hdim) * betaPoint h𝔭 hdim σ k,
      chowLead_mul_betaPoint_isIntegral h𝔭 hdim σ k⟩
  have hy0 : ∀ σ, y σ 0 = cB := fun σ => Subtype.ext (by
    change algebraMap R₁ Ω (chowLead h𝔭 hdim) * betaPoint h𝔭 hdim σ 0 =
      algebraMap R₁ Ω (chowLead h𝔭 hdim)
    rw [show betaPoint h𝔭 hdim σ 0 = 1 from rfl, mul_one])
  let qB : (L1 𝔭 (m' + 1) →ₐ[E1 R₀ (m' + 1)] Ω) → B := fun σ =>
    MvPolynomial.eval₂ r0B (y σ) Q
  have hprod_eq : ∏ σ : (L1 𝔭 (m' + 1) →ₐ[E1 R₀ (m' + 1)] Ω), qB σ =
      cB ^ ((chowDeg h𝔭 hdim - 1) * D) * algebraMap R₁ B (resultant h𝔭 hdim hQ_hom) := by
    apply Subtype.val_injective
    have hval : ∀ x : B, (x : Ω) = B.val x := fun _ => rfl
    rw [hval, hval, map_prod, map_mul, map_pow]
    have hqB_val : ∀ σ, B.val (qB σ) =
        (algebraMap R₁ Ω (chowLead h𝔭 hdim)) ^ D *
          MvPolynomial.eval₂ (algebraMap R₀ Ω) (betaPoint h𝔭 hdim σ) Q := by
      intro σ
      dsimp only [qB]
      change B.val.toRingHom (MvPolynomial.eval₂ r0B (y σ) Q) = _
      rw [MvPolynomial.hom_eval₂]
      have hf : B.val.toRingHom.comp r0B = algebraMap R₀ Ω := by
        ext c
        rw [RingHom.comp_apply]
        change algebraMap R₁ Ω (MvPolynomial.C c) = algebraMap R₀ Ω c
        rw [IsScalarTower.algebraMap_apply R₀ R₁ Ω]
        rfl
      rw [hf]
      change MvPolynomial.eval₂ (algebraMap R₀ Ω)
        (fun k => algebraMap R₁ Ω (chowLead h𝔭 hdim) * betaPoint h𝔭 hdim σ k) Q = _
      exact eval₂_smul_of_isHomogeneous (algebraMap R₀ Ω) hQ_hom
        (algebraMap R₁ Ω (chowLead h𝔭 hdim)) (betaPoint h𝔭 hdim σ)
    simp_rw [hqB_val]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hcard : Fintype.card (L1 𝔭 (m' + 1) →ₐ[E1 R₀ (m' + 1)] Ω) = chowDeg h𝔭 hdim := by
      rw [chowDeg_eq_finrank h𝔭 hdim]
      exact AlgHom.card (E1 R₀ (m' + 1)) (L1 𝔭 (m' + 1)) Ω
    have hd1 : 1 ≤ chowDeg h𝔭 hdim := chowDeg_pos h𝔭 hdim
    rw [hcard, ← pow_mul]
    change (algebraMap R₁ Ω (chowLead h𝔭 hdim)) ^ (D * chowDeg h𝔭 hdim) * _ =
      (algebraMap R₁ Ω (chowLead h𝔭 hdim)) ^ ((chowDeg h𝔭 hdim - 1) * D) *
        algebraMap R₁ Ω (resultant h𝔭 hdim hQ_hom)
    rw [resultant_algebraMap_Omega h𝔭 hdim hQ_hom, ← mul_assoc, ← pow_add]
    congr 2
    have h1 : (chowDeg h𝔭 hdim - 1) * D + D = chowDeg h𝔭 hdim * D := by
      calc (chowDeg h𝔭 hdim - 1) * D + D = (chowDeg h𝔭 hdim - 1 + 1) * D := by ring
        _ = chowDeg h𝔭 hdim * D := by rw [Nat.sub_add_cancel hd1]
    rw [h1, mul_comm]
  have hprod_mem : ∏ σ : (L1 𝔭 (m' + 1) →ₐ[E1 R₀ (m' + 1)] Ω), qB σ ∈ 𝔓 := by
    rw [hprod_eq]
    have hres_mem : algebraMap R₁ B (resultant h𝔭 hdim hQ_hom) ∈ 𝔓 := by
      have h1 : resultant h𝔭 hdim hQ_hom ∈ 𝔓.under R₁ := by
        rw [h𝔓_under, Ideal.mem_span_singleton]; exact hdvd
      exact h1
    exact 𝔓.mul_mem_left _ hres_mem
  obtain ⟨σ, _, hqB_mem⟩ := (h𝔓_prime.prod_mem_iff).mp hprod_mem
  refine exists_chow_of_prime_over_ring h𝔭 hdim hQ_hom hQ hGirr hC (algebraMap R₁ B) 𝔓 h𝔓_prime
    h𝔓_under (y σ) (hy0 σ ▸ hcB_not_mem) ?_ hqB_mem ?_
  · intro d H hHd hH
    apply Subtype.val_injective
    change B.val.toRingHom (MvPolynomial.eval₂ r0B (y σ) H) = 0
    rw [MvPolynomial.hom_eval₂]
    have hf : B.val.toRingHom.comp r0B = algebraMap R₀ Ω := by
      ext c; rw [RingHom.comp_apply]
      change algebraMap R₁ Ω (MvPolynomial.C c) = algebraMap R₀ Ω c
      rw [IsScalarTower.algebraMap_apply R₀ R₁ Ω]; rfl
    rw [hf]
    change MvPolynomial.eval₂ (algebraMap R₀ Ω)
      (fun k => algebraMap R₁ Ω (chowLead h𝔭 hdim) * betaPoint h𝔭 hdim σ k) H = 0
    rw [eval₂_smul_of_isHomogeneous (algebraMap R₀ Ω) hHd
      (algebraMap R₁ Ω (chowLead h𝔭 hdim)) (betaPoint h𝔭 hdim σ),
      (eval₂_betaPoint_eq_zero_iff h𝔭 hdim σ hHd).mpr hH, mul_zero]
  · intro j
    have hΩ_rel : algebraMap R₁ Ω (MvPolynomial.X (j, 0)) =
        - ∑ i : Fin 3, betaPoint h𝔭 hdim σ i.succ * algebraMap R₁ Ω (MvPolynomial.X (j, i.succ)) := by
      have hL1_rel : algebraMap (E1 R₀ (m' + 1)) (L1 𝔭 (m' + 1))
            (algebraMap R₁ (E1 R₀ (m' + 1)) (MvPolynomial.X (j, 0))) =
          - ∑ i : Fin 3, algebraMap (FuncField 𝔭) (L1 𝔭 (m' + 1)) (xiAff 𝔭 i) *
              algebraMap (E1 R₀ (m' + 1)) (L1 𝔭 (m' + 1))
                (algebraMap R₁ (E1 R₀ (m' + 1)) (MvPolynomial.X (j, i.succ))) := by
        change embE1 h𝔭 hdim (algebraMap R₁ (E1 R₀ (m' + 1)) (MvPolynomial.X (j, 0))) = _
        rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_X, Fin.cases_zero, linForm,
          map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_comm,
          IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 (m' + 1)) (L1 𝔭 (m' + 1))]
        congr 1
        change _ = embE1 h𝔭 hdim (algebraMap R₁ (E1 R₀ (m' + 1)) (MvPolynomial.X (j, i.succ)))
        rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_X, Fin.cases_succ]
      have hσ := congr_arg σ hL1_rel
      rw [σ.commutes, map_neg, map_sum] at hσ
      rw [IsScalarTower.algebraMap_apply R₁ (E1 R₀ (m' + 1)) Ω, hσ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, σ.commutes, IsScalarTower.algebraMap_apply R₁ (E1 R₀ (m' + 1)) Ω]
      rfl
    apply Subtype.val_injective
    have hval : ∀ x : B, (x : Ω) = B.val x := fun _ => rfl
    rw [hval, hval, map_mul, map_neg, map_sum]
    simp_rw [map_mul]
    change algebraMap R₁ Ω (MvPolynomial.X (j, 0)) * (algebraMap R₁ Ω (chowLead h𝔭 hdim) * 1) =
      - ∑ i : Fin 3, (algebraMap R₁ Ω (chowLead h𝔭 hdim) * betaPoint h𝔭 hdim σ i.succ) *
          algebraMap R₁ Ω (MvPolynomial.X (j, i.succ))
    rw [hΩ_rel, mul_one, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

end IrreducibleFactorCases

end Nesterenko1996.ChowForm
