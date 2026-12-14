import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.LengthBound
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Resultant

/-!
# Local Multiplicity Bound from the Chow Resultant

For admissible primes `𝔭 ≤ 𝔮` in `MvPolynomial (Fin 4) R₀` with `HasDim h𝔭 (m + 1)` and
`HasDim h𝔮 m`, and a homogeneous polynomial `Q ∉ 𝔭` of degree `D`: if `F_𝔮 ^ (e + 1) ∤ R(𝔭, Q)`
in `R1 R₀ (m + 1)`, then the local length of `(CoordRing 𝔭)_{𝔮_bar} ⧸ ⟨dehomog Q⟩` is at most `e`.
-/

namespace Nesterenko1996.ZeroEst

universe u

open Nesterenko1996.ChowForm

section Helpers

/-- Over a domain `R`, if `𝔓` is a prime ideal, then `FractionRing R` is a fraction ring of
`Localization.AtPrime 𝔓`. -/
lemma isFractionRing_atPrime {R : Type*} [CommRing R] [IsDomain R]
    (𝔓 : Ideal R) [𝔓.IsPrime] :
    let A₀ := Localization.AtPrime 𝔓
    let E := FractionRing R
    letI : Algebra A₀ E :=
      (IsLocalization.lift (M := 𝔓.primeCompl) (g := algebraMap R E) fun s =>
        isUnit_iff_ne_zero.mpr fun h0 =>
          nonZeroDivisors.ne_zero (Ideal.primeCompl_le_nonZeroDivisors 𝔓 s.2)
            (IsFractionRing.injective R E (h0.trans (map_zero _).symm))).toAlgebra
    IsFractionRing A₀ E := by
  let A₀ := Localization.AtPrime 𝔓
  let E := FractionRing R
  have hunit : ∀ s : 𝔓.primeCompl, IsUnit (algebraMap R E s.1) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero (Ideal.primeCompl_le_nonZeroDivisors 𝔓 s.2)
        (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
  let _ : Algebra A₀ E := (IsLocalization.lift (M := 𝔓.primeCompl) hunit).toAlgebra
  have hcompat : ∀ r : R, algebraMap A₀ E (algebraMap R A₀ r) = algebraMap R E r := fun r =>
    IsLocalization.lift_eq hunit r
  have hRA₀_inj : Function.Injective (algebraMap R A₀) :=
    IsLocalization.injective A₀ (Ideal.primeCompl_le_nonZeroDivisors 𝔓)
  have hA₀E_inj : Function.Injective (algebraMap A₀ E) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, hx_eq⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl x
    dsimp only at hx_eq; subst hx_eq
    have hmul : algebraMap R E a = 0 := by
      rw [← hcompat a, ← IsLocalization.mk'_spec' A₀ a s, map_mul, hx, mul_zero]
    have ha0 : a = 0 := IsFractionRing.injective R E (hmul.trans (map_zero _).symm)
    rw [ha0, IsLocalization.mk'_zero]
  refine
    { map_units := fun s => isUnit_iff_ne_zero.mpr fun h0 =>
        nonZeroDivisors.ne_zero s.2 (hA₀E_inj (h0.trans (map_zero _).symm))
      surj := fun z => by
        obtain ⟨⟨a, d⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
        dsimp only at hz
        have hd_nzd : algebraMap R A₀ d.1 ∈ nonZeroDivisors A₀ :=
          mem_nonZeroDivisors_of_ne_zero fun h0 =>
            nonZeroDivisors.ne_zero d.2 (hRA₀_inj (h0.trans (map_zero _).symm))
        refine ⟨(algebraMap R A₀ a, ⟨algebraMap R A₀ d.1, hd_nzd⟩), ?_⟩
        rw [hcompat d.1, hcompat a, ← hz, mul_comm, IsLocalization.mk'_spec' E a d]
      exists_of_eq := fun h => ⟨1, by simp [hA₀E_inj h]⟩ }

/-- Restricting scalars along `A₀ → B` does not decrease `Module.length`. -/
lemma length_le_restrictScalars {A₀ B M : Type*} [CommRing A₀] [CommRing B]
    [Algebra A₀ B] [AddCommGroup M] [Module A₀ M] [Module B M] [IsScalarTower A₀ B M] :
    Module.length B M ≤ Module.length A₀ M := by
  rw [← WithBot.coe_le_coe, Module.coe_length, Module.coe_length]
  exact Order.krullDim_le_of_strictMono
    (f := (Submodule.restrictScalars A₀ : Submodule B M → Submodule A₀ M))
    (fun N₁ N₂ hlt => lt_of_le_of_ne (fun x hx => hlt.le hx) fun heq =>
      hlt.ne (Submodule.ext fun x => by
        change x ∈ Submodule.restrictScalars A₀ N₁ ↔ x ∈ Submodule.restrictScalars A₀ N₂
        rw [heq]))

/-- Transporting `Module.length` of a principal quotient along a ring isomorphism. -/
lemma length_quot_span_eq_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (q₁ : R₁) :
    Module.length R₁ (R₁ ⧸ Ideal.span {q₁}) =
      Module.length R₂ (R₂ ⧸ Ideal.span {e q₁}) := by
  rw [Module.length_quotient, Module.length_quotient, ← WithBot.coe_inj,
    Order.coheight_eq_krullDim_Ici, Order.coheight_eq_krullDim_Ici]
  have hmap_span : Ideal.map e.toRingHom (Ideal.span {q₁}) = Ideal.span {e q₁} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have hcomap_span : Ideal.comap e.toRingHom (Ideal.span {e q₁}) = Ideal.span {q₁} := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨e.symm r, e.injective (by rw [map_mul, e.apply_symm_apply]; exact hr)⟩
    · rintro ⟨r, hr⟩
      exact ⟨e r, by change e x = e q₁ * e r; rw [← map_mul, hr]⟩
  let eOrd : Set.Ici (Ideal.span {q₁}) ≃o Set.Ici (Ideal.span {e q₁}) :=
    { toFun := fun I => ⟨Ideal.map e.toRingHom I.1, hmap_span ▸ Ideal.map_mono I.2⟩
      invFun := fun J => ⟨Ideal.comap e.toRingHom J.1, hcomap_span ▸ Ideal.comap_mono J.2⟩
      left_inv := fun I => Subtype.ext (Ideal.comap_map_of_bijective _ e.bijective)
      right_inv := fun J => Subtype.ext (Ideal.map_comap_of_surjective _ e.surjective J.1)
      map_rel_iff' := by
        intro I₁ I₂
        change Ideal.map e.toRingHom I₁.1 ≤ Ideal.map e.toRingHom I₂.1 ↔ I₁.1 ≤ I₂.1
        constructor
        · intro h x hx
          have hx' : e x ∈ Ideal.map e.toRingHom I₂.1 := h (Ideal.mem_map_of_mem _ hx)
          rw [← Ideal.comap_map_of_bijective (I := I₂.1) e.toRingHom e.bijective]
          exact hx'
        · exact Ideal.map_mono }
  exact Order.krullDim_eq_of_orderIso eOrd

/-- Two-step localization equivalence: if `T ≤ U` are submonoids of `R` and `C` is a localization
of `R` at `T`, then `Localization U ≃+* Localization (Submonoid.map (algebraMap R C) U)`. -/
noncomputable def localizationTwoStepEquiv {R C : Type*} [CommRing R] [CommRing C]
    (T U : Submonoid R) (hTU : T ≤ U) [Algebra R C] [IsLocalization T C] :
    Localization U ≃+* Localization (Submonoid.map (algebraMap R C) U) := by
  let S : Submonoid C := Submonoid.map (algebraMap R C) U
  let L := Localization S
  have hU_unit : ∀ u : U, IsUnit (((algebraMap C L).comp (algebraMap R C)) u.1) := fun u =>
    IsLocalization.map_units (M := S) L (⟨algebraMap R C u.1, ⟨u.1, u.2, rfl⟩⟩ : S)
  let fwd : Localization U →+* L := IsLocalization.lift (M := U) hU_unit
  have hT_unit : ∀ t : T, IsUnit (algebraMap R (Localization U) t.1) := fun t =>
    IsLocalization.map_units (Localization U) ⟨t.1, hTU t.2⟩
  let gC : C →+* Localization U := IsLocalization.lift (M := T) hT_unit
  have hS_unit : ∀ s : S, IsUnit (gC s.1) := by
    rintro ⟨_, ⟨u, hu, rfl⟩⟩
    change IsUnit (gC (algebraMap R C u))
    rw [IsLocalization.lift_eq]
    exact IsLocalization.map_units (Localization U) ⟨u, hu⟩
  let bwd : L →+* Localization U := IsLocalization.lift (M := S) hS_unit
  have hbf : bwd.comp fwd = RingHom.id (Localization U) := by
    apply IsLocalization.ringHom_ext U
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, gC]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, IsLocalization.lift_eq]
  have hfb : fwd.comp bwd = RingHom.id L := by
    apply IsLocalization.ringHom_ext S
    apply IsLocalization.ringHom_ext T
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, gC]
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq, IsLocalization.lift_eq, RingHom.comp_apply]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => RingHom.congr_fun hbf x
      right_inv := fun y => RingHom.congr_fun hfb y
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

lemma localizationTwoStepEquiv_algebraMap {R C : Type*} [CommRing R] [CommRing C]
    (T U : Submonoid R) (hTU : T ≤ U) [Algebra R C] [IsLocalization T C] (r : R) :
    localizationTwoStepEquiv (C := C) T U hTU (algebraMap R (Localization U) r) =
      algebraMap C (Localization (Submonoid.map (algebraMap R C) U)) (algebraMap R C r) := by
  let L := Localization (Submonoid.map (algebraMap R C) U)
  change IsLocalization.lift (M := U) (g := (algebraMap C L).comp (algebraMap R C)) _
    (algebraMap R (Localization U) r) = _
  rw [IsLocalization.lift_eq]
  rfl

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- Over a char-0 PID `R₀`, if `𝔭` has dimension `m + 1` and `𝔮` has dimension `m`, then the
Chow form `chowForm h𝔮 hdim_q` does NOT divide `chowLead h𝔭 hdim_p` in `R1 R₀ (m + 1)`. -/
lemma chowForm_not_dvd_chowLead {R₀ : Type u} [CommRing R₀] [IsDomain R₀]
    [IsPrincipalIdealRing R₀] [CharZero R₀]
    {𝔭 𝔮 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (h𝔮 : AdmissiblePrime 𝔮)
    {m : ℕ} (hdim_p : HasDim h𝔭 (m + 1)) (hdim_q : HasDim h𝔮 m) :
    ¬ (chowForm h𝔮 hdim_q ∣ chowLead h𝔭 hdim_p) := by
  classical
  rintro ⟨H, hH⟩
  have hlead_ne : chowLead h𝔭 hdim_p ≠ 0 := chowLead_ne_zero h𝔭 hdim_p
  -- Under `splitPolyEquiv R₀ m`, `X (Fin.last m, 0)` maps to `Polynomial.X` and all other vars to `C _`
  let eSplit := splitPolyEquiv R₀ m
  have heSplit_C_of_indep : ∀ g : R1 R₀ (m + 1),
      (∀ u ∈ g.support, u (Fin.last m, 0) = 0) →
      (eSplit g).natDegree = 0 := by
    intro g hg
    have hmon_C : ∀ u ∈ g.support, ∃ b : MvPolynomial (baseVar m) R₀,
        eSplit (MvPolynomial.monomial u (g.coeff u)) = Polynomial.C b := by
      intro u hu
      rw [MvPolynomial.monomial_eq, map_mul]
      have hC0 : ∃ b₀ : MvPolynomial (baseVar m) R₀,
          eSplit (MvPolynomial.C (g.coeff u)) = Polynomial.C b₀ :=
        ⟨MvPolynomial.C (g.coeff u), by
          change splitPolyEquiv R₀ m (MvPolynomial.C (g.coeff u)) = _
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
          rw [IsScalarTower.algebraMap_apply R₀ (MvPolynomial (baseVar m) R₀), Polynomial.algebraMap_eq]
          rfl⟩
      have hprod_C : ∀ p ∈ u.support, ∃ bp : MvPolynomial (baseVar m) R₀,
          eSplit (MvPolynomial.X p ^ u p) = Polynomial.C bp := by
        intro p hp
        have hpne : p ≠ (Fin.last m, 0) := by
          intro hpeq; subst hpeq
          exact Finsupp.mem_support_iff.mp hp (hg u hu)
        rcases hvar : (varSplitEquiv m).symm p with _ | v
        · have h1 : p = varSplitEquiv m none := (Equiv.symm_apply_eq _).mp hvar
          have h2 : varSplitEquiv m none = (Fin.last m, 0) := rfl
          exact (hpne (h1.trans h2)).elim
        · refine ⟨MvPolynomial.X v ^ u p, ?_⟩
          rw [map_pow, map_pow]
          congr 1
          change MvPolynomial.optionEquivLeft R₀ (baseVar m)
            (MvPolynomial.rename (varSplitEquiv m).symm (MvPolynomial.X p)) = _
          rw [MvPolynomial.rename_X, hvar, MvPolynomial.optionEquivLeft_X_some]
      obtain ⟨b₀, hb₀⟩ := hC0
      choose bp hbp using hprod_C
      refine ⟨b₀ * ∏ p ∈ u.support.attach, bp p.1 p.2, ?_⟩
      rw [hb₀, Finsupp.prod, map_prod, map_mul, map_prod]
      congr 1
      rw [← Finset.prod_attach u.support]
      exact Finset.prod_congr rfl fun p _ => hbp p.1 p.2
    choose b hb using hmon_C
    have hsum : eSplit g = Polynomial.C (∑ u ∈ g.support.attach, b u.1 u.2) := by
      conv_lhs => rw [g.as_sum, map_sum]
      rw [map_sum, ← Finset.sum_attach g.support]
      exact Finset.sum_congr rfl fun u _ => hb u.1 u.2
    rw [hsum, Polynomial.natDegree_C]
  have hlead_deg0 : (eSplit (chowLead h𝔭 hdim_p)).natDegree = 0 :=
    heSplit_C_of_indep _ (chowLead_indep_u0 h𝔭 hdim_p (Fin.last m))
  have hFq_ne : eSplit (chowForm h𝔮 hdim_q) ≠ 0 := fun h0 =>
    chowForm_ne_zero h𝔮 hdim_q (eSplit.injective (h0.trans (map_zero _).symm))
  have hH_ne : eSplit H ≠ 0 := fun h0 =>
    hlead_ne (by rw [hH, eSplit.injective (h0.trans (map_zero _).symm), mul_zero])
  have hFq_deg0 : (eSplit (chowForm h𝔮 hdim_q)).natDegree = 0 := by
    have hmul := congr_arg eSplit hH
    rw [map_mul] at hmul
    have hdeg := congr_arg Polynomial.natDegree hmul
    rw [hlead_deg0, Polynomial.natDegree_mul hFq_ne hH_ne] at hdeg
    omega
  set b : MvPolynomial (baseVar m) R₀ := (eSplit (chowForm h𝔮 hdim_q)).coeff 0
  have hFq_eq : chowForm h𝔮 hdim_q = eSplit.symm (Polynomial.C b) := by
    apply eSplit.injective
    rw [eSplit.apply_symm_apply]
    exact Polynomial.eq_C_of_natDegree_eq_zero hFq_deg0
  -- Contradict `chowForm_splits h𝔮 hdim_q` by specializing row `m` to `(T, 0, 0, 0)`
  have : IsDomain (CoordRing 𝔮) := coordRing_isDomain h𝔮
  let _ : Algebra (E1 R₀ m) (L1 𝔮 m) := (embE1 h𝔮 hdim_q).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔮 m) := L1_finiteDimensional h𝔮 hdim_q
  have : Algebra.IsSeparable (E1 R₀ m) (L1 𝔮 m) := L1_isSeparable h𝔮 hdim_q
  let evT : MvPolynomial (Fin 4) (Omega R₀ m) →+* Polynomial (Omega R₀ m) :=
    MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun _ => 0))
  set d := Module.finrank (E1 R₀ m) (L1 𝔮 m)
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hevT_split : evT (evalRowsLtOmega R₀ m (chowForm h𝔮 hdim_q)) =
      Polynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔮 hdim_q)) *
        Polynomial.X ^ d := by
    rw [chowForm_splits h𝔮 hdim_q, map_mul]
    dsimp only [evT]
    rw [MvPolynomial.eval₂Hom_C, splitProd, map_prod]
    congr 1
    have hfac : ∀ σ : (L1 𝔮 m →ₐ[E1 R₀ m] Omega R₀ m),
        MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun _ => 0))
          (∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (betaPoint h𝔮 hdim_q σ k)) =
        Polynomial.X := by
      intro σ
      rw [map_sum, Fin.sum_univ_succ]
      simp [betaPoint]
    rw [Finset.prod_congr rfl fun σ _ => hfac σ, Finset.prod_const, Finset.card_univ,
      AlgHom.card (E1 R₀ m) (L1 𝔮 m) (Omega R₀ m)]
  have hevT_C : ∀ q : MvPolynomial (baseVar m) R₀,
      ∃ c : Omega R₀ m, evT (evalRowsLtOmega R₀ m (eSplit.symm (Polynomial.C q))) = Polynomial.C c := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      refine ⟨algebraMap R₀ (Omega R₀ m) r, ?_⟩
      have h1 : eSplit.symm (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r := by
        apply eSplit.injective
        rw [eSplit.apply_symm_apply]
        change Polynomial.C (MvPolynomial.C r) = splitPolyEquiv R₀ m (MvPolynomial.C r)
        rw [← MvPolynomial.algebraMap_eq (R := R₀) (σ := Fin (m + 1) × Fin 4), AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply R₀ (MvPolynomial (baseVar m) R₀), Polynomial.algebraMap_eq]
        rfl
      rw [h1, evalRowsLtOmega_C]; exact MvPolynomial.eval₂Hom_C _ _ _
    | add q₁ q₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, hc₁⟩; rcases ih₂ with ⟨c₂, hc₂⟩
      refine ⟨c₁ + c₂, ?_⟩
      rw [map_add, map_add, map_add, map_add, hc₁, hc₂, map_add]
    | mul_X q v ih =>
      rcases ih with ⟨c₁, hc₁⟩
      have hX_symm : eSplit.symm (Polynomial.C (MvPolynomial.X v)) =
          MvPolynomial.X (varSplitEquiv m (some v)) := by
        apply eSplit.injective
        rw [eSplit.apply_symm_apply]
        change Polynomial.C (MvPolynomial.X v) = MvPolynomial.optionEquivLeft R₀ (baseVar m)
          (MvPolynomial.rename (varSplitEquiv m).symm (MvPolynomial.X (varSplitEquiv m (some v))))
        rw [MvPolynomial.rename_X, Equiv.symm_apply_apply, MvPolynomial.optionEquivLeft_X_some]
      have hXv : ∃ c₂ : Omega R₀ m,
          evT (evalRowsLtOmega R₀ m (MvPolynomial.X (varSplitEquiv m (some v)))) = Polynomial.C c₂ := by
        cases v with
        | inl p =>
          rcases p with ⟨j, i⟩
          change ∃ c₂, evT (evalRowsLtOmega R₀ m (MvPolynomial.X (j, i.succ))) = Polynomial.C c₂
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · refine ⟨0, ?_⟩
            rw [evalRowsLtOmega_X_last]; dsimp only [evT]
            rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ, map_zero]
          · refine ⟨algebraMap (R1 R₀ m) (Omega R₀ m) (MvPolynomial.X (j', i.succ)), ?_⟩
            rw [evalRowsLtOmega_X_castSucc]; exact MvPolynomial.eval₂Hom_C _ _ _
        | inr j =>
          change ∃ c₂, evT (evalRowsLtOmega R₀ m (MvPolynomial.X (j.castSucc, 0))) = Polynomial.C c₂
          refine ⟨algebraMap (R1 R₀ m) (Omega R₀ m) (MvPolynomial.X (j, 0)), ?_⟩
          rw [evalRowsLtOmega_X_castSucc]; exact MvPolynomial.eval₂Hom_C _ _ _
      rcases hXv with ⟨c₂, hc₂⟩
      refine ⟨c₁ * c₂, ?_⟩
      rw [map_mul, map_mul, map_mul, map_mul, hX_symm, hc₁, hc₂, map_mul]
  obtain ⟨c0, hc0⟩ := hevT_C b
  rw [← hFq_eq, hevT_split] at hc0
  have hcΩ : algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔮 hdim_q) ≠ 0 := by
    intro h0
    rw [IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)] at h0
    have h1 := (algebraMap (E1 R₀ m) (Omega R₀ m)).injective (h0.trans (map_zero _).symm)
    exact chowLead_ne_zero h𝔮 hdim_q (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) (h1.trans (map_zero _).symm))
  have hdeg := congr_arg Polynomial.natDegree hc0
  rw [Polynomial.natDegree_C_mul_X_pow d _ hcΩ, Polynomial.natDegree_C] at hdeg
  omega

/-- Opaque `RingHom`-based wrapper around `length_quot_le_of_dvr_integral` +
`length_le_restrictScalars` to keep typeclass synthesis depth shallow when `A₀, E, L, C` are
nested localizations. -/
private lemma length_quot_le_of_dvr_hom
    {A₀ E L C : Type*}
    [CommRing A₀] [IsDomain A₀] [IsDiscreteValuationRing A₀]
    {ϖ : A₀} (hϖ : Irreducible ϖ)
    [Field E] [Field L] [CommRing C] [IsDomain C]
    (fA₀E : A₀ →+* E) (hfA₀E_frac : @IsFractionRing A₀ _ E _ fA₀E.toAlgebra)
    (fEL : E →+* L)
    (hfin : @FiniteDimensional E L _ _ fEL.toAlgebra.toModule)
    (hsep : @Algebra.IsSeparable E L _ _ fEL.toAlgebra)
    (fA₀C : A₀ →+* C) (fCL : C →+* L)
    (hcomm : ∀ a : A₀, fEL (fA₀E a) = fCL (fA₀C a))
    (hCL_inj : Function.Injective fCL)
    (hC_int : ∀ x : C, @IsIntegral A₀ L _ _ (fEL.comp fA₀E).toAlgebra (fCL x))
    (hL_frac : ∀ y : L, ∃ c₁ c₂ : C, c₂ ≠ 0 ∧ fCL c₂ * y = fCL c₁)
    (S : Submonoid C) (hS0 : (0 : C) ∉ S)
    {q : C} (hq : q ≠ 0) {normQ : A₀}
    (hnormQ : letI : Algebra E L := fEL.toAlgebra; fA₀E normQ = Algebra.norm E (fCL q))
    {n : ℕ} (hndvd : ¬ (ϖ ^ (n + 1) ∣ normQ)) :
    Module.length (Localization S)
      (Localization S ⧸ Ideal.span {algebraMap C (Localization S) q}) ≤ (n : ENat) := by
  let _ : Algebra A₀ E := fA₀E.toAlgebra
  have : IsFractionRing A₀ E := hfA₀E_frac
  let _ : Algebra E L := fEL.toAlgebra
  have : FiniteDimensional E L := hfin
  have : Algebra.IsSeparable E L := hsep
  let _ : Algebra A₀ L := (fEL.comp fA₀E).toAlgebra
  have : IsScalarTower A₀ E L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra A₀ C := fA₀C.toAlgebra
  let _ : Algebra C L := fCL.toAlgebra
  have : IsScalarTower A₀ C L := IsScalarTower.of_algebraMap_eq' (RingHom.ext hcomm)
  have h1 : Module.length A₀
      (Localization S ⧸ Ideal.span {algebraMap C (Localization S) q}) ≤ (n : ENat) :=
    length_quot_le_of_dvr_integral hϖ hCL_inj hC_int hL_frac S hS0 hq hnormQ hndvd
  have h2 : Module.length (Localization S)
        (Localization S ⧸ Ideal.span {algebraMap C (Localization S) q}) ≤
      Module.length A₀
        (Localization S ⧸ Ideal.span {algebraMap C (Localization S) q}) :=
    length_le_restrictScalars (A₀ := A₀) (B := Localization S)
  exact h2.trans h1

/-- Extended prime `𝔮C = ker (MvPolynomial.map (Ideal.Quotient.mk 𝔮))` defined over an abstract
`CommRing B` to avoid `Ideal.Quotient` ring/commSemiring instance diamonds. -/
private noncomputable def extendedPrime {B : Type*} [CommRing B] (σ : Type*) (𝔮 : Ideal B) :
    Ideal (MvPolynomial σ B) :=
  RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk 𝔮))

private lemma extendedPrime_isPrime {B : Type*} [CommRing B] (σ : Type*) (𝔮 : Ideal B)
    [𝔮.IsPrime] : (extendedPrime σ 𝔮).IsPrime :=
  RingHom.ker_isPrime _

private lemma mem_extendedPrime_iff {B : Type*} [CommRing B] {σ : Type*} (𝔮 : Ideal B)
    (f : MvPolynomial σ B) :
    f ∈ extendedPrime σ 𝔮 ↔ ∀ α : σ →₀ ℕ, f.coeff α ∈ 𝔮 := by
  change MvPolynomial.map (Ideal.Quotient.mk 𝔮) f = 0 ↔ _
  rw [MvPolynomial.ext_iff]
  refine forall_congr' fun α => ?_
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem]

set_option maxHeartbeats 600000 in
/-- Passing from `R_𝔮 ⧸ map (ker π ⊔ ⟨q⟩)` along a surjective ring hom `π : R →+* B` with
`ker π ≤ 𝔮` to `B_{𝔮_bar} ⧸ ⟨π q⟩`, then extending to `MvPolynomial σ B` and two-step
localizing via an abstract localization `C` of `MvPolynomial σ B` at `T ≤ 𝔮C.primeCompl`. -/
private lemma length_quot_le_via_surj_mvPoly_twoStep
    {R B C σ : Type*} [CommRing R] [CommRing B] [IsDomain B] [CommRing C]
    (π : R →+* B) (hπ_surj : Function.Surjective π)
    (𝔮 : Ideal R) [𝔮.IsPrime] (hker_le : RingHom.ker π ≤ 𝔮)
    (𝔮_bar : Ideal B) [𝔮_bar.IsPrime] (h𝔮_bar : 𝔮_bar = Ideal.map π 𝔮)
    (𝔮C : Ideal (MvPolynomial σ B)) [𝔮C.IsPrime] (h𝔮C : 𝔮C = extendedPrime σ 𝔮_bar)
    (q : R)
    (T : Submonoid (MvPolynomial σ B)) (hT_le : T ≤ 𝔮C.primeCompl)
    [Algebra (MvPolynomial σ B) C] [IsLocalization T C]
    {n : ℕ}
    (hlen :
      let S : Submonoid C := Submonoid.map (algebraMap (MvPolynomial σ B) C) 𝔮C.primeCompl
      Module.length (Localization S)
        (Localization S ⧸ Ideal.span (Set.singleton (algebraMap C (Localization S)
          (algebraMap (MvPolynomial σ B) C (MvPolynomial.C (π q)))))) ≤ (n : ENat)) :
    Module.length (Localization.AtPrime 𝔮)
      (Localization.AtPrime 𝔮 ⧸
        Ideal.map (algebraMap R (Localization.AtPrime 𝔮)) (RingHom.ker π ⊔ Ideal.span {q})) ≤
      (n : ENat) := by
  have hcomap_q : Ideal.comap π 𝔮_bar = 𝔮 := by
    rw [h𝔮_bar, Ideal.comap_map_of_surjective π hπ_surj]
    exact sup_eq_left.mpr hker_le
  -- Step 1: Surjective map `ψ : R_𝔮 →+* B_{𝔮_bar}` with `ker ψ = map (ker π)`
  let A_R := Localization.AtPrime 𝔮
  let A_B := Localization.AtPrime 𝔮_bar
  have hπ_pc : 𝔮.primeCompl ≤ Submonoid.comap π 𝔮_bar.primeCompl := fun s hs hmem =>
    hs (by rw [← hcomap_q]; exact hmem)
  let ψ : A_R →+* A_B := IsLocalization.map (M := 𝔮.primeCompl) (T := 𝔮_bar.primeCompl) A_B π hπ_pc
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨⟨b, t⟩, hy⟩ := IsLocalization.mk'_surjective 𝔮_bar.primeCompl y
    dsimp only at hy; subst hy
    obtain ⟨a, rfl⟩ := hπ_surj b
    obtain ⟨s, hs⟩ := hπ_surj t.1
    have hs_pc : s ∈ 𝔮.primeCompl := fun hmem =>
      t.2 (hs ▸ h𝔮_bar ▸ Ideal.mem_map_of_mem π hmem)
    refine ⟨IsLocalization.mk' A_R a ⟨s, hs_pc⟩, ?_⟩
    dsimp only [ψ]
    rw [IsLocalization.map_mk']
    congr 1; exact Subtype.ext hs
  have hker_ψ : RingHom.ker ψ ≤ Ideal.map (algebraMap R A_R) (RingHom.ker π) := by
    intro x hx
    obtain ⟨⟨a, s⟩, hx_eq⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl x
    dsimp only at hx_eq; subst hx_eq
    have h0 : IsLocalization.mk' A_B (π a) (⟨π s.1, hπ_pc s.2⟩ : 𝔮_bar.primeCompl) = 0 := by
      have hx' : ψ (IsLocalization.mk' A_R a s) = 0 := hx
      dsimp only [ψ] at hx'
      rwa [IsLocalization.map_mk'] at hx'
    have hπa0 : algebraMap B A_B (π a) = 0 := by
      have := congr_arg (algebraMap B A_B (π s.1) * ·) h0
      rw [mul_zero, IsLocalization.mk'_spec' A_B (π a) (⟨π s.1, hπ_pc s.2⟩ : 𝔮_bar.primeCompl)] at this
      exact this
    have hπa_eq : π a = 0 :=
      IsLocalization.injective A_B (Ideal.primeCompl_le_nonZeroDivisors 𝔮_bar)
        (hπa0.trans (map_zero (algebraMap B A_B)).symm)
    have ha_ker : a ∈ RingHom.ker π := hπa_eq
    have hmem_a : algebraMap R A_R a ∈ Ideal.map (algebraMap R A_R) (RingHom.ker π) :=
      Ideal.mem_map_of_mem _ ha_ker
    have hx_eq' : IsLocalization.mk' A_R a s =
        IsLocalization.mk' A_R 1 s * algebraMap R A_R a := by
      rw [← IsLocalization.mk'_one (M := 𝔮.primeCompl) A_R a, ← IsLocalization.mk'_mul,
        one_mul, mul_one]
    rw [hx_eq']
    exact Ideal.mul_mem_left _ _ hmem_a
  set I_R : Ideal A_R := Ideal.map (algebraMap R A_R) (RingHom.ker π ⊔ Ideal.span {q})
  set I_B : Ideal A_B := Ideal.span {algebraMap B A_B (π q)}
  have hψ_alg : ∀ r : R, ψ (algebraMap R A_R r) = algebraMap B A_B (π r) := fun r =>
    IsLocalization.map_eq (M := 𝔮.primeCompl) (T := 𝔮_bar.primeCompl) (S := A_R) (Q := A_B) hπ_pc r
  have hmap_IR : Ideal.map ψ I_R = I_B := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      dsimp only [I_R]
      rw [Ideal.map_le_iff_le_comap]
      refine sup_le ?_ ?_
      · intro r hr
        rw [Ideal.mem_comap, Ideal.mem_comap, hψ_alg, show π r = 0 from hr, map_zero]
        exact I_B.zero_mem
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change ψ (algebraMap R A_R q) ∈ I_B
        rw [hψ_alg]
        exact Ideal.subset_span (Set.mem_singleton _)
    · dsimp only [I_B]
      rw [Ideal.span_le, Set.singleton_subset_iff]
      rw [← hψ_alg q]
      exact Ideal.mem_map_of_mem ψ (Ideal.mem_map_of_mem (algebraMap R A_R)
        (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton q))))
  have hlen0 : Module.length A_R (A_R ⧸ I_R) ≤ Module.length A_B (A_B ⧸ I_B) := by
    rw [Module.length_quotient, Module.length_quotient, ← WithBot.coe_le_coe,
      Order.coheight_eq_krullDim_Ici, Order.coheight_eq_krullDim_Ici]
    refine Order.krullDim_le_of_strictMono
      (f := fun J : Set.Ici I_R => (⟨Ideal.map ψ J.1, hmap_IR ▸ Ideal.map_mono J.2⟩ : Set.Ici I_B)) ?_
    intro J₁ J₂ hlt
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne (Subtype.ext ?_)
    have h1 : RingHom.ker ψ ≤ J₁.1 := hker_ψ.trans ((Ideal.map_mono le_sup_left).trans J₁.2)
    have h2 : RingHom.ker ψ ≤ J₂.1 := hker_ψ.trans ((Ideal.map_mono le_sup_left).trans J₂.2)
    have hmap_eq : Ideal.map ψ J₁.1 = Ideal.map ψ J₂.1 := congr_arg Subtype.val heq
    have hcomap_eq : Ideal.comap ψ (Ideal.map ψ J₁.1) = Ideal.comap ψ (Ideal.map ψ J₂.1) := by
      rw [hmap_eq]
    rw [Ideal.comap_map_of_surjective ψ hψ_surj, Ideal.comap_map_of_surjective ψ hψ_surj,
      ← RingHom.ker_eq_comap_bot ψ, sup_eq_left.mpr h1, sup_eq_left.mpr h2] at hcomap_eq
    exact hcomap_eq
  -- Step 2: Apply `length_le_length_mvPoly_atPrime` + `localizationTwoStepEquiv`
  subst h𝔮C
  have hlen1 := length_le_length_mvPoly_atPrime (σ := σ) 𝔮_bar (π q)
  let eLoc := localizationTwoStepEquiv (C := C) T (extendedPrime σ 𝔮_bar).primeCompl hT_le
  have heq : eLoc (algebraMap (MvPolynomial σ B) (Localization.AtPrime (extendedPrime σ 𝔮_bar))
        (MvPolynomial.C (π q))) =
      algebraMap C _ (algebraMap (MvPolynomial σ B) C (MvPolynomial.C (π q))) :=
    localizationTwoStepEquiv_algebraMap (C := C) T (extendedPrime σ 𝔮_bar).primeCompl hT_le
      (MvPolynomial.C (π q))
  have hlen2 := length_quot_span_eq_of_ringEquiv eLoc
    (algebraMap (MvPolynomial σ B) (Localization.AtPrime (extendedPrime σ 𝔮_bar))
      (MvPolynomial.C (π q)))
  rw [heq] at hlen2
  exact hlen0.trans (hlen1.trans (hlen2.le.trans hlen))

end Helpers

section MainTheorem

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- Core proof of `length_quot_le_resultant_exp` with an abstract ring `B ≃+* CoordRing 𝔭` so
`MvPolynomial _ B` and `Localization T` stay at shallow typeclass depth with a single `CommRing B`. -/
private lemma length_quot_le_resultant_exp_core
    {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]
    {𝔭 𝔮 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (h𝔮 : AdmissiblePrime 𝔮) (hpq : 𝔭 ≤ 𝔮)
    {m : ℕ} (hdim_p : HasDim h𝔭 (m + 1)) (hdim_q : HasDim h𝔮 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) (hQ_not_p : Q ∉ 𝔭)
    {e : ℕ} (hndvd : ¬ (chowForm h𝔮 hdim_q ^ (e + 1) ∣ resultant h𝔭 hdim_p hQ_hom))
    {B : Type u} [CommRing B] [IsDomain B] (eB : B ≃+* CoordRing 𝔭) :
    haveI : (affPrime 𝔮).IsPrime := affPrime_isPrime h𝔮
    Module.length (Localization.AtPrime (affPrime 𝔮))
      (Localization.AtPrime (affPrime 𝔮) ⧸
        Ideal.map (algebraMap (MvPolynomial (Fin 3) R₀) (Localization.AtPrime (affPrime 𝔮)))
          (affPrime 𝔭 ⊔ Ideal.span {dehomogR R₀ Q})) ≤ (e : ENat) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  have : IsDomain (CoordRing 𝔮) := coordRing_isDomain h𝔮
  have haff_sub : affPrime 𝔭 ≤ affPrime 𝔮 := Ideal.map_mono hpq
  have : (affPrime 𝔮).IsPrime := affPrime_isPrime h𝔮
  let πB : MvPolynomial (Fin 3) R₀ →+* B := eB.symm.toRingHom.comp (Ideal.Quotient.mk (affPrime 𝔭))
  have hπB_surj : Function.Surjective πB := eB.symm.surjective.comp Ideal.Quotient.mk_surjective
  have hker_πB : RingHom.ker πB = affPrime 𝔭 := by
    ext x
    change eB.symm (Ideal.Quotient.mk (affPrime 𝔭) x) = 0 ↔ x ∈ affPrime 𝔭
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => eB.symm.injective (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  let 𝔮_bar : Ideal B := Ideal.map πB (affPrime 𝔮)
  have h𝔮_bar_prime : 𝔮_bar.IsPrime :=
    Ideal.map_isPrime_of_surjective hπB_surj (by rw [hker_πB]; exact haff_sub)
  let q_bar : B := πB (dehomogR R₀ Q)
  let ι_BF : B →+* FuncField 𝔭 := (algebraMap (CoordRing 𝔭) (FuncField 𝔭)).comp eB.toRingHom
  have hι_BF_inj : Function.Injective ι_BF :=
    (IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭)).comp eB.injective
  have hι_BF_πB : ∀ g : MvPolynomial (Fin 3) R₀,
      ι_BF (πB g) = algebraMap (CoordRing 𝔭) (FuncField 𝔭) (Ideal.Quotient.mk (affPrime 𝔭) g) :=
    fun g => by
      dsimp only [ι_BF, πB]
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change algebraMap (CoordRing 𝔭) (FuncField 𝔭) (eB (eB.symm _)) = _
      rw [eB.apply_symm_apply]
  -- Step 1: DVR `A₀ = (R1 R₀ (m + 1))_{⟨F_𝔮⟩}` with uniformizer `ϖ` and fraction field `E = E1 R₀ (m + 1)`
  let R1m := R1 R₀ (m + 1)
  let Fq : R1m := chowForm h𝔮 hdim_q
  have hFq_irr : Irreducible Fq := chowForm_irreducible h𝔮 hdim_q
  let 𝔓 : Ideal R1m := Ideal.span {Fq}
  have h𝔓_prime : 𝔓.IsPrime := (Ideal.span_singleton_prime hFq_irr.ne_zero).mpr hFq_irr.prime
  let A₀ := Localization.AtPrime 𝔓
  obtain ⟨hdvr, hϖ_irr, hϖ_ndvd⟩ := isDiscreteValuationRing_atPrime_span_irreducible hFq_irr
  have : IsDiscreteValuationRing A₀ := hdvr
  let ϖ : A₀ := algebraMap R1m A₀ Fq
  let E := E1 R₀ (m + 1)
  have hE_unit : ∀ s : 𝔓.primeCompl, IsUnit (algebraMap R1m E s.1) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero (Ideal.primeCompl_le_nonZeroDivisors 𝔓 s.2)
        (IsFractionRing.injective R1m E (h0.trans (map_zero _).symm))
  let fA₀E : A₀ →+* E := IsLocalization.lift (M := 𝔓.primeCompl) hE_unit
  have hfA₀E_frac : @IsFractionRing A₀ _ E _ fA₀E.toAlgebra := isFractionRing_atPrime 𝔓
  have hA₀E_compat : ∀ g : R1m, fA₀E (algebraMap R1m A₀ g) = algebraMap R1m E g :=
    fun g => IsLocalization.lift_eq hE_unit g
  -- Step 2: `L = L1 𝔭 (m + 1)` and `fEL = embE1 h𝔭 hdim_p`
  let L := L1 𝔭 (m + 1)
  let fEL : E →+* L := embE1 h𝔭 hdim_p
  -- Step 3: Polynomial extension `S_aff = B[u_{<m+1, 1..3}]` and prime `𝔮C`
  let S_aff := MvPolynomial (Fin (m + 1) × Fin 3) B
  let 𝔮C : Ideal S_aff := extendedPrime (Fin (m + 1) × Fin 3) 𝔮_bar
  have h𝔮C_prime : 𝔮C.IsPrime := extendedPrime_isPrime (Fin (m + 1) × Fin 3) 𝔮_bar
  -- Step 4: Map `φ_aff : R1m →+* S_aff` compatible with `phiRowsLt 𝔭 (m + 1)` and `phiChow 𝔮 m`
  let φ_aff : R1m →+* S_aff :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (πB.comp MvPolynomial.C))
      (fun p : Fin (m + 1) × Fin 4 =>
        Fin.cases
          (-∑ i : Fin 3, MvPolynomial.X (p.1, i) * MvPolynomial.C (πB (MvPolynomial.X i)))
          (fun i : Fin 3 => MvPolynomial.X (p.1, i))
          p.2)
  let ι_SS1 : S_aff →+* S1 𝔭 (m + 1) := MvPolynomial.map ι_BF
  have hι_SS1_inj : Function.Injective ι_SS1 := MvPolynomial.map_injective _ hι_BF_inj
  have hφ_rows : ι_SS1.comp φ_aff = (phiRowsLt 𝔭 (m + 1)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ_aff, ι_SS1,
        MvPolynomial.eval₂Hom_C, phiRowsLt, MvPolynomial.aeval_C]
      rw [MvPolynomial.map_C, hι_BF_πB,
        IsScalarTower.algebraMap_apply R₀ (FuncField 𝔭) (S1 𝔭 (m + 1)),
        IsScalarTower.algebraMap_apply R₀ (CoordRing 𝔭) (FuncField 𝔭)]
      rfl
    · intro p
      rcases p with ⟨j, k⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ_aff, ι_SS1,
          MvPolynomial.eval₂Hom_X', Fin.cases_zero, map_neg, map_sum, map_mul,
          phiRowsLt, MvPolynomial.aeval_X, linForm, xiAff]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MvPolynomial.map_X, MvPolynomial.map_C, hι_BF_πB]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ_aff, ι_SS1,
          MvPolynomial.eval₂Hom_X', Fin.cases_succ, phiRowsLt, MvPolynomial.aeval_X]
        exact MvPolynomial.map_X _ _
  -- Compatibility mod `𝔮C` with `phiChow 𝔮 m`
  let π_pq : B →+* CoordRing 𝔮 :=
    (Ideal.Quotient.lift (affPrime 𝔭) (Ideal.Quotient.mk (affPrime 𝔮)) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (haff_sub hx)).comp eB.toRingHom
  have hπ_pq_πB : ∀ g : MvPolynomial (Fin 3) R₀, π_pq (πB g) = Ideal.Quotient.mk (affPrime 𝔮) g :=
    fun g => by
      dsimp only [π_pq, πB]
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change Ideal.Quotient.lift _ _ _ (eB (eB.symm _)) = _
      rw [eB.apply_symm_apply]; rfl
  have hπ_ker : ∀ x : B, π_pq x = 0 ↔ x ∈ 𝔮_bar := fun x => by
    obtain ⟨f, rfl⟩ := hπB_surj x
    rw [hπ_pq_πB f, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hf; exact Ideal.mem_map_of_mem πB hf
    · intro hf
      rw [show 𝔮_bar = Ideal.map πB (affPrime 𝔮) from rfl,
        Ideal.mem_map_iff_of_surjective πB hπB_surj] at hf
      rcases hf with ⟨g, hg, hgf⟩
      have hsub : f - g ∈ affPrime 𝔭 := by
        rw [← hker_πB]
        change πB (f - g) = 0
        rw [map_sub, hgf, sub_self]
      have : f = (f - g) + g := by ring
      rw [this]; exact (affPrime 𝔮).add_mem (haff_sub hsub) hg
  let redQ : S_aff →+* MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔮) :=
    MvPolynomial.map ((algebraMap (CoordRing 𝔮) (FuncField 𝔮)).comp π_pq)
  have hredQ_ker : ∀ f : S_aff, redQ f = 0 ↔ f ∈ 𝔮C := fun f => by
    rw [show 𝔮C = extendedPrime (Fin (m + 1) × Fin 3) 𝔮_bar from rfl, mem_extendedPrime_iff]
    change MvPolynomial.map _ f = 0 ↔ _
    rw [MvPolynomial.ext_iff]
    refine forall_congr' fun α => ?_
    simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      RingHom.comp_apply]
    constructor
    · intro h0
      exact (hπ_ker _).mp (IsFractionRing.injective (CoordRing 𝔮) (FuncField 𝔮) (h0.trans (map_zero _).symm))
    · intro hm; rw [(hπ_ker _).mpr hm, map_zero]
  have hredQ_φ : redQ.comp φ_aff = (phiChow 𝔮 m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, redQ, φ_aff,
        MvPolynomial.eval₂Hom_C, phiChow, MvPolynomial.aeval_C]
      rw [MvPolynomial.map_C, RingHom.comp_apply, hπ_pq_πB,
        IsScalarTower.algebraMap_apply R₀ (FuncField 𝔮) (MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔮)),
        IsScalarTower.algebraMap_apply R₀ (CoordRing 𝔮) (FuncField 𝔮)]
      rfl
    · intro p
      rcases p with ⟨j, k⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, redQ, φ_aff,
          MvPolynomial.eval₂Hom_X', Fin.cases_zero, map_neg, map_sum, map_mul,
          phiChow, MvPolynomial.aeval_X, linForm, xiAff]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MvPolynomial.map_X, MvPolynomial.map_C, RingHom.comp_apply, hπ_pq_πB]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, redQ, φ_aff,
          MvPolynomial.eval₂Hom_X', Fin.cases_succ, phiChow, MvPolynomial.aeval_X]
        exact MvPolynomial.map_X _ _
  have hφ_mem_𝔮C : ∀ g : R1m, φ_aff g ∈ 𝔮C ↔ g ∈ 𝔓 := fun g => by
    rw [← hredQ_ker, show redQ (φ_aff g) = (redQ.comp φ_aff) g from rfl, hredQ_φ]
    change phiChow 𝔮 m g = 0 ↔ g ∈ Ideal.span {Fq}
    rw [phiChow_eq_zero_iff_dvd h𝔮 hdim_q g, Ideal.mem_span_singleton]
  -- Step 5: Intermediate localization `C = Localization (Submonoid.map φ_aff 𝔓.primeCompl)`
  let T : Submonoid S_aff := Submonoid.map φ_aff 𝔓.primeCompl
  have hT_le : T ≤ 𝔮C.primeCompl := by
    rintro _ ⟨g, hg, rfl⟩
    exact fun hmem => hg ((hφ_mem_𝔮C g).mp hmem)
  have hT_nzd : T ≤ nonZeroDivisors S_aff := hT_le.trans (Ideal.primeCompl_le_nonZeroDivisors 𝔮C)
  let C := Localization T
  have : IsDomain C := IsLocalization.isDomain_localization hT_nzd
  have hS_aff_C_inj : Function.Injective (algebraMap S_aff C) := IsLocalization.injective C hT_nzd
  let fA₀C : A₀ →+* C :=
    IsLocalization.map (M := 𝔓.primeCompl) (T := T) C φ_aff fun g hg => ⟨g, hg, rfl⟩
  have hA₀C_compat : ∀ g : R1m, fA₀C (algebraMap R1m A₀ g) = algebraMap S_aff C (φ_aff g) :=
    fun g => IsLocalization.map_eq _ g
  -- Embed `C ↪ L` via `ι_SL : S_aff →+* L`
  let ι_SL : S_aff →+* L := (algebraMap (S1 𝔭 (m + 1)) L).comp ι_SS1
  have hι_SL_inj : Function.Injective ι_SL :=
    (IsFractionRing.injective (S1 𝔭 (m + 1)) L).comp hι_SS1_inj
  have hT_unit_L : ∀ t : T, IsUnit (ι_SL t.1) := fun t =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero (hT_nzd t.2) (hι_SL_inj (h0.trans (map_zero _).symm))
  let fCL : C →+* L := IsLocalization.lift (M := T) hT_unit_L
  have hCL_compat : ∀ f : S_aff, fCL (algebraMap S_aff C f) = ι_SL f :=
    fun f => IsLocalization.lift_eq hT_unit_L f
  have hCL_inj : Function.Injective fCL := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨f, t⟩, hx_eq⟩ := IsLocalization.mk'_surjective T x
    dsimp only at hx_eq; subst hx_eq
    have hmul : ι_SL f = 0 := by
      rw [← hCL_compat f, ← IsLocalization.mk'_spec' C f t, map_mul, hx, mul_zero]
    rw [hι_SL_inj (hmul.trans (map_zero _).symm), IsLocalization.mk'_zero]
  have hcomm_CL : ∀ a : A₀, fEL (fA₀E a) = fCL (fA₀C a) := by
    have hEq : fEL.comp fA₀E = fCL.comp fA₀C := by
      apply IsLocalization.ringHom_ext 𝔓.primeCompl
      refine RingHom.ext fun g => ?_
      simp only [RingHom.comp_apply]
      rw [hA₀E_compat, hA₀C_compat, hCL_compat]
      change embE1 h𝔭 hdim_p (algebraMap R1m E g) = algebraMap (S1 𝔭 (m + 1)) L (ι_SS1 (φ_aff g))
      rw [embE1_algebraMap h𝔭 hdim_p g, show ι_SS1 (φ_aff g) = (ι_SS1.comp φ_aff) g from rfl, hφ_rows]
      rfl
    intro a; exact RingHom.congr_fun hEq a
  -- Step 6: `chowLead h𝔭 hdim_p` is a UNIT in `A₀`, hence `C ⊆ integralClosure A₀ L`!
  have hlead_not_mem : chowLead h𝔭 hdim_p ∉ 𝔓 := by
    rw [show 𝔓 = Ideal.span {Fq} from rfl, Ideal.mem_span_singleton]
    exact chowForm_not_dvd_chowLead h𝔭 h𝔮 hdim_p hdim_q
  have hlead_unit : IsUnit (algebraMap R1m A₀ (chowLead h𝔭 hdim_p)) :=
    IsLocalization.map_units (M := 𝔓.primeCompl) A₀ (⟨chowLead h𝔭 hdim_p, hlead_not_mem⟩ : 𝔓.primeCompl)
  obtain ⟨u_lead, hu_lead⟩ := hlead_unit
  have hC_int : ∀ x : C, @IsIntegral A₀ L _ _ (fEL.comp fA₀E).toAlgebra (fCL x) := by
    let _ : Algebra A₀ L := (fEL.comp fA₀E).toAlgebra
    let Ω := Omega R₀ (m + 1)
    let fA₀Ω : A₀ →+* Ω := (algebraMap E Ω).comp fA₀E
    have hR1A₀Ω : ∀ g : R1m, fA₀Ω (algebraMap R1m A₀ g) = algebraMap R1m Ω g := fun g => by
      dsimp only [fA₀Ω]
      rw [RingHom.comp_apply, hA₀E_compat, ← IsScalarTower.algebraMap_apply R1m E Ω]
    have hxi_int : ∀ i : Fin 3, IsIntegral A₀ (algebraMap (FuncField 𝔭) L (xiAff 𝔭 i)) := by
      intro i
      let _ : Algebra E L := fEL.toAlgebra
      have : FiniteDimensional E L := L1_finiteDimensional h𝔭 hdim_p
      let σ₀ : L →ₐ[E] Ω := IsAlgClosed.lift
      have hmul_intR1 : IsIntegral R1m
          (algebraMap R1m Ω (chowLead h𝔭 hdim_p) * betaPoint h𝔭 hdim_p σ₀ i.succ) :=
        chowLead_mul_betaPoint_isIntegral h𝔭 hdim_p σ₀ i.succ
      have hmul_intA₀ : @IsIntegral A₀ Ω _ _ fA₀Ω.toAlgebra
          (algebraMap R1m Ω (chowLead h𝔭 hdim_p) * betaPoint h𝔭 hdim_p σ₀ i.succ) := by
        obtain ⟨p, hp_monic, hp_eval⟩ := hmul_intR1
        refine ⟨p.map (algebraMap R1m A₀), hp_monic.map _, ?_⟩
        change Polynomial.eval₂ fA₀Ω _ (p.map (algebraMap R1m A₀)) = 0
        rw [Polynomial.eval₂_map]
        have hcomp : fA₀Ω.comp (algebraMap R1m A₀) = algebraMap R1m Ω := RingHom.ext hR1A₀Ω
        rw [hcomp]; exact hp_eval
      have hβ_int : @IsIntegral A₀ Ω _ _ fA₀Ω.toAlgebra (betaPoint h𝔭 hdim_p σ₀ i.succ) := by
        let _ : Algebra A₀ Ω := fA₀Ω.toAlgebra
        have hprod := IsIntegral.mul (isIntegral_algebraMap (R := A₀) (x := (u_lead⁻¹ : A₀ˣ).1)) hmul_intA₀
        have heq : fA₀Ω (u_lead⁻¹ : A₀ˣ).1 *
            (algebraMap R1m Ω (chowLead h𝔭 hdim_p) * betaPoint h𝔭 hdim_p σ₀ i.succ) =
            betaPoint h𝔭 hdim_p σ₀ i.succ := by
          rw [← hR1A₀Ω, ← hu_lead, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        exact heq ▸ hprod
      obtain ⟨p, hp_monic, hp_eval⟩ := hβ_int
      refine ⟨p, hp_monic, ?_⟩
      apply σ₀.injective
      rw [map_zero]
      change σ₀.toRingHom (Polynomial.eval₂ (fEL.comp fA₀E) (algebraMap (FuncField 𝔭) L (xiAff 𝔭 i)) p) = 0
      rw [Polynomial.hom_eval₂]
      have hσ_comp : σ₀.toRingHom.comp (fEL.comp fA₀E) = fA₀Ω := by
        ext a
        dsimp only [fA₀Ω]
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        exact σ₀.commutes (fA₀E a)
      change Polynomial.eval₂ (σ₀.toRingHom.comp (fEL.comp fA₀E))
        (σ₀ (algebraMap (FuncField 𝔭) L (xiAff 𝔭 i))) p = 0
      rw [hσ_comp]
      exact hp_eval
    have hS_aff_int : ∀ f : S_aff, IsIntegral A₀ (ι_SL f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C r =>
        obtain ⟨g, rfl⟩ := hπB_surj r
        induction g using MvPolynomial.induction_on with
        | C c =>
          have heq : ι_SL (MvPolynomial.C (πB (MvPolynomial.C c))) =
              algebraMap A₀ L (algebraMap R1m A₀ (MvPolynomial.C c)) := by
            change _ = fEL (fA₀E (algebraMap R1m A₀ (MvPolynomial.C c)))
            rw [hcomm_CL, hA₀C_compat, hCL_compat]
            congr 1
            dsimp only [φ_aff]
            rw [MvPolynomial.eval₂Hom_C]
            rfl
          rw [heq]; exact isIntegral_algebraMap
        | add g₁ g₂ ih₁ ih₂ =>
          rw [map_add, map_add, map_add]; exact IsIntegral.add ih₁ ih₂
        | mul_X g i ih =>
          rw [map_mul, map_mul, map_mul]
          have hXi : ι_SL (MvPolynomial.C (πB (MvPolynomial.X i))) =
              algebraMap (FuncField 𝔭) L (xiAff 𝔭 i) := by
            dsimp only [ι_SL, ι_SS1]
            rw [RingHom.comp_apply, MvPolynomial.map_C, hι_BF_πB,
              IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 (m + 1)) L,
              MvPolynomial.algebraMap_eq]
            rfl
          rw [hXi]; exact IsIntegral.mul ih (hxi_int i)
      | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact IsIntegral.add ih₁ ih₂
      | mul_X f p ih =>
        rw [map_mul]
        refine IsIntegral.mul ih ?_
        have hX : ι_SL (MvPolynomial.X p) =
            algebraMap A₀ L (algebraMap R1m A₀ (MvPolynomial.X (p.1, p.2.succ))) := by
          change _ = fEL (fA₀E (algebraMap R1m A₀ (MvPolynomial.X (p.1, p.2.succ))))
          rw [hcomm_CL, hA₀C_compat, hCL_compat]
          congr 1
          dsimp only [φ_aff]
          rw [MvPolynomial.eval₂Hom_X']
          rfl
        rw [hX]; exact isIntegral_algebraMap
    intro x
    obtain ⟨⟨f, t⟩, hx_eq⟩ := IsLocalization.mk'_surjective T x
    dsimp only at hx_eq; subst hx_eq
    rcases t.2 with ⟨g, hg, hgt⟩
    have hx_mul : IsLocalization.mk' C f t =
        fA₀C (IsLocalization.mk' A₀ 1 ⟨g, hg⟩) * algebraMap S_aff C f := by
      have hunit_t : IsUnit (algebraMap S_aff C t.1) := IsLocalization.map_units C t
      apply hunit_t.mul_left_cancel
      rw [IsLocalization.mk'_spec' C f t, ← mul_assoc, ← hgt, ← hA₀C_compat g, ← map_mul,
        IsLocalization.mk'_spec' A₀ 1 ⟨g, hg⟩, map_one, map_one, one_mul]
    rw [hx_mul, map_mul, ← hcomm_CL, hCL_compat]
    exact IsIntegral.mul (isIntegral_algebraMap (R := A₀) (x := IsLocalization.mk' A₀ 1 ⟨g, hg⟩))
      (hS_aff_int f)
  -- Step 7: `L = Frac(C)` by clearing denominators in `B`
  have hclear_S1 : ∀ f : S1 𝔭 (m + 1), ∃ (d : B) (g : S_aff),
      d ≠ 0 ∧ MvPolynomial.C (ι_BF d) * f = ι_SS1 g := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨⟨num, den⟩, ha⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (CoordRing 𝔭)) a
      dsimp only at ha
      refine ⟨eB.symm den.1, MvPolynomial.C (eB.symm num),
        fun h0 => nonZeroDivisors.ne_zero den.2 (eB.symm.injective (h0.trans (map_zero _).symm)), ?_⟩
      have hden : ι_BF (eB.symm den.1) = algebraMap (CoordRing 𝔭) (FuncField 𝔭) den.1 := by
        dsimp only [ι_BF]; rw [RingHom.comp_apply]; change algebraMap _ _ (eB (eB.symm _)) = _
        rw [eB.apply_symm_apply]
      have hnum : ι_BF (eB.symm num) = algebraMap (CoordRing 𝔭) (FuncField 𝔭) num := by
        dsimp only [ι_BF]; rw [RingHom.comp_apply]; change algebraMap _ _ (eB (eB.symm _)) = _
        rw [eB.apply_symm_apply]
      rw [hden, ← MvPolynomial.C_mul, ← ha, IsLocalization.mk'_spec' (FuncField 𝔭) num den,
        show ι_SS1 (MvPolynomial.C (eB.symm num)) = MvPolynomial.C (ι_BF (eB.symm num)) from
          MvPolynomial.map_C _ _, hnum]
    | add f₁ f₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, g₁, hd₁, h₁⟩
      rcases ih₂ with ⟨d₂, g₂, hd₂, h₂⟩
      refine ⟨d₁ * d₂, MvPolynomial.C d₂ * g₁ + MvPolynomial.C d₁ * g₂, mul_ne_zero hd₁ hd₂, ?_⟩
      rw [map_mul, MvPolynomial.C_mul, mul_add, map_add, map_mul, map_mul]
      have hC : ∀ r : B, ι_SS1 (MvPolynomial.C r) = MvPolynomial.C (ι_BF r) :=
        fun r => MvPolynomial.map_C _ _
      rw [hC d₂, hC d₁, ← h₁, ← h₂]; ring
    | mul_X f p ih =>
      rcases ih with ⟨d, g, hd, h⟩
      refine ⟨d, g * MvPolynomial.X p, hd, ?_⟩
      rw [← mul_assoc, h, map_mul]
      exact congr_arg (ι_SS1 g * ·) (MvPolynomial.map_X ι_BF p).symm
  have hL_frac : ∀ y : L, ∃ c₁ c₂ : C, c₂ ≠ 0 ∧ fCL c₂ * y = fCL c₁ := by
    intro y
    obtain ⟨⟨num, den⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (S1 𝔭 (m + 1))) y
    dsimp only at hy
    obtain ⟨d₁, g₁, hd₁, h₁⟩ := hclear_S1 num
    obtain ⟨d₂, g₂, hd₂, h₂⟩ := hclear_S1 den.1
    have hg₂_ne : g₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h₂
      rcases mul_eq_zero.mp h₂ with hCd₂ | hden0
      · exact hd₂ (hι_BF_inj ((MvPolynomial.C_eq_zero.mp hCd₂).trans (map_zero ι_BF).symm))
      · exact nonZeroDivisors.ne_zero den.2 hden0
    have hcd_ne : MvPolynomial.C d₁ * g₂ ≠ 0 :=
      mul_ne_zero (fun h0 => hd₁ (MvPolynomial.C_eq_zero.mp h0)) hg₂_ne
    refine ⟨algebraMap S_aff C (MvPolynomial.C d₂ * g₁),
      algebraMap S_aff C (MvPolynomial.C d₁ * g₂),
      fun h0 => hcd_ne (hS_aff_C_inj (h0.trans (map_zero (algebraMap S_aff C)).symm)), ?_⟩
    rw [hCL_compat, hCL_compat]
    change algebraMap (S1 𝔭 (m + 1)) L (ι_SS1 (MvPolynomial.C d₁ * g₂)) * y =
      algebraMap (S1 𝔭 (m + 1)) L (ι_SS1 (MvPolynomial.C d₂ * g₁))
    have hmul_S1 : ι_SS1 (MvPolynomial.C d₁ * g₂) = MvPolynomial.C (ι_BF (d₁ * d₂)) * den.1 := by
      rw [map_mul, show ι_SS1 (MvPolynomial.C d₁) = MvPolynomial.C (ι_BF d₁) from MvPolynomial.map_C _ _,
        ← h₂, map_mul, MvPolynomial.C_mul, mul_assoc]
    have hnum_S1 : ι_SS1 (MvPolynomial.C d₂ * g₁) = MvPolynomial.C (ι_BF (d₁ * d₂)) * num := by
      rw [map_mul, show ι_SS1 (MvPolynomial.C d₂) = MvPolynomial.C (ι_BF d₂) from MvPolynomial.map_C _ _,
        ← h₁, map_mul, MvPolynomial.C_mul]; ring
    rw [hmul_S1, hnum_S1, map_mul, mul_assoc, ← hy, IsLocalization.mk'_spec' L num den, ← map_mul]
  -- Step 8: Apply `length_quot_le_of_dvr_hom` + `length_quot_le_via_surj_mvPoly_twoStep`!
  let q_C : C := algebraMap S_aff C (MvPolynomial.C q_bar)
  have hq_bar_ne : q_bar ≠ 0 := fun h0 => by
    have hmem : dehomogR R₀ Q ∈ affPrime 𝔭 := by rw [← hker_πB]; exact h0
    exact hQ_not_p ((mem_affPrime_iff_of_isHomogeneous h𝔭 hQ_hom).mp hmem)
  have hqC_ne : q_C ≠ 0 := fun h0 =>
    hq_bar_ne (MvPolynomial.C_eq_zero.mp (hS_aff_C_inj (h0.trans (map_zero (algebraMap S_aff C)).symm)))
  have hqC_L : fCL q_C = algebraMap (FuncField 𝔭) L
      (MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) Q) := by
    rw [show q_C = algebraMap S_aff C (MvPolynomial.C q_bar) from rfl, hCL_compat]
    change algebraMap (S1 𝔭 (m + 1)) L (MvPolynomial.map ι_BF (MvPolynomial.C (πB (dehomogR R₀ Q)))) = _
    rw [MvPolynomial.map_C, hι_BF_πB,
      IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 (m + 1)) L, MvPolynomial.algebraMap_eq]
    congr 2
    have h1 : (algebraMap (CoordRing 𝔭) (FuncField 𝔭)).comp
        ((Ideal.Quotient.mk (affPrime 𝔭)).comp (dehomogR R₀ : _ →+* _)) =
        MvPolynomial.eval₂Hom (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.coe_coe, MvPolynomial.eval₂Hom_C, dehomogR,
          MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply R₀ (CoordRing 𝔭) (FuncField 𝔭)]
        rfl
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [xiProj]
        · simp [xiProj, xiAff]
    exact RingHom.congr_fun h1 Q
  let normQ : A₀ := ((u_lead⁻¹ : A₀ˣ) : A₀) ^ D * algebraMap R1m A₀ (resultant h𝔭 hdim_p hQ_hom)
  have hnormQ : letI : Algebra E L := fEL.toAlgebra; fA₀E normQ = Algebra.norm E (fCL q_C) := by
    let _ : Algebra E L := fEL.toAlgebra
    dsimp only [normQ]
    rw [map_mul, map_pow, hA₀E_compat, resultant_algebraMap_E1 h𝔭 hdim_p hQ_hom, ← hqC_L,
      ← mul_assoc, ← hA₀E_compat, ← hu_lead, ← mul_pow, ← map_mul, Units.inv_mul, map_one,
      one_pow, one_mul]
  have hnormQ_ndvd : ¬ (ϖ ^ (e + 1) ∣ normQ) := by
    rintro ⟨y, hy⟩
    refine hϖ_ndvd (resultant h𝔭 hdim_p hQ_hom) e hndvd ⟨(u_lead : A₀) ^ D * y, ?_⟩
    have h1 := congr_arg (fun z : A₀ => (u_lead : A₀) ^ D * z) hy
    dsimp only [normQ] at h1
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul] at h1
    rw [h1]; ring
  let S : Submonoid C := Submonoid.map (algebraMap S_aff C) 𝔮C.primeCompl
  have hS0 : (0 : C) ∉ S := by
    rintro ⟨f, hf, hf0⟩
    exact hf (by rw [hS_aff_C_inj (hf0.trans (map_zero (algebraMap S_aff C)).symm)]; exact 𝔮C.zero_mem)
  have hres := length_quot_le_via_surj_mvPoly_twoStep (C := C) (σ := Fin (m + 1) × Fin 3)
    πB hπB_surj (affPrime 𝔮) (by rw [hker_πB]; exact haff_sub)
    𝔮_bar rfl 𝔮C rfl (dehomogR R₀ Q) T hT_le
    (length_quot_le_of_dvr_hom hϖ_irr fA₀E hfA₀E_frac fEL
      (L1_finiteDimensional h𝔭 hdim_p) (L1_isSeparable h𝔭 hdim_p)
      fA₀C fCL hcomm_CL hCL_inj hC_int hL_frac S hS0 hqC_ne hnormQ hnormQ_ndvd)
  rwa [hker_πB] at hres

/-- Local multiplicity bound from the Chow resultant: for admissible primes `𝔭 ≤ 𝔮` in
`MvPolynomial (Fin 4) R₀` with `HasDim h𝔭 (m + 1)` and `HasDim h𝔮 m`, and a homogeneous
polynomial `Q ∉ 𝔭` of degree `D`: if `F_𝔮 ^ (e + 1) ∤ R(𝔭, Q)` in `R1 R₀ (m + 1)`, then
the local length of `(R₀[x₁, x₂, x₃])_{affPrime 𝔮} ⧸ map (affPrime 𝔭 ⊔ ⟨dehomog Q⟩)` is at most `e`. -/
theorem length_quot_le_resultant_exp
    {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]
    {𝔭 𝔮 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (h𝔮 : AdmissiblePrime 𝔮) (hpq : 𝔭 ≤ 𝔮)
    {m : ℕ} (hdim_p : HasDim h𝔭 (m + 1)) (hdim_q : HasDim h𝔮 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) (hQ_not_p : Q ∉ 𝔭)
    {e : ℕ} (hndvd : ¬ (chowForm h𝔮 hdim_q ^ (e + 1) ∣ resultant h𝔭 hdim_p hQ_hom)) :
    haveI : (affPrime 𝔮).IsPrime := affPrime_isPrime h𝔮
    Module.length (Localization.AtPrime (affPrime 𝔮))
      (Localization.AtPrime (affPrime 𝔮) ⧸
        Ideal.map (algebraMap (MvPolynomial (Fin 3) R₀) (Localization.AtPrime (affPrime 𝔮)))
          (affPrime 𝔭 ⊔ Ideal.span {dehomogR R₀ Q})) ≤ (e : ENat) := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  exact length_quot_le_resultant_exp_core h𝔭 h𝔮 hpq hdim_p hdim_q hQ_hom hQ_not_p hndvd
    (RingEquiv.refl (CoordRing 𝔭))

end MainTheorem

end Nesterenko1996.ZeroEst
