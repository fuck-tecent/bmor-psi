import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartSpec
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26JacobianIdeal
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeUnramMinor

/-!
N3 node core: at a geometric node the Jacobian quotient has no derivations

Fitting-type comparison of the two coordinate systems on the local ring of a common
etale neighbourhood, see `node_minor` and `node_core`.
-/

open MvPolynomial Matrix

open KaehlerDifferential

namespace ParshinFibre.NodeUnram

section G1

theorem etale_restrict_bij (R A S M : Type) [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    [AddCommGroup M] [Module R M] [Module A M] [Module S M]
    [IsScalarTower R A M] [IsScalarTower R S M] [IsScalarTower A S M]
    [Algebra.FormallyEtale A S] :
    Function.Bijective (Derivation.compAlgebraMapL R A S M) := by
  let e := ((linearMapEquivDerivation R A (M := M)).symm.toEquiv.trans
    (LinearMap.liftBaseChangeEquiv S).toEquiv).trans
      (((tensorKaehlerEquivOfFormallyEtale R A S).arrowCongr (LinearEquiv.refl S M)).toEquiv.trans
        (linearMapEquivDerivation R S).toEquiv)
  have he (d : Derivation R A M) : (e d).compAlgebraMap A = d := by
    ext a
    change d.liftKaehlerDifferential.liftBaseChange S
      ((tensorKaehlerEquivOfFormallyEtale R A S).symm (D R S (algebraMap A S a))) = d a
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_one_tmul]
    exact Derivation.liftKaehlerDifferential_comp_D d a
  constructor
  · rintro d₁ d₂ h
    obtain ⟨d₁, rfl⟩ := e.surjective d₁
    obtain ⟨d₂, rfl⟩ := e.surjective d₂
    exact congrArg e ((he d₁).symm.trans (h.trans (he d₂)))
  · exact fun d => ⟨e d, he d⟩

/-- A derivation-like map along a ring hom `τ : P → R` into an `R`-module. -/
def DerAlong {k P R N : Type} [CommRing k] [CommRing P] [CommRing R] [Algebra k P]
    [AddCommGroup N] [Module R N] [Module k N] (τ : P →+* R) (d : P → N) : Prop :=
  (∀ x y, d (x + y) = d x + d y) ∧ (∀ (c : k) x, d (c • x) = c • d x) ∧
    (∀ x y, d (x * y) = τ x • d y + τ y • d x)

variable {k P R : Type} [CommRing k] [CommRing P] [CommRing R] [Algebra k P] [Algebra k R]
  {N : Type} [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

theorem DerAlong.map_one {τ : P →+* R} {d : P → N} (h : DerAlong (k := k) τ d) : d 1 = 0 := by
  have := h.2.2 1 1
  simp only [mul_one, map_one, one_smul] at this
  simpa using this

theorem DerAlong.map_zero {τ : P →+* R} {d : P → N} (h : DerAlong (k := k) τ d) : d 0 = 0 := by
  have := h.1 0 0
  rw [add_zero] at this
  simpa using this

theorem DerAlong.map_algebraMap {τ : P →+* R} {d : P → N} (h : DerAlong (k := k) τ d) (c : k) :
    d (algebraMap k P c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, h.2.1, h.map_one, smul_zero]

theorem derAlong_comp (D : Derivation k R N) (τ : P →ₐ[k] R) :
    DerAlong (k := k) τ.toRingHom (fun x => D (τ x)) := by
  refine ⟨fun x y => by simp, fun c x => by simp, fun x y => by simp [D.leibniz]⟩

theorem derAlong_comp' {τ : P →+* R} {d : P → N} (h : DerAlong (k := k) τ d) {P' : Type}
    [CommRing P'] [Algebra k P'] (ι : P' →ₐ[k] P) :
    DerAlong (k := k) (τ.comp ι.toRingHom) (fun x => d (ι x)) := by
  refine ⟨fun x y => by simp [h.1], fun c x => by simp [h.2.1], fun x y => by simp [h.2.2]⟩

variable [Algebra P R] [IsScalarTower k P R] [Algebra.FormallyEtale P R]

theorem etale_unique (D : Derivation k R N) (hD : ∀ x, D (algebraMap P R x) = 0) : D = 0 := by
  letI : Module P N := Module.compHom N (algebraMap P R)
  haveI : IsScalarTower P R N := ⟨fun x r n => by
    change (x • r) • n = algebraMap P R x • (r • n)
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower k P N := ⟨fun c x n => by
    change algebraMap P R (c • x) • n = c • (algebraMap P R x • n)
    rw [Algebra.smul_def c x, map_mul, ← IsScalarTower.algebraMap_apply k P R, mul_smul,
      algebraMap_smul]⟩
  apply (etale_restrict_bij k P R N).1
  rw [map_zero]
  ext x
  exact hD x

theorem etale_exists (d : P → N) (hd : DerAlong (k := k) (algebraMap P R) d) :
    ∃ D : Derivation k R N, ∀ x, D (algebraMap P R x) = d x := by
  letI : Module P N := Module.compHom N (algebraMap P R)
  haveI : IsScalarTower P R N := ⟨fun x r n => by
    change (x • r) • n = algebraMap P R x • (r • n)
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower k P N := ⟨fun c x n => by
    change algebraMap P R (c • x) • n = c • (algebraMap P R x • n)
    rw [Algebra.smul_def c x, map_mul, ← IsScalarTower.algebraMap_apply k P R, mul_smul,
      algebraMap_smul]⟩
  let d' : Derivation k P N :=
    { toFun := d
      map_add' := hd.1
      map_smul' := hd.2.1
      map_one_eq_zero' := hd.map_one
      leibniz' := hd.2.2 }
  obtain ⟨D, hD⟩ := (etale_restrict_bij k P R N).2 d'
  refine ⟨D, fun x => ?_⟩
  have := congrArg (fun E : Derivation k P N => E x) hD
  exact this

end G1

section G2h

variable {k P R : Type} [CommRing k] [CommRing P] [CommRing R] [Algebra k P] [Algebra k R]
  {N : Type} [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] {ι : Type} [Fintype ι] [DecidableEq ι]
  (π : MvPolynomial ι k →ₐ[k] P) (τ : P →+* R)

theorem chainA {d : P → N} (hd : DerAlong (k := k) τ d) (p : MvPolynomial ι k) :
    d (π p) = ∑ j, τ (π (pderiv j p)) • d (π (X j)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.algHom_C, hd.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, hd.1, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, hd.2.2, hp]
    simp only [Derivation.leibniz, map_add, map_mul, add_smul, Finset.sum_add_distrib,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, map_zero, zero_smul]
    have h1 : ∑ x, τ (π ((p • (if i = x then (1 : MvPolynomial ι k) else (0 : MvPolynomial ι k)) :
        MvPolynomial ι k))) • d (π (X x)) = τ (π p) • d (π (X i)) := by
      simp [smul_ite, apply_ite π, apply_ite τ]
    have h2 : ∑ x, τ (π ((X i : MvPolynomial ι k) • pderiv x p)) • d (π (X x)) =
        τ (π (X i)) • ∑ x, τ (π (pderiv x p)) • d (π (X x)) := by
      simp [Finset.smul_sum, mul_smul]
    rw [h1, h2]

/-- The vector-field map. -/
noncomputable def vf (z : ι → N) (p : MvPolynomial ι k) : N :=
  ∑ j, τ (π (pderiv j p)) • z j


theorem existsA (hπ : Function.Surjective π) (hτ : ∀ (c : k) x, τ (c • x) = c • τ x) {σ : Type}
    (f : σ → MvPolynomial ι k) (hker : RingHom.ker π = Ideal.span (Set.range f))
    (z : ι → N) (hz : ∀ i, ∑ j, τ (π (pderiv j (f i))) • z j = 0) :
    ∃ d : P → N, DerAlong (k := k) τ d ∧ ∀ j, d (π (X j)) = z j := by
  have vadd : ∀ p q, vf π τ z (p + q) = vf π τ z p + vf π τ z q := by
    intro p q
    simp [vf, add_smul, Finset.sum_add_distrib]
  have vsub : ∀ p q, vf π τ z (p - q) = vf π τ z p - vf π τ z q := by
    intro p q
    simp [vf, sub_smul, Finset.sum_sub_distrib]
  have vsmul : ∀ (c : k) p, vf π τ z (c • p) = c • vf π τ z p := by
    intro c p
    simp only [vf, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(pderiv j).map_smul c p, map_smul π, hτ, smul_assoc]
  have vmul : ∀ p q, vf π τ z (p * q) = τ (π p) • vf π τ z q + τ (π q) • vf π τ z p := by
    intro p q
    simp only [vf, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_smul,
      Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  have vX : ∀ j, vf π τ z (X j) = z j := by
    intro j
    simp [vf, pderiv_X, Pi.single_apply]
  have hk : ∀ p, π p = 0 → vf π τ z p = 0 := by
    intro p hp
    have hp' : p ∈ Ideal.span (Set.range f) := by
      rw [← hker]
      exact hp
    induction hp' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | zero => simp [vf]
    | add a b ha hb iha ihb =>
      have ha' : a ∈ RingHom.ker π := hker ▸ ha
      have hb' : b ∈ RingHom.ker π := hker ▸ hb
      rw [vadd, iha ha', ihb hb', add_zero]
    | smul a b hb ih =>
      have hb0 : π b = 0 := (hker ▸ hb : b ∈ RingHom.ker π)
      rw [smul_eq_mul, vmul, ih hb0, hb0, map_zero, smul_zero, zero_smul, add_zero]
  have wd : ∀ p q, π p = π q → vf π τ z p = vf π τ z q := by
    intro p q h
    rw [← sub_eq_zero, ← vsub]
    apply hk
    rw [map_sub, h, sub_self]
  let s := Function.surjInv hπ
  have hs : ∀ x, π (s x) = x := Function.surjInv_eq hπ
  refine ⟨fun x => vf π τ z (s x), ⟨fun x y => ?_, fun c x => ?_, fun x y => ?_⟩, fun j => ?_⟩
  · beta_reduce
    rw [wd (s (x + y)) (s x + s y) (by rw [map_add, hs, hs, hs]), vadd]
  · beta_reduce
    rw [wd (s (c • x)) (c • s x) (by rw [map_smul, hs, hs]), vsmul]
  · beta_reduce
    rw [wd (s (x * y)) (s x * s y) (by rw [map_mul, hs, hs, hs]), vmul, hs, hs]
  · beta_reduce
    rw [wd (s (π (X j))) (X j) (hs _), vX]

end G2h


section Select

variable {K : Type} [Field K]

theorem exists_li_sub {ι V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (v : ι → V) (r : ℕ) (hr : r ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ f : Fin r → ι, LinearIndependent K (v ∘ f) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (K := K) v
  have hfin : Finite κ := hli.finite
  let _ := Fintype.ofFinite κ
  have hc : Fintype.card κ = Module.finrank K (Submodule.span K (Set.range v)) := by
    rw [← hsp, finrank_span_eq_card hli]
  let g : Fin r ↪ κ := (Fin.castLEEmb (by omega)).trans (Fintype.equivFin κ).symm.toEmbedding
  refine ⟨a ∘ g, ?_⟩
  exact hli.comp g g.injective

theorem exists_minor_ne_zero {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (A : Matrix ι σ K) (r : ℕ) (hr : r ≤ A.rank) :
    ∃ (ρ : Fin r → ι) (κ : Fin r → σ), (A.submatrix ρ κ).det ≠ 0 := by
  classical
  rw [rank_eq_finrank_span_cols] at hr
  obtain ⟨κ, hκ⟩ := exists_li_sub (K := K) Aᵀ r hr
  let B : Matrix ι (Fin r) K := A.submatrix id κ
  have hB : B.rank = r := by
    rw [← rank_transpose]
    have : LinearIndependent K Bᵀ.row := by
      convert hκ using 1
      funext i j
      rfl
    rw [this.rank_matrix, Fintype.card_fin]
  rw [rank_eq_finrank_span_row] at hB
  obtain ⟨ρ, hρ⟩ := exists_li_sub (K := K) B.row r hB.ge
  refine ⟨ρ, κ, ?_⟩
  rw [← nonsingular_iff_det_ne_zero]
  apply Nonsingular.of_linearIndependent_row
  convert hρ using 1
  funext i j
  rfl

theorem exists_minor_of_ker {m : ℕ} (G : Matrix (Fin (m+1)) (Fin (m+2)) K)
    (hk : Module.finrank K (LinearMap.ker G.mulVecLin) ≤ 2) :
    ∃ (ρ : Fin m → Fin (m+1)) (κ : Fin m → Fin (m+2)), (G.submatrix ρ κ).det ≠ 0 := by
  apply exists_minor_ne_zero
  have h := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [Module.finrank_fin_fun] at h
  change m ≤ Module.finrank K (LinearMap.range G.mulVecLin)
  omega

end Select


section Fit

variable {R : Type} [CommRing R]

/-- The ideal of all full square minors (any row and column selections). -/
def minorIdeal {m : ℕ} (F : Matrix (Fin (m+1)) (Fin (m+2)) R) : Ideal R :=
  Ideal.span {x | ∃ (σ : Fin (m+1) → Fin (m+1)) (τ : Fin (m+1) → Fin (m+2)),
    (F.submatrix σ τ).det = x}

theorem cramer_rel {m : ℕ} (F : Matrix (Fin (m+1)) (Fin (m+2)) R) (i : Fin (m+1))
    (ρ : Fin m → Fin (m+1)) (κ : Fin m → Fin (m+2)) :
    (F.submatrix ρ κ).det • F i + ∑ s : Fin m,
      ((-1) ^ ((s : ℕ) + 1) * (F.submatrix ((Fin.cons i ρ : Fin (m+1) → Fin (m+1)) ∘
        (s.succ).succAbove) κ).det) • F (ρ s) =
      fun c => (F.submatrix (Fin.cons i ρ) (Fin.cons c κ : Fin (m+1) → Fin (m+2))).det := by
  funext c
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, submatrix_apply,
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  congr 1
  · rw [mul_comm]
    congr 2
  · apply Finset.sum_congr rfl
    intro s _
    rw [mul_comm _ (F (ρ s) c), ← mul_assoc, mul_comm (F (ρ s) c)]
    congr 2

section Proj

variable {m : ℕ} (F : Matrix (Fin (m+1)) (Fin (m+2)) R) (ρ : Fin m → Fin (m+1))
  (κ : Fin m → Fin (m+2)) (c : Fin 2 → Fin (m+2))

/-- Projection killing the rows `ρ` (using the invertible block on columns `κ`). -/
noncomputable def proj : (Fin (m+2) → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.funLeft R R c -
    (F.submatrix ρ c).vecMulLinear ∘ₗ (F.submatrix ρ κ)⁻¹.vecMulLinear ∘ₗ LinearMap.funLeft R R κ

theorem proj_apply (x : Fin (m+2) → R) :
    proj F ρ κ c x = x ∘ c - ((x ∘ κ) ᵥ* (F.submatrix ρ κ)⁻¹) ᵥ* (F.submatrix ρ c) := rfl

theorem proj_row (h : IsUnit (F.submatrix ρ κ).det) (s : Fin m) : proj F ρ κ c (F (ρ s)) = 0 := by
  rw [proj_apply]
  have h1 : F (ρ s) ∘ κ = Pi.single s 1 ᵥ* (F.submatrix ρ κ) := by
    rw [single_one_vecMul]; rfl
  have h2 : F (ρ s) ∘ c = Pi.single s 1 ᵥ* (F.submatrix ρ c) := by
    rw [single_one_vecMul]; rfl
  rw [h1, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.one_mul,
    ← h2, sub_self]

theorem proj_single (hc : Function.Injective c) (hk : ∀ t u, κ u ≠ c t) (t : Fin 2) :
    proj F ρ κ c (Pi.single (c t) 1) = Pi.single t 1 := by
  rw [proj_apply]
  have h1 : (Pi.single (c t) (1 : R) : Fin (m+2) → R) ∘ κ = 0 := by
    funext u
    simp [hk t u]
  have h2 : (Pi.single (c t) (1 : R) : Fin (m+2) → R) ∘ c = Pi.single t 1 := by
    funext u
    simp only [Function.comp_apply, Pi.single_apply, hc.eq_iff]
  rw [h1, h2, zero_vecMul, zero_vecMul, sub_zero]

theorem proj_mem (I : Ideal R) (x : Fin (m+2) → R) (hx : ∀ j, x j ∈ I) (t : Fin 2) :
    proj F ρ κ c x t ∈ I := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ (proj F ρ κ c) x, Finset.sum_apply]
  apply Ideal.sum_mem
  intro j _
  rw [Pi.smul_apply, smul_eq_mul]
  exact I.mul_mem_right _ (hx j)

end Proj


section Main

variable [IsLocalRing R] {m : ℕ}

theorem ker_le_two (F : Matrix (Fin (m+1)) (Fin (m+2)) R) (w : Fin 2 → R)
    (e : ((Fin (m+2) → R) ⧸ Submodule.span R (Set.range F)) ≃ₗ[R]
      ((Fin 2 → R) ⧸ Submodule.span R {w})) :
    Module.finrank (IsLocalRing.ResidueField R)
      (LinearMap.ker (F.map (IsLocalRing.residue R)).mulVecLin) ≤ 2 := by
  classical
  let G := F.map (IsLocalRing.residue R)
  have hy : ∀ t : Fin 2, ∃ y : Fin (m+2) → R,
      Submodule.Quotient.mk y = e.symm (Submodule.Quotient.mk (Pi.single t 1)) :=
    fun t => Submodule.Quotient.mk_surjective _ _
  choose y hy using hy
  let Y : Matrix (Fin 2) (Fin (m+2)) (IsLocalRing.ResidueField R) := Matrix.of fun t j => IsLocalRing.residue R (y t j)
  have key : ∀ x : Fin (m+2) → IsLocalRing.ResidueField R, G *ᵥ x = 0 → Y *ᵥ x = 0 → x = 0 := by
    intro x hG hY
    let ℓ : (Fin (m+2) → R) →ₗ[R] IsLocalRing.ResidueField R :=
      { toFun := fun v => ∑ j, IsLocalRing.residue R (v j) * x j
        map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, Finset.mul_sum,
            mul_assoc] }
    have hℓ : Submodule.span R (Set.range F) ≤ LinearMap.ker ℓ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have := congrFun hG i
      simpa [ℓ, G, Matrix.mulVec, dotProduct] using this
    let φ := (Submodule.span R (Set.range F)).liftQ ℓ hℓ
    have hψ : φ ∘ₗ e.symm.toLinearMap = 0 := by
      apply Submodule.linearMap_qext
      apply LinearMap.pi_ext'
      intro t
      apply LinearMap.ext_ring
      have := congrFun hY t
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.coe_single,
        LinearEquiv.coe_coe, LinearMap.zero_apply, LinearMap.zero_comp]
      rw [← hy t]
      simpa [φ, ℓ, Y, Matrix.mulVec, dotProduct] using this
    have hφ : φ = 0 := by
      have : φ = (φ ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap := by ext; simp
      rw [this, hψ, LinearMap.zero_comp]
    funext j
    have := congrArg (fun f => f (Submodule.Quotient.mk (Pi.single j 1))) hφ
    simpa [φ, ℓ, Pi.single_apply] using this
  let f := Y.mulVecLin ∘ₗ (LinearMap.ker G.mulVecLin).subtype
  have hinj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Subtype.ext
    rw [← sub_eq_zero]
    apply key
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha hb
      rw [Matrix.mulVec_sub, ha, hb, sub_zero]
    · have : Y *ᵥ a = Y *ᵥ b := hab
      rw [Matrix.mulVec_sub, this, sub_self]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fin_fun] at this

theorem fit (F : Matrix (Fin (m+1)) (Fin (m+2)) R) (w : Fin 2 → R)
    (e : ((Fin (m+2) → R) ⧸ Submodule.span R (Set.range F)) ≃ₗ[R]
      ((Fin 2 → R) ⧸ Submodule.span R {w})) (t : Fin 2) : w t ∈ minorIdeal F := by
  classical
  obtain ⟨ρ, κ, hd⟩ := exists_minor_of_ker _ (ker_le_two F w e)
  have hu : IsUnit (F.submatrix ρ κ).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    exact hd
  have hκ : Function.Injective κ := by
    intro a b hab
    by_contra hne
    apply hu.ne_zero
    exact det_zero_of_column_eq hne (fun k => by simp [hab])
  obtain ⟨c0, c1, hne, hc⟩ : ∃ x y, x ≠ y ∧ (Finset.univ.image κ)ᶜ = {x, y} := by
    rw [← Finset.card_eq_two, Finset.card_compl, Finset.card_image_of_injective _ hκ]
    simp
  let c : Fin 2 → Fin (m+2) := ![c0, c1]
  have hc_inj : Function.Injective c := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [c, hne, hne.symm]
  have hk : ∀ t u, κ u ≠ c t := by
    intro t u h
    have : c t ∈ (Finset.univ.image κ)ᶜ := by
      rw [hc]
      fin_cases t <;> simp [c]
    rw [Finset.mem_compl] at this
    exact this (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, h⟩)
  let I := minorIdeal F
  have hrow : ∀ i t, proj F ρ κ c (F i) t ∈ I := by
    intro i t
    have hr := congrArg (proj F ρ κ c) (cramer_rel F i ρ κ)
    rw [map_add, map_smul, map_sum] at hr
    simp only [map_smul, proj_row F ρ κ c hu, smul_zero, Finset.sum_const_zero, add_zero] at hr
    have hm : (hu.unit⁻¹ : Rˣ) * ((F.submatrix ρ κ).det * proj F ρ κ c (F i) t) ∈ I := by
      apply I.mul_mem_left
      have := congrFun hr t
      rw [Pi.smul_apply, smul_eq_mul] at this
      rw [this]
      apply proj_mem
      intro j
      exact Ideal.subset_span ⟨_, _, rfl⟩
    rwa [← mul_assoc, show ((hu.unit⁻¹ : Rˣ) : R) * (F.submatrix ρ κ).det = 1 from
      hu.val_inv_mul, one_mul] at hm
  let π' : (Fin (m+2) → R) →ₗ[R] (Fin 2 → R ⧸ I) :=
    (LinearMap.compLeft (Ideal.Quotient.mkₐ R I).toLinearMap (Fin 2)) ∘ₗ proj F ρ κ c
  have hπ : Submodule.span R (Set.range F) ≤ LinearMap.ker π' := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext t
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hrow i t)
  let πb := (Submodule.span R (Set.range F)).liftQ π' hπ
  let θ := πb ∘ₗ e.symm.toLinearMap ∘ₗ (Submodule.span R {w}).mkQ
  let P : Matrix (Fin 2) (Fin 2) (R ⧸ I) := Matrix.of fun s u => θ (Pi.single u 1) s
  have hθ : ∀ x, θ x = P *ᵥ (fun u => Ideal.Quotient.mk I (x u)) := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    funext s
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      P, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro u _
    have hs : (fun j => if u = j then (1:R) else 0) = Pi.single u 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [hs, Algebra.smul_def, mul_comm]
    rfl
  have hsurj : Function.Surjective P.mulVec := by
    intro z
    choose r hr using fun u => Ideal.Quotient.mk_surjective (I := I) (z u)
    let x0 : Fin (m+2) → R := ∑ u, r u • Pi.single (c u) 1
    have hx0 : proj F ρ κ c x0 = r := by
      simp only [x0, map_sum, map_smul, proj_single F ρ κ c hc_inj hk]
      funext u
      simp [Pi.single_apply]
    obtain ⟨x', hx'⟩ := (e.symm.surjective.comp (Submodule.mkQ_surjective _))
      (Submodule.Quotient.mk x0)
    refine ⟨fun u => Ideal.Quotient.mk I (x' u), ?_⟩
    rw [← hθ]
    have : θ x' = πb (Submodule.Quotient.mk x0) := by
      rw [← hx']
      rfl
    rw [this]
    funext u
    simp [πb, π', hx0, hr]
  have hP := Matrix.mulVec_surjective_iff_isUnit.mp hsurj
  have hw : P *ᵥ (fun u => Ideal.Quotient.mk I (w u)) = 0 := by
    rw [← hθ]
    simp [θ, (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self w)]
  have h0 : (fun u => Ideal.Quotient.mk I (w u)) = 0 := by
    have := congrArg (fun v => P⁻¹ *ᵥ v) hw
    simp only [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h0 t)


/-- Local Fitting comparison for a node: two derivation-universal coordinate systems. -/
theorem node_minor {k : Type} [CommRing k] [Algebra k R] (F : Matrix (Fin (m+1)) (Fin (m+2)) R)
    (y : Fin (m+2) → R) (u v : R) (huv : u * v = 0)
    (H1a : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (D : Derivation k R N) (i : Fin (m+1)), ∑ j, F i j • D (y j) = 0)
    (H1b : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (z : Fin (m+2) → N), (∀ i, ∑ j, F i j • z j = 0) → ∃ D : Derivation k R N, ∀ j, D (y j) = z j)
    (H1c : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (D : Derivation k R N), (∀ j, D (y j) = 0) → D = 0)
    (H2b : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (a b : N), v • a + u • b = 0 → ∃ D : Derivation k R N, D u = a ∧ D v = b)
    (H2c : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (D : Derivation k R N), D u = 0 → D v = 0 → D = 0) :
    u ∈ minorIdeal F ∧ v ∈ minorIdeal F := by
  classical
  let w : Fin 2 → R := ![v, u]
  let M := (Fin (m+2) → R) ⧸ Submodule.span R (Set.range F)
  let M' := (Fin 2 → R) ⧸ Submodule.span R {w}
  let g : Fin (m+2) → M := fun j => Submodule.Quotient.mk (Pi.single j 1)
  let g' : Fin 2 → M' := fun t => Submodule.Quotient.mk (Pi.single t 1)
  have hg : ∀ i, ∑ j, F i j • g j = 0 := by
    intro i
    have hq : ∑ j, F i j • g j = (Submodule.span R (Set.range F)).mkQ
        (∑ j, F i j • (Pi.single j (1:R) : Fin (m+2) → R)) := by
      simp [g, map_sum]
    rw [hq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : ∑ j, F i j • (Pi.single j (1:R) : Fin (m+2) → R) = F i := by
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hg' : v • g' 0 + u • g' 1 = 0 := by
    have hq : v • g' 0 + u • g' 1 = (Submodule.span R {w}).mkQ
        (v • (Pi.single 0 (1:R) : Fin 2 → R) + u • Pi.single 1 1) := by
      simp [g']
    rw [hq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : v • (Pi.single 0 (1:R) : Fin 2 → R) + u • Pi.single 1 1 = w := by
      funext l
      fin_cases l <;> simp [w]
    rw [this]
    exact Submodule.mem_span_singleton_self w
  obtain ⟨DM, hDM⟩ := H1b M g hg
  obtain ⟨DM', hDM'u, hDM'v⟩ := H2b M' (g' 0) (g' 1) hg'
  have hα : Submodule.span R (Set.range F) ≤
      LinearMap.ker (Fintype.linearCombination R (fun j => DM' (y j))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply]
    exact H1a M' DM' i
  let α : M →ₗ[R] M' := (Submodule.span R (Set.range F)).liftQ _ hα
  have hβ : Submodule.span R {w} ≤
      LinearMap.ker (Fintype.linearCombination R ![DM u, DM v]) := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      Fintype.linearCombination_apply]
    have h := DM.leibniz u v
    rw [huv, map_zero] at h
    simp [w, Fin.sum_univ_two, h, add_comm]
  let β : M' →ₗ[R] M := (Submodule.span R {w}).liftQ _ hβ
  have hαg : ∀ j, α (g j) = DM' (y j) := by
    intro j
    simp only [α, g]
    rw [Submodule.liftQ_apply, Fintype.linearCombination_apply]
    simp [Pi.single_apply]
  have hβg : ∀ t, β (g' t) = ![DM u, DM v] t := by
    intro t
    simp only [β, g']
    rw [Submodule.liftQ_apply, Fintype.linearCombination_apply]
    fin_cases t <;> simp [Fin.sum_univ_two]
  have e1 : α.compDer DM = DM' := by
    rw [← sub_eq_zero]
    apply H1c M'
    intro j
    simp [hDM, hαg]
  have e2 : β.compDer DM' = DM := by
    rw [← sub_eq_zero]
    apply H2c M
    · simp [hDM'u, hβg]
    · simp [hDM'v, hβg]
  have hext' : ∀ f₁ f₂ : M' →ₗ[R] M', (∀ t, f₁ (g' t) = f₂ (g' t)) → f₁ = f₂ := by
    intro f₁ f₂ h
    apply Submodule.linearMap_qext
    apply LinearMap.pi_ext'
    intro t
    apply LinearMap.ext_ring
    exact h t
  have hext : ∀ f₁ f₂ : M →ₗ[R] M, (∀ j, f₁ (g j) = f₂ (g j)) → f₁ = f₂ := by
    intro f₁ f₂ h
    apply Submodule.linearMap_qext
    apply LinearMap.pi_ext'
    intro j
    apply LinearMap.ext_ring
    exact h j
  have c1 : α ∘ₗ β = LinearMap.id := by
    apply hext'
    intro t
    have hu' : α (DM u) = DM' u := by rw [← e1]; rfl
    have hv' : α (DM v) = DM' v := by rw [← e1]; rfl
    fin_cases t
    · simp [hβg, hu', hDM'u]
    · simp [hβg, hv', hDM'v]
  have c2 : β ∘ₗ α = LinearMap.id := by
    apply hext
    intro j
    have : β (DM' (y j)) = DM (y j) := by rw [← e2]; rfl
    simp [hαg, this, hDM]
  let e : M ≃ₗ[R] M' := LinearEquiv.ofLinearMap α β c1 c2
  exact ⟨fit F w e 1, fit F w e 0⟩

end Main

end Fit


section CoreR

open Matrix

variable {k R KS KB Nd : Type} [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
  [CommRing KS] [Algebra k KS] [CommRing KB] [Algebra k KB] [CommRing Nd] [Algebra k Nd]
  [Algebra KB R] [IsScalarTower k KB R] [Algebra.FormallyEtale KB R]
  [Algebra Nd R] [IsScalarTower k Nd R] [Algebra.FormallyEtale Nd R]

theorem derAlong_sub {P : Type} [CommRing P] [Algebra k P] {N : Type} [AddCommGroup N]
    [Module R N] [Module k N] [IsScalarTower k R N] {τ : P →+* R} {d e : P → N}
    (hd : DerAlong (k := k) τ d) (he : DerAlong (k := k) τ e) :
    DerAlong (k := k) τ (fun x => d x - e x) := by
  refine ⟨fun x y => ?_, fun c x => ?_, fun x y => ?_⟩
  · simp only [hd.1, he.1]
    abel
  · simp only [hd.2.1, he.2.1, smul_sub]
  · simp only [hd.2.2, he.2.2, smul_sub]
    abel

theorem core_R {m : ℕ} (π : MvPolynomial (Fin (m+2)) k →ₐ[k] KS) (hπ : Function.Surjective π)
    (rel : Fin (m+1) → MvPolynomial (Fin (m+2)) k) (hker : RingHom.ker π = Ideal.span (Set.range rel))
    (ι : KB →ₐ[k] KS) (ρ : KS →ₐ[k] R) (hρι : ∀ x, ρ (ι x) = algebraMap KB R x)
    (hloc : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (e : KS → N), DerAlong (k := k) ρ.toRingHom e → (∀ x, e (ι x) = 0) → ∀ x, e x = 0)
    (πN : MvPolynomial (Fin 2) k →ₐ[k] Nd) (hπN : Function.Surjective πN)
    (hkerN : RingHom.ker πN = Ideal.span (Set.range fun _ : Unit => X 0 * X 1)) :
    let F : Matrix (Fin (m+1)) (Fin (m+2)) R := Matrix.of fun i j => ρ (π (pderiv j (rel i)))
    let u := algebraMap Nd R (πN (X 0))
    let v := algebraMap Nd R (πN (X 1))
    (u ∈ minorIdeal F ∧ v ∈ minorIdeal F) ∧
    (∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (z : Fin (m+2) → N), (∀ i, ∑ j, F i j • z j = 0) →
        ∃ D : Derivation k R N, ∀ j, D (ρ (π (X j))) = z j) ∧
    (∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (D : Derivation k R N), D u = 0 → D v = 0 → D = 0) := by
  intro F u v
  have hτN : ∀ (c : k) (x : Nd), algebraMap Nd R (c • x) = c • algebraMap Nd R x := by
    intro c x
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  have H1a : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (D : Derivation k R N) (i : Fin (m+1)), ∑ j, F i j • D (ρ (π (X j))) = 0 := by
    intro N _ _ _ _ D i
    have h := chainA π ρ.toRingHom (derAlong_comp D ρ) (rel i)
    have h0 : π (rel i) = 0 := by
      rw [← RingHom.mem_ker, hker]
      exact Ideal.subset_span ⟨i, rfl⟩
    simp only [h0, map_zero] at h
    rw [h]
    rfl
  have H1b : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (z : Fin (m+2) → N), (∀ i, ∑ j, F i j • z j = 0) →
        ∃ D : Derivation k R N, ∀ j, D (ρ (π (X j))) = z j := by
    intro N _ _ _ _ z hz
    obtain ⟨d, hd, hdz⟩ := existsA π ρ.toRingHom hπ (fun c x => map_smul ρ c x) rel hker z hz
    have hd' : DerAlong (k := k) (algebraMap KB R) (fun x => d (ι x)) := by
      have := derAlong_comp' hd ι
      have heq : ρ.toRingHom.comp ι.toRingHom = algebraMap KB R := by
        ext x
        exact hρι x
      rwa [heq] at this
    obtain ⟨D, hD⟩ := etale_exists (P := KB) _ hd'
    refine ⟨D, fun j => ?_⟩
    have hdiff := hloc N (fun x => D (ρ x) - d x) (derAlong_sub (derAlong_comp D ρ) hd)
      (fun x => by simp only [hρι, hD, sub_self])
    rw [← hdz j]
    exact sub_eq_zero.mp (hdiff _)
  have H1c : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (D : Derivation k R N), (∀ j, D (ρ (π (X j))) = 0) → D = 0 := by
    intro N _ _ _ _ D hD
    apply etale_unique (P := KB)
    intro x
    rw [← hρι]
    obtain ⟨p, hp⟩ := hπ (ι x)
    rw [← hp, chainA π ρ.toRingHom (derAlong_comp D ρ) p]
    simp [hD]
  have H2b : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (a b : N), v • a + u • b = 0 → ∃ D : Derivation k R N, D u = a ∧ D v = b := by
    intro N _ _ _ _ a b hab
    obtain ⟨d, hd, hdz⟩ := existsA πN (algebraMap Nd R) hπN hτN (fun _ : Unit => X 0 * X 1)
      hkerN ![a, b] (by
        intro _
        simp only [Fin.sum_univ_two, Derivation.leibniz, pderiv_X, smul_eq_mul]
        simpa [Pi.single_apply, u, v] using hab)
    obtain ⟨D, hD⟩ := etale_exists (P := Nd) _ hd
    exact ⟨D, by rw [hD, hdz]; rfl, by rw [hD, hdz]; rfl⟩
  have H2c : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
      (D : Derivation k R N), D u = 0 → D v = 0 → D = 0 := by
    intro N _ _ _ _ D hu hv
    apply etale_unique (P := Nd)
    intro x
    obtain ⟨p, rfl⟩ := hπN x
    have h := chainA πN _ (derAlong_comp D (IsScalarTower.toAlgHom k Nd R)) p
    change D (IsScalarTower.toAlgHom k Nd R (πN p)) = 0
    rw [h]
    apply Finset.sum_eq_zero
    intro j _
    fin_cases j
    · change _ • D (algebraMap Nd R (πN (X 0))) = 0
      rw [show D (algebraMap Nd R (πN (X 0))) = 0 from hu, smul_zero]
    · change _ • D (algebraMap Nd R (πN (X 1))) = 0
      rw [show D (algebraMap Nd R (πN (X 1))) = 0 from hv, smul_zero]
  have huv : u * v = 0 := by
    simp only [u, v, ← map_mul]
    have : πN (X 0 * X 1) = 0 := by
      rw [← RingHom.mem_ker, hkerN]
      exact Ideal.subset_span ⟨(), rfl⟩
    rw [this, map_zero]
  refine ⟨node_minor F (fun j => ρ (π (X j))) u v huv H1a H1b H1c H2b H2c, H1b, H2c⟩

end CoreR


section NodeCore

open Matrix

theorem unit_smul_eq_zero {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {r : R}
    (hr : IsUnit r) {n : N} (h : r • n = 0) : n = 0 := by
  obtain ⟨u, rfl⟩ := hr
  have := congrArg (fun x => (u⁻¹ : Rˣ) • x) h
  simp only [smul_zero] at this
  rwa [Units.smul_def, smul_smul, Units.inv_mul, one_smul] at this

theorem node_core {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (g : B) {m : ℕ}
    (Pr : Algebra.Presentation A (Localization.Away g) (Fin (m+2)) (Fin (m+1)))
    (Q : Ideal B) [Q.IsPrime] (hg : g ∉ Q) (hnode : ParshinFibre.NodeSpec.GeomNodeAt A B Q) :
    ∃ (L : Type) (_ : Field L) (σL : Localization.Away g →+* L),
      RingHom.ker σL = Q.map (algebraMap B (Localization.Away g)) ∧
      ∀ [Algebra (Localization.Away g) L] [Algebra A L]
        [IsScalarTower A (Localization.Away g) L],
        algebraMap (Localization.Away g) L = σL → ∀ D : Derivation A (Localization.Away g) L,
        (∀ j, D (ParshinThickness.maximalMinor Pr j) = 0) →
        (∀ j, σL (ParshinThickness.maximalMinor Pr j) = 0) → D = 0 := by
  classical
  obtain ⟨k, _, _, _, P', hP', hPQ, C, _, φ, ψ, Qc, hQc, hφ, hψ, hcomp, hQφ, hx⟩ := hnode
  let S := Localization.Away g
  let KB := TensorProduct A k B
  let R := Localization.AtPrime Qc
  let incB : B →ₐ[A] KB := Algebra.TensorProduct.includeRight
  let φR : KB →+* R := (algebraMap C R).comp φ
  have hmemQ : ∀ b : B, φ (incB b) ∈ Qc ↔ b ∈ Q := by
    intro b
    rw [← hPQ, ← hQφ]
    rfl
  have hunit : ∀ x : C, x ∉ Qc → IsUnit (algebraMap C R x) := fun x hx =>
    IsLocalization.map_units R (⟨x, hx⟩ : Qc.primeCompl)
  have hgu : IsUnit ((φR.comp incB.toRingHom) g) := hunit _ (by change φ (incB g) ∉ Qc; rw [hmemQ]; exact hg)
  let σ : S →+* R := IsLocalization.Away.lift g hgu
  have hσ : ∀ b, σ (algebraMap B S b) = φR (incB b) := IsLocalization.Away.lift_eq g hgu
  let L := IsLocalRing.ResidueField R
  let σL : S →+* L := (algebraMap R L).comp σ
  refine ⟨L, inferInstance, σL, ?_, ?_⟩
  · have hc : (RingHom.ker σL).comap (algebraMap B S) = Q := by
      ext b
      rw [Ideal.mem_comap, RingHom.mem_ker]
      simp only [σL, RingHom.comp_apply, hσ]
      change IsLocalRing.residue R (φR (incB b)) = 0 ↔ _
      rw [IsLocalRing.residue_eq_zero_iff, ← hmemQ]
      exact IsLocalization.AtPrime.to_map_mem_maximal_iff R Qc (φ (incB b))
    rw [← hc]
    exact (IsLocalization.map_under (Submonoid.powers g) S (RingHom.ker σL)).symm
  · intro _ _ _ hSL D hDm hσm
    letI : Algebra KB C := φ.toAlgebra
    letI : Algebra k C := (φ.comp (algebraMap k KB)).toAlgebra
    haveI : IsScalarTower k KB C := IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.Etale KB C := hφ
    haveI : Algebra.FormallyEtale C R := Algebra.FormallyEtale.of_isLocalization Qc.primeCompl
    haveI : Algebra.FormallyEtale KB R := Algebra.FormallyEtale.comp KB C R
    let Nd := NodeRing (0 : k)
    letI : Algebra Nd C := ψ.toAlgebra
    haveI : Algebra.Etale Nd C := hψ
    haveI : Algebra.FormallyEtale Nd R := Algebra.FormallyEtale.comp Nd C R
    haveI : IsScalarTower k Nd C := ⟨fun c x y => by
      change ψ (c • x) * y = φ (algebraMap k KB c) * (ψ x * y)
      rw [show c • x = algebraMap k Nd c * x from Algebra.smul_def c x, map_mul, hcomp, mul_assoc]⟩
    let πN : MvPolynomial (Fin 2) k →ₐ[k] Nd := Ideal.Quotient.mkₐ k _
    have hπN : Function.Surjective πN := Ideal.Quotient.mkₐ_surjective k _
    have hkerN : RingHom.ker πN =
        Ideal.span (Set.range fun _ : Unit => (X 0 * X 1 : MvPolynomial (Fin 2) k)) := by
      have h1 : RingHom.ker πN = Ideal.span {X 0 * X 1 - MvPolynomial.C 0} := by
        ext p
        rw [RingHom.mem_ker]
        change Ideal.Quotient.mk _ p = 0 ↔ _
        rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [h1, Set.range_const]
      simp
    let KS := TensorProduct A k S
    let Pk := Pr.baseChange k
    let π : MvPolynomial (Fin (m+2)) k →ₐ[k] KS := MvPolynomial.aeval Pk.val
    have hπ : Function.Surjective π := Pk.aeval_val_surjective
    have hker : RingHom.ker π = Ideal.span (Set.range Pk.relation) := by
      rw [Pk.span_range_relation_eq_ker, Pk.ker_eq_ker_aeval_val]
    have hval : ∀ j, Pk.val j = 1 ⊗ₜ Pr.val j := fun j => Algebra.Generators.baseChange_val k _ j
    obtain ⟨ρ, hρ⟩ : ∃ ρ : KS →ₐ[k] R, ∀ (c : k) (s : S), ρ (c ⊗ₜ s) = algebraMap k R c * σ s := by
      letI : Algebra A C := (φ.comp (algebraMap A KB)).toAlgebra
      haveI : IsScalarTower A k C := IsScalarTower.of_algebraMap_eq (fun a => by
        change φ (algebraMap A KB a) = φ (algebraMap k KB (algebraMap A k a))
        rw [← IsScalarTower.algebraMap_apply])
      have hcomm : ∀ a : A, σ (algebraMap A S a) = algebraMap A R a := by
        intro a
        change σ (algebraMap A S a) = φR (algebraMap A KB a)
        rw [IsScalarTower.algebraMap_apply A B S, hσ, AlgHom.commutes]
      let σA : S →ₐ[A] R := { σ with commutes' := hcomm }
      refine ⟨Algebra.TensorProduct.lift (Algebra.ofId k R) σA (fun _ _ => Commute.all _ _),
        fun c s => ?_⟩
      rw [Algebra.TensorProduct.lift_tmul]
      rfl
    let ι : KB →ₐ[k] KS := Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom A B S)
    have hρι : ∀ x, ρ (ι x) = algebraMap KB R x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul c b =>
        change ρ (Algebra.TensorProduct.map _ _ (c ⊗ₜ b)) = _
        rw [Algebra.TensorProduct.map_tmul, hρ]
        change algebraMap k R c * σ (algebraMap B S b) = _
        rw [hσ]
        change φR (algebraMap k KB c) * φR (incB b) = φR (c ⊗ₜ b)
        rw [← map_mul]
        congr 1
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        change (c ⊗ₜ[A] (1 : B)) * ((1 : k) ⊗ₜ b) = c ⊗ₜ b
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hloc : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
        (e : KS → N), DerAlong (k := k) ρ.toRingHom e → (∀ x, e (ι x) = 0) → ∀ x, e x = 0 := by
      intro N _ _ _ _ e he h0 x
      have h1 : ∀ s : S, e (1 ⊗ₜ s) = 0 := by
        intro s
        obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) s
        have hs := IsLocalization.mk'_spec S b (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
        have e1 : e (1 ⊗ₜ (algebraMap B S b)) = 0 := h0 (1 ⊗ₜ b)
        have e2 : e (1 ⊗ₜ (algebraMap B S (g ^ n))) = 0 := h0 (1 ⊗ₜ (g ^ n))
        have hmul := he.2.2 (1 ⊗ₜ IsLocalization.mk' S b (⟨g ^ n, n, rfl⟩ : Submonoid.powers g))
          (1 ⊗ₜ algebraMap B S (g ^ n))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hmul
        rw [hs, e1, e2, smul_zero, zero_add] at hmul
        apply unit_smul_eq_zero _ hmul.symm
        change IsUnit (ρ (1 ⊗ₜ algebraMap B S (g ^ n)))
        rw [hρ, map_one, one_mul, hσ, map_pow, map_pow]
        exact hgu.pow n
      induction x using TensorProduct.induction_on with
      | zero => exact he.map_zero
      | tmul c s =>
        have hcs : (c ⊗ₜ[A] s : KS) = (c ⊗ₜ 1) * (1 ⊗ₜ s) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have hc1 : (c ⊗ₜ[A] (1 : S) : KS) = ι (c ⊗ₜ 1) := by
          change _ = Algebra.TensorProduct.map _ _ _
          rw [Algebra.TensorProduct.map_tmul, map_one]
          rfl
        rw [hcs, he.2.2, h1, smul_zero, zero_add, hc1, h0, smul_zero]
      | add x y hx hy => rw [he.1, hx, hy, add_zero]
    obtain ⟨⟨hu, hv⟩, H1b, H2c⟩ := core_R π hπ Pk.relation hker ι ρ hρι hloc πN hπN hkerN
    let Jac : Matrix (Fin (m+1)) (Fin (m+2)) S :=
      Matrix.of fun i j => MvPolynomial.aeval Pr.val (pderiv j (Pr.relation i))
    have hσ1 : ∀ s : S, ρ (1 ⊗ₜ s) = σ s := by
      intro s
      rw [hρ, map_one, one_mul]
    have hincl : ∀ p : MvPolynomial (Fin (m+2)) A,
        MvPolynomial.aeval Pk.val (MvPolynomial.map (algebraMap A k) p) =
          (1 : k) ⊗ₜ (MvPolynomial.aeval Pr.val p) := by
      intro p
      rw [MvPolynomial.aeval_map_algebraMap]
      have hv : Pk.val = fun j => (Algebra.TensorProduct.includeRight : S →ₐ[A] KS) (Pr.val j) := by
        funext j
        rw [hval]
        rfl
      rw [hv, ← MvPolynomial.comp_aeval]
      rfl
    have hπX : ∀ j, ρ (π (X j)) = σ (Pr.val j) := by
      intro j
      simp only [π, MvPolynomial.aeval_X, hval, hσ1]
    have hF : ∀ i j, ρ (π (pderiv j (Pk.relation i))) = σ (Jac i j) := by
      intro i j
      simp only [Pk, Algebra.Presentation.baseChange_relation, MvPolynomial.pderiv_map]
      change ρ (MvPolynomial.aeval Pk.val _) = _
      rw [hincl, hσ1]
      rfl
    let z : Fin (m+2) → L := fun j => D (Pr.val j)
    have hdS : DerAlong (k := A) (algebraMap S L) D :=
      ⟨fun x y => map_add D x y, fun c x => D.map_smul c x, fun x y => by
        rw [D.leibniz, Algebra.smul_def, Algebra.smul_def]
        rfl⟩
    have hz : ∀ i, ∑ j, (Matrix.of fun i j => ρ (π (pderiv j (Pk.relation i)))) i j • z j = 0 := by
      intro i
      have h := chainA (MvPolynomial.aeval Pr.val) (algebraMap S L) hdS (Pr.relation i)
      rw [Pr.aeval_val_relation, map_zero] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.of_apply, hF, Algebra.smul_def, MvPolynomial.aeval_X, smul_eq_mul]
      congr 1
      rw [hSL]
      rfl
    obtain ⟨DR, hDR⟩ := H1b L z hz
    have hσA : ∀ a : A, σ (algebraMap A S a) = algebraMap k R (algebraMap A k a) := by
      intro a
      rw [IsScalarTower.algebraMap_apply A B S, hσ]
      change φR (incB (algebraMap A B a)) = φR (algebraMap k KB (algebraMap A k a))
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    have hAL : ∀ (a : A) (l : L), a • l = (algebraMap A k a) • l := by
      intro a l
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply A S L, hSL]
      simp only [σL, RingHom.comp_apply, hσA]
      rw [← IsScalarTower.algebraMap_apply k R L]
    have hdR : DerAlong (k := A) (algebraMap S L) (fun x => DR (σ x)) := by
      refine ⟨fun x y => by simp only [map_add], fun a x => ?_, fun x y => ?_⟩
      · show DR (σ (a • x)) = a • DR (σ x)
        rw [Algebra.smul_def, map_mul, hσA, ← Algebra.smul_def, DR.map_smul, hAL]
      · show DR (σ (x * y)) = algebraMap S L x • DR (σ y) + algebraMap S L y • DR (σ x)
        rw [map_mul, DR.leibniz, Algebra.smul_def, Algebra.smul_def, hSL]
        rfl
    have hagree : ∀ x, DR (σ x) = D x := by
      intro x
      obtain ⟨p, rfl⟩ := Pr.aeval_val_surjective x
      rw [chainA _ _ hdR p, chainA _ _ hdS p]
      apply Finset.sum_congr rfl
      intro j _
      rw [MvPolynomial.aeval_X, ← hπX, hDR]
    let J0 := Ideal.span (Set.range (ParshinThickness.maximalMinor Pr))
    have hspan : ∀ x ∈ Ideal.map σ J0, DR x = 0 ∧ algebraMap R L x = 0 := by
      intro x hx
      rw [Ideal.map_span] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hx
        exact ⟨by rw [hagree, hDm], hσm j⟩
      | zero => simp
      | add x y _ _ hx hy =>
        exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩
      | smul r x _ hx =>
        refine ⟨?_, by rw [smul_eq_mul, map_mul, hx.2, mul_zero]⟩
        rw [smul_eq_mul, DR.leibniz, hx.1, smul_zero, zero_add, Algebra.smul_def, hx.2, zero_mul]
    have hFJ : (Matrix.of fun i j => ρ (π (pderiv j (Pk.relation i)))) = Jac.map σ := by
      ext i j
      exact hF i j
    have hminor : minorIdeal (Matrix.of fun i j => ρ (π (pderiv j (Pk.relation i)))) ≤
        Ideal.map σ J0 := by
      rw [minorIdeal, Ideal.span_le]
      rintro _ ⟨a, b, rfl⟩
      rw [hFJ, show (Jac.map σ).submatrix a b = σ.mapMatrix (Jac.submatrix a b) from rfl,
        ← RingHom.map_det]
      apply Ideal.mem_map_of_mem
      have hJ0 : J0 = Ideal.span (Set.range fun j : Fin (m+2) => (Jac.submatrix id j.succAbove).det) := by
        show Ideal.span (Set.range (ParshinThickness.maximalMinor Pr)) = _
        congr 2
        funext j
        rw [ParshinThickness.maximalMinor, AlgHom.map_det]
        rfl
      rw [hJ0]
      exact minor_mem_span Jac a b
    have hDR0 : DR = 0 := H2c L DR (hspan _ (hminor hu)).1 (hspan _ (hminor hv)).1
    ext x
    rw [← hagree, hDR0]
    rfl

end NodeCore

end ParshinFibre.NodeUnram
