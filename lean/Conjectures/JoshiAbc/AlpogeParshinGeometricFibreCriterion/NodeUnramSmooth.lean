import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Crit26EtaleDerivations

/-!
# Smooth branch of N3 (PG3): rank-one smooth points avoid some maximal minor
-/

open Matrix

namespace ParshinFibre.NodeUnram

section LinAlg

variable {K : Type*} [Field K]

/-- Laplace expansion: prepending any row gives a singular matrix when all maximal
minors vanish. -/
theorem det_cons_eq_zero {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 2)) K)
    (h : ∀ j : Fin (m + 2), (G.submatrix id j.succAbove).det = 0) (v : Fin (m + 2) → K) :
    (Matrix.of (Fin.cons v (fun i => G i))).det = 0 := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : (Matrix.of (Fin.cons v (fun i => G i))).submatrix Fin.succ j.succAbove =
      G.submatrix id j.succAbove := by
    ext a b; simp
  rw [this, h j, mul_zero]

/-- If all maximal minors vanish, the kernel has two independent vectors. -/
theorem exists_two_ker {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 2)) K)
    (h : ∀ j : Fin (m + 2), (G.submatrix id j.succAbove).det = 0) :
    ∃ z₁ z₂ : Fin (m + 2) → K, G *ᵥ z₁ = 0 ∧ G *ᵥ z₂ = 0 ∧ LinearIndependent K ![z₁, z₂] := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hr : Module.finrank K (LinearMap.range G.mulVecLin) ≤ m := by
    by_contra hlt
    push Not at hlt
    have hle := Submodule.finrank_le (LinearMap.range G.mulVecLin)
    rw [Module.finrank_fin_fun] at hle
    have hker : Module.finrank K (LinearMap.ker G.mulVecLin) = 1 := by omega
    obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.mp hker
    have hw0' : (w : Fin (m + 2) → K) ≠ 0 := fun e => hw0 (Subtype.ext e)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0'
    let M : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
      Matrix.of (Fin.cons (Pi.single j 1) (fun i => G i))
    have hinj : Function.Injective M.mulVec := by
      intro z₁ z₂ hz
      have hz' : M *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
      set z := z₁ - z₂
      have hG : G *ᵥ z = 0 := by
        ext i
        have := congrFun hz' i.succ
        simpa [M, Matrix.mulVec, dotProduct] using this
      have hv : z j = 0 := by
        have := congrFun hz' 0
        simpa [M, Matrix.mulVec, dotProduct, Pi.single_apply] using this
      obtain ⟨c, hc⟩ := hw ⟨z, hG⟩
      have hc' : c • (w : Fin (m + 2) → K) = z := congrArg Subtype.val hc
      have : c * (w : Fin (m + 2) → K) j = 0 := by
        rw [← hv, ← hc']; rfl
      rcases mul_eq_zero.mp this with hc0 | hwj
      · have : z = 0 := by rw [← hc', hc0, zero_smul]
        exact sub_eq_zero.mp this
      · exact absurd hwj hj
    have hdet : IsUnit M.det :=
      (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    rw [show M.det = 0 from det_cons_eq_zero G h _] at hdet
    exact not_isUnit_zero hdet
  have hk : 1 < Module.finrank K (LinearMap.ker G.mulVecLin) := by omega
  obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero).mp
    (by omega : 0 < Module.finrank K (LinearMap.ker G.mulVecLin))
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hk hx
  refine ⟨x, y, x.2, y.2, ?_⟩
  have := hy.map' (LinearMap.ker G.mulVecLin).subtype (Submodule.ker_subtype _)
  convert this using 1
  ext i : 1
  fin_cases i <;> rfl

end LinAlg

section Deriv

open MvPolynomial

variable {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup N] [Module S N]
  [Module R N] [IsScalarTower R S N] {ι σ : Type*} [Fintype ι]

/-- A vector `z` killed by the Jacobian gives a derivation with `D (val j) = z j`. -/
theorem exists_derivation_of_ker (Pr : Algebra.Presentation R S ι σ) (z : ι → N)
    (hz : ∀ i, ∑ j, aeval Pr.val (pderiv j (Pr.relation i)) • z j = 0) :
    ∃ D : Derivation R S N, ∀ j, D (Pr.val j) = z j := by
  classical
  let φ : MvPolynomial ι R →ₐ[R] S := aeval Pr.val
  letI : Module (MvPolynomial ι R) N := Module.compHom N φ.toRingHom
  have hsm : ∀ (p : MvPolynomial ι R) (n : N), p • n = φ p • n := fun _ _ => rfl
  haveI : IsScalarTower R (MvPolynomial ι R) N := ⟨fun r p n => by
    rw [hsm, hsm, map_smul, smul_assoc]⟩
  let d0 : Derivation R (MvPolynomial ι R) N := mkDerivation R z
  have hformula : ∀ p, d0 p = ∑ j, φ (pderiv j p) • z j := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [d0, MvPolynomial.derivation_C]
    | add p q hp hq => simp [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      have hterm : ∀ j, φ (pderiv j (p * X i)) • z j =
          φ (X i) • (φ (pderiv j p) • z j) + (if j = i then φ p • z j else 0) := by
        intro j
        rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul,
          map_mul, add_smul, add_comm]
        congr 1
        · rw [mul_smul]
        · by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Pi.single_apply]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _), ← Finset.smul_sum, ← hp, Derivation.leibniz, mkDerivation_X,
        hsm, hsm, add_comm]
  have hker : ∀ p, φ p = 0 → d0 p = 0 := by
    intro p hp
    have hp' : p ∈ Ideal.span (Set.range Pr.relation) := by
      rwa [Pr.span_range_relation_eq_ker, Pr.ker_eq_ker_aeval_val, RingHom.mem_ker]
    clear hp
    induction hp' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hformula]; exact hz i
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul a b hb ih =>
      have hb' : φ b = 0 := by
        change b ∈ Ideal.span (Set.range Pr.relation) at hb
        rwa [Pr.span_range_relation_eq_ker, Pr.ker_eq_ker_aeval_val, RingHom.mem_ker] at hb
      rw [smul_eq_mul, Derivation.leibniz, ih, smul_zero, zero_add, hsm, hb', zero_smul]
  have hσ : ∀ s, φ (Pr.σ s) = s := Pr.aeval_val_σ
  have hd : ∀ p q, φ p = φ q → d0 p = d0 q := by
    intro p q h
    have := hker (p - q) (by rw [map_sub, h, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  let L : S →ₗ[R] N :=
    { toFun := fun s => d0 (Pr.σ s)
      map_add' := fun s t => by
        rw [← map_add]; apply hd; rw [map_add, hσ, hσ, hσ]
      map_smul' := fun r s => by
        rw [RingHom.id_apply, ← d0.map_smul]; apply hd; rw [map_smul, hσ, hσ] }
  refine ⟨Derivation.mk' L (fun a b => ?_), fun j => ?_⟩
  · change d0 (Pr.σ (a * b)) = a • d0 (Pr.σ b) + b • d0 (Pr.σ a)
    rw [hd _ (Pr.σ a * Pr.σ b) (by rw [map_mul, hσ, hσ, hσ]), Derivation.leibniz, hsm, hsm, hσ,
      hσ]
  · change d0 (Pr.σ (Pr.val j)) = z j
    rw [hd _ (X j) (by rw [hσ]; simp [φ]), mkDerivation_X]

end Deriv

section Dual

/-- At a point where `κ ⊗ Ω` has dimension at most one, any two `κ`-valued derivations
are linearly dependent. -/
theorem deriv_dependent {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (Q : Ideal B) [Q.IsPrime]
    (hrk : Module.finrank Q.ResidueField
      (TensorProduct (Localization.AtPrime Q) Q.ResidueField
        Ω[Localization.AtPrime Q⁄A]) ≤ 1)
    (F₁ F₂ : Derivation A (Localization.AtPrime Q) Q.ResidueField) :
    ∃ c₁ c₂ : Q.ResidueField, ¬ (c₁ = 0 ∧ c₂ = 0) ∧ ∀ x, c₁ * F₁ x + c₂ * F₂ x = 0 := by
  have : Module.Finite (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄A] :=
    Module.Finite.equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B
      (Localization.AtPrime Q))
  let φ : Derivation A (Localization.AtPrime Q) Q.ResidueField →
      Module.Dual Q.ResidueField (TensorProduct (Localization.AtPrime Q) Q.ResidueField
        Ω[Localization.AtPrime Q⁄A]) :=
    fun F => F.liftKaehlerDifferential.liftBaseChange Q.ResidueField
  have hφ : ∀ F x, φ F (1 ⊗ₜ KaehlerDifferential.D A _ x) = F x := by
    intro F x
    simp only [φ, LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]
  have hnot : ¬ LinearIndependent Q.ResidueField ![φ F₁, φ F₂] := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, Fintype.card_fin] at this
    omega
  rw [LinearIndependent.pair_iff] at hnot
  push Not at hnot
  obtain ⟨c₁, c₂, hc, hne⟩ := hnot
  refine ⟨c₁, c₂, fun ⟨h1, h2⟩ => hne h1 h2, fun x => ?_⟩
  have := LinearMap.congr_fun hc (1 ⊗ₜ KaehlerDifferential.D A _ x)
  simpa [hφ] using this

end Dual

section Main

open MvPolynomial

/-- Smooth branch of N3: if `κ(Q) ⊗ Ω` has dimension at most one, some maximal
Jacobian minor of any `(m+2, m+1)` presentation of `B[1/g]` avoids `Q`. -/
theorem smooth_minor_not_mem_core {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (g : B) {m : ℕ}
    (Pr : Algebra.Presentation A (Localization.Away g) (Fin (m + 2)) (Fin (m + 1)))
    (Q : Ideal B) [Q.IsPrime] (hg : g ∉ Q)
    (hrk : Module.finrank Q.ResidueField
      (TensorProduct (Localization.AtPrime Q) Q.ResidueField
        Ω[Localization.AtPrime Q⁄A]) ≤ 1) :
    ∃ j : Fin (m + 2), aeval Pr.val
        (Matrix.of fun (i t : Fin (m + 1)) => pderiv (j.succAbove t) (Pr.relation i)).det ∉
      Q.map (algebraMap B (Localization.Away g)) := by
  classical
  by_contra hall
  push Not at hall
  have hu : IsUnit (algebraMap B Q.ResidueField g) := by
    rw [IsScalarTower.algebraMap_apply B (Localization.AtPrime Q) Q.ResidueField]
    exact (IsLocalization.map_units (Localization.AtPrime Q) (⟨g, hg⟩ : Q.primeCompl)).map _
  let ψ : Localization.Away g →+* Q.ResidueField := IsLocalization.Away.lift g hu
  letI : Algebra (Localization.Away g) Q.ResidueField := ψ.toAlgebra
  have hψ : ∀ b, ψ (algebraMap B (Localization.Away g) b) = algebraMap B Q.ResidueField b :=
    IsLocalization.Away.lift_eq g hu
  haveI : IsScalarTower B (Localization.Away g) Q.ResidueField :=
    IsScalarTower.of_algebraMap_eq (fun b => (hψ b).symm)
  haveI : IsScalarTower A (Localization.Away g) Q.ResidueField :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      rw [IsScalarTower.algebraMap_apply A B (Localization.Away g),
        IsScalarTower.algebraMap_apply A B Q.ResidueField]
      exact (hψ _).symm)
  have hQ : Q.map (algebraMap B (Localization.Away g)) ≤ RingHom.ker ψ := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, hψ,
      IsScalarTower.algebraMap_apply B (Localization.AtPrime Q) Q.ResidueField]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q q).mpr hq)
  let G : Matrix (Fin (m + 1)) (Fin (m + 2)) Q.ResidueField :=
    Matrix.of fun i t => ψ (aeval Pr.val (pderiv t (Pr.relation i)))
  have hG : ∀ j : Fin (m + 2), (G.submatrix id j.succAbove).det = 0 := by
    intro j
    have h0 := hQ (hall j)
    rw [RingHom.mem_ker] at h0
    rw [← h0]
    change _ = (ψ.comp (aeval Pr.val).toRingHom) _
    rw [RingHom.map_det]
    congr 1
  obtain ⟨z₁, z₂, h₁, h₂, hli⟩ := exists_two_ker G hG
  have hz : ∀ z : Fin (m + 2) → Q.ResidueField, G *ᵥ z = 0 →
      ∀ i, ∑ j, aeval Pr.val (pderiv j (Pr.relation i)) • z j = 0 := by
    intro z hz i
    have := congrFun hz i
    simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp only [Algebra.smul_def]
    exact this
  obtain ⟨D₁, hD₁⟩ := exists_derivation_of_ker (R := A) Pr z₁ (hz z₁ h₁)
  obtain ⟨D₂, hD₂⟩ := exists_derivation_of_ker (R := A) Pr z₂ (hz z₂ h₂)
  have hbij := ParshinNodeThickness.formallyEtale_bijective_restrict_derivations A B
    (Localization.AtPrime Q) Q.ResidueField
  obtain ⟨F₁, hF₁⟩ := hbij.2 (D₁.compAlgebraMap B)
  obtain ⟨F₂, hF₂⟩ := hbij.2 (D₂.compAlgebraMap B)
  obtain ⟨c₁, c₂, hne, hc⟩ := deriv_dependent Q hrk F₁ F₂
  have hB : ∀ b : B, c₁ * D₁ (algebraMap B (Localization.Away g) b) +
      c₂ * D₂ (algebraMap B (Localization.Away g) b) = 0 := by
    intro b
    have e₁ : F₁ (algebraMap B (Localization.AtPrime Q) b) =
        D₁ (algebraMap B (Localization.Away g) b) :=
      congrArg (fun F : Derivation A B Q.ResidueField => F b) hF₁
    have e₂ : F₂ (algebraMap B (Localization.AtPrime Q) b) =
        D₂ (algebraMap B (Localization.Away g) b) :=
      congrArg (fun F : Derivation A B Q.ResidueField => F b) hF₂
    rw [← e₁, ← e₂]
    exact hc _
  let T : Localization.Away g → Q.ResidueField := fun s => c₁ * D₁ s + c₂ * D₂ s
  have hTmul : ∀ x y, T (x * y) = ψ x * T y + ψ y * T x := by
    intro x y
    simp only [T, Derivation.leibniz, Algebra.smul_def]
    change c₁ * (ψ x * D₁ y + ψ y * D₁ x) + c₂ * (ψ x * D₂ y + ψ y * D₂ x) =
      ψ x * (c₁ * D₁ y + c₂ * D₂ y) + ψ y * (c₁ * D₁ x + c₂ * D₂ x)
    ring
  have hTS : ∀ s, T s = 0 := by
    intro s
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers g) s
    have h1 : T (s * algebraMap B (Localization.Away g) (g ^ k)) = 0 := by
      rw [hs]; exact hB b
    rw [hTmul, show T (algebraMap B (Localization.Away g) (g ^ k)) = 0 from hB _, mul_zero,
      zero_add, hψ, map_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hu.ne_zero)
  have hcomb : c₁ • z₁ + c₂ • z₂ = 0 := by
    ext j
    have := hTS (Pr.val j)
    simpa [T, hD₁, hD₂] using this
  exact hne (LinearIndependent.pair_iff.mp hli c₁ c₂ hcomb)

end Main

end ParshinFibre.NodeUnram
