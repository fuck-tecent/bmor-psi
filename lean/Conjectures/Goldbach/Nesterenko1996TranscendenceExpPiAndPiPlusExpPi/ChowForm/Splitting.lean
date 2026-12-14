import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Symmetry
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Linear Splitting of the Chow Form over `AlgebraicClosure E₁`

For an admissible prime `𝔭 ⊂ R₀[X₀, X₁, X₂, X₃]` of dimension `m` over a char-0 PID `R₀`, let:
- `R₁ := R₀[u^{(0)}, ..., u^{(m-1)}]`, `E₁ := FractionRing R₁`, `Ω := AlgebraicClosure E₁`;
- `S₁ := (FuncField 𝔭)[u_{<m, i}]`, `L₁ := FractionRing S₁`.

We prove:
1. `L₁ / E₁` is finite separable of degree `d = Module.finrank E₁ L₁ ≥ 1`.
2. Setting `β_σ := (1, σ(ξ₁), σ(ξ₂), σ(ξ₃)) : Fin 4 → Ω` for each `σ : L₁ →ₐ[E₁] Ω`:
   - For every homogeneous `H ∈ R₀[X₀, X₁, X₂, X₃]`, `H(β_σ) = 0 ↔ H ∈ 𝔭`.
   - `evalRowsLt (chowForm h𝔭 hdim) = C (algebraMap R₁ Ω (chowLead h𝔭 hdim)) * ∏_σ (∑_k X_k β_σ(k))`.
   - `chowLead h𝔭 hdim ≠ 0` and `chowDeg h𝔭 hdim = d ≥ 1`.
   - `algebraMap R₁ Ω (chowLead h𝔭 hdim) * β_σ(k)` is integral over `R₁` for every `σ` and `k`.
-/

namespace Nesterenko1996.ChowForm

universe u

open MvPolynomial

section SplittingSetup

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]

/-- The ring `R₁ = R₀[u^{(0)}, ..., u^{(m-1)}]` of the first `m` hyperplane rows. -/
abbrev R1 (R₀ : Type u) [CommSemiring R₀] (m : ℕ) := MvPolynomial (Fin m × Fin 4) R₀

/-- The fraction field `E₁ = Frac(R₁)`. -/
abbrev E1 (R₀ : Type u) [CommRing R₀] [IsDomain R₀] (m : ℕ) := FractionRing (R1 R₀ m)

/-- The polynomial ring `S₁ = (FuncField 𝔭)[u_{<m, i}]`. -/
abbrev S1 {R₀ : Type u} [CommRing R₀] (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) (m : ℕ) :=
  MvPolynomial (Fin m × Fin 3) (FuncField 𝔭)

/-- The field `L₁ = Frac(S₁)`. -/
abbrev L1 {R₀ : Type u} [CommRing R₀] (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) (m : ℕ) :=
  FractionRing (S1 𝔭 m)

/-- Restriction of `phiChow` to the first `m` rows: `R₁ →ₐ[R₀] S₁`. -/
noncomputable def phiRowsLt (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) (m : ℕ) :
    R1 R₀ m →ₐ[R₀] S1 𝔭 m :=
  MvPolynomial.aeval fun p : Fin m × Fin 4 =>
    Fin.cases (linForm (FuncField 𝔭) (xiAff 𝔭) m p.1)
      (fun i : Fin 3 => MvPolynomial.X (p.1, i)) p.2

/-- Inclusion of the first `m` rows into all `m + 1` rows. -/
noncomputable def inclRowsLt (R₀ : Type u) [CommRing R₀] (m : ℕ) :
    R1 R₀ m →ₐ[R₀] MvPolynomial (Fin (m + 1) × Fin 4) R₀ :=
  MvPolynomial.aeval fun p : Fin m × Fin 4 => MvPolynomial.X (p.1.castSucc, p.2)

/-- Inclusion `S₁ →ₐ[L] Su` of affine variables of the first `m` rows. -/
noncomputable def inclRowsLtAff (L : Type u) [CommRing L] (m : ℕ) :
    MvPolynomial (Fin m × Fin 3) L →ₐ[L] MvPolynomial (Fin (m + 1) × Fin 3) L :=
  MvPolynomial.aeval fun p : Fin m × Fin 3 => MvPolynomial.X (p.1.castSucc, p.2)

lemma inclRowsLtAff_injective (L : Type u) [CommRing L] (m : ℕ) :
    Function.Injective (inclRowsLtAff L m) := by
  let proj : MvPolynomial (Fin (m + 1) × Fin 3) L →ₐ[L] MvPolynomial (Fin m × Fin 3) L :=
    MvPolynomial.aeval fun p : Fin (m + 1) × Fin 3 =>
      Fin.lastCases 0 (fun j => MvPolynomial.X (j, p.2)) p.1
  refine Function.LeftInverse.injective (g := proj) fun g => ?_
  have hcomp : proj.comp (inclRowsLtAff L m) = AlgHom.id L _ := by
    ext ⟨j, i⟩
    simp [proj, inclRowsLtAff, Fin.lastCases_castSucc]
  exact AlgHom.congr_fun hcomp g

omit [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀] in
lemma phiChow_inclRowsLt {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (m : ℕ) (g : R1 R₀ m) :
    phiChow 𝔭 m (inclRowsLt R₀ m g) = inclRowsLtAff (FuncField 𝔭) m (phiRowsLt 𝔭 m g) := by
  have hcomp : (phiChow 𝔭 m).toRingHom.comp (inclRowsLt R₀ m).toRingHom =
      (inclRowsLtAff (FuncField 𝔭) m).toRingHom.comp (phiRowsLt 𝔭 m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [phiChow, inclRowsLt, inclRowsLtAff, phiRowsLt]
    · intro p
      rcases p with ⟨j, k⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          inclRowsLt, MvPolynomial.aeval_X, phiChow, Fin.cases_zero, phiRowsLt, linForm,
          map_neg, map_sum, map_mul, inclRowsLtAff, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      · simp [inclRowsLt, phiChow, phiRowsLt, inclRowsLtAff]
  exact RingHom.congr_fun hcomp g

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
/-- `phiRowsLt 𝔭 m` is injective whenever `HasDim h𝔭 m`. -/
lemma phiRowsLt_injective {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    Function.Injective (phiRowsLt 𝔭 m) := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (FractionRing R₀) (FuncField 𝔭) := (baseFieldMap h𝔭).toAlgebra
  have ⟨f, hf⟩ := hdim
  -- Factor `inclRowsLt` through `baseVar m` via `j ↦ Sum.inr j` for `k=0` and `Sum.inl (j.castSucc, i)` for `k=i+1`
  let toBase : R1 R₀ m →ₐ[R₀] MvPolynomial (baseVar m) R₀ :=
    MvPolynomial.aeval fun p : Fin m × Fin 4 =>
      Fin.cases (MvPolynomial.X (Sum.inr p.1))
        (fun i : Fin 3 => MvPolynomial.X (Sum.inl (p.1.castSucc, i))) p.2
  have htoBase_inj : Function.Injective toBase := by
    let back : MvPolynomial (baseVar m) R₀ →ₐ[R₀] R1 R₀ m :=
      MvPolynomial.aeval fun v : baseVar m =>
        match v with
        | Sum.inl (j, i) => Fin.lastCases 0 (fun j' => MvPolynomial.X (j', i.succ)) j
        | Sum.inr j => MvPolynomial.X (j, 0)
    refine Function.LeftInverse.injective (g := back) fun g => ?_
    have hcomp : back.comp toBase = AlgHom.id R₀ _ := by
      ext ⟨j, k⟩
      refine Fin.cases ?_ (fun i => ?_) k <;> simp [back, toBase]
    exact AlgHom.congr_fun hcomp g
  have hcompat : ∀ g : R1 R₀ m,
      inclRowsLtAff (FuncField 𝔭) m (phiRowsLt 𝔭 m g) =
        phiBase (FractionRing R₀) (FuncField 𝔭) (xiAff 𝔭) m
          ((toBase g).map (algebraMap R₀ (FractionRing R₀))) := by
    intro g
    rw [← phiChow_inclRowsLt]
    have hcomp : (phiChow 𝔭 m).toRingHom.comp (inclRowsLt R₀ m).toRingHom =
        ((phiBase (FractionRing R₀) (FuncField 𝔭) (xiAff 𝔭) m).toRingHom.comp
          (MvPolynomial.map (algebraMap R₀ (FractionRing R₀)))).comp toBase.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          inclRowsLt, toBase, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.map_C, phiChow, phiBase]
        change MvPolynomial.C (algebraMap R₀ (FuncField 𝔭) c) =
          MvPolynomial.C (baseFieldMap h𝔭 (algebraMap R₀ (FractionRing R₀) c))
        congr 1
        rw [baseFieldMap, IsLocalization.lift_eq]
        rfl
      · intro p
        rcases p with ⟨j, k⟩
        refine Fin.cases ?_ (fun i => ?_) k
        · simp [inclRowsLt, phiChow, toBase, phiBase]
        · simp [inclRowsLt, phiChow, toBase, phiBase]
    exact RingHom.congr_fun hcomp g
  intro g₁ g₂ h
  have h1 := congr_arg (inclRowsLtAff (FuncField 𝔭) m) h
  rw [hcompat, hcompat] at h1
  have h2 := phiBase_injective f hf.1 h1
  have h3 := MvPolynomial.map_injective _ (IsFractionRing.injective R₀ (FractionRing R₀)) h2
  exact htoBase_inj h3

/-- Field embedding `E₁ ↪ L₁` lifting `phiRowsLt`. -/
noncomputable def embE1 {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) : E1 R₀ m →+* L1 𝔭 m := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  refine IsLocalization.lift (M := nonZeroDivisors (R1 R₀ m))
    (g := (algebraMap (S1 𝔭 m) (L1 𝔭 m)).comp (phiRowsLt 𝔭 m).toRingHom) fun y => ?_
  have hy0 : (y : R1 R₀ m) ≠ 0 := nonZeroDivisors.ne_zero y.2
  have h1 : phiRowsLt 𝔭 m y ≠ 0 := fun h =>
    hy0 (phiRowsLt_injective h𝔭 hdim (by rw [h, map_zero]))
  have h2 : algebraMap (S1 𝔭 m) (L1 𝔭 m) (phiRowsLt 𝔭 m y) ≠ 0 := fun h =>
    h1 (IsFractionRing.injective (S1 𝔭 m) (L1 𝔭 m) (by rw [h, map_zero]))
  exact isUnit_iff_ne_zero.mpr h2

lemma embE1_algebraMap {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) (g : R1 R₀ m) :
    embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) g) =
      algebraMap (S1 𝔭 m) (L1 𝔭 m) (phiRowsLt 𝔭 m g) := by
  unfold embE1
  rw [IsLocalization.lift_eq]
  rfl

/-- Separating algebra hom `R₀[baseVar m] →ₐ[R₀] (R₁ R₀ m)[u_{m,1}, u_{m,2}, u_{m,3}]`. -/
private noncomputable def splitBHom (R₀ : Type u) [CommRing R₀] (m : ℕ) :
    MvPolynomial (baseVar m) R₀ →ₐ[R₀] MvPolynomial (Fin 3) (R1 R₀ m) :=
  MvPolynomial.aeval fun v : baseVar m =>
    match v with
    | Sum.inl (j, i') =>
      Fin.lastCases (MvPolynomial.X i')
        (fun j' => MvPolynomial.C (MvPolynomial.X (j', i'.succ))) j
    | Sum.inr j => MvPolynomial.C (MvPolynomial.X (j, 0))

private lemma splitBHom_C (R₀ : Type u) [CommRing R₀] (m : ℕ) (c : R₀) :
    splitBHom R₀ m (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
  rw [splitBHom, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R₀ (R1 R₀ m)]
  rfl

private lemma splitBHom_X_last (R₀ : Type u) [CommRing R₀] (m : ℕ) (i : Fin 3) :
    splitBHom R₀ m (MvPolynomial.X (Sum.inl (Fin.last m, i))) = MvPolynomial.X i := by
  rw [splitBHom, MvPolynomial.aeval_X]; simp

private lemma splitBHom_X_castSucc (R₀ : Type u) [CommRing R₀] (m : ℕ) (j : Fin m) (i : Fin 3) :
    splitBHom R₀ m (MvPolynomial.X (Sum.inl (j.castSucc, i))) =
      MvPolynomial.C (MvPolynomial.X (j, i.succ)) := by
  rw [splitBHom, MvPolynomial.aeval_X]; simp

private lemma splitBHom_X_inr (R₀ : Type u) [CommRing R₀] (m : ℕ) (j : Fin m) :
    splitBHom R₀ m (MvPolynomial.X (Sum.inr j)) = MvPolynomial.C (MvPolynomial.X (j, 0)) := by
  rw [splitBHom, MvPolynomial.aeval_X]

private lemma splitBHom_injective (R₀ : Type u) [CommRing R₀] (m : ℕ) :
    Function.Injective (splitBHom R₀ m) := by
  let unsplitB : MvPolynomial (Fin 3) (R1 R₀ m) →+* MvPolynomial (baseVar m) R₀ :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom MvPolynomial.C fun p : Fin m × Fin 4 =>
        Fin.cases (MvPolynomial.X (Sum.inr p.1))
          (fun i' : Fin 3 => MvPolynomial.X (Sum.inl (p.1.castSucc, i'))) p.2)
      (fun i' : Fin 3 => MvPolynomial.X (Sum.inl (Fin.last m, i')))
  refine Function.LeftInverse.injective (g := unsplitB) fun g => ?_
  have hcomp : unsplitB.comp (splitBHom R₀ m).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply,
        splitBHom_C]
      simp [unsplitB]
    · intro v
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      cases v with
      | inl p =>
        rcases p with ⟨j, i'⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [splitBHom_X_last]; simp [unsplitB]
        · rw [splitBHom_X_castSucc]; simp [unsplitB]
      | inr j =>
        rw [splitBHom_X_inr]; simp [unsplitB]
  exact RingHom.congr_fun hcomp g

/-- Separating algebra hom `L[u_{≤m, i}] →ₐ[L] (L[u_{<m, i}])[u_{m,1}, u_{m,2}, u_{m,3}]`. -/
private noncomputable def splitSuHom (L : Type u) [CommRing L] (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin 3) L →ₐ[L] MvPolynomial (Fin 3) (MvPolynomial (Fin m × Fin 3) L) :=
  MvPolynomial.aeval fun p : Fin (m + 1) × Fin 3 =>
    Fin.lastCases (MvPolynomial.X p.2)
      (fun j' => MvPolynomial.C (MvPolynomial.X (j', p.2))) p.1

private lemma splitSuHom_C (L : Type u) [CommRing L] (m : ℕ) (a : L) :
    splitSuHom L m (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) := by
  rw [splitSuHom, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply L (MvPolynomial (Fin m × Fin 3) L)]
  rfl

private lemma splitSuHom_X_last (L : Type u) [CommRing L] (m : ℕ) (i : Fin 3) :
    splitSuHom L m (MvPolynomial.X (Fin.last m, i)) = MvPolynomial.X i := by
  rw [splitSuHom, MvPolynomial.aeval_X]; simp

private lemma splitSuHom_X_castSucc (L : Type u) [CommRing L] (m : ℕ) (j : Fin m) (i : Fin 3) :
    splitSuHom L m (MvPolynomial.X (j.castSucc, i)) = MvPolynomial.C (MvPolynomial.X (j, i)) := by
  rw [splitSuHom, MvPolynomial.aeval_X]; simp

/-- Each `ξ_i ∈ FuncField 𝔭` (embedded in `L₁`) is algebraic over `E₁`. -/
lemma xiAff_isAlgebraic_E1 {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) (i : Fin 3) :
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    IsAlgebraic (E1 R₀ m) (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i)) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (FractionRing R₀) (FuncField 𝔭) := (baseFieldMap h𝔭).toAlgebra
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have ⟨f, hf⟩ := hdim
  set K₀ := FractionRing R₀
  set L := FuncField 𝔭
  set Su := MvPolynomial (Fin (m + 1) × Fin 3) L
  set Lu := FractionRing Su
  set x : baseVar m → Lu := fun v =>
    algebraMap Su Lu (phiBase K₀ L (xiAff 𝔭) m (MvPolynomial.X v))
  have htb : IsTranscendenceBasis K₀ x :=
    isAlgebraic_fractionRing_over_phiBase f hf.1 hf.isAlgebraic
  obtain ⟨p0, hp0_ne, hp0_eval⟩ := htb.isAlgebraic.isAlgebraic (algebraMap L Lu (xiAff 𝔭 i))
  set B := MvPolynomial (baseVar m) R₀
  set E := FractionRing B
  let phiB : B →+* Su :=
    (phiBase K₀ L (xiAff 𝔭) m).toRingHom.comp (MvPolynomial.map (algebraMap R₀ K₀))
  have hphiB_inj : Function.Injective phiB := fun g₁ g₂ h =>
    MvPolynomial.map_injective _ (IsFractionRing.injective R₀ K₀) (phiBase_injective f hf.1 h)
  have hembE_unit : ∀ y : nonZeroDivisors B,
      IsUnit (((algebraMap Su Lu).comp phiB) y) := fun y => by
    have hy0 : (y : B) ≠ 0 := nonZeroDivisors.ne_zero y.2
    have h1 : phiB y ≠ 0 := fun h => hy0 (hphiB_inj (by rw [h, map_zero]))
    have h2 : algebraMap Su Lu (phiB y) ≠ 0 := fun h =>
      h1 (IsFractionRing.injective Su Lu (by rw [h, map_zero]))
    exact isUnit_iff_ne_zero.mpr h2
  let embE : E →+* Lu := IsLocalization.lift (M := nonZeroDivisors B) hembE_unit
  have hembE_eq : ∀ g : B, embE (algebraMap B E g) = algebraMap Su Lu (phiB g) := fun g =>
    IsLocalization.lift_eq hembE_unit g
  have hK₀_mem : ∀ r : K₀, ∃ e : E, embE e = algebraMap K₀ Lu r := by
    intro r
    obtain ⟨⟨a, d⟩, hr⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) r
    dsimp only at hr
    have hd0 : (d : R₀) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have hCd_ne : (MvPolynomial.C (d : R₀) : B) ≠ 0 := fun h0 =>
      hd0 (MvPolynomial.C_eq_zero.mp h0)
    refine ⟨IsLocalization.mk' E (MvPolynomial.C a)
      ⟨MvPolynomial.C (d : R₀), mem_nonZeroDivisors_of_ne_zero hCd_ne⟩, ?_⟩
    rw [← hr, IsFractionRing.mk'_eq_div, IsFractionRing.mk'_eq_div, map_div₀, map_div₀]
    have hC_emb : ∀ t : R₀, embE (algebraMap B E (MvPolynomial.C t)) =
        algebraMap K₀ Lu (algebraMap R₀ K₀ t) := fun t => by
      rw [hembE_eq]
      dsimp only [phiB]
      rw [RingHom.comp_apply, MvPolynomial.map_C]
      change algebraMap Su Lu (phiBase K₀ L (xiAff 𝔭) m (MvPolynomial.C (algebraMap R₀ K₀ t))) = _
      rw [phiBase, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply K₀ Su Lu]
    rw [hC_emb a, hC_emb d]
  have hmem_range : ∀ z ∈ Algebra.adjoin K₀ (Set.range x), ∃ e : E, embE e = z := by
    intro z hz
    refine Algebra.adjoin_induction ?_ hK₀_mem ?_ ?_ hz
    · rintro _ ⟨v, rfl⟩
      refine ⟨algebraMap B E (MvPolynomial.X v), ?_⟩
      rw [hembE_eq]
      dsimp only [phiB]
      rw [RingHom.comp_apply, MvPolynomial.map_X]
      rfl
    · rintro _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩; exact ⟨e₁ + e₂, map_add embE e₁ e₂⟩
    · rintro _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩; exact ⟨e₁ * e₂, map_mul embE e₁ e₂⟩
  let A := Algebra.adjoin K₀ (Set.range x)
  let pullFun : A → E := fun z => Classical.choose (hmem_range z.1 z.2)
  have hpull_spec : ∀ z : A, embE (pullFun z) = z.1 := fun z => Classical.choose_spec (hmem_range z.1 z.2)
  let pull : A →+* E :=
    { toFun := pullFun
      map_one' := embE.injective (by rw [hpull_spec, map_one]; rfl)
      map_mul' := fun z₁ z₂ => embE.injective (by rw [map_mul, hpull_spec, hpull_spec, hpull_spec]; rfl)
      map_zero' := embE.injective (by rw [hpull_spec, map_zero]; rfl)
      map_add' := fun z₁ z₂ => embE.injective (by rw [map_add, hpull_spec, hpull_spec, hpull_spec]; rfl) }
  have hpull_inj : Function.Injective pull := fun z₁ z₂ h =>
    Subtype.ext (by rw [← hpull_spec z₁, ← hpull_spec z₂]; exact congr_arg embE h)
  set pE : Polynomial E := p0.map pull
  have hpE_ne : pE ≠ 0 := fun h0 => hp0_ne ((Polynomial.map_injective pull hpull_inj) (by simpa [pE] using h0))
  set pB : Polynomial B := IsLocalization.integerNormalization (nonZeroDivisors B) pE
  obtain ⟨b, hb, hpB_map⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) pE
  change Polynomial.map (algebraMap B E) pB = b • pE at hpB_map
  have hpB_ne : pB ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hpB_map
    have hbE : algebraMap B E b ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero hb (IsFractionRing.injective B E (by rw [h, map_zero]))
    have hmul : Polynomial.C (algebraMap B E b) * pE = 0 := by
      rw [← Polynomial.smul_eq_C_mul, IsScalarTower.algebraMap_smul E b pE, ← hpB_map]
    rcases mul_eq_zero.mp hmul with hC | hpe
    · exact hbE (Polynomial.C_eq_zero.mp hC)
    · exact hpE_ne hpe
  have hpB_eval : Polynomial.eval₂ phiB (MvPolynomial.C (xiAff 𝔭 i)) pB = 0 := by
    apply IsFractionRing.injective Su Lu
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp1 : (algebraMap Su Lu).comp phiB = embE.comp (algebraMap B E) :=
      RingHom.ext fun g => (hembE_eq g).symm
    rw [hcomp1, ← Polynomial.eval₂_map, hpB_map]
    have hsmul : b • pE = Polynomial.C (algebraMap B E b) * pE := by
      rw [← Polynomial.smul_eq_C_mul, IsScalarTower.algebraMap_smul E b pE]
    rw [hsmul, Polynomial.eval₂_mul, show Polynomial.eval₂ embE
        (algebraMap Su Lu (MvPolynomial.C (xiAff 𝔭 i))) pE = 0 from by
      change Polynomial.eval₂ embE (algebraMap L Lu (xiAff 𝔭 i)) (p0.map pull) = 0
      rw [Polynomial.eval₂_map]
      have : embE.comp pull = algebraMap A Lu := by ext z; exact hpull_spec z
      rw [this, ← Polynomial.aeval_def]
      exact hp0_eval, mul_zero]
  have heq_compat : ∀ g : B,
      splitSuHom L m (phiB g) = (splitBHom R₀ m g).map (phiRowsLt 𝔭 m).toRingHom := by
    intro g
    have hcomp : (splitSuHom L m).toRingHom.comp phiB =
        (MvPolynomial.map (phiRowsLt 𝔭 m).toRingHom).comp (splitBHom R₀ m).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change splitSuHom L m (phiB (MvPolynomial.C c)) =
          (MvPolynomial.map (phiRowsLt 𝔭 m).toRingHom) (splitBHom R₀ m (MvPolynomial.C c))
        rw [splitBHom_C, MvPolynomial.map_C]
        have hpC : phiB (MvPolynomial.C c) = MvPolynomial.C (algebraMap R₀ L c) := by
          dsimp only [phiB]
          rw [RingHom.comp_apply, MvPolynomial.map_C]
          change phiBase K₀ L (xiAff 𝔭) m (MvPolynomial.C (algebraMap R₀ K₀ c)) = _
          rw [phiBase, MvPolynomial.aeval_C]
          change MvPolynomial.C (baseFieldMap h𝔭 (algebraMap R₀ K₀ c)) = _
          congr 1; rw [baseFieldMap, IsLocalization.lift_eq]; rfl
        rw [hpC, splitSuHom_C]
        congr 1
        simp [phiRowsLt]
        rfl
      · intro v
        change splitSuHom L m (phiB (MvPolynomial.X v)) =
          (MvPolynomial.map (phiRowsLt 𝔭 m).toRingHom) (splitBHom R₀ m (MvPolynomial.X v))
        cases v with
        | inl p =>
          rcases p with ⟨j, i'⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · have hp : phiB (MvPolynomial.X (Sum.inl (Fin.last m, i'))) = MvPolynomial.X (Fin.last m, i') := by
              dsimp only [phiB]; rw [RingHom.comp_apply, MvPolynomial.map_X]
              exact MvPolynomial.aeval_X _ _
            rw [hp, splitBHom_X_last, splitSuHom_X_last, MvPolynomial.map_X]
          · have hp : phiB (MvPolynomial.X (Sum.inl (j'.castSucc, i'))) = MvPolynomial.X (j'.castSucc, i') := by
              dsimp only [phiB]; rw [RingHom.comp_apply, MvPolynomial.map_X]
              exact MvPolynomial.aeval_X _ _
            rw [hp, splitBHom_X_castSucc, splitSuHom_X_castSucc, MvPolynomial.map_C]
            simp [phiRowsLt]
        | inr j =>
          have hp : phiB (MvPolynomial.X (Sum.inr j)) = linForm L (xiAff 𝔭) (m + 1) j.castSucc := by
            dsimp only [phiB]; rw [RingHom.comp_apply, MvPolynomial.map_X]
            exact MvPolynomial.aeval_X _ _
          rw [hp, splitBHom_X_inr, MvPolynomial.map_C]
          have hrow : (phiRowsLt 𝔭 m).toRingHom (MvPolynomial.X (j, 0)) = linForm L (xiAff 𝔭) m j := by
            change phiRowsLt 𝔭 m (MvPolynomial.X (j, 0)) = _
            rw [phiRowsLt, MvPolynomial.aeval_X]; rfl
          rw [hrow, linForm, linForm, map_neg, map_sum, map_neg, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [map_mul, map_mul, splitSuHom_X_castSucc, splitSuHom_C]
    exact RingHom.congr_fun hcomp g
  obtain ⟨k0, hk0⟩ : ∃ k0, pB.coeff k0 ≠ 0 := ⟨pB.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hpB_ne⟩
  have hsplitB_ne : splitBHom R₀ m (pB.coeff k0) ≠ 0 := fun h =>
    hk0 (splitBHom_injective R₀ m (by rw [h, map_zero]))
  obtain ⟨α, hα⟩ : ∃ α : Fin 3 →₀ ℕ, (splitBHom R₀ m (pB.coeff k0)).coeff α ≠ 0 := by
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hsplitB_ne
    exact ⟨α, Finsupp.mem_support_iff.mp hα⟩
  let qR₁ : Polynomial (R1 R₀ m) :=
    ∑ k ∈ pB.support, Polynomial.monomial k ((splitBHom R₀ m (pB.coeff k)).coeff α)
  have hqR₁_coeff : ∀ k, qR₁.coeff k = (splitBHom R₀ m (pB.coeff k)).coeff α := by
    intro k
    change (Polynomial.lcoeff (R1 R₀ m) k) qR₁ = _
    simp only [qR₁, map_sum, Polynomial.lcoeff_apply]
    by_cases hk : k ∈ pB.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
      · intro hnot; exact (hnot hk).elim
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hk, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · intro j hj; exact Finsupp.single_eq_of_ne fun h => hk (h ▸ hj)
  have hqR₁_ne : qR₁ ≠ 0 := fun h => hα (by rw [← hqR₁_coeff k0, h, Polynomial.coeff_zero])
  refine ⟨qR₁.map (algebraMap (R1 R₀ m) (E1 R₀ m)), ?_, ?_⟩
  · intro h0
    exact hqR₁_ne (Polynomial.map_injective _ (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m))
      (by simpa using h0))
  · have hS1_zero : Polynomial.eval₂ (phiRowsLt 𝔭 m).toRingHom (MvPolynomial.C (xiAff 𝔭 i)) qR₁ = 0 := by
      have h0 := congr_arg (fun g : MvPolynomial (Fin 3) (S1 𝔭 m) => g.coeff α)
        (congr_arg (splitSuHom L m) hpB_eval)
      rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
      rw [← h0]
      have hqR₁_sub : qR₁.support ⊆ pB.support := by
        intro k hk
        rw [Polynomial.mem_support_iff, hqR₁_coeff] at hk
        rw [Polynomial.mem_support_iff]
        intro h0; exact hk (by rw [h0, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rw [Finset.sum_subset hqR₁_sub (fun k _ hk => by
        rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul])]
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
      change _ = (MvPolynomial.lcoeff (S1 𝔭 m) α) (∑ k ∈ pB.support, _)
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.lcoeff_apply, map_mul, map_pow, heq_compat, splitSuHom_C,
        ← map_pow (MvPolynomial.C : S1 𝔭 m →+* _), mul_comm ((MvPolynomial.map _ _) : _),
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hqR₁_coeff, mul_comm]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcompE : (algebraMap (E1 R₀ m) (L1 𝔭 m)).comp (algebraMap (R1 R₀ m) (E1 R₀ m)) =
        (algebraMap (S1 𝔭 m) (L1 𝔭 m)).comp (phiRowsLt 𝔭 m).toRingHom := by
      refine RingHom.ext fun g => ?_
      rw [RingHom.comp_apply, RingHom.comp_apply]
      exact embE1_algebraMap h𝔭 hdim g
    rw [hcompE]
    have hhom := Polynomial.hom_eval₂ qR₁ (phiRowsLt 𝔭 m).toRingHom
      (algebraMap (S1 𝔭 m) (L1 𝔭 m)) (MvPolynomial.C (xiAff 𝔭 i))
    change Polynomial.eval₂ ((algebraMap (S1 𝔭 m) (L1 𝔭 m)).comp (phiRowsLt 𝔭 m).toRingHom)
      (algebraMap (S1 𝔭 m) (L1 𝔭 m) (MvPolynomial.C (xiAff 𝔭 i))) qR₁ = 0
    rw [← hhom, hS1_zero, map_zero]

/-- `L₁` is generated as a field over `E₁` by `{ξ₁, ξ₂, ξ₃}`. -/
lemma adjoin_xiAff_eq_top {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    IntermediateField.adjoin (E1 R₀ m)
      (Set.range (fun i : Fin 3 => algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i))) = ⊤ := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  set M := IntermediateField.adjoin (E1 R₀ m)
    (Set.range (fun i : Fin 3 => algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i)))
  have hR₀_mem : ∀ c : R₀, algebraMap (FuncField 𝔭) (L1 𝔭 m) (algebraMap R₀ (FuncField 𝔭) c) ∈ M := by
    intro c
    have hEq : algebraMap (FuncField 𝔭) (L1 𝔭 m) (algebraMap R₀ (FuncField 𝔭) c) =
        algebraMap (E1 R₀ m) (L1 𝔭 m) (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c)) := by
      change _ = embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c))
      rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
      rfl
    rw [hEq]
    exact M.algebraMap_mem _
  have hCoord_mem : ∀ g : MvPolynomial (Fin 3) R₀,
      algebraMap (FuncField 𝔭) (L1 𝔭 m)
        (algebraMap (CoordRing 𝔭) (FuncField 𝔭) (Ideal.Quotient.mk (affPrime 𝔭) g)) ∈ M := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap (CoordRing 𝔭) (FuncField 𝔭) (Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.C c)) =
          algebraMap R₀ (FuncField 𝔭) c := by
        rw [IsScalarTower.algebraMap_apply R₀ (CoordRing 𝔭) (FuncField 𝔭)]; rfl
      rw [this]; exact hR₀_mem c
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add]; exact M.add_mem ih₁ ih₂
    | mul_X g i ih =>
      rw [map_mul, map_mul, map_mul]
      exact M.mul_mem ih (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have hL_mem : ∀ a : FuncField 𝔭, algebraMap (FuncField 𝔭) (L1 𝔭 m) a ∈ M := by
    intro a
    obtain ⟨⟨num, den⟩, ha⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (CoordRing 𝔭)) a
    dsimp only at ha
    obtain ⟨gn, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨gd, hgd⟩ := Ideal.Quotient.mk_surjective (den : CoordRing 𝔭)
    rw [← ha, IsFractionRing.mk'_eq_div, map_div₀]
    refine M.div_mem (hCoord_mem gn) ?_
    rw [← hgd]; exact hCoord_mem gd
  have hS1_mem : ∀ q : S1 𝔭 m, algebraMap (S1 𝔭 m) (L1 𝔭 m) q ∈ M := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have : algebraMap (S1 𝔭 m) (L1 𝔭 m) (MvPolynomial.C a) =
          algebraMap (FuncField 𝔭) (L1 𝔭 m) a := by
        rw [IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]; rfl
      rw [this]; exact hL_mem a
    | add q₁ q₂ ih₁ ih₂ => rw [map_add]; exact M.add_mem ih₁ ih₂
    | mul_X q p ih =>
      rw [map_mul]
      refine M.mul_mem ih ?_
      have hX : algebraMap (S1 𝔭 m) (L1 𝔭 m) (MvPolynomial.X p) =
          algebraMap (E1 R₀ m) (L1 𝔭 m) (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.X (p.1, p.2.succ))) := by
        change _ = embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.X (p.1, p.2.succ)))
        rw [embE1_algebraMap]
        simp [phiRowsLt]
      rw [hX]
      exact M.algebraMap_mem _
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨num, den⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (S1 𝔭 m)) z
  dsimp only at hz
  rw [← hz, IsFractionRing.mk'_eq_div]
  exact M.div_mem (hS1_mem num) (hS1_mem den)

/-- `L₁ / E₁` is a finite field extension. -/
lemma L1_finiteDimensional {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have hfin : FiniteDimensional (E1 R₀ m)
      (IntermediateField.adjoin (E1 R₀ m)
        (Set.range (fun i : Fin 3 => algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i)))) := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (xiAff_isAlgebraic_E1 h𝔭 hdim i).isIntegral
  have htop := adjoin_xiAff_eq_top h𝔭 hdim
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv

/-- `L₁ / E₁` is separable (characteristic zero). -/
lemma L1_isSeparable {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    Algebra.IsSeparable (E1 R₀ m) (L1 𝔭 m) := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : CharZero (E1 R₀ m) := by
    refine charZero_of_injective_algebraMap (R := R₀) ?_
    rw [IsScalarTower.algebraMap_eq R₀ (R1 R₀ m) (E1 R₀ m)]
    exact (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m)).comp (MvPolynomial.C_injective (Fin m × Fin 4) R₀)
  exact ⟨fun x => (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable⟩

/-- Algebraic closure `Ω = AlgebraicClosure (E₁ R₀ m)`. -/
abbrev Omega (R₀ : Type u) [CommRing R₀] [IsDomain R₀] (m : ℕ) :=
  AlgebraicClosure (E1 R₀ m)

/-- The projective generic point `β_σ = (1, σ(ξ₁), σ(ξ₂), σ(ξ₃)) : Fin 4 → Ω` associated to an
`E₁`-embedding `σ : L₁ →ₐ[E₁] Ω`. -/
noncomputable def betaPoint {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m)
    (σ : letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra;
      L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m) : Fin 4 → Omega R₀ m :=
  Fin.cases 1 (fun i => σ (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i)))

/-- A homogeneous polynomial `H ∈ R₀[X₀, X₁, X₂, X₃]` vanishes at `β_σ` iff `H ∈ 𝔭`. -/
theorem eval₂_betaPoint_eq_zero_iff {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    (σ : letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra;
      L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m)
    {d : ℕ} {H : MvPolynomial (Fin 4) R₀} (hHd : H.IsHomogeneous d) :
    MvPolynomial.eval₂ (algebraMap R₀ (Omega R₀ m)) (betaPoint h𝔭 hdim σ) H = 0 ↔ H ∈ 𝔭 := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  let fL : FuncField 𝔭 →+* Omega R₀ m :=
    σ.toRingHom.comp (algebraMap (FuncField 𝔭) (L1 𝔭 m))
  have hfL_compat : ∀ c : R₀, fL (algebraMap R₀ (FuncField 𝔭) c) = algebraMap R₀ (Omega R₀ m) c := by
    intro c
    have h1 : algebraMap (FuncField 𝔭) (L1 𝔭 m) (algebraMap R₀ (FuncField 𝔭) c) =
        algebraMap (E1 R₀ m) (L1 𝔭 m) (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c)) := by
      change _ = embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c))
      rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
      rfl
    dsimp only [fL]
    rw [RingHom.comp_apply, h1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ.commutes,
      IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m),
      IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)]
    rfl
  have heval : MvPolynomial.eval₂ (algebraMap R₀ (Omega R₀ m)) (betaPoint h𝔭 hdim σ) H =
      fL (MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) H) := by
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext c; exact (hfL_compat c).symm
    · ext k; refine Fin.cases ?_ (fun i => ?_) k
      · simp [betaPoint, xiProj]
      · simp [betaPoint, xiProj, fL]
  rw [heval, ← eval₂_xiProj_eq_zero_iff h𝔭 hHd]
  exact ⟨fun h => fL.injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

/-- Distinct `E₁`-embeddings `σ : L₁ →ₐ[E₁] Ω` give distinct affine points `(β_σ(1), β_σ(2), β_σ(3))`. -/
lemma betaPoint_injective {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    Function.Injective (fun (σ : L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m) (i : Fin 3) =>
      betaPoint h𝔭 hdim σ i.succ) := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  intro σ₁ σ₂ h
  let eqF : IntermediateField (E1 R₀ m) (L1 𝔭 m) :=
    { carrier := {x | σ₁ x = σ₂ x}
      mul_mem' := fun hx hy => by
        change σ₁ (_ * _) = σ₂ (_ * _); rw [map_mul, map_mul, hx, hy]
      one_mem' := (by change σ₁ 1 = σ₂ 1; simp), add_mem' := fun hx hy => by
        change σ₁ (_ + _) = σ₂ (_ + _); rw [map_add, map_add, hx, hy]
      zero_mem' := by change σ₁ 0 = σ₂ 0; simp
      inv_mem' := fun _ hx => by
        change σ₁ (_⁻¹) = σ₂ (_⁻¹); rw [map_inv₀, map_inv₀, hx]
      algebraMap_mem' := fun r => by change σ₁ _ = σ₂ _; simp }
  have hle : IntermediateField.adjoin (E1 R₀ m)
      (Set.range (fun i : Fin 3 => algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i))) ≤ eqF := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact congr_fun h i
  rw [adjoin_xiAff_eq_top h𝔭 hdim, top_le_iff] at hle
  ext x
  have hx : x ∈ eqF := by rw [hle]; trivial
  exact hx

end SplittingSetup

end Nesterenko1996.ChowForm
