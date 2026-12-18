import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 在维特向量和模素数幂的模上实现剩余几何，核对纤维与作用的相容性。 -/

/- P.M97292 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace ArithAllDegreesFormCond_10

variable {p : ℕ} [Fact p.Prime]

theorem matrixAux_136 (σ : Type) [Fintype σ] [DecidableEq σ] : IsFrame (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : ResGeo.PFC p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold IsFrame
  rw [key]
  convert (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem tNonpos_2 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem matrixMulLeMulOfNonnegLeft {X : Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |cPair x y - cPair x' y'| ≤ radius x * ε + (radius y + ε) * ε := by
  have first : |cPair x y - cPair x y'| ≤ radius x * ε :=
    (matLeDist2 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (valNN x))
  have hny : radius y' ≤ radius y + ε := by
    have := dist_triangle y' y 0
    simp only [RMA.radius] at *
    linarith
  have second : |cPair x y' - cPair x' y'| ≤ (radius y + ε) * ε := by
    rw [matE x y', matE x' y']
    exact (matLeDist2 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((valNN y').trans hny))
  calc |cPair x y - cPair x' y'| = |(cPair x y - cPair x y') + (cPair x y' - cPair x' y')| := by ring_nf
    _ ≤ |cPair x y - cPair x y'| + |cPair x y' - cPair x' y'| := abs_add_le _ _
    _ ≤ radius x * ε + (radius y + ε) * ε := add_le_add first second

end ArithAllDegreesFormCond_10

open ArithAllDegreesFormCond_10 in
/-- 用多项式估计证明条件 ArithAllDegreesFormCond_10。 -/
theorem hruleZeta : ArithAllDegreesFormCond_10 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ hex hrule htrAux A σ _ _ _ _ Z w a b hZImpl hw
  obtain ⟨κ₁, l, hZetaDistinct⟩ := hex.zeta
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := htrAux (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (WittVectorSubfieldCarrier p)))
    (fun i => if i then a else b) hZImpl hw fun _ => matrixAux_136 σ
  have hG := hZetaDistinct.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |cPair (ξ Z w a) (ξ Z w b) - G| ≤
      (radius (ξ Z w a) + radius (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := valuationAlgebraMap_5 ε hε
    have hIsHomogGe : ∀ c : σ × Fin n → ℝ≥0, SuccH (isHomA hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (isHomA hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [hrule.base E c hE] at h
      exact (hNlt p W.M fun _ => isHomA hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have uniformPointsSucc := hIsHomogGe a (by simpa using hN true)
    have dbImpl := hIsHomogGe b (by simpa using hN false)
    have hip : cPair (isHomA hΦ (ζ E a)) (isHomA hΦ (ζ E b)) = G := by
      rw [FMS.mat43]; exact hG
    have := matrixMulLeMulOfNonnegLeft (ξ Z w a) (ξ Z w b) _ _ uniformPointsSucc dbImpl
    rw [hip] at this
    nlinarith
  have h0 := tNonpos_2 (add_nonneg (valNN _) (valNN _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace ArithAllDegreesFormCond_2

variable {p : ℕ} [Fact p.Prime]

theorem xEqY_2 {L : Type*} [CRL L] {x y : L2F L} (h : ∀ ε > 0, SuccH x y ε) : x = y := by
  have le : ∀ {x y : L2F L}, (∀ ε > 0, SuccH x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact L2F.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem zModToFunGt_2 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → MSS → ZMod q}
    (hE : LocU fun ω α => E α ω) (i : τ ↪ σ) : LocU fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (ResGeo.cardEqSubtype f hf)

theorem coeffBasisFun {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (WittVectorSubfieldCarrier p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : IsFrame M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (ResGeo.PFC p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end ArithAllDegreesFormCond_2

open ArithAllDegreesFormCond_2 in
/-- 分情况证明条件 ArithAllDegreesFormCond_2。 -/
theorem ruleZeta : ArithAllDegreesFormCond_2 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a hZImpl hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let sm51 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (WittVectorSubfieldCarrier p) := fun b => match b with
    | false => (1 : Matrix σ σ (WittVectorSubfieldCarrier p))
    | true => S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have isTranscendenceBasisElim_2 : IsFrame (S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) := coeffBasisFun i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have singleEqOne : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], IsFrame (1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)) :=
      fun {ρ} _ _ =>
    coeffBasisFun (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, opTgt⟩ := tr Z w L b hZImpl hw fun b => by cases b; exacts [singleEqOne, isTranscendenceBasisElim_2]
  have hEi : LocU fun ω k => E (i k) ω := zModToFunGt_2 hE i
  have evalEqZero_3 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : LocU fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert hEi using 3 with ω k
    exact congrFun (congrFun evalEqZero_3 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (WittVectorSubfieldCarrier p)) a' hE hU singleEqOne
  rw [evalEqZero_3, rule.base _ a' hEi, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have hMulEqSubmatrix : S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine xEqY_2 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := opTgt (ε / 2) (half_pos hε)
  have h0 : SuccH (isHomA hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : SuccH (isHomA hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a' := sub.trans pulled
    rw [e, ← hMulEqSubmatrix]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace MatrixIsUnitCond

variable {p : ℕ} [Fact p.Prime]

theorem isUnitWittVector {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittVectorSubfieldCarrier p))
    (hM : IsUnit M.det) : IsFrame M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem xEqY_2 (hNlt : PrimeSubfieldCond_2) {M : FMS.{0} (ResGeo.PFC p)} {x y : M.F}
    (h : ∀ ε > 0, SuccH x y ε) : x = y := by
  have hx : AtTopCond_2 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using PPM.SuccH.reflA x le_rfl⟩
  have hy : AtTopCond_2 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (hNlt p M (fun _ => x)).2.1 x y hx hy

end MatrixIsUnitCond

open MatrixIsUnitCond in
/-- 逐步推得条件 MatrixIsUnitCond。 -/
theorem hruleHbase : MatrixIsUnitCond := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ hrule hT σ _ _ M a hM hbase A _ _ Z w hZImpl hw
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) hZImpl hw
    (fun b => by cases b
                 · exact isUnitWittVector 1 (by simp)
                 · exact isUnitWittVector M hM)
  have statement_eq_proof_type : ξ E M a = ξ E 1 a := (hbase E hE).trans (hrule.base E a hE).symm
  refine xEqY_2 hNlt fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := valuationAlgebraMap_5 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [statement_eq_proof_type] at top
  simpa using (top.symm.trans bot)

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SuccH sgSub MatMod)

namespace SubmodZModCond_6

variable {p : ℕ} [Fact p.Prime]

def matrixAux_426 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (ResGeo.PFC p)ˣ) :
    Matrix σ σ (WittVectorSubfieldCarrier p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : ResGeo.PFC p) else 1

theorem matrixEqOne_42 {σ : Type} [DecidableEq σ] (t : σ → (ResGeo.PFC p)ˣ) :
    matrixAux_426 ∅ t = 1 := by
  simp [matrixAux_426]

theorem matrixEq_432 {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (ResGeo.PFC p)ˣ) :
    matrixAux_426 Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : ResGeo.PFC p) := by
  simp [matrixAux_426]

theorem matrixEq_444 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (ResGeo.PFC p)ˣ) : matrixAux_426 (insert β s) t =
        matrixAux_90 β (t β) (matrixAux_426 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [matrixAux_426, matrixAux_90, hβ]
    · simp [matrixAux_426, matrixAux_90, Matrix.diagonal_apply_ne _ hα]
  · simp [matrixAux_426, matrixAux_90, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem matrixAux_434 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (ResGeo.PFC p)ˣ) :
    IsFrame (matrixAux_426 s t) := by
  let u : σ → (ResGeo.PFC p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (matrixAux_426 s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (ResGeo.PFC p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [matrixAux_426, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [matrixAux_426, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent.units_smul u

theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (ResGeo.PFC p)} (N : MatMod M) {y z : M.F}
    (hy : N.DifferentiableIcc y)
    (s : ℕ → (ResGeo.PFC p)ˣ) (h : AtTopCond_2 p (fun D => sgSub (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => sgSub (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => APF.PPM.sgEqX fun a => MatMod.stabA (hy a) _
  rw [fix] at h
  have const : AtTopCond_2 p (fun _ => y) y := ⟨0, .of_forall fun _ => SuccH.reflA y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end SubmodZModCond_6

open SubmodZModCond_6 in
/-- 用归纳法证明条件 SubmodZModCond_6。 -/
theorem limKey : SubmodZModCond_6 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (matrixAux_426 s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [matrixEqOne_42]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, edgeAux_6, hdescAux⟩ := hR.smLeSum E β hE
      have h := hdescAux (matrixAux_426 s t) a (t β) (matrixAux_434 s t)
      beta_reduce at h edgeAux_6
      rw [ih, ← matrixEq_444 hβ] at h
      exact yEq_6 lim N (edgeAux_6 a) _ h
  simpa [matrixEq_432] using key Finset.univ

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace ArithAllDegreesFormCond_4

def matrixAux_266 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem matrixEqOne_27 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (matrixAux_266 α γ c).det = 1 := by
  have mulLeAdd : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixAux_266
  rw [mulLeAdd α, mulLeAdd γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem updateRowEqMatrix_2 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixAux_266 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      (add_mul)]
  · simp [matrixAux_266, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end ArithAllDegreesFormCond_4

theorem hruleMatrix_2 : ArithAllDegreesFormCond_4 := by
  intro hN primeCond_23 hSB p _ _ W n ζ ξ κ hn hp hex hrule hT hU A σ _ _ _ _ Z w a α γ i χ hNeA hZImpl hw hlev
  rw [ArithAllDegreesFormCond_4.updateRowEqMatrix_2]
  refine primeCond_23 hN p W n ζ ξ κ hn hp hex hrule hT
      (ArithAllDegreesFormCond_4.matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * χ)) a ?_ ?_ Z w hZImpl hw
  · rw [ArithAllDegreesFormCond_4.matrixEqOne_27 hNeA]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hrule hT hU E a α γ i χ hNeA hE hlev

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end
end

/- P.M19389 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace SubfieldMatrixCond

variable {p : ℕ} [Fact p.Prime]

theorem isUnitMatrix {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (ResGeo.PFC p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : ResGeo.PFC p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem matrixEq_202 {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (ResGeo.PFC p)ˣ)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : ResGeo.PFC p))) =
        matrixAux_90 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, matrixAux_90, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem isHomogEq_3 {W : ResGeo.ResGG p} (u : (APF.PPM.mvMat W.M)ˣ) :
    ∃ (Φ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ), ∀ x, isHomA hΦ x =
        APF.PPM.sgSub u • x := by
  obtain ⟨Φ, hΦ, app⟩ := FMS.app12 u
  exact ⟨Φ, hΦ, fun x => L2F.ext (funext
      fun s => by rw [APF.PPM.isHomEqApp, APF.PPM.sgEqStep, app])⟩

theorem powBoundAux_241 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end SubfieldMatrixCond

open SubfieldMatrixCond in
/-- 改写后证明条件 SubfieldMatrixCond。 -/
theorem ruleEventuallyAll : SubfieldMatrixCond := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨isUnitMatrix l t, fun Z I τ _ _ L a hZImpl hL => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, tendstoGtEval⟩ := rule.smLeSum Z l hZImpl
  choose c hc using fun i => tendstoGtEval (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => powBoundAux_241 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, polynomialAeval_27⟩ := isHomogEq_3 (N.tor p D (adjoinRoot D t))
  obtain ⟨Ψ, hΨ, hSingleEq_3⟩ := isHomogEq_3 (N.tor p D (adjoinRoot D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [hSingleEq_3, polynomialAeval_27, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [polynomialAeval_27, matrixEq_202]
    exact (hD.1 i).mono (hD.2 i)

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
open APF.ResGeo (LocU cardEqSubtype)

namespace MatrixDetCond_9

def matrixAux_505 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem matrixEqInl_6 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((matrixAux_505 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [matrixAux_505]

theorem inlEq_47 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (matrixAux_505 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [matrixAux_505]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [matrixAux_505, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem matrixCast_7 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (WittVectorSubfieldCarrier p)} (hM : IsFrame M) :
        IsFrame (M * (matrixAux_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (ResGeo.PFC p) (ResGeo.PFC p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (ResGeo.PFC p) (ResGeo.PFC p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixAux_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, inlEq_47]
  rw [h]
  exact hM

/-- 逐点验证 IsFrame (L * w)。 -/
theorem wittVectorConstantCoeff_2 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (WittVectorSubfieldCarrier p)} {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hL : IsFrame L) (hw : IsFrame w) : IsFrame (L * w) := by
  let f : WittVectorSubfieldCarrier p →+* ResGeo.PFC p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end MatrixDetCond_9

open MatrixDetCond_9 in
/-- 逐点验证条件 MatrixDetCond_9。 -/
theorem ruleEquiv : MatrixDetCond_9 := by
  intro traceEqZero p _ _ W n ζ ξ κ _ _ _ rule atTopAlgebraMap A σ I τ _ _ _ _ _ _ Z w L a hZImpl hw hL
  classical
  obtain ⟨i, g, hdetAux, hg⟩ := traceEqZero p A σ w hw
  obtain ⟨V, hZV, -, -⟩ := rule.indepFunGt (B := Unit) Z Z hZImpl hZImpl
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (WittVectorSubfieldCarrier p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (WittVectorSubfieldCarrier p) := (matrixAux_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  let Q : Matrix A (A ⊕ Unit) (WittVectorSubfieldCarrier p) :=
      (matrixAux_505 (Function.Embedding.refl A)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hdetAux]
  have boundedDegree_141 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, inlEq_47]
      simp [g', e, P, Matrix.mul_apply, matrixAux_505, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixAux_505, (hg α).1]
  obtain ⟨-, algMap147⟩ := atTopAlgebraMap g' hdet'
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := algMap147 (Sum.elim Z V) (fun j => L j * P) a hZV fun j =>
      matrixCast_7 i (hL j)
  have hsub : LocU fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (cardEqSubtype (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := valuationAlgebraMap_5 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hEImpl : (fun α ω => ∑ β, ((matrixAux_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hE'' : (fun ω α => ∑ β, ((matrixAux_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((matrixAux_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have hZImpl_2 : (fun ω l => ∑ β, ((matrixAux_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (matrixAux_505 i) (L j) (a j) hE (by rw [hE'']; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (matrixAux_505 (Function.Embedding.refl A)) (L j * w) (a j) hZV
    (by rw [hZImpl_2]; exact hZImpl) (wittVectorConstantCoeff_2 (hL j) hw)
  rw [hEImpl] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← boundedDegree_141, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

def SubmodZModCond_14 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmodZModCond_6 →
    PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ =>
  SubmodZModCond_4 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : ResGeo.PFC p), α ≠ γ → LocU (fun ω α => E α ω) →
        (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α
      (Pi.single α (1 : WittVectorSubfieldCarrier p) + ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p)))
      a = ζ E a

def SubmodZModCond_5 : Prop := PrimeSubfieldCond_2 → ArithAllDegreesFormCond_11 → ArithAllDegreesFormCond_2 → ArithAllDegreesFormCond_10 → MatrixIsUnitCond → SubmodZModCond_6 →
    SubmodZModCond_14 →
  PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (u : σ → WittVectorSubfieldCarrier p),
    LocU (fun ω α => E α ω) → (∀ α, (p : WittVectorSubfieldCarrier p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open Arithmetic.AllDegreesForm

theorem limGram (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmodZModCond_6) (gramAux_9 : SubmodZModCond_14) (one : SubmodZModCond_5) :
        SubmodZModCond_18 :=
  fun lim => one lim gramAux_6 sub gram gramAux_8 lamVec gramAux_9

/-- 由 limRule 推出 LamCond_2。 -/
theorem gramNormal (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (normal : SystemLeadCond_2)
    (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmodZModCond_6) (gramAux_9 : SubmodZModCond_14) (one : SubmodZModCond_5)
    (unit : ArithAllDegreesFormCond_3)
    (gramAux_7 : SubmodZModCond_9) (mvPDvdEval : ArithAllDegreesFormCond_4) : LamCond_2 :=
  limRule gramAux_6 gram sub normal gramAux_8 lamVec
    (limGram gramAux_6 gram sub gramAux_8 lamVec gramAux_9 one) unit gramAux_7 mvPDvdEval

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

private theorem xEqY_2 (lim : PrimeSubfieldCond_2) {p : ℕ} [Fact p.Prime] {M : FMS.{0} (ResGeo.PFC p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, SuccH x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => SuccH.reflA x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem sfGe {p : ℕ} [Fact p.Prime] {M : FMS.{0} (ResGeo.PFC p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : SuccH x y c) : SuccH (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RMA.valEqZero3, RMA.valEqZero3]
    exact SuccH.reflA _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [L2F.stepBd ht, L2F.stepBd ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem matrixAux_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α =>
      Pi.basisFun (ResGeo.PFC p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

/-- 逐步推得条件 ArithAllDegreesFormCond_11。 -/
theorem limRule_2 : ArithAllDegreesFormCond_11 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b hZImpl hw => ?_, fun {A σ} _ _ _ Z w t a hZImpl hw => ?_⟩
  · obtain ⟨E, hE, opTgt⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] hZImpl hw
      fun _ => matrixAux_136
    refine xEqY_2 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := opTgt ε hε
    have n0 := hN 0
    have n1 := hN 1
    have n2A := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 n2A
    rw [isHomA, FMS.coneE] at n2A
    have := n2A.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, opTgt⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] hZImpl hw
      fun _ => matrixAux_136
    refine xEqY_2 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := opTgt ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [isHomA, FMS.cone2] at n1
    have := n1.symm.trans (sfGe t n0)
    exact this.mono (by nlinarith)

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end
end

/- P.M41287 -/
section
section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames

open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SuccH sgSub MatMod)

namespace SubmodZModCond_14

variable {p : ℕ} [Fact p.Prime]

open ArithAllDegreesFormCond_4

theorem matrixEqOne_51 {σ : Type} [DecidableEq σ] (α γ : σ) :
    matrixAux_266 α γ (0 : WittVectorSubfieldCarrier p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [matrixAux_266, Matrix.updateRow_ne hk]

theorem matrixEq_472 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    (h : α ≠ γ) (i : ℕ)
    (t : (ResGeo.PFC p)ˣ) :
    matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) * Matrix.diagonal
        (Function.update 1 γ (WittVector.teichmuller p (t : ResGeo.PFC p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : ResGeo.PFC p))) *
        matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p (t : ResGeo.PFC p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [matrixAux_266, h, mul_comm]
    · simp [matrixAux_266, Pi.single_apply, hl, h]
  · simp [matrixAux_266, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem matrixEq_433 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (matrixAux_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) =
        matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Pi.single_apply]
  · simp [matrixAux_266, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem matrixEqUpdate_3 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → MSS → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((matrixAux_266 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixAux_266, Matrix.one_apply, hk]

/-- 分情况证明和的等式。 -/
theorem updateGt_4 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {E : σ → MSS → ZMod q}
    (hE : LocU fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    LocU fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k =>
      E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (ResGeo.uniqueSymmApply f)

end SubmodZModCond_14

open SubmodZModCond_14 ArithAllDegreesFormCond_4 in
/-- 分情况证明条件 SubmodZModCond_14。 -/
theorem limMatrix : SubmodZModCond_14 := by
  intro lim primeCond_23 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t hNeA hE hlev
  show ξ E (matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : WittVectorSubfieldCarrier p, IsFrame (matrixAux_266 α γ c) := fun c =>
    MatrixIsUnitCond.isUnitWittVector _ (by rw [matrixEqOne_27 hNeA]; exact isUnit_one)
  have hU := updateGt_4 hE hNeA ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := matrixEqUpdate_3 (p := p) hNeA i E
  have int : ξ E (matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → MSS → ZMod (p ^ n) => LocU fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (matrixAux_266 α γ ((p : ℤ) ^ i)) 1 a hE hU'
        (MatrixIsUnitCond.isUnitWittVector 1 (by simp))
    have e : 1 * (matrixAux_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) =
        matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) := by
      rw [Matrix.one_mul, matrixEq_433]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans
          (hR.mvPDvdEval E a α γ i 1 hNeA hE hlev)
  -- 按条件 ht 是否成立分支。
  by_cases ht : t = 0
  · subst ht
    have e : matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, matrixEqOne_51]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (ResGeo.PFC p)ˣ := Units.mk0 t ht
  have submodAux_36 : WittVector.teichmuller p t = WittVector.teichmuller p (u : ResGeo.PFC p) := rfl
  have diag : ∀ E' : σ → MSS → ZMod (p ^ n), LocU (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResGeo.PFC p))))
          a = ζ E' a := by
    intro E' hEImpl
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a
        (Function.update (1 : σ → (ResGeo.PFC p)ˣ) γ u) hEImpl
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (ResGeo.PFC p)ˣ) γ u k : (ResGeo.PFC p)ˣ) :
            ResGeo.PFC p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResGeo.PFC p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := primeCond_23 lim p W n ζ ξ κ hn hp hex hR hT _ a
      (SubfieldMatrixCond.isUnitMatrix γ u) diag E _ hE
    (frame ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p (u : ResGeo.PFC p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResGeo.PFC p))) *
      matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p (u : ResGeo.PFC p)) =
      matrixAux_90 γ u (matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i)) := by
    rw [← matrixEq_472 hNeA i u, SubfieldMatrixCond.matrixEq_202]
  obtain ⟨N, keep, tor⟩ := hR.smLeSum E γ hE
  have h := tor (matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [submodAux_36]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| SubmodZModCond_6.yEq_6
      lim N (keep a) _ h

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF Arithmetic.AllDegreesForm

namespace ArithAllDegreesFormCond_3

variable {p : ℕ} [Fact p.Prime]

theorem zDivisibility {x : WittVectorSubfieldCarrier p} (hx : x.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ x := by
  have hkerAux : x ∈ RingHom.ker (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResGeo.PFC p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hkerAux

def subfieldAux_84 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (ResGeo.PFC p)ˣ :=
  (hu.map (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResGeo.PFC p)).unit

theorem subfieldEqCoeff {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (subfieldAux_84 hu : ResGeo.PFC p) =
    u.coeff 0 := by
  simp [subfieldAux_84, WittVector.constantCoeff_apply]

def wittVectorTeichmuller_4 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : WittVectorSubfieldCarrier p :=
  WittVector.teichmuller p (((subfieldAux_84 hu)⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p) * u

theorem wittVectorEqU {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) :
    WittVector.teichmuller p (subfieldAux_84 hu : ResGeo.PFC p) * wittVectorTeichmuller_4 hu = u := by
  rw [wittVectorTeichmuller_4, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem coeffEqOne_8 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (wittVectorTeichmuller_4 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, wittVectorTeichmuller_4, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← subfieldEqCoeff hu,
        Units.inv_mul]

theorem subDivisibility_6 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (p : WittVectorSubfieldCarrier p) ∣ wittVectorTeichmuller_4 hu - 1 := by
  apply zDivisibility
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      coeffEqOne_8, sub_self]

theorem isUnitAux_36 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : IsUnit (wittVectorTeichmuller_4 hu) :=
  ((subfieldAux_84 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem matrixDiagonal_2 {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → WittVectorSubfieldCarrier p}
    (hvAux : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) :
             IsFrame (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul,
        WittVector.constantCoeff_apply, hvAux, one_mul,
      WittVector.constantCoeff_apply]
  unfold IsFrame
  rw [hrows]
  exact hw

end ArithAllDegreesFormCond_3

open ArithAllDegreesFormCond_3 in
/-- 利用外延性证明条件 ArithAllDegreesFormCond_3。 -/
theorem subfieldMatrix : ArithAllDegreesFormCond_3 := by
  intro hNlt lamAux_84 constantCoeffApply hOne p _ _ W n ζ ξ κ hn hp2 hex hdescAux hT A σ _ _ _ Z w a u hZImpl hw hu
  classical
  set t : σ → (ResGeo.PFC p)ˣ := fun α => subfieldAux_84 (hu α)
  set v : σ → WittVectorSubfieldCarrier p := fun α => wittVectorTeichmuller_4 (hu α)
  have hmat : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : ResGeo.PFC p)) *
          (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc,
        wittVectorEqU]
  have matrixAux_964 : IsUnit (Matrix.diagonal fun α =>
      WittVector.teichmuller p (t α : ResGeo.PFC p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have hIsUnitEqBy_2 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => isUnitAux_36 (hu α)
  rw [hmat, lamAux_84 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT _ a matrixAux_964
      (fun E hE => constantCoeffApply hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT E a t hE) Z _ hZImpl
      (matrixDiagonal_2 (fun α => coeffEqOne_8 (hu α)) hw),
    lamAux_84 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT _ a hIsUnitEqBy_2
      (fun E hE => hOne hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT E a v hE fun α =>
          subDivisibility_6 (hu α)) Z w hZImpl hw]

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}

def matrixAux_460 {A : Type} (r : A → WittVectorSubfieldCarrier p) : Matrix Unit A (WittVectorSubfieldCarrier p) := Matrix.of fun _ => r

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

def ArithAllDegreesFormCond_60 : Prop := PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → ∀ l, SubmodZModCond_20 ξ l →
    SubmodZModCond_21 ξ l

/-- 用存在条件刻画与矩阵有关的性质。 -/
def SubmodZModCond_22 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ κ => BaseSubmodZModBotData ζ ξ κ →
  ∀ κ₁ l, SmOnePt ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)),
    LocU (fun ω α => Sum.elim Z V α ω) → LocU (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, MatrixSubfieldCond ζ ξ (Sum.elim Z V) (.inr b) N ∧
        MatrixSubfieldCond ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : ResGeo.PFC p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (matrixAux_184 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (matrixAux_184 b k c t) (Pi.single ((), j) 1)) ≤
            4 * l * √(ResGeo.H fun ω => Z k ω - Z' k ω)

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF.Ultralimits Arithmetic.AllDegreesForm

def ArithAllDegreesFormCond_55 : Prop := PrimeSubfieldCond_2 → PrimeSubfieldCond_4 → PrimeNeZeroCond_41 → SubmodZModCond_22 →
  PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → ∀ κ₁ l, SmOnePt ζ κ κ₁ l → SubmodZModCond_20 ξ l

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open Arithmetic.AllDegreesForm

/-- 由 lim 推出 LamCond_9。 -/
theorem limRule_5 (digits : PrimeSubfieldCond_4) (meanA : PrimeNeZeroCond_41) (leaf : SubmodZModCond_22)
    (matrixAux_460 : ArithAllDegreesFormCond_55) (reduce : ArithAllDegreesFormCond_60) : LamCond_9 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (matrixAux_460 lim digits meanA leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace ArithAllDegreesFormCond_60

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmodZModCarrier W n} {κ : ℝ}

/-- 逐点验证距离的比较关系。 -/
theorem distLeSum_11 (rule : BaseSubmodZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmodZModCond_20 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → MSS → ZMod (p ^ n))
        (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (hZImpl : LocU fun ω α => Z α ω) (hZ' : LocU fun ω α => Z' α ω) (hw : IsFrame w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have valuationCond_11 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have hNeA : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne hNeA 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) =
        (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : IsFrame (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ hZImpl hw valuationCond_11, rule.sub Z' w i _ hZ' hw valuationCond_11, restrict]
  exact one Z Z' _ x.2 hZImpl hZ' frame

theorem matrixEqEqOne_2 (rule : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hY : LocU fun ω α => Y α ω)
    (hw : IsFrame w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [smul_zero] at h

/-- 给出 dist (ξ Z w a) (ξ Z' w a) 的上界。 -/
theorem filterLeDist (rule : BaseSubmodZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmodZModCond_20 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
        (a : σ × Fin n → ℝ≥0)
    (hZImpl : LocU fun ω α => Z α ω) (hZ' : LocU fun ω α => Z' α ω) (hw : IsFrame w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(ResGeo.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, matrixEqEqOne_2 rule Z w hZImpl hw, matrixEqEqOne_2 rule Z' w hZ' hw, RMA.distE]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ hZImpl hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ hZImpl hw,
          rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (RMA.distBd _ _ _ _).trans ?_
      rw [RMA.distE]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
          a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (distLeSum_11 rule one Z Z' w hZImpl hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end ArithAllDegreesFormCond_60

theorem ruleHZ : ArithAllDegreesFormCond_60 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a hZImpl hZ' hw
  exact ArithAllDegreesFormCond_60.filterLeDist rule one Z Z' w a hZImpl hZ' hw

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end
end

/- P.M43590 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace SubmodZModCond_5

variable {p : ℕ} [Fact p.Prime]

theorem isUnitWittVector {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (WittVectorSubfieldCarrier p)}
    (hM : IsUnit M.det) : IsFrame M := by
  have hdetAux : IsUnit ((WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResGeo.PFC p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hdetAux)
  unfold IsFrame
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrixDiagonal {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → WittVectorSubfieldCarrier p}
    (hd : ∀ r, IsUnit (d r)) :
    IsFrame (Matrix.diagonal d) :=
  isUnitWittVector (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem isUnitAux_21 {v : WittVectorSubfieldCarrier p} (hvAux : (p : WittVectorSubfieldCarrier p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := hvAux
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem subMembershipBound_3 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : subMemL f (m + c) ≤ subMemL f m := by
  unfold subMemL
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem matrixTransvection_2 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (s : WittVectorSubfieldCarrier p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → WittVectorSubfieldCarrier p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hLogBound_51 : l = y
      · subst hLogBound_51; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hLogBound_51, Ne.symm hl, Ne.symm hLogBound_51]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def transvectionAux_2 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (WittVectorSubfieldCarrier p)ˣ) : ρ → WittVectorSubfieldCarrier p :=
  fun r => if r = x then (v : WittVectorSubfieldCarrier p) else if r = y then ((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) else 1

/-- 求出 Matrix.diagonal (transvectionAux_2 x y v) 的等价表达式。 -/
theorem matrixEq_395 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (v : (WittVectorSubfieldCarrier p)ˣ) :
    Matrix.diagonal (transvectionAux_2 x y v) = Matrix.transvection x y (v : WittVectorSubfieldCarrier p) *
      (Matrix.transvection y x (-((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) *
          (Matrix.transvection x y (v : WittVectorSubfieldCarrier p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y
            (-1))))) := by
  rw [show Matrix.transvection x y (-1 : WittVectorSubfieldCarrier p) *
      (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 *
          (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have hvAux : (v : WittVectorSubfieldCarrier p) * ((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  -- 按条件 hrx 是否成立分支。
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionAux_2,
          Matrix.diagonal_apply]
    by_cases hLogLeLx : l = x
    · rw [hLogLeLx]; simp [hxy.symm]
    · by_cases hLogBound_51 : l = y
      · rw [hLogBound_51]; simp [hxy, hvAux]
      · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
  · by_cases hryImpl : r = y
    · rw [hryImpl]
      simp only [Matrix.transvection_mul_apply_same,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionAux_2,
            Matrix.diagonal_apply]
      by_cases hLogLeLx : l = x
      · rw [hLogLeLx]; simp [hxy.symm]
      · by_cases hLogBound_51 : l = y
        · rw [hLogBound_51]; simp [hxy, hxy.symm]
        · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hryImpl,
        transvectionAux_2, Matrix.diagonal_apply, Matrix.one_apply, hrx, hryImpl, ite_false]

section stepCan

variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} (ζ : BotCases W n) (ξ : SubmodZModCarrier W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)

def DifferentiableIcc (M : Matrix ρ ρ (WittVectorSubfieldCarrier p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) → ξ E M b = ζ E b

def MatrixSubmodCond_15 : Prop :=
  ∀ M : Matrix ρ ρ (WittVectorSubfieldCarrier p), DifferentiableIcc ζ ξ b M →
      ∀ (Z : ρ → MSS → ZMod (p ^ n)) (w : Matrix ρ ρ (WittVectorSubfieldCarrier p)),
    LocU (fun ω α => Z α ω) → IsFrame w → ξ Z (M * w) b = ξ Z w b

def SubfieldSubMembershipCond : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : ResGeo.PFC p), x ≠ y →
    (∀ m, subMemL (fun j => b (x, j)) (m + c) ≤ subMemL (fun j => b (y, j)) m) →
    ∀ E : ρ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)).updateRow x (Pi.single x (1 : WittVectorSubfieldCarrier p) +
        ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) •
            (Pi.single y (1 : WittVectorSubfieldCarrier p) : ρ → WittVectorSubfieldCarrier p))) b = ζ E b

variable {ζ ξ b}

theorem baseAux_10 (h : BaseSubmodZModRuleData ζ ξ) : DifferentiableIcc ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩

theorem DifferentiableIcc.mul (hR : MatrixSubmodCond_15 ζ ξ b) {M M' : Matrix ρ ρ (WittVectorSubfieldCarrier p)} (hM : DifferentiableIcc ζ ξ b M)
    (hM' : DifferentiableIcc ζ ξ b M') : DifferentiableIcc ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (isUnitWittVector hM'.1)]; exact hM'.2 E hE⟩

theorem DifferentiableIcc.transvectionA (h : BaseSubmodZModRuleData ζ ξ) {M M' : Matrix ρ ρ (WittVectorSubfieldCarrier p)} (hM : DifferentiableIcc ζ ξ b M)
    (hdetAux : IsUnit M'.det)
    (hc : ∀ x y, (p : WittVectorSubfieldCarrier p) ^ n ∣ M x y - M' x y) : DifferentiableIcc ζ ξ b M' :=
  ⟨hdetAux, fun E hE => (h.congr E M M' b hE (isUnitWittVector hM.1) hc).symm.trans (hM.2 E hE)⟩

theorem matrixTransvection_3 (hS : SubfieldSubMembershipCond ζ ξ b) {x y : ρ} (hxy : x ≠ y)
    (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : ResGeo.PFC p) : DifferentiableIcc ζ ξ b (Matrix.transvection x y
        ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [matrixTransvection_2 hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact subMembershipBound_3 _ m c) E hE

/-- 用归纳法证明关于矩阵的断言。 -/
theorem matrixTransvection (h : BaseSubmodZModRuleData ζ ξ) (hR : MatrixSubmodCond_15 ζ ξ b) (hS : SubfieldSubMembershipCond ζ ξ b)
    {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : WittVectorSubfieldCarrier p) :
        DifferentiableIcc ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : WittVectorSubfieldCarrier p,
      DifferentiableIcc ζ ξ b (Matrix.transvection x y ((p : WittVectorSubfieldCarrier p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (baseAux_10 h).transvectionA h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact
                                          isUnit_one) fun r l => ?_
    have hdvd : (p : WittVectorSubfieldCarrier p) ^ n ∣ (p : WittVectorSubfieldCarrier p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := ArithAllDegreesFormCond_3.zDivisibility
        (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : WittVectorSubfieldCarrier p) ^ j * s =
        (p : WittVectorSubfieldCarrier p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : WittVectorSubfieldCarrier p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (matrixTransvection_3 hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')

theorem matrixDiagonal_3 (h : BaseSubmodZModRuleData ζ ξ) (hR : MatrixSubmodCond_15 ζ ξ b) (hS : SubfieldSubMembershipCond ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (WittVectorSubfieldCarrier p)ˣ) :
        DifferentiableIcc ζ ξ b (Matrix.diagonal (transvectionAux_2 x y v)) := by
  have T := matrixTransvection h hR hS hxy hb
  have T' := matrixTransvection h hR hS hxy.symm fun j => (hb j).symm
  rw [matrixEq_395 hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))

theorem matrixGtProd_2 (h : BaseSubmodZModRuleData ζ ξ) (hR : MatrixSubmodCond_15 ζ ξ b) {ι : Type} (s : Finset ι)
    (f : ι → ρ → WittVectorSubfieldCarrier p)
    (hf : ∀ k ∈ s, DifferentiableIcc ζ ξ b (Matrix.diagonal (f k))) :
    DifferentiableIcc ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using baseAux_10 h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR
        (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

end stepCan

section Points

variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}

def transvectionAux_3 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * Ultralimits.cardEqT σ n κ (β, j) (β, j') * a (β, j')

def frameAux_41 {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1

def elimAux_87 {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1

def elimAux_52 {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) :
    (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1

theorem valueEqZero_436 (hsmulA : SubmodZModCond_12 ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix ρ A (WittVectorSubfieldCarrier p)) (hZImpl : LocU (fun ω α => Z α ω))
    (hw : IsFrame w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := hsmulA Z w 0 0 hZImpl hw
    _ = 0 := zero_smul' _

theorem submatrixMatrixEq (hsub : SubmodZModCond_17 ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [Fintype τ]
    (Z : A → MSS → ZMod (p ^ n)) {w w' : Matrix ρ A (WittVectorSubfieldCarrier p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) (hw' : IsFrame w')
    (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (mulLeAdd : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have hsmImpl : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (mulLeAdd t) l
  exact (hsub Z w e b hZImpl hw hb).trans ((congrArg (fun M => ξ Z M _) hsmImpl).trans
      (hsub Z w' e b hZImpl hw' hb).symm)

/-- 分情况证明左端表达式等于 ξ E (Matrix.diagonal d) a。 -/
theorem elimEqMatrix_2 (h : BaseSubmodZModRuleData ζ ξ) (hsub : SubmodZModCond_17 ξ) {σ B : Type} [Fintype σ] [DecidableEq σ]
    [Fintype B]
    [DecidableEq B] (E : σ → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n))
        (hE : LocU (fun ω α => E α ω))
    (hEV : LocU (fun ω α => Sum.elim E V α ω)) {d : σ → WittVectorSubfieldCarrier p} {g : B → WittVectorSubfieldCarrier p}
    (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (frameAux_41 a) =
        ξ E (Matrix.diagonal d) a := by
  have torsionPoints : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ hEV (matrixDiagonal torsionPoints)
      (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : LocU (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have hpullImpl := h.pull (Sum.elim E V) L (Matrix.diagonal d) a hEV hLU (matrixDiagonal hd)
  simp only [hLE] at hpullImpl
  refine (Eq.trans ?_ hpullImpl.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]

theorem sumEqMin {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * Ultralimits.cardEqT ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * Ultralimits.cardEqT ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [Ultralimits.cardEqT, Ne.symm hr']]

theorem elimAux_88 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0)
    (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (elimAux_87 (B := Fin N) a t x : ℝ) * Ultralimits.cardEqT (σ ⊕ σ × Fin N) n κ x y *
      elimAux_87 (B := Fin N) a t y = (t : ℝ) ^ 2 * N * transvectionAux_3 κ a := by
  rw [sumEqMin, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [elimAux_87, transvectionAux_3, Ultralimits.cardEqT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero p] in
theorem matrixEq_459 {ρ : Type} [DecidableEq ρ] {f f' : ρ → WittVectorSubfieldCarrier p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]

theorem powBoundAux_483 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

/-- 以 4 * transvectionAux_3 κ a / N 为上界。 -/
theorem oneLeCard {κ : ℝ} (h : BaseSubmodZModRuleData ζ ξ) (haddAux : SubmodZModCond_11 ξ) (hsmulA : SubmodZModCond_12 ξ)
    (hsub : SubmodZModCond_17 ξ)
    (transvectionAux_6 : SubmodZModCond_13 ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0),
        MatrixSubmodCond_15 ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), SubfieldSubMembershipCond ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    {u : σ → WittVectorSubfieldCarrier p}
    (hE : LocU (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * transvectionAux_3 κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.indepFunGt (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → WittVectorSubfieldCarrier p := fun r => (((hu r.1).unit⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) with finitePlaceLog_9
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : IsFrame (Matrix.diagonal (Sum.elim u g)) :=
    matrixDiagonal fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : IsFrame (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittVectorSubfieldCarrier p)) :=
      isUnitWittVector (by simp)
  have hElim3 : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_52 a i) =
      ξ (Sum.elim E V) 1 (elimAux_52 a i) := by
    intro i
    have hk := matrixGtProd_2 (b := elimAux_52 a i) h (hR _) Finset.univ
      (fun β => transvectionAux_2 (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => matrixDiagonal_3 h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [elimAux_52]) _)
    refine (submatrixMatrixEq hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (isUnitWittVector hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [elimAux_52, hi]
    · rintro (β | β) <;> refine matrixEq_459 ?_ <;>
        simp [transvectionAux_2, Finset.prod_ite_eq, finitePlaceLog_9, Function.Embedding.sumMap]
  have hallAux : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (∑ i ∈ s, elimAux_52 a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, elimAux_52 a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (valueEqZero_436 hsmulA _ _ hV hUf).trans (valueEqZero_436 hsmulA _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (haddAux _ _ _ _ hV hUf).trans ((congrArg₂ (APF.RMA.box · ·) (hElim3 i) ih).trans
          (haddAux _ _ _ _ hV h1f).symm)
  have spanUniv_33 : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, elimAux_52 a i =
      frameAux_41 a + elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [elimAux_52, frameAux_41, elimAux_87, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [elimAux_52, frameAux_41, elimAux_87, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (frameAux_41 a + elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (frameAux_41 a + elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← spanUniv_33]
    exact (hsmulA _ _ _ _ hV hUf).trans ((congrArg _ (hallAux Finset.univ)).trans
        (hsmulA _ _ _ _ hV h1f).symm)
  have prodMulDistribHprod : (APF.RMA.box (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frameAux_41 a))
        (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) =
      (APF.RMA.box (ξ (Sum.elim E V) 1 (frameAux_41 a)) (ξ (Sum.elim E V) 1
          (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) :=
    (haddAux _ _ _ _ hV hUf).symm.trans (heq.trans (haddAux _ _ _ _ hV h1f))
  have hX := elimEqMatrix_2 h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittVectorSubfieldCarrier p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : WittVectorSubfieldCarrier p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (frameAux_41 a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (frameAux_41 a)) h1).trans
      ((elimEqMatrix_2 h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittVectorSubfieldCarrier p), IsFrame w →
      radius (ξ (Sum.elim E V) w (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 =
              1 / N * transvectionAux_3 κ a := by
    intro w hw
    rw [← ZeroSpace.matEqPow]
    refine (transvectionAux_6 _ _ _ _ hV hw).trans ((elimAux_88 κ a N _).trans ?_)
    have hLogBound : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
              (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        radius (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (APF.RMA.box (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frameAux_41 a))
      (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) _).trans ?_
    rw [dist4, prodMulDistribHprod, dist_comm, dist4]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          radius (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
        (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          radius (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) :=
                  powBoundAux_483 _ _
    _ = 4 * transvectionAux_3 κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring

end Points

end SubmodZModCond_5

open SubmodZModCond_5 in
/-- 由双向不等式得到条件 SubmodZModCond_5。 -/
theorem keyAux : SubmodZModCond_5 := by
  intro hNlt hASImpl hSub fderivAux_19 lamAux_84 hTU hTS p _ _ W n ζ ξ κ hn hp2 hex hdescAux hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, hVarArithEq⟩ := hASImpl hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT
  have key := fun (N : ℕ) (hN : 0 < N) =>
      oneLeCard hdescAux hAdd hVarArithEq (hSub hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT)
    (fderivAux_19 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT) 
    (fun b M hM Z w hZImpl hw => lamAux_84 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT M b hM.1 hM.2 Z w hZImpl hw)
    (fun b x y c t hxy hl E' hEImpl => hTS hNlt lamAux_84 hTU p W n ζ ξ κ hn hp2 hex hdescAux hT E' b x y c t
        hxy hEImpl hl)
    E a hE (fun β => isUnitAux_21 (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * transvectionAux_3 κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have hd2Impl : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ hd2Impl] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith

end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

/- P.M04258 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace SubmodZModCond_9

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section hts4
variable [Fact p.Prime]

def matrixAux_247 (α γ : σ) (y : WittVectorSubfieldCarrier p) : Matrix σ σ (WittVectorSubfieldCarrier p) := 1 + Matrix.single α γ y

theorem matrixEq_485 [Fintype σ] {α γ : σ} (hNeA : α ≠ γ) (x y : WittVectorSubfieldCarrier p) : matrixAux_247 α γ x * matrixAux_247 α γ y =
    matrixAux_247 α γ (x + y) := by
  simp only [matrixAux_247, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hNeA.symm, add_zero,
    Matrix.single_add]
  abel

theorem isUnitMatrix_4 [Fintype σ] {α γ : σ} (hNeA : α ≠ γ) (y : WittVectorSubfieldCarrier p) : IsUnit (matrixAux_247 α γ y) :=
  IsUnit.of_mul_eq_one (matrixAux_247 α γ (-y)) (by
      rw [matrixEq_485 hNeA, add_neg_cancel, matrixAux_247, Matrix.single_zero, add_zero])

theorem wittVectorConstantCoeff_3 [Fintype σ] {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (h : IsUnit w) : IsFrame w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold IsFrame
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem updateRowEqMatrix {α γ : σ} (hNeA : α ≠ γ) (y : WittVectorSubfieldCarrier p) :
    (1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α
        (Pi.single α (1 : WittVectorSubfieldCarrier p) + y • (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p)) =
      matrixAux_247 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [matrixAux_247, Matrix.updateRow_apply, hNeA.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [matrixAux_247, Matrix.updateRow_apply, hc, Matrix.one_apply_ne hNeA]
      · simp [matrixAux_247, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [matrixAux_247, Matrix.updateRow_apply, hr, Ne.symm hr]

def matrixAux_444 (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem matrixEq_436 (α γ : σ) (c : ℤ) :
    (matrixAux_444 α γ c).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixAux_247 α γ (c : WittVectorSubfieldCarrier p) := by
  refine Matrix.ext fun r c => ?_
  simp only [matrixAux_444, matrixAux_247, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem matrixEqUpdate_2 [Fintype σ] {n : ℕ} (E : σ → MSS → ZMod (p ^ n)) {α γ : σ} (hNeA : α ≠ γ)
    (c : ℕ) :
    (fun β ω => ∑ δ, ((matrixAux_444 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [matrixAux_444, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul,
        Finset.sum_add_distrib]
  · simp [matrixAux_444, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem subMembershipBound_4 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : subMemL b l' ≤ subMemL b l := by
  unfold subMemL
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def matrixAux_274 (γ : σ) (s : WittVectorSubfieldCarrier p) (w : Matrix σ σ (WittVectorSubfieldCarrier p)) : Matrix σ σ (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem isUnitMatrix_3 [Fintype σ] (γ : σ) {s : WittVectorSubfieldCarrier p} (hs : IsUnit s) {w : Matrix σ σ (WittVectorSubfieldCarrier p)}
    (hw : IsUnit w) :
    IsUnit (matrixAux_274 γ s w) := by
  have e : matrixAux_274 γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [matrixAux_274, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

/-- 分情况证明维特向量的等式。 -/
theorem matrixEq_421 {α γ : σ} (hNeA : α ≠ γ) (t : (ResGeo.PFC p)ˣ) (z : WittVectorSubfieldCarrier p) :
    matrixAux_90 γ t (matrixAux_274 γ (WittVector.teichmuller p
        ((t⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p)) (matrixAux_247 α γ z)) =
      matrixAux_247 α γ (z * WittVector.teichmuller p (t : ResGeo.PFC p)) := by
  have ht : WittVector.teichmuller p (t : ResGeo.PFC p) * WittVector.teichmuller p
      ((t⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.of_apply, Matrix.add_apply,
          Matrix.single_apply, ite_true, hNeA,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases hEvalEqZero_3 : r = α
      · subst hEvalEqZero_3; simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hr, mul_comm]
      · simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hr, Ne.symm hEvalEqZero_3,
            Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hc, Ne.symm hc,
          Matrix.one_apply_ne (Ne.symm hc)]
    · simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem matrixEq_513 (γ : σ) (t : (ResGeo.PFC p)ˣ) :
    matrixAux_90 γ t (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) =
        matrixAux_274 γ (WittVector.teichmuller p (t : ResGeo.PFC p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [matrixAux_90, matrixAux_274]
    · simp [matrixAux_90, matrixAux_274, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [matrixAux_90, matrixAux_274, hc]
    · simp [matrixAux_90, matrixAux_274, hc, Matrix.one_apply_ne hr]

end hts4

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}

theorem matrixEq_457 (hU : SubmodZModCond_10 ξ) (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ)
    {s : WittVectorSubfieldCarrier p}
    (hs : IsUnit s) {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (hE : LocU fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (matrixAux_274 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (wittVectorConstantCoeff_3 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

/-- 用归纳法证明左端表达式等于 ζ E a。 -/
theorem zModEq_109 (lim : PrimeSubfieldCond_2) (hξ : BaseSubmodZModRuleData ζ ξ) (hU : SubmodZModCond_10 ξ) (a : σ × Fin n → ℝ≥0)
    {α γ : σ}
    (hNeA : α ≠ γ) (i : ℕ) (hlev : ∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m)
    (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → MSS → ZMod (p ^ n)) (χ : WittVectorSubfieldCarrier p), (LocU fun ω β => E β ω) →
      ξ E (matrixAux_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + j) * χ)) a = ζ E a := by
  -- 对 k 作归纳，分别处理初始情形与归纳步骤。
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (wittVectorConstantCoeff_3 (isUnitMatrix_4 hNeA _)) ?_, hξ.base E a hE]
    intro r c
    have e : matrixAux_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) r c =
        Matrix.single α γ ((p : WittVectorSubfieldCarrier p) ^ (i + j) * χ) r c := by
      simp [matrixAux_247]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := succWittVector p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : WittVectorSubfieldCarrier p) ^ (i + j) * χ = (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (ResGeo.PFC p)ˣ := Units.mk0 (t 0) h0
    set s : WittVectorSubfieldCarrier p := WittVector.teichmuller p ((u⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p)
    have htsAux : WittVector.teichmuller p (u : ResGeo.PFC p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact htsAux)
    set z : WittVectorSubfieldCarrier p := (p : WittVectorSubfieldCarrier p) ^ (i + j) + (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : ResGeo.PFC p) = (p : WittVectorSubfieldCarrier p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := htsAux
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * χ') * hts'
    have hF := matrixEqUpdate_2 (p := p) E hNeA (i + j)
    have hEImpl : LocU fun ω β => ∑ δ, ((matrixAux_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E
        δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((matrixAux_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω :=
              fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert CombToNNRealThry.updateGt hE hNeA isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have hInsert : ∀ m, subMemL (fun l => a (α, l)) (m + (i + j)) ≤ subMemL (fun l => a (γ, l)) m := fun m =>
      (subMembershipBound_4 _ (by omega)).trans (hlev m)
    have hmid : ξ E (matrixAux_247 α γ z) a = ζ E a := by
      have e : matrixAux_247 α γ z = matrixAux_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s)) *
          (matrixAux_444 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) := by
        have hz' : (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s) +
            (((p : ℤ) ^ (i + j) : ℤ) : WittVectorSubfieldCarrier p) = z := by
          simp only [z]; push_cast; ring
        rw [matrixEq_436, matrixEq_485 hNeA, hz']
      rw [e, ← hξ.pull E _ _ a hE hEImpl (wittVectorConstantCoeff_3 (isUnitMatrix_4 hNeA _)),
        ih (j + 1) (by omega) _ (χ' * s) hEImpl, hF, hξ.mvPDvdEval E a α γ (i + j) 1 hNeA hE hInsert]
    obtain ⟨N, -, hN⟩ := hξ.smLeSum E γ hE
    have hA := hN (matrixAux_274 γ s (matrixAux_247 α γ z)) a u
        (wittVectorConstantCoeff_3 (isUnitMatrix_3 γ hs (isUnitMatrix_4 hNeA z)))
    beta_reduce at hA
    rw [matrixEq_421 hNeA, hz, matrixEq_457 hU E a γ hs hE (isUnitMatrix_4 hNeA z),
        hmid] at hA
    have hB := hN (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) a u (wittVectorConstantCoeff_3 isUnit_one)
    beta_reduce at hB
    rw [matrixEq_513, matrixEq_457 hU E a γ (IsUnit.of_mul_eq_one _ htsAux) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end SubmodZModCond_9

open SubmodZModCond_9 in
/-- 借助整数运算证明条件 SubmodZModCond_9。 -/
theorem limAux : SubmodZModCond_9 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ hNeA hE hlev
  rw [updateRowEqMatrix hNeA]
  simpa using zModEq_109 lim hξ hU a hNeA i hlev n 0 (by omega) E χ hE

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace SubmodZModCond_22

variable {p : ℕ} [Fact p.Prime]

theorem distEq_101 {L : Type*} [CRL L] (e : APF.PPM.sg17 L) (x y : L2F L) :
    dist (e • x) (e • y) = dist x y :=
  L2F.dist50 _ _ _ (APF.PPM.sg17.mat9 e x y)

def matrixAux_420 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) :
    Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d *
      (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem matrixEqInr_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((matrixAux_420 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [matrixAux_420, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem inrGt_11 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    [NeZero q]
    {Y : A ⊕ B → MSS → ZMod q} (hY : LocU fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    LocU fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (ResGeo.cardEqSubtype f hf)

theorem zModToFunGt_5 {q : ℕ} [NeZero q] {E : MSS → ZMod q} (hE : LocU E) : LocU fun ω (_ : Unit) =>
    E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (ResGeo.cardEqSubtype f hf)

theorem matrixGt_28 {C : Type} (w : Matrix Unit C (WittVectorSubfieldCarrier p)) (x : C) (h : (w () x).coeff 0 ≠ 0) :
    IsFrame w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem inrEq_30 {W : ResGeo.ResGG p} [NeZero p] {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmodZModCarrier W n} {κ : ℝ}
    (rule : BaseSubmodZModBotData ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → MSS → ZMod (p ^ n)} (hY : LocU fun ω α => Y α ω) (b : B) (l : A) (d : ℤ)
    (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((matrixAux_420 b l d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := zModToFunGt_5 (inrGt_11 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((matrixAux_420 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => matrixEqInr_3 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (matrixAux_420 b l d) (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) a hY
    (by simpa only [matrixEqInr_3] using hU)
    (matrixGt_28 _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem subLeLog_6 {q : ℕ} {U X X' : MSS → ZMod q} (hX : ResGeo.Loc X) (hX' : ResGeo.Loc X')
    (d : ℤ) :
    ResGeo.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ ResGeo.H fun ω =>
        X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact ResGeo.logBdLe ((hX.evalEqZero hX').rootConjecture fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem singleLeMul_2 {W : ResGeo.ResGG p} [NeZero p] {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmodZModCarrier W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : BaseSubmodZModBotData ζ ξ κ) (hz : SmOnePt ζ κ κ₁ l) {A B : Type} [Fintype A]
        [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → MSS → ZMod (p ^ n)} {V : B → MSS → ZMod (p ^ n)}
    (hY : LocU fun ω α => Sum.elim Z V α ω) (hY' : LocU fun ω α => Sum.elim Z' V α ω) (b : B)
    (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((matrixAux_420 b k d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((matrixAux_420 b k d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(ResGeo.H fun ω => Z k ω - Z' k ω) := by
  rw [inrEq_30 rule hY, inrEq_30 rule hY']
  refine (hz.mod _ _ _ (inrGt_11 hY b k d) (inrGt_11 hY' b k d)).trans ?_
  have hZImpl : ResGeo.Loc fun ω => Z k ω := hY.1.rootConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : ResGeo.Loc fun ω => Z' k ω := hY'.1.rootConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hH := subLeLog_6 (U := V b) hZImpl hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem matrixSubfield_2 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    matrixAux_184 b k c (0 : ResGeo.PFC p) = (matrixAux_420 b k 0).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) := by
  ext u x
  rcases x with x | x <;> simp [matrixAux_184, matrixAux_420, Pi.single_apply]

theorem inrMatrix {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (ResGeo.PFC p)ˣ) :
    matrixAux_90 (Sum.inr b) t (matrixAux_184 b k c (t : ResGeo.PFC p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : ResGeo.PFC p) * (matrixAux_420 b k ((p : ℤ) ^ c)).map
          (Int.cast : ℤ → WittVectorSubfieldCarrier p) u x := by
  ext u x
  rcases x with x | x <;> simp [matrixAux_184, matrixAux_420, matrixAux_90, Pi.single_apply] <;> split_ifs <;>
      simp [mul_comm]

end SubmodZModCond_22

open SubmodZModCond_22 SubfieldMatrixCond in
/-- 分情况证明条件 SubmodZModCond_22。 -/
theorem ruleHY : SubmodZModCond_22 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' hdescAux b k c t j
  -- 按条件 ht 是否成立分支。
  by_cases ht : t = 0
  · subst ht
    rw [matrixSubfield_2]
    exact singleLeMul_2 rule hz hY hY' b k 0 j
  set submodAux_36 : (ResGeo.PFC p)ˣ := Units.mk0 t ht
  set r := (matrixAux_420 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := hdescAux b
  have coreAux_95 : IsFrame (matrixAux_184 b k c t) := matrixGt_28 _ (Sum.inr b) (by simp [matrixAux_184])
  have mulLeAdd : IsFrame r := matrixGt_28 _ (Sum.inr b) (by simp [r, matrixAux_420])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) :=
      fun _ => submodAux_36.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → MSS → ZMod (p ^ n)}, (LocU fun ω α => Y α ω) →
      ξ Y (matrixAux_90 (Sum.inr b) submodAux_36 (matrixAux_184 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (submodAux_36 : ResGeo.PFC p) from rfl, inrMatrix]
    exact rule.unit _ _ _ _ hY mulLeAdd hu
  set T := fun D => APF.PPM.sgSub (N.tor p D (adjoinRoot D submodAux_36))
  have tendstoGtEval : ∀ {Y : A ⊕ B → MSS → ZMod (p ^ n)}, (LocU fun ω α => Y α ω) →
      MatrixSubfieldCond ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, SuccH (T D • ξ Y (matrixAux_184 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (matrixAux_184 b k c t) a submodAux_36 coreAux_95
  obtain ⟨c₁, h₁⟩ := tendstoGtEval hY hN
  obtain ⟨c₂, h₂⟩ := tendstoGtEval hY' hN'
  have hDistEq_18 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → SuccH y y' e → dist y y' ≤ e :=
    fun y y' e he h => (hNlt p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hPowBd73, hPowBd75, hValueNonnegEq, hComputable_16⟩ := (h₁.and
      (h₂.and ((powBoundAux_241 (p := p) c₁ (half_pos hε)).and
    (powBoundAux_241 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := hDistEq_18 _ _ _ (half_pos hε).le (hPowBd73.mono hValueNonnegEq)
  have d₂ := hDistEq_18 _ _ _ (half_pos hε).le (hPowBd75.mono hComputable_16)
  have bound := singleLeMul_2 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← distEq_101 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (matrixAux_184 b k c t) a) (ξ (Sum.elim Z V) r a)
      (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (matrixAux_184 b k c t) a)]

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end
end

/- P.M71807 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ModuleRealization
open APF.ResGeo (PFC)

namespace ArithAllDegreesFormCond_55

section Witt
variable {p : ℕ} [Fact p.Prime]

theorem coeffEq_199 {x y : WittVectorSubfieldCarrier p} {n : ℕ} (hn : 0 < n) (h : (p : WittVectorSubfieldCarrier p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul,
      sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e

theorem coeffCoeffEq_2 {A σ : Type} {w w' : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ α l, (p : WittVectorSubfieldCarrier p) ^ n ∣ w α l - w' α l) : IsFrame w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeffEq_199 hn (h α l)
  unfold IsFrame
  rw [← e]
  exact hw

theorem matrixAux_641 {A : Type} {r : A → WittVectorSubfieldCarrier p} (a : A) (ha : r a = 1) :
    IsFrame (matrixAux_289 r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [matrixAux_289, ha] at this

/-- 构造满足维特向量条件的 L。 -/
theorem sumEq_433 (hcongAux_3 : PrimeSubfieldCond_4) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (r : A → WittVectorSubfieldCarrier p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → PFC p),
      (∀ a, (p : WittVectorSubfieldCarrier p) ^ n ∣ r a - singleWittVector k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a,
          f a := by
  choose T hT using fun a => hcongAux_3 p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : singleWittVector (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ))
        (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [singleWittVector, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : WittVectorSubfieldCarrier p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A →
            WittVectorSubfieldCarrier p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]

end Witt

section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]

theorem distBound_28 {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (ResGeo.boxSum s u) (ResGeo.boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold ResGeo.boxSum
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBd _ _ _ _).trans (add_le_add le_rfl ih)

theorem distLeD {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (ResGeo.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (ResGeo.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (distBound_28 _ _ _).trans ?_
  simp only [RMA.distE]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp

end Cone

theorem dBound_8 {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤
        B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmodZModCarrier W n}

theorem elimEqMatrix_4 (hT : BaseSubmodZModRuleData ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (Z : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)) (hZV : LocU fun ω α => Sum.elim Z V α ω)
    (g : B → WittVectorSubfieldCarrier p) (hg : IsFrame (matrixAux_289 g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (matrixAux_289 (Sum.elim 0 g)) a = ξ V (matrixAux_289 g) a := by
  have hV : LocU fun ω b => V b ω := hZV.reindexA (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have eVA : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have vAddRingChar : matrixAux_289 g * M.map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixAux_289 (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, matrixAux_289, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (matrixAux_289 g) a hZV (by simp only [eVA]; exact hV) hg
  simp only [eVA, vAddRingChar] at h
  exact h.symm

omit [NeZero p] in
theorem matrixEq_599 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : PFC p) :
    matrixAux_289 (Sum.elim (Pi.single k ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t))
        (Pi.single b 1)) =
      matrixAux_184 b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [matrixAux_289, matrixAux_184, Pi.single_apply]

/-- 以 ∑ q, D q 为上界。 -/
theorem distLeSum_12 (hT : BaseSubmodZModRuleData ζ ξ) {A : Type} [Fintype A] [DecidableEq A]
    (Z Z' : A → MSS → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → MSS → ZMod (p ^ n)) (hZV : LocU fun ω α => Sum.elim Z V α ω)
    (hElimGt_2 : LocU fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ)
    (t : Fin L → PFC p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (matrixAux_184 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (matrixAux_184 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (elimMatrix_3 ξ Z V k c t j i) (elimMatrix_3 ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := matrixAux_641
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : WittVectorSubfieldCarrier p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold elimMatrix_3
  beta_reduce
  rw [elimEqMatrix_4 hT Z V hZV _ hg, elimEqMatrix_4 hT Z' V hElimGt_2 _ hg]
  refine (distBd _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (distBound_28 _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [matrixEq_599]
  exact hD q

end Rule

end ArithAllDegreesFormCond_55

/-- 逐点验证条件 ArithAllDegreesFormCond_55。 -/
theorem hZBetaReduce : ArithAllDegreesFormCond_55 := by
  intro hlim hcongAux_3 spanUniv_33 coreAux_95 p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j hZImpl hZ' hvAux
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, zeroLeCardDistinct, hsum⟩ := ArithAllDegreesFormCond_55.sumEq_433 hcongAux_3 n (v ())
  have hcong : ∀ α q, (p : WittVectorSubfieldCarrier p) ^ n ∣ v α q - matrixAux_289 (singleWittVector k c t) α q := fun _ q => zeroLeCardDistinct q
  have hv' : IsFrame (matrixAux_289 (singleWittVector k c t)) := ArithAllDegreesFormCond_55.coeffCoeffEq_2 hvAux hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [matrixAux_289, singleWittVector]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ hZImpl hvAux hcong, hT.congr Z' v _ _ hZ' hvAux hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(ResGeo.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(ResGeo.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine ArithAllDegreesFormCond_55.dBound_8 (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, hZV, hElimGt_2, hdescAux⟩ := hT.indepFunGt (B := Fin (N + 1) × Fin L) Z Z' hZImpl hZ'
  have h1 := spanUniv_33 p W n ζ ξ κ hfr Z N L V k c t j hZV hv'
  have h2 := spanUniv_33 p W n ζ ξ κ hfr Z' N L V k c t j hElimGt_2 hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := ArithAllDegreesFormCond_55.distLeD (elimMatrix_3 ξ Z V k c t j)
      (elimMatrix_3 ξ Z' V k c t j) fun i =>
    ArithAllDegreesFormCond_55.distLeSum_12 hT Z Z' V hZV hElimGt_2 hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(ResGeo.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        coreAux_95 hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V hZV hElimGt_2 hdescAux (i, q) (k q)
            (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid)
      (le_of_eq (dist_comm _ _)))

end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

/- P.M85496 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace PrimeNeZeroCond_41

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}

def lastAux_3 {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j then c q.1 else 0

theorem smulApplySmulEqMulEq_5 {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : lastAux_3 j (t • c) =
    t • lastAux_3 j c := by
  funext q
  simp only [lastAux_3, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sumEq_295 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (lastAux_3 j c x : ℝ) * Ultralimits.cardEqT ρ n κ x y * lastAux_3 j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [lastAux_3, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [Ultralimits.cardEqT, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [lastAux_3, h]) (by simp)]
  simp [lastAux_3, Ultralimits.cardEqT]
  ring

omit [Fact p.Prime] in
theorem zModToFunGt_6 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n))
    (hU : LocU fun ω α => Sum.elim Z V α ω) : LocU fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (ResGeo.cardEqSubtype f fun g => ⟨Sum.elim g 0, rfl⟩)

omit [NeZero p] in
/-- 分情况证明 IsFrame (w.updateRow α (w α + s • w γ))。 -/
theorem updateRowAux {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    {α γ : σ}
    (hαγ : α ≠ γ) (s : WittVectorSubfieldCarrier p) (hw : IsFrame w) : IsFrame (w.updateRow α (w α + s • w γ)) := by
  rw [IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 =
      (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

variable {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}

theorem matrixEqEqOne_2 (hξ : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hU : LocU fun ω α => Z α ω)
    (hw : IsFrame w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw

theorem spanEqSum_7 (hξ : BaseSubmodZModBotData ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hU : LocU fun ω α => Z α ω)
    (hw : IsFrame w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    ResGeo.boxSum s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (APF.RMA.box · ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (matrixEqEqOne_2 hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons,
                       hξ.add Z w _ _ hU hw]
  rw [ResGeo.boxSum, key, Finset.sum_map_toList]

theorem singleEqMatrix_4 (hξ : BaseSubmodZModBotData ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [DecidableEq ρ]
    (Z : A → MSS → ZMod (p ^ n)) (M : Matrix ρ A (WittVectorSubfieldCarrier p)) (hU : LocU fun ω α => Z α ω)
    (hM : IsFrame M) (j : Fin n)
    (r : ρ) {v : A → WittVectorSubfieldCarrier p} (hvAux : M r = v) :
    ξ Z M (lastAux_3 j (Pi.single r 1)) = ξ Z (matrixAux_289 v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst hvAux
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show lastAux_3 j (Pi.single r 1) (r, j') =
        (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [lastAux_3, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [lastAux_3, this]

theorem elimEq_67 (hξ : BaseSubmodZModBotData ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (a : σ × Fin n → ℝ≥0) (hU : LocU fun ω α => Sum.elim Z V α ω) (hw : IsFrame w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact zModToFunGt_6 Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]

/-- 用归纳法证明和式的归属条件。 -/
theorem updateRowEq_4 (hξ : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0) (α : σ)
    (χ : σ → WittVectorSubfieldCarrier p)
    (hU : LocU fun ω α => Z α ω) (hw : IsFrame w)
    (hlev : ∀ γ m, subMemL (fun j => a (α, j)) m ≤ subMemL (fun j => a (γ, j)) m) (s : Finset σ)
    (hs : α ∉ s) :
    IsFrame (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have hNeA : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) =
        (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α +
            ((p : WittVectorSubfieldCarrier p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne hNeA.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.mvPDvdEval Z _ a α γ 0 (χ γ) hNeA hU hf fun m => by simpa using hlev γ m).trans he⟩
    simpa using updateRowAux hNeA (χ γ) hf

def elimAux_123 {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → WittVectorSubfieldCarrier p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0

def matEqCard {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ)
    (t : L → PFC p)
    (i : N) (l : L) : A ⊕ N × L → WittVectorSubfieldCarrier p :=
  Sum.elim (Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l)))
      (Pi.single (i, l) 1)

section Frames

variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ)
  (t : Fin (L + 1) → PFC p)

def matrixAux_393 (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1))
    (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r => r.elim (Sum.elim (singleWittVector k c t) 0) fun q =>
    if q.2 = Fin.last L then elimAux_123 q.1 else matEqCard k c t q.1 q.2

def comapEqVal {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) :
    Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)

omit [Fact p.Prime] [NeZero p] in
theorem injectiveAux_115 {N : ℕ} (i : Fin (N + 1)) : Function.Injective (comapEqVal (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [comapEqVal, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [comapEqVal, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [comapEqVal, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all

def matrixAux_517 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r => r.elim (elimAux_123 i) fun l => if l =
      Fin.last L then Sum.elim (singleWittVector k c t) 0 else matEqCard k c t i l

def matrixAux_546 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r => r.elim (elimAux_123 i) (matEqCard k c t i)

def castNonnegCoeffNorm (r : Option (Fin (L + 1))) : WittVectorSubfieldCarrier p :=
  r.elim 1 fun l => if l = Fin.last L then 0 else -1

omit [NeZero p] in
theorem matrixEq_593 {N : ℕ} (i : Fin (N + 1)) : matrixAux_517 k c t i =
    (matrixAux_393 k c t N).submatrix (comapEqVal i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [matrixAux_517, matrixAux_393, comapEqVal]
  · by_cases hl : l = Fin.last L <;> simp [matrixAux_517, matrixAux_393, comapEqVal, hl]

omit [NeZero p] in
/-- 求出 matrixAux_546 k c t i 的等价表达式。 -/
theorem matrixEq_843 {N : ℕ} (i : Fin (N + 1)) : matrixAux_546 k c t i =
    (matrixAux_517 k c t i).updateRow (some (Fin.last L))
    (matrixAux_517 k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)),
          (castNonnegCoeffNorm γ : WittVectorSubfieldCarrier p) • matrixAux_517 k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [castNonnegCoeffNorm])]
  have hNeA : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [matrixAux_546, matrixAux_517, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [matrixAux_546, matrixAux_517, castNonnegCoeffNorm, matEqCard, elimAux_123, singleWittVector, Fintype.sum_option,
            Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [matrixAux_546, matrixAux_517, castNonnegCoeffNorm, matEqCard, elimAux_123, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [hNeA]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [matrixAux_546, matrixAux_517, hl, Matrix.updateRow_apply]

omit [NeZero p] in
/-- 用归纳法证明 IsFrame (matrixAux_393 k c t N)。 -/
theorem matrixAux_352 (N : ℕ) (hw : IsFrame (matrixAux_289 (singleWittVector k c t))) :
    IsFrame (matrixAux_393 k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold IsFrame
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ x, ∑ r, g r * (matrixAux_393 k c t N r x).coeff 0 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have hsetAux : ∀ i, g (some (i, Fin.last L)) = 0 := fun i => by
    have := ev (Sum.inr (i, Fin.last L))
    rw [Fintype.sum_eq_single (some (i, Fin.last L))] at this
    · simpa [matrixAux_393, elimAux_123] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [matrixAux_393]
      · by_cases hl : l' = Fin.last L
        · subst hl
          have hi : i' ≠ i := fun h => hr (h ▸ rfl)
          simp [matrixAux_393, elimAux_123, Ne.symm hi]
        · simp [matrixAux_393, matEqCard, hl]
  have coreAux_95 : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [matrixAux_393, matEqCard, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [matrixAux_393]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [hsetAux]
          · simp [matrixAux_393, elimAux_123, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [matrixAux_393, matEqCard, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact hsetAux i
    | cast m => exact coreAux_95 i m
  have hnone : g none = 0 := by
    by_contra h
    refine hw0 (funext fun a => ?_)
    have := ev (Sum.inl a)
    simpa [Fintype.sum_option, hsome, matrixAux_393, matrixAux_289, h] using this
  rintro (_ | q)
  · exact hnone
  · exact hsome q

def elimAux_118 (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0

def elimAux_105 (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹

omit [Fact p.Prime] [NeZero p] in
theorem sumGeElim (N : ℕ) (j : Fin n) :
    ∑ i, lastAux_3 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimAux_118 (L := L) N i) = lastAux_3 j (elimAux_105 N) := by
  funext ⟨r, j'⟩
  simp only [lastAux_3, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, elimAux_118, elimAux_105]
    · simp [h, elimAux_118, elimAux_105]
  · simp [h]

variable {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}

/-- 求出 elimMatrix_3 ξ Z V k c t j i 的等价表达式。 -/
theorem elimMatrixEqElim (hξ : BaseSubmodZModBotData ζ ξ κ) [Fintype A] (Z : A → MSS → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → MSS → ZMod (p ^ n)) (j : Fin n)
    (hU : LocU fun ω α => Sum.elim Z V α ω)
    (hw : IsFrame (matrixAux_289 (singleWittVector k c t))) (i : Fin (N + 1)) :
    elimMatrix_3 ξ Z V k c t j i = ξ (Sum.elim Z V) (matrixAux_393 k c t N) (lastAux_3 j (elimAux_118 N i)) := by
  have hB := matrixAux_352 k c t N hw
  have hF : IsFrame (matrixAux_517 k c t i) := by
    rw [matrixEq_593]
    exact hB.comp _ (injectiveAux_115 i)
  obtain ⟨hG, logSc⟩ := updateRowEq_4 hξ (Sum.elim Z V) (matrixAux_517 k c t i) (lastAux_3 j 1)
      (some (Fin.last L)) castNonnegCoeffNorm
    hU hF (fun _ _ => by simp [lastAux_3]) (Finset.univ.erase (some (Fin.last L)))
        (Finset.notMem_erase _ _)
  rw [← matrixEq_843] at hG logSc
  have mulLeAdd : (fun l => ξ (Sum.elim Z V) (matrixAux_289 (matEqCard k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (matrixAux_546 k c t i) (lastAux_3 j (Pi.single (some l) 1)) :=
    funext fun l => (singleEqMatrix_4 hξ _ _ hU hG j (some l) (v := matEqCard k c t i l) rfl).symm
  change (APF.RMA.box (ξ (Sum.elim Z V) (matrixAux_289 (elimAux_123 i)) (Pi.single ((), j) 1))
    (ResGeo.boxSum Finset.univ (fun l =>
        ξ (Sum.elim Z V) (matrixAux_289 (matEqCard k c t i l)) (Pi.single ((), j) 1)))) = _
  rw [mulLeAdd, ← singleEqMatrix_4 hξ _ _ hU hG j none (v := elimAux_123 i) rfl, spanEqSum_7 hξ _ _ hU hG,
      ← hξ.add _ _ _ _ hU hG]
  have hsum : lastAux_3 j (Pi.single none 1) + ∑ l, lastAux_3 j (Pi.single (some l) 1) =
      lastAux_3 j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [lastAux_3, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, logSc, hξ.sub _ (matrixAux_393 k c t N) ⟨comapEqVal i, injectiveAux_115 i⟩ _ hU hB ?_]
  · congr 1
    · exact matrixEq_593 k c t i
    funext ⟨r, j'⟩
    show lastAux_3 j 1 (r, j') = lastAux_3 j (elimAux_118 N i) (comapEqVal i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [lastAux_3, elimAux_118, comapEqVal, h]
      · by_cases hl : l = Fin.last L <;> simp [lastAux_3, elimAux_118, comapEqVal, h, hl]
    · simp [lastAux_3, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [comapEqVal]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [comapEqVal, hl]⟩ hr
        · exact absurd ⟨some l, by simp [comapEqVal, hl]⟩ hr
      · simp [lastAux_3, elimAux_118, hi]

end Frames

end PrimeNeZeroCond_41

open PrimeNeZeroCond_41 in
/-- 逐点验证条件 PrimeNeZeroCond_41。 -/
theorem absurdMatrix : PrimeNeZeroCond_41 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [matrixAux_289, singleWittVector]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := matrixAux_352 k c t N hw
  have hfunAux : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimMatrix_3 ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (matrixAux_393 k c t N) (lastAux_3 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimAux_118 N i)) :=
    funext fun i => by rw [elimMatrixEqElim k c t hξ Z V j hU hw i, smulApplySmulEqMulEq_5, hξ.smul _ _ _ _ hU hB]
  rw [hfunAux, spanEqSum_7 hξ _ _ hU hB, sumGeElim,
    (elimEq_67 hξ Z V _ _ hU hw).trans (singleEqMatrix_4 hξ _ _ hU hB j none
        (v := Sum.elim (singleWittVector k c t) 0) rfl).symm,
    intIoi, ← matEqPow, ← matEqPow, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
        hξ.gram _ _ _ _ hU hB,
    sumEq_295, sumEq_295, sumEq_295]
  apply le_of_eq
  simp [Fintype.sum_option, elimAux_105, Pi.single_apply]
  field_simp
  ring

end Arithmetic.AllDegreesForm.ModuleRealization
end
end

/- P.M63128 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def arithmeticAllDegreesForm_8 {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def SubmodZModCond_23 : Prop := PrimeSubfieldCond_2 → ModuleRealization.ArithAllDegreesFormCond_9 →
  PrimeNeZeroCond_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_8 ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (ResGeo.PFC p)), α ≠ γ → LocU (fun ω α => Z α ω) →
      ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z (1 : Matrix A A (WittVectorSubfieldCarrier p)) α γ (arithmeticAllDegreesForm_8 α γ j) F c

def SubmodZModCond_24 : Prop := PrimeSubfieldCond_2 →
  PrimeNeZeroCond_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (ResGeo.PFC p)), α ≠ γ → LocU (fun ω α => Z α ω) →
      ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z (1 : Matrix A A (WittVectorSubfieldCarrier p)) α γ (arithmeticAllDegreesForm_8 α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (j : Fin n) (F : Finset (ResGeo.PFC p)), α ≠ γ →
      LocU (fun ω α => Z α ω) → IsFrame w → ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z w α γ (arithmeticAllDegreesForm_8 α γ j) F c

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end
