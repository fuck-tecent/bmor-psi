import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules4
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms5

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

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 在维特向量和模素数幂的模上实现剩余几何，核对纤维与作用的相容性。 从素数处子模的相对秩定义局部次数，比较直和与矩阵像的贡献。 -/

/- P.M82805 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.CastNonnegBigOperatorsTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory

theorem arithmeticCond_56 : ArithCond_112 := by
  intro _hV isAffineOpen_4 fibreAux_2 hF
  obtain ⟨-, -, -, -, onePtD, -, hunitAux_4, -, corollariesAux_535⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
      hD hs htsAux
  obtain ⟨hk0Aux, zeroLeCardDistinct⟩ := hk
  have ht0Aux : (0 : ℝ) ≤ t := by
    have h1 := hB.hPowBd14.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact HtsPminTheory.sEval F S b C J t t a e p m s hN hB ht0Aux le_rfl ha hk0Aux zeroLeCardDistinct hH hρ hD htsAux
    (corollariesAux_535 n S.κ _ _ S.hValueNonneg_3 hI).2
    (onePtD F S s hy hs).2.2.2
    (fun T hT hp => (hunitAux_4 F S s a e p m T hn hαγ hL hy hR hI hk0Aux hp hs hT).1)

end Arithmetic.E.PminBigOperatorsTheory.WinWt.CastNonnegBigOperatorsTheory
end

/- P.M11885 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlH

theorem offDataArith : SubmodCondCond :=
  offData_2 arithmeticElimInr arithmeticAux_83 arithmeticFilter_2
    WinWt.Datum.arithmeticFilter_4
    WinWt.Datum.castAux_25
    WinWt.SubmodSupportMonomCond.arithmeticFilter_8
    WinWt.SubmodSupportMonomCond.offData_3
    WinWt.MassSqrtSqTheory.arithmeticFilter_5
    WinWt.SubmodPrimesCond.arithmeticFilter_7
    WinWt.NumFieldFinrankCond_14.formMonic
    WinWt.SubmodPminCond.completionEqGoodReduction
    WinWt.SubmodLocCond_3.arithmeticFilter_6

theorem arithmeticAux_71 : ArithCond_74 :=
  arithmeticAux_149 arithmeticElimInr arithmeticAux_83 arithmeticFilter_2 offDataArith WinWt.CastNonnegBigOperatorsTheory.arithmeticCond_56

end Arithmetic.E.PminBigOperatorsTheory
end

/- P.M18964 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (ZMod2)
open Arithmetic.G (mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)

namespace DepSubCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

theorem succPowLePowRightLe (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {T : A.M.Sub Unit}
    {U : matrixDep_5 K dep} {ϱ real38 : ℝ} {c c' : ℕ} (h : a.submodAux_47 T U ϱ c) (hLamBd3 : ϱ ≤ real38) (hc : c ≤ c') :
    a.submodAux_47 T U real38 c' :=
  (ops a hN hS T T U U ϱ real38 c c' h).1 hLamBd3 hc

/-- 用归纳法证明乘方的等式。 -/
theorem evalGt_27 (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) (x : sm6 α)
    (hx : x.ForAllA fun i => a.submodAux_47 (f i) (U i) ϱ c) (hc : saMvP2 x * (c + 1) ≤ K.Q ^ 9) :
    a.submodAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (saMvP2 x * ϱ + ((saMvP2 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact succPowLePowRightLe ops hN hS hx (by simp [saMvP2]) (by simp [saMvP2])
  | sup x y ihx ihy =>
    have hw : saMvP2 (sm6.sup x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : saMvP2 (sm6.inf x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

/-- 给出 RLat.rkDist T T' 的上界。 -/
theorem powBoundAux_857 (algMapGt : NumFieldCond_3) (hR : DepCond_3) (box : SubmodCardCond_5) (ops : DepSubCond_2)
    (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 K dep} {ϱ real38 : ℝ}
    {c c' : ℕ} (hT : a.submodAux_47 T U ϱ c) (hT' : a.submodAux_47 T' U real38 c') (hcc : c + c' ≤ K.Q ^ 9) :
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ real38 c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have hfam : K.S.FamA a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.wittVec4 a.hElimGt (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.lamBinEntropy_2.1).trans hN.lamBinEntropy_2.2.1
  have hPowEqBy_176 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h9Aux : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.hLe_4; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.hLe_4; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, hP₁, hP₂⟩ := (algMapGt K.S).cardAux_4 ((algMapGt K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right hPowEqBy_176 hμ
    push_cast at hm ⊢
    linarith [hN.logBd])
  obtain ⟨E, hE⟩ := hfam P hPW
  have hEImpl : ZMod2 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E hEImpl
  have hd₂ := hP₂ E hEImpl
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := RLat.subBd (A.polyE P (T ⊔ T')) (U P E)
  have v₂ := RLat.subBd (A.polyE P (T ⊓ T')) (U P E)
  have r₁ : RLat.val (A.polyE P (T ⊔ T')) = RLat.val (T ⊔ T') := A.finrankBoundPolynomialIdentity P _
  have r₂ : RLat.val (A.polyE P (T ⊓ T')) = RLat.val (T ⊓ T') := A.finrankBoundPolynomialIdentity P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change RLat.val (T ⊔ T') - RLat.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end DepSubCond

set_option maxRecDepth 5000 in
theorem boxOps : DepCondCond_26 := by
  intro algMapGt hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ real38 c c' hT hT' hcc =>
    DepSubCond.powBoundAux_857 algMapGt hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine DepSubCond.succPowLePowRightLe ops hN hS (DepSubCond.evalGt_27 ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ saMvP2 x := by exact_mod_cast oneBd17 x
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M20773 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (ZMod2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)

private theorem sumBound_106 {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (sumBound_106 f h).trans (Nat.le_add_left _ _)

private theorem sumGt_18 {A : SmMask} {n : ℕ} {S : SubRead A n} (hS : MonoAndAllPData S) {α : Type}
    (sz : α → ℕ) (c : ℝ) (r : α → A.PrA → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.EvalGtNcard (sz x * c) (r x)) →
      S.EvalGtNcard ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hS.mono (hS.of_forall (q := fun _ => True) fun _ _ => trivial) (by simp)
      fun _ _ _ x hx => absurd hx (by simp)
  | x :: l, h => by
    refine hS.mono (hS.and (h x (List.mem_cons.2 (Or.inl rfl)))
      (sumGt_18 hS sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

/-- 逐步推得条件 DepLiouville。 -/
theorem varHouse : DepLiouville := by
  intro varArith house depCond_8 boxFrame liouvilleAux_8 liouvilleAux_7 A n ι _ _ K dep τ a hK hS V 𝒲 M ep3 hsum hM hLogEqBy_33
    M' hM' hLogNonneg_7
  have hL := varArith K.S
  have hμ : 0 ≤ K.μ := hK.valueNonneg_10
  have injectiveWord : ∀ x ∈ 𝒲, K.S.EvalGtNcard (saMvP2 x * (4 * K.μ)) fun P =>
      ∀ E, ZMod2 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) →
        RLat.rkDist (A.polyE P (x.eval V.val)) (x.eval fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E) ≤
          saMvP2 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : saMvP2 x ≤ K.Q := (sumBound_106 saMvP2 hx).trans hsum
    have h9Aux : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.powBoundAux_13 (by norm_num)
    have htLeRk : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9Aux; omega
    have hTSubsetIcc := (liouvilleAux_8 a hK hS).1 V.val (fun i => specialisesElim K i.y i.s i.t (i.β * K.sig))
      (5 / (K.Q : ℝ) ^ 4) 3 x
      (sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).2) (ep3 x hx)) htLeRk
    exact hL.mono hTSubsetIcc.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hallAux := sumGt_18 hL saMvP2 (4 * K.μ) _ 𝒲 injectiveWord
  have hunit := hL.unit M (K.Q * K.J) hM hLogEqBy_33
  have hPowerSeriesDistinct := hL.unit M' K.J hM' ((house M' M').2.1.trans hLogNonneg_7)
  obtain ⟨P, hPW, ⟨⟨hMemCons, hPowBound_76⟩, hMemCons_2⟩, realAux_31⟩ :=
    hL.cardAux_4 (hL.and (hL.and (hL.and hallAux hunit) hPowerSeriesDistinct) (hL.ne a.q)) (hK.xLtCard (by
      have h1 : ((𝒲.map saMvP2).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have hJA : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.relLe (i := 1) (j := 20) (by norm_num))
          hK.valuePos_3.le
        rw [pow_one] at this
        exact this.trans hK.powBoundAux_83
      have hJ' : K.J ≤ (K.Q : ℝ) * K.J := le_mul_of_one_le_left hK.valuePos_3.le hK.leTransOnePosLe_2
      have h3 : 1 ≤ K.μ := hK.oneBound_22
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.powLeF (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 5) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.leTransOnePosLe]) hμ
      linarith))
  have hcard := (depCond_8 K dep τ hK hS).card.2.2
  obtain ⟨E, hE⟩ :=
    ((boxFrame K hK).2 a.F a.wittVec4 a.hElimGt hcard).1 (fun α => (a.size α).2) 90 (by norm_num) P hPW
  have hEImpl : ZMod2 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  refine ⟨P, hPW, realAux_31, hPowBound_76, hMemCons_2, E, hEImpl.1, fun x hx => ?_⟩
  have hd := hMemCons x hx E hEImpl
  have hvAux : RLat.val (A.polyE P (x.eval V.val)) = RLat.val (x.eval V.val) := A.finrankBoundPolynomialIdentity P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powBd2 4) (hK.relLe (by norm_num))
  rw [← hvAux]
  refine (RLat.subBd _ _).trans
    (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M04602 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 ZMod2)

/-- 逐点验证矩阵的等价条件。 -/
private theorem matrixIff_25 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (WittVectorSubfieldCarrier p)) (c : σ → WittVectorSubfieldCarrier p) (hc : ∀ α, IsUnit (c α)) :
    IsFrame (Matrix.of fun α l => c α * w α l) ↔ IsFrame w := by
  let v : σ → (ResGeo.PFC p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold IsFrame
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold IsFrame
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem matrixCondIff_2 (w : σ → 𝒜 → A.psIdl) (u : σ → A.psIdl)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCond_2 P (submodEqCard u w) ↔ MatrixCond_2 P w := by
  have h := matrixIff_25 (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [MatrixCond_2, submodEqCard, map_mul] using h

omit [DecidableEq σ] in
private theorem iffMatrixCondZModCond (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (u : σ → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.MatrixCondZModCond P Z (submodEqCard u w) a y e p ↔ S.MatrixCondZModCond P Z w a y e p := by
  have hptAux : MatrixCond_2 P w → ∀ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) Z E p →
      S.mvPEqEval (submodEqCard u w) a P E = S.mvPEqEval w a P E := by
    intro hw E hE
    have h := (S.cont P hP).matNeZero.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [SubRead.mvPEqEval, submodEqCard, map_mul] using h
  rw [SubRead.MatrixCondZModCond, SubRead.MatrixCondZModCond, matrixCondIff_2 P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← hptAux hw E hE]
    exact h E hE
  · rw [hptAux hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem matrixEqCoeff_7 (w : σ → 𝒜 → A.psIdl) (c : A.psIdl) (α γ β : σ) (l : 𝒜) :
    (P.2 (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [matrixAux_31, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
/-- 分情况证明矩阵的等式。 -/
private theorem topBot_4 [Finite σ] (w : σ → 𝒜 → A.psIdl) (c : A.psIdl) {α γ : σ} (hαγ : α ≠ γ)
    (hw : MatrixCond_2 P w) : MatrixCond_2 P (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [MatrixCond_2, IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, matrixEqCoeff_7,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem equivGt_3 (hPK : TypCond_2) (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.MatrixCondZModCond P Z w a y e p) :
    S.MatrixCondZModCond P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem matrixGt_47 (hPK : TypCond_2) (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.psIdl) {α γ : σ} (hαγ : α ≠ γ)
    (hlev : ∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l)
    (h : S.MatrixCondZModCond P Z w a y e p) :
    S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨topBot_4 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).mvPDvdEval _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr hlev]
  exact h E hE

/-- 分情况证明条件 TypCondCond_3。 -/
theorem isUnitCastMul : TypCondCond_3 := by
  intro hPK hAdjoinEqBy_2 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => iffMatrixCondZModCond S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ hMemInsertSelfEq hM boundedDegree_139 h
  have aevalAux_81 : IsUnit ((N : WittVectorSubfieldCarrier P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact boundedDegree_139
  have hN : IsUnit (P.2 (-(N : A.psIdl))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left aevalAux_81).neg
  have hvAux : IsUnit (P.2 (v : A.psIdl)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right aevalAux_81
  have hlev : ∀ l, subMemL (fun j => cardIffValEq (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      subMemL (fun j => cardIffValEq (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (hAdjoinEqBy_2 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hMemInsertSelfEq) h2
    · exact zero_le
    · exact le_rfl
  have h2 := equivGt_3 S P hPK hP Z _ _ y e p α γ h
  have h3 := (iffMatrixCondZModCond S P hP Z _ (Function.update 1 α (-(N : A.psIdl)))
    (cardIffValEq (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := matrixGt_47 S P hPK hP Z _ _ y e p 1 hαγ hlev h3
  have h5 := (iffMatrixCondZModCond S P hP Z _ (Function.update 1 γ (v : A.psIdl))
    (cardIffValEq (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using hvAux
      · simp [hβ]).2 h4
  convert h5 using 2
  have hMaxEqMax'Mem : ((M : ℤ) : A.psIdl) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [matrixAux_31, submodEqCard, Finset.univ_unique, Finset.sum_singleton]
  -- 按条件 hβα 是否成立分支。
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases hNeAux_8 : β = γ
    · subst hNeAux_8
      simp [hαγ, hβα, Equiv.swap_apply_right, hMaxEqMax'Mem]
      ring
    · simp [hβα, hNeAux_8, Ne.symm hβα, Ne.symm hNeAux_8, Equiv.swap_apply_of_ne_of_ne hβα hNeAux_8]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)

namespace TopBotCond_3

variable {𝒜 𝒜' : Type} [Fintype 𝒜']

private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0

private theorem shiftEq_14 (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]

private theorem shiftEqZero_2 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]

private theorem gEqInl (F : 𝒜' → 𝒜 → ℤ) : ValFinty fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [shiftEq_14]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := shiftEq_14 F (u - shift F u) (shift F u)
      rw [sub_add_cancel, shiftEqZero_2, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]

private theorem dependsOnGtShift (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' hvAux
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [hvAux (.inr b) (by simp)]
  | inr b => rfl

private theorem shiftEqZero (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl

/-- 给出 |(shift F v α : ℝ)| 的上界。 -/
private theorem shiftLeAdd {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (hvAux : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have htermA : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using hvAux (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => htermA b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring

private theorem shiftGt_2 [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, natDeg w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    TopBotCond (fun v => v + shift F v) (inlInr_4 w w')
      (matrixAux_31 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (inlInr_4 w w')) := by
  refine ⟨gEqInl F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [natDeg, matrixAux_31, Fintype.sum_sum_type, inlInr_4, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [natDeg, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [natDeg, matrixAux_31, Fintype.sum_sum_type, inlInr_4, shift]

/-- 利用单调性证明 (L.N : ℝ) ≤ Real.exp L.x 等条件。 -/
private theorem cardBound_57 {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, primrecSuccPoly, hIsProbabilityMeasureEqUnfold, hValueNonneg_30, -, -⟩ := hL.arithmeticOrder
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hLogEq_149 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.real18 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hValueNonneg_30])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.real18 - L.x) := by
          gcongr
      _ ≤ L.π := hIsProbabilityMeasureEqUnfold
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _

end TopBotCond_3

open TopBotCond_3 in
/-- 分情况证明条件 TypCondCond_4。 -/
theorem topBot_8 : TypCondCond_4 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z hZImpl
  obtain ⟨isIntegralAux_183, hByEq_110⟩ := cardBound_57 hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans isIntegralAux_183
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ hByEq_110
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : sgEquiv, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, saMvP (submodAux_21 g Z) (eNNRealId φ Z) L.π ∧
      TopBotCond φ (inlInr_4 w w')
        (matrixAux_31 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.psIdl)) (inlInr_4 w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F depAux_134 hContE using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x hZImpl).2 (Set.range Sum.inl) (shift F)
        (dependsOnGtShift F) (shiftEqZero F) (shiftLeAdd F depAux_134 hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, shiftGt_2 w w' top bot _ F hContE⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0

namespace BddDegreeCond_5
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 清除分母后证明 L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule 等条件。 -/
theorem addLtCard (h : L.FieldEqSubmatrixCond) : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.TrdegOverCondition ∧
    16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * log7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) +
        (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧
        L.S.κ * (a + L.x) ≤ L.logA / 2 := by
  have un := TopBotCond_2.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, hLeTransEq_7⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, lamBinEnt, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩,
      ⟨-, dl, TrdegOverCondition, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := x1.trans hLeTransEq_7
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have coeffIffRange : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨coeffIffRange, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ U1Impl (by norm_num))
      (h0.trans hT)) TrdegOverCondition, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ LamAlgebraicNumbersCondition two_ne_zero) (zero_le_one.trans (one 15))]
  · have hMulEq_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have facBd : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
    have real37 : (1 : ℝ) ≤ L.ρ := facBd.trans (Nat.le_ceil _)
    have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
        (Nat.ceil_lt_add_one (by linarith)).le.trans         (by linarith)
    have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have c0 := L.S.bGt.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.ratFuncSubmodule) →
        L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulEq_17 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13))
        ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) R1A]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ))
        ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans R1A) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have hJA : L.J ≤ L.h := by
      rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ U1Impl (show 3 ≤ 30 by norm_num)).trans
          lam).trans
        (le_self_pow₀ lamEqInl two_ne_zero)) (by linarith)
    have err : log7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [log7]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num),
          mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * logFinrank_5 A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left impCastHomEq (by positivity)) 2)
            (by positivity))).trans_eq ?_
      rw [LiftData.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity),
        le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _)
        (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num),
        le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a
        (by positivity)
      (by positivity)).trans_eq (by rw [LiftData.logA]; ring)
end BddDegreeCond_5

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0

/-- 逐步推得条件 TypCondCond_6。 -/
theorem lawClose : TypCondCond_6 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu opTgt close algebraMapPrimrecSucc
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have tendstoGtAtTop : 0 ≤ r := hr ▸ valNN _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.natNeEval2 q).b (t • x) n = t * (A.natNeEval2 q).b x n :=
      fun t x n => by
    rw [← (A.natNeEval2 q).natAbsEqMul t 0, L2F.natAbsEqX]
  have evalBd : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.natNeEval2 q).b x ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - (A.natNeEval2 q).b x' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y))| ≤
          e * (m * r) := fun x x' e he => by
    have := ((A.natNeEval2 q).intgIdL x x').2.2.2.2 _ L2Pt.o
        ((A.natNeEval2 q).intgIdL ((m : ℝ≥0) • y) x).2.1 (A.natNeEval2 q).intEqZero
    rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, sub_zero, sub_zero, (A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3,
        hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((L2F.distBd2 hm _ _).trans he)
        (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤
      (A.natNeEval2 q).b (u i) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) := fun i => by
    have norm : radius (g i • y).negShift = r := by
      rw [← hr, ← (A.natNeEval2 q).dist5, ← (A.natNeEval2 q).dist5, show (A.natNeEval2 q).isUnitIffEval (g i • y) =
          g i • (A.natNeEval2 q).isUnitIffEval y from
        (A.placeEq q (g i) y y L2Pt.o).1, ← dist_smul (g i) ((A.natNeEval2 q).isUnitIffEval y),
            (A.intE3 q (g i) L2Pt.o).2]
    have own := ((A.natNeEval2 q).matEqDist (g i • y) ((m : ℝ≥0) • g i • y)).1
    have exMatFull := (abs_le.1 (E.ValMvP.subLeDist_10 (A.natNeEval2 q) (g i • y) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y))
      ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)))).1
    rw [L2F.eqNeSimpEq, matE2, matEqPow, norm, NNReal.coe_natCast] at own
    rw [norm] at exMatFull
    have low : m * (r ^ 2 - δ * r) ≤ (A.natNeEval2 q).b (g i • y) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (opTgt i) tendstoGtAtTop]
    have := (abs_le.1 (evalBd _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have oneInf := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at oneInf
  have fibre := (abs_le.1 (evalBd _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.natNeEval2 q).b h ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - ∑ i,
      (A.natNeEval2 q).b (u i) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left algebraMapPrimrecSucc (∑ i, c i).coe_nonneg]
  simp only [SmMask.logAux_2, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M87676 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
open NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)

namespace SubmodTopCond_2
theorem oneStrictBound_7 {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem isCoprimeAux_8 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem botEqTop_2 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    submodEqCard (fun α => if ∃ β, bot β = α then t else 1) (matrixAux_31 top bot (fun _ => t * N) w) =
      matrixAux_31 top bot (fun _ => N) (submodEqCard (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [submodEqCard, matrixAux_31, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      ite_eq_left ⟨β, rfl⟩]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 逐步推得 (2 * L.U + 2) * L.μ₁ < L.S.card 等条件。 -/
theorem addLtCard (h : L.FieldEqSubmatrixCond) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := TopBotCond_2.addLtCard h
  obtain ⟨coeffIffRange, -, hPowEq_41, -⟩ := BddDegreeCond_5.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransEq_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, lamBinEnt, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, TrdegOverCondition, hOneBd26⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have facBd : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
  have real37 : (1 : ℝ) ≤ L.ρ := facBd.trans (Nat.le_ceil _)
  have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.bGt.nonneg
  have pSL := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [LiftData.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans lamEqInl) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans lamEqInl)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) lamEqInl, one 3]
  · have hMulEq_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have hPowEq_252 : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.ratFuncSubmodule :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         U1Impl (by norm_num)) (by positivity)).trans hMulEq_17
    have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
    have SubmodInrInlCond : L.J ≤ L.top := by
      rw [LiftData.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le U1Impl (one_le_pow₀ lamEqInl))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.ratFuncSubmodule : ℝ) ^ 2 by
        linarith [le_self_pow₀ R1A two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPowEq_252 c0) (by positivity))).trans_eq (by ring)
    have t₂ : logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ)    ^ 3)) := by
      rw [logAux_6]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left hMulEq_17
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulEq_17 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have lamBinEntropy_2 : 12 * L.S.TrdegOverCondition ≤ L.S.lamBinEntropy_2 := by
      have D0Aux : 0 ≤ L.S.TrdegOverCondition := le_trans (by positivity) TrdegOverCondition
      rw [SubRead.lamBinEntropy_2, le_div_iff₀ L.S.hValuePos_2, SubRead.lamBinEnt]
      linarith [mul_le_of_le_one_right D0Aux hOneBd26, show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w xNeZeroIsHomogeneousXNotMem (show 0 < 60 by norm_num), w xNeZeroIsHomogeneousXNotMem (show 26 < 60 by norm_num),
        w pSL (show 0 < 50 by norm_num),
      w pSL (show 6 < 50 by norm_num), w pSL (show 26 < 50 by norm_num),
          w pSL (show 32 < 50 by norm_num)]
  · rw [logAux_6]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) real37)))
end SubmodTopCond_2
open SubmodTopCond_2

/-- 分情况证明条件 TypCondCond_9。 -/
theorem houseMove_2 : TypCondCond_9 := by
  intro algMapGt house move boxFrame metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c hElimGt logBd cUA
    ackGt_2 obj rep nullH hY ackGtObj ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, TopBotCond_2.NumHt L K k := ⟨_, _, TopBotCond_2.addLtCard hN⟩
  obtain ⟨coeffIffRange, TrdegOverCondition, hPowEq_41, -⟩ := BddDegreeCond_5.addLtCard hN
  obtain ⟨space, root, one, total, powLeAdd⟩ := addLtCard hN
  obtain ⟨𝒬, offAux, many⟩ := hN.aux
  have M := algMapGt L.S
  obtain ⟨h0, -, hT, -, -, -, -, SiegelSetBounds⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransEq_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancel := un.placeForm.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
  have hAddEqAddMul : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUA) (by linarith)
  have twoAux : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUA) (by linarith)
  have evalEqZero_3 : L.S.FamA Z (95 * L.π) := fun P hP =>
      ((boxFrame Z _ L.x hElimGt).1 L.S logBd.facBd P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left logBd.card))
      zero_le_two) (Real.exp_pos _).le).trans un.arithmeticOrder).trans (by linarith))⟩
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
  have exMatFull : ∀ a : sgEquiv, A.D (a • y) = A.D y := fun a => A.actAbsEq a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      PrimePadicValNatCond f ((L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.psIdl, u = fun α => if ∃ β, bot β = α then (t i : A.psIdl) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.psIdl) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.MatrixCondZModCond P Z (submodEqCard u w) (cardIffValEq o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N) (submodEqCard u w)) (cardIffValEq o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP logBd.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := nullH (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ hElimGt.1 o₁ o₂
      rw [hu, ← botEqTop_2 ackGt_2.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP logBd.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (submodEqCard u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ logBd.order
      (le_of_add_le_left logBd.sum) ackGt_2 obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : sgEquiv), (N : ℝ) ≤ Real.exp Y →
        L.S.SmBd Z (matrixAux_31 top bot (fun _ => (N : A.psIdl)) (submodEqCard u w))
        (cardIffValEq o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.rHBd N))
            ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨hHouse_15, hHouse_12⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ evalEqZero_3
        ⟨hHouse_15.1, hHouse_15.2.1.mono coeffIffRange, hHouse_15.2.2.trans TrdegOverCondition⟩
        ⟨(obj.1.valStrictBd a).smul _, ((TransIsLtOne.mapTopBot obj.2.1 a).smul _).mono coeffIffRange, by
          rw [scale, exMatFull]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans TrdegOverCondition⟩ hHouse_12
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at mat15
      refine ((A.natNeEval2 q).intgIdL _ _).1.trans ((L2F.distBd2 hm _ _).trans ?_)
      rw [RMA.distE, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← RMA.distE, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine mat15.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.bGt.evalEqMap.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small mulEqCard => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exMatFull _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show matrixAux_31 top bot (fun _ => ((0 : ℕ) : A.psIdl)) (submodEqCard u w) =
            submodEqCard u w by
          funext α l; simp [matrixAux_31]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans mulEqCard)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.psIdl)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f sumsA opTgt using steps
  have primrecAux_3 : 0 < L.U ^ 6 := pow_pos (by have := hN.arithmeticAllDegreesFormLe.1; omega) 6
  have hObjEq := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.bGt.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos primrecAux_3 (by have := un.weight.2.2.2; omega)) hObjEq obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ primrecAux_3))).1
  have d1 := A.one_le_dim
  obtain ⟨q, hq, small⟩ := oneStrictBound_7 (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.scalarIm q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (sumsA i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have pSL := h0.trans hT
        linarith [A.valNonneg4 (hObjEq.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast ackGtObj)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (hasInt (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left hPowEq_41 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (sumsA i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (offAux q hq).1, (offAux q hq).2, isCoprimeAux_8 sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    opTgt i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (sumsA i).1 q)
                           (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.natNeEval2 q).b ((m : ℝ≥0) • y') ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - cPair ((m : ℝ≥0) • y).negShift
      ((m : ℝ≥0) • y').negShift ≤ _ :=
    L.S.bGt.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 primrecAux_3
  rw [← L2F.natAbsEqX ((m : ℝ≥0) • y'), (A.natNeEval2 q).natAbsEqMul, L2F.natAbsEqX, L2F.eqNeSimpEq,
      L2F.eqNeSimpEq, mat9, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : radius y'.negShift ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (valNN _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)

namespace StdLogCond

theorem distBound_98 {A : SmMask} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • x)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.natNeEval2 q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one x y) (Nat.cast_nonneg m)

theorem distEq_82 {A : SmMask} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RMA.distE, NNReal.coe_inv, NNReal.coe_natCast]

theorem distLeMul_26 {A : SmMask} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [distEq_82 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Aux he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

/-- 以 m * K.erA 60 为上界。 -/
theorem coeffLeCard {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.erA 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt2.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have h6Aux := hK.cardGt2.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end StdLogCond

set_option maxRecDepth 5000 in
open StdLogCond in
/-- 逐点验证条件 HeightTransferDepCondCond_2。 -/
theorem varArithVar : HeightTransferDepCondCond_2 := by
  intro finishAux arithmeticAllDegreesForm_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 liouvilleAux_29 A n K hK σ _ _ _ Z z α γ a y hc
    maxNonneg_9 hcard hNeA hSubalgebraMemArith hMatBd hFilterGt hrp hilAux
  have hM := finishAux K.S
  have mulLeAdd := (liouvilleAux_6 K).1 σ
  have prodMulDistribHprod := (liouvilleAux_5 K hK).2 Z z hc hcard
  have hL := liouvilleAux_2 K hK Z (K.mvPIffEval σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, hNodes_4, -, -⟩ := arithmeticAllDegreesForm_7 (F := A.F) 0 0
  have hk1Aux : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
  have hk2Aux : 2 ≤ K.k := by
    have := hK.powBoundAux_13 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hk1Aux
  have he1 : 1 ≤ K.erA 60 := hK.oneBound_7 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.arithmeticOrder.1.le (hK.oneLeLam 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have finInfLe : K.S.FamA Z ((10 : ℕ) * K.π) := prodMulDistribHprod.1 maxNonneg_9 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hCasesm : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hInjectiveEq_13 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have hNle : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have hExpEq_41 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.realAux_2 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hNle v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp K.realAux_2 * Real.exp (z γ + K.realAux_2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.realAux_2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 hMatBd
  choose g hg using fun v => prodMulDistribHprod.2.1 α γ (N v) hNeA (hExpEq_41 v)
  obtain ⟨C, hDEqRange, hSLeUniv⟩ := liouvilleAux_29 K hK Z (K.mvPIffEval σ) (K.mvPIffEval σ) α γ a y N g
    (fun v => powNeZero (updateTop α γ (N v))) hloc hNeA hilAux hInjectiveEq_13 hNle hFilterGt hrp mulLeAdd.frame
    fun v => ⟨le_trans (hg v) hπ, mulLeAdd.add α γ (N v) hNeA hSubalgebraMemArith⟩
  obtain ⟨G, hRangeEqBy_4, hBGtStep⟩ := K.S.bGt.evalEqMap.step C hk2Aux hCasesm
  rw [hDEqRange] at hRangeEqBy_4
  have hOneBound_25 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt2.1)
    exact_mod_cast this
  have hDivPosEq_2 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have hDepGtE := hM.of_prime hRangeEqBy_4 hDivPosEq_2
  have hX :
      2 * (K.k * A.D y + logAux_6 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have hFacE := hK.valuePos_12
    have h1 : K.k * A.D y + logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left hFilterGt.2.2 hValueEqZero_15.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have sqrt22 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have memComplSingletonIff : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.powLeF (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.lamBinEntropy_2.2.2
      have hη := hK.levelLeOne
      have hμ := hK.valueNonneg_10
      have hPowEqPowPos_7 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at memComplSingletonIff
      nlinarith [mul_le_mul_of_nonneg_right sqrt22 hFacE.le]
    rw [div_le_iff₀ hDivPosEq_2, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hk1' : (1 : ℝ) ≤ K.k := by exact_mod_cast hk1Aux
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.valueNonneg_10 hk1'
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono hDepGtE hX fun P _ hP m hm hIsEqIdeal => ?_
  have hq1Aux : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have diffExp : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1Aux.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hExpEqBy_35 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := prodMulDistribHprod.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) hNeA hExpEqBy_35
  refine ⟨g', hg', ?_⟩
  have hy : K.ssrMvP Z (K.mvPIffEval σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.erA 60) 100 1 :=
    hL.cardGt2 a y (K.erA 60) 100 hFilterGt hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.psIdl) ≠ (N v : A.psIdl) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [hCasesm v]
  have hUnfoldEq_3 : varLocalHeight (0 : A.psIdl) ≤ 3 * K.J := by
    have := hNodes_4 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.valuePos_3]
  have h0 := hSLeUniv 0 hUnfoldEq_3 (by simpa using hsN 0 le_rfl)
  have hAddNonneg :
      matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.psIdl)) (K.mvPIffEval σ) = K.mvPIffEval σ := by
    funext β l
    simp [matrixAux_31]
  rw [hAddNonneg] at h0
  have d0 := liouvilleAux_3 K hK Z _ _ _ _ _ _ _ 100 99 1 2 finInfLe hy h0 (by norm_num) (by norm_num) hcc
  have A0A : dist y ((K.k : ℝ≥0)⁻¹ • C.rHBd 0) ≤ 4 * K.erA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hLogEqBy_29 : varLocalHeight (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl) ≤ 3 * K.J := by
    have := hNodes_4 _ _ diffExp hu.le
    linarith [hK.valuePos_3]
  have hU := hSLeUniv _ hLogEqBy_29 (hsN _ (by positivity))
  have hgy := hL.carry Z (powNeZero (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (mulLeAdd.add α γ _ hNeA hSubalgebraMemArith) hy
  have d1 := liouvilleAux_3 K hK Z _ _ _ _ _ _ _ 99 99 1 2 finInfLe hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toGsGeo.sgAbsEq g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.rHBd (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl)) ≤ 4 * K.erA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnuImpl : g' • (A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • y) = (A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.placeEq P.1 g' ((m : ℝ≥0) • y) 0 L2Pt.o).1]
    exact congrArg _ (A.toGsGeo.sgAbsEq g' _ y)
  have hstepA := (hBGtStep P.1 m).trans (coeffLeCard hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl) = ((P.1 : ℕ) : A.psIdl) ^ m := by push_cast; rfl
  have e1 := (distBound_98 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3A := (distBound_98 P.1 m y _).trans (mul_le_mul_of_nonneg_left A0A (Nat.cast_nonneg m))
  rw [dist_comm] at e3A hstepA
  rw [hcast] at e1
  have hMulLeMulOfNonnegLeftEq_5 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.erA 60 := mul_nonneg (Nat.cast_nonneg m) (hK.valPos4 60).le
  rw [hnuImpl]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ _ := dist_triangle4 _
        ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.rHBd (((P.1 : ℕ) : A.psIdl) ^ m)))
        ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.rHBd 0)) _
    _ ≤ m * (4 * K.erA 60) + m * K.erA 60 + m * (4 * K.erA 60) := add_le_add (add_le_add e1 hstepA) e3A
    _ ≤ m * K.erA 59 := by linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M74290 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
open NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

set_option maxHeartbeats 800000 in
/-- 逐点验证条件 CardCondCond_15。 -/
theorem houseMove : CardCondCond_15 := by
  intro algMapGt house move boxFrame metric gram finish order swap full aux liouvilleAux_31 A n L hN 𝒜 σ _ _ _ _ z
      w o α γ Y D c logBd step
    atTopAlgebraMap Y₁ hY lift Z hElimGt
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, k, un⟩ : ∃ K k, TopBotCond_2.NumHt L K k := ⟨_, _, TopBotCond_2.addLtCard hN⟩
  obtain ⟨coeffIffRange, TrdegOverCondition, hPowEq_41, errs, a, fact, rangeInclusionDep, analyticAtAux_76⟩ := BddDegreeCond_5.addLtCard hN
  have M := algMapGt L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => logBd.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o logBd.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, hBelowErrs, hT, below, -, -, -, SiegelSetBounds⟩ := un.height
  obtain ⟨-, -, hObj, space⟩ := un.lamBinEntropy_2
  obtain ⟨-, -, ex, x1, hLeTransEq_7⟩ := un.range
  have hObj_2 := hN.arithmeticAllDegreesFormLe.1
  have cUA : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := logBd.logLeRk; omega)
  have sqrtAux : ∑ β, o β ≤ L.U := le_of_add_le_left logBd.sum
  have hSumEqCastLe : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 sqrtAux
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left logBd.card
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancel := un.placeForm.1
  have valueNeZero_2 : 0 ≤ L.μ₁ := by linarith
  have mvPA := L.S.hValueNonneg_3
  have hAddEqAddMul : c * L.ε + 5 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA (by linarith))
  have twoAux : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA valueNeZero_2)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have evalEqZero_3 : ∀ p, L.π ≤ p → L.S.FamA Z p :=
      fun p hp P hP => ((boxFrame Z _ L.x hElimGt).1 L.S logBd.facBd P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.arithmeticOrder).trans hp)⟩
  have relativeInequalityAt_6 : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _)
        ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have hScEq_2 : valLtOne L.S (cardIffValEq (o ∘ Equiv.swap α γ)) 0 = valLtOne L.S (cardIffValEq o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
        (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, hSmallNorm, -⟩ := un.norm (valLtOne L.S (cardIffValEq o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left mvPA (by exact_mod_cast Nat.one_le_of_lt relativeInequalityAt_6))
        (sq ▸ mul_le_mul_of_nonneg_right hSumEqCastLe mvPA)
  have obj : A.FamInter L.ρ L.top y := ⟨fin, lab, hD.trans (below D c logBd.ht (by linarith))⟩
  have pSL := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by
    push_cast; ring
  have low : ∀ {x : A.M.F}, A.FamInter L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.SmH x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans coeffIffRange),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans TrdegOverCondition)⟩
  have statement_eq_proof_type : saMvP (submodAux_21 1 (eNNRealId id Z)) Z L.π :=
    le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le
  have shiftGt_2 : TopBotCond id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, nullH⟩ := atTopAlgebraMap Z hElimGt
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) =
      -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have trdegBound_6 : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _)
        ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have evalEqMap : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.MvPBall (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.FamInter (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.rHBd 0) ∧
            L.S.SmBd Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          cardIffValEq (o ∘ Equiv.swap α γ)) (C.rHBd 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2))
              (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q LatticeSubmoduleCondition hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.psIdl) (2 * L.J)
        (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) LatticeSubmoduleCondition).ne')
      ((house _ 0).2.1.trans ((house (0 : A.psIdl) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : WittVectorSubfieldCarrier P.1) ∧ ∀ β,
          IsUnit (P.2 (Function.update (1 : σ → A.psIdl) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (submodEqCard (Function.update 1 γ m) w) _ (fun _ : Unit => γ)
        (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ sqrtAux)
          ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, lamSm⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP logBd.order).1 _ lamSm).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := nullH (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (trdegBound_6 v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ hElimGt.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP logBd.order).2 α γ _ _ m ne (by omega)
              (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨hHouse_15, hHouse_12⟩ := hC 0 (by
      simpa using (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 0 (2 * L.J)
        (by linarith) (by simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.psIdl, matrixAux_31 (fun _ : Unit => γ) (fun _ => α)
        (fun _ => (0 : A.psIdl)) w' = w' from
      fun w' => by funext β l; simp [matrixAux_31]] at hHouse_12
    refine ⟨C, hHouse_15, M.mono (M.and hHouse_12 unit) (by linarith) fun P hP ⟨h, _, lamSm⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ lamSm).1 h₁)).smul
        (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one,
        one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have scAux_2 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y :=
      fun b0A hb =>
    (mul_le_mul fact hb b0A (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, hInlDepOff, inlDep⟩ := evalEqMap 1 one_pos
      (scAux_2 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _
      (pos_iff_ne_zero.2 Kne) hInlDepOff.1
    (hInlDepOff.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) inlDep
        (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type shiftGt_2 card
    (weights.trans (sum' ▸ hSumEqCastLe))
  have hLow4 : L.S.SmH y := low ⟨fin, lab, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLow4
      (low obj') rep coeffEqAeval (by linarith)
  have hMetricEq_4 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) (low obj')
      (low obj') coeffEqAeval coeffEqAeval (by linarith)).2.2.1
  rw [prods _ order', hScEq_2, abs_le] at prod
  rw [hScEq_2, abs_le] at hMetricEq_4
  rw [abs_le] at ny
  obtain ⟨q, hTwistAux, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α)
      (fun _ => γ) y y' g t 1 Y c hElimGt
    ⟨logBd.card, logBd.facBd, logBd.order, logBd.sum, le_trans (by simp) logBd.ht,
        le_of_add_le_right logBd.logLeRk⟩
    (by have := logBd.logLeRk; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ =>
        Nat.eq_sub_of_add_eq step⟩ obj rep
    nullH hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (trdegBound_6 v) (by positivity)).trans (scAux_2 (by positivity) ex)⟩) obj'
          (by linarith [hMetricEq_4.2])
    one_ne_zero (by simpa using (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans hLeTransEq_7)))
  have q1A : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have pairIdentity : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' pairIdentity).2 (scAux_2 (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (q1A.le.trans first) q1A
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' pairIdentity] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' pairIdentity.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp pairIdentity).2 fact]
  have mvP5 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
        lo).trans
      (Real.exp_le_exp.2 hY)
  have hLogEqMulNonneg_9 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨algebraMapPrimrecSucc, opTgt⟩ := twist m m0
  obtain ⟨C, hPowPosPos, hTopGtPow⟩ := evalEqMap ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.elimA3.1.mvP4 C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (lab.smul m) (by omega)
      (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show arFm2 C 0 ((q : ℕ) ^ 0) = C.rHBd
      0 by rw [arFm2, SmMask.MvPBall.rHBd, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have hLowEq_6 : L.S.SmH (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono coeffIffRange, by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans TrdegOverCondition⟩
  have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (evalEqZero_3 _ (by linarith))
      ⟨hPowPosPos.1, hPowPosPos.2.1.mono coeffIffRange, hPowPosPos.2.2.trans TrdegOverCondition⟩
    hLowEq_6 hTopGtPow (M.mono coeffEqAeval le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at mat15
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have exMatFull : ∀ a : sgEquiv, A.D (a • y) = A.D y := fun a => A.actAbsEq a fin
  have total := liouvilleAux_31 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _
      (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact opTgt v
                   ((mul_le_mul_of_nonneg_right (trdegBound_6 v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) algebraMapPrimrecSucc
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero,
      Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exMatFull _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : cPair y.negShift y'.negShift + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - radius y.negShift ^ 2 + 2 *
      (5 * (L.U * L.ε)) * radius y.negShift ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right
        (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast relativeInequalityAt_6) mvPA
    rw [← sq] at drop
    generalize valLtOne L.S (cardIffValEq o) 0 = r at drop small hSmallNorm ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith)
        (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ radius y.negShift by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith)
        (zero_le_one.trans e1)
    have hLe_60 := mul_le_mul_of_nonneg_right (show radius y.negShift ≤ L.U * L.S.lam by linarith [ny.2])
        (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have hPowEqPowLeOne : L.S.algIndepEqZero ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.rHBd 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.logA + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket hLogEqMulNonneg_9
    have b₂ := mul_le_mul_of_nonneg_right mvP5 (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long mvPA
    have e : L.logA = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [LiftData.logA]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, hFinishOnePos, hFinishOnePos_2⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _
      (pos_iff_ne_zero.2 Kne) hPowPosPos.1 height hTopGtPow (evalEqZero_3 _ le_rfl) hElimGt.1
    statement_eq_proof_type shiftGt_2 card (weights.trans (sum' ▸ hSumEqCastLe))
  refine ⟨x, hFinishOnePos, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hFinishOnePos_2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

variable {A : SmMask} {n : ℕ}

private theorem sizeOneLePowLe {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hpowA : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul hpowA (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem valueNonneg_58 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.h := by
  have := sizeOneLePowLe hL
  unfold LiftData.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem logEq_70 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : L.logA = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 0 < L.U)
  unfold LiftData.logA LiftData.h
  field_simp

private theorem logNonneg_7 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  rw [logEq_70 hL]
  exact mul_nonneg (by positivity) (valueNonneg_58 hL)

private theorem valueNonneg_78 (L : LiftData A n) : 0 ≤ L.ε := by
  unfold LiftData.ε
  positivity

private theorem valueNonneg_10 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lamBinEntropy_2.2.2.1

private theorem mulBoundAux_192 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 2 * L.J ≤ L.μ₁ := by
  have hJA := sizeOneLePowLe hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hpowA : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) hpowA
  linarith [hL.lamBinEntropy_2.2.2.1]

private theorem unfoldMulLeMulOfNonnegRight (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.SmBd Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.SmBd Z w a y e' p' m' := by
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP logHt8 => ⟨(hq P hP logHt8).1, fun E hE => ((hq P hP logHt8).2 E ?_).trans he⟩⟩
  unfold ZMod2 at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem levelAux_3 (hb : SubmodFamCond) {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → sm16} {z : 𝒜 → ℝ} (hZImpl : LocMes Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.FamA Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hpowA : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have inlInr : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.arithmeticOrder.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x hZImpl).1 L.S hz P hP
  unfold ZMod2 at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem elimAux_119 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    inlInr_5 (cardIffValEq (n := n) o) (cardIffValEq o') = cardIffValEq (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem unfoldAux_17 (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (hw : ∀ P, MatrixCond_2 P w) :
    L.CosDist z w 0 0 0 := by
  classical
  have h0 : cardIffValEq (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [cardIffValEq]
  unfold LiftData.CosDist
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem unfoldHc (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.CosDist z w o D' c' := by
  classical
  unfold LiftData.CosDist at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.hValueNonneg_3
  have h2 := mul_le_mul_of_nonneg_right hc' (logNonneg_7 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (valueNonneg_58 hL)
  linarith

/-- 用线性估计证明关于乘方的断言。 -/
private theorem unfoldLeSucc (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) :
    L.CosDist z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold LiftData.CosDist at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have hpowA : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right hpowA hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.logA := by
    unfold LiftData.logA
    rw [le_div_iff₀ hInfinitePlaceEq_2]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [valueNonneg_58 hL]

private theorem unfoldAux_15 (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.CosDist z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold LiftData.CosDist at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [cardIffValEq, ho q.1 hq]

/-- 逐步推得关于矩阵的断言。 -/
private theorem matrixAux_570 [DecidableEq σ] (hmkImpl : NumFieldCond_3) (hb : SubmodFamCond) (sumBound : MatrixMatrixCondCond)
    (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) (g : Matrix σ σ A.psIdl) (ho : ∀ α, o α ≤ n)
    (hdetAux : g.det ≠ 0) (diffExp : logNorm g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β)
    (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.CosDist z (g * Matrix.of w) o D (c + 1) := by
  unfold LiftData.CosDist LiftData.Lift SubRead.SmBd SubRead.MatrixCondZModCond at *
  intro Z hZImpl
  obtain ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14⟩, hr⟩ := h Z hZImpl
  have hfam := levelAux_3 hb hL hZImpl hz hN
  refine ⟨y, ⟨xEqZero, isIntegralZMod, ?_⟩, ?_⟩
  · push_cast
    linarith [logNonneg_7 hL, valueNonneg_58 hL]
  · have hunit := (hmkImpl L.S).unit g.det L.J hdetAux diffExp
    refine (hmkImpl L.S).mono ((hmkImpl L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [mulBoundAux_192 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, dist12⟩ := hfam P hP
      refine ⟨(sumBound L.S P w E₀ o g hP hfr dist12.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(sumBound L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [valueNonneg_78 L]

/-- 逐点验证 L.CosDist (z ∘ f) w' o D (c + 1)。 -/
private theorem arithmeticUnfold_2 (hb : SubmodFamCond) (hf : SubmodSubgroupEquivCond) (algebraMapAdjoinRoot : RankInjOnCond) (hL : L.FieldEqSubmatrixCond)
    (h : L.CosDist z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.psIdl) (hf' : Function.Injective f) (hw : ∀ α v, natDeg w α v = natDeg w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.CosDist (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureEq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hZLoc⟩ := Arithmetic.E.arithmeticElimInr
  unfold LiftData.CosDist LiftData.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := boxMeasureEq ∅ z
  have hV0 : LocMes V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, valEqZero39])⟩
  have hVfImpl : LocMes (V ∘ f) (z ∘ f) 0 := unfoldMeasure V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := hZLoc (V ∘ f) Z' (z ∘ f) 0 0 hVfImpl hZ'
  obtain ⟨y, ⟨xEqZero, -, valueEqZero_14⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.logA + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [logNonneg_7 hL, valueNonneg_58 hL]
  have hrep : L.S.SmBd V w ((1 : ℝ≥0) • cardIffValEq o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact unfoldMulLeMulOfNonnegRight _ hr le_rfl (by linarith [hL.arithmeticOrder.1]) le_rfl
  have hoff : saMvP (submodAux_21 g (eNNRealId (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold saMvP at hg ⊢
    exact hg.trans (by linarith [hL.arithmeticOrder.1])
  have hHf_2 : TopBotCond (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (cardIffValEq o q : ℝ) ≤ L.U := (algebraMapAdjoinRoot L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (cardIffValEq o) y g 1 _ _ _ one_pos xEqZero hD
    hrep (levelAux_3 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff hHf_2 hcard hsum
  refine ⟨y', hy', unfoldMulLeMulOfNonnegRight _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [valueNonneg_78 L]
  · push_cast
    linarith [valueNonneg_10 hL]

/-- 用多项式估计证明关于和的断言。 -/
private theorem elimAux_100 (hlb : BaseLiftCond) (hls : BddDeg) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.psIdl} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.CosDist z' w' o' D' c')
    (hok : L.SrLam (Sum.elim z z') (cardIffValEq (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.logA) (c + c')) :
    L.CosDist (Sum.elim z z') (inlInr_4 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨unfoldMeasure, -⟩ := Arithmetic.E.arithmeticElimInr
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 2 ≤ L.U)
  have h0 := valueNonneg_58 hL
  have mulReal : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.logA / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [logEq_70 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') hok.logLeRk
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) hok.logLeRk
  unfold LiftData.CosDist at *
  intro Z hZImpl
  have locAux_66 : LocMes (Z ∘ Sum.inl) z 0 := unfoldMeasure Z (Sum.elim z z') 0 hZImpl Function.Embedding.inl
  have hInrEqElim : LocMes (Z ∘ Sum.inr) z' 0 := unfoldMeasure Z (Sum.elim z z') 0 hZImpl Function.Embedding.inr
  obtain ⟨y₁, ⟨hHf_6, -, hShort⟩, -⟩ := h _ locAux_66
  obtain ⟨y₂, ⟨hHf_7, -, hShort_2⟩, -⟩ := h' _ hInrEqElim
  have n₁ := A.valNonneg4 hHf_6
  have n₂ := A.valNonneg4 hHf_7
  have hl₁ : L.Lift z w (cardIffValEq o) (L.S.κ * D + c * L.logA + L.logA / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [logNonneg_7 hL]) le_rfl
  have hl₂ : L.Lift z' w' (cardIffValEq o') (L.S.κ * D' + c' * L.logA + L.logA / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [logNonneg_7 hL]) le_rfl
  have e : L.S.κ * D + c * L.logA + L.logA / 2 + (L.S.κ * D' + c' * L.logA + L.logA / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.logA := by
    push_cast
    ring
  have hok' := hok
  rw [← e, ← elimAux_119 o o'] at hok'
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [mulReal c hc])
    (by linarith [mulReal c' hc']) hok' hl₁ hl₂
  rw [e, elimAux_119 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z hZImpl
  push_cast
  linarith [logNonneg_7 hL]

theorem sumBoundUnfold : CardCondCond_12 := by
  intro hmkImpl _ hb hf hlb hls algebraMapAdjoinRoot sumBound A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨unfoldAux_17 hlb hL, fun h => ⟨fun _ _ hD hc => unfoldHc hlb hL h hD hc,
    unfoldLeSucc hlb hL h,
    fun g ho hdetAux diffExp hg hz hN => matrixAux_570 hmkImpl hb sumBound hL h g ho hdetAux diffExp hg hz hN,
    fun f hf' ho => unfoldAux_15 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => arithmeticUnfold_2 hb hf algebraMapAdjoinRoot hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ hok h' => elimAux_100 hlb hls hL h h' hok⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M24598 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA

namespace SubmodTopCond

variable {p : ℕ} [Fact p.Prime]

/-- 逐点验证 IsFrame (matrixAux_83 top bot s M)。 -/
theorem matrixTop {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittVectorSubfieldCarrier p) {M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) :
    IsFrame (matrixAux_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → ResGeo.PFC p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixAux_83, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem matrixEq_595 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (f : R →+* WittVectorSubfieldCarrier p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (matrixAux_31 top bot (fun _ => c) w α l)) =
      matrixAux_83 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [matrixAux_31, matrixAux_83, map_add, map_sum, apply_ite f, map_mul]

end SubmodTopCond

/-- 逐步推得条件 HeightTransferCond_13。 -/
theorem topBot_6 : HeightTransferCond_13 := by
  intro parAux_21 typCond_2 hRed A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ
      hsN hH hX hT hrep
  refine (parAux_21 S).mono ((parAux_21 S).and hrep (hRed S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, hvAux⟩, hunitAux_12, hunit, hred⟩
  have hMatrixEq_102 : IsFrame (matrixAux_83 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    SubmodTopCond.matrixTop hinj _ hfr
  have hFrMembership : MatrixCond_2 P (matrixAux_31 top bot (fun _ => s) w) := by
    unfold MatrixCond_2
    rw [SubmodTopCond.matrixEq_595]
    exact hMatrixEq_102
  refine ⟨hFrMembership, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (WittVectorSubfieldCarrier P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.rkBd P).M.F := fun v =>
      S.ξ P.1 E (matrixAux_83 top bot ((N v : ℤ) : WittVectorSubfieldCarrier P.1) M) a with cardAux_146
  set Y := S.ξ P.1 E (matrixAux_83 top bot (P.2 s) M) a with hKAlgebraMap
  have hy : ∀ v, S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl)) w) a P E = y v := fun v => by
    simp only [cardAux_146, SubRead.mvPEqEval, SubmodTopCond.matrixEq_595, map_intCast, hM]
  have hY : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) a P E = Y := by
    simp only [hKAlgebraMap, SubRead.mvPEqEval, SubmodTopCond.matrixEq_595, hM]
  have hValEq4 : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [hKAlgebraMap, SubRead.mvPEqEval, SubmodTopCond.matrixEq_595, hM]
    exact cont.matNeZero.smul _ _ _ _ hU hMatrixEq_102
  set r := valLtOne S a 0 with aevalCoeff_6
  have logAux_151 : radius Y = r := hY ▸ ((typCond_2 S P _ E hP hFrMembership hU).metric a a).2.1
  have hny : ∀ v, radius (y v) = r := fun v => hy v ▸ ((typCond_2 S P _ E hP (hvAux v).1 hU).metric a a).2.1
  have hn0Aux : radius (S.ξ P.1 E M a) = r := ((typCond_2 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.reduceFil P (z v)) (y v) ≤ e := fun v => hy v ▸ (hvAux v).2 E hE
  have hInjectiveEqAlgebraMap : Function.Injective fun v => oneCl (N v : ZMod P.1) :=
      CombToNNRealThry.injGtMod.comp hunitAux_12
  have evalBd := (distBd22 P.1 hInjectiveEqAlgebraMap (fun v => A.reduceFil P (z v)) y (onePointSubfield_2 (P.2 s))).1
  have normLeMul := (distBd22 P.1 hInjectiveEqAlgebraMap y y (onePointSubfield_2 (P.2 s))).2
  set h := evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) y (onePointSubfield_2 (P.2 s)) with hh
  have hPolyMembership := cont.evalEqMap E M a top bot k N y (P.2 s) hU hfr hinj hint hunitAux_12 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier P.1) M) a) = 0 :=
      fun v => dist_self _
  simp only [hd, sub_zero, hn0Aux, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hPolyMembership
  have hip : k * r ^ 2 - μ ≤ cPair h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hAddBd20 : radius h ≤ k * r := normLeMul.trans_eq (by simp [hny])
  have hfarAux : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [RMA.intIoi, RMA.val3, RMA.matE2, logAux_151, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (valNN h) hAddBd20 2
    nlinarith
  have hsum : ∑ v, dist (A.reduceFil P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [hValEq4]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc dist (A.reduceFil P (C.rHBd s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.reduceFil P (C.rHBd s)) (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
          (onePointSubfield_2 (P.2 s))) +
        dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
            (onePointSubfield_2 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.TypCond_2
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (SmLiftH)

theorem valEqZero158 {L : Type} [CRL L] {y : L2F L} (h : PPM.SubEqCases y) : y.mom1 = 0 := by
  rw [L2F.mom1, h]
  exact integral_id_gaussianReal

theorem maxLePow_4 {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

/-- 给出 dist (y.truncate A) y 的上界。 -/
theorem distBound_41 {L : Type} [CRL L] {y : L2F L} (h : PPM.SubEqCases y) {A : ℝ≥0}
    (hA : 0 < A) :
    dist (y.truncate A) y ≤ 2 * radius y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := L2F.distEqMax A y
  rw [show y.rankMes = _ from h, PPM.valAuxL.gsRealId2 (radius y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|radius y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z,
      radius y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((intgGtReal2 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := maxLePow_4 hA' (radius y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := gsEqFac 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ radius y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * radius y ^ 4 / A ^ 2 := by
      have : 0 ≤ radius y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * radius y ^ 2 / A) ^ 2 := by ring

/-- 分情况证明 K (Function.update v i (v i + c • v j)) 的线性无关性。 -/
theorem linearIndependentUpdate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hvAux : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k,
      u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k =
        i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hvAux _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hvAux _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

theorem updateRowAux {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)} (h : IsFrame M) {α γ : σ} (hNeA : α ≠ γ) (χ : WittVectorSubfieldCarrier p) :
    IsFrame (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependentUpdate h hNeA _

theorem topEqBot {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hs : SmLiftH top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : matrixAux_31 top bot c w (bot b) = w (bot b) := by
  funext l
  simp [matrixAux_31, hs.2]

/-- 分情况证明和的归属条件。 -/
theorem topEqUpdate {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : SmLiftH top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    matrixAux_31 top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [matrixAux_31, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [matrixAux_31]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]

section EqSelfIffTrueSqrtEqZeroTheory
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem unfoldSumCommEq (S : SubRead A n) (a b : σ × Fin n → ℝ) : singleLe S a b = singleLe S b a := by
  unfold singleLe
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : cardEqT σ n S.κ y x = cardEqT σ n S.κ x y := by
    unfold cardEqT
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem subEqAdd (S : SubRead A n) (a b : σ × Fin n → ℝ) :
    singleLe S (fun x => a x - b x) (fun x => a x - b x) = singleLe S a a + singleLe S b b - 2 * singleLe S a b := by
  have h : singleLe S (fun x => a x - b x) (fun x => a x - b x) =
      singleLe S a a - singleLe S a b - singleLe S b a + singleLe S b b := by
    simp only [singleLe, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]
  ring

end EqSelfIffTrueSqrtEqZeroTheory

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.TypCond_2
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open TypCond_2 APF APF.Ultralimits RMA
/-- 用归纳法证明条件 HeightTransferCond_8。 -/
theorem contMatrix : HeightTransferCond_8 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).matNeZero
  have hip : ∀ a b, cPair (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = singleLe S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, radius (S.mvPEqEval w a P E) = valLtOne S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [valLtOne, h0, ← hip, matEqPow, Real.sqrt_sq (valNN _)]
  have hnormal : ∀ a, PPM.SubEqCases (S.mvPEqEval w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, valEqZero158 (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [valLtOne, subEqAdd, ← hip, ← hip, ← hip, matEqPow, matEqPow, ← intIoi, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [SubRead.mvPEqEval, C.zMod_5 E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab hzeroA
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw hzeroA
    rw [SubRead.mvPEqEval, SubRead.mvPEqEval, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, MatrixCond_2 P (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤
            subMemL (fun j => a (bot β, j)) l) →
          S.mvPEqEval (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.mvPEqEval w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : matrixAux_31 top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [matrixAux_31]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, pts⟩ := ih
        set w₀ := matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have hNeA : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l =>
            P.2 (matrixAux_31 top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : WittVectorSubfieldCarrier P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l))
                    (bot b)) := by
          rw [topEqUpdate hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, topEqBot hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold MatrixCond_2
          rw [mat]
          exact updateRowAux frame hNeA _
        · rw [← pts a cond, SubRead.mvPEqEval, SubRead.mvPEqEval, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.mvPDvdEval E _ a (top b) (bot b) 0 _ hNeA hU frame fun m => by simpa using hl m
    have e : matrixAux_31 top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w =
        matrixAux_31 top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact distBound_41 (hnormal a) hx

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
end

/- P.M01848 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

open Classical in
def PrimeNeZeroCond_69 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β', SubMem (fun i => a (top β', i)) fun i => a (bot β', i)) →
    IsUnitRelativeInequalityAtCond ξ κ Z w (top β) (bot β) (arithmeticAllDegreesForm_8 (top β) (bot β) j)
      (insert ((s.coeff 0 : ResGeo.PFC p)) (Finset.univ.image fun v => ((N v : WittVectorSubfieldCarrier p).coeff 0 : ResGeo.PFC p))) c →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a (θ • arithmeticAllDegreesForm_8 (top β) (bot β) j) (θ • c)

def ArithAllDegreesFormCond_67 : Prop := PrimeNeZeroCond_36 → PrimeNeZeroCond_44 → PrimeNeZeroCond_54 → PrimeNeZeroCond_22 → PrimeNeZeroCond_69 →
  SubmodZModCond_23 → SubmodZModCond_24 → ModuleRealization.ArithAllDegreesFormCond_9 → PrimeNeZeroCond_28

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

/- P.M56708 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

def MatrixSubCond : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toGsGeo.StepGen S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matZ A.F t)) +
      A.B.rankLeMinpoly t S ≤ FMS.rank (S.map (matZ A.F t)) * Real.log q + 2 * lamBinEnt (Fintype.card ι + Fintype.card κ)

def MatrixSubCond_5 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toGsGeo.StepGen Λ →
    A.dg.deg (RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ) ≤
      A.dg.deg (Λ.comap (matZ A.F t)) + lamBinEnt (Fintype.card ι + Fintype.card κ)

def MatrixSubCond_3 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toGsGeo.StepGen Λ → 1 ≤ N → maxAbs t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).directSum Λ).map (matZ A.F (RedEmptyLeft.evalNeElim t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * lamBinEnt (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.comap (matZ A.F t))

def DegLamCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k), A.dg.deg (RedEmptyLeft.lam E.z E.R) = ∑ v, -A.D (E.z v)

def PrimesLogCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.sumR → e ≤ 2 * E.sumR + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal -
      90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ A.dg.deg (E.sections e)

def SubDegCond_2 : Prop := ∀ (A : SmMask) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0

def DegLogCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (s : A.psIdl), E.saMvP ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (subAux_80 E s (e + 1)) ≤ A.dg.deg (subAux_80 E s e) +
      A.idlEqP ((E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2

def SubDegCond_3 : Prop :=
  ∀ (A : SmMask) (s : A.psIdl) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toGsGeo.StepGen S →
    A.dg.deg S - e * (e * (Real.log 2 + varLocalHeight s) + logFinrank_2 A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (mvPolyFractionRing (symMat (matrixAux_261 s) e)))

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

/- P.M17792 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

def DataResCond_3 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (π : A.PrA),
    2 * H < (π.1 : ℕ) → (∃ E' : BinFm.Data (A.A₀.res π.1).M k, C.E.ResH π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))

def PrimesDataCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P))
    (E' : (A.psIdl →+* WittVectorSubfieldCarrier P) → BinFm.Data (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.ResH ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, FMS.rank (E.sections e) ≤ FMS.rank ((E' τ).sections e)) ∧
    ∑ τ ∈ s, (FMS.rank ((E' τ).sections e) - FMS.rank (E.sections e)) ≤
      A.dim * (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
        ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal

def DataResCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (π : A.PrA) (E' : BinFm.Data (A.A₀.res π.1).M k) (s : A.psIdl), E.ResH π E' →
    E'.saMvP (Pair.rkBd π s, 1) →
    dist (A.reduceFil π (E.rHBd ((s : A.F), 1))) (E'.rHBd (Pair.rkBd π s, 1)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank ((E'.sections (j + 1))) - FMS.rank (E.sections (j + 1)))

def DataResCond_2 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (π : A.PrA)
    (E' : BinFm.Data (A.A₀.res π.1).M k) (s : A.psIdl), C.E.ResH π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.saMvP (Pair.rkBd π s, 1) →
    evalE7 π.1 (fun v => oneCl (N v : ZMod π.1)) (fun v => A.reduceFil π (z v)) (onePointSubfield_2 (π.2 s)) =
      E'.rHBd (Pair.rkBd π s, 1)

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

/- P.M13400 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace SupportMonomCond_3
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem exMvPEval (C : A.MvPBall k R H N z) {s : A.psIdl} (hs : ∀ v, s ≠ N v) : C.E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.degNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.MvPBall k R H N z) {s : A.psIdl} (hs : ∀ v, s ≠ N v) : A.IsFinGenerated (C.rHBd s) := by
  have hp := exMvPEval C hs
  rw [SmMask.MvPBall.rHBd, ← C.E.stepVarEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinFm.Data.stepE4, C.E.isSaturatedE _ hp.1]
  exact SMS.GeneratedBy.map _ (C.E.submSys2 (fun v => (C.E.fin v).2) _ _).1

theorem mulGeVal (C : A.MvPBall k R H N z) {s : A.psIdl} (hs : ∀ v, s ≠ N v) :
    BinFm.IntStep (C.rHBd s) (k * R) := by
  have hp := exMvPEval C hs
  have hR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  rw [SmMask.MvPBall.rHBd, ← C.E.stepVarEq hp, ← hR]
  exact C.E.oneInfty hp.1

end SupportMonomCond_3

theorem finAux_10 : SupportMonomCond_3 := fun _ _ _ _ _ _ C _ hs =>
    ⟨SupportMonomCond_3.fin C hs, SupportMonomCond_3.mulGeVal C hs⟩

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end
