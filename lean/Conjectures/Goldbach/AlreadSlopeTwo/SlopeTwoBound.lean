import Conjectures.Goldbach.AlreadSlopeTwo.TransferHypothesisProofs2
import Conjectures.Goldbach.AlreadSlopeTwo.LiftingSteps
import Conjectures.Goldbach.AlreadSlopeTwo.TransferHypothesisProofs3
import Conjectures.Goldbach.AlreadSlopeTwo.TransferHypothesisProofs4
import Conjectures.Goldbach.AlreadSlopeTwo.LiftingSteps2
import Conjectures.Goldbach.AlreadSlopeTwo.TransferHypothesisProofs5
import Conjectures.Goldbach.AlreadSlopeTwo.LiftingSteps3
import Conjectures.Goldbach.AlreadSlopeTwo.TransferHypothesisProofs6
import Conjectures.Goldbach.AlreadSlopeTwo.LiftingSteps4

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 跟踪坐标变化时的高度和相依关系，验证从剩余域向数域转移估计所需的条件。 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 在整数盒子的乘积概率空间中研究剪切、约化和坐标独立性。 -/

section -- P.M00799
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16 saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
namespace ArithCond_7
/-- 改写后证明和式的等式。 -/ theorem linearIndependentEqBot {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : SmLiftH top bot) (t : B → K) {v : σ → V}
    (hvAux : LinearIndependent K v) : LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) = ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := hvAux g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have hNeA : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', hNeA] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ
/-- 分情况证明matrixAux_31的等式。 -/ theorem topEqW {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : SmLiftH top bot) (c : B → R) (w : σ → 𝒜 → R) : matrixAux_31 top bot (-c) (matrixAux_31 top bot c w) = w := by
  funext α l
  have hb : ∀ β, matrixAux_31 top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [matrixAux_31, hsep.2 _ β]
  simp only [matrixAux_31] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring
/-- 逐点验证关于矩阵的断言。 -/ theorem topBot_4 {A : SmMask} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.PrA)
    {top bot : B → σ} (hsep : SmLiftH top bot) (c : B → A.psIdl) {w : σ → 𝒜 → A.psIdl} (h : MatrixCond_2 P w) : MatrixCond_2 P (matrixAux_31 top bot c w) := by
  unfold MatrixCond_2 IsFrame at h ⊢
  convert linearIndependentEqBot hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, matrixAux_31, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
/-- 给出 MatrixCond_2 P (matrixAux_31 top bot c w) 的充要条件。 -/ theorem topIff_6 {A : SmMask} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.PrA) {top bot : B → σ} (hsep : SmLiftH top bot) (c : B → A.psIdl) (w : σ → 𝒜 → A.psIdl) :
    MatrixCond_2 P (matrixAux_31 top bot c w) ↔ MatrixCond_2 P w := by
  refine ⟨fun h => ?_, topBot_4 P hsep c⟩
  simpa [topEqW hsep c w] using topBot_4 P hsep (-c) h
/-- 用反证法证明关于saMvP的断言。 -/ theorem submodToEquiv {𝒜 : Type} {Z : 𝒜 → sm16} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : sgEquiv} {π : ℝ}
    (hoff : saMvP (submodAux_21 g Z) (eNNRealId φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : saMvP (submodAux_21 g⁻¹ Z) (eNNRealId ψ Z) π := by
  let e : MSS ≃ᵐ MSS :=
    { toEquiv := g.1, measurable_toFun := msSm g, measurable_invFun := msSm g⁻¹ }
  have hP : prodMes.map e = prodMes := mesEqInfPiEq g
  unfold saMvP ResGeo.eventProb at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, submodAux_21 g Z α ω ≠ eNNRealId φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have hvAux : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [submodAux_21, eNNRealId, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [hvAux, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]
/-- 逐步推得 S.MatrixCondZModCond P Z w a y e' p'。 -/ theorem botAux {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.PrA} {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.MatrixCondZModCond P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) : S.MatrixCondZModCond P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩
/-- 改写后证明 S.MatrixCondZModCond P Z w 0 0 0 p。 -/ theorem contSmul {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.PrA} (hP : P ∈ S.W) (Z : 𝒜 → sm16) {w : σ → 𝒜 → A.psIdl} (hw : MatrixCond_2 P w)
    (p : ℝ) : S.MatrixCondZModCond P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).matNeZero.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := SmMask.resE P (0 : ℝ≥0) (0 : A.M.F)
  rw [smul_zero] at hξ
  simp only [RMA.zero_smul'] at hr hξ
  have hptAux : S.mvPEqEval w 0 P E = 0 := hξ
  rw [hr, hptAux, dist_self]
end ArithCond_7
open ArithCond_7 in
/-- 逐步推得条件 HeightTransferDepCondCond_3。 -/ theorem transferPoint : HeightTransferDepCondCond_3 := by
  intro algMapGt transfer point move levelAux submodCondFilter A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := submodCondFilter K hN
  have hM := algMapGt K.S
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have hByEq_2 : K.S.lamBinEntropy_2 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 := one_le_pow₀ (by exact_mod_cast (by linarith [hN.hLe_4] : 1 ≤ K.Q))
    nlinarith [hN.lamBinEntropy_2.1, hN.lamBinEntropy_2.2.1]
  have hμ : 0 ≤ K.μ := hN.lamBinEntropy_2.1.trans hByEq_2
  have htrAux : K.S.algIndepEqZero ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 := one_le_pow₀ (by exact_mod_cast (by linarith [hN.hLe_4] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, cardGt2 := ?_, zero := ?_, mvPDvdEval := ?_, levelAux := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => botAux K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff hpullImpl h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff hpullImpl
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ hpullImpl h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (submodToEquiv hoff hψ) hpullImpl
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have relIndexAux_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num)
    have hlo : K.S.SmH y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans relIndexAux_2))
    have hSc5 : K.S.SmH y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans relIndexAux_2))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo hSc5).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact botAux K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.cardGt2 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.MatrixCondZModCond P Z w 0 0 0 (i * K.π))
      fun P hP => contSmul K.S hP Z (hw P) _
    simpa [SubRead.SmBd] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_, fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : MatrixCond_2 P w := (topIff_6 P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).mvPDvdEval top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨topBot_4 P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).mvPDvdEval top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (levelAux K.S Z).rep w a y e _ _ h.2
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M62404
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 ZMod2)
/-- 逐点验证矩阵的等价条件。 -/ private theorem matrixIff_25 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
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
variable {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
/-- 给出 MatrixCond_2 P (submodEqCard u w) 的充要条件。 -/ private theorem matrixCondIff_2 (w : σ → 𝒜 → A.psIdl) (u : σ → A.psIdl)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCond_2 P (submodEqCard u w) ↔ MatrixCond_2 P w := by
  have h := matrixIff_25 (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [MatrixCond_2, submodEqCard, map_mul] using h
omit [DecidableEq σ] in
/-- 改写后证明矩阵的等价条件。 -/ private theorem iffMatrixCondZModCond (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (u : σ → A.psIdl)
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
/-- 分情况证明系数的等式。 -/ private theorem matrixEqCoeff_7 (w : σ → 𝒜 → A.psIdl) (c : A.psIdl) (α γ β : σ) (l : 𝒜) :
    (P.2 (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [matrixAux_31, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
/-- 分情况证明矩阵的等式。 -/ private theorem topBot_4 [Finite σ] (w : σ → 𝒜 → A.psIdl) (c : A.psIdl) {α γ : σ} (hαγ : α ≠ γ)
    (hw : MatrixCond_2 P w) : MatrixCond_2 P (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [MatrixCond_2, IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, matrixEqCoeff_7, Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β
/-- 改写后证明矩阵的等式。 -/ private theorem equivGt_3 (hPK : TypCond_2) (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.MatrixCondZModCond P Z w a y e p) :
    S.MatrixCondZModCond P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'
/-- 改写后证明矩阵的等式。 -/ private theorem matrixGt_47 (hPK : TypCond_2) (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.psIdl) {α γ : σ} (hαγ : α ≠ γ)
    (hlev : ∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l)
    (h : S.MatrixCondZModCond P Z w a y e p) : S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨topBot_4 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).mvPDvdEval _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr hlev]
  exact h E hE
/-- 分情况证明条件 TypCondCond_3。 -/ theorem isUnitCastMul : TypCondCond_3 := by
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

section -- P.M16096
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
/-- 借助整数运算证明 10000 ≤ U 等条件。 -/ private theorem addBound_236 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) : 10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have hQ1Aux : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := Nat.le_mul_of_pos_right _ hB
  have hmarkedImpl : 0 < Q ^ 100 := by positivity
  have hAlgebraMapMemA : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ hmarkedImpl
  have hOneLeMul_3 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have hParEq_2 : Q ≤ Q ^ 100 := le_self_pow hQ1Aux (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right hQ1Aux (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have bAux_3 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩
/-- 用线性估计证明 x ≤ z 等条件。 -/ private theorem xLePow_21 {J u v x z : ℝ} (hu : 0 < u) (hvAux : v ≤ u ^ 4) (hJA : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have hPow10 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ hPow10).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ hPow10, mul_comm J]
    exact mul_le_mul_of_nonneg_right hvAux hJA
  exact ⟨hx, by linarith, h1⟩
/-- 用线性估计证明 x ≤ z' 等条件。 -/ private theorem xLePow_24 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (hPowLeZ : 8 * x * u ^ 4 ≤ z) (hzWImpl : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) : x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have hz0Aux : 0 ≤ z := le_trans (by positivity) hPowLeZ
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg hz0Aux h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 := mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith
set_option maxRecDepth 8192 in
/-- 逐步推得条件 ArithAllDegreesFormCond_19。 -/ theorem depthSize_2 : ArithAllDegreesFormCond_19 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, hNLeQ, hV, hUt⟩ := hP.hLe_4
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨hJA, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, mvPowerSeriesPderiv_2, hrUImpl⟩ := addBound_236 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, hMulBound_27⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hOneEq_15 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hParEq : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hnuImpl : (n : ℝ) ≤ U := by exact_mod_cast hNLeQ.trans mvPowerSeriesPderiv_2
  have hruImpl : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hrUImpl
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have ht1Aux : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have cofNorm : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht1Aux
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := hOneEq_15.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.WidthExpThry.max5 n * 530 := by
    unfold E.WidthExpThry.max5
    omega
  have extAux_18 : t ^ 4 ≤ J := (pow_le_pow_right₀ ht1Aux hK).trans hKW
  have hMinGt_2 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have httAux : t ≤ t ^ 2 := le_self_pow₀ ht1Aux (by norm_num)
  have conjAux_14 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right (hMinGt_2.trans httAux) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := extAux_18
  have hJ0Aux : 0 ≤ J := le_trans (by positivity) conjAux_14
  have hVJ : J ≤ V * J := le_mul_of_one_le_left hJ0Aux (by linarith)
  have hPowEq_152 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have hLogEqPowNonneg : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have hPowEq_193 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1), 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧ V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r := mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [insertRange, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact xLePow_21 hu0 hV4 hJ0Aux le_rfl (by linarith)
    · exact xLePow_21 hu0 hV4 hJ0Aux (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ cofNorm (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := xLePow_24 (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact xLePow_21 hu0 hV4 hJ0Aux h1 h2
  · have hcard : (insertRange p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold insertRange
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => LiftData.cardMembership (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ cofNorm (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul hrUImpl hp₂
      omega
    have hcardA : ((insertRange p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have hprodA : 100 * (n : ℝ) * (insertRange p G.r (V * J) G.ℓ t).card ≤ 100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) hcardA (Nat.cast_nonneg _) (by positivity)
    have h6Aux : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have relIndexAux_2 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have addBd7 : t ≤ t ^ 3 := le_self_pow₀ ht1Aux (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M00467
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace TopBotCond_3
variable {𝒜 𝒜' : Type} [Fintype 𝒜']
/-- 给出 shift 的逐点定义。 -/ private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0
/-- 逐点验证 shift F (v + v') = shift F v + shift F v'。 -/ private theorem shiftEq_14 (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]
/-- 逐点验证 shift F (shift F v) = 0。 -/ private theorem shiftEqZero_2 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]
/-- 改写后证明和的等式。 -/ private theorem gEqInl (F : 𝒜' → 𝒜 → ℤ) : ValFinty fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [shiftEq_14]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := shiftEq_14 F (u - shift F u) (shift F u)
      rw [sub_add_cancel, shiftEqZero_2, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]
/-- 改写后证明像集的等式。 -/ private theorem dependsOnGtShift (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' hvAux
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [hvAux (.inr b) (by simp)]
  | inr b => rfl
/-- 证明 shift F v α = 0。 -/ private theorem shiftEqZero (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl
/-- 给出 |(shift F v α : ℝ)| 的上界。 -/ private theorem shiftLeAdd {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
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
/-- 改写后证明和的等式。 -/ private theorem shiftGt_2 [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, natDeg w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) : TopBotCond (fun v => v + shift F v) (inlInr_4 w w')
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
/-- 利用单调性证明 (L.N : ℝ) ≤ Real.exp L.x 等条件。 -/ private theorem cardBound_57 {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, primrecSuccPoly, hIsProbabilityMeasureEqUnfold, hValueNonneg_30, -, -⟩ := hL.arithmeticOrder
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hLogEq_149 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.real18 - L.x) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hValueNonneg_30])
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
/-- 分情况证明条件 TypCondCond_4。 -/ theorem topBot_8 : TypCondCond_4 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z hZImpl
  obtain ⟨isInt183, hByEq_110⟩ := cardBound_57 hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x := (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans isInt183
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ hByEq_110
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : sgEquiv, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, saMvP (submodAux_21 g Z) (eNNRealId φ Z) L.π ∧ TopBotCond φ (inlInr_4 w w')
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

section -- P.M78033
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes DependsMes)
open Arithmetic.G (InrD mat2)
/-- 改写后证明 LocMes V w 0。 -/ private theorem leOfEq {β : Type} [Fintype β] {V : β → sm16} {w : β → ℝ} {I : Finset MAI}
    (h : DependsMes V w I) : LocMes V w 0 := ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩
/-- 化简后得到 LocMes (Sum.elim U V) (Sum.elim u v) 0。 -/
private theorem elimAux_156 {α β : Type} [Fintype α] [Fintype β] {U : α → sm16} {V : β → sm16} {u : α → ℝ} {v : β → ℝ}
    {I I' : Finset MAI} (hU : LocMes U u 0) (logDetGt : ∀ a, DependsOn (U a) (I : Set MAI)) (hV : DependsMes V v I')
    (disjointSpan : Disjoint I I') : LocMes (Sum.elim U V) (Sum.elim u v) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, derivationDetLaw, -⟩ := Arithmetic.E.arithmeticElimInr
  simpa using derivationDetLaw U u 0 0 V (fun _ _ => 0) v (fun _ => 0) I I' hV disjointSpan (fun _ _ _ _ => rfl) logDetGt hU
    (fun _ => le_rfl) (by simp [APF.ResGeo.eventProb])
/-- 分情况证明条件 DepCondHeightTransferCond_2。 -/ theorem varArithDep_6 : DepCondHeightTransferCond_2 := by
  intro liouvilleAux liouvilleAux_45 liouvilleAux_26 exMatDiagonal A n ι _ _ K dep τ hstdImpl hshapeImpl
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureEq, -⟩ := Arithmetic.E.arithmeticElimInr
  have bGt := liouvilleAux K dep τ hstdImpl.num hshapeImpl
  obtain ⟨sinA, I₀, -, hadmissible⟩ := boxMeasureEq (∅ : Finset MAI) (K.filterAux_4 (logLeRk2 K dep τ))
  obtain ⟨hDepInl, I₁, d₁, hIndepEqMono⟩ := boxMeasureEq I₀ fun x : DepMatrixCarrier K dep => K.filterAux_4 (logLeRk2 K dep τ) (.inl x, ∅)
  obtain ⟨hHdisjDep, I₂, d₂, ratFunc_85⟩ := boxMeasureEq (I₀ ∪ I₁) fun x : mat2 dep => K.filterAux_4 (logLeRk2 K dep τ) (.inr x, ∅)
  have left : ∀ {V : sm16} {I : Finset MAI} (J : Finset MAI), DependsOn V (I : Set MAI) →
      DependsOn V ((I ∪ J : Finset MAI) : Set MAI) := fun _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have right : ∀ {V : sm16} (I : Finset MAI) {J : Finset MAI}, DependsOn V (J : Set MAI) →
      DependsOn V ((I ∪ J : Finset MAI) : Set MAI) := fun _ _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hDepEq_8 := elimAux_156 (elimAux_156 (leOfEq hadmissible) hadmissible.1 hIndepEqMono d₁)
    (Sum.rec (fun l => left I₁ (hadmissible.1 l)) fun x => right I₀ (hIndepEqMono.1 x)) ratFunc_85 d₂
  let e : toLexA K dep × K.C → (toLexA K dep × K.C ⊕ DepMatrixCarrier K dep) ⊕ mat2 dep := fun l =>
    if l.2 = ∅ then Sum.map Sum.inr id l.1 else .inl (.inl l)
  have he : Function.Injective e := Function.LeftInverse.injective
    (g := Sum.elim (Sum.elim id fun x => (.inl x, ∅)) fun x => (.inr x, ∅)) (by
      rintro ⟨x | x, c⟩ <;> by_cases hc : c = ∅ <;> simp [e, hc])
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = Sum.elim (Sum.elim sinA hDepInl) hHdisjDep ∘ e := ⟨_, rfl⟩
  have elimAux_171 : LocMes Z (K.filterAux_4 (logLeRk2 K dep τ)) 0 := by
    convert unfoldMeasure _ _ _ hDepEq_8 ⟨e, he⟩ using 1
    funext ⟨x, c⟩
    rcases x with x | x <;> by_cases hc : c = ∅ <;> simp [e, hc]
  have zMod_16 : ∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set MAI) := fun x c hc => by simpa [hZImpl, e, hc] using hadmissible.1 (x, c)
  have detLaw : ∀ x, DependsOn (Z (.inl x, ∅)) (I₁ : Set MAI) := fun x => by simpa [hZImpl, e] using hIndepEqMono.1 x
  have sumSubDistribSubEqAddNegGt : ∀ x, DependsOn (Z (.inr x, ∅)) (I₂ : Set MAI) := fun x => by simpa [hZImpl, e] using ratFunc_85.1 x
  have hElimEq_7 : LocMes (Z ∘ Prod.map Sum.inl id) (K.filterAux_4 (logLeRk2 K dep τ ∘ Sum.inl)) 0 :=
    unfoldMeasure _ _ _ elimAux_171 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hElimEq_9 : LocMes (Z ∘ Prod.map (algMap K dep τ) id) (K.filterAux_4 (logLeRk2 K dep τ ∘ algMap K dep τ)) 0 :=
    unfoldMeasure _ _ _ elimAux_171 ⟨Prod.map (algMap K dep τ) id, bGt.injectiveAux_2.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := liouvilleAux_45 K hstdImpl (Z ∘ Prod.map Sum.inl id) (logLeRk2 K dep τ ∘ Sum.inl) (rangeInclusionDep K dep τ)
    hElimEq_7 (fun x => (bGt.size (.inl x)).1) bGt.card.2.1 bGt.sum.1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := liouvilleAux_45 K hstdImpl Z (logLeRk2 K dep τ) (depAux_5 K dep τ) elimAux_171
    (fun x => (bGt.size x).1) bGt.card.1 bGt.sum.2.1
  have hIntEq_2 : ∀ α : mat2 dep, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) ((logLeRk2 K dep τ ∘ algMap K dep τ) α) := fun α => by
    rw [← bGt.kind.2 α]
    exact (bGt.size _).1
  choose Θ hΘ using fun ω => liouvilleAux_45 K hstdImpl (Z ∘ Prod.map (algMap K dep τ) id) (logLeRk2 K dep τ ∘ algMap K dep τ)
    (polyMvP K dep τ ω) hElimEq_9 hIntEq_2 bGt.card.2.2 (bGt.sum.2.2 ω)
  have ha0 : ∀ x : toLexA K dep × Fin n, x.1 ∉ Set.range Sum.inl → aevalEqCoeff K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hDep10 : K.ssrMvP Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ (K.erA 60) 100 1 :=
    liouvilleAux_26 K hstdImpl.num Sum.inl Z _ _ _ _ _ _ elimAux_171.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  obtain ⟨U, h, comapBdL, hU⟩ := exMatDiagonal K hstdImpl.num Z (logLeRk2 K dep τ) I₀ (I₁ ∪ I₂) (aevalEqCoeff K dep τ) y₀ elimAux_171 bGt.card.1
    (Finset.disjoint_union_right.2 ⟨d₁, (Finset.disjoint_union_left.1 d₂).1⟩) zMod_16
    (Sum.rec (fun x => left I₂ (detLaw x)) fun x => right I₁ (sumSubDistribSubEqAddNegGt x)) hDep10
  exact ⟨{
    I₀ := I₀
    I := I₀ ∪ I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjointSpan := d₂
    dependsOnInl := fun x c => if hc : c = ∅ then hc ▸ right I₀ (detLaw x) else left I₁ (zMod_16 _ c hc)
    dependsOnInr := sumSubDistribSubEqAddNegGt
    side := ⟨Finset.subset_union_left, zMod_16, comapBdL⟩
    hElimGt := elimAux_171
    depFilter := hElimEq_9
    inlDep := hy₀
    depAux_9 := hDep10
    toPDet := ⟨hFilterGt, hyp⟩
    depMatrix := fun ω => (hΘ ω).2.1
    depAux_16 := fun ω => liouvilleAux_26 K hstdImpl.num (algMap K dep τ) Z _ _ _ _ _ _ elimAux_171.1 bGt.injectiveAux_2
      bGt.kind.2 (bGt.hDepEq ω).1 (bGt.hDepEq ω).2 (hΘ ω).2.1
    exMatDiagonal := hU }⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M28056
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
/-- 选取 y 使 A.IsFinGenerated y。 -/ private theorem matrixLeAffineHeight (hR : DepCond_3) (hG : DepCond_5) (hK' : StdSubmodCond) (arithmeticCond_166 : ArithCond_7)
    (hB : SubmodCardCond_5) (hD : FamDistCond) {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hK : K.Std)
    (hS : DepTauDep K dep τ) (s t : InrD dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.IsFinGenerated y ∧ K.SmSmH2 y ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) y (K.erA 60) 100 1 ∧
      A.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      A.logAux_2 a.q a.Λ y ≤ 2 * K.erA 9 * K.lam * K.J := by
  have hN := hK.num
  have injectiveAlgebraMap_25 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).depAux_13 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.starPos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.powLeF (by norm_num)
  obtain ⟨y, hFilterGt, hrp, affineHeightFinsupp⟩ := hK' K hK a.F a.wittVec4 (G.wt dep s t) a.hElimGt
    (fun α => (a.size α).1) injectiveAlgebraMap_25.card.2.2 hsum
  have hfam : K.S.FamA a.F ((10 : ℕ) * K.π) := ((hB K hN).2 a.F a.wittVec4 a.hElimGt injectiveAlgebraMap_25.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have sqrtLog_7 := (hD K hN a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.erA 60) (K.erA 60)
    100 100 1 1 hfam hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.powBoundAux_13 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hrpImpl : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.erA 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (arithmeticCond_166 K hN a.F (K.mvPIffEval (mat2 dep))).mono _ y _ _ _ _ _ _ hrp (hN.powLeLeOneInvPosLe (by norm_num))
      (by norm_num) (hN.oneLePow 10)
  have hSphereMem := a.mvP4 1 s t y one_pos hst hrpImpl
  simp only [Nat.cast_one, one_mul] at hSphereMem
  have relIndexAux_2 : K.erA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hlam : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.leTransOnePosLe, hN.lamStrictBd]
  have hLamEq_23 : K.erA 60 * K.lam * K.J ≤ K.erA 9 * K.lam * K.J := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.lamStrictBd.le) hN.valuePos_3.le
  refine ⟨y, hrp.1.1, hFilterGt, hrp, affineHeightFinsupp, ?_, ?_⟩
  · have := (abs_le.1 sqrtLog_7).2
    linarith
  · unfold SmMask.logAux_2
    linarith
/-- 分情况证明条件 DepCondCond_20。 -/ theorem hKDep : DepCondCond_20 := by
  intro hR hG hK' arithmeticCond_166 hB hD hyAux_3 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : InrD dep → ℝ≥0, ∃ y : A.M.F, A.IsFinGenerated y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.SmSmH2 y ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) y (K.erA 60) 100 1 ∧
      A.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      A.logAux_2 a.q a.Λ y ≤ 2 * K.erA 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := matrixLeAffineHeight hR hG hK' arithmeticCond_166 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hyAux_3 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : InrD dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧ (l : ℝ) ≤ b * K.sig + 2 * K.erA 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erA 4 * K.J) ≤ A.poly2 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.oneBound_7 (i := 4) (by norm_num)
      linarith
  choose subMemL hDep subMembership_52 subMembership_53 using hl
  exact ⟨⟨x, subMemL, hxf, hxr, fun s t b => ⟨hDep s t b, subMembership_52 s t b⟩, subMembership_53⟩⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M84914
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 给出 RLat.rkDist (a ⊔ a') (b ⊔ b') 的上界。 -/ private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    RLat.rkDist (a ⊔ a') (b ⊔ b') ≤ RLat.rkDist a b + RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [RLat.relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), RLat.relLeAddLe2 a b a']
/-- 给出 RLat.rkDist (a ⊓ a') (b ⊓ b') 的上界。 -/ private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    RLat.rkDist (a ⊓ a') (b ⊓ b') ≤ RLat.rkDist a b + RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [RLat.relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), RLat.relLeAddLe a b a']
set_option maxRecDepth 4096 in
/-- 逐步推得 2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ。 -/ private theorem powBoundAux_309 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) : 2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hMaxEqLeMaxLeft : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.valuePos_12
  have hq := hK.powBd2 60
  have h9Aux := hK.powLeF (i := 9) (j := 20) (by norm_num)
  have hLeIffValLeVal := (hK.powBd2 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.powLeMul_9
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.valueNonneg_10
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have e3A : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have e4 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3A hq.le).trans e2
set_option maxRecDepth 4096 in
/-- 逐步推得条件 DepCondCond_19。 -/ theorem varArithDep_9 : DepCondCond_19 := by
  intro finishAux A n ι _ _ K dep τ a hK _ T T' U U' ϱ real38 c c' hT
  have algMapGt := finishAux K.S
  obtain ⟨hTMembership_2, natLeIffEqZeroCoeffEq, addMembership⟩ := hT
  have hD := hK.valuePos_12
  have hμ := hK.valueNonneg_10
  refine ⟨fun hLamBd3 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨hTMembership_2, natLeIffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      algMapGt.mono addMembership (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans hLamBd3⟩
  obtain ⟨hHTAux_2, hHTAux_3, hHTAux⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, hBsupBGt⟩ := K.S.bGt.box.sup T T' hTMembership_2 hHTAux_2
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.powBd2 60
    positivity
  have hX : 4 - A.idlEqP T - A.idlEqP T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have hcountA := powBoundAux_309 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.idlEqP T - A.idlEqP T') / (1 / (K.Q : ℝ) ^ 60) ≤ ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have hAndEq_2 := algMapGt.and (algMapGt.and addMembership hHTAux) (algMapGt.hMulGt bsup hsum hε)
  have hAndEq := algMapGt.and (algMapGt.and addMembership hHTAux) (algMapGt.hMulGt hBsupBGt hsum hε)
  refine ⟨⟨SmMask.smsSup hTMembership_2 hHTAux_2, ?_, algMapGt.mono hAndEq_2 count fun P _ hP E hE => ?_⟩,
    ⟨SmMask.smsInf hTMembership_2 hHTAux_2, ?_, algMapGt.mono hAndEq count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [addBd39 (A.polyE P T) (A.polyE P T') (U P E) (U' P E), RLat.relBd4 (A.polyE P (T ⊔ T')) (A.polyE P T ⊔ A.polyE P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [addBd31 (A.polyE P T) (A.polyE P T') (U P E) (U' P E), RLat.relBd4 (A.polyE P (T ⊓ T')) (A.polyE P T ⊓ A.polyE P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M25072
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
namespace DepCond_9
/-- 逐步推得 radius (L2F.ofLatEl T).negShift ≤ 1。 -/ theorem oneBound_65 (A : SmMask) (T : A.M.Sub Unit) : radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ := L2F.rBd2 hm (L2F.ofLatEl T)
  have h₂ : radius (L2F.ofLatEl T) ^ 2 ≤ 1 := (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valNN _)).1 h₂)
/-- 逐步推得 ExpLogCond K a.q a.PrimrecConstCond 2 z。 -/ theorem mulLeMulOfNonnegRight_3 {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) {z : ι → K.C → ℤ} (hz : a.IntLog z) : ExpLogCond K a.q a.PrimrecConstCond 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
end DepCond_9
open DepCond_9
/-- 清除分母后证明条件 DepCondCond_18。 -/ theorem depBGt : DepCondCond_18 := by
  intro finishAux_2 arithmeticCond liouvilleAux_6 liouvilleAux_10 A n ι _ _ K dep τ a hK hS V z x hz hx htLeRk
  have bGt := arithmeticCond K hK
  have existsUnivEqConvLhs := finishAux_2 K.S a.F
  obtain ⟨injectiveWord, hdegAux, hLevelFrame⟩ := liouvilleAux_10 a hK hS V x hx htLeRk
  have hEvalEq_23 : K.SubmodSubmodCondCond (((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) :=
    (bGt.ind 1 _ 0 injectiveWord hdegAux hK.matrixZModEqPow (bGt.mono 0 1 0 bGt.zero zero_le_one)).1
  have algMap147 := bGt.mv (a.mv z)⁻¹ _ hEvalEq_23.1
  have hmid := algMap147.2.2.2.2 hEvalEq_23
  have hinv := ((liouvilleAux_6 K).2 dep z 0).2.2.1
  have carrier18 := ((liouvilleAux_6 K).2 dep (-z) 0).2.2.2.1.1
  have hIndepEq_12 : K.S.NatDegreeBddDegreeCond_2 a.F (((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    existsUnivEqConvLhs.mono _ _ _ _ _ _ _ (hLevelFrame 1) le_rfl (by linarith [hK.arithmeticOrder.1])
      (mul_le_mul_of_nonneg_right (hK.relLe (by norm_num)) hK.valueNonneg_10)
  have hsh := existsUnivEqConvLhs.move (matrixDep_3 K dep z) (matrixDep_3 K dep (-z)) (a.mv z) _ _ _ _ _ a.hElimGt.1
    (a.submodMatrixDep z (mulLeMulOfNonnegRight_3 a hz)) carrier18 hinv hIndepEq_12
  have htop := a.top _ _ hmid (by positivity) hsh
  have hvol : (A.natNeEval2 a.q).intE (a.mv z • a.Λ) = 0 := (A.intE3 a.q (a.mv z) a.Λ).1.trans a.intE
  have h₃ := K.S.bGt.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.bGt.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.matDep2 z (x.eval V.val) = -A.logAux_2 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) := by
    rw [← h₁]
    simp [DepPrimesMatrixDepData.matDep2]
  have hn : radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)).negShift ≤ 1 := by
    rw [algMap147.2.1, L2F.eqNeSimpEq, val3]
    simpa using oneBound_65 A (x.eval V.val)
  have hJA := hK.valuePos_3
  have e₁ : K.erA 10 * K.J * radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)).negShift ≤
      K.erA 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.valPos4 10).le hJA.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.erA 4 * K.J := by
    have := hK.powBd2 15
    have := hK.powBd2 4
    simp only [RealDep.erA, RealDep.lam, Nat.cast_one]
    field_simp
  have e₃ : K.erA 10 + K.erA 4 + K.erA 40 ≤ K.erA 2 := by
    linarith [hK.powLeLeOneInvPosLe (i := 3) (j := 10) (by norm_num), hK.powLeLeOneInvPosLe (i := 3) (j := 4) (by norm_num),
      hK.powLeLeOneInvPosLe (i := 3) (j := 40) (by norm_num), hK.mulBoundAux_6 (i := 2) (j := 3) (by norm_num), hK.valPos4 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJA.le
  rw [hΨ]
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M34027
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits RMA
/-- 求出 A.toGsGeo.actFil g (L2F.ofLatEl T) 的等价表达式。 -/ private theorem cardPosEq_2 {A : SmMask} (g : sgEquiv) (T : A.M.Sub Unit) :
    A.toGsGeo.actFil g (L2F.ofLatEl T) = L2F.ofLatEl (A.cardPos2 g T) := by
  refine L2F.ext (funext fun a => ?_)
  rw [A.toGsGeo.stepEqAct]
  simp only [L2F.stepEqBot2]
  split_ifs <;> simp [SmMask.cardPos2]
/-- 求出 A.toGsGeo.actFil g y.negShift 的等价表达式。 -/ private theorem natAbsEq {A : SmMask} (g : sgEquiv) (y : A.M.F) :
    A.toGsGeo.actFil g y.negShift = (A.toGsGeo.actFil g y).negShift := by
  show A.toGsGeo.actFil g (y.shift (-y.mom1)) = (A.toGsGeo.actFil g y).shift (-(A.toGsGeo.actFil g y).mom1)
  rw [A.toGsGeo.natAbs3, A.toGsGeo.sgMatEq]
/-- 改写后证明 A.cardPos2 g (A.cardPos2 g⁻¹ S) = S。 -/ private theorem sEq_38 {A : SmMask} (g : sgEquiv) (S : A.M.Sub Unit) : A.cardPos2 g (A.cardPos2 g⁻¹ S) = S := by
  simp only [SmMask.cardPos2]
  rw [← A.arActA.mul g g⁻¹ Unit S, mul_inv_cancel, A.arActA.one]
/-- 用线性估计证明条件 DepCondHeightTransferCond_7。 -/ theorem hxSub : DepCondHeightTransferCond_7 := by
  intro A C J c toFunFinsupp eL eg q Λ p g x x' S K domDeg hS hK hp hJA hc hx' hU hL hg
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have ext4 : A.cardPos2 g (A.cardPos2 g⁻¹ S) = S := sEq_38 g S
  have hArithActionEq_2 : A.SubBotBotCases (A.cardPos2 g⁻¹ S) := hS.arActA g⁻¹
  have univPiFinset := (domDeg.fromColsBound q p S K hS hK).2
  have hInlEq_22 := hU (S ⊔ K) (Or.inl rfl)
  have hInrEq_27 := hU (S ⊓ K) (Or.inr rfl)
  have hXEq_3 := hL K
  have hCardPosEq := hL (A.cardPos2 g⁻¹ S)
  have hEvalEqEq_3 := (domDeg.inv q g p).1 _ hArithActionEq_2
  have hEvalEqEq_2 := (domDeg.inv q g Λ).1 _ hArithActionEq_2
  rw [ext4] at hEvalEqEq_3 hEvalEqEq_2
  have hgp : (A.natNeEval2 q).intE (g • p) = 0 := by rw [(A.intE3 q g p).1]; exact hp
  have t2 := (domDeg.evalBd q (g • p) p hgp hp).1 S
  have hCLeMax := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, cPair (L2F.ofLatEl T).negShift x.negShift = cPair (L2F.ofLatEl T) x - val T * x.mom1 := fun T => by
    rw [L2F.matE23 hm, L2F.matIdEq]
  have hMatrixEq_30 : cPair (L2F.ofLatEl (A.cardPos2 g⁻¹ S)).negShift x.negShift = cPair (L2F.ofLatEl S) (g • x) - val S * x.mom1 := by
    rw [← A.toGsGeo.mat34 g, natAbsEq, natAbsEq, cardPosEq_2, ext4, L2F.matE23 hm, L2F.matIdEq, A.toGsGeo.sgMatEq]
    rfl
  have existsDerivation_6 := L2F.matLeMul2 (le_sup_right : K ≤ S ⊔ K) hc
  have matrixMembership_6 := L2F.mulLeMat2 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := matLeDist (L2F.ofLatEl S) x' x
  have n2A := matLeDist (L2F.ofLatEl (S ⊓ K)) x x'
  have toNNRealSubm := matLeDist (L2F.ofLatEl S) x (g • x)
  have b1A := APF.ResGeo.ExpectConst.oneBd3 hm S
  have b2A := APF.ResGeo.ExpectConst.oneBd3 hm (S ⊓ K)
  have d1 : radius (L2F.ofLatEl S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have d2 : radius (L2F.ofLatEl (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg b2A
  have d3 : radius (L2F.ofLatEl S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have hmodAux : val (S ⊔ K) * x.mom1 + val (S ⊓ K) * x.mom1 = val S * x.mom1 + val K * x.mom1 := by
    rw [← add_mul, ← add_mul, RLat.val_sup_add_val_inf]
  have hrel := RLat.relEqSub2 S K
  have hB : cPair (L2F.ofLatEl (S ⊔ K)).negShift x.negShift + cPair (L2F.ofLatEl (S ⊓ K)).negShift x.negShift - cPair (L2F.ofLatEl K).negShift x.negShift -
      cPair (L2F.ofLatEl (A.cardPos2 g⁻¹ S)).negShift x.negShift ≤ c * RLat.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hMatrixEq_30, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hJA
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M91878
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (saMvP submodAux_21)
namespace DepPrimesCond_5
/-- 给出 c * R * Real.log (2 * R) 的上界。 -/ theorem logLePow_20 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have diffExp : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left diffExp hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring
end DepPrimesCond_5
set_option maxRecDepth 8192 in
/-- 逐点验证条件 DepCondCond_17。 -/ theorem varArithLattice : DepCondCond_17 := by
  intro lattice denDom A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.natNeEval2 q).intE (R.mvPEqEval q m) = 0 := ((A.natNeEval2 q).intgIdL _ 0).2.1
  have domDeg := K.S.bGt.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := domDeg.box q (R.mvPEqEval q m) y z K.S.ratFuncSubmodule hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := DepPrimesCond_5.logLePow_20 K.S.bGt.nonneg K.S.one_le
    have hmgAux := hK.lamBinEnt
    simp only [SubRead.lamBinEnt] at hmgAux
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hEval4⟩ := hg
    have hZImpl : submodAux_21 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => ResGeo.Renaming.zId2 hEval4 hdisj.symm (R.dependsOnInl x.1 x.2)
    have edgeAux_6 : saMvP (submodAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [hZImpl]
      have h0 : saMvP (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [saMvP, ResGeo.eventProb]
      exact h0.trans hK.arithmeticOrder.1.le
    have hd := hfix g edgeAux_6
    have e1 := (domDeg.inv q g (g⁻¹ • R.mvPEqEval q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (domDeg.evalBd q (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m) ((A.intE3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m) = dist (g • R.mvPEqEval q m) (R.mvPEqEval q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have logAux_150 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ radius y.negShift := dist_nonneg
    have torsionPoints_2 : 0 ≤ K.erA 60 := (hK.valPos4 60).le
    have hMBound : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.powLeF (i := 0) (j := 13) (by norm_num)
      have hL := hK.powEq_14
      have hLp := hK.valuePos_8
      have hPowEqMulLeMulOfNonnegRight_6 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.logDetEqMax.1]
    have hstepA : Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m)) ≤ K.erA 60 * K.J * radius y.negShift := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (radius y.negShift * (m * (3 * K.erA 60))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) logAux_150
        _ = K.erA 60 * radius y.negShift * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.erA 60 * radius y.negShift * K.J := mul_le_mul_of_nonneg_left hMBound (mul_nonneg torsionPoints_2 hn)
        _ = K.erA 60 * K.J * radius y.negShift := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := denDom K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.valNonneg4 hy.1
    simp only [SmMask.logAux_2]
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M53927
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E.UFRep (SmLiftH)
open Arithmetic.G (InrD mat2)
/-- 化简后得到SmLiftH的等式。 -/ private theorem depGt_4 {ι : Type} {dep : ι → ℕ} :
    SmLiftH (fun β : InrD dep => ((β, false) : mat2 dep)) fun β => (β, true) := ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
/-- 分情况证明subMemL的比较关系。 -/ private theorem subMembershipGt {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : InrD dep → ℝ≥0)
    (ξ : ℝ≥0) (β : InrD dep) (hst : s β ≤ t β) (l : ℕ) : subMemL (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      subMemL (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold subMemL
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]
/-- 逐点验证条件 DepCondCond_11。 -/ theorem depMatrixDep : DepCondCond_11 := by
  intro arithmeticCond_166 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : matrixDep_4 K dep z' = matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.InrD.submatId β)) - K.val (z (G.InrD.submatId β)))
      (matrixDep_4 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [matrixDep_4, G.rkE, matrixAux_31]
      simp
      ring
    · simp [matrixDep_4, G.rkE, matrixAux_31]
  rw [hfr]
  refine ((arithmeticCond_166 K hK F (matrixDep_4 K dep z)).mvPDvdEval (fun β : InrD dep => ((β, false) : mat2 dep))
    (fun β => (β, true)) _ _ y e i m depGt_4 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (subMembershipGt s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M49024
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
/-- 验证高度转移时所需的连续性、概率估计、坐标表示和中点不等式。 -/ theorem evalEqPow : SchemeBranchSmoothCurveIntegralData where
  finishAux := monoAnd
  arithmeticAllDegreesForm_7 := logNonnegMulBound
  transfer := oneBoundBddDegree
  finishAux_9 := sumBound_35
  finishAux_4 := contMatrix
  finishAux_3 := arithmeticCont
  finishAux_6 := arithmeticPos_3
  finishAux_10 := isProbabilityMeasureUnfold
  finishAux_12 := hyHR
  finishAux_15 := hgoodHterm
  finishAux_8 := bGtRed
  finishAux_11 := topBot_6
  finishAux_2 := arithmeticRep
  midpoint := leTransSubNonneg
  finishAux_5 := hZMatrixCond
  finishAux_13 := triDistTriangle
  finishAux_14 := hzDivLeIff
  finishAux_16 := bGtCont
/-- 将素数计数、相依矩阵、坐标移动及分层提升的界组合成高度转移所需的第二组引理。 -/ theorem filter2 : BirationalData where
  finish := repLoc
  liouvilleAux_54 := aevalIffMono
  liouvilleAux_50 := transferFinish
  liouvilleAux_65 := housePoint
  liouvilleAux_70 := cardCond_10
  liouvilleAux_47 := finishHlift
  liouvilleAux_53 := basisFinrank_2
  codeEquivFin := mvPolyHo
  liouvilleAux_68 := matrixMulApply_4
  swapAt := isUnitCastMul
  liouvilleAux_58 := pointOrder
  hflatCharZero := topBot_8
  liouvilleAux_66 := topBot_11
  liouvilleAux_69 := houseMove_2
  liouvilleAux_31 := lawClose
  hMap_30 := housePoint_2
  liouvilleAux_64 := houseMove
  liouvilleAux_51 := sumBoundUnfold
  liouvilleAux_55 := houseBasic
  liouvilleAux_61 := leTransSize
  liouvilleAux_46 := valueNonnegLeTrans
  liouvilleAux_62 := sizeCastNonneg
  liouvilleAux_60 := sizeAux_8
  liouvilleAux_79 := sizeAux_13
  liouvilleAux_56 := hcardPowBound
  depInd := depInd
  existsDisjointRenaming := existsDisjointRenaming
  liouvilleAux_81 := levelFree
  liouvilleAux_82 := exchangeInd
  liouvilleAux_80 := submodSizeMono
  liouvilleAux_83 := keepHa
  arithmeticCond := transferAux
  liouvilleAux_2 := transferPoint
  liouvilleAux_6 := depInt
  liouvilleAux_26 := hzeroHrows
  liouvilleAux_9 := depMatrixDep
  liouvilleAux_5 := submodCard_6
  liouvilleAux_3 := hyHi
  liouvilleAux_13 := varArithHComp
  liouvilleAux_45 := hsizeHcard_2
  liouvilleAux_29 := fibreHframe
  liouvilleAux_17 := varArithVar
  liouvilleAux_67 := transferArith
  exMatDiagonal := hsizeHcard
  upperBound := hdistLog
  linearIndependentFintypeCardLe := hxSub
  liouvilleAux := depAux_33
  liouvilleAux_38 := depDepEq_2
  liouvilleAux_4 := depPderivGt
  liouvilleAux_12 := depInjective
  liouvilleAux_41 := varArithDep_6
  pointRep := varArithDep_2
  liouvilleAux_14 := depHshape
  liouvilleAux_15 := depLoc
  liouvilleAux_11 := varArithDep_4
  denDom := midpointGram
  liouvilleAux_16 := varArithLattice
  liouvilleAux_40 := depUnfold
  liouvilleAux_42 := depOneLt
  liouvilleAux_36 := depHComp
  liouvilleAux_34 := varArithDep_3
  liouvilleAux_39 := depLeTrans
  liouvilleAux_37 := varArithDep
  liouvilleAux_32 := hframeDep
  liouvilleAux_19 := depMvPoly
  liouvilleAux_33 := varArithDep_7
  liouvilleAux_22 := hKDep
  liouvilleAux_20 := depVar
  liouvilleAux_35 := varArithDep_9
  liouvilleAux_8 := boxOps
  liouvilleAux_7 := depSubgroupEquiv
  liouvilleAux_10 := fixDep
  liouvilleAux_21 := depMatrix_3
  corner := depMatrix_2
  liouvilleAux_23 := depBGt
  liouvilleAux_27 := varArithDep_5
  congruence := varArithDep_8
  liouville := cornerDep
  reduction := varHouse
  liouvilleAux_28 := cardLtOfLtOfLe
  othersAux := oneLtOnePos
  liouvilleAux_24 := hshapeEquivFin
  liouvilleAux_25 := depZMod
  liouvilleAux_43 := congruenceLiouville
  liouvilleAux_52 := transLeArith
  liouvilleAux_18 := depthSize_2
  liouvilleAux_30 := hQPowLePowLeft
  liouvilleAux_57 := hcardPar
  liouvilleAux_63 := dsimpPar
  liouvilleAux_49 := hcountPar
  liouvilleAux_48 := hcardPar_2
  liouvilleAux_59 := parAux_8
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

section -- P.M10077
namespace Arithmetic.Flat
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 把二元高斯模型、盒子估计、素数提升、迹对偶基及剩余模的实现代入高度转移定理，再转为统一消失估计。 -/
theorem boundedDegreeResRed (ring : ArithAllDegreesFormCond_7) (mvPolyNorm : NumFieldDifferentIdealCond) (frame : NumFieldFinrankCond_75) (basis : NormedAddCommGroupInnerProduct_5)
    (finishAux_19 : NumFieldIndicatorEq) (evalEqPow : BddDegA.SchemeBranchSmoothCurveIntegralData) (filter2 : BddDegA.BirationalData) : UniformVanishingBound :=
  constantTupleOver ring fun F _ _ T s m J hyp one hJA =>
    BddDegA.transferHeightTransfer (resRed_2 (G.nonempty_binaryGaussianModel.elim nonempbinModel)) BddDegA.frobBGtSubAnti ColumnAxioms.measureBox
      (primeLift arithmeticAllDegreesForm_13 linearMapCharpolyMonic) ring mvPolyNorm frame basis finishAux_19 (arithmeticAllDegreesForm_16 ModuleRealization.arithmeticAllDegreesForm_15)
      evalEqPow filter2 F T s m J hyp one (SlopeReduction.logIff.1 hJA)
end Arithmetic.Flat
end

section -- P.M97438
namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 利用整环、不同理想与迹对偶标架，配合基和对偶估计满足高度转移所需的条件。 -/
theorem frameUpperLower (ring : ArithAllDegreesFormCond_7) (mvPolyNorm : NumFieldDifferentIdealCond) (frame : NumFieldFinrankCond_75) : UniformVanishingBound :=
  boundedDegreeResRed ring mvPolyNorm frame
    (upperLower succNormBound isLtLeDef logGramSchmidt clogLePowClog) dualValue
    BddDegA.evalEqPow BddDegA.filter2
/-- 取深度 n=2，结合分式理想的逼近与局部消失条件得到中间界。用系数估计和指数的单调性推出显式界。 -/
theorem slopeTwoFromVanishing (maxAux_9 : UniformVanishingBound) (h : ConductorElementArchElementData) (s : SlopeTwoReduction.BirationalData) :
    SlopeTwoWith SlopeTwoReduction.slopeTwoCoefficient (AllDegreesForm.SlopeReduction.maxConstantFamily 2) ∧ SlopeTwoExplicit :=
  have named := SlopeTwoReduction.slopeTwoFromLocalBounds h s hnormUnits hnormValuePos huFractionalIdeal (B := transferThreshold 2) (by decide)
    fun a ha => maxAux_9 2 a two_pos ha
  ⟨named, SlopeTwoReduction.slopeTwoExplicit named⟩
end Arithmetic.Flat
end

section -- P.M21881
namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm
/-- 将整环上的求值公式、不同理想条件及迹对偶标架代入统一的数域估计。 -/ theorem uniformVanishingBound : UniformVanishingBound :=
  frameUpperLower aevalCEqIntCast (mvPolyMvPoly_3 ringOfIntegersBasis_2 eqZeroOrPosAbsurd) finrankFinrankPos_18
/-- 取合取式的第一项，得到含辅助常数函数的斜率二不等式。 -/
theorem slopeTwoIntermediate : SlopeTwoWith SlopeTwoReduction.slopeTwoCoefficient (AllDegreesForm.SlopeReduction.maxConstantFamily 2) :=
  (slopeTwoFromVanishing uniformVanishingBound conductorElement SlopeTwoReduction.localToGlobalData).1
/-- 取显式界这一项。它正是全次数相对 abc 原陈述中所需的第一个合取项。 -/
theorem slopeTwoExplicit : SlopeTwoExplicit := (slopeTwoFromVanishing uniformVanishingBound conductorElement SlopeTwoReduction.localToGlobalData).2
end Arithmetic.Flat
end
