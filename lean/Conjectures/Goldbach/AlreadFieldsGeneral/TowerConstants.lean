import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps10
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps5
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps8
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics4
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations6
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations7

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M14689 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_69
section Weights
variable {n : ℕ} {σ : Type} [DecidableEq σ]
/-- 按条件分段定义extIffAux_3。 -/
def extIffAux_3 (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0
/-- 以求和定义extIffAux_2。 -/
def extIffAux_2 [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT σ n κ x y * b y
/-- 以求和定义minAux_9。 -/
def minAux_9 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)
/-- 化简后证明和式恒等式。 -/
theorem addEq_223 [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    extIffAux_2 κ a (b + b') = extIffAux_2 κ a b + extIffAux_2 κ a b' := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 整理多项式得和式恒等式。 -/
theorem addEq_605 [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    extIffAux_2 κ (θ • b + r) e = θ * extIffAux_2 κ b e + extIffAux_2 κ r e := by
  simp only [extIffAux_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      (add_mul),
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- 整理多项式得extIffAux_2恒等式。 -/
theorem applyIteNNRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    extIffAux_2 κ r (extIffAux_3 q) = κ * minAux_9 r q.1 q.2 := by
  simp only [extIffAux_2, extIffAux_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [minAux_9, Ultralimits.cardEqT, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [Ultralimits.cardEqT, hρ]
  · simp
omit [DecidableEq σ] in
/-- 化简后证明minAux_9恒等式。 -/
theorem minEqSubMembership (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    minAux_9 r ρ 0 = (subMemL (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [minAux_9, subMemL]
omit [DecidableEq σ] in
/-- 分情形证明和式恒等式。 -/
theorem minEq_6 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    minAux_9 r ρ (k + 1) = minAux_9 r ρ k + (subMemL (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [minAux_9, subMemL, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1),
        min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring
/-- 逐点验证Fin恒等式。 -/
theorem extIffEq_2 (α γ : σ) (h : 0 < n) :
    arithAllDegreesForm_8 α γ (⟨0, h⟩ : Fin n) = extIffAux_3 (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [arithAllDegreesForm_8, extIffAux_3, Fin.ext_iff]
/-- 分情形证明和式恒等式。 -/
theorem addEq_402 {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    arithAllDegreesForm_8 α γ (⟨k + 1, h⟩ : Fin n) =
        extIffAux_3 (α, ⟨k + 1, h⟩) + extIffAux_3 (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [arithAllDegreesForm_8, extIffAux_3, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [arithAllDegreesForm_8, extIffAux_3, Fin.ext_iff, hl]
    · simp [arithAllDegreesForm_8, extIffAux_3, hl, hl']
/-- 整理多项式得extIffAux_2恒等式。 -/
theorem nNRealToRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ)
    (j : Fin n)
    (hj : subMemL (fun i => r (α, i)) j = subMemL (fun i => r (γ, i)) j) :
    extIffAux_2 κ r (arithAllDegreesForm_8 α γ j) = extIffAux_2 κ r (arithAllDegreesForm_8 γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [extIffEq_2, extIffEq_2, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minEqSubMembership]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [addEq_402 hαγ, addEq_402 hαγ.symm, addEq_223, addEq_223,
      applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minEq_6]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring
/-- 改写后证明subMemL恒等式。 -/
theorem subMembershipEq_34 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithAllDegreesForm_8 α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [arithAllDegreesForm_8, hαγ, hi]) (by simp)]
  simp [arithAllDegreesForm_8]
/-- 由整数约束推出subMemL恒等式。 -/
theorem subMembershipEqAdd_4 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithAllDegreesForm_8 α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold subMemL
  cases k with
  | zero => simp [arithAllDegreesForm_8, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [arithAllDegreesForm_8, hαγ.symm]
      omega) (by simp)]
    simp [arithAllDegreesForm_8, hαγ.symm]
/-- 化简后证明乘积恒等式。 -/
theorem subMembershipEq_22 (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    subMemL (fun i => θ * f i + g i) m = θ * subMemL f m + subMemL g m := by
  simp only [subMemL, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
/-- 分情形证明subMemL恒等式。 -/
theorem subMembershipEq_13 (f : Fin n → ℝ≥0) (i : Fin n) : subMemL f i = f i + subMemL f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvAux : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMemL, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-- 分情形证明所需的θ存在。 -/
theorem subMembershipEq_21 {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : SubMem (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • arithAllDegreesForm_8 X Y j + r ∧
      (∀ m, subMemL (fun i => r (Y, i)) m ≤ subMemL (fun i => r (X, i)) m) ∧
      subMemL (fun i => r (X, i)) j = subMemL (fun i => r (Y, i)) j := by
  set e := arithAllDegreesForm_8 X Y j with he
  set θ : ℝ≥0 := subMemL (fun i => a (X, i)) j - subMemL (fun i => a (Y, i)) j with hθ
  have hToNNRealEqNNReal : (θ : ℝ) = subMemL (fun i => a (X, i)) j - subMemL (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, arithAllDegreesForm_8]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := subMembershipEq_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Aux := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Aux ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := subMembershipEq_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Aux := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Aux ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have hlev : ∀ ρ m, (subMemL (fun i => a (ρ, i)) m : ℝ) =
      θ * subMemL (fun i => e (ρ, i)) m + subMemL (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := subMembershipEq_22 θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) :=
        funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := hlev X m
    have h2 := hlev Y m
    rw [he, subMembershipEq_34 hXY] at h1
    rw [he, subMembershipEqAdd_4 hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases hmjAux : m ≤ (j : ℕ)
      · have sideAux_8 : m = j := by omega
        rw [ite_eq_left hmjAux] at h1
        subst sideAux_8
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right hmjAux] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := hlev X j
    have h2 := hlev Y j
    rw [he, subMembershipEq_34 hXY, ite_eq_left le_rfl] at h1
    rw [he, subMembershipEqAdd_4 hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith
end Weights
section Frames
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
  {Z : A → MSS → ZMod (p ^ n)}
omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
/-- 逐点验证OrthonormalCond。 -/
theorem matrixGtMul {M : Matrix σ A (WittField p)} (hM : OrthonormalCond M) (v : σ → WittField p)
    (hvAux : ∀ α, IsUnit (v α)) :
    OrthonormalCond (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (hvAux α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0)
        (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold OrthonormalCond
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]
omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
/-- 分情形证明和式恒等式。 -/
theorem updateRowEqMatrix {M : Matrix σ A (WittField p)} {X Y : σ} (hXY : X ≠ Y) (d : WittField p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : WittField p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : WittField p)) Y d α * M α l) Y +
          ((p : WittField p) ^ 0 * 1) • (Matrix.of fun α l =>
              Function.update (fun _ => (1 : WittField p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]
omit [NeZero p] [Fintype σ] in
/-- 分情形证明IsUnit。 -/
theorem isUnitGt {Y : σ} {d : WittField p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : WittField p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]
omit [NeZero p] [Fintype A] [DecidableEq A] in
/-- 改写后证明OrthonormalCond。 -/
theorem updateRowAux {M : Matrix σ A (WittField p)} (hM : OrthonormalCond M) {X Y : σ} (hXY : X ≠ Y)
    {d : WittField p}
    (hd : IsUnit d) : OrthonormalCond (M.updateRow Y (d • M Y + M X)) := by
  rw [updateRowEqMatrix hXY d]
  exact BigOperatorsLam.TypCond_2.updateRowAux (matrixGtMul hM _ (isUnitGt hd)) (Ne.symm hXY) _
/-- 改写后证明和式恒等式。 -/
theorem updateRowEq (hr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M : Matrix σ A (WittField p)}
    (hM : OrthonormalCond M) {X Y : σ} (hXY : X ≠ Y) {d : WittField p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMemL (fun i => b (Y, i)) m ≤ subMemL (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [updateRowEqMatrix hXY d, hr.mvPDvdEval Z _ b Y X 0 1 (Ne.symm hXY) hZImpl
      (matrixGtMul hM _ (isUnitGt hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ hZImpl hM (isUnitGt hd)
/-- 分情形证明matrixAux_163恒等式。 -/
theorem updateRowEq_3 (hr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M : Matrix σ A (WittField p)}
    (hM : OrthonormalCond M) {X Y : σ} (hXY : X ≠ Y) {d : WittField p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMemL (fun i => b (Y, i)) m ≤ subMemL (fun i => b (X, i)) m) :
    ξ Z (matrixAux_163 X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q =>
        b (Equiv.swap X Y q.1, q.2) := by
  have hH : OrthonormalCond (matrixAux_163 X Y d M) :=
      BigOperatorsLam.SubmTopCond.matrixTop (PrimeNeZeroCond_51.injectiveGt_8 hXY) d hM
  rw [← updateRowEq hr hZImpl hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ hZImpl (updateRowAux hM hXY hd) fun q hq =>
        absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, h1, Equiv.swap_apply_of_ne_of_ne h2 h1,
            Ne.symm h2]
  · funext q
    simp
/-- 分情形证明cPair恒等式。 -/
theorem matrixEq_851 (hr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M : Matrix σ A (WittField p)}
    (hM : OrthonormalCond M) {X Y : σ} (hXY : X ≠ Y) {d : WittField p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, subMemL (fun i => r (Y, i)) m ≤ subMemL (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : subMemL (fun i => r (X, i)) j = subMemL (fun i => r (Y, i)) j) :
    cPair (ξ Z M r) (ξ Z (matrixAux_163 X Y d M) (arithAllDegreesForm_8 X Y j)) =
             extIffAux_2 κ r (arithAllDegreesForm_8 X Y j) := by
  have he : ∀ m, subMemL (fun i => arithAllDegreesForm_8 X Y j (Y, i)) m ≤
      subMemL (fun i => arithAllDegreesForm_8 X Y j (X, i)) m := by
    intro m
    rw [subMembershipEq_34 hXY, subMembershipEqAdd_4 hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => arithAllDegreesForm_8 X Y j (Equiv.swap X Y q.1, q.2)) =
      arithAllDegreesForm_8 Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [arithAllDegreesForm_8, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [arithAllDegreesForm_8, hXY, Ne.symm hXY]
      · simp [arithAllDegreesForm_8, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [updateRowEq_3 hr hZImpl hM hXY hd he, hswap, ← updateRowEq hr hZImpl hM hXY hd hr₁,
    hr.gram Z _ r _ hZImpl (updateRowAux hM hXY hd)]
  exact (nNRealToRealEq κ r hXY j hr₂).symm
end Frames
end PrimeNeZeroCond_69
open Classical in
/-- 用归纳法证明PrimeNeZeroCond_69。 -/
theorem topBot_10 : PrimeNeZeroCond_69 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c hZImpl hw hinj hI hP
  obtain ⟨B₀, uniformPoints_4, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ :=
      fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, OrthonormalCond (matrixAux_83 top bot t w) :=
      fun t => BigOperatorsLam.SubmTopCond.matrixTop hinj t hw
  have hTopEq_14 : ∀ (t : WittField p) {M : Matrix σ A (WittField p)}, OrthonormalCond M →
      OrthonormalCond (matrixAux_163 (top β) (bot β) t M) :=
    fun t _ hM => BigOperatorsLam.SubmTopCond.matrixTop (PrimeNeZeroCond_51.injectiveGt_8 hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := arithAllDegreesForm_8 (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, arithAllDegreesForm_8]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have onePoint_33 : ∀ t, ξ Z (matrixAux_83 top bot t w) e = ξ Z (matrixAux_163 (top β) (bot β) t w) e :=
      fun t =>
    PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S (hframe t) (hTopEq_14 t hw)
        (PrimeNeZeroCond_51.matrixEqTop_2 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_self _ _)
  have hsmulA : ∀ t, ξ Z (matrixAux_83 top bot t w) (θ • e) = θ • ξ Z (matrixAux_83 top bot t w) e :=
      fun t =>
    hr.smul Z _ θ e hZImpl (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [BinFm.monEnd.matMatIdEq, hsmulA]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (onePoint_33 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra htBCore
    apply ht
    rw [BinFm.monEnd.matMatIdEq, hsmulA]
    exact congrArg (θ • ·) ((hB t htBCore _ (WittVector.teichmuller_coeff_zero p t)).1.trans
        (onePoint_33 _).symm)
  have torsionPoints : (θ • c).rHEqSupp ≤ θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i =>
      e (bot β, i)) := by
    have h : (θ • c).rHEqSupp = θ * c.rHEqSupp := by
      simp [BinFm.monEnd.rHEqSupp, BinFm.monEnd.mat64, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have hpmAux : topBot_3 κ top bot (θ • e) =
      θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i => e (bot β, i)) := by
    unfold topBot_3
    rw [Finset.sum_eq_single β]
    · simp only [Ultralimits.eNNRealLeMetric, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ hNeA
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hNeA (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hNeA (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Ultralimits.eNNRealLeMetric, h1, h2]
    · simp
  have hvAux : ∀ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a)
      (ξ Z (matrixAux_83 top bot (N v : WittField p) w) e) ≤
      c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) := by
    intro v
    set u : WittField p := (N v : WittField p) with hu
    set M := matrixAux_83 top bot u w with hM
    obtain ⟨realAux_3, r, hθ₁, hsplit, hr₁, hr₂⟩ := PrimeNeZeroCond_69.subMembershipEq_21 hXY (hI β) j
    have hptAux : oneCl (N v : ZMod p) = ((u.coeff 0 : ResGeo.PFC p) : OnePoint (ResGeo.PFC p)) := by
      simp only [oneCl, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hSLeUniv := hB _ huB u rfl
    have sqrtLog_7 : radius (ξ Z M e) ^ 2 = PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [← matEqPow]
      exact hr.gram Z M e e hZImpl (hframe u)
    have hLamEqAbsLeOfSqLeSq : radius (ξ Z w e) ^ 2 = PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [← matEqPow]
      exact hr.gram Z w e e hZImpl hw
    have hHframe : radius c = radius (ξ Z M e) := by
      rw [← BinFm.monEnd.matMatEq c ((u.coeff 0 : ResGeo.PFC p) : OnePoint (ResGeo.PFC p)), hSLeUniv.1,
          hM, onePoint_33]
    have hcon : PrimeNeZeroCond_69.extIffAux_2 κ e e ≤ c.intSubr (oneCl (N v : ZMod p)) (ξ Z M e) := by
      rw [← hLamEqAbsLeOfSqLeSq, hptAux, hM, onePoint_33]
      exact hSLeUniv.2
    have hlip := BinFm.monEnd.subLeDist c (oneCl (N v : ZMod p)) (ξ Z M e) (realAux_3 • ξ Z M e)
    have hdist : dist (ξ Z M e) (realAux_3 • ξ Z M e) = (1 - realAux_3) * radius (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - realAux_3 := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (realAux_3 • ξ Z M e) ^ 2 = ((1 - realAux_3) * radius (ξ Z M e)) ^ 2 := by
        rw [intIoi, val3, matE2, matEqPow]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (valNN _)) two_ne_zero).1 h2
    have hcst : cPair (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) (ξ Z M r)) c =
        PrimeNeZeroCond_69.extIffAux_2 κ r e := by
      refine tendsto_nhds_unique (BinFm.monEnd.tendstoGtMat _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
          ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : ResGeo.PFC p => (t : OnePoint (ResGeo.PFC p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra htBCore
        apply hx
        have hMemInsertOfMemEq_2 : t ∉ B₀ := fun h => htBCore (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => htBCore (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S (hTopEq_14 (t' - u) (hframe u))
            (hTopEq_14 t' hw)
          (PrimeNeZeroCond_51.topEq_22 hinj β t' u w) he0
        beta_reduce
        rw [BinFm.monEnd.zId3, (hB t hMemInsertOfMemEq_2 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (PrimeNeZeroCond_69.matrixEq_851 hr hZImpl (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = (APF.RMA.box (realAux_3 • ξ Z M e) (ξ Z M r)) := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r hZImpl (hframe u), hr.smul Z _ realAux_3 e hZImpl (hframe u)]
    have prodMulDistribHprod := BinFm.monEnd.addBd8 c (oneCl (N v : ZMod p)) (realAux_3 • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at prodMulDistribHprod
    have hip : cPair (ξ Z M a) (ξ Z M e) = realAux_3 * PrimeNeZeroCond_69.extIffAux_2 κ e e + PrimeNeZeroCond_69.extIffAux_2 κ
        r e := by
      rw [hr.gram Z M a e hZImpl (hframe u)]
      conv_lhs => rw [hsplit]
      exact PrimeNeZeroCond_69.addEq_605 κ realAux_3 e r e
    have hsq : (1 - (realAux_3 : ℝ)) * radius (ξ Z M e) * radius (ξ Z M e) =
        (1 - realAux_3) * PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [mul_assoc, ← sq, sqrtLog_7]
    rw [hdist, hHframe, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a)
      (ξ Z (matrixAux_83 top bot (N v : WittField p) w) (θ • e)) ≤
      (θ • c).intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) := by
    intro v
    rw [hsmulA, matE2, BinFm.monEnd.mul37]
    exact mul_le_mul_of_nonneg_left (hvAux v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end

/- P.M06750 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.ConstTuple.SizedCore
open APF APF.PPM.WCP
section powers
variable {a k s : ℕ}
/-- 由整数约束推出幂的上界。 -/
theorem powLeMax (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 +
      (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_94 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := powLeMax k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]
/-- 清分母后证明arithConstantTuple的上界。 -/
theorem powBoundAux_136 (hk : 1 ≤ k) (hs : s ≤ a) : arithConstantTuple k s s ≤
    ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * eCCore k) = 4 * (k : ℝ) ^ 4 := by unfold eCCore; field_simp; ring
  have hc : mvPolyBound k s 1 * eCCore k = 20 * (k : ℝ) ^ 2 * intermediateFieldAux_2 k s := by unfold intermediateFieldAux_2; field_simp
  have q := powLeMax k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
          (powBoundAux_94 hk hs)
  unfold arithConstantTuple
  rw [he, hc, intermediateFieldEqPow k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers
end Arithmetic.ConstTuple.SizedCore
end

/- P.M25515 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.RationalAbc
open APF APF.PPM.WCP ConstTuple ConstTuple.AtomDep
open ConstTuple.SizedCore (powLeMax powBoundAux_94 powBoundAux_136)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
/-- 由多项式不等式推出基数的上界。 -/
theorem cardLeAdd_5 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a) :
    Fintype.card (sgA ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]
/-- 由整数约束推出基数的上界。 -/
theorem cardLeAdd_8 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, subgroupAux_11 ι κ φ n s l ≤ n := fun l => by unfold subgroupAux_11; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : inrE (subgroupAux_11 ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (cardLeAdd_5 hι hκ hφ ha))
end
/-- 由整数约束推出WittVan.arIneq的上界。 -/
theorem powBoundAux_489 {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    WittVan.arIneq d n (intermediateFieldAux_7 k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * intermediateFieldAux_7 k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [powEq_58 k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (powBoundAux_94 hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * intermediateFieldAux_7 k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)
/-- 由整数约束推出gBCore的上界。 -/
theorem powBoundAux_499 {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    gBCore d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : gBCore d n k s ≤ arTuple4 (n * a) (intermediateFieldAux_7 k s) :=
      powBoundLeTrans.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * intermediateFieldAux_7 k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (powBoundAux_94 (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [powEq_58 k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (powBoundLeTrans.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)
/-- 由多项式不等式推出对数的上界。 -/
theorem logLePow_38 {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((gBCore d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := powBoundAux_499 (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (gBCore d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((gBCore d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by
    exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
/-- 清分母后证明toAffPt2。 -/
theorem powBoundLeRfl [CardAbs] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hak : a ≤ k)
    (hn0Aux : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : CardAbs.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (hCardBd12 : resultantIffRoots ι n s k ≤ WittVan.arIneq (Fintype.card ι) n (intermediateFieldAux_7 k s)) :
        toAffPt2 ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := powLeMax k
  have hX := powBoundAux_94 (s := s) hk le_rfl
  have hg := hCardBd12.trans (powBoundAux_489 hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a hn0Aux
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) +
      (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE hCardBd12
  generalize n + (4 * s + 15) * n = G at hg hw
  have hPolyEqZero_2 : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ CardAbs.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : resultantIffRoots ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (powBoundAux_163 k s hk))
  have hMulLeMulLeftEq := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, intermediateFieldPos_2 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ intermediateFieldAux_2 k s / 2 := by
      rw [intermediateFieldEqPow k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos hXPos two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast hMulLeMulLeftEq
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (cardLeAdd_8 (s := s) hι hκ hφ ha hn0Aux)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (powBoundAux_136 hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [intermediateFieldEqPow k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hXPos]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ CardAbs.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (hMulLeMulLeftEq.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have diffExp := logLePow_38           (n := n) hk hs hι
    have heq : eCCore k / k * (CardAbs.sz k : ℝ) = (CardAbs.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by
      unfold eCCore; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ CardAbs.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤
        CardAbs.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (resultantIffRoots ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)
/-- 用幂运算定义该量。 -/
abbrev factorialBoundPowLePowRight (a s n : ℕ) : CardAbs where
  sz := towerSz2 a s n
  exists_ne_zero_ne_one k := by
    have h : (2 * k + 2) ^ 8 ≤ towerSz2 a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  normLePow d n M := min (WittVan.arIneq d n M) (arTuple2 d n M)
  powBoundAux_92 _ _ _ := min_le_right _ _
end Arithmetic.RationalAbc
end

/- P.M73618 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.TowerConstsAux
open E modularCard
/-- 用幂运算定义ar16。 -/
def ar16 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2
end Arithmetic.TowerConstsAux
end

/- P.M55066 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.AllDegreesForm.KeepKeep
open E HomogSquarefreeCond HomogSquarefreeCond.MonicCond
/-- 用幂运算定义maxConstantFamily。 -/
def maxConstantFamily (n : ℕ) : ℕ := 12000 * n * (E.WidthExpThry.max5 n * 530) ^ 2
/-- 用幂运算定义该量。 -/
def constantFamilyComparisonConstant (n m : ℕ) : ℕ := (200 * m ^ 3) ^ maxConstantFamily n
/-- 用幂运算定义该量。 -/
def constantFamilyComparisonConstant_3 (n a k : ℕ) : ℕ := constantFamilyComparisonConstant n (2 * k * ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * k ^ 4))
/-- 用幂运算定义towerConstantsMax。 -/
def towerConstantsMax (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (RationalAbc.towerSz2 a a n k) + 1) * RationalAbc.towerSz2 a a n k
/-- 由TowerConstsAux.ar16构造towerConstantsMax_2。 -/
def towerConstantsMax_2 (n a : ℕ) : ℕ → ℕ := arithAllDegreesForm_9
    (TowerConstsAux.ar16 (towerConstantsMax n (constantFamilyComparisonConstant_3 n)) (3 * a))
/-- 由sizeDepthFactorial构造maxMaxCandidateOrder。 -/
def maxMaxCandidateOrder (q t : ℕ) : ℕ := sizeDepthFactorial q (cardMaxCandidateOrder (arithMonicCond q) q t) + 1
/-- 用幂运算定义maxMaxCandidateOrder_2。 -/
def maxMaxCandidateOrder_2 (q t : ℕ) : ℕ := max (maxCandidateOrder q t ^ 2 + 11) (maxMaxCandidateOrder q t)
/-- 由factorialAux_48构造该量。 -/
def expFactorialFactorial_3 (q t : ℕ) : ℕ := FpDual.factorialAux_48
    (towerConstantsMax_2 (maxMaxCandidateOrder q t) (maxMaxCandidateOrder_2 q t)) q t
/-- 定义expFactorial的取值规则。 -/
def expFactorial (t : ℕ) : ℕ := expFactorialFactorial_3 3 (t + 1)
/-- 由maxConstantFamily构造该量。 -/
def expFactorialFactorial_2 (t : ℕ) : ℕ := maxConstantFamily (maxMaxCandidateOrder 3 (t + 1))
/-- 由expFactorial构造expFactorialFactorial。 -/
def expFactorialFactorial (t : ℕ) : ℕ := 9 * expFactorial t * (expFactorialFactorial_2 t).factorial
end Arithmetic.AllDegreesForm.KeepKeep
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeep
open NumberField Module
/-- 取对数定义degreeError。 -/
def degreeError (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * ((1 + Real.log (finrank ℚ F)) ^ E + logRootDiscriminant F)
/-- 要求AbcStatement.ht的上界。 -/
def NumberFieldAbcStatementCond_2 (ε : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement.ht x ≤ (1 + ε) * AbcStatement.logarithmicRadical x + degreeError E C F
/-- 要求乘积的上界。 -/
def NumberFieldMvPolyCond_15 (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ),
      G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + degreeError E C F ≤
        AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ truncatedRadical q G a b
/-- 要求该结论。 -/
def NumberFieldCardCond_4 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ →
    ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ),
      Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → degreeError E (B k) F ≤ J → P F ι κ n s k (B k) J
/-- 要求T.k。 -/
def Card10 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (J : ℝ), T.ArBd → RulesCond T →
      (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → degreeError E (B T.k) F ≤ J → NormFinrankPrimeCond_3 F T (B T.k) J
/-- 由线性关系推出对数非负。 -/
theorem degreeErrorBounds (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F ∧
    (∀ C C' : ℕ, C ≤ C' → degreeError E C F ≤ degreeError E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ degreeError E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscriminant F) ≤ degreeError E C F) ∧
    ∀ C : ℕ, 0 ≤ degreeError E C F := by
  have hD : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscriminant F) ≤
      degreeError E C F := fun C c h => by
    rw [degreeError]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold degreeError
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold degreeError
    positivity
end Arithmetic.AllDegreesForm.KeepKeep
end
end

/- P.M58054 -/
/- 比较迭代常数与显式幂塔。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.TowerConstsAux
open E APF MvPolynomial
open E.IsPoslyHomog
/-- 由多项式不等式推出基数的上界。 -/
theorem cardBound_51 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n)
    (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (ArithCarrier ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (ArithCarrier_3 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ trEqMul k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have pointsAux_14 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have haaAux : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have hPowEqPowLePowLeft_31 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have hKBound_2 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [trEqMul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
end Arithmetic.TowerConstsAux
end
end
namespace Arithmetic.TowerConstsAux
open E modularCard E.LamStmt
/-- 改写后证明BelowA。 -/
theorem belowAux_3 {y c a b j : ℕ} (ha : BelowA 0 y c a) (hb : b ≤ 2 ^ j) :
    BelowA 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)
end Arithmetic.TowerConstsAux
end

/- P.M23577 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.AllDegreesForm.KeepKeep
open APF NumberField
/-- 要求NormFinrankPrimeCond。 -/
def OrderReduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (s : PPM.UFRep)
    (m : ℕ) (J : ℝ),
  E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → degreeError (maxConstantFamily T.n) (constantFamilyComparisonConstant T.n m) F ≤ J →
    NormFinrankPrimeCond F T s m (constantFamilyComparisonConstant T.n m) J
end Arithmetic.AllDegreesForm.KeepKeep
end

/- P.M71358 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.SubIffFamCond_2
open E modularCard E.LamStmt WittVan
open TowerConstsAux (belowAux_3)
/-- 由two_pos推出BelowA。 -/
theorem belowAux_4 {y c y' a : ℕ} (h : BelowA 0 y c a) (le : y + c ≤ y') : BelowA 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))
/-- 由belowAux推出BelowA。 -/
theorem belowAux_7 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : BelowA 0 y 0 a :=
  belowAux (h.trans (Nat.pow_le_pow_right two_pos le))
/-- 由整数约束推出BelowA。 -/
theorem belowConstantFamily {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : BelowA 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : BelowA 0 y 0 K) :
        BelowA 0 (y + 3 * i + 100) 0 (ConstantFamilyCore.comparisonConstantCore (a ^ 2) a K) := by
  have n := @belowBelow 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : BelowA 0 y 0 (a ^ 2) := belowAux_7 ha hi
  have A : BelowA 0 y 0 a := b.lam2 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul
      ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono
      (c' := 30) (by decide)
  have H := belowAux_3
    (((belowAux_3 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (belowAux_3 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono
          (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, BelowA 0 y c z → c ≤ 30 → BelowA 0 (y + 2 * i + 30) 0 z :=
      fun h hc => belowAux_4 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (belowAux_4 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20)
        (by decide)
  have Z := belowAux_3 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact belowAux_4 ((((belowAux_4 X (show _ ≤ y + 3 * i + 60 by omega)).mul
      (belowAux_4 Z (by omega))).add
    (belowAux_4 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)
end Arithmetic.SubIffFamCond_2
end

/- P.M74499 -/
/- 比较迭代常数与显式幂塔。 -/
section
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA E E.LeIffPrimes E.WidthExpThry
/-- 由多项式不等式推出max5。 -/
theorem containsSpecialLinearMax {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((ExpBd 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (hJA : t ^ (max5 n * 530) ≤ J)
    (diffExp : Real.log J ≤ t) : ContainsSpecialLinearCore n (max5 n) (max5 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ ExpBd 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ ExpBd 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have prodEqMul : 2000 ≤ ExpBd 2000 n := le_max_right _ _
  have expE : (ExpBd 2000 n : ℝ) + 1 ≤ ((ExpBd 2000 n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((ExpBd 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have rkEqSm : ∀ k ≤ max5 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJA
  have fromRowsEqMul : t ≤ J := by simpa using rkEqSm 1 (by unfold max5; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2
      (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (max5 n * 530) ≤ J := hJA
  have MvPolyTotalDegreeCond : ((max5 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((max5 n * 530 : ℕ) : ℝ) ≤ (max5 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (max5 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := diffExp
  exact ⟨diffExp, by linarith, by unfold max5; omega, ⟨MvPolyTotalDegreeCond, by linarith, by nlinarith⟩, hC,
    rkEqSm _ (by unfold max5; omega)⟩
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeT_2 {n K : ℕ} {J t : ℝ} (hn : 0 < n)
    (hT : 10 ^ 6 * ((ExpBd 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJA : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ ExpBd 2000 n := Nat.cast_nonneg _
  have expE : (1 : ℝ) ≤ ((ExpBd 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have analyticAtA : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans hJA)
  have rkEqSm : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith
/-- 由线性关系推出Ar94。 -/
theorem arithCond_10 : Ar94 := by
  intro hL A d hc n J t 𝔖 hn hT hJA hDepPos_3 h𝔖 card
  have hB := containsSpecialLinearMax hT hJA (logLeT_2 hn hT hJA hDepPos_3)
  have hTBd5 : (20 : ℝ) ≤ t := by linarith [hB.hLe_6.2.1, Nat.cast_nonneg (α := ℝ) n]
  have rkEqSm : ∀ k ≤ max5 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJA
  have lifts := hL d hc n J t hn hT hB.hPowLeJ_2 hDepPos_3
  have small : 3 * LeIffPrimes.srMem t < 1 - 1 / 2 := by
    have : LeIffPrimes.srMem t ≤ (20 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTBd5) 2
    linarith
  obtain ⟨ζ, ζ', log11, comapSm3⟩ := primesRes (θ := 1 / 2) le_rfl (by norm_num)
      (by linarith [hB.hBBd2])
    (by linarith) small (rkEqSm _ (by unfold max5; omega)) (by linarith [hB.powBd9]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := LeIffPrimes.PairUpper.castNonnegLog
      (Arithmetic.E.PairUpper.WinWt.leTransLtOfLtOfLe Arithmetic.E.PairUpper.WinWt.leTransOneLePow)
    (LeIffPrimes.PairUpper.hzErr LeIffPrimes.PairUpper.hzNonneg)
        (LeIffPrimes.PairUpper.logPowBd Arithmetic.E.PairUpper.partsDep)
    LeIffPrimes.PairUpper.powLog LeIffPrimes.PairUpper.ZetaCarrier.logTpos
    ⟨max5 n, max5 n * 530, 2000, J, t, hc,
      ⟨hB.logBd7, hB.powBd9, hB.hBBd2, hB.hLe_6, hB.hPowLeJ_2, hB.hPowLeJ_3⟩, ζ, ζ', log11, comapSm3⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact ⟨hB.logBd7, hB.powBd9, hB.hBBd2, hB.hLe_6, hB.hPowLeJ_2, hB.hPowLeJ_3⟩, sizes⟩
end Arithmetic.AbcPoly
end
namespace Arithmetic.AbcPoly
open E WidthExpThry
end Arithmetic.AbcPoly
end

/- P.M91207 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
  Arithmetic.AllDegreesForm.KeepKeep modularCard
/-- 由div_nonneg推出秩非负。 -/
private theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)
/-- 由Finset.sup_mono推出MvPolynomial.map的上界。 -/
private theorem algebraMapLeTotalDegree {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)
/-- 由多项式不等式推出e₀。 -/
theorem letITransLeGt {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : Card10 e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    NumberFieldCardCond_4 (fun F _ _ ι κ _ _ => NormFinrankPrimeCond_2 F ι κ) e₀ n a (towerConstantsMax n B a) := by
  intro F _ _ ι κ _ _ s k J hAlgebraMapEqPowerSeries hLtAux_12 hsa hak hJA pl w g τ γ M hτ hplAux hM0Aux hMJ
  letI := RationalAbc.factorialBoundPowLePowRight a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : toAffPt2 ι κ Unit n s k := RationalAbc.powBoundLeRfl hAlgebraMapEqPowerSeries hLtAux_12 (by simpa using a1) a1 hak hn
      (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (WittVan.arIneq (Fintype.card ι) n (intermediateFieldAux_7 k s))
        (arTuple2 (Fintype.card ι) n (intermediateFieldAux_7 k s)))
  have card : Fintype.card (sgA ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa hAlgebraMapEqPowerSeries]
  have hι := hAlgebraMapEqPowerSeries.trans hak
  have hκ := hLtAux_12.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have hk1Aux : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hk1Aux
  obtain ⟨hk, hwf⟩ := factorialBoundMulLeMul ι κ Unit n s k hι hκ hU hn hnk hL
  have hLeTransEq_20 : 1 ≤ CardAbs.sz k := le_trans hk1Aux hk.le
  have hcqCore : ((towerConstantsMax n B a k : ℕ) : ℝ) ≤ J := le_trans ((degreeErrorBounds e₀ F).2.2.1 _) hJA
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < towerConstantsMax n B a k from Nat.mul_pos (Nat.succ_pos _) hLeTransEq_20)) hcqCore
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι Unit s k hι hU hk1Aux hs (fun j _ => g j) τ γ
      (fun j _ => normFinrank (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hplAux j hj).1, div_nonneg
        (logNonneg_3 _) hIdealEqBy.le, by rw [div_le_iff₀ hIdealEqBy]; linarith [(hplAux j hj).2.2.1]⟩,
      (hplAux j hj).2.2.2.1, by simpa using (hplAux j hj).2.2.2.2⟩)
  have hBle : B (5 * a ^ 2) (CardAbs.sz k) ≤ towerConstantsMax n B a k :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransEq_20)
  have hJ0Aux : degreeError e₀ (B (5 * a ^ 2) (subgroupElim_2 ι κ Unit n s k x).k) F ≤ J :=
      le_trans ((degreeErrorBounds e₀ F).2.1 _ _ hBle) hJA
  have hM' : normFinrank M ≤ ((subgroupElim_2 ι κ Unit n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  obtain ⟨q, hq, real60, hallAux⟩ := hM F _ J (hwf x) (memMapLengthMap ι κ n s k x)
      (constantSizeCUnfold ι κ Unit n s k x hk1Aux) rfl card hJ0Aux M hM0Aux hM'
  refine ⟨q, hq, real60, ?_⟩
  intro y e ρ hyeCore hρ hQQ_2
  obtain ⟨p, hp, σ, N, hpq, hCardEq_15, hkp, hkN, hPowBound_4, hThree⟩ := hallAux _ _
    (cardConstantSizeC leTransMulNonneg_2 F ι κ n s k hι hκ hn hnk hL
        (B (5 * a ^ 2) (CardAbs.sz k)) J pl w g τ γ M q y e ρ x hcqCore hτ
      (fun j hj => ⟨(hplAux j hj).1, (hplAux j hj).2.1, (hplAux j hj).2.2.1⟩) hyeCore
          (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, σ, hpq, hCardEq_15, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, oneLeExpExp⟩ := castNeZeroNeZero F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact leIffValLeVal depX depSubfield_2 depAux_46 minGt_2
    (cardHk depAux_46 ltOfLtOfLeUnfold mvPolySubfield_4 transLeSubgroup oneLeCastInl supEqSubfield) hspanValuePos ι κ n s k hι hκ hn
        hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => normFinrank (elimTraceEnd (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => normFinrank (w i) / J)
    (fun c => ⟨(algebraMapLeTotalDegree σ (ρ c)).trans (hρ c).1.1, oneLeExpExp c⟩) hkp hkN hPowBound_4
    (fun i => by show normFinrank (y (pl i)) / J = normFinrank (w i) / J; rw [hQQ_2 i i.2]) hG
        (hThree _ hrep) hA
end Arithmetic.ConstTuple.AtomDep.Over
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeep
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
open Arithmetic.E.IsPoslyHomog (mvPolySupport_3)
open Module IsPoslyHomog
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he
open LogDivLogPos in
/-- 用反证法证明对数为正。 -/
theorem logBound_183 : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  degreeError e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (mvPolySupport_2 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (trEqMul k : ℝ) * (Q' + 1) * Real.log q ≤ mvPolySupport_2 k * J ∧ Real.log q ≤
      mvPolySupport_3 k * J ∧
    Q' * Real.log q ≤ mvPolySupport_2 k * J ∧ Q' * Real.log (3 + rkExp2 F) ≤ mvPolySupport_2 k * J := by
  intro F _ _ k Q' q J hk hJA hq real60
  obtain ⟨hL0Aux, -, hB, hBc, -⟩ := degreeErrorBounds e₀ F
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1Aux
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have hOneLePow : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have ha1Core : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have hInrEqEval : a ^ 2 ≤ J := hOneLePow ▸ (hB _).trans hJA
  have hJ0Aux : 0 < J := by nlinarith
  have hscAux : ((mvPolySupport_2 k : ℕ) : ℝ) = 4 * k := by simp [mvPolySupport_2]
  have hkH : ((trEqMul k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trEqMul]
  have hBoundedDegreeEq : (mvPolySupport_2 k : ℝ) * J = 4 * k * J := by rw [hscAux]
  have hLogLeAbcStatement : J ≤ (mvPolySupport_2 k : ℝ) * J := by rw [hBoundedDegreeEq]; nlinarith
  have hMulLeMulLeftEq : 4 * a ^ 2 ≤ (mvPolySupport_2 k : ℝ) * J := by rw [hBoundedDegreeEq]; nlinarith
  have hq1Aux : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hmainA := logLeX_2 a ((mvPolySupport_2 k : ℝ) * J) q (by nlinarith) hMulLeMulLeftEq hq real60
  have hAddEq_75 : (trEqMul k : ℝ) * (Q' + 1) = a / 10 := by rw [hkH, ha]; ring
  refine ⟨hJ0Aux, hq1Aux, by rw [hAddEq_75]; exact hmainA, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle hq1Aux.le
        _ ≤ (mvPolySupport_2 k : ℝ) * J := hmainA
        _ = 4 * k * J := hBoundedDegreeEq
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [mvPolySupport_3, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle hq1Aux.le
      _ ≤ (mvPolySupport_2 k : ℝ) * J := hmainA
  · have hr := logBound_141 F hL0Aux
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [hOneLePow, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have diffExp : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have hprodA : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤
        (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by nlinarith
    have matrixAux_965 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + logRootDiscriminant F := by linarith
    calc (Q' : ℝ) * Real.log (3 + rkExp2 F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F)) :=
          mul_le_mul_of_nonneg_left hr hAevalGtElim
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
          mul_le_mul matrixAux_965 hprodA hS (by positivity)
      _ ≤ degreeError e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := hJA
      _ ≤ (mvPolySupport_2 k : ℝ) * J := hLogLeAbcStatement
omit he in
/-- 用反证法证明该量非负。 -/
private theorem logNonneg5 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hJA : 0 < J)
    (h : localHeight x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ localHeight x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hJA
  linarith
/-- 由定义得ArithCarrier等条件同时成立。 -/
theorem hVal : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    degreeError e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (mvPolySupport_2 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          rkExp2 F * w (z (u j) : F)) →
  (∀ l : ArithCarrier ι Unit s, inlInr_20 n k q J τ z u l * Real.log q ≤ mvPolyAux_70 n k τ u l * (mvPolySupport_2 k * J) ∧
    Q' * (localHeight (inlInr_19 n k q J z u c l) - inlInr_20 n k q J τ z u l * Real.log q) ≤ mvPolySupport_2 k * J) ∧
  (trEqMul k : ℝ) * (Q' + 1) * Real.log q ≤ mvPolySupport_2 k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c hJA hz hbal_2 hq hq2Aux hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨hJ0Aux, -, hkeyAux, hLe_65, hQq, negYAux⟩ := logBound_183 he F k Q' q J hk hJA hq hq2Aux
  have hz' : ∀ l, localHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, logNonneg5 hJ0Aux (hz l).1, (hz l).2⟩
  have hO' := logLogPos_2 F ι n s k hn hnk Q' J z u τ q c hJ0Aux hq hLe_65 hz'
  have hFinrankEq_14 := logLogPos_3 finrankFinrankPos F ι n s k hn hnk Q' J z u τ q c hJ0Aux hq hLe_65 hQq hz'
      (fun j => (hbal_2 j j.2).1)
  have hHzEq_2 := ltOfLtOfLeUnfold_3 finrankFinrankPos F ι n s k hn hnk Q' J z u τ q c hJ0Aux hq hLe_65 hQq negYAux hz'
      (fun j => hbal_2 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hkeyAux⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hO'.1 l
  · exact hO'.2
  · fin_cases a
    · exact hFinrankEq_14 j 0 (Or.inl rfl)
    · exact hFinrankEq_14 j 1 (Or.inr rfl)
    · exact hHzEq_2 j 2 (Or.inl rfl)
    · exact hHzEq_2 j 3 (Or.inr rfl)
/-- 逐点验证HouseCond。 -/
theorem constantHGt (hR : NumberFieldInfinitePlaceCond) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : NumberFieldCardCond_4 (fun F _ _ ι κ _ _ => NormFinrankPrimeCond_2 F ι κ) e₀ n (6 * a ^ 2) B) :
    NumberFieldCardCond_4 (fun F _ _ ι κ _ _ => HouseCond F ι κ) e₀ n a (E.constantHCore B) := by
  intro F _ _ ι κ _ _ s k J hAlgebraMapEqPowerSeries hLtAux_12 hsa hak hJA z ρ u g τ γ M hz hρ hu hM0Aux hMJ
  have hι := hAlgebraMapEqPowerSeries.trans hak
  have hκ := hLtAux_12.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', hRels⟩ := TowerConstsAux.cardBound_51 (φ := Unit) hAlgebraMapEqPowerSeries hLtAux_12
      (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, hgeAux, -, -⟩ := degreeErrorBounds e₀ F
  obtain ⟨-, -, -, -, -, hkkCore, hk1Aux⟩ :=
    Arithmetic.E.IsPoslyHomog.cardCond ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have hBle : B (trEqMul k) + 1 ≤ E.constantHCore B k := by
    unfold E.constantHCore trEqMul
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) :=
          Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hIdealEqBy : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hBle) ((hgeAux _).trans hJA)
  have hscAux : (1 : ℝ) ≤ mvPolySupport_2 k := by exact_mod_cast (show 1 ≤ mvPolySupport_2 k by unfold mvPolySupport_2; omega)
  have hJ' : degreeError e₀ (B (trEqMul k)) F ≤ mvPolySupport_2 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le hBle)).trans hJA).trans (le_mul_of_one_le_left hIdealEqBy.le hscAux)
  obtain ⟨inl57, hτ', hplAux, hValueNonneg_63, hLogNonneg_7⟩ := logNonneg_4 F ι n s k hι hn hnk hs J z u g τ γ M hIdealEqBy hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM0Aux hMJ
  obtain ⟨q, hq, hq2Aux, hallAux⟩ := hA F (ArithCarrier ι Unit s) (ArithCarrier_3 κ Unit s) s (trEqMul k)
      (mvPolySupport_2 k * J) hι' hκ' hs' hRels hJ'
    (arithAllDegreesForm_6 s) (fun j => z (u j)) g (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ) (arithAllDegreesForm_3 s z u M) hτ'
    (fun j hj => ⟨(hplAux j hj).1, (hplAux j hj).2.2.1, (hplAux j hj).2.2.2.1, (hplAux j hj).2.2.2.2.1,
        (hplAux j hj).2.2.2.2.2.1⟩)
    hValueNonneg_63 hLogNonneg_7
  have hDiv := arithAllDegreesForm_29 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          rkExp2 F * w (z (u j) : F) := by
    intro j hj w
    have h := (hplAux j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have hFieldTermLeMul : degreeError e₀ ((10 ^ 4 * k ^ 8 * (B (trEqMul k) + 1)) ^ 2) F ≤ J := hJA
  obtain ⟨hadm, -⟩ := hVal he F ι n s k hι hn hnk hs (B (trEqMul k)) J z u τ q c hFieldTermLeMul hz
    (fun j hj => ⟨(hplAux j hj).2.1, (hu j hj).2.1⟩) hq hq2Aux hc
  have hInjectiveEqRingHom : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨inl57 l, (hz l).2⟩
  obtain ⟨hrel, hConstantHHJ⟩ := arithAllDegreesForm F ι κ n s k hι hκ hn hnk hs (E.constantHCore B k)
      (B (trEqMul k)) J z ρ u τ q c hIdealEqBy hBle hInjectiveEqRingHom hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, hkill⟩ := hallAux (inlInr_19 n k q J z u c) (inlInr_20 n k q J τ z u)
    (relativeLogHeightCore n k τ (supportSup_2 n k τ ρ) ρ u) hadm hrel hConstantHHJ
  obtain ⟨aLePow, hLogBound_46⟩ := wittVectorIsUnitOfCoeffZeroNeZero_2 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : ArithCarrier ι Unit s → WittField p := fun l =>
      (↑aLePow⁻¹ : WittField p) ^ inlInr_20 n k q J τ z u l * σ (inlInr_19 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : WittField p) ^ inlInr_20 n k q J τ z u l * z' l = σ (inlInr_19 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← hLogBound_46, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hmapAux := tagAux_3 F ι κ n s k τ ρ u (WittField p) σ hInjectiveEqRingHom (fun i => (hρ i).1.1)
  have hK2 : SubmSubfieldSubfieldCond p n s (trEqMul k) z' (relativeLogHeightCore n k τ (supportSup_2 n k τ ρ)
      (fun i => MvPolynomial.map σ (ρ i)) u)
      (arithAllDegreesForm_6 s) g (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ) := by
    have e : (fun i => MvPolynomial.map σ (relativeLogHeightCore (s := s) n k τ (supportSup_2 n k τ ρ) ρ u i)) =
        relativeLogHeightCore n k τ (supportSup_2 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext hmapAux.1
    rw [← e]
    exact hkill z' hz'
  have hmt : ((q : ℕ) : WittField p) ^ logMvPoly n k q J * z' evalIff5 = 1 := (hz' evalIff5).trans (map_one σ)
  have subgroupAux_124 := hzeroZMODHkillKeyDep ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i))
      (supportSup_2 n k τ ρ) hInjectiveEqRingHom
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hplAux j hj).2.2.2.2.2.2⟩) hmapAux.2 _ z' hmt hK2
  have hptAux : (fun l => (((q : ℕ) : WittField p) ^ logMvPoly n k q J) ^ zilberHeights n k τ l * z' (Sum.inl l)) = fun l =>
      σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [hptAux] at subgroupAux_124
  refine ⟨p, hp, σ, ?_, hkkCore.trans hkp, subgroupAux_124⟩
  have e : σ (arithAllDegreesForm_3 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [arithAllDegreesForm_3, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit
end Arithmetic.AllDegreesForm.KeepKeep
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeep
open APF MvPolynomial NumberField modularCard Module IsPoslyHomog.SizeCond
/-- 逐点验证elimAux_25恒等式。 -/
private theorem elimEq_40 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ}
    (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (elimAux_25 z U V l)) =
        elimAux_25 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl
/-- 逐点验证MvPolynomial.map恒等式。 -/
private theorem mvPolyEq_179 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (mvPolyAux_129 ρ u m i)) =
        mvPolyAux_129 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [mvPolyAux_129, map_rename]
  · simp [mvPolyAux_129]
/-- 改写后证明IsUnit。 -/
private theorem isUnitAux_33 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S)
    (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he
open IsPoslyHomog.SizeCond.AffineOpensIdealSheafData in
/-- 由多项式不等式推出对数的上界。 -/
theorem logBound_454 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    degreeError e₀ (arithAllDegreesForm_9 B k) F ≤ J →
    2 ≤ finrankExp_3 F ∧ 0 < J ∧ degreeError e₀ (B (arithAllDegreesForm_12 k)) F ≤ 2 * J ∧
    (B (arithAllDegreesForm_12 k) : ℝ) * Real.log (9 * finrankExp_3 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J ∧ Real.log (9 * finrankExp_3 F) ≤ J / 4 := by
  intro F _ _ B k J hk hJA
  obtain ⟨hb, hmono, -, hlowAux, -⟩ := degreeErrorBounds e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (arithAllDegreesForm_12 k) := Nat.cast_nonneg _
  have hq : (arithAllDegreesForm_9 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (arithAllDegreesForm_12 k) + 1) := by
    simp only [arithAllDegreesForm_9, arithAllDegreesForm_12]
    push_cast
    ring
  have hq1Aux : 100 * ((B (arithAllDegreesForm_12 k) : ℝ) + 1) ≤ arithAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (arithAllDegreesForm_12 k) : ℝ) + 1)
        (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hq2Aux : 100 * (k : ℝ) ≤ arithAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hFinrank := hlowAux (arithAllDegreesForm_9 B k) 1 he
  rw [pow_one] at hFinrank
  have hab : 0 ≤ Real.log (finrank ℚ F) * logRootDiscriminant F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤
      (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    nlinarith
  have hqPCore : (arithAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤ J := by
    linarith
  have realAux_31 : 100 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
      (arithAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ0Aux : 0 < J := by linarith
  have hμ := valuePos_53 F
  have hLogEq_23 := logEq_44 F
  have hLog3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogEqBy_34 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * finrankExp_3 F ^ 2) ≤
      10 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hL1Aux : Real.log (9 * finrankExp_3 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJ0Aux, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hb
    unfold finrankExp_3
    nlinarith
  · have hle : B (arithAllDegreesForm_12 k) ≤ arithAllDegreesForm_9 B k := by
      have : (B (arithAllDegreesForm_12 k) : ℝ) ≤ arithAllDegreesForm_9 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (arithAllDegreesForm_12 k) : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
        (arithAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
        (arithAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
/-- 由多项式不等式推出e₀。 -/
theorem transLeHBGt (hE : NumberFieldFractionalIdealCond) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : NumberFieldCardCond_4 (fun F _ _ ι κ _ _ => HouseCond F ι κ) e₀ n (3 * a) B) :
    NumberFieldCardCond_4 (fun F _ _ ι κ _ _ => ArithAllDegreesFormCond_6 F ι κ) e₀ n a (arithAllDegreesForm_9 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak hJA
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM hMJ
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJ0Aux, hFieldTermLeMul, hB', hKStrictBound, frameAux_13⟩ := logBound_454 he F B k J hk hJA
  have hMonomialEq : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ normFinrank (z (u j)) ≤ normFinrank U ∧
      localHeight U ≤ localHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧ localHeight V ≤
          localHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧
      localHeight m ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ normFinrank m ≤ Real.log (9 * finrankExp_3 F ^ 2) :=
    fun j => expOneLeExp (fractionalIdealSpanSingleton hE) hconjInfinitePlace F (z (u j)) (hu j j.2).2.1
  choose U V m isUnitOfMulIsUnitLeft using hMonomialEq
  have hKBound : k ≤ arithAllDegreesForm_12 k := by unfold arithAllDegreesForm_12; nlinarith
  have hMulEqUnfold : 3 * k ≤ arithAllDegreesForm_12 k := by unfold arithAllDegreesForm_12; nlinarith
  have hCardEqHbound : Fintype.card (ArithAllDegreesFormCarrier_2 ι s) ≤ 3 * a := by
    simp only [ArithAllDegreesFormCarrier_2, Fintype.card_sum, Fintype.card_fin]
    omega
  have hCardEq_8 : Fintype.card (ArithAllDegreesFormCarrier_3 κ s) ≤ 3 * a := by
    simp only [ArithAllDegreesFormCarrier_3, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (arithAllDegreesForm_12 k) ≤ arithAllDegreesForm_9 B k := by
    unfold arithAllDegreesForm_9 arithAllDegreesForm_12
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have htLeRk := arithAllDegreesForm_19 F ι s J z u τ U V hJ0Aux frameAux_13 hz fun j =>
      ⟨(isUnitOfMulIsUnitLeft j).2.2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.1⟩
  have hslCore := renameInlMvPoly F ι κ s k (arithAllDegreesForm_9 B k)
      (B (arithAllDegreesForm_12 k)) J z ρ u U V m hk hQ hJ0Aux hρ fun j =>
    ⟨(isUnitOfMulIsUnitLeft j).1, (mul_le_mul_of_nonneg_left (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hLogNonneg_7⟩ := mulNeZeroProdNeZeroIff_2 F ι s k J z u g γ M U V m hk hs hJ0Aux hKStrictBound
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hMJ
    fun j => ⟨(isUnitOfMulIsUnitLeft j).2.1, (isUnitOfMulIsUnitLeft j).2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hkill⟩ :=
      hB F (ArithAllDegreesFormCarrier_2 ι s) (ArithAllDegreesFormCarrier_3 κ s) s (arithAllDegreesForm_12 k) (2 * J) hCardEqHbound hCardEq_8
    (by omega) (by omega) hFieldTermLeMul (elimAux_25 z U V) (mvPolyAux_129 ρ u m) (inrInl_11 u s) g (elimAux_28 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) htLeRk hslCore hst hM' hLogNonneg_7
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hKBound hkp, ?_⟩
  rw [elimEq_40, mvPolyEq_179] at hkill
  refine subfieldInl keyNull memRestrictSupportIffFinsupp
      (zeroLeOneOneMul memRestrictSupportIffFinsupp aevalRename) depEqCoeff aevalRename grpOverAevalX
    mvPolyInductionOn_2 p ι κ n s k (arithAllDegreesForm_12 k) (fun l => σ (z l))
        (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn hMulEqUnfold ?_ (fun j hj => (hu j hj).1) hkill
  have hprodA : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact isUnitAux_33 _ hprodA
end Arithmetic.AllDegreesForm.KeepKeep
end
end
end

/- P.M84219 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeep
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard Arithmetic.HomogSquarefreeCond FpDual
/-- 按条件分段定义inlAux_13。 -/
private def inlAux_13 (q r : ℕ) (h o A J c : ℝ) (x : ArithAllDegreesFormCarrier r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c
/-- 逐点验证inlAux_13恒等式。 -/
private theorem inlEq_45 (q r : ℕ) (h o A J c : ℝ) :
    inlAux_13 q r h o A J c ∘ elimInl r = betaAux q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [inlAux_13, betaAux, elimInl]
  · simp [inlAux_13, betaAux, elimInl]
/-- 清分母后证明乘积的上界。 -/
private theorem inlBound_5 {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : ArithAllDegreesFormCarrier r → ℝ}
    (ho : 0 ≤ o)
    (hOLeH : o ≤ h) (hA : 0 ≤ A) (hALeAdd : A ≤ q * h + o) (hJ0Aux : 0 < J) (hJA : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (hallAux : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : ArithAllDegreesFormCarrier r) :
    ℓ x ≤ inlAux_13 q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      inlAux_13 q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ inlAux_13 q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans hOLeH
  have coeffAux_59 : 0 ≤ q * h := mul_nonneg hq hh
  have hLe_64 : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold inlAux_13
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0Aux.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ hJ0Aux]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') hJ0Aux.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0Aux.ne']
      exact hc
    · rw [div_le_iff₀ hJ0Aux]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact hallAux x, ?_, by positivity⟩
    rw [div_le_iff₀ hJ0Aux]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
/-- 用反证法证明e₀。 -/
theorem unfoldLeRfl {e₀ : ℕ} (he : 1 ≤ e₀) (hcomapEq : NumberFieldMvPolyCond_14) (B : ℕ → ℕ) (s : ℕ)
    (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (hcert : IhCasesCond q s memSupportIffCoeffSum kf) (hB : NumberFieldCardCond_4 (fun F _ _ ι κ _ _ => ArithAllDegreesFormCond_6 F ι κ) e₀
        (memSupportIffCoeffSum (cardMaxCandidateOrder s q n) + 1)
      (max (maxCandidateOrder q n ^ 2 + 11) (memSupportIffCoeffSum (cardMaxCandidateOrder s q n) + 1)) B) :
    NumberFieldMvPolyCond_15 q (1 / (n + 1)) e₀ (maxCandidateOrder_2 B s memSupportIffCoeffSum kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy intermediateFieldAdjoin_53
  by_contra hcon
  unfold maxCandidateOrder_2 arithAllDegreesForm_5 at intermediateFieldAdjoin_53
  obtain ⟨hgk, -, hMulEqMulLeMul, hk2Aux, hmkCore, hdegAux, hr2Aux, hLBound, hKLeJ⟩ :=
    maxCandidateOrderUnfold s (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) (kf (cardMaxCandidateOrder s q n)) 1 q n le_rfl hq
  set l := cardMaxCandidateOrder s q n
  set m := memSupportIffCoeffSum l
  set κ := kf l
  set r := maxCandidateOrder q n
  set k := arithAbelianHeights_8 s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * submMaxBeta q s l m + 9 + Q) + Q with hΦ
  set hgt := AbcStatement.ht ((a : F) / b)
  set N := truncatedRadical q G a b
  set o := logFinrank_7 q r F H
  obtain ⟨hR0Aux, hmono, -, hpowA, -⟩ := degreeErrorBounds e₀ F
  have hd1Core : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg hd1Core]
  have indepAux_39 : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have hoe : o = 100 * ((q : ℝ) + r) ^ 5 *
      (H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F)) := rfl
  have hPrimrecSuccEq : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [hoe]
    linarith
  have hFieldTermLeMul := hpowA Φ 1 he
  have hHahnSeriesEq_5 : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * submMaxBeta q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have haE : (0 : ℝ) ≤ submMaxBeta q s l m := Nat.cast_nonneg _
  have hPrimrecSuccEqZero_3 : (3 * (submMaxBeta q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + logRootDiscriminant F) =
        (3 * (submMaxBeta q s l m : ℝ) + 9 + Q) * o + Q *
            (H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F)) := by
      rw [hHahnSeriesEq_5, hoe]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F)) :=
      mul_nonneg hAevalGtElim (by linarith)
    linarith
  have hByEq_109 : degreeError e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have hONonneg_2 : 0 ≤ o := by linarith
  have hOLeH : o ≤ hgt := (le_mul_of_one_le_left hONonneg_2 (by linarith)).trans hPrimrecSuccEqZero_3
  have hExpEqExpLeExp_4 : (3 * (submMaxBeta q s l m : ℝ) + 8) * o ≤ hgt :=
      (mul_le_mul_of_nonneg_right (by linarith) hONonneg_2).trans hPrimrecSuccEqZero_3
  have hIsOpenEqErase : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) hONonneg_2).trans hPrimrecSuccEqZero_3
  have listHeightLog : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := hcomapEq F q r (submMaxBeta_2 q m) G H a b hr2Aux hG hH hHG hb hy hOLeH
  set G' := mvPolyAux_46 j G
  replace fd : NumberFieldMvPolyRelInlData q r (submMaxBeta_2 q m) G' hgt N A o z s₀ n₀ M := fd
  have hCoeffEqBy : G'.IsHomogeneous q := (arithAux_47 (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨wittVectorSubfield_16, u₀, w₀, weierstrassCurve_32, hrootsAux_8, hLead⟩ :=
      hcoefMvPoly F q j G o (by omega) hG hsq fd.lead hONonneg_2 fd.castNonnegDivNonneg.2.2.2
  set J := arithAux_25 1 q m hgt with hJA
  have hMvPolyEqCoeff : J = 10 * (2 * (submMaxBeta_2 q m : ℝ) + 9 * q) * hgt := by
    rw [hJA, arithAux_25]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ submMaxBeta_2 q m := Nat.cast_nonneg _
  have hLe_64 : 0 ≤ (submMaxBeta_2 q m : ℝ) * hgt := mul_nonneg hK0 listHeightLog.le
  have coeffAux_59 : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' listHeightLog.le
  have hJ0Aux : 0 < J := by rw [hMvPolyEqCoeff]; positivity
  have hPowEqLeSelfPow_3 : 8 * (((submMaxBeta_2 q m : ℝ) + q + 1) * hgt) ≤ J := by rw [hMvPolyEqCoeff]; linarith
  have hMulEq_79 : 90 * q * hgt ≤ J := by rw [hMvPolyEqCoeff]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((submMaxBeta_2 q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := inlAux_13 q r hgt o A J c
  have hwt := inlBound_5 (K := submMaxBeta_2 q m) (ℓ := fun x => localHeight (z x))
      (by omega : 1 ≤ r) hONonneg_2 hOLeH
    fd.range.1 fd.range.2 hJ0Aux hPowEqLeSelfPow_3 fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have hLe_54 : τ ∘ elimInl r = betaAux q r hgt o A J (fun _ => c) :=
      inlEq_45 q r hgt o A J c
  set γ := inlAux_4 1 q r s l m κ (τ ∘ elimInl r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨g0A, g1⟩ := maxCandidateOrderUnfold_2 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq listHeightLog hONonneg_2
    (by rw [Nat.cast_one, mul_one]; exact hExpEqExpLeExp_4) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, contMap⟩ := hdUnfold 1 q n s m κ hgt o A (fun _ => c) le_rfl hq listHeightLog hONonneg_2
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) hONonneg_2).trans hPrimrecSuccEqZero_3)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← hLe_54] at g0A g1 g2 contMap
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr2Aux hr2Aux
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at hdegAux
    omega
  have hC := hB F (ArithAllDegreesFormCarrier r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard hmkCore)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hMulEqDivMulCancel : ∀ x, localHeight (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have toNatAux_17 : ∀ i, TotalDegreeCoeffCond k Q J (mvPolyAux_33 r (submMaxBeta_2 q m) G' s₀ n₀ M i) ∧
      eval z (mvPolyAux_33 r (submMaxBeta_2 q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := systemAux_3 F q r
        (submMaxBeta_2 q m) G' s₀ n₀ M o hr2Aux hCoeffEqBy hONonneg_2 fd.castNonnegDivNonneg.2.2.2 fd.castNonnegDivNonneg.1 fd.castNonnegDivNonneg.2.1
      fd.castNonnegDivNonneg.2.2.1 i
    refine ⟨⟨d1.trans hdegAux, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) hAevalGtElim
    linarith
  have hXMemBound : ∀ i < 2, submAux_151 q s l m κ i ≤ k ∧ z (inlAux_19 r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ submAux_151 q s l m κ i * (normFinrank (z (inlAux_19 r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((submMaxBeta_2 q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          normFinrank (z (inlAux_19 r 0)) := by
        have hSphereMem : (submMaxBeta_2 q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤
            normFinrank (z (.inl 7)) :=
          fd.mvP4
        show _ ≤ normFinrank (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, g0A,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJ0Aux.le)
            (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ normFinrank (z (inlAux_19 r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        contMap.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJ0Aux.le)
            (Nat.cast_nonneg _))⟩
  have hInlDistinct : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * wittVectorSubfield_16 ≠ 0 := by
    obtain ⟨e1, e2, e3A, e4, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) e3A) e4)
        fd.lead) weierstrassCurve_32
  have hMvPolyLeNorm : normFinrank (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * wittVectorSubfield_16) ≤ k * J := by
    have e0 := (arithAllDegreesForm_7 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * wittVectorSubfield_16) 1).2
    have e1 := (arithAllDegreesForm_7 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') wittVectorSubfield_16).1
    have e2 := (arithAllDegreesForm_7 F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have e3A := (arithAllDegreesForm_7 F (s₀ * n₀ * M) (z (.inl 0))).1
    have e4 := (arithAllDegreesForm_7 F (s₀ * n₀) M).1
    have e5 := (arithAllDegreesForm_7 F s₀ n₀).1
    have hs0 : localHeight s₀ ≤ o := (le_mul_of_one_le_left (valueNonneg_7 _) hr1).trans fd.castNonnegDivNonneg.1
    have h01Aux : localHeight (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff
          (Finsupp.single 1 q) from NumberFieldMvPolyCond_36.rangeCoeffEqCoeff hCoeffEqBy]
      exact fd.castNonnegDivNonneg.2.2.2 _
    have hMulEqBy_37 : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have hq2Aux : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right hMulEqBy_37 hJ0Aux.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left hMulEq_79 (by positivity)
    have t3A : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right hq2Aux listHeightLog.le
    have univPiFinset : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.castNonnegDivNonneg.2.1, fd.castNonnegDivNonneg.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, hMvPolyEqAeval, hkp, hkill⟩ := hC z (mvPolyAux_33 r (submMaxBeta_2 q m) G' s₀ n₀ M) (inlAux_19 r)
    (submAux_151 q s l m κ) τ γ _ hMulEqDivMulCancel toNatAux_17 hXMemBound hInlDistinct hMvPolyLeNorm
  simp only [map_mul, IsUnit.mul_iff] at hMvPolyEqAeval
  obtain ⟨⟨⟨⟨⟨us, un⟩, matrixAux_133⟩, arithActionDistBound⟩, hZMod_2⟩, hMatrix_31⟩ := hMvPolyEqAeval
  obtain ⟨θ, hθ, hPoint_4⟩ := rangeCoeffEval F p σ q G' wittVectorSubfield_16 u₀ w₀ (by omega) hCoeffEqBy hrootsAux_8 hZMod_2 hMatrix_31
  obtain ⟨E, hE⟩ := AlgA.arithAlg q s l m κ r k (hcert l) (by omega) hr2Aux hLBound le_rfl p hkp
      (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) hZMod_2 hθ us un matrixAux_133 τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (mvPolyAux_33 r (submMaxBeta_2 q m) G' s₀ n₀ M i)) =
      mvPolyAux_33 r (submMaxBeta_2 q m) (mvPolyAux_67 (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [finCasesMvPoly, hPoint_4]
  rw [← hρ] at hE
  exact mapPowCoeffEq p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) arithActionDistBound (hkill _ hE)
end Arithmetic.AllDegreesForm.KeepKeep
end
end

/- P.M90425 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open NumberField Module
open Arithmetic.E (ExpBd)
/-- 由整数约束推出幂的上界。 -/
private theorem powStrictBound_13 {X e s N : ℕ} (h : e * X + s < N) : 2 ^ s * X ^ e < 2 ^ N := by
  have h₁ : X ^ e ≤ 2 ^ (X * e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left X.lt_two_pow_self.le e
  calc 2 ^ s * X ^ e ≤ 2 ^ s * 2 ^ (X * e) := Nat.mul_le_mul_left _ h₁
    _ = 2 ^ (s + X * e) := (pow_add 2 s (X * e)).symm
    _ < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by rw [mul_comm X e]; omega)
/-- 由pow_log_le_self推出幂的上界。 -/
private theorem logBound_213 {y : ℕ} (hy : y ≠ 0) :
    2 ^ Nat.log 2 y ≤ y ∧ y < 2 * 2 ^ Nat.log 2 y := by
  refine ⟨Nat.pow_log_le_self 2 hy, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) y
  rwa [pow_succ, mul_comm] at h
/-- 由多项式不等式推出幂的上界。 -/
private theorem jLePow {Q j : ℕ} (hQ : 100 ≤ Q) (h : 2 ^ j ≤ 2 * Q ^ 42) :
    j ≤ Q ^ 2 := by
  have h₀ : 42 * Q + 1 < Q ^ 2 := by nlinarith
  have h₁ : 2 ^ 1 * Q ^ 42 < 2 ^ (Q ^ 2) := powStrictBound_13 h₀
  rw [pow_one] at h₁
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega : 2 ^ j < 2 ^ (Q ^ 2))).le
/-- 由多项式不等式推出和式的上界。 -/
private theorem addLePow_27 {X n p : ℕ} (hX : 100 ≤ X) (hn : 1 ≤ n) (hNLeX : n ≤ X)
    (hp : 2 ^ p ≤ 8 * (X ^ (200 * n)) ^ 4) : p + 1 ≤ X ^ 4 := by
  have hPowEq_210 : n * X ≤ X ^ 2 := by nlinarith
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have hMulEqMulPos_3 : 1 ≤ n * X := Nat.mul_pos hn (by omega)
  have h₀ : 200 * n * 4 * X + 4 < X ^ 4 := by nlinarith [Nat.mul_le_mul hX₂ hPowEq_210]
  have h₁ : 2 ^ 4 * X ^ (200 * n * 4) < 2 ^ (X ^ 4) := powStrictBound_13 h₀
  rw [← pow_mul] at hp
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num] at h₁
  have h₂ : 2 ^ (p + 1) < 2 ^ (X ^ 4) := by
    rw [pow_succ]
    omega
  have h₃ := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h₂
  omega
/-- 由多项式不等式推出indicator2的上界。 -/
private theorem indicatorEqLeLog (F : Type) [Field F] [NumberField F] :
    (indicator2 F : ℝ) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (finrank ℚ F) = k := ⟨_, rfl⟩
  have hcongAux_3 : (indicator2 F : ℝ) = k + 2 := by
    unfold indicator2
    rw [hk]
    push_cast
    ring
  rw [hcongAux_3]
  rcases Nat.lt_or_ge 1 (finrank ℚ F) with h | h
  · have h₁ : 2 ^ (k - 1) < finrank ℚ F := by
      have := Nat.pow_pred_clog_lt_self 2 h
      rwa [hk, Nat.pred_eq_sub_one] at this
    have h₂ : (2 : ℝ) ^ (k - 1) < (finrank ℚ F : ℝ) := by exact_mod_cast h₁
    have h₃ := Real.log_lt_log (by positivity) h₂
    rw [Real.log_pow] at h₃
    have h₄ := Real.log_two_gt_d9
    have h₅ : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ k - 1 + 1)
    have h₆ : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h₄.le h₆]
  · have hk₀ : k = 0 := by
      rw [← hk]
      exact Nat.clog_of_right_le_one h 2
    rw [hk₀]
    push_cast
    linarith
/-- 由整数约束推出幂的上界。 -/
private theorem finsuppLeCard {n p r Q V X : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hQLeX : Q ≤ X)
    (hV : V ≤ X ^ 13) (hp : p + 1 ≤ X ^ 4) (hr : r + 1 ≤ X ^ 2) :
    Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ X ^ (200 * n) :=
  calc Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n)
      ≤ X ^ 100 * X ^ 13 * ((X ^ 4) ^ n * (X ^ 2) ^ n) := by gcongr
    _ = X ^ (113 + 6 * n) := by ring
    _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right hX (by omega)
/-- 由多项式不等式推出幂的上界。 -/
private theorem degreeErrorLeDiscriminant {n X U : ℕ} (hX : 100 ≤ X) (hNLeX : n ≤ X) (hn : 1 ≤ n)
    (hU : X ^ (200 * n) = U) : 10 ^ 6 * (ExpBd 2000 n + 1) ^ 3 ≤ U ^ 60 := by
  have hMinEqMinLeRight : ExpBd 2000 n ≤ n + 2000 := by
    unfold ExpBd
    omega
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have hX₃ : 1000000 ≤ X ^ 3 := by nlinarith
  have hMaxEq_17 : ExpBd 2000 n + 1 ≤ X ^ 3 := by nlinarith
  have h₁₀ : 10 ^ 6 ≤ X ^ 3 := by
    norm_num
    exact hX₃
  calc 10 ^ 6 * (ExpBd 2000 n + 1) ^ 3 ≤ X ^ 3 * (X ^ 3) ^ 3 :=
        Nat.mul_le_mul h₁₀ (Nat.pow_le_pow_left hMaxEq_17 3)
    _ = X ^ 12 := by ring
    _ ≤ X ^ (200 * n * 60) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ = U ^ 60 := by rw [← hU, pow_mul]
/-- 由线性关系推出幂的上界。 -/
private theorem powBoundAux_380 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 1 ≤ Q) (hE : 12000 * n * K ≤ E) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) : (U : ℝ) ^ (60 * K) ≤ B * a ^ E := by
  have e₁ : (U : ℝ) ^ (60 * K) = (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K) := by
    rw [← hU, Nat.cast_pow, Nat.cast_mul, ← pow_mul, mul_pow]
    have e : 200 * n * (60 * K) = 12000 * n * K := by ring
    rw [e]
  have e₂ : (B : ℝ) = (2 * (Q : ℝ)) ^ E := by
    rw [hB]
    push_cast
    ring
  have hQ₁ : (1 : ℝ) ≤ 2 * Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  rw [e₁, e₂]
  calc (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K)
      ≤ (Q : ℝ) ^ (12000 * n * K) * (2 * a) ^ (12000 * n * K) := by gcongr
    _ = (2 * (Q : ℝ)) ^ (12000 * n * K) * a ^ (12000 * n * K) := by ring
    _ ≤ (2 * (Q : ℝ)) ^ E * a ^ E := by gcongr
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_431 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 2 ≤ Q)
    (hK : n + 1 ≤ K) (hBoundedDegreeMemUniv : E = 12000 * n * K ^ 2) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) :
    ((U : ℝ) ^ 60 * 3 ^ (100 * n ^ 2)) ^ K ≤ B * a ^ E := by
  have hsum : 12000 * n * K + 100 * n ^ 2 * K ≤ E := by
    rw [hBoundedDegreeMemUniv]
    calc _ ≤ 12000 * n * K * (n + 1) := by nlinarith [Nat.zero_le (n ^ 2 * K)]
      _ ≤ 12000 * n * K * K := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h₃ : (2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) ≤ B := by
    rw [hB]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) hsum))
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc _ ≤ ((2 * Q) ^ (12000 * n * K) : ℕ) * a ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) :=
        mul_le_mul_of_nonneg_right (powBoundAux_380 ha hca (by omega) le_rfl rfl hU) (by positivity)
    _ = ((2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) : ℕ) * a ^ (12000 * n * K) := by
      push_cast; ring
    _ ≤ B * a ^ E := mul_le_mul (Nat.cast_le.2 h₃)
        (pow_le_pow_right₀ ha ((Nat.le_add_right _ _).trans hsum)) (by positivity) (by positivity)
/-- 改写后证明logRootDiscriminant非负。 -/
private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
/-- 由线性关系推出对数至少为一。 -/
private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have h : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  linarith [Real.log_nonneg h]
/-- 由线性关系推出对数非负。 -/
private theorem logNonneg_32 (F : Type) [Field F] [NumberField F] :
    0 ≤ logAux_4 F ∧
      logAux_4 F ≤ 5 * (1 + Real.log (finrank ℚ F)) + 2 * logRootDiscriminant F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hd₀ : (0 : ℝ) < finrank ℚ F := by linarith
  have hL := Real.log_nonneg hd
  have hD := valueNonneg_11 F
  have e : Real.log (3 * finrankExp F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
    unfold finrankExp
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) by ring]
    rw [Real.log_mul (mul_pos (by norm_num) (pow_pos hd₀ 2)).ne' (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (pow_pos hd₀ 2).ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h₆ : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have hPowDivisibility_2 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  unfold logAux_4
  rw [e]
  constructor <;> linarith
/-- 由整数约束推出和式的上界。 -/
private theorem addLePow_35 {r n c d X : ℕ} (hr : r ≤ 40 * n * d) (hd : d ≤ 3 * c)
    (hnc : 100 * (n * c) ≤ X) (hX : 100 ≤ X) : r + 1 ≤ X ^ 2 := by
  have h₁ : 40 * n * d ≤ 120 * (n * c) :=
    calc 40 * n * d ≤ 40 * n * (3 * c) := Nat.mul_le_mul_left _ hd
      _ = 120 * (n * c) := by ring
  have h₂ : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X hX
  omega
/-- 由线性关系推出幂的上界。 -/
private theorem cardLePow {q u b a D s f e J : ℝ} (hq : 0 ≤ q) (hs : s ≤ 5 * a + 2 * D)
    (h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + f) (h₁ : 5 * a + 9 * a ^ 2 + f ≤ u ^ 3) (hLogBound_46 : q ≤ u)
    (h₃ : 3 * q ≤ b) (hD : 0 ≤ D) (maxAux_112 : u ^ 4 ≤ e) (hJA : b * D + e ≤ J) :
    q * (s + (9 * a ^ 2 + D) + f) ≤ J := by
  have hu : 0 ≤ u := hq.trans hLogBound_46
  have h₄ := mul_le_mul_of_nonneg_left hs hq
  have h₅ : q * (5 * a + 9 * a ^ 2 + f) ≤ u ^ 4 :=
    calc q * (5 * a + 9 * a ^ 2 + f) ≤ u * u ^ 3 := mul_le_mul hLogBound_46 h₁ h₀ hu
      _ = u ^ 4 := by ring
  have h₆ := mul_le_mul_of_nonneg_right h₃ hD
  linarith
/-- 由线性关系推出乘积的上界。 -/
private theorem liftIff {w s ℓ a D u b e J : ℝ} (hw : 0 ≤ w) (hs : s ≤ 5 * a + 2 * D)
    (hℓ : ℓ ≤ u ^ 13) (hau : a ≤ u) (hIdealGtElim : u ≤ u ^ 13) (hu : 24 * u ^ 13 ≤ u ^ 14)
    (maxAux_112 : u ^ 14 ≤ e) (he : 0 ≤ e) (hb : 1 ≤ b) (hD : 0 ≤ D) (hJA : b * D + e ≤ J) :
    4 * (w * (s + ℓ)) ≤ 10 * w * J := by
  have h₁ := mul_le_mul_of_nonneg_right hb hD
  have h₂ : 4 * (s + ℓ) ≤ 10 * J := by linarith
  calc 4 * (w * (s + ℓ)) = w * (4 * (s + ℓ)) := by ring
    _ ≤ w * (10 * J) := mul_le_mul_of_nonneg_left h₂ hw
    _ = 10 * w * J := by ring
/-- 由多项式不等式推出SubmCondCond_14。 -/
theorem transLeArith : SubmCondCond_14 := by
  intro F _ _ n m J hn hnm hJA
  have hm : 1 ≤ m := hn.trans_le hnm
  obtain ⟨Q, hQ⟩ : ∃ Q, 100 * m ^ 3 = Q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, Arithmetic.E.WidthExpThry.max5 n * 530 = K := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, maxConstantFamily n = E := ⟨_, rfl⟩
  obtain ⟨B, hMatrixBound_2⟩ : ∃ B, constantFamilyComparisonConstant n m = B := ⟨_, rfl⟩
  have hBoundedDegreeMemUniv : E = 12000 * n * K ^ 2 := by
    rw [← hE, ← hK]
    rfl
  have hB : B = (2 * Q) ^ E := by
    rw [← hMatrixBound_2, constantFamilyComparisonConstant, hE, ← hQ]
    congr 1
    ring
  unfold logFinrank_9 at hJA
  rw [hE, hMatrixBound_2] at hJA
  rw [hQ, hMatrixBound_2]
  have hParEq_2 : 100 ≤ Q := by
    have := Nat.one_le_pow 3 m hm
    omega
  have hMulEqBy_54 : 100 * n ≤ Q := by
    rw [← hQ]
    exact Nat.mul_le_mul_left 100 (hnm.trans (Nat.le_self_pow (by norm_num) m))
  have hNLeQ : n ≤ Q := by omega
  have extAux_14 : n + 4 ≤ K := by
    rw [← hK, Arithmetic.E.WidthExpThry.max5]
    omega
  have hK₂ : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  have hMulEqAdm : 100 ≤ E := by
    rw [hBoundedDegreeMemUniv]
    nlinarith
  have hMulEqBy_38 : 12000 * n * K ≤ E := by
    rw [hBoundedDegreeMemUniv]
    exact Nat.mul_le_mul_left _ hK₂
  refine ⟨?_, ?_⟩
  · rw [hB]
    calc Q ^ 13 ≤ (2 * Q) ^ 13 := Nat.pow_le_pow_left (by omega) 13
      _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a, mvPowerSeriesSlice⟩ : ∃ a, 1 + Real.log (finrank ℚ F) = a := ⟨_, rfl⟩
  obtain ⟨D, discrAux_5⟩ : ∃ D, logRootDiscriminant F = D := ⟨_, rfl⟩
  rw [mvPowerSeriesSlice, discrAux_5] at hJA
  have ha : 1 ≤ a := mvPowerSeriesSlice ▸ oneLeLog_9 F
  have hD : 0 ≤ D := discrAux_5 ▸ valueNonneg_11 F
  obtain ⟨c, hc⟩ : ∃ c, ⌈a⌉₊ = c := ⟨_, rfl⟩
  have hac : a ≤ c := hc ▸ Nat.le_ceil a
  have hc₁ : 1 ≤ c := by exact_mod_cast ha.trans hac
  have hca : (c : ℝ) ≤ 2 * a := by
    have := hc ▸ Nat.ceil_lt_add_one (zero_le_one.trans ha)
    linarith
  have hcongAux_3 : indicator2 F ≤ 3 * c := by
    have h := indicatorEqLeLog F
    rw [mvPowerSeriesSlice] at h
    have h' : (indicator2 F : ℝ) ≤ 3 * c := h.trans (by linarith)
    exact_mod_cast h'
  obtain ⟨X, hX⟩ : ∃ X, Q * c = X := ⟨_, rfl⟩
  have hQLeX : Q ≤ X := hX ▸ Nat.le_mul_of_pos_right Q hc₁
  have hcXCore : 100 * c ≤ X := hX ▸ Nat.mul_le_mul_right c hParEq_2
  have hnc : 100 * n * c ≤ X := hX ▸ Nat.mul_le_mul_right c hMulEqBy_54
  have hPowLtPowIffRight : 100 ≤ X := hParEq_2.trans hQLeX
  have hNLeX : n ≤ X := hNLeQ.trans hQLeX
  have ec2 : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X hPowLtPowIffRight
  obtain ⟨U, hU⟩ : ∃ U, X ^ (200 * n) = U := ⟨_, rfl⟩
  have hPowEqPowLePowRight_71 : X ^ 2 ≤ U := hU ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have evalAux_31 : X ≤ U := (Nat.le_self_pow two_ne_zero X).trans hPowEqPowLePowRight_71
  have hPowLtPowIffRight_3 : 400 ≤ U := by omega
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have hPowLtPowIffRight_2 : (400 : ℝ) ≤ U := by exact_mod_cast hPowLtPowIffRight_3
  obtain ⟨V, hV⟩ : ∃ V, 10 ^ 13 * n ^ 6 * indicator2 F ^ 2 = V := ⟨_, rfl⟩
  have hIndicatorEqEqBy : 2 ≤ indicator2 F := by
    unfold indicator2
    omega
  have hEqAux_39 : V ≤ X ^ 13 := by
    have h₁ : n ^ 6 ≤ n ^ 13 := Nat.pow_le_pow_right hn (by norm_num)
    have h₂ : c ^ 2 ≤ c ^ 13 := Nat.pow_le_pow_right hc₁ (by norm_num)
    rw [← hV, ← hX]
    calc 10 ^ 13 * n ^ 6 * indicator2 F ^ 2 ≤ 10 ^ 13 * n ^ 6 * (3 * c) ^ 2 := by gcongr
      _ = 9 * 10 ^ 13 * (n ^ 6 * c ^ 2) := by ring
      _ ≤ 100 ^ 13 * (n ^ 13 * c ^ 13) := by
        gcongr
        norm_num
      _ = (100 * n) ^ 13 * c ^ 13 := by ring
      _ ≤ (Q * c) ^ 13 := by
        rw [mul_pow Q]
        gcongr
  have hParEq : 8 ≤ V := by
    have hx : 1 ≤ n ^ 6 * indicator2 F ^ 2 := Nat.mul_pos (pow_pos hn 6) (pow_pos (by omega) 2)
    rw [← hV, mul_assoc]
    calc 8 ≤ 10 ^ 13 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  obtain ⟨p, hp⟩ : ∃ p, Nat.log 2 (8 * U ^ 4) = p := ⟨_, rfl⟩
  obtain ⟨j₀, hj⟩ : ∃ j₀, Nat.log 2 (2 * Q ^ 42) = j₀ := ⟨_, rfl⟩
  obtain ⟨hp₁, hp₂⟩ :=
    hp ▸ logBound_213 (y := 8 * U ^ 4) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)).ne'
  obtain ⟨hj₁, hj₂⟩ :=
    hj ▸ logBound_213 (y := 2 * Q ^ 42) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 42)).ne'
  have hpX : p + 1 ≤ X ^ 4 := addLePow_27 hPowLtPowIffRight hn hNLeX (hU ▸ hp₁)
  have hcountA : ∀ r : ℕ, r ≤ 40 * n * indicator2 F →
      Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U := by
    intro r hr
    have hr₂ : r + 1 ≤ X ^ 2 :=
      addLePow_35 hr hcongAux_3 (by rw [← mul_assoc]; exact hnc) hPowLtPowIffRight
    exact hU ▸ finsuppLeCard hn (by omega) hQLeX hEqAux_39 hpX hr₂
  have hkeyAux : (U : ℝ) ^ (60 * K) ≤ B * a ^ E :=
    powBoundAux_380 ha hca (by omega) hMulEqBy_38 hB (hX ▸ hU)
  have hB₁ : (1 : ℝ) ≤ B := by
    have : 1 ≤ B := hB ▸ Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hJs : (B : ℝ) * D + B * a ^ E ≤ J := by
    rw [← mul_add]
    exact hJA
  have hBD : 0 ≤ (B : ℝ) * D := mul_nonneg (by linarith) hD
  obtain ⟨t, hUt, htKCore, algebraMapAux_156⟩ := AbcPoly.maxUnfold n ((U : ℝ) ^ 60) J hn (one_le_pow₀ hU₁) (by
    rw [hK]
    exact (powBoundAux_431 ha hca (by omega) (by omega) hBoundedDegreeMemUniv hB (hX ▸ hU)).trans (by linarith))
  have hcU : (c : ℝ) ≤ U := by exact_mod_cast (by omega : c ≤ U)
  have haU : a ≤ U := hac.trans hcU
  have hAddGt : (U : ℝ) ≤ (U : ℝ) ^ 2 := le_self_pow₀ hU₁ (by norm_num)
  have hNormLeExp : 400 * (U : ℝ) ^ 2 ≤ (U : ℝ) ^ 3 := by
    rw [show (U : ℝ) ^ 3 = U * U ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hPowLtPowIffRight_2 (by positivity)
  have naturalAux_47 : (U : ℝ) ^ 4 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have hPowEqPowLePowRight_20 : (U : ℝ) ^ 14 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have hPowEqBy_103 : 24 * (U : ℝ) ^ 13 ≤ (U : ℝ) ^ 14 := by
    rw [show (U : ℝ) ^ 14 = U * U ^ 13 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hPowEqLeSelfPow_29 : (U : ℝ) ≤ (U : ℝ) ^ 13 := le_self_pow₀ hU₁ (by norm_num)
  obtain ⟨hCard4, hS₁⟩ := logNonneg_32 F
  rw [mvPowerSeriesSlice, discrAux_5] at hS₁
  have hSubmLeM : logFinrank_2 F = 9 * a ^ 2 + D := by
    rw [← mvPowerSeriesSlice, ← discrAux_5]
    rfl
  have hToBlocksEqSym : indicatorEq_3 F n ≤ (U : ℝ) := by
    have h₁ : 100 * n * indicator2 F ≤ X ^ 2 :=
      calc 100 * n * indicator2 F ≤ 100 * n * (3 * c) := Nat.mul_le_mul_left _ hcongAux_3
        _ = 3 * (100 * n * c) := by ring
        _ ≤ 100 * X := by omega
        _ ≤ X ^ 2 := ec2
    have h₂ : (100 * n * indicator2 F) ^ (n + 3) ≤ U :=
      calc (100 * n * indicator2 F) ^ (n + 3) ≤ (X ^ 2) ^ (n + 3) := Nat.pow_le_pow_left h₁ _
        _ = X ^ (2 * n + 6) := by ring
        _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = U := hU
    unfold indicatorEq_3
    exact_mod_cast h₂
  have hIndicatorEqEqBy_2 : 0 ≤ indicatorEq_3 F n := by
    unfold indicatorEq_3
    positivity
  have mvPowerSeriesPderiv_2 : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U :=
      hU ▸ (Nat.pow_le_pow_left hQLeX 100).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast this
  have hPowEqBy_186 : 3 * (Q : ℝ) ^ 100 ≤ B := by
    have : 3 * Q ^ 100 ≤ B := by
      rw [hB]
      calc 3 * Q ^ 100 ≤ 2 ^ 100 * Q ^ 100 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (2 * Q) ^ 100 := (mul_pow 2 Q 100).symm
        _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hsize : (Q : ℝ) ^ 100 * (logAux_4 F + logFinrank_2 F + indicatorEq_3 F n) ≤ J := by
    rw [hSubmLeM]
    have ha₂ : a ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) haU 2
    have h₁ : 5 * a + 9 * a ^ 2 + indicatorEq_3 F n ≤ (U : ℝ) ^ 3 := by linarith
    have h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + indicatorEq_3 F n := by
      have := sq_nonneg a
      linarith
    exact cardLePow (by positivity) hS₁ h₀ h₁ mvPowerSeriesPderiv_2 hPowEqBy_186 hD (naturalAux_47.trans hkeyAux) hJs
  have hLogEqBy_82 : Real.log (((U ^ 13 : ℕ) : ℝ) + 1) ≤ (U : ℝ) ^ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((U ^ 13 : ℕ) : ℝ) + 1 by positivity)
    push_cast at this ⊢
    linarith
  have hlift : 4 * indicatorEqLog F n (U ^ 13) ≤ V * J := by
    have hw : (0 : ℝ) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (indicator2 F : ℝ) ^ 2 := by positivity
    have hVr : (V : ℝ) = 10 * (10 ^ 12 * (n : ℝ) ^ 6 * (indicator2 F : ℝ) ^ 2) := by
      rw [← hV]
      push_cast
      ring
    unfold indicatorEqLog
    rw [hVr]
    exact liftIff hw hS₁ hLogEqBy_82 haU hPowEqLeSelfPow_29 hPowEqBy_103 (hPowEqPowLePowRight_20.trans hkeyAux) (by linarith) hB₁ hD hJs
  have hIndicatorEqEq : indicator2 F ≤ U := by omega
  have hdegAux : logFinrank_5 F ≤ t := by
    have h₁ : 10 * a ≤ (X : ℝ) := by
      have : ((100 * c : ℕ) : ℝ) ≤ X := by exact_mod_cast hcXCore
      push_cast at this
      linarith
    have h₂ : (X : ℝ) ^ 2 ≤ U := by exact_mod_cast hPowEqPowLePowRight_71
    have h₃ : logFinrank_5 F = 100 * a ^ 2 := by
      rw [← mvPowerSeriesSlice]
      rfl
    rw [h₃]
    calc 100 * a ^ 2 = (10 * a) ^ 2 := by ring
      _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h₁ 2
      _ ≤ U := h₂
      _ ≤ (U : ℝ) ^ 60 := le_self_pow₀ hU₁ (by norm_num)
      _ ≤ _ := hUt
  have hByEq_16 : logRootDiscriminant F ≤ logFinrank_2 F := by
    rw [hSubmLeM, discrAux_5]
    have := sq_nonneg a
    linarith
  have hlevel : 10 ^ 6 * ((ExpBd 2000 n : ℝ) + 1) ^ 3 ≤ t := by
    have h₁ : ((10 ^ 6 * (ExpBd 2000 n + 1) ^ 3 : ℕ) : ℝ) ≤ ((U ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast degreeErrorLeDiscriminant hPowLtPowIffRight hNLeX hn hU
    push_cast at h₁
    have e : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    rw [e]
    exact h₁.trans hUt
  exact ⟨V, U, p, j₀, t, ⟨hParEq_2, hn, hNLeQ, hParEq, hUt⟩,
    ⟨by omega, hp₁, by omega, hj₁, jLePow hParEq_2 hj₁⟩, hcountA, ⟨hIndicatorEqEq, hdegAux⟩,
    ⟨hlift, hCard4, hByEq_16, hsize⟩, ⟨hlevel, htKCore, algebraMapAux_156⟩⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M42603 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
namespace Arithmetic.E.WidthExpThry
open Arithmetic.E.DnsEstimates
/-- 在最后的取最大值之前，保留各素数窗口上的大小估计。 -/
theorem primeWindowSizes : SrAr9 := by
  have nameA2:PrNeZero6 := spanNotErase
  have uXYAux:SmIndep2 := dependsOn7
  have ihxA:SrSm := hbaseOrder
  have rpowNonneg_2:SrBMemH := orderBd
  have pre5:PrNeZero8 := preHx hxMod
  have mean5:PrNeZero9 := boxBox (hunifAckMem nameA2 hcInj hGStep) top10
  have stepsA:SrAr5 := arLeRfl neZeroMonomial ihxA rpowNonneg_2 mean5
  have hRoot6:SrAr6 := arLeRfl2 ihxA rpowNonneg_2 namesSz stepsA
  have nameA:SrAr4 := arLeRfl3 ihxA rpowNonneg_2 uXYAux (locHat uXYAux)
  have leOfDvd_2:SrAr := powZeroOneMul ihxA rpowNonneg_2 hRoot6 (insertNamePos nameA2) zModLoc nameA
    zModLoc3 zModLoc2 smZMod54
  have scheme5:PrNeZero10 :=
    succPre toNNRealToNNRealCoe pre5 (casesZero2 hxMod pre5) hEInd
  have hSmLam:SrAr3 := lamBd25 ihxA rpowNonneg_2 (accAdm ihxA rpowNonneg_2 uXYAux smLam) nameA
    hyZMod hyZMod2 hGStep2 scheme5 zAbel (valSz uXYAux) zModLoc zModLoc2 locLoc2
  have argument2:SrAr2 := admRound ihxA rpowNonneg_2 tEqSupp
  exact @leastSymNe (numSucc ihxA leOfDvd_2 hSmLam argument2)
    (fibreWide (logFm arLeRfl5 (logRed arLeRfl5 arLeRfl4 haveLeRfl eval9
      (htposBd logUnfold distA4) logLtLtLe)
      (smEvalIff logUnfold distA4 algClosZMod3 eval9 (unfoldCons smHj))))
end Arithmetic.E.WidthExpThry
namespace Arithmetic.AllDegreesForm
open APF Arithmetic.E
/-- 由线性关系推出MaxLogCond_4。 -/
theorem arithCastNonneg (hECImpl : PrimeNeZeroCond_68) :
    MaxLogCond_4 := by
  intro A d n J t 𝔖 hn hT hK diffExp h𝔖 hliftsAux
  have hc := Arithmetic.E.DoubleFactorialPiLeFour.degLog_2 d
  have hB := AbcPoly.containsSpecialLinearMax hT hK (AbcPoly.logLeT_2 hn hT hK diffExp)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.hLe_6.2.1, Nat.cast_nonneg (α := ℝ) n]
  have hpowA : ∀ k ≤ WidthExpThry.max5 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := WidthExpThry.resPrimes @WidthExpThry.primeWindowSizes d hc n J t
      (Q := fun p _ _ _ 𝒥 => LamCond_5 (p := p) 𝒥)
    (fun p η Λ => hECImpl p (A.res p) n η Λ hn) hn hT hK diffExp
  have hη : 3 * LeIffPrimes.srMem t < 1 - 1 / 2 := by
    have : LeIffPrimes.srMem t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, log11, hζ⟩ := primesRes_2 (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.hBBd2; omega) (by linarith) hη (hpowA _ (by unfold WidthExpThry.max5; omega))
    (by linarith [hB.powBd9]) hlifts
  let W : LeIffPrimes.PairUpper d n :=
    ⟨_, _, 2000, J, t, hc,
      ⟨hB.logBd7, hB.powBd9, hB.hBBd2, hB.hLe_6, hB.hPowLeJ_2, hB.hPowLeJ_3⟩, ζ, ζ', log11, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, hHsizeEq, hc₀, -, hζ', -, hκ', hlam⟩ :=
    sizesEqSubringMembership (Arithmetic.E.PairUpper.WinWt.leTransLtOfLtOfLe Arithmetic.E.PairUpper.WinWt.leTransOneLePow)
      (LeIffPrimes.PairUpper.hzErr LeIffPrimes.PairUpper.hzNonneg)
      (LeIffPrimes.PairUpper.logPowBd Arithmetic.E.PairUpper.partsDep)
      LeIffPrimes.PairUpper.powLog LeIffPrimes.PairUpper.ZetaCarrier.logTpos W 𝔖 h𝔖 hliftsAux
  refine ⟨S, hnum, by rw [hc₀]; exact hB, hHsizeEq, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.subA P hP
  rw [hζ', hκ', hlam]
  exact (hζ P hlo hhi).2
/-- 由arithCastNonneg推出该结论。 -/
theorem arithAllDegreesForm_16 : ArithAllDegreesFormCond_91 := arithCastNonneg
end Arithmetic.AllDegreesForm
end
