import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M55057 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA.StrongSwap
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (SmLiftH)
section Cone
variable {X : Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 由多项式不等式推出距离非正。 -/
theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : cPair z V = 2 * radius z ^ 2 - κ) : dist h ((APF.RMA.box (c • z) (V))) ≤ 0 := by
  have hy := matBd h (c • z) V
  rw [matE2] at hy
  have hn := powEqMat (c • z) V
  rw [val3, mat4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 := pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [intIoi] at hsq
  have hd := intIoi h ((APF.RMA.box (c • z) (V)))
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h ((APF.RMA.box (c • z) (V))) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := (APF.RMA.box (c • z) (V)))]
/-- 改写后证明距离恒等式。 -/
theorem distEqMul_6 {z V : X} {κ : ℝ}
    (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := intIoi V ((2 : ℝ≥0) • z)
  rw [val3, matE2, ← matEqPow, matE V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf
/-- 改写后证明距离的上界。 -/
theorem distBound_163 (z V : X) (c : ℝ≥0) :
    dist ((APF.RMA.box (c • z) (V))) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← add5 c 2 z]
  simpa using distBd (c • z) V (c • z) ((2 : ℝ≥0) • z)
/-- 逐步推得距离的上界。 -/
theorem distLeMul_47 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : cPair z V = 2 * radius z ^ 2 - κ) (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h ((APF.RMA.box (c • z) (V))) + dist ((APF.RMA.box (c • z) (V))) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        (add_le_add) (distNonpos_2 botAux_2 hDistLeMul hzV) (distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, distEqMul_6 hVV]
omit [CAT0 X] in
/-- 整理多项式得距离恒等式。 -/
theorem distEqMul_4 {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RMA.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RMA.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring
end Cone
section Strong
variable {p : ℕ} [Fact p.Prime] (W : ResGeo.ResGG p)
/-- 改写后证明和式恒等式。 -/
theorem consAux_34 {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    evalE7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = (APF.RMA.box (a) (b)) := by
  classical
  have h01Aux : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalE7
  refine (ResGeo.offRangeEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v hvAux
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvAux
    rcases hvAux with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v hvAux hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hvAux
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResGeo.injInjEq p _ s h01Aux).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl
/-- 改写后证明距离的上界。 -/
theorem distBound_164 {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (evalE7 p N z s) (evalE7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalE7
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]
/-- 逐步推得距离的上界。 -/
theorem distLeSucc (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : WittField p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) ((APF.RMA.box (u 0) (u 1))) ≤
      ∑ v : Fin k, radius (u v.succ.succ) := by
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pair27 := consAux_34 W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) ((APF.RMA.box (u 0) (u 1)))
      = dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalE7 p (fun v => oneCl (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pair27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RMA.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RMA.radius]
end Strong
section TruncCarrier
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]
/-- 改写后证明matrixAux_31恒等式。 -/
theorem topEq_36 {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    matrixAux_31 top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [matrixAux_31]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp
/-- 化简后证明matrixAux_31恒等式。 -/
theorem topEq_33 {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : matrixAux_31 top bot c w α l = w α l := by
  simp [matrixAux_31, h]
omit [CommRing R] [Fintype B] [DecidableEq σ] in
/-- 分情形证明两项恒等式。 -/
theorem fEqG_17 {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (hotherCore : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact hotherCore α h h'
omit [Fintype B] [DecidableEq σ] in
/-- 逐点定义extendBot。 -/
def extendBot (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1
omit [Fintype B] [DecidableEq σ] in
/-- 由hb.extend_apply推出extendBot恒等式。 -/
theorem extendBotEqD {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    extendBot bot d (bot β) = d :=
  hb.extend_apply _ _ β
omit [Fintype B] [DecidableEq σ] in
/-- 由extend_apply'推出extendBot为一。 -/
theorem extendBotEqOne {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    extendBot bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e
/-- 逐点定义botTop。 -/
def botTop (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  matrixAux_31 bot top (fun _ => 1) (submEqCard (extendBot bot (y - x)) (matrixAux_31 top bot (fun _ => x) w))
/-- 改写后证明botTop恒等式。 -/
theorem botTopEq {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : botTop top bot x y w α l = w α l := by
  rw [botTop, topEq_33 _ _ _ h', submEqCard, extendBotEqOne _ h',
    one_mul, topEq_33 _ _ _ h]
variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (disjointSpan : ∀ β β', top β ≠ bot β')
include ht disjointSpan
/-- 改写后证明botTop恒等式。 -/
theorem botTopEqTop (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [botTop, topEq_33 _ _ _ (fun β' => (disjointSpan β β').symm), submEqCard,
    extendBotEqOne _ (fun β' => (disjointSpan β β').symm), one_mul, topEq_36 ht]
include hb in
/-- 整理多项式得botTop恒等式。 -/
theorem botTopEqTop_2 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [botTop, topEq_36 hb, submEqCard, submEqCard, extendBotEqD hb,
    extendBotEqOne _ (fun β' => (disjointSpan β β').symm), topEq_36 ht,
    topEq_33 _ _ _ (fun β' => disjointSpan β' β)]
  ring
end TruncCarrier
section Swap
variable {σ B : Type} {top bot : B → σ}
/-- 由Function.extend构造extendTop。 -/
def extendTop (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)
/-- 由ht.extend_apply推出extendTop恒等式。 -/
theorem extendTopEqBot (ht : Function.Injective top) (β : B) :
    extendTop top bot (top β) = bot β :=
  ht.extend_apply _ _ β
/-- 改写后证明extendTop恒等式。 -/
theorem extendTopEqTop (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (β : B) : extendTop top bot (bot β) = top β := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => disjointSpan β' β e, hb.extend_apply]
/-- 改写后证明extendTop恒等式。 -/
theorem extendTopEq {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    extendTop top bot α = α := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]
/-- 分情形证明Function.Involutive。 -/
theorem involutiveExtendTop (ht : Function.Injective top) (hb : Function.Injective bot)
    (disjointSpan : ∀ β β', top β ≠ bot β') : Function.Involutive (extendTop top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [extendTopEqBot ht, extendTopEqTop hb disjointSpan]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [extendTopEqTop hb disjointSpan, extendTopEqBot ht]
  simp only [not_exists] at h h'
  rw [extendTopEq h h', extendTopEq h h']
/-- 逐点验证botTop恒等式。 -/
theorem botTopEq_2 {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    botTop top bot x y w ∘ extendTop top bot = botTop top bot y x w := by
  refine fEqG_17 (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, extendTopEqBot ht, botTopEqTop_2 ht hb disjointSpan,
      botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopEqTop hb disjointSpan, botTopEqTop_2 ht hb disjointSpan,
      botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopEq h h', botTopEq _ _ _ h h']
end Swap
section Frames
variable {A : SmMask} {𝒜 σ : Type} (P : A.prodMes)
/-- 逐点验证MatrixCond_2。 -/
theorem isUnitCoeff_2 {w : σ → 𝒜 → A.psIdl} {u : σ → A.psIdl} (hw : MatrixCond_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCond_2 P (submEqCard u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := ResGeo.PFC P.1))
  unfold MatrixCond_2 OrthonormalCond at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [submEqCard, WittVector.mul_coeff_zero, Units.smul_def]
/-- 分情形证明IsUnit。 -/
theorem isUnitExtendBot {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.psIdl}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (extendBot bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [extendBotEqD hb]
  · rw [extendBotEqOne _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one
/-- 分情形证明matrixAux_83恒等式。 -/
theorem matrixEq_499 {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.psIdl) (Q c : A.psIdl)
    (t : WittField P.1) (h : P.2 Q * t = P.2 c) :
    matrixAux_83 top bot t (Matrix.of fun α l => P.2 (submEqCard (extendBot bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (submEqCard (extendBot bot Q) (matrixAux_31 top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [matrixAux_83, matrixAux_31, submEqCard, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]
variable {n : ℕ} (S : SubRead A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
/-- 化简后证明S.mvPEqEval恒等式。 -/
theorem contUnitEq {P : A.prodMes} (hP : P ∈ S.W) {E : FilterPrimesPrimes A n P 𝒜}
    (valE2 : LocU fun ω α => E α ω) {w : σ → 𝒜 → A.psIdl} {u : σ → A.psIdl} (hw : MatrixCond_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.mvPEqEval (submEqCard u w) a P E = S.mvPEqEval w a P E := by
  have e := (S.cont P hP).matNeZero.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) valE2
    hw hu
  simp only [SubRead.mvPEqEval, submEqCard, map_mul]
  exact e
end Frames
/-- 改写后证明IsUnit。 -/
theorem isUnitAux_20 {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittField p) - (b : WittField p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResGeo.PFC p) (a : ZMod p) =
      algebraMap (ZMod p) (ResGeo.PFC p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResGeo.PFC p)).injective e'
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA.StrongSwap
end
end

/- P.M20667 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA StrongSwap
section Pair
variable {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.prodMes} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.psIdl} {E : FilterPrimesPrimes A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由β'推出Function.Injective。 -/
private theorem InjectiveElimCond.injectiveTop_2 (ackGt_2 : InjectiveElimCond top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (ackGt_2.1 (a₁ := .inl β) (a₂ := .inl β') e)
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由β'推出Function.Injective。 -/
private theorem InjectiveElimCond.injectiveBot (ackGt_2 : InjectiveElimCond top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (ackGt_2.1 (a₁ := .inr β) (a₂ := .inr β') e)
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由Sum.inl_ne_inr推出top不等。 -/
private theorem InjectiveElimCond.topNeBot (ackGt_2 : InjectiveElimCond top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (ackGt_2.1 (a₁ := .inl β) (a₂ := .inr β') e)
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由injectiveTop_2推出Function.Involutive。 -/
private theorem InjectiveElimCond.involutiveExtendTop_2 (ackGt_2 : InjectiveElimCond top bot o) :
    Function.Involutive (extendTop top bot) :=
  involutiveExtendTop ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot
omit [DecidableEq σ] in
/-- 分情形证明和式恒等式。 -/
private theorem minEqSum_2 (ackGt_2 : InjectiveElimCond top bot o) :
    ∑ α, min (o α) (o (extendTop top bot α)) + univFilter_9 top o = ∑ α, o α := by
  classical
  have ht := ackGt_2.injectiveTop_2
  have key : ∀ α, min (o α) (o (extendTop top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [extendTopEqBot ht, ackGt_2.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [extendTopEqTop ackGt_2.injectiveBot ackGt_2.topNeBot, ackGt_2.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [ackGt_2.topNeBot β' β])]
      omega
    simp only [not_exists] at h h'
    rw [extendTopEq h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = univFilter_9 top o := by
    rw [Finset.sum_comm, univFilter_9, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由整数约束推出subMemL的上界。 -/
private theorem subMembershipBound_9 (ackGt_2 : InjectiveElimCond top bot o)
    (hlev : ∀ α l, subMemL (fun j : Fin n => cardIffValuationEq o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    subMemL (fun j : Fin n => cardIffValuationEq o (bot β, j)) l ≤
      subMemL (fun j : Fin n => cardIffValuationEq o (top β, j)) l := by
  rw [hlev, hlev, ackGt_2.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
/-- 化简后证明和式恒等式。 -/
private theorem addEq_547 (S : SubRead A n) (f g h : σ × Fin n → ℝ) :
    sections S f (fun q => g q + h q) = sections S f g + sections S f h := by
  simp only [sections, mul_add, Finset.sum_add_distrib]
/-- 化简后证明和式恒等式。 -/
private theorem addEq_589 (S : SubRead A n) (f g h : σ × Fin n → ℝ) :
    sections S (fun q => f q + g q) h = sections S f h + sections S g h := by
  simp only [sections, add_mul, Finset.sum_add_distrib]
omit [Fintype B] in
/-- 改写后证明sections恒等式。 -/
private theorem powEq_398 (order : RankInjOnCond) (S : SubRead A n) (ho : ∀ α, o α ≤ n) :
    sections S (fun q => (cardIffValuationEq o q : ℝ)) (fun q => (cardIffValuationEq o q : ℝ)) = valLtOne S (cardIffValuationEq o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp
/-- 整理多项式得sections恒等式。 -/
private theorem extendTopEqTop_2 (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) :
    sections S (fun q => (cardIffValuationEq o q : ℝ)) (fun q => (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ)) =
      valLtOne S (cardIffValuationEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ extendTop top bot) (fun α => ho _), (order S o ho).1,
    ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply]
  ring
/-- 整理多项式得sections恒等式。 -/
private theorem extendTopEqTop_3 (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) :
    sections S (fun q => (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ)) (fun q => (cardIffValuationEq o q : ℝ)) =
      valLtOne S (cardIffValuationEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring
omit [Fintype B] in
/-- 改写后证明sections恒等式。 -/
private theorem extendTopEqPow (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) :
    sections S (fun q => (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ))
      (fun q => (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ)) = valLtOne S (cardIffValuationEq o) 0 ^ 2 := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 (o ∘ extendTop top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (ackGt_2.involutiveExtendTop_2.toPerm _) o
variable (point : TypCond_2) (order : RankInjOnCond) (hP : P ∈ S.W) (valE2 : LocU fun ω α => E α ω)
  (ackGt_2 : InjectiveElimCond top bot o) (ho : ∀ α, o α ≤ n)
omit [Fintype σ] in
include point hP valE2 ackGt_2 in
/-- 由ofFinite推出MatrixCond_2。 -/
private theorem topBot_4 [Finite σ] (frame : MatrixCond_2 P w) (t : A.psIdl) :
    MatrixCond_2 P (matrixAux_31 top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame valE2).mvPDvdEval top bot (fun _ => t)
    ⟨ackGt_2.injectiveTop_2, ackGt_2.topNeBot⟩).1
include point order hP valE2 ackGt_2 ho in
/-- 改写后证明MatrixCond_2等条件同时成立。 -/
private theorem botTopEq_5 (frame : MatrixCond_2 P w) (x y : A.psIdl)
    (hd : IsUnit (P.2 (y - x))) :
    MatrixCond_2 P (botTop top bot x y w) ∧ S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValuationEq o) P E =
      S.mvPEqEval (botTop top bot x y w) (cardIffValuationEq o) P E := by
  have f1 := topBot_4 point hP valE2 ackGt_2 frame x
  have hu := isUnitExtendBot P ackGt_2.injectiveBot hd
  have f2 := isUnitCoeff_2 P f1 hu
  obtain ⟨f3A, e3A⟩ := (point S P _ E hP f2 valE2).mvPDvdEval bot top (fun _ => 1)
    ⟨ackGt_2.injectiveBot, fun β β' e => ackGt_2.topNeBot β' β e.symm⟩
  refine ⟨f3A, ?_⟩
  rw [botTop, e3A _ fun β => .inr (subMembershipBound_9 ackGt_2 (order S o ho).2.2.1 β),
    contUnitEq S hP valE2 f1 hu]
include point hP valE2 ackGt_2 in
/-- 改写后证明S.mvPEqEval恒等式。 -/
private theorem botTopEq_4 (x y : A.psIdl) (f : MatrixCond_2 P (botTop top bot x y w)) :
    S.mvPEqEval (botTop top bot y x w) (cardIffValuationEq o) P E =
      S.mvPEqEval (botTop top bot x y w) (cardIffValuationEq (o ∘ extendTop top bot)) P E := by
  have inv := ackGt_2.involutiveExtendTop_2
  obtain ⟨-, e⟩ := (point S P _ E hP f valE2).sub (extendTop top bot)
    (cardIffValuationEq (o ∘ extendTop top bot))
    (cardIffValuationEq o) inv.injective (fun β j => by simp [cardIffValuationEq, inv β])
    (fun q hq => absurd ⟨extendTop top bot q.1, inv q.1⟩ hq)
  rw [e, botTopEq_2 ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot]
include point order hP valE2 ackGt_2 ho in
/-- 改写后证明cPair恒等式。 -/
private theorem matrixEqTop_5 (frame : MatrixCond_2 P w) (x y : A.psIdl) (hd : IsUnit (P.2 (y - x))) :
    cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValuationEq o) P E)
      (S.mvPEqEval (matrixAux_31 top bot (fun _ => y) w) (cardIffValuationEq o) P E) =
      valLtOne S (cardIffValuationEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  obtain ⟨f, ex⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame x y hd
  obtain ⟨-, eyA⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, eyA, botTopEq_4 point hP valE2 ackGt_2 x y f,
    ((point S P _ E hP f valE2).metric _ _).2.2.2, extendTopEqTop_2 order S ackGt_2 ho]
include point hP valE2 ackGt_2 in
/-- 逐点验证和式恒等式。 -/
private theorem botTopEq_3 (x y s : A.psIdl) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : MatrixCond_2 P (botTop top bot x y w)) (f' : MatrixCond_2 P (botTop top bot x s w)) :
    S.mvPEqEval (botTop top bot x y w) (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot)) P E =
      S.mvPEqEval (botTop top bot x s w) (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot)) P E := by
  have ht := ackGt_2.injectiveTop_2
  have hb := ackGt_2.injectiveBot
  have disjointSpan := ackGt_2.topNeBot
  have hu := isUnitExtendBot P hb he
  have f2 := isUnitCoeff_2 P f hu
  have sym : ∀ β,
      (fun j : Fin n => (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, cardIffValuationEq, Function.comp_apply, extendTopEqBot ht, extendTopEqTop hb disjointSpan]
    exact add_comm _ _
  obtain ⟨-, e3A⟩ := (point S P _ E hP f2 valE2).mvPDvdEval bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => disjointSpan β' β e.symm⟩
  have key : matrixAux_31 bot top (fun _ => (y - x) - (s - x))
      (submEqCard (extendBot bot (s - x)) (botTop top bot x y w)) =
      submEqCard (extendBot bot (y - x)) (botTop top bot x s w) := by
    refine fEqG_17 (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [topEq_33 _ _ _ (fun β' => (disjointSpan β β').symm)]
      simp only [submEqCard, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
        botTopEqTop ht disjointSpan]
    · rw [topEq_36 hb]
      simp only [submEqCard, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
        botTopEqTop ht disjointSpan, botTopEqTop_2 ht hb disjointSpan]
      ring
    · rw [topEq_33 _ _ _ h']
      simp only [submEqCard, extendBotEqOne _ h', botTopEq _ _ _ h h']
  rw [← contUnitEq S hP valE2 f hu, ← e3A _ fun β => .inr fun l => (congrArg (subMemL · l) (sym β)).le,
    key, contUnitEq S hP valE2 f' (isUnitExtendBot P hb hd)]
include point order hP valE2 ackGt_2 ho in
/-- 改写后证明和式的上界。 -/
private theorem distLeMatrix_13 (frame : MatrixCond_2 P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.rkBd P).M.F) (s : A.psIdl) (t : WittField P.1) (hQ : IsUnit (Q : WittField P.1))
    (htsAux : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittField P.1))) :
    ∑ v, valLtOne S (cardIffValuationEq o) 0 * (valLtOne S (cardIffValuationEq o) 0 -
        dist (u v) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E)) -
      univFilter_9 top o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t))
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.psIdl)) := by rwa [map_natCast]
  have hq := isUnitExtendBot P ackGt_2.injectiveBot hQ'
  have ptsImage := isUnitCoeff_2 P frame hq
  have node : ∀ (c : A.psIdl) (t' : WittField P.1), P.2 (Q : A.psIdl) * t' = P.2 c →
      S.ξ P.1 E (matrixAux_83 top bot t'
        (Matrix.of fun α l => P.2 (submEqCard (extendBot bot (Q : A.psIdl)) w α l)))
        (cardIffValuationEq o) = S.mvPEqEval (matrixAux_31 top bot (fun _ => c) w) (cardIffValuationEq o) P E := fun c t' h => by
    rw [matrixEq_499 P ackGt_2.injectiveBot ackGt_2.topNeBot w _ c t' h]
    exact contUnitEq S hP valE2 (topBot_4 point hP valE2 ackGt_2 frame c) hq _
  have elimNode : ∀ v, S.ξ P.1 E (matrixAux_83 top bot (N v : WittField P.1)
      (Matrix.of fun α l => P.2 (submEqCard (extendBot bot (Q : A.psIdl)) w α l))) (cardIffValuationEq o) =
      S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact htsAux)
  have h0 : RMA.radius
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (submEqCard (extendBot bot (Q : A.psIdl)) w α l))
      (cardIffValuationEq o)) = valLtOne S (cardIffValuationEq o) 0 := by
    rw [← ((point S P w E hP frame valE2).metric (cardIffValuationEq o) (cardIffValuationEq o)).2.1]
    exact congrArg RMA.radius (contUnitEq S hP valE2 frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot ackGt_2
  have law := (S.cont P hP).evalEqMap E _ (cardIffValuationEq o) top bot k N u t valE2 ptsImage ackGt_2.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [elimNode, h0] using law
include point order hP valE2 ackGt_2 ho in
/-- 逐点验证和式的上界。 -/
private theorem distLeTop (frame : MatrixCond_2 P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.psIdl) (t : WittField P.1) (hQ : IsUnit (Q : WittField P.1))
    (htsAux : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittField P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (cardLeM : ∀ v, c v ≤ 1) :
    dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E)
        (onePointSubfield_2 t))
      ((∑ v, c v) • S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) ≤
      √(2 * (univFilter_9 top o * S.κ)) := by
  have hr : ∀ x : A.psIdl, RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValuationEq o) P E) =
      valLtOne S (cardIffValuationEq o) 0 := fun x =>
    ((point S P _ E hP (topBot_4 point hP valE2 ackGt_2 frame x) valE2).metric (cardIffValuationEq o)
      (cardIffValuationEq o)).2.1
  have hc := distLeMatrix_13 point order hP valE2 ackGt_2 ho frame (k + 2) Q N
    (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E) s t hQ htsAux
    hN hu
  simp only [distEqMul_4 (cardLeM _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have hPolyMembership : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) ^ 2 -
      univFilter_9 top o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E)
        (onePointSubfield_2 t)) (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) := by
    have e : ∑ v, valLtOne S (cardIffValuationEq o) 0 * (valLtOne S (cardIffValuationEq o) 0 - (1 - (c v : ℝ)) * valLtOne S (cardIffValuationEq o) 0) =
        (∑ v, (c v : ℝ)) * valLtOne S (cardIffValuationEq o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hMinEqCard] at hc
    rw [hr]
    exact hc
  have hNeA : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have hmapAux : ∀ v, P.2 ((N v : A.psIdl) * Q) = (Q : WittField P.1) * (N v : WittField P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.psIdl) * Q - (N 0 : A.psIdl) * Q)) := by
    rw [map_sub, hmapAux, hmapAux, ← mul_sub]
    exact hQ.mul (isUnitAux_20 hNeA)
  have hyx : IsUnit (P.2 ((N 0 : A.psIdl) * Q - (N 1 : A.psIdl) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.psIdl) * Q)) := by
    rw [map_sub, hmapAux, ← htsAux, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.psIdl) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have hspecHineq := distLeSucc (A.rkBd P) k N
    (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E) t hN
  simp only [c0, c1, one_smul, val3, hr] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  obtain ⟨fxy, hSubNeSubNeZero_7⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hxy
  obtain ⟨-, hSubNeSubNeZero_8⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hyx
  obtain ⟨lieSubalgebra, -⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hxs
  obtain ⟨-, hPointOrder⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hsx
  have hV : (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E)) =
      S.mvPEqEval (botTop top bot ((N 0 : A.psIdl) * Q) s w)
        (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot)) P E := by
    rw [← botTopEq_3 point hP valE2 ackGt_2 _ _ s hxy hxs fxy lieSubalgebra, hSubNeSubNeZero_7, hSubNeSubNeZero_8,
      botTopEq_4 point hP valE2 ackGt_2 _ _ fxy]
    exact ((S.cont P hP).matNeZero.add E _ _ _ valE2 fxy).symm
  have hzs : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E =
      S.mvPEqEval (botTop top bot ((N 0 : A.psIdl) * Q) s w) (cardIffValuationEq (o ∘ extendTop top bot)) P E := by
    rw [hPointOrder, botTopEq_4 point hP valE2 ackGt_2 _ _ lieSubalgebra]
  have chartAtEq := (point S P _ E hP lieSubalgebra valE2).metric
  have coe : (fun q => ((cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (cardIffValuationEq o q : ℝ) + (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ) := by
    funext q
    simp
  have hzV : cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E)
      ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E))) =
      2 * RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) ^ 2 -
        univFilter_9 top o * S.κ := by
    rw [hr, hV, hzs, (chartAtEq _ _).2.2.2, coe, addEq_547, extendTopEqTop_3 order S ackGt_2 ho,
      extendTopEqPow order S ackGt_2 ho]
    ring
  have hVV : cPair ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E)))
      ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E))) +
      4 * RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) ^ 2 -
      4 * cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E)
        ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E))) =
      2 * (univFilter_9 top o * S.κ) := by
    rw [hzV, hr, hV, (chartAtEq _ _).2.2.2, coe, addEq_547, addEq_589, addEq_589,
      extendTopEqTop_3 order S ackGt_2 ho, extendTopEqPow order S ackGt_2 ho, extendTopEqTop_2 order S ackGt_2 ho,
      powEq_398 order S ho]
    ring
  have hdist : dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E)
        (onePointSubfield_2 t))
      ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E))) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact hspecHineq
  rw [hsum]
  exact distLeMul_47 hPolyMembership hdist hzV hVV
end Pair
/-- 改写后证明TypCondCond_8。 -/
theorem pointOrder : TypCondCond_8 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame valE2 ackGt_2 ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ htsAux hN hu => ?_,
    fun k Q N c s t hQ htsAux hN hu c0 c1 cardLeM => ?_⟩
  · exact matrixEqTop_5 point order hP valE2 ackGt_2 ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact distLeMatrix_13 point order hP valE2 ackGt_2 ho frame k Q N u s t hQ htsAux hN hu
  · exact distLeTop point order hP valE2 ackGt_2 ho frame k Q N c s t hQ htsAux hN hu c0 c1 cardLeM
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M69856 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open NumberField modularCard
/-- 由整数约束推出基数的上界。 -/
private theorem univLePow_2 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact univLePow_2 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring
/-- 由整数约束推出基数的上界。 -/
private theorem cardLePow_22 (m r : ℕ) : Fintype.card (CardCarrier_2 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardCarrier_2 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := univLePow_2 r m
/-- 改写后证明和式恒等式。 -/
private theorem updateEqSum_2 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel
/-- 改写后证明和式的上界。 -/
private theorem sumBound_71 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
set_option maxHeartbeats 1000000 in
/-- 用归纳法证明该结论。 -/
theorem sizeAux_8 : CardCondHeightTransferCond_2 := by
  intro dualCond_7 cardFinset_2 cardFinset_3 A n L hL H T G c₀ hF j hj
  have hSigma : 100 ≤ L.U := hL.arithAllDegreesFormLe.1
  have hn : 0 < n := hL.arithAllDegreesFormLe.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have logDiscr_22 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hJU : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hHJ : 4 * H ≤ L.J := hF.size.1
  have hValueNonneg_25 : 0 ≤ G.ℓ := G.weight.1
  have hMulBound_27 : G.ℓ * G.r ≤ H := G.weight.2
  have hcnt : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hSigma
  have extAux : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)) hMulBound_27
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have asIdealAux_4 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hValuationEqBy_3 : (G.r + 1) ^ j ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj
  have hK : Fintype.card (CardCarrier_2 j G.r) ≤ (G.r + 1) ^ n :=
    (cardLePow_22 j G.r).trans hValuationEqBy_3
  have hrUCore_2 : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := asIdealAux_4
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := hcnt
  have hrUCore : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hrUCore_2
  have hnPAux : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ hcnt
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [mul_assoc 100]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) h1)
  have hPowEqBy_27 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := mul_le_mul_of_nonneg_right hU (by positivity)
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ extAux (by norm_num)
  have hPowEqBy_125 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ extAux (by norm_num)
  have hPowEqBy_104 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ extAux (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have realAux_118 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_27 hx0; linarith
  have hPowEqPowNonneg_5 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_125 hx0; linarith
  have hPowEqBy_110 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_104 hx0; linarith
  have hrx : (4 * (G.r : ℝ) + 6) * L.x ≤ 5 * (L.U * L.x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * (G.r : ℝ) + 6 ≤ 5 * L.U) hx0
    linarith
  have isPreconnected12 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := dualCond_7 L hL G c₀ hF Finset.univ 0 j (by rw [isPreconnected12]; omega) hj
  rw [isPreconnected12] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree
  let mvPIffEval : Unit ⊕ CardCarrier_2 j G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective mvPIffEval := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [mvPIffEval, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [mvPIffEval, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have hzeroA : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range mvPIffEval →
      j - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [mvPIffEval, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have mulLeAdd := ((cardFinset_3 L hL _ _ _ _ _).2 tree).2.2.2.1 mvPIffEval hrows hzeroA
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let w2A : Unit ⊕ CardCarrier_2 j G.r → Finset (Fin G.r) → A.psIdl := fun β J => phaseAux G.s (mvPIffEval β).1 J
  let S₀ : ℕ := ∑ I : CardCarrier_2 j G.r, (j - I.1.card)
  have hCard4 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : CardCarrier_2 j G.r, j := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (CardCarrier_2 j G.r) * j := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have hsum2 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) β
      = j + S₀ := by
    simp [Fintype.sum_sum_type, mvPIffEval, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have hbig : ∀ I : Finset (Fin G.r), L.x ≤ smE L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hValueNonneg_25) hMulBound_27
    have h2 : L.x * I.card ≤ L.U * L.x := by rw [mul_comm L.x]; exact mul_le_mul_of_nonneg_right (by linarith only [hI, hrUCore]) hx0
    unfold smE
    linarith only [h1, h2, hHJ, hJx, realAux_118, hPowEqPowNonneg_5, hPowEqBy_110, hH0, hx0, le_mul_of_one_le_left hx0 extAux]
  have hvar := ((cardFinset_3 L hL _ _ _ _ _).2 mulLeAdd).2.2.2.2.1 vars w2A
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold natDeg
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => hbig I.1) hcard (fun β => (Nat.sub_le _ _).trans hj)
    (by rw [hsum2]; linarith only [hnPAux, hj, hCard4, Nat.le_mul_of_pos_right n hP1])
  let fl := G.flag j hj
  let sa8 : Matrix (Unit ⊕ CardCarrier_2 j G.r) (Unit ⊕ CardCarrier_2 j G.r) A.psIdl :=
    Matrix.fromBlocks 1 0 0 fl.g
  have hdetAux : sa8.det = fl.g.det := by
    simp [sa8, Matrix.det_fromBlocks_zero₂₁]
  have hdet0 : sa8.det ≠ 0 := by rw [hdetAux]; exact fl.unit.ne_zero
  have hJ0Aux : 0 ≤ L.J := by linarith
  have hDetEq_7 : normFinrank sa8.det ≤ L.J := by
    rw [hdetAux]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : intHt (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [intHt, h]
    simp only [normFinrank, h1, zero_div]
    exact hJ0Aux
  have hSubalgebraDistinct : ∀ β β', sa8 β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [sa8] at h
    · simp [sa8] at h
    · have := fl.adapted I I' (by simpa [sa8] using h)
      simp only [Function.comp, mvPIffEval, Sum.elim_inr]
      omega
  have hSubmEq_9 := ((cardFinset_3 L hL _ _ _ _ _).2 hvar).2.2.1 sa8 (fun β => (Nat.sub_le _ _).trans hj)
    hdet0 hDetEq_7 hSubalgebraDistinct hbig (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
  let W := sa8 * Matrix.of w2A
  let zzA : Finset (Fin G.r) → ℝ := smE L.J (G.ℓ + 4 * L.x)
  have hPolyGtAlgebraMap : ∀ J, W (Sum.inl ()) J = phaseAux G.s ∅ J := by
    intro J
    simp [W, sa8, w2A, mvPIffEval, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, natDeg W (Sum.inl ()) v = valueAux G.s v := by
    intro v
    simp only [natDeg, valueAux, hPolyGtAlgebraMap]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, natDeg W (Sum.inr I) v = phaseAux_6 G.s fl.g I v := by
    intro I v
    simp only [natDeg, phaseAux_6, W, sa8, w2A, mvPIffEval, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let M : ℕ := Finset.univ.sup fl.rank + 1
  have hM : ∀ I, fl.rank I < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fl.rank) (Finset.mem_univ I))
  let rk : Unit ⊕ CardCarrier_2 j G.r → ℕ := Sum.elim (fun _ => M) fl.rank
  let ord : (CardCarrier_2 j G.r → ℕ) → Unit ⊕ CardCarrier_2 j G.r → ℕ := fun o => Sum.elim (fun _ => j) o
  let E₀ : ℝ := ∑ I : CardCarrier_2 j G.r, ((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)
  let cardCarrier_3 : (CardCarrier_2 j G.r → ℕ) → ℝ :=
    fun o => j * L.J + E₀ + ∑ I, (o I : ℝ) * (L.J - fl.wt I)
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ j - 3 + 1 + 1
  let padicAlgCl_3 : (CardCarrier_2 j G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hcard0 : ∀ I : CardCarrier_2 j G.r, (I.1.card : ℝ) ≤ G.r := by
    intro I
    have := Finset.card_le_univ I.1
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hPowEqBy_216 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by
    exact_mod_cast (by simpa only [mul_assoc] using hnPAux : 24 * (n * (G.r + 1) ^ n) ≤ L.U)
  have hMulEqLeMulOfPosRight_2 : (n : ℝ) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have dist12 : |E₀| ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by
    calc |E₀| ≤ ∑ I : CardCarrier_2 j G.r, |((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : CardCarrier_2 j G.r, (n : ℝ) * (2 * H) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have hI : (I.1.card : ℝ) < j := by exact_mod_cast I.2.2
          have h1 : |(j : ℝ) - I.1.card| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
          have hw := abs_le.1 (fl.eNNRealLeMul I)
          have h3 : G.ℓ * I.1.card ≤ H := le_trans (mul_le_mul_of_nonneg_left (hcard0 I) hValueNonneg_25) hMulBound_27
          have h4 : 0 ≤ G.ℓ * I.1.card := mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)
          have h2 : |fl.wt I - G.ℓ * I.1.card| ≤ 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (Fintype.card (CardCarrier_2 j G.r) : ℝ) * ((n : ℝ) * (2 * H)) := by simp
      _ ≤ ((G.r + 1) ^ n : ℕ) * ((n : ℝ) * (2 * H)) := by gcongr
      _ = ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by push_cast; ring
  have hMulEqBy_51 : ∀ o : CardCarrier_2 j G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |cardCarrier_3 o| ≤ L.U * L.J := by
    intro o ho
    have hAevalGtElim : 0 ≤ ∑ I, (o I : ℝ) * (L.J - fl.wt I) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.1 (fl.eNNRealLeMul I)).2])
    have hQ1Aux : ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
      calc ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ∑ I, (o I : ℝ) * (L.J + H) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.1 (fl.eNNRealLeMul I)).1]) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * (L.J + H) := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
            gcongr
            exact_mod_cast ho.trans hCard4
    have hE := abs_le.1 dist12
    have hJ1 : (j : ℝ) * L.J ≤ n * L.J := mul_le_mul_of_nonneg_right hjn hJ0Aux
    have hj0 : 0 ≤ (j : ℝ) * L.J := mul_nonneg (Nat.cast_nonneg _) hJ0Aux
    have hk : ((n * (G.r + 1) ^ n : ℕ) : ℝ) * H ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hk2Aux : (n : ℝ) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right hMulEqLeMulOfPosRight_2 hJ0Aux
    have hk3 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right hPowEqBy_216 hJ0Aux
    have hupAux : cardCarrier_3 o ≤ L.U * L.J / 4 := by simp only [cardCarrier_3]; linarith
    have hlo : -(L.U * L.J / 4) ≤ cardCarrier_3 o := by simp only [cardCarrier_3]; linarith
    have := abs_le.2 ⟨hlo, hupAux⟩
    linarith
  have hFieldEqPow : ∀ (a : ℕ) (o : CardCarrier_2 j G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + S₀ := by
    intro a o ho
    refine (sumBound_71 (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have hq1Aux : (c₀ + 3) * (G.r + 1) ^ j ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by rw [← mul_assoc 3]; exact Nat.mul_le_mul (by omega) hValuationEqBy_3
  have hq2Aux : 3 ≤ (c₀ + 3) * (G.r + 1) ^ j := by
    have : 1 ≤ (G.r + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    exact (show 3 ≤ c₀ + 3 by omega).trans (Nat.le_mul_of_pos_right _ this)
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have hAddEqBy_85 : c₁ + 8 * S₀ + 10 ≤ L.U := by
    have h2 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
      refine le_trans (le_of_eq ?_) hcnt; ring
    have h6Aux : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
      Nat.le_mul_of_pos_left _ hn
    simp only [c₁]
    omega
  have hAddLeFoldl : ∀ (a : ℕ) (o : CardCarrier_2 j G.r → ℕ), (∀ I, o I ≤ j) → ∑ I, o I ≤ S₀ →
      L.ParTest zzA (fun β : {β // a ≤ rk β} => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) := by
    intro a o hle ho
    refine ⟨?_, hbig, ?_, ?_, hMulEqBy_51 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj
      · exact (hle I).trans hj
    · have := hFieldEqPow a o ho
      linarith only [this, hnPAux, hj, hCard4, Nat.le_mul_of_pos_right n hP1]
    · have : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
      omega
  have hstepA : ∀ (a : ℕ) (I : CardCarrier_2 j G.r) (o : CardCarrier_2 j G.r → ℕ), fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j) → ∑ I', o I' ≤ S₀ →
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) →
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (cardCarrier_3 (Function.update o I (o I - 1))) (padicAlgCl_3 (Function.update o I (o I - 1))) := by
    intro a I o hIntegrableGt hI0 hlowAux hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hw := abs_le.1 (fl.eNNRealLeMul I)
    have hHahnSeriesEq : (L.U : ℝ) ^ 15 * L.x ≤ L.J - fl.wt I - (4 * G.r + 6) * L.x := by linarith
    have hAddEqMulNonneg_2 : 0 ≤ (4 * (G.r : ℝ) + 6) * L.x := by positivity
    have hOneEq_12 : L.J - fl.wt I - (4 * G.r + 6) * L.x ≤ 2 * L.J := by linarith
    have hlh : localHeight (fl.step I) ≤ L.J := by
      have h1 : localHeight (fl.step I) ≤ H := by
        unfold modularCard.localHeight
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact max_le (Real.one_le_exp hH0) (fl.finsuppDistinct I).2
      linarith
    have dirAux_11 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zzA l)) ∧
          ∀ β : {β // a ≤ rk β}, natDeg (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then N * fl.step I else 0 := by
      intro N hN
      obtain ⟨c, hvalAux, hform, hAddBound_17, hHformShift⟩ := fl.shift I N
      refine ⟨c, fun l => ?_, fun β => ?_⟩
      · have hB : |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H ≤
            Real.exp (L.J - (4 * G.r + 5) * L.x) := by
          have h1 : |(N : ℝ)| * Real.exp (fl.wt I) ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) := by
            calc |(N : ℝ)| * Real.exp (fl.wt I)
                ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) * Real.exp (fl.wt I) := by
                  gcongr
              _ = Real.exp (L.J - (4 * G.r + 6) * L.x) := by rw [← Real.exp_add]; ring_nf
          have h2 : Real.exp H ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) :=
            Real.exp_le_exp.2 (by linarith)
          have h3 : (2 : ℝ) ≤ Real.exp L.x := by linarith [Real.add_one_le_exp L.x]
          calc |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H
              ≤ 2 * Real.exp (L.J - (4 * G.r + 6) * L.x) := by linarith
            _ ≤ Real.exp L.x * Real.exp (L.J - (4 * G.r + 6) * L.x) := by gcongr
            _ = Real.exp (L.J - (4 * G.r + 5) * L.x) := by rw [← Real.exp_add]; ring_nf
        have hl : (l.card : ℝ) ≤ G.r := by
          have := Finset.card_le_univ l
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have hLogLeLx : L.x * l.card ≤ L.x * G.r := mul_le_mul_of_nonneg_left hl hx0
        calc |(c l : ℝ)| * Real.exp (5 * L.x)
            = |(c l : ℝ)| * Real.exp (G.ℓ * l.card) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (L.J - (4 * G.r + 5) * L.x) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              gcongr
              exact (hHformShift l).trans hB
          _ = Real.exp (L.J - (4 * G.r + 5) * L.x + (5 * L.x - G.ℓ * l.card)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (zzA l) := by
              refine Real.exp_le_exp.2 ?_
              simp only [zzA, smE]
              linarith only [hLogLeLx]
      · rcases β with ⟨⟨⟩ | I', hβ⟩
        · have hNeA : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [hNeA, ↓reduceIte]
          change natDeg W (Sum.inl ()) c = 0
          rw [hWl, hvalAux]
        · change natDeg W (Sum.inr I') c = _
          rw [hWr]
          by_cases hIooEq : I' = I
          · subst hIooEq
            simp [α, hform]
          · have hNeA : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact hIooEq this.symm
            simp only [hNeA, ↓reduceIte]
            refine hAddBound_17 I' (lt_of_le_of_ne ?_ fun h => hIooEq (fl.rank_inj h).symm)
            have : a ≤ fl.rank I' := hβ
            omega
    have hBaseEq_5 := cardFinset_2 L hL hF.base.1 zzA (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α (fl.step I) (L.J - fl.wt I - (4 * G.r + 6) * L.x) (cardCarrier_3 o) (padicAlgCl_3 o)
      (hAddLeFoldl a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := hFieldEqPow a o hsum; linarith only [this, hnPAux, hj, hCard4, Nat.le_mul_of_pos_right n hP1]) hI0 (fl.finsuppDistinct I).1 hlh hHahnSeriesEq hOneEq_12 dirAux_11 hS
    have hsh := ((cardFinset_3 L hL _ _ _ _ _).2 hBaseEq_5).2.1
    have hordAux : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have hNeA : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne hNeA]
        rfl
      · by_cases hIooEq : I' = I
        · subst hIooEq
          simp [α, ord]
        · have hNeA : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact hIooEq this
          rw [Function.update_of_ne hNeA]
          simp [ord, Function.update_of_ne hIooEq]
    rw [hordAux] at hsh
    have hs1 := updateEqSum_2 o I (o I - 1) (fun k _ => k)
    have hs2Core := updateEqSum_2 o I (o I - 1) (fun k I' => (k : ℝ) * (L.J - fl.wt I'))
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hs2Core
    refine ((cardFinset_3 L hL _ _ _ _ _).2 hsh).1 _ _ ?_ ?_
    · simp only [cardCarrier_3]
      linarith
    · simp only [padicAlgCl_3]
      omega
  let Inv : ℕ → (CardCarrier_2 j G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j) ∧ ∑ I', o I' ≤ S₀ ∧
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o)
  have hCutRank : ∀ a I o, fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o hIntegrableGt hI0 ⟨hlowAux, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hstepA a I o hIntegrableGt hI0 hlowAux hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact hlowAux I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := updateEqSum_2 o I (o I - 1) (fun k _ => k)
      omega
  have hiterCore : ∀ a I (k : ℕ) o, fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o hIntegrableGt hk h
      have h1 := hCutRank a I o hIntegrableGt (by omega) h
      have h2 := ih _ hIntegrableGt (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  let cardAux_144 : CardCarrier_2 j G.r → ℕ := fun I => j - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j - x.1.card : ℕ) : ℝ) * smE L.J (G.ℓ + 4 * L.x) x.1 ≤ cardCarrier_3 cardAux_144 := by
    rw [← Fintype.sum_of_injective mvPIffEval hrows
      (fun β => ((j - (mvPIffEval β).1.card : ℕ) : ℝ) * smE L.J (G.ℓ + 4 * L.x) (mvPIffEval β).1) _
      (fun x hx => by simp [hzeroA x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j - (mvPIffEval (Sum.inl u)).1.card : ℕ) : ℝ) *
        smE L.J (G.ℓ + 4 * L.x) (mvPIffEval (Sum.inl u)).1 = j * L.J := by
      simp [mvPIffEval, smE]
    rw [Fintype.sum_sum_type, hinl]
    simp only [cardCarrier_3, E₀, cardAux_144]
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun I _ => ?_)
    have hI : I.1.card ≤ j := I.2.2.le
    have hI' : (I.1.card : ℝ) ≤ j := by exact_mod_cast hI
    have h0 : 0 ≤ ((j : ℝ) - I.1.card) * (L.x * I.1.card) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (Nat.cast_nonneg _))
    simp only [mvPIffEval, Sum.elim_inr, smE]
    rw [Nat.cast_sub hI]
    linarith only [h0]
  have init : Inv 0 cardAux_144 := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((cardFinset_3 L hL _ _ _ _ _).2 hSubmEq_9).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hordAux : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord cardAux_144 β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [mvPIffEval, ord, cardAux_144]
    rw [hordAux] at h0
    refine ((cardFinset_3 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ M → ∃ o, Inv a o := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨cardAux_144, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho⟩ := ih (by omega)
      obtain ⟨o', ho', hzero'⟩ : ∃ o', Inv a o' ∧ ∀ I, fl.rank I = a → o' I = 0 := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hiterCore a I _ o hI rfl ho, fun I' hI' => ?_⟩
          have : I' = I := fl.rank_inj (hI'.trans hI.symm)
          subst this
          simp
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨hlowAux, hle, hsum, hS⟩ := ho'
      refine ⟨o', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hlowAux I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ M by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, hlowAux, hle, hsum, hS⟩ := hout M le_rfl
  have hONonneg_2 : ∀ I, o I = 0 := fun I => hlowAux I (hM I)
  let f : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inl (), le_rfl⟩
  have hfin := ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 f (fun _ _ _ => rfl) (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨(), rfl⟩ hn
    · exact hONonneg_2 I)
  have hPhaseEq_2 : (fun β : {β // M ≤ rk β} => W β.1) ∘ f = fun _ : Unit => phaseAux G.s ∅ := by
    funext _ J
    exact hPolyGtAlgebraMap J
  rw [hPhaseEq_2] at hfin
  refine ((cardFinset_3 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · simp only [cardCarrier_3, hONonneg_2, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [fl.total]
  · have h1 : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    simp only [c₁] at h1
    omega
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M36571 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
namespace DepPrimesCond_3
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_442 {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'
end DepPrimesCond_3
open DepPrimesCond_3 in
set_option maxRecDepth 4096 in
/-- 清分母后证明DepCondCond_4。 -/
theorem depUnfold : DepCondCond_4 := by
  intro finishAux_2 finishAux_7 arithCond liouvilleAux_15 liouvilleAux_11 liouvilleAux_16 A n ι _ _ K dep τ
    hN hS R q m hG
  unfold LamMatrixCond_2
  intro y e separableAux_20 he mainAux_3
  have hML : LowMidMonoBotData K := arithCond K hN
  obtain ⟨psumAux, -, -⟩ := liouvilleAux_15 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := psumAux
  have withTopAux_4 : K.S.SmBd2 R.I (g • y) (2 * (radius y.negShift + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (finishAux_2 K.S R.F).sym R.I g y e (10 * K.π) _ 1 mainAux_3
      (liouvilleAux_11 K dep τ hN hS R q m g hoff)
  obtain ⟨hd1Core, hd2Core, hD3EqAdd⟩ := hN.depth
  have hFinrankEqFinrankPos : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast hd1Core
  have hAevalNeRightNeZeroOfMul : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast hd2Core
  have hNormEqMulLeMulOfNonnegRight : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hD3EqAdd
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := powBoundAux_442 hN.starPos.le hFinrankEqFinrankPos
  have hs0 : 0 < √2 ^ K.j₀ := (hN.powBd2 21).trans_le hs
  have hZAux := hML.mv g y separableAux_20.1
  have hMain_2 : K.SubmSubmCondCond (g • y) := hZAux.2.2.2.2 separableAux_20
  have hY : 0 ≤ radius y.negShift := valNN _
  have hδ : 0 ≤ 2 * (radius y.negShift + e) := by positivity
  have isLtAux_6 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.ratFuncSubmodule := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.hLe_4; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (hd2Core.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num))
      _ ≤ K.S.ratFuncSubmodule := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.valuePos_12.le (one_le_mul_of_one_le_of_one_le (hN.oneLeLam 10) hρ)
  have hmgCore : K.S.lamBinEnt ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.lamBinEnt.trans (div_le_self hN.valuePos_3.le (hN.oneLeLam 60))).trans hN.low.2.2.1).trans hX
  have hLeTransEq_16 : 0 ≤ K.S.lamBinEnt := by
    have := K.S.bGt.nonneg
    unfold SubRead.lamBinEnt
    positivity
  have hMaxBound_2 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEnt) ≤ K.S.TrdegOverCondition := by
    have hClosedBallMembership : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.valuePos_12.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.powBd2 42]) (hN.powLeF (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEnt)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul hAevalNeRightNeZeroOfMul (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 hClosedBallMembership
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.TrdegOverCondition := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 < K.S.card := by
    apply hN.xLtCard
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.powLeF (i := 2) (j := 10) (by norm_num)
      have a2 := hN.powLeF (i := 10) (j := 60) (by norm_num)
      have a3 := hN.oneLeLam 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.leMulOfOneLeLeftMulLeMulOfNonnegLe hN.lamBinEntropy_2.1 (by positivity)
    have e3A := mul_le_mul_of_nonneg_right e1 hN.valueNonneg_10
    linarith [hN.oneBound_22]
  have ha0 : 0 ≤ K.tiA 11 * K.J := mul_nonneg (hN.valPos4 11).le hN.valuePos_3.le
  have ha1Core : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.powBd2 10).le hN.lamStrictBd.le) hN.valuePos_3.le
  have ha' : 0 ≤ K.tiA 60 * K.J := mul_nonneg (hN.valPos4 60).le hN.valuePos_3.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powBd2 60).le
  have main := finishAux_7 K.S R.I _ _ _ _ _ _ (liouvilleAux_16 K dep τ hN hS R q m hG) ha0 ha1Core ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (radius y.negShift + e)) e _
    hMain_2 isLtAux_6 hMaxBound_2 withTopAux_4 hδ he hcard
  simp only [hZAux.2.1] at main
  have hvol : (A.natNeEval2 q).intE (R.mvPEqEval q m) = 0 :=
    ((A.natNeEval2 q).intgIdL ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hIntegralEqEq_2 : (A.natNeEval2 q).intE (g • R.mvPEqEval q m) = 0 := (A.intE3 q g _).1.trans hvol
  have coefficientNormAux : A.logAux_2 q (g • R.mvPEqEval q m) (g • y) = A.logAux_2 q (R.mvPEqEval q m) y :=
    (K.S.bGt.twist.inv q g (R.mvPEqEval q m)).2 y separableAux_20.1
  have hT2Core := (K.S.bGt.twist.evalBd q (g • R.mvPEqEval q m) (R.mvPEqEval q m) hIntegralEqEq_2 hvol).2.1 (g • y)
  rw [hZAux.2.1, coefficientNormAux] at hT2Core
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.tiA 11 * K.J := by
    have h1 := RealDep.LamLowDepData.mulEqAdd_2 (K := K) 0
    have h2 := hN.powEq_4 (a := 2) (i := 11) (j := 13) rfl
    rw [RealDep.LamLowDepData.lamEq_3] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.tiA 13) * K.J := by rw [h1]; ring
      _ = 2 * K.tiA 11 * K.J := by rw [h2]
  have homMove : Real.log (q : ℕ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m)) ≤
      2 * K.tiA 11 * K.J * radius y.negShift :=
    calc Real.log (q : ℕ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m))
        ≤ Real.log (q : ℕ) * (radius y.negShift * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) diffExp
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLogLeL
            (mul_nonneg (by positivity) hN.lamStrictBd.le)) hY
      _ = 2 * K.tiA 11 * K.J * radius y.negShift := by rw [hLe]
  have s1 : -A.logAux_2 q (R.mvPEqEval q m) y ≤
      -A.logAux_2 q (R.mvPEqEval q m) (g • y) + 2 * K.tiA 11 * K.J * radius y.negShift := by
    have := (abs_le.1 hT2Core).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with hs_defCore
  have hJY : 0 ≤ K.J * radius y.negShift := mul_nonneg hN.valuePos_3.le hY
  have c0 : P / s ≤ K.tiA 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left ha1Core (hN.powBd2 21) hs
      _ = K.tiA 11 * K.J := by
          rw [hP, RealDep.LamLowDepData.lamEq_4]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.tiA 60 * K.J) * radius y.negShift ≤ K.tiA 11 * K.J * radius y.negShift := by
    have g1 : (K.j₀ : ℝ) * K.tiA 60 ≤ K.tiA 11 :=
      calc (K.j₀ : ℝ) * K.tiA 60 ≤ (K.Q : ℝ) ^ 2 * K.tiA 60 :=
            mul_le_mul_of_nonneg_right hNormEqMulLeMulOfNonnegRight (hN.valPos4 60).le
        _ = K.tiA 58 := hN.powEq_4 rfl
        _ ≤ K.tiA 11 := hN.powLeLeOneInvPosLe (by norm_num)
    calc (K.j₀ : ℝ) * (K.tiA 60 * K.J) * radius y.negShift = ((K.j₀ : ℝ) * K.tiA 60) * (K.J * radius y.negShift) := by
          ring
      _ ≤ K.tiA 11 * (K.J * radius y.negShift) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.tiA 11 * K.J * radius y.negShift := by ring
  have c2 : P * (2 * (2 * (radius y.negShift + e)) / s + 2 * (e + K.S.algIndepEqZero)) =
      4 * (P / s) * radius y.negShift + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.algIndepEqZero) := by ring
  have c3A : 4 * (P / s) * radius y.negShift ≤ 4 * (K.tiA 11 * K.J) * radius y.negShift :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have hMulEqBy_57 : K.tiA 11 * K.J ≤ P := by
    rw [hP, RealDep.LamLowDepData.lamEq_4, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.lamStrictBd.le hN.valuePos_3.le) (hN.oneLeLam 11)).trans
      (by nlinarith [hN.oneLeLam 10, mul_pos hN.lamStrictBd hN.valuePos_3])
  have ofNatH : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have b1A := hN.powLeF (i := 10) (j := 11) (by norm_num)
    have b2A : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right b1A (mul_nonneg hN.lamStrictBd.le hN.valuePos_3.le)
      linarith
    linarith
  have ofNat2 : P * K.S.algIndepEqZero ≤ K.tiA 50 * K.J :=
    calc P * K.S.algIndepEqZero ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 ha1Core
      _ = K.tiA 50 * K.J := by
          rw [hP, RealDep.LamLowDepData.lamEq_4]
          field_simp
  have dvdRflAlg : 8 * (K.tiA 11 * K.J) * radius y.negShift ≤ K.tiA 10 * K.J * radius y.negShift := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 10) (j := 11) (by norm_num)) hN.valuePos_3.le
    linarith [ha0]
  have dvdRflMk : 2 * (K.tiA 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.tiA 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.tiA 60 * K.J := by
      rw [RealDep.LamLowDepData.lamEq_4, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.valuePos_3.le hN.lamBound_3)
        (hN.powBd2 60).le
    have f2 : K.tiA 50 * K.J ≤ K.tiA 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f3A : K.tiA 60 * K.J ≤ K.tiA 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f4 : 100 * (K.tiA 41 * K.J) ≤ K.tiA 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (by norm_num)) hN.valuePos_3.le
    have f5 : 0 ≤ K.tiA 41 * K.J := mul_nonneg (hN.valPos4 41).le hN.valuePos_3.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, c3A, ofNatH, ofNat2, dvdRflAlg, dvdRflMk]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes)
open Arithmetic.G (InrD mat2)
section
variable {A : SmMask} {n : ℕ} {K : RealDep A n}
set_option maxRecDepth 4096 in
/-- 由线性关系推出乘积的上界。 -/
private theorem addLeLam (h : K.LamLowDepData) {ℓ N X₀ dstAux : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hLe_97 : ℓ ≤ K.L) (hValuationEq_3 : 0 ≤ X₀) (hMulBound_39 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hValueNonneg_97 : 0 ≤ dstAux) (hLamBound_9 : dstAux ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.tiA 50 * X₀ + K.tiA 60 * (dstAux + 2 * (N * K.tiA 50)) + 1) ≤
      N * ((K.tiA 9 - 2 * K.tiA 10) * K.lam * K.J) := by
  have hJA := h.valuePos_3
  have hlam := h.lamStrictBd
  have hQ := h.starPos
  have hL := h.valuePos_8
  have inlInr : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg inlInr (mul_nonneg hlam.le hJA.le)
  have hPowEqPowEq_2 : (K.Q : ℝ) ^ 8 * K.tiA 50 = K.tiA 42 :=
    h.powEq_4 (a := 8) (i := 42) (j := 50) (by norm_num)
  have hPowEqPowEq : (K.Q : ℝ) ^ 31 * K.tiA 73 = K.tiA 42 :=
    h.powEq_4 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.tiA 60 = K.tiA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
  have b₁ : ℓ * (N * K.tiA 50 * X₀) ≤ K.tiA 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hLe_97 hValuationEq_3).trans hMulBound_39
    calc ℓ * (N * K.tiA 50 * X₀) = (N * K.tiA 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.tiA 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg inlInr (h.valPos4 50).le)
      _ = K.tiA 42 * (N * (K.lam * K.J)) / 2 := by rw [← hPowEqPowEq_2]; ring
  have b₂ : ℓ * (K.tiA 60 * (dstAux + 2 * (N * K.tiA 50))) ≤ K.tiA 42 * (N * (K.lam * K.J)) := by
    have hLamEqZeroLe : K.tiA 50 ≤ K.lam := (h.powLeLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDep.LamLowDepData.lamEq_3
    have hinAux : dstAux + 2 * (N * K.tiA 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hLamEqZeroLe inlInr
      linarith
    have hQ2Aux : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.powLeF (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.leTransOnePosLe_2]
    have relIndexAux_2 := (h.valPos4 60).le
    have hLamEq_6 := (h.valPos4 73).le
    calc ℓ * (K.tiA 60 * (dstAux + 2 * (N * K.tiA 50)))
        ≤ K.L * (K.tiA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hLe_97 (mul_le_mul_of_nonneg_left hinAux relIndexAux_2)
            (mul_nonneg relIndexAux_2 (add_nonneg hValueNonneg_97
              (mul_nonneg zero_le_two (mul_nonneg inlInr (h.valPos4 50).le)))) hL.le
      _ = (K.tiA 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.tiA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.tiA 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.tiA 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2Aux hLamEq_6) hP
      _ = K.tiA 42 * (N * (K.lam * K.J)) := by rw [← hPowEqPowEq]; ring
  have b₃ : ℓ ≤ K.tiA 42 * (N * (K.lam * K.J)) := by
    have fieldRangeAux_3 : K.L ≤ K.J := div_le_self hJA.le (h.oneLeLam 13)
    have h1 : 1 ≤ K.tiA 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.oneBound_7 (by norm_num)) hN) h.lamBound_3
    calc ℓ ≤ K.J := hLe_97.trans fieldRangeAux_3
      _ ≤ (K.tiA 42 * N * K.lam) * K.J := le_mul_of_one_le_left hJA.le h1
      _ = K.tiA 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.tiA 10 + 3 * K.tiA 42 ≤ K.tiA 9 := by
    have c₁ := h.mulBoundAux_6 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.mulBoundAux_6 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.powLeLeOneInvPosLe (i := 9) (j := 41) (by norm_num)
    linarith [h.valPos4 9, h.valPos4 10, h.valPos4 42]
  have hMStrictBound_2 := mul_le_mul_of_nonneg_right hm hP
  have hLamEqMulNonneg : 0 ≤ K.tiA 42 * (N * (K.lam * K.J)) := mul_nonneg (h.valPos4 42).le hP
  have hsplit : ℓ * (N * K.tiA 50 * X₀ + K.tiA 60 * (dstAux + 2 * (N * K.tiA 50)) + 1) =
      ℓ * (N * K.tiA 50 * X₀) + ℓ * (K.tiA 60 * (dstAux + 2 * (N * K.tiA 50))) + ℓ := by ring
  have hgoal : N * ((K.tiA 9 - 2 * K.tiA 10) * K.lam * K.J) =
      K.tiA 9 * (N * (K.lam * K.J)) - 2 * (K.tiA 10 * (N * (K.lam * K.J))) := by ring
  have hResEq_2 : 2 * (K.tiA 10 * (N * (K.lam * K.J))) + 3 * (K.tiA 42 * (N * (K.lam * K.J))) ≤
      K.tiA 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.tiA 10 + 3 * K.tiA 42) * (N * (K.lam * K.J)) =
        2 * (K.tiA 10 * (N * (K.lam * K.J))) + 3 * (K.tiA 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end
/-- 由线性关系推出DepCondCond_7。 -/
theorem depOneLt : DepCondCond_7 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_26 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have ratFuncEqTop := liouvilleAux K dep τ h hs
  have sub11 := liouvilleAux_4 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hValueNonneg_25 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) diffExp
  have hLe_97 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.logDetEqMax.1])
  obtain ⟨a, hDst_5, hDst_2, hDst_4, hDst_3⟩ :=
    liouvilleAux_12 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hDepEq_9 : K.ssrMvP R.Z (K.mvPIffEval (toLexA K dep)) a y (N * K.tiA 50) 10 (K.Q ^ 10) :=
    liouvilleAux_26 K h (algMap K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.hElimGt.1 ratFuncEqTop.injectiveAux_2 ratFuncEqTop.kind.2
      hDst_5 hDst_2 hy
  have evalEqZero_3 : K.S.GradedFam R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K h).2 R.Z (logLeRk2 K dep) R.hElimGt ratFuncEqTop.card.1).1 (fun α => (ratFuncEqTop.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.powBoundAux_13 (i := 10) (j := 59) (by norm_num)
    have h2 := h.oneLePow 10
    omega
  have dst := (liouvilleAux_3 K h R.Z (K.mvPIffEval (toLexA K dep)) a (aevalEqCoeff K dep τ) y R.y₀ (N * K.tiA 50) (K.tiA 60)
    10 100 (K.Q ^ 10) 1 evalEqZero_3 hDepEq_9 R.depAux_9 le_rfl (by norm_num) hc).2.1
  have limTop := ((A.natNeEval2 q).matEqDist y ((m : ℝ≥0) • R.y₀)).1
  rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at limTop
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * cPair y.negShift R.y₀.negShift) ≤
      Real.log ((q : ℕ) : ℝ) * (A.natNeEval2 q).b y (R.mvPEqEval q m) :=
    mul_le_mul_of_nonneg_left limTop diffExp
  have hValuationEq_3 : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hValueNonneg_97 : 0 ≤ valLtOne K.S a 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (sections K.S (fun x => (a x : ℝ))
      (fun x => (aevalEqCoeff K dep τ x : ℝ)) - (N * K.tiA 50 * valLtOne K.S (aevalEqCoeff K dep τ) 0 +
        K.tiA 60 * (valLtOne K.S a 0 + 2 * (N * K.tiA 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * cPair y.negShift R.y₀.negShift :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hValueNonneg_25
  have hErrBd := addLeLam h (N := N) (Nat.one_le_cast.2 hN) hValueNonneg_25 hLe_97 hValuationEq_3 sub11.all hValueNonneg_97 hDst_4
  linarith [hDst_3, hI, hb, hErrBd]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
open Arithmetic.G (InrD mat2)
/-- 由prodSubms推出Loc。 -/
private theorem locGt_3 {σ : Type} [Finite σ] (Z : σ → sm16) (hZImpl : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (ResGeo.Loc.prodSubms hZImpl).comp f
/-- 由定义得submAux_21恒等式。 -/
private theorem submEq_100 {σ τ : Type} (g : APF.Ultralimits.sgEquiv) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16) :
    submAux_21 g (eNNRealId φ Z) = eNNRealId φ (submAux_21 g Z) :=
  rfl
set_option maxRecDepth 4096 in
/-- 逐点验证DepCondCond_2。 -/
theorem depHComp : DepCondCond_2 := by
  intro hDepEq_6 coeUnitOfCoprime shiftAux_6 arithCond_170 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hzAux_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCond_216,
    dvdTrans_2, -, -, -, -, -⟩ := Arithmetic.E.arithElimInr
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨continuousLinearMapProj_3, hDep_6, hDifferentiableOnStrictBound⟩, spanCond_9, -⟩ := arithCond_170 K dep τ hN hS R q m hG
  have injectiveAlgebraMap_25 := hDepEq_6 K dep τ hN hS
  have hSLCore := coeUnitOfCoprime K dep τ hN hS
  have hZImpl : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := hN.arithmeticOrder.1
  have iSupConstZero : SmLiftH (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have modelCond_11 : ∀ (β : InrD dep) (I : K.C), |((y (G.InrD.submatId β) I : ℤ) : ℝ)| *
      Real.exp (logLeRk2 K dep (.inr (β, true)) + 2 * K.x * K.r + K.realAux_2) ≤
        Real.exp (logLeRk2 K dep (.inr (β, false))) := by
    intro β I
    simp only [logLeRk2]
    calc |((y (G.InrD.submatId β) I : ℤ) : ℝ)| * Real.exp (K.realAux_2 + 2 * K.x * K.r + K.realAux_2)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.realAux_2 + 2 * K.x * K.r + K.realAux_2) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.realAux_2 + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.realAux_5 := Real.exp_le_exp.2 (by linarith [hN.logDetEqMax.1, hN.logDetEqMax.2.2.2.1])
  obtain ⟨subalgebraEqTop, hIntegralLtIndicator⟩ := ((shiftAux_6 K hN).2 R.Z (logLeRk2 K dep) R.hElimGt injectiveAlgebraMap_25.card.1).2.2
    (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true))
    (fun β => y (G.InrD.submatId β)) iSupConstZero modelCond_11
  have hW : saMvP (submAux_21 subalgebraEqTop R.Z) (eNNRealId (depAux_21 K dep y) R.Z) (K.π / 4) := hIntegralLtIndicator
  have hSubmGtDep : saMvP (submAux_21 subalgebraEqTop (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : DepMatrixCarrier K dep × K.C) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    hzAux_2 _ _ _ hW fun (x : DepMatrixCarrier K dep × K.C) v => v (.inl x.1, x.2)
  have hDepEqInl_4 : (fun (x : DepMatrixCarrier K dep × K.C) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact hSLCore.hDepEqInl_2 y _ x.1 x.2
  rw [hDepEqInl_4] at hSubmGtDep
  have hWEqPoly : dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) ≤ m * (3 * K.tiA 60) :=
    spanCond_9 subalgebraEqTop (le_trans hSubmGtDep (by linarith))
  refine ⟨continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3, ?_, ?_⟩
  ·
    have hdist : dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m) ≤
        2 * dist (continuousLinearMapProj_3 • R.mvPEqEval q m) (R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) := by
      calc dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m)
          = dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPEqEval q m) (continuousLinearMapProj_3 • R.mvPEqEval q m) := by
            rw [mul_smul, mul_smul, ← dist_smul continuousLinearMapProj_3, smul_inv_smul]
        _ ≤ dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPEqEval q m) (subalgebraEqTop • R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) +
            dist (R.mvPEqEval q m) (continuousLinearMapProj_3 • R.mvPEqEval q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (continuousLinearMapProj_3 • R.mvPEqEval q m) (R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) := by
            rw [dist_smul, dist_comm (R.mvPEqEval q m)]; ring
    have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hLogBound_54 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
    have hJA := hN.valuePos_3
    have e11 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.tiA 11 * K.J := by
      have h1 : K.L * K.tiA 0 = K.tiA 13 * K.J := RealDep.LamLowDepData.mulEqAdd_2 0
      have h2 : (K.Q : ℝ) ^ 2 * K.tiA 13 = K.tiA 11 := hN.powEq_4 rfl
      rw [RealDep.LamLowDepData.lamEq_3] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.tiA 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hPowEqPowEq : K.L * K.tiA 60 = K.tiA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
    have hLamEq_6 : K.tiA 73 ≤ K.tiA 11 := hN.powLeLeOneInvPosLe (by norm_num)
    have h11Core : 100 * K.tiA 11 ≤ K.tiA 10 := hN.mulBoundAux_6 (by norm_num)
    have hValuePosEq_4 := hN.valPos4 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.tiA 60 :=
      (add_nonneg) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.starPos.le 2) hN.lamStrictBd.le))
        (mul_nonneg (by norm_num) (hN.valPos4 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.tiA 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) diffExp
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.tiA 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.tiA 60) := mul_le_mul_of_nonneg_right hLogBound_54 hB
      _ = (4 * K.tiA 11 + 3 * K.tiA 73) * K.J := by
          linear_combination 4 * e11 + 3 * hPowEqPowEq
      _ ≤ K.tiA 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJA.le
  ·
    have E1Core : saMvP (submAux_21 continuousLinearMapProj_3 R.F) (fun (x : mat2 dep × K.C) (ω : MSS) =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2))
        (K.π / 4) :=
      hzAux_2 _ _ _ hDep_6 fun (x : mat2 dep × K.C) v => v (algMap K dep τ x.1, x.2)
    have hLocEq_4 : ∀ x, Loc (submAux_21 continuousLinearMapProj_3 R.F x) := fun x => (hZImpl _).locA continuousLinearMapProj_3
    have hLocGt_3 : ∀ x : mat2 dep × K.C, Loc (fun ω : MSS =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)) :=
      fun x => locGt_3 R.Z hZImpl fun v =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algMap K dep τ x.1, x.2)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLocEq_4 hLocGt_3 E1Core
    have SubPairwiseCond : saMvP (submAux_21 subalgebraEqTop (fun (x : mat2 dep × K.C) (ω : MSS) =>
          powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)))
        (fun (x : mat2 dep × K.C) (ω : MSS) =>
          powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depAux_21 K dep y fun α => R.Z α ω)
            (algMap K dep τ x.1, x.2)) (K.π / 4) :=
      hzAux_2 _ _ _ hW fun (x : mat2 dep × K.C) v =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algMap K dep τ x.1, x.2)
    have FullCond : (fun (x : mat2 dep × K.C) (ω : MSS) =>
          powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depAux_21 K dep y fun α => R.Z α ω)
            (algMap K dep τ x.1, x.2)) =
        eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l))
          (fun (x : mat2 dep × K.C) (ω : MSS) =>
            powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (hSLCore.hDepEq_4 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [FullCond] at SubPairwiseCond
    have E6 := hzAux_2 _ _ _ (liftCond_216 _ _ _ E1Core) fun (x : mat2 dep × K.C) v =>
      matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v x
    have T : saMvP (submAux_21 subalgebraEqTop (submAux_21 continuousLinearMapProj_3 R.F))
        (eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) (submAux_21 continuousLinearMapProj_3 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 SubPairwiseCond) E6
    have hLocEqBy : ∀ x, Loc (submAux_21 subalgebraEqTop (submAux_21 continuousLinearMapProj_3 R.F) x) := fun x => ((hZImpl _).locA continuousLinearMapProj_3).locA subalgebraEqTop
    have hLocGtRangeInclusion : ∀ x, Loc (eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l))
        (submAux_21 continuousLinearMapProj_3 R.F) x) := fun x =>
      locGt_3 (submAux_21 continuousLinearMapProj_3 R.F) hLocEq_4 fun v =>
        matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v x
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv : submAux_21 continuousLinearMapProj_3⁻¹ (submAux_21 continuousLinearMapProj_3 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : submAux_21 (continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) R.F = submAux_21 continuousLinearMapProj_3⁻¹ (submAux_21 subalgebraEqTop (submAux_21 continuousLinearMapProj_3 R.F)) := by
      rw [hComp, hComp]
    rw [submEq_100, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end
