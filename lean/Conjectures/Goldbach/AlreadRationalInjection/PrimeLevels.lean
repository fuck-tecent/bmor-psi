import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds
import Conjectures.Goldbach.AlreadRationalInjection.PrimeComparison

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-11/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
移植自已公开的有理根基证明，沿用其声明并提取所需结论。
-/

/-! 逐层迭代素数处的比较不等式，追踪整数缩放对取值和距离误差的影响。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M72146 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 改写证证rkDist对并次可加 -/
private theorem addBd39 {L:Type*} [Lattice L] [RLat L] (a a' b b':L) :
    RLat.rkDist (a ⊔ a') (b ⊔ b') ≤ RLat.rkDist a b+RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [RLat.relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), RLat.relLeAddLe2 a b a']
/-- 改写证证rkDist对交次可加 -/
private theorem addBd31 {L:Type*} [Lattice L] [RLat L] (a a' b b':L) :
    RLat.rkDist (a ⊓ a') (b ⊓ b') ≤ RLat.rkDist a b+RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [RLat.relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), RLat.relLeAddLe a b a']
set_option maxRecDepth 4096 in
/-- 用K.μ控制乘2的积 -/
private theorem powBd309 {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n}
    (h:K.AddLevel) {c c':ℕ} (hc:c+c' ≤ K.Q^9) :
    2*(((c:ℝ)+c')*K.D₀)/(1/(K.Q:ℝ)^60) ≤ K.μ := by
  have hc':(c:ℝ)+c' ≤ (K.Q:ℝ)^9 := by exact_mod_cast hc
  have hPowBdE14 := h.powBd37 (i := 9) (j := 20) (by norm_num)
  have hQ := h.powBd3 60
  have hη:K.level.η*K.μ ≤ K.μ/(K.Q:ℝ)^60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.valNonneg10
  have hμ:(K.Q:ℝ)^20*K.D₀*(K.Q:ℝ)^60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.lamBinEnt2.2.2.trans hη)
  have h2:2*(((c:ℝ)+c')*K.D₀) ≤ (K.Q:ℝ)^20*K.D₀ := by
    nlinarith [h.valPos12, h.powBd3 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ
namespace DepPrimesDep
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} {a:DepPrimesDep K dep τ}
/-- 推出a.HasFderiv T U real38 c' -/
theorem HasFderiv.mono (h:K.AddLevel) (_hs:DepCardDep K dep τ) {T:A.M.Sub Unit}
    {U:primesSm A n (mat2 dep)} {ϱ real38:ℝ} {c c':ℕ} (hT:a.HasFderiv T U ϱ c)
    (hLamBd3:ϱ ≤ real38) (hc:c ≤ c'):a.HasFderiv T U real38 c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := maxCard
  obtain ⟨hTMem2, natLeIffEqZeroCoeffEq, addMembership⟩ := hT
  have hc':(c:ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨hTMem2, natLeIffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' h.valPos12.le),
    hmono K.level _ _ _ _ addMembership (mul_le_mul_of_nonneg_right hc' h.valNonneg10)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hLamBd3⟩⟩
set_option maxRecDepth 4096 in
/-- 线性组合传递a.HasFderiv条件 -/
private theorem HasFderiv.valPrimesEqZero (h:K.AddLevel) {T T':A.M.Sub Unit}
    {U U':primesSm A n (mat2 dep)} {ϱ real38:ℝ} {c c':ℕ} (hT:a.HasFderiv T U ϱ c)
    (hT':a.HasFderiv T' U' real38 c') (hc:c+c' ≤ K.Q^9) :
    a.HasFderiv (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ+real38+1/(K.Q:ℝ)^60) (c+c'+1) ∧
      a.HasFderiv (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ+real38+1/(K.Q:ℝ)^60)
        (c+c'+1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := maxCard
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := AtomNonneg.atomNonpos
  obtain ⟨hTMem2, natLeIffEqZeroCoeffEq, addMembership⟩ := hT
  obtain ⟨hHT2, hHTAux3, hHTAux⟩ := hT'
  obtain ⟨-, hi, hLevel_5, hMatNe5⟩ := hI A d T T' hTMem2 hHT2
  have hD := h.valPos12
  have hdefAux: ∀ s:Finset Nat.Primes,
      ∑ P ∈ s, A.locJoinDefect P T T'*Real.log (P:ℕ) ≤ ((c:ℝ)+c')*K.D₀ := by
    intro s
    have le: ∑ P ∈ s, Real.log (P:ℕ)*A.locJoinDefect P T T' ≤
        ∑' P:Nat.Primes, Real.log (P:ℕ)*A.locJoinDefect P T T' :=
      (APF.AddNeTopLeAdd.summGtLog3 d hTMem2 hHT2).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold AtomNonneg.primesLog4 at hi
    simp only [mul_comm (A.locJoinDefect _ T T')]
    linarith
  have idealMvPowerSeries_4 := hsum K.level (fun P => A.locJoinDefect P T T') _ (1/(K.Q:ℝ)^60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.powBd3 60; positivity) hdefAux
  have hBothE := hand K.level _ _ _ _ (hand K.level _ _ _ _ addMembership hHTAux) idealMvPowerSeries_4
  have hcountA:(c:ℝ)*K.μ+c'*K.μ+2*(((c:ℝ)+c')*K.D₀)/(1/(K.Q:ℝ)^60) ≤
      ((c+c'+1:ℕ):ℝ)*K.μ := by
    push_cast; linarith [powBd309 h hc]
  refine ⟨⟨AGG.smsSup hTMem2 hHT2, ?_, hmono K.level _ _ _ _ hBothE hcountA
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨AGG.smsInf hTMem2 hHT2, ?_, hmono K.level _ _ _ _ hBothE hcountA
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' hTMem2 hHT2).1, addBd39 (A.red P T) (A.red P T') (U P E) (U' P E),
      RLat.relBd4 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' hTMem2 hHT2).2, addBd31 (A.red P T) (A.red P T') (U P E) (U' P E),
      RLat.relBd4 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
/-- 用mono推出a.HasFderiv -/
private theorem HasFderiv.evalGt39 (h:K.AddLevel) (hs:DepCardDep K dep τ) {α:Type}
    (f:α → A.M.Sub Unit) (U:α → primesSm A n (mat2 dep)) (ϱ:ℝ) (c:ℕ) (x:sm6 α)
    (hx:x.ForAllA fun i => a.HasFderiv (f i) (U i) ϱ c) (hw:saMvP2 x*(c+1) ≤ K.Q^9) :
    a.HasFderiv (x.eval f) (fun P E => x.eval fun i => U i P E)
      (saMvP2 x*ϱ+((saMvP2 x:ℝ)-1)*(1/(K.Q:ℝ)^60)) (saMvP2 x*(c+1)-1) := by
  induction x with
  | atom i => exact HasFderiv.mono h hs hx (by simp [saMvP2]) (by simp [saMvP2])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c+1) (PPM.WittGeo.oneBd17 x)
    have hwy := Nat.mul_le_mul_right (c+1) (PPM.WittGeo.oneBd17 y)
    change (saMvP2 x+saMvP2 y)*(c+1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).valPrimesEqZero h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [saMvP2]; push_cast; ring
    · simp only [saMvP2]; rw [add_mul]; omega
set_option maxRecDepth 4096 in
/-- 由单调性传递a.HasFderiv条件 -/
theorem HasFderiv.eval (h:K.AddLevel) (hs:DepCardDep K dep τ) {α:Type}
    (f:α → A.M.Sub Unit) (U:α → primesSm A n (mat2 dep)) (ϱ:ℝ) (c:ℕ) (x:sm6 α)
    (hx:x.ForAllA fun i => a.HasFderiv (f i) (U i) ϱ c) (hw:saMvP2 x*(c+1) ≤ K.Q^9) :
    a.HasFderiv (x.eval f) (fun P E => x.eval fun i => U i P E)
      (saMvP2 x*(ϱ+1/(K.Q:ℝ)^60)) (saMvP2 x*(c+1)) := by
  refine (HasFderiv.evalGt39 h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have:(1:ℝ) ≤ saMvP2 x := by exact_mod_cast PPM.WittGeo.oneBd17 x
  have:(0:ℝ) ≤ 1/(K.Q:ℝ)^60 := by positivity
  nlinarith
/-- 以乘2的积约束RLat.rkDist -/
theorem HasFderiv.powBd464 (h:K.AddLevel) (hs:DepCardDep K dep τ)
    {T T':A.M.Sub Unit} {U:primesSm A n (mat2 dep)} {ϱ real38:ℝ} {c c':ℕ}
    (hT:a.HasFderiv T U ϱ c) (hT':a.HasFderiv T' U real38 c') (hc:c+c' ≤ K.Q^9) :
    RLat.rkDist T T' ≤ 2*(ϱ+real38+1/(K.Q:ℝ)^60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.valPrimesEqZero h hT' hc
  obtain ⟨B₃, hEncardLePow, h₃⟩ := (LevelLevel.level3 (Z' := a.frame) h 1 a.hElimGt (fun α => (a.size α).2)
    (cardBd13 h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    smMes
  have h2:((c+c'+1:ℕ):ℝ)*2 ≤ (K.Q:ℝ)^60 := by
    have := h.powBd56 (i := 9) (j := 60) (by norm_num)
    have := h.oneLePow3 9
    exact_mod_cast (by omega:(c+c'+1)*2 ≤ K.Q^60)
  obtain ⟨P, hPW, logHt8⟩: ∃ P ∈ K.level.idealNeZero, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! hNeA
    have hcard:(K.level.idealNeZero.card:ℝ) ≤ B₁.card+B₂.card+B₃.card := by
      have := (Finset.card_le_card fun P hP => hNeA P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.logBd, mul_le_mul_of_nonneg_right h2 h.valNonneg10]
  obtain ⟨E, hE⟩ := h₃ P hPW fun hB => logHt8 (by simp [hB])
  have hEImpl := hmono ((P:ℕ)^n) a.frame E (10*K.π) (90*K.π) hE (by linarith [h.arithmeticOrder.1])
  have hd₁ := (h₁ P hPW fun hB => logHt8 (by simp [hB])).2 E hEImpl
  have hd₂ := (h₂ P hPW fun hB => logHt8 (by simp [hB])).2 E hEImpl
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := RLat.subBd (A.red P (T ⊔ T')) (U P E)
  have v₂ := RLat.subBd (A.red P (T ⊓ T')) (U P E)
  rw [show RLat.val (A.red P (T ⊔ T')) = RLat.val (T ⊔ T') from A.rank_red P _, abs_le] at v₁
  rw [show RLat.val (A.red P (T ⊓ T')) = RLat.val (T ⊓ T') from A.rank_red P _, abs_le] at v₂
  change RLat.val (T ⊔ T')-RLat.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]
/-- 由单调性验证K.LevelH -/
private theorem IterateClass.levelGeDep (h:K.AddLevel) (V:a.IterateClass) {g:sgEquiv} {z:ι → ℤ}
    {s t:InrD dep → ℝ≥0} (hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff:ExpBdH (sm91 g a.frame) (G.rkE dep z a.frame) K.π) :
    K.LevelH (G.rkE dep z a.frame) (((1:ℕ):ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1:ℕ)*K.logRk3 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.hElimGt.1).valEMem (i := 99) h hoff).mono h
    (h.logRkBd2 (by norm_num:52 ≤ 60)) (by norm_num:90 ≤ 99) le_rfl
  simpa using this
/-- 由单调性验证a.HasFderiv -/
private theorem IterateClass.repStep2 (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (V:a.IterateClass) {g:sgEquiv} {z:ι → ℤ} {s t:InrD dep → ℝ≥0} (l:ℤ) (hw:Dep13 s t)
    (hy:K.LevelH (G.rkE dep z a.frame) (((1:ℕ):ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1:ℕ)*K.logRk3 52) 90 1) :
    a.HasFderiv (PrimesStep.sub99 A g ((V.rep s t).step l)) (a.primesMat z s t l) (1/(K.Q:ℝ)
        ^ 32) 3 :=
  (a.stepLam h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl
/-- 构造a.HasFderiv所需见证 -/
theorem IterateClass.repStep (h:K.AddLevel) (hs:DepCardDep K dep τ) (V:a.IterateClass)
    (g:sgEquiv) (z:ι → ℤ) (s t:InrD dep → ℝ≥0) (l:ℤ) (hw:Dep13 s t)
    (hoff:ExpBdH (sm91 g a.frame) (G.rkE dep z a.frame) K.π) :
    a.HasFderiv (PrimesStep.sub99 A g ((V.rep s t).step l)) (a.primesMat z s t l) (1/(K.Q:ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.HasFderiv (PrimesStep.sub99 A g ((V.rep s t).step l)) (a.primesMat 0 s t l)
        (1/(K.Q:ℝ)^32) 3) := by
  have hy := V.levelGeDep h hw.1 hoff
  refine ⟨V.repStep2 h hs l hw hy, fun hle => V.repStep2 h hs l hw ?_⟩
  exact (LevelLevel.levelIff _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((LevelLevel.levelIff _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)
/-- 构造a.HasFderiv所需见证 -/
theorem IterateClass.level8 (h:K.AddLevel) (hs:DepCardDep K dep τ) (V:a.IterateClass)
    (x:G.DepTight dep (ι → ℤ)) (hx:a.Dep24 x) :
    a.HasFderiv (V.sub29 x) (V.primesMat2 x) (1/(K.Q:ℝ)^32) 3 ∧
      a.HasFderiv (V.sub29 x) (a.primesMat x.y x.s x.t (x.β*K.level5)) (5/(K.Q:ℝ)^4)
        3 := by
  have hoff := a.im2 x.y hx.1
  refine ⟨(V.repStep h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have hIcoInclusion := V.hLevelBd x.s x.t x.β
  have hl: |((V.level x.s x.t x.β:ℤ):ℝ)/((1:ℕ):ℝ)-x.β*K.level5| ≤
      2*K.logRk3 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hIcoInclusion.1, hIcoInclusion.2]
  have hT := a.stepLam h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.levelGeDep h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e:2*(2*K.logRk3 4)/K.levelLam = 4/(K.Q:ℝ)^4 := by
    rw [LevelLevel.logEqLam]
    field_simp [h.levelLamPos.ne', (h.powBd3 4).ne']
    ring
  have h32:1/(K.Q:ℝ)^32 ≤ 1/(K.Q:ℝ)^4 :=
    one_div_le_one_div_of_le (h.powBd3 4) (h.powBd81 (by norm_num))
  rw [e]
  linarith [show 1/(K.Q:ℝ)^4+4/(K.Q:ℝ)^4 = 5/(K.Q:ℝ)^4 by ring]
end DepPrimesDep
end ExpBd.PrLevels
end
end

/- P.M86149 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 将actFil值化为L2F.ofLatEl S -/
private theorem arEq10 {F':Type} [Field F'] (B:GsGeo F') (g:sgEquiv)
    {S:B.M.Sub Unit} (hS:(B.act.hom g).app Unit S = S):B.actFil g (L2F.ofLatEl S) = L2F.ofLatEl S := by
  refine L2F.ext (funext fun c => ?_)
  rw [GsGeo.stepEqAct, L2F.stepEqBot2]
  split_ifs
  · simp
  · exact hS
  · simp
/-- 推出w*(1/q^32+1/q^60)≤(1/q^15)^2 -/
private theorem powBd1641 {q w:ℝ} (hq:2 ≤ q) (hw:w ≤ q) :
    w*(1/q^32+1/q^60) ≤ (1/q^15)^2 := by
  have hq₀:0 < q := by linarith
  have h₁:1/q^60 ≤ 1/q^32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂:q*(2/q^32) = 2/q^31 := by field_simp
  have h₃:(1/q^15)^2 = q/q^31 := by field_simp
  calc w*(1/q^32+1/q^60) ≤ q*(2/q^32) :=
        mul_le_mul hw (by linarith [show 2/q^32 = 1/q^32+1/q^32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1/q^15)^2 := by
        rw [h₂, h₃]
        gcongr
/-- 把APF.RMA.box化为negShift -/
private theorem addNegRevEq2 {L:Type*} [CRL L] (u v:L2F L) :
    (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2,
    RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 用和控制半径 -/
private theorem addBd684 {A:AGG} (y:A.M.F) (T:A.M.Sub Unit) (k:ℕ) :
    radius (APF.RMA.box y ((k:ℝ≥0) • L2F.ofLatEl T)).negShift ≤ radius y.negShift+k := by
  have hm:APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁:radius (L2F.ofLatEl T) ≤ 1 := by
    have h₂ := (L2F.leTopNonnegLe T).trans_eq hm
    rw [← L2F.pow5] at h₂
    nlinarith [valNN (L2F.ofLatEl T)]
  have h₃ := (L2F.rBd2 hm (L2F.ofLatEl T)).trans h₁
  rw [← addNegRevEq2, L2F.eqNeSimpEq]
  have h₄:radius (APF.RMA.box y.negShift ((k:ℝ≥0) • (L2F.ofLatEl T).negShift)) ≤
      radius y.negShift+radius ((k:ℝ≥0) • (L2F.ofLatEl T).negShift) := by
    simpa [RMA.radius] using RMA.distBd y.negShift ((k:ℝ≥0) • (L2F.ofLatEl T).negShift) 0 0
  rw [val3, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]
namespace DepPrimesDep.IterateClass
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} {a:DepPrimesDep K dep τ}
  (V:a.IterateClass)
/-- 用k*K.logRk3 3控制和 -/
private theorem lamLeMul (h:K.AddLevel) (k casesZero ny:ℝ) (hk₁:K.logRk3 4 ≤ k)
    (hk₂:k ≤ 2*K.logRk3 4) (hnx:casesZero ≤ K.Q*K.levelLam) (hny:ny ≤ casesZero+k) :
    K.logRk3 10*ny +
        (K.Q:ℝ)^11*K.levelLam*(K.logRk3 60+k/(K.Q:ℝ)^15+K.level.dim2)
            +
        K.logRk3 40+2*K.logRk3 9*K.levelLam+k^2/2 +
        K.logRk3 10*(2*casesZero+k)+1/(K.Q:ℝ)^60 ≤
      k*K.logRk3 3 := by
  have hlev := h.levelLamPos
  have hk₀:0 ≤ k := (h.logRkPos 4).le.trans hk₁
  have e₁:(K.Q:ℝ)^11*K.logRk3 60 = K.logRk3 49 := h.logRkE rfl
  have e₂:(K.Q:ℝ)^11*K.logRk3 19 = K.logRk3 8 := h.logRkE rfl
  have e₃:k/(K.Q:ℝ)^15 ≤ 2*K.logRk3 19 := by
    rw [div_le_iff₀ (h.powBd3 15)]
    have:(K.Q:ℝ)^15*K.logRk3 19 = K.logRk3 4 := h.logRkE rfl
    linarith
  have e₄:K.levelLam*K.level.dim2 ≤ K.logRk3 60 := by
    rw [LevelLevel.logEqLam, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 hlev.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity:(0:ℝ) ≤ (K.Q:ℝ)^11*K.levelLam)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.powBd3 11).le
  have f₃:(K.Q:ℝ)^11*K.levelLam*(2*K.logRk3 19) =
      2*K.levelLam*K.logRk3 8 := by
    rw [← e₂]; ring
  have f₄:(K.Q:ℝ)^11*K.levelLam*(K.logRk3 60+k/(K.Q:ℝ)^15 +
      K.level.dim2) =
      K.levelLam*((K.Q:ℝ)^11*K.logRk3 60) +
        (K.Q:ℝ)^11*K.levelLam*(k/(K.Q:ℝ)^15) +
        (K.Q:ℝ)^11*(K.levelLam*K.level.dim2) := by ring
  have hRenameE := (h.logRkPos 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny hRenameE
  have a₂ := mul_le_mul_of_nonneg_left hnx hRenameE
  have a₃:K.logRk3 10*(K.Q*K.levelLam) = K.logRk3 9*K.levelLam := by
    rw [← h.logRk4 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁:1/(K.Q:ℝ)^60 ≤ K.logRk3 60 := by
    rw [LevelLevel.logEqLam]; gcongr; exact h.oneLeLevelLam
  have c₁ := mul_le_mul_of_nonneg_left (h.logRkBd (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.logRkBd (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.logRkBd (by norm_num:8 < 9)) hlev.le
  have c₄ := mul_le_mul_of_nonneg_left (h.logRkBd (by norm_num:7 < 8)) hlev.le
  have diagonal6 := mul_le_mul_of_nonneg_left (h.logRkBd (by norm_num:7 < 49)) hlev.le
  have c₆ := h.logRkBd (show 7 < 40 by norm_num)
  have hComputableGt_3 := h.logRkBd (show 7 < 49 by norm_num)
  have hLevel := h.logRkBd (show 7 < 60 by norm_num)
  have hMapNat:K.logRk3 7 ≤ K.levelLam*K.logRk3 7 :=
    le_mul_of_one_le_left (h.logRkPos 7).le h.oneLeLevelLam
  have p₁:K.logRk3 4*K.logRk3 3 = K.logRk3 7*K.levelLam :=
    K.logRkId3 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.logRkPos 3).le
  have hLevelLamEqMulNonneg:0 ≤ K.levelLam*K.logRk3 7 := mul_nonneg hlev.le (h.logRkPos 7).le
  rw [f₄, e₁]
  linarith
/-- 验证差满足A.StepGen -/
theorem evalLeLevel (h:K.AddLevel) (hs:DepCardDep K dep τ) (x:sm6 (G.DepTight dep (ι → ℤ)))
    (hx:x.ForAllA a.Dep24) (hw:saMvP2 x ≤ K.Q) :
    A.StepGen (x.eval V.sub29) ∧ -d.deg (x.eval V.sub29) ≤ (K.Q:ℝ)^9*K.D₀ ∧
      ∀ N:ℕ, DependsRenaming.NatDeg2 K.level a.frame ((N:ℝ≥0) • L2F.ofLatEl (x.eval V.sub29))
        (N/(K.Q:ℝ)^15) (90*K.π) ((K.Q:ℝ)^9*K.μ) := by
  have hc:saMvP2 x*(3+1) ≤ K.Q^9 := by
    have := h.powBd56 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc':((saMvP2 x*(3+1):ℕ):ℝ) ≤ (K.Q:ℝ)^9 := by exact_mod_cast hc
  obtain ⟨injectiveWord, hdegAux, B, hB, hDepGtE⟩ := DepPrimesDep.HasFderiv.eval h hs V.sub29 V.primesMat2 _ _ x
    (hx.mono fun i hi => (V.level8 h hs i hi).1) hc
  have hfix := a.evalGt22 V.primesMat2 x fun i =>
    a.levelIsExact i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨injectiveWord, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.valNonneg10), fun P hP logHt8 E hE => ?_⟩⟩
  · nlinarith [h.valPos12]
  obtain ⟨real31, hd⟩ := hDepGtE P hP logHt8
  refine ⟨(N:ℝ≥0) • L2F.ofLatEl (x.eval fun i => V.primesMat2 i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).actFil g _ = _
    rw [GsGeo.sgAbsEq, arEq10 _ g (hfix P hP real31 E hE.1 g hg)]
  · rw [AGG.resE, RMA.distE, AGG.resEqRed2, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [L2F.InfEqLeftStep.dist19]
    exact (hd E hE).trans (powBd1641 (by linarith [h.starPosBdLe])
      (by exact_mod_cast hw))
set_option maxRecDepth 4096 in
/-- 用和控制degLog -/
theorem degLeMat (h:K.AddLevel) (hs:DepCardDep K dep τ) (ω:ι → ℝ≥0)
    (p:A.X a.q) (x:sm6 (G.DepTight dep (ι → ℤ))) (hω: ∀ l, ω l ≤ 1) (hp:(A.pl a.q).intE p = 0)
    (log154:LevelDepH K a.q a.Λ a.frame ω p) (hx:x.ForAllA a.Dep24) (hw:saMvP2 x ≤ K.Q) :
    PrimesStep.degLog d a.q p (x.eval V.sub29) ≤
      K.J*cPair (L2F.ofLatEl (x.eval V.sub29)).negShift (V.rep 0 fun β => ω (G.InrD.submatId β)).negShift +
        K.logRk3 3*K.J := by
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep_spec 0 (fun β => ω (G.InrD.submatId β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.rep3 0 (fun β => ω (G.InrD.submatId β))
  generalize V.rep 0 (fun β => ω (G.InrD.submatId β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hPtSmBd, hNatDeg2, hLam_21⟩ := V.evalLeLevel h hs x hx hw
  generalize x.eval V.sub29 = T at hPtSmBd hNatDeg2 hLam_21 ⊢
  obtain ⟨hk₁, hk₂, hk₀, sqrt22⟩ := h.logRkBd3
  generalize ⌈K.logRk3 4⌉₊ = k at hk₁ hk₂ hk₀ sqrt22
  have hQ:1 ≤ K.Q^10 := h.oneLePow3 10
  have hlowAux:K.level.NumHt3 y := (hrp.1.monoLeRight h hQ).low h
  have hind := LevelLevel.valPosPrGe h k hPtSmBd hNatDeg2 sqrt22 hrp.1
  have hLevelEqLow:K.level.NumHt3 ((k:ℝ≥0) • L2F.ofLatEl T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := log154 y (hrp.mono h (h.logRkBd2 (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, shift6, -, -, primesH5, -⟩ :=
    DependsRenaming.lawMass smMes maxCard SADifferentiable.leRflPrimes
  have hπ:0 ≤ K.π := h.arithmeticOrder.1.le
  have hμ := h.valNonneg10
  have hLevel2 := primesH5 K.level a.frame y _ _ _ (K.logRk3 60) (10*K.π) K.μ (hrp.levelA h) le_rfl
    (by push_cast; linarith) (by simp)
  have hLevel3 := primesH5 K.level a.frame _ _ _ _ (k/(K.Q:ℝ)^15) (10*K.π) ((K.Q:ℝ)^9*K.μ)
    (hLam_21 k) le_rfl (by linarith) le_rfl
  have hm:K.μ+(K.Q:ℝ)^9*K.μ+K.level.rootAck2 ≤ (K.Q:ℝ)^10*K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.powBd37 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.powBd51 9) hμ
    linarith [h.lamBinEnt2.2.1]
  have hsh := primesH5 K.level a.frame _ _ _ _ _ (10*K.π) ((K.Q:ℝ)^10*K.μ)
    (shift6 K.level a.frame y _ _ _ _ _ _ hLevel2 hLevel3 hlowAux hLevelEqLow) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.logRkPos 60).le (by positivity)) (Real.sqrt_nonneg _)) hsh
  have hValueEqZero_15:k ≤ K.level.dimCond :=
    sqrt22.trans ((Nat.le_mul_of_pos_left _ (h.oneLePow3 60)).trans h.low.1)
  have hubAux := degLeLog d K.level.rkRkPos2.box K.level.hOneLeDim hValueEqZero_15 hfin hlowAux.2.1
      hPtSmBd a.intE hp
    h.valPos3.le (h.logRkPos 10).le hdist (hb y) htop hDx
  have hC:K.level.rootAck*(K.level.dimCond:ℝ)*Real.log (2*K.level.dimCond) ≤
      K.J*(1/(K.Q:ℝ)^60) := by
    have hR:(1:ℝ) ≤ K.level.dimCond := by exact_mod_cast K.level.hOneLeDim
    have diffExp:Real.log (2*K.level.dimCond) ≤ 2*K.level.dimCond :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.rootAck*(K.level.dimCond:ℝ)*Real.log (2*K.level.dimCond)
        ≤ K.level.rootAck*K.level.dimCond*(2*K.level.dimCond) :=
          mul_le_mul_of_nonneg_left diffExp (mul_nonneg K.level.rkRkPos2.nonneg (by linarith))
      _ = 2*K.level.rootAck*(K.level.dimCond:ℝ)^2 := by ring
      _ ≤ K.J/(K.Q:ℝ)^60 := h.powLeAdd
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (lamLeMul h k _ _ hk₁ hk₂ hnx
    (addBd684 y T k)) h.valPos3.le
  have htrAux: √(8*(K.level.dimCond:ℝ)*K.level.η) = K.level.dim2 := rfl
  rw [htrAux] at hubAux
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀:(0:ℝ) < k)
  linarith
end DepPrimesDep.IterateClass
end ExpBd.PrLevels
end
end

/- P.M42109 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
/-- 用外延性证ZMod为单位 -/
private theorem isUnitMod3 {q P:Nat.Primes} (h:P ≠ q) (k:ℕ) :
    IsUnit (((q:ℕ):ZMod ((P:ℕ)^k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k
set_option maxRecDepth 4096 in
/-- 由mem_ofPred_eq推得levelFld -/
theorem levelFld (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (R:DepDep K dep τ) (q:Nat.Primes) (m:ℕ) (g:sgEquiv)
    (hoff:ExpBdH (sm91 g R.Z) (sm211 (univA K dep τ (((q:ℕ):ℤ)^m)) R.Z) (K.π
        / 4)) :
    DependsRenaming.SmMod30 K.level R.I R.fldE g⁻¹ (10*K.π) 1 := by
  set u:ℤ := ((q:ℕ):ℤ)^m
  set L:mat2 dep → sm63 :=
      fun β ω => sm211 (univA K dep τ u) R.Z (matDep6 K dep τ β) ω
  have hπ:0 < K.π := h.arithmeticOrder.1
  obtain ⟨B, hB, hallAux⟩ := (LevelLevel.level3 h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (smCond16 R.Z (dep35 K dep) 0 R.hElimGt Function.Embedding.inr)
    (fun α => (depBd10 h (.inr α)).2) (cardBd13 h hs).2.2).1
  have hDepGt:ExpBdH L (sm91 g R.fldE) (K.π/4) :=
    sm13 _ _ _ (sm11 _ _ _ hoff fun β v => v (matDep6 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP logHt8 => ?_⟩
  · have:((insert q B).card:ℝ) ≤ B.card+1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have real31:P ≠ q := fun e => logHt8 (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, dist12⟩ := hallAux P hP fun h => logHt8 (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (DependsRenaming.lawMass smMes maxCard
      SADifferentiable.leRflPrimes).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.dependsOnInr α) R.disjointSpan dist12
  let U := (isUnitMod3 real31 n).unit^m
  let f:InrD dep → (DepCarrier2 K dep → ℤ) → ℤ := fun β => (univEqInl hs u β).choose
  let Y:ResGeo.ExpDep.SzCarrier2 R.I → DepCarrier2 K dep → ℤ :=
    fun c x => R.Z (.inl x) (extendZero R.I c)
  let w:mat2 dep → (ZMod ((P:ℕ)^n))ˣ := fun α =>
    if α.2 then 1 else U^dep29 K τ (G.InrD.submatId α.1)
  let s:ResGeo.ExpDep.SzCarrier2 R.I → mat2 dep → ZMod ((P:ℕ)^n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c):ℤ):ZMod ((P:ℕ)^n))
  let e:ResGeo.ExpDep.SzCarrier2 R.I →
      (mat2 dep → ZMod ((P:ℕ)^n)) ≃ (mat2 dep → ZMod ((P:ℕ)^n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := ResGeo.Indep.mvPDvdEval hE.1 hind e
  let E₁:mat2 dep → MSS → ZMod ((P:ℕ)^n) := fun α ω =>
    e (ResGeo.smSz R.I ω) (fun α => E α ω) α
  have key: ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω:ℤ):ZMod ((P:ℕ)^n))) → ∀ β,
      E₁ β ω = ((L β ω:ℤ):ZMod ((P:ℕ)^n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY:Y (ResGeo.smSz R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => ResGeo.ExpDep.smSzE (R.dependsOnInl x) ω
      change s (ResGeo.smSz R.I ω) (β, false)+(w (β, false):ZMod ((P:ℕ)^n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, sm211, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (univEqInl hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (ResGeo.smSz R.I ω) (β, true)+(w (β, true):ZMod ((P:ℕ)^n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, sm211, matDep6, univA]
  have hCoeffMemBd:ZMod2 ((P:ℕ)^n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have hMonoE := locZMod _ (sm91 g R.fldE) E₁ _ (addLeAdd _ _ _ E₁ K.π (K.π /
      4) hCoeffMemBd hDepGt)
    (fun β => (R.hElimGt.1 (matDep6 K dep τ β)).locA g) g⁻¹
  have hback:sm91 g⁻¹ (sm91 g R.fldE) = R.fldE := by
    funext β
    change moveVar (g⁻¹*g) (R.fldE β) = R.fldE β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoE
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), expBd70 _ _ _ _ _ hMonoE (by linarith), ?_⟩
  have hfix:(fun ω α => moveVar g⁻¹⁻¹ (moveVar g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change moveVar (g⁻¹⁻¹*g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]
namespace Val4
variable {R:DepDep K dep τ} {q:Nat.Primes} {m:ℕ}
set_option maxRecDepth 4096 in
/-- 线性组合证积的上下界 -/
private theorem mulLeLog17 (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (hg:Val4 R q m) (l:ι) :
    τ l*K.J ≤ (m*dep29 K τ l:ℕ)*Real.log (q:ℕ) ∧
      (m*dep29 K τ l:ℕ)*Real.log (q:ℕ) ≤ 2*K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := oneLePow4 hs l
  have inl57:(0:ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr':(dep29 K τ l:ℝ) ≤ (K.Q:ℝ)^13+1 := by exact_mod_cast hr
  have hQ := h.powBd37 (i := 0) (j := 13) (by norm_num)
  have hJA:(K.Q:ℝ)^13*K.level2 = K.J := h.pow81
  have hb:(K.Q:ℝ)^13*(K.J/(K.Q:ℝ)^60) = K.J/(K.Q:ℝ)^47 :=
    h.pow64 K.J (by norm_num)
  have hb':100*(K.J/(K.Q:ℝ)^47) ≤ K.level2 :=
    h.powBd113 h.valPos3.le (by norm_num)
  have hX := h.powLeLog.1
  have hL := h.valPos36
  rw [Nat.cast_mul, mul_comm (m:ℝ), mul_assoc]
  have hx0:0 ≤ (m:ℝ)*Real.log (q:ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.powBd3 13).le inl57]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith:_ ≤ K.level2)) hx0 (by positivity)]
/-- 由单调性估计指数的下界 -/
private theorem expDep (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (hg:Val4 R q m) {z:ι → ℤ}
    (hz:Exp31 K q (fun l => m*dep29 K τ l) z) (β:InrD dep) :
    |(z (G.InrD.submatId β):ℝ)| * Real.exp (dep35 K dep (.inr (β, true))+K.real15) ≤
      Real.exp (dep35 K dep (matDep6 K dep τ (β, false))) := by
  set r := dep29 K τ (G.InrD.submatId β)
  have hW:dep35 K dep (matDep6 K dep τ (β, false)) = K.real22+r*K.level2 :=
    depEqAdd β (oneLePow4 hs _).2.1
  have hr:(1:ℝ) ≤ r := by exact_mod_cast (oneLePow4 hs _).1
  have hq:(0:ℝ) < (q:ℕ) := Nat.cast_pos.2 q.2.pos
  have hpowA:((q:ℕ):ℝ)^(m*r) ≤ Real.exp (r*K.level2) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.powLeLog.1))
      (by positivity:(0:ℝ) ≤ r)
    linarith
  rw [hW, show dep35 K dep (.inr (β, true)) = K.real15 from rfl]
  calc |(z (G.InrD.submatId β):ℝ)| * Real.exp (K.real15+K.real15)
      ≤ Real.exp (r*K.level2)*Real.exp (K.J/(K.Q:ℝ)^12) *
          Real.exp (K.real15+K.real15) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.real22+r*K.level2) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.powLeLog.2.2.2.1]
/-- 用sm11推出ExpBdH -/
theorem relativeGtInl (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m) :
    (∀ l, τ l*K.J ≤ (m*dep29 K τ l:ℕ)*Real.log (q:ℕ) ∧
        (m*dep29 K τ l:ℕ)*Real.log (q:ℕ) ≤ 2*K.J) ∧
      ∃ mv:(ι → ℤ) → sgEquiv, mv 0 = 1 ∧
        ∀ z, Exp31 K q (fun l => m*dep29 K τ l) z →
          ExpBdH (sm91 (mv z) R.Z) (sm211 (dep52 K dep τ z) R.Z) K.π ∧
            ExpBdH (sm91 (mv z) R.fldE) (G.rkE dep z R.fldE) K.π := by
  refine ⟨hg.mulLeLog17 h hs, ?_⟩
  have hsep:InjTop (fun β:InrD dep => matDep6 K dep τ (β, false))
      fun β => (.inr (β, true):DepCarrierCarrier K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (injDep hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (injDep hs e)).2⟩
  have hex: ∀ z, ∃ g:sgEquiv, Exp31 K q (fun l => m*dep29 K τ l) z →
      ExpBdH (sm91 g R.Z) (sm211 (dep52 K dep τ z) R.Z) K.π := fun z => by
    by_cases hz:Exp31 K q (fun l => m*dep29 K τ l) z
    · obtain ⟨g, hg'⟩ := h.exSgTopBot (fun β => z (G.InrD.submatId β)) hsep hs.hCardBd10
        R.hElimGt (hg.expDep h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.arithmeticOrder.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key:ExpBdH (sm91 (if z = 0 then 1 else (hex z).choose) R.Z)
      (sm211 (dep52 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e:sm211 (dep52 K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [sm211, dep52, topBot5]
      rw [e, show sm91 1 R.Z = R.Z from rfl]
      simp [ExpBdH, ResGeo.eventProb, h.arithmeticOrder.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e:G.rkE dep z R.fldE =
      fun α ω => sm211 (dep52 K dep τ z) R.Z (matDep6 K dep τ α) ω := by
    funext α ω
    have e := congrFun (depEqRk hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.rkE, DepDep.fldE, sm211] using e.symm
  rw [e]
  exact sm11 _ _ _ key fun α v => v (matDep6 K dep τ α)
end Val4
end ExpBd.PrLevels
end
end

/- P.M19756 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
namespace Val4
variable {R:DepDep K dep τ} {q:Nat.Primes} {m:ℕ}
/-- 推出Q^19≤2^(19*(Nat.log 2 Q+1)) -/
private theorem powLeLog30 (Q:ℕ):Q^19 ≤ 2^(19*(Nat.log 2 Q+1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19
/-- 用Q^50控制积 -/
private theorem logLePow69 {Q:ℕ} (hQ:16 ≤ Q) :
    2^(2*(19*(Nat.log 2 Q+1)))*2 ≤ Q^50 := by
  have h₁:2^(Nat.log 2 Q+1) ≤ 2*Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂:2^39 ≤ Q^12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2^(2*(19*(Nat.log 2 Q+1)))*2 = (2^(Nat.log 2 Q+1))^38*2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2*Q)^38*2 := by gcongr
    _ = 2^39*Q^38 := by ring
    _ ≤ Q^12*Q^38 := by gcongr
    _ = Q^50 := by ring
set_option maxRecDepth 4096 in
/-- 构造LevelLog所需见证 -/
theorem fld11 (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m) :
    LevelLog K q (R.iffLinIndepSubm q m) R.fldE := by
  intro y e hy he hLevelFrame
  set Λ := R.iffLinIndepSubm q m
  obtain ⟨g, hoff, hdist⟩ := hg.locNonneg h hs
  obtain ⟨-, -, -, -, finish7, -, -, leMod2, -⟩ := DependsRenaming.lawMass smMes
      maxCard SADifferentiable.leRflPrimes
  have hsym:DependsRenaming.SmRes K.level R.I (g • y) e ((K.Q:ℝ)^10*K.μ+1) := by
    simpa using leMod2 K.level R.I R.fldE g⁻¹ y e _ _ 1 hLevelFrame
      (levelFld h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm:radius (g • y).negShift = radius y.negShift := LevelLevel.levelEq2 g hy.1
  have hY:0 ≤ radius y.negShift := valNN _
  have hQ:16 ≤ K.Q := le_trans (by norm_num) h.hLe_4
  have hk₁ := powLeLog30 K.Q
  have hk₂ := logLePow69 hQ
  have hk₃:2*(19*(Nat.log 2 K.Q+1)) ≤ 38*K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19*(Nat.log 2 K.Q+1) = k at hk₁ hk₂ hk₃
  have hAlgNeHinj:(K.Q:ℝ)^19 ≤ 2^k := by exact_mod_cast hk₁
  have hTotalDeg:(2:ℝ)^(2*k)*2 ≤ (K.Q:ℝ)^50 := by exact_mod_cast hk₂
  have hMul467:((2*k:ℕ):ℝ) ≤ 38*K.Q := by exact_mod_cast hk₃
  have hNNRealEqBy: √2^(2*k) = 2^k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have isLt6:2^(2*k)*(K.Q^10*K.ρ) ≤ K.level.dimCond :=
    calc 2^(2*k)*(K.Q^10*K.ρ) ≤ K.Q^50*(K.Q^10*K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q^60*K.ρ := by ring
      _ ≤ K.level.dimCond := h.low.1
  have hD := h.valPos12
  have hρ:(1:ℝ) ≤ K.ρ := by exact_mod_cast h.matZEqPow
  have hX:(1:ℝ) ≤ (K.Q:ℝ)^10*K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.powBd51 10) hρ
  have hc:2*K.level.rootAck*(K.level.dimCond:ℝ)^2 ≤ (K.Q:ℝ)^10*K.ρ *
      K.D₀ :=
    calc _ ≤ K.J/(K.Q:ℝ)^60 := h.powLeAdd
      _ ≤ K.J := div_le_self h.valPos3.le (h.powBd51 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q:ℝ)^10*K.ρ*K.D₀ := le_mul_of_one_le_left hD.le hX
  have hMaxBd2:(2:ℝ)^(2*k)*((K.Q:ℝ)^10*K.ρ*K.D₀ +
      2*K.level.rootAck*(K.level.dimCond:ℝ)^2) ≤ K.level.ackCondition :=
    calc _ ≤ (2:ℝ)^(2*k)*(2*((K.Q:ℝ)^10*K.ρ*K.D₀)) := by gcongr; linarith
      _ = (2:ℝ)^(2*k)*2*((K.Q:ℝ)^10*K.ρ*K.D₀) := by ring
      _ ≤ (K.Q:ℝ)^50*((K.Q:ℝ)^10*K.ρ*K.D₀) := by gcongr
      _ = (K.Q:ℝ)^60*K.ρ*K.D₀ := by ring
      _ ≤ K.level.ackCondition := h.low.2.1
  have hcard:(K.Q:ℝ)^10*K.μ+1+2*((2*k:ℕ):ℝ)*K.level.rootAck2 <
      K.level.idealNeZero.card := by
    apply h.xLtLevel
    have e₁ := h.powBd37 (i := 1) (j := 10) (by norm_num)
    have e₂ := h.powBd37 (i := 10) (j := 60) (by norm_num)
    have e₃:2*((2*k:ℕ):ℝ)*K.level.rootAck2 ≤ 2*(38*K.Q)*K.μ := by
      gcongr
      exacts [h.lamBinEnt2.1, h.lamBinEnt2.2.1]
    rw [pow_one] at e₁
    nlinarith [h.powBd51 10, h.oneBd22, h.starPos]
  have ha:0 ≤ (K.Q:ℝ)^8*K.levelLam*K.J := by
    have := h.levelLamPos; have := h.valPos3; positivity
  have ha':0 ≤ K.logRk3 60*K.J := mul_nonneg (h.logRkPos 60).le h.valPos3.le
  have main := finish7 K.level R.I _ _ _ _ (hg.val5 h hs) ha ha'
    (div_nonneg h.valPos3.le (h.powBd3 60).le) h.lamBinEnt2.1 (2*k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 isLt6 hMaxBd2 hsym he hcard
  rw [hNNRealEqBy, hnorm] at main
  have hvol:(A.pl q).intE Λ = 0 := ((A.pl q).intgIdL ((m:ℝ≥0) • R.y₀) 0).2.1
  have hInt2:(A.pl q).intE (g • Λ) = 0 := (A.intE3 q g _).1.trans hvol
  have hinv:PrimesStep.log34 d q (g • Λ) (g • y) = PrimesStep.log34 d q Λ y :=
    (PrimesStep.degAct A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((PrimesStep.hnPolyLog A d q _ _ hInt2 hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have homMove:Real.log (q:ℕ)*(radius y.negShift*dist (g • Λ) Λ) ≤
      2*K.logRk3 11*K.J*radius y.negShift :=
    calc _ ≤ Real.log (q:ℕ)*(radius y.negShift*(m*(2*(K.Q:ℝ)^2*K.levelLam))) := by
          gcongr
      _ = (m*Real.log (q:ℕ))*(2*(K.Q:ℝ)^2*K.levelLam)*radius y.negShift := by ring
      _ ≤ K.level2*(2*(K.Q:ℝ)^2*K.levelLam)*radius y.negShift := by
          have := h.levelLamPos
          gcongr
          linarith [hg.hi, h.powLeLog.1]
      _ = 2*K.logRk3 11*K.J*radius y.negShift := by
          have h₁ := K.logRk2 0
          rw [zero_add, K.logEqLam2] at h₁
          rw [← h.logRkE (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2*(K.Q:ℝ)^2*radius y.negShift)*h₁
  have hJA := h.valPos3
  have hE: ∀ {i j:ℕ}, i ≤ j → K.logRk3 j*K.J ≤ K.logRk3 i*K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.logRkBd2 hij) hJA.le
  have hEImpl: ∀ {i j:ℕ}, i < j → 100*(K.logRk3 j*K.J) ≤ K.logRk3 i*K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.logRkBd hij) hJA.le
  have c₀:(K.Q:ℝ)^8*K.levelLam*K.J/2^k ≤ K.logRk3 11*K.J :=
    calc _ ≤ (K.Q:ℝ)^8*K.levelLam*K.J/(K.Q:ℝ)^19 :=
          div_le_div_of_nonneg_left ha (h.powBd3 19) hAlgNeHinj
      _ = K.logRk3 11*K.J := by
          have := h.starPos.ne'
          rw [K.logEqLam]
          field_simp
  have c₁:((K.Q:ℝ)^8*K.levelLam*K.J/2^k+2*(K.logRk3 60*K.J) +
      2*K.logRk3 11*K.J)*radius y.negShift ≤ K.logRk3 10*K.J*radius y.negShift := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), hEImpl (i := 10) (j := 11) (by norm_num),
      mul_pos (h.logRkPos 11) hJA]
  have hB:4*((2*k:ℕ):ℝ)*((K.Q:ℝ)^8*K.levelLam*K.J +
      2*(K.logRk3 60*K.J)) ≤ (K.Q:ℝ)^11*K.levelLam*K.J := by
    have hP:0 < K.levelLam*K.J := mul_pos h.levelLamPos hJA
    have b₁:K.logRk3 60*K.J ≤ (K.Q:ℝ)^8*K.levelLam*K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.logEqLam2] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.powBd51 8))).trans_eq (by ring)
    have b₂ := h.powBd37 (i := 9) (j := 10) (by norm_num)
    have b₃ := h.powBd37 (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152*K.Q)*(3*((K.Q:ℝ)^8*K.levelLam*K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456*(K.Q:ℝ)^9*(K.levelLam*K.J) := by ring
      _ ≤ (K.Q:ℝ)^11*(K.levelLam*K.J) := by
          gcongr
          linarith [h.powBd3 9]
      _ = (K.Q:ℝ)^11*K.levelLam*K.J := by ring
  have c₂:4*((2*k:ℕ):ℝ)*((K.Q:ℝ)^8*K.levelLam*K.J +
      2*(K.logRk3 60*K.J))*K.level.dim2 ≤ K.logRk3 49*K.J :=
    calc _ ≤ 4*((2*k:ℕ):ℝ)*((K.Q:ℝ)^8*K.levelLam*K.J +
          2*(K.logRk3 60*K.J))*(1/(K.Q:ℝ)^60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q:ℝ)^11*K.levelLam*K.J*(1/(K.Q:ℝ)^60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.logRk3 49*K.J := by
          have := h.starPos.ne'
          rw [K.logEqLam]
          field_simp
  have c₃:K.logRk3 49*K.J+K.J/(K.Q:ℝ)^60 ≤ K.logRk3 40*K.J := by
    have f:K.J/(K.Q:ℝ)^60 ≤ K.logRk3 60*K.J := by
      rw [K.logEqLam, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left hJA.le h.oneLeLevelLam
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      hEImpl (i := 40) (j := 41) (by norm_num), mul_pos (h.logRkPos 41) hJA]
  linarith [mul_le_mul_of_nonneg_right hB he]
end Val4
end ExpBd.PrLevels
end
end

/- P.M11911 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 层级中半径不超过一 -/
private theorem oneBd281 (A:AGG) (q:Nat.Primes) (T:A.M.Sub Unit) :
    radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  refine (L2F.rBd2 hm (L2F.ofLatEl T)).trans ((sq_le_one_iff₀ (valNN _)).1 ?_)
  exact (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
/-- 用degLog控制差 -/
private theorem degLogBd {A:AGG} (d:ArakDeg A) {q:Nat.Primes} {p:A.X q}
    (hp:(A.pl q).intE p = 0) {T T':A.M.Sub Unit} (hdegAux:d.deg T' = d.deg T) :
    PrimesStep.degLog d q p T-Real.log (q:ℕ)*(√(RLat.rkDist T T')*dist p L2Pt.o) ≤
        PrimesStep.degLog d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((PrimesStep.sumBd.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [PrimesStep.degLog, hdegAux]
  linarith
/-- 清分母时用积控制对数 -/
private theorem logLeMul7 {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n}
    (h:K.AddLevel) {q:Nat.Primes} {δ r:ℝ} (hδ:δ ≤ 1/(K.Q:ℝ)^30) (hr0:0 ≤ r)
    (hr:Real.log (q:ℕ)*r ≤ (K.Q:ℝ)^8*K.levelLam*K.J) :
    Real.log (q:ℕ)*(√δ*r) ≤ K.logRk3 7*K.J := by
  have hs: √δ ≤ 1/(K.Q:ℝ)^15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have diffExp:0 ≤ Real.log (q:ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.powBd3 7).ne'
  calc Real.log (q:ℕ)*(√δ*r) = √δ*(Real.log (q:ℕ)*r) := by ring
    _ ≤ 1/(K.Q:ℝ)^15*((K.Q:ℝ)^8*K.levelLam*K.J) :=
        mul_le_mul hs hr (mul_nonneg diffExp hr0) (by positivity)
    _ = K.logRk3 7*K.J := by
        rw [K.logEqLam, show (K.Q:ℝ)^15 = (K.Q:ℝ)^8*(K.Q :     ℝ)^7 by ring]
        field_simp
/-- 用商控制RLat.rkDist -/
private theorem powBd1890 {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type}
    [Fintype ι] [DecidableEq ι] {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
    {a:DepPrimesDep K dep τ} (h:K.AddLevel) (hs:DepCardDep K dep τ) {T T':A.M.Sub Unit}
    {U:primesSm A n (mat2 dep)} (hT:a.HasFderiv T U (1/(K.Q:ℝ)^32) 3)
    (hT':a.HasFderiv T' U (1/(K.Q:ℝ)^32) 3):RLat.rkDist T T' ≤ 1/(K.Q:ℝ)^30 := by
  have hc:3+3 ≤ K.Q^9 := by
    have := h.powBd56 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have relIdx2:1/(K.Q:ℝ)^60 ≤ 1/(K.Q:ℝ)^32 :=
    one_div_le_one_div_of_le (h.powBd3 32) (h.powBd81 (by norm_num))
  have hPowBd74 := h.powBd113 zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos:0 ≤ 1/(K.Q:ℝ)^32 := by positivity
  linarith [hT.powBd464 h hs hT' hc]
namespace DepPrimesDep.IterateClass
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} {a:DepPrimesDep K dep τ}
  (V:a.IterateClass)
/-- 清分母时用积控制a.degLog -/
theorem degLeRk (h:K.AddLevel) (hs:DepCardDep K dep τ) (z:ι → ℤ)
    (x:sm6 (G.DepTight dep (ι → ℤ))) (hz:a.NatAbsMin z) (hx:x.ForAllA a.Dep24)
    (hw:saMvP2 x ≤ K.Q):a.degLog z (x.eval V.sub29) ≤ K.logRk3 2*K.J := by
  obtain ⟨injectiveWord, hdegAux, hLevelFrame⟩ := V.evalLeLevel h hs x hx hw
  set T := x.eval V.sub29
  set g := a.move z
  set y:A.M.F := ((1:ℕ):ℝ≥0) • L2F.ofLatEl T
  have hy:K.ArHyperbolic9 y := (LevelLevel.valPosPrGe h 1 injectiveWord hdegAux h.matZEqPow
    ((LevelLevel.evalIffZeroMul h).mono h zero_le_one)).1
  have hsh:DependsRenaming.NatDeg2 K.level a.frame (g⁻¹ • y) (1/(K.Q:ℝ)^15) (10*K.π)
      ((K.Q:ℝ)^10*K.μ) := by
    refine locRk K.level a.hElimGt.1 (a.im2 z hz) ?_
    refine DependsRenaming.sm9 maxCard K.level a.frame y _ _ _ _ _ _ (hLevelFrame 1)
      (by norm_num) (by linarith [h.arithmeticOrder.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.powBd81 (by norm_num)) h.valNonneg10
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) hsh
  have hΛ:(A.pl a.q).intE (g • a.Λ) = 0 := (A.intE3 a.q g a.Λ).1.trans a.intE
  have hSpanGtWithLp := (PrimesStep.sumBd.evalE25 A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.toGsGeo.actFil g (g⁻¹ • y) = y from smul_inv_smul g y,
    (PrimesStep.sumBd.succBoxMem A d a.q _ hΛ).1] at hSpanGtWithLp
  have hn:radius (g⁻¹ • y).negShift ≤ 1 := by
    rw [LevelLevel.levelEq2 g⁻¹ hy.1, L2F.eqNeSimpEq, val3]
    simpa using oneBd281 A a.q T
  have hJA := h.valPos3
  have e₁:K.logRk3 10*K.J*radius (g⁻¹ • y).negShift ≤ K.logRk3 10*K.J :=
    mul_le_of_le_one_right (mul_pos (h.logRkPos 10) hJA).le hn
  have e₂:(K.Q:ℝ)^11*K.levelLam*K.J*(1/(K.Q:ℝ)^15) = K.logRk3 4*K.J := by
    have := (h.powBd3 4).ne'
    rw [K.logEqLam, show (K.Q:ℝ)^15 = (K.Q:ℝ)^11*(K.Q:ℝ)^4 by ring]
    field_simp
  have e₃:K.logRk3 10+K.logRk3 4+K.logRk3 40 ≤ K.logRk3 2 := by
    linarith [h.logRkBd2 (i := 4) (j := 10) (by norm_num),
      h.logRkBd2 (i := 4) (j := 40) (by norm_num),
      h.logRkBd (i := 2) (j := 4) (by norm_num), h.logRkPos 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJA.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at hSpanGtWithLp
  change PrimesStep.degLog d a.q (g • a.Λ) T ≤ _
  linarith
/-- 用a.degLog控制相反数 -/
theorem logRkLeLog (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (z:ι → ℤ) (x:G.DepTight dep (ι → ℤ)) (hz:a.NatAbsMin z) (hx:a.Dep24 x)
    (hcaseA:x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ Exp19 K a.q a.natural13 x.y)) :
    -(K.logRk3 2*K.J) ≤ a.degLog z (V.sub29 x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have depH7: -(K.logRk3 4*K.J) ≤ PrimesStep.degLog d a.q a.Λ T₀ := V.hLe_43 _ _ _
      hW.1
  have hadm0:a.NatAbsMin 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have honeA: ∀ T, PrimesStep.sub99 A (a.move 0) T = T := fun T => by
    rw [a.evalIff2]
    exact A.act.one Unit T
  have htrAux := V.repStep h hs
  have hT0Aux := htrAux (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.im2 0 hadm0)
  simp only [honeA] at hT0Aux
  have hinv: ∀ g:sgEquiv, PrimesStep.degLog d a.q (g • a.Λ) (PrimesStep.sub99 A g T₀) =
      PrimesStep.degLog d a.q a.Λ T₀ :=
    fun g => (PrimesStep.sumBd.evalE25 A d a.q g a.Λ).2.1 T₀ hT0Aux.1.1
  have hdegAux: ∀ g:sgEquiv, d.deg (PrimesStep.sub99 A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ hT0Aux.1.1
  have hJA := h.valPos3
  have hsum:K.logRk3 4+K.logRk3 7+K.logRk3 10 ≤ K.logRk3 2 := by
    linarith [h.logRkBd2 (i := 4) (j := 7) (by norm_num),
      h.logRkBd2 (i := 4) (j := 10) (by norm_num),
      h.logRkBd (i := 2) (j := 4) (by norm_num), h.logRkPos 4]
  have hMulLeNonnegRight33 := mul_le_mul_of_nonneg_right hsum hJA.le
  have h7 := mul_pos (h.logRkPos 7) hJA
  have h10Aux := mul_pos (h.logRkPos 10) hJA
  change -(K.logRk3 2*K.J) ≤ PrimesStep.degLog d a.q (a.move z • a.Λ)
      (PrimesStep.sub99 A (a.move x.y) T₀)
  rcases hcaseA with hy | ⟨hy, hst⟩ | ⟨hz0Aux, hsmAux⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, honeA]
    have hd := powBd1890 h hs ((htrAux (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.im2 z hz)).2 hst) (hT0Aux.2 hst)
    have hc := degLogBd d ((A.intE3 a.q (a.move z) a.Λ).1.trans a.intE)
      (hdegAux (a.move z)).symm
    rw [hinv] at hc
    have hdist:dist (a.move z • a.Λ) L2Pt.o = dist a.Λ L2Pt.o := by
      calc dist (a.move z • a.Λ) L2Pt.o
          = dist (a.move z • a.Λ) (a.move z • (L2Pt.o:A.X a.q)) := by
            rw [(A.intE3 a.q (a.move z) L2Pt.o).2]
        _ = dist a.Λ L2Pt.o := dist_smul _ _ _
    have hm := logLeMul7 h hd (r := dist (a.move z • a.Λ) L2Pt.o) dist_nonneg
      (by rw [hdist]; exact a.evalBd)
    linarith
  · rw [hz0Aux, a.evalIff2, one_smul]
    obtain ⟨g, hSmall_11, hoff⟩ := a.small x.y hsmAux
    have hd := powBd1890 h hs (htrAux g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (htrAux (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.im2 x.y hxa)).1
    have hc := degLogBd d a.intE ((hdegAux (a.move x.y)).trans (hdegAux g).symm)
    have hm := logLeMul7 h hd (r := dist a.Λ L2Pt.o) dist_nonneg a.evalBd
    have homMove := (abs_le.1 ((PrimesStep.sumBd.lipschitz A d a.q a.Λ (g • a.Λ) a.intE
      ((A.intE3 a.q g a.Λ).1.trans a.intE)).1 (PrimesStep.sub99 A g T₀))).1
    rw [hinv, dist_comm] at homMove
    linarith
end DepPrimesDep.IterateClass
end ExpBd.PrLevels
end
end

/- P.M70656 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
namespace DepPrimesDep
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} (a:DepPrimesDep K dep τ)
/-- 用d.D y控制乘N的积 -/
theorem infBd7 (h:K.AddLevel) (hs:DepCardDep K dep τ) (N:ℕ)
    (s t:InrD dep → ℝ≥0) (y:A.M.F) (hN:0 < N) (hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy:K.LevelH a.frame ((N:ℝ≥0) • G.wt dep s t) y (N*K.logRk3 50) 10 (K.Q^10)) :
    N*(K.logHtRk2 a.infPlace3 (G.wt dep s t)-3*K.logRk3 9*K.levelLam*K.J) ≤
      d.D y := by
  have hSphereMem := a.mvP4 N s t y hN hst hy
  have hLevelFrame:DependsRenaming.NatDeg2 K.level a.frame y (N*K.logRk3 50) (10*K.π)
      ((K.Q:ℝ)^10*K.μ) := by
    simpa using hy.levelA h
  have htop := a.top y _ (hy.1.monoLeRight h le_rfl)
    (mul_nonneg N.cast_nonneg (h.logRkPos 50).le) hLevelFrame
  unfold PrimesStep.log34 at htop
  have hfam := (LevelLevel.level3 (Z' := a.frame) h 1 a.hElimGt (fun α => (a.size α).2)
    (cardBd13 h hs).2.2).2.1
  have hc:K.Q^10+K.Q^10 ≤ K.Q^59 := by
    have := h.powBd56 (show 10 < 59 by norm_num)
    omega
  have sqrtLog_7 := (abs_le.1 (hy.distLevel h hfam hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (depLeLam h hs N s t hst).1
  have hN1:(1:ℝ) ≤ N := by exact_mod_cast hN
  have hJA := h.valPos3
  have hlam := h.oneLeLevelLam
  have hP:0 ≤ (N:ℝ)*K.J*K.levelLam := by positivity
  have intermediateFieldIndepConditionMap:K.Q*K.logRk3 10 = K.logRk3 9 := h.logRk4 9
  have hFrame_63 := h.logRkE (a := 11) (i := 39) (j := 50) rfl
  have hZeroLe3:K.logRk3 50 ≤ K.levelLam := h.logRkBd2 (Nat.zero_le 50) |>.trans_eq
    K.logEqLam2
  have valPosOneNeZero := h.logRkBd (show 9 < 10 by norm_num)
  have hMulBd4 := h.logRkBd (show 9 < 39 by norm_num)
  have hMulBd3 := h.logRkBd (show 9 < 40 by norm_num)
  have hLowerE := h.logRkPos 10
  have hValPos3 := h.logRkPos 40
  have a1:K.logRk3 10*K.J*radius y.negShift ≤
      9/10*K.logRk3 9*(N*K.J*K.levelLam) +
        K.logRk3 10*(N*K.J*K.levelLam) :=
    calc K.logRk3 10*K.J*radius y.negShift
        ≤ K.logRk3 10*K.J*(N*(9/10*K.Q*K.levelLam)+N*K.levelLam) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left hZeroLe3 (N.cast_nonneg (α := ℝ))]
      _ = 9/10*(K.Q*K.logRk3 10)*(N*K.J*K.levelLam) +
          K.logRk3 10*(N*K.J*K.levelLam) := by ring
      _ = _ := by rw [intermediateFieldIndepConditionMap]
  have a2:(K.Q:ℝ)^11*K.levelLam*K.J*(N*K.logRk3 50) =
      K.logRk3 39*(N*K.J*K.levelLam) := by
    rw [← hFrame_63]; ring
  have a3:K.logRk3 40*K.J ≤ K.logRk3 40*(N*K.J*K.levelLam) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 hlam]) hValPos3.le
  nlinarith [mul_le_mul_of_nonneg_right valPosOneNeZero hP, mul_le_mul_of_nonneg_right hMulBd4 hP,
    mul_le_mul_of_nonneg_right hMulBd3 hP, mul_nonneg (h.logRkPos 9).le hP]
set_option maxRecDepth 4096 in
/-- 选取l控制b -/
theorem bLeRk (h:K.AddLevel) (_hs:DepCardDep K dep τ)
    (w:mat2 dep × Fin n → ℝ≥0) (x:A.M.F) (b:ℝ)
    (hx:K.LevelH a.frame w x (K.logRk3 60) 100 1) (hn:radius x.negShift ≤ K.Q*K.levelLam)
    (hD:PrimesStep.log34 d a.q a.Λ x ≤ 2*K.logRk3 9*K.levelLam*K.J) :
    ∃ l:ℤ, b ≤ l ∧ l ≤ b+2*K.logRk3 4 ∧
      -(K.logRk3 4*K.J) ≤ PrimesStep.degLog d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, primesH5, hComp⟩ :=
    DependsRenaming.lawMass smMes maxCard SADifferentiable.leRflPrimes
  obtain ⟨hLe, hL2, hAbsPos, hLinCombination3⟩ := h.logRkBd3
  set L:ℕ := ⌈K.logRk3 4⌉₊
  obtain ⟨hfin, hlab, hDx⟩ := hx.1
  obtain ⟨hrf, hrlAux, hRange4, hrn, -, c, hc1, hc2Aux, hCutEqMin⟩ :=
    PrimesStep.sumBd.stepDeg A d a.q a.Λ x (1*K.ρ) L ⌊b⌋ a.intE hfin hlab hAbsPos
  set r := AMAlg.sumSm2 ((⌊b⌋ : ℤ):ℝ) (L:ℝ≥0) x
  have hr:K.SuppMonomial6 2 r :=
    ⟨hrf, hrlAux.mono (by omega), by push_cast at hDx ⊢; linarith [h.valPos12]⟩
  have hLevelFrame:DependsRenaming.NatDeg2 K.level a.frame r (K.logRk3 60) (10*K.π)
      ((K.Q:ℝ)^10*K.μ) := by
    refine primesH5 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (AMAlg.maxMin8 _ _) (AMAlg.lipschitzMaxMin _ _) (hx.levelA h)) le_rfl ?_ ?_
    · push_cast; linarith [h.arithmeticOrder.1]
    · push_cast; nlinarith [h.valNonneg10, h.powBd51 10]
  have htop := a.top r _ (hr.monoLeRight h
    (le_trans (by norm_num) (h.hLe_4.trans (Nat.le_self_pow (by norm_num) _))))
    (h.logRkPos 60).le hLevelFrame
  have hJA := h.valPos3
  have hlam := h.oneLeLevelLam
  have hP:0 ≤ K.levelLam*K.J := by positivity
  have intermediateFieldIndepConditionMap:K.Q*K.logRk3 10 = K.logRk3 9 := h.logRk4 9
  have hPowEqPow3 := h.logRkE (a := 11) (i := 49) (j := 60) rfl
  have e8:K.logRk3 4*K.logRk3 4 = K.logRk3 8*K.levelLam :=
    K.logRkId3 4 4
  have t1:K.logRk3 10*K.J*radius r.negShift ≤ K.logRk3 9*(K.levelLam*K.J) :=
    calc K.logRk3 10*K.J*radius r.negShift ≤ K.logRk3 10*K.J*(K.Q*K.levelLam) := by
          gcongr
          · exact mul_nonneg (h.logRkPos 10).le hJA.le
          · exact hrn.trans hn
      _ = K.logRk3 9*(K.levelLam*K.J) := by rw [← intermediateFieldIndepConditionMap]; ring
  have t2:(K.Q:ℝ)^11*K.levelLam*K.J*K.logRk3 60 =
      K.logRk3 49*(K.levelLam*K.J) := by
    rw [← hPowEqPow3]; ring
  have t3A:K.logRk3 40*K.J ≤ K.logRk3 40*(K.levelLam*K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left hlam (mul_nonneg (h.logRkPos 40).le hJA.le)]
  have univPiFinset := mul_le_mul_of_nonneg_right (h.logRkBd (show 9 < 49 by norm_num)) hP
  have ltOfLeOfNeSubAddCancel := mul_le_mul_of_nonneg_right (h.logRkBd (show 9 < 40 by norm_num)) hP
  have powBd10 := mul_le_mul_of_nonneg_right (h.logRkBd (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have:(⌊b⌋ : ℝ)+1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have:(c:ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast hc2Aux
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have hL0Aux:(0:ℝ) < L := by exact_mod_cast hAbsPos
    have h1:(L:ℝ)*PrimesStep.degLog d a.q a.Λ (x.step c) ≤ -(K.logRk3 8*(K.levelLam
        * K.J)) :=
      calc (L:ℝ)*PrimesStep.degLog d a.q a.Λ (x.step c) ≤ L * -(K.logRk3 4*K.J) :=
          by gcongr
        _ ≤ K.logRk3 4 * -(K.logRk3 4*K.J) :=
          mul_le_mul_of_nonpos_right hLe (by nlinarith [h.logRkPos 4])
        _ = -(K.logRk3 4*K.logRk3 4*K.J) := by ring
        _ = _ := by rw [e8]; ring
    unfold PrimesStep.log34 at htop hD hCutEqMin
    linarith [mul_pos (h.logRkPos 9) (mul_pos h.levelLamPos hJA)]
set_option maxRecDepth 4096 in
/-- 选取y满足A.IsFinGenerated -/
private theorem idealBd2 (h:K.BaseMap) (hs:DepCardDep K dep τ) (s t:InrD dep → ℝ≥0) :
    ∃ y:A.M.F, A.IsFinGenerated y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SuppMonomial5 y ∧
      K.LevelH a.frame (G.wt dep s t) y (K.logRk3 60) 100 1 ∧
      d.D y ≤ K.logHtRk2 a.infPlace3 (G.wt dep s t)+K.logRk3 60*K.levelLam*K.J ∧
      radius y.negShift ≤ K.Q*K.levelLam ∧
      PrimesStep.log34 d a.q a.Λ y ≤ 2*K.logRk3 9*K.levelLam*K.J) := by
  have hK := h.level4
  by_cases hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (LevelLevel.evalIffZeroMul hK).1, fun h' => absurd h' hst⟩
  have hw := depLeLam hK hs 1 s t hst
  have hENNRealGt: ∑ x, (G.wt (n := n) dep s t x:ℝ) ≤ (K.Q:ℝ)^28 := by
    have := hK.powBd37 (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.starPos]
  have hcard := (cardBd13 hK hs).2.2
  obtain ⟨y, hFilterGt, hy, hD⟩ := h.level7 a.frame a.infPlace3 (G.wt dep s t)
    (fun α => ⟨(a.size α).1, smMes.2.1 a.frame a.infPlace3 0 a.hElimGt α⟩) hcard hENNRealGt
  have hfam := (LevelLevel.level3 (Z' := a.frame) hK 1 a.hElimGt (fun α => (a.size α).2)
    hcard).2.1
  have hc:1+1 ≤ K.Q^59 := by
    have := hK.powBd56 (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have sqrtLog_7 := (abs_le.1 (hy.distLevel hK hfam hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd:SADifferentiable.extIffA K.level (G.wt dep s t) 0 ≤ 9/10*K.Q*K.levelLam :=
      by simpa using hw.1
  have hy':K.LevelH a.frame (((1:ℕ):ℝ≥0) • G.wt dep s t) y ((1:ℕ)*K.logRk3 50) 10
      (K.Q^10) := by
    simpa using hy.mono hK (hK.logRkBd2 (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.oneLePow3 10)
  have hSphereMem := a.mvP4 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at hSphereMem
  have hZeroLe:K.logRk3 60 ≤ K.levelLam :=
    (hK.logRkBd2 (Nat.zero_le 60)).trans_eq K.logEqLam2
  have hLogRkEqBy5:K.logRk3 60*K.levelLam*K.J ≤ K.logRk3 9*K.levelLam*K.J := by
    gcongr
    · exact hK.valPos3.le
    · exact hK.levelLamPos.le
    · exact hK.logRkBd2 (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨hFilterGt, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.starPosBdLe, hK.levelLamPos]
  · unfold PrimesStep.log34
    linarith
/-- 反证证a.IterateClass非空 -/
theorem idealLevel (h:K.BaseMap) (hs:DepCardDep K dep τ):Nonempty a.IterateClass := by
  choose x hxf hxr using a.idealBd2 h hs
  have hl: ∀ s t (b:ℝ), ∃ l:ℤ, b*K.level5 ≤ l ∧
      l ≤ b*K.level5+2*K.logRk3 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.logRk3 4*K.J) ≤ PrimesStep.degLog d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.bLeRk h.level4 hs _ _ (b*K.level5) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b*K.level5⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b*K.level5),
        h.level4.oneLeLogRk (show 4 ≤ 60 by norm_num)]
  choose level level21 level22 depH7 using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨level21 s t b, level22 s t b⟩, depH7⟩⟩
end DepPrimesDep
end ExpBd.PrLevels
end
end

/- P.M98575 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
/-- 分情形得S≤(c•x).step 0 -/
private theorem sLeStep4 {L:Type*} [CRL L] (c:ℝ≥0) (x:L2F L) {S:L}
    (h:S ≤ x.step 0):S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [RMA.valEqZero3, L2F.stepEqBot]
  · rwa [L2F.stepBd hc, zero_div]
/-- 化简得S≤(APF.RMA.box x y).step 0 -/
private theorem sLeStep3 {L:Type*} [CRL L] (x y:L2F L) {S:L}
    (hx:S ≤ x.step 0) (hy:S ≤ y.step 0):S ≤ (APF.RMA.box x y).step 0 := by
  simpa using (le_inf hx hy).trans (L2F.stepBd6 x y 0 0)
/-- 用外延性证有限和不超过一 -/
private theorem sumLeOne2 (n c:ℕ) :
    ∑ j:Fin n, (if (j:ℕ) = c then (1:ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h:(Finset.univ.filter fun j:Fin n => (j:ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type}
/-- 把联合wt分解为两项和 -/
private theorem depInsert [DecidableEq ι] {dep:ι → ℕ} (r:InrD dep → ℝ≥0) (c:InrD dep)
    (s:Finset (InrD dep)) (hc:c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, optionLeft2⟩, j⟩
  by_cases hβ:β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp
/-- 选取y控制S -/
private theorem sLeStep8 [DecidableEq ι] {K:LevelLevel d n}
    {dep:ι → ℕ} [Fintype (InrD dep)] (h:K.AddLevel) (Z:mat2 dep → sm63) (x:InrD dep →
        A.M.F)
    (r:InrD dep → ℕ) (N:ℕ) {e:ℝ} (he:0 ≤ e)
    (hx: ∀ b, K.LevelH Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr: ∀ b, r b ≤ N) (s:Finset (InrD dep)) (hc:s.card*(N+2) ≤ K.Q^60) :
    ∃ y:A.M.F, K.LevelH Z (G.wt dep 0 fun b => if b ∈ s then (r b:ℝ≥0) else 0) y
        (s.card*(N*e+1)) 100 (s.card*(N+2)) ∧
      ∀ S:A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [L2F.stepEqBot]⟩
    have hw:(G.wt (n := n) dep 0 fun _ => (0:ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using LevelLevel.levelH h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁:K.LevelH Z ((r c:ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c:ℝ≥0) • x c)
        (N*e) 100 (N+1) :=
      ((hx c).valLeSz h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle:N+1+s.card*(N+2) ≤ K.Q^60 := by nlinarith
    refine ⟨(APF.RMA.box ((r c:ℝ≥0) • x c) y), ?_, fun S hS' => ?_⟩
    · rw [depInsert (fun b => (r b:ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.succBoxMem h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact sLeStep3 _ _ (sLeStep4 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))
/-- 分类证绝对值和不超过一 -/
private theorem depLeOne {dep:ι → ℕ} (N:ℕ) (t:InrD dep → ℝ≥0)
    (α:mat2 dep) :
    ∑ j:Fin n, |((((N:ℝ≥0) • G.wt dep 0 t) (α, j):ℝ≥0):ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N:ℝ)*t b⌋₊ : ℕ):ℝ≥0)) (α, j):ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sumLeOne2 n (G.InrD.matDep α.1))
  obtain ⟨β, optionLeft2⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity:(0:ℝ) ≤ N*t β)
    have h₂ := Nat.lt_floor_add_one ((N:ℝ)*t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp
namespace DepPrimesDep.IterateClass
variable [Fintype ι] [DecidableEq ι] {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
  {a:DepPrimesDep K dep τ} (V:a.IterateClass)
set_option maxRecDepth 4096 in
/-- 选取x控制距离 -/
theorem sLeStep6 (h:K.AddLevel) (hs:DepCardDep K dep τ) (t:InrD dep → ℝ≥0)
    (ht: ∀ β, t β ≤ 1) :
    ∃ x':A.M.F, dist (V.rep 0 t) x' ≤ K.logRk3 10 ∧
      ∀ S:A.M.Sub Unit, (∀ β, S ≤ V.sub29 ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.hLe_4
  have hMatBd9:Fintype.card (mat2 dep) ≤ K.Q^15 := (cardBd13 h hs).2.2
  have hCardEqBy_41:Fintype.card (InrD dep) ≤ K.Q^15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at hMatBd9
    omega
  set N:ℕ := K.Q^20 with hN
  have hN1:1 ≤ N := h.oneLePow3 20
  have hNpos:(0:ℝ) < N := by exact_mod_cast hN1
  have hc:(Fintype.card (InrD dep)+1)*(N+2) ≤ K.Q^59 := by
    have exp148 := h.powBd56 (i := 15) (j := 16) (by norm_num)
    have h21 := h.powBd56 (i := 20) (j := 21) (by norm_num)
    have dep131 := h.oneLePow3 15
    calc _ ≤ K.Q^16*K.Q^21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q^37 := by rw [← pow_add]
      _ ≤ K.Q^59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqLeTrans_18:(Finset.univ:Finset (InrD dep)).card*(N+2) ≤ K.Q^60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r:InrD dep → ℕ := fun b => ⌊(N:ℝ)*t b⌋₊
  have hr: ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
  have hx: ∀ b, K.LevelH a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.logRk3 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, hstepA⟩ := sLeStep8 h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.logRkPos 60).le hx hr Finset.univ hPowEqLeTrans_18
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N:ℝ≥0)⁻¹ • y, ?_, fun S hS => sLeStep4 _ _ (hstepA S fun b _ => ?_)⟩
  ·
    have isInt183 := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.valLeSz h N
    have evalEqZero_3 :=
      (LevelLevel.level3 (Z' := a.frame) h 1 a.hElimGt (fun α => (a.size α).2) hMatBd9).2.1
    have hd := (abs_sub_le_iff.1 (isInt183.distLevel h evalEqZero_3 hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.logRk3 10
    have hlam:K.levelLam = (K.Q:ℝ)^10*u := by
      rw [h.logRkE (a := 10) (i := 0) rfl, LevelLevel.logEqLam2]
    have hsum: ∑ α:mat2 dep, (∑ j:Fin n, |((((N:ℝ≥0) • G.wt dep 0 t) (α, j):ℝ≥0):ℝ) -
        (G.wt dep 0 (fun b => (r b:ℝ≥0)) (α, j):ℝ)|)^2 ≤ (K.Q:ℝ)^15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (depLeOne N t α)).trans ?_
      simpa using (show (Fintype.card (mat2 dep):ℝ) ≤ (K.Q:ℝ)^15 by exact_mod_cast hMatBd9)
    have hgd:SADifferentiable.extIffA K.level ((N:ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b:ℝ≥0)) ≤
        (K.Q:ℝ)^18*u := by
      refine (abs_le_of_sq_le_sq' ((SADifferentiable.leRflPrimes.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.powBd3 18) (h.logRkPos 10)).le).2
      refine (mul_le_mul h.levelLeLam hsum (by positivity) (by positivity)).trans ?_
      rw [hlam]
      nlinarith [h.powBd3 36, sq_nonneg u]
    have hOrderBd:(N:ℝ)*K.logRk3 60 = K.logRk3 40 := by
      rw [hN, Nat.cast_pow]
      exact h.logRkE rfl
    have memComplSingletonIff_5:(K.Q:ℝ)^15*K.logRk3 40 = K.logRk3 25 := h.logRkE rfl
    have hcard:(Fintype.card (InrD dep):ℝ) ≤ (K.Q:ℝ)^15 := by exact_mod_cast hCardEqBy_41
    have hLogRk:K.logRk3 40 ≤ u := h.logRkBd2 (by norm_num)
    have hLogRk5:K.logRk3 25 ≤ u := h.logRkBd2 (by norm_num)
    have hu1:1 ≤ u := h.oneLeLogRk (by norm_num)
    have memComplSingletonIff_4 := mul_le_mul_of_nonneg_right
      (h.powBd37 (i := 18) (j := 20) (by norm_num)) (by linarith:0 ≤ u)
    have dep131 := mul_le_mul_of_nonneg_right
      (h.powBd37 (i := 15) (j := 20) (by norm_num)) (by linarith:0 ≤ u)
    have hPowEqBy_17:(K.Q:ℝ)^15 ≤ (K.Q:ℝ)^15*u :=
      le_mul_of_one_le_right (h.powBd3 15).le hu1
    have hPowEqOneLePow_46:u ≤ (K.Q:ℝ)^15*u := le_mul_of_one_le_left (by linarith) (h.powBd51 15)
    have hcardA := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.logRkPos 40]:(0:ℝ) ≤ K.logRk3 40+1)
    have idealAbsNorm_17:(N:ℝ) = (K.Q:ℝ)^20 := by rw [hN, Nat.cast_pow]
    have hdist:dist ((N:ℝ≥0) • V.rep 0 t) y ≤ (K.Q:ℝ)^20*u := by
      rw [hOrderBd] at hd
      linarith
    have hx0:V.rep 0 t = (N:ℝ≥0)⁻¹ • ((N:ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNpos, idealAbsNorm_17]
    exact hdist
  ·
    have hvalAux:V.sub29 ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.evalIff2]
      exact A.act.one Unit _
    have hl:(0:ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.hLevelBd 0 (Pi.single b 1) 0).1
    exact (hvalAux ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)
end DepPrimesDep.IterateClass
end ExpBd.PrLevels
end
end

/- P.M79862 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
/-- 改写得√(2*c)≤m*(2*a+b) -/
private theorem mulLePow29 {a b m c:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) (hm:1 ≤ m)
    (hc:2*c ≤ 2*m*a^2+m^2*b^2): √(2*c) ≤ m*(2*a+b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]
namespace Val4
variable {R:DepDep K dep τ} {q:Nat.Primes} {m:ℕ}
/-- 构造LevelDepH所需见证 -/
theorem fld15 (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m)
    (ω:ι → ℝ≥0) (hω: ∀ l, ω l = τ l ∨ ω l = 0) (hc:R.ScalarLevel q ω) :
    LevelDepH K q (R.iffLinIndepSubm q m) R.fldE ω (R.dep68 q m ω) := by
  intro x hx
  have evalEqZero_3 := (LevelLevel.level3 h (Z' := R.fldE) 1 R.depFilter (fun α => (depBd10 h _).2)
    (cardBd13 h hs).2.2).2.1
  have hOneDistinct_2: ∀ β:InrD dep, (0:ℝ≥0) ≤ 1 ∧ ω (G.InrD.submatId β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.InrD.submatId β) with e | e <;> simp [e, hs.hOneBd13]⟩
  have hPowEqBy_395:1+(K.Q^13+1)*K.Q^10 ≤ K.Q^59 := by
    have := h.powBd56 (show 23 < 59 by norm_num)
    have := h.oneLePow3 10
    have:K.Q^10 ≤ K.Q^23 := Nat.pow_le_pow_right (by linarith [h.hLe_4]) (by norm_num)
    have:(K.Q^13+1)*K.Q^10 = K.Q^23+K.Q^10 := by ring
    linarith
  have valPosOneNeZero:K.Q^10+K.Q^10 ≤ K.Q^59 := by
    have := h.powBd56 (show 10 < 59 by norm_num)
    omega
  have hSingle5 := ((R.depMatrix ω).distLevel h evalEqZero_3 (hx.valLeSz h (K.Q^13)) (by norm_num) le_rfl hPowEqBy_395).1
  have hxx := (hx.distLevel h evalEqZero_3 hx le_rfl le_rfl valPosOneNeZero).2.2.1
  have hCutEqMin := levelLeLam3 h hs ω hω
  have hwt := (depLeLam h hs 1 0 _ hOneDistinct_2).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have hJA := h.valPos3
  have hlam := h.oneLeLevelLam
  have hL := h.valPos36
  have hQl {i:ℕ} (hi:0 < i):100*K.levelLam ≤ (K.Q:ℝ)^i*K.levelLam := by
    have := h.powBd37 hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have erA (i:ℕ):K.logRk3 i ≤ K.levelLam :=
    (h.logRkBd2 (Nat.zero_le i)).trans_eq K.logEqLam2
  have hZeroLe4:((K.Q^13:ℕ):ℝ)*K.logRk3 50 = K.logRk3 37 := by
    rw [Nat.cast_pow]; exact h.logRkE rfl
  have e11:K.level2*((K.Q:ℝ)^2*K.levelLam) = K.logRk3 11*K.J := by
    simp only [LevelLevel.level2, LevelLevel.logEqLam]; field_simp
  have subNeZero:100*K.logRk3 11 ≤ K.logRk3 10 := h.logRkBd (by norm_num)
  have hValPos := h.logRkPos 11
  have ha:radius x.negShift ≤ K.Q*K.levelLam := by
    linarith [(abs_le.1 hxx).2, erA 50, pow_one (K.Q:ℝ) ▸ hQl one_pos]
  have hδ:dist (R.Θ ω).negShift (((K.Q^13:ℕ):ℝ≥0) • x.negShift) ≤ (K.Q:ℝ)^2*K.levelLam := by
    rw [← L2F.eqNeSimpEq]
    refine (L2F.distBd2 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 hSingle5).2, erA 60, erA 37, hQl two_pos]
  have ht:radius (R.Θ ω).negShift ≤ (K.Q:ℝ)^13*radius x.negShift+(K.Q:ℝ)^2*K.levelLam := by
    have h₁:radius (R.Θ ω).negShift ≤ dist (R.Θ ω).negShift (((K.Q^13:ℕ):ℝ≥0) • x.negShift) +
        radius (((K.Q^13:ℕ):ℝ≥0) • x.negShift) := dist_triangle _ _ _
    rw [RMA.val3, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have diffExp:0 < Real.log (q:ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1:(1:ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0:0 ≤ (m:ℝ)*Real.log (q:ℕ) := by positivity
  have hIntgE:(m:ℝ)*Real.log (q:ℕ) ≤ K.level2 :=
    hg.hi.trans (sub_le_self _ h.powLeLog.1)
  have fldRange3:(K.Q:ℝ)^13*K.level2 = K.J := h.pow81
  have hLam_3:K.logRk3 11*K.J ≤ K.logRk3 10*K.J :=
    mul_le_mul_of_nonneg_right (by linarith) hJA.le
  constructor
  ·
    have hd:dist (R.dep68 q m ω) (R.iffLinIndepSubm q m) ≤ m*radius (R.Θ ω).negShift := by
      unfold DepDep.dep68 DepDep.iffLinIndepSubm
      rw [RMA.boxE]
      refine ((A.pl q).intgIdL _ _).1.trans_eq ?_
      rw [← NegRev.addNegRevEq2, dist_comm, RMA.dist4, L2F.eqNeSimpEq, RMA.val3,
        NNReal.coe_natCast]
    calc Real.log (q:ℕ)*dist (R.dep68 q m ω) (R.iffLinIndepSubm q m)
        ≤ m*Real.log (q:ℕ)*radius (R.Θ ω).negShift := by
          rw [mul_comm (m:ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd diffExp.le
      _ ≤ K.level2*((K.Q:ℝ)^13*radius x.negShift+(K.Q:ℝ)^2*K.levelLam) :=
          mul_le_mul hIntgE ht (valNN _) hL.le
      _ = K.J*radius x.negShift+K.logRk3 11*K.J := by rw [mul_add, e11, ← fldRange3]; ring
      _ ≤ K.J*(radius x.negShift+K.logRk3 10) := by linarith
  ·
    intro v
    have hvAux := valNN v.negShift
    unfold DepDep.dep68 DepDep.iffLinIndepSubm
    rw [RMA.boxE]
    have g1 := PrimesStep.sumBd.mvPEqLam A q ((m:ℝ≥0) • R.y₀) ((m:ℝ≥0) • R.Θ ω) v
    rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at g1
    have g2 := PrimesStep.sumBd.matMonomial A d q R.y₀ (R.Θ ω) (1*K.ρ) (K.Q^24) (m:ℝ≥0)
        R.inlDep.1.1
      (R.depMatrix ω).1.1 R.inlDep.1.2.1 (R.depMatrix ω).1.2.1 (h.oneLePow3 24)
    push_cast at g2
    have hcol:A.scalarIm q (((K.Q^24:ℕ):ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1/(K.Q:ℝ)^30)^2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd:2*PrimesStep.matMonomial q ((m:ℝ≥0) • R.Θ ω) ((m:ℝ≥0) • R.y₀) ≤
        2*m*(1/(K.Q:ℝ)^30)^2+m^2*(radius (R.Θ ω).negShift/(K.Q:ℝ)^12)^2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m:ℝ)*radius (R.Θ ω).negShift^2/(2*(K.Q:ℝ)^24))) (Nat.cast_nonneg (α := ℝ) m)
      have e:2*((m:ℝ)*((1/(K.Q:ℝ)^30)^2 +
          m*radius (R.Θ ω).negShift^2/(2*(K.Q:ℝ)^24))) =
          2*m*(1/(K.Q:ℝ)^30)^2+m^2*(radius (R.Θ ω).negShift/(K.Q:ℝ)^12)^2 := by
        field_simp
      linarith
    have hFrame4 := valNN (R.Θ ω).negShift
    have hsq := mulLePow29 (by positivity) (by positivity) hm1 hcd
    have hb:2*(1/(K.Q:ℝ)^30)+radius (R.Θ ω).negShift/(K.Q:ℝ)^12 ≤
        3*((K.Q:ℝ)^2*K.levelLam) := by
      have hPowBd74:1/(K.Q:ℝ)^30 ≤ 1 := (div_le_one (h.powBd3 30)).2 (h.powBd51 30)
      have h12:radius (R.Θ ω).negShift/(K.Q:ℝ)^12 ≤ 2*((K.Q:ℝ)^2*K.levelLam) := by
        rw [div_le_iff₀ (h.powBd3 12)]
        have := mul_le_mul_of_nonneg_left ha (h.powBd3 13).le
        have := mul_le_mul_of_nonneg_right (h.powBd81 (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.levelLam by linarith)
        linarith
      linarith [hQl two_pos]
    have hPow9 :
        Real.log (q:ℕ)*(radius v.negShift * √(2*PrimesStep.matMonomial q ((m:ℝ≥0) • R.Θ ω) ((m:ℝ≥0)
            • R.y₀))) ≤
          3*(radius v.negShift*(K.logRk3 11*K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg diffExp.le hvAux)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hIntgE hb (by positivity) hL.le) hvAux
      rw [← e11]
      linarith
    have hip := RMA.matLeDist v.negShift (((K.Q^13:ℕ):ℝ≥0) • x.negShift) (R.Θ ω).negShift
    rw [RMA.matE2, NNReal.coe_natCast, dist_comm] at hip
    have hMulLeNonnegLeft49 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul hIntgE (mul_le_mul_of_nonneg_left hδ hvAux) (mul_nonneg hvAux dist_nonneg)
      hL.le).trans_eq (show _ = radius v.negShift*(K.logRk3 11*K.J) by rw [← e11]; ring)
    have hN: |(m:ℝ)*Real.log (q:ℕ)*(K.Q:ℝ)^13-K.J| ≤ K.J/(K.Q:ℝ)^47 := by
      have e:(K.Q:ℝ)^13*(K.J/(K.Q:ℝ)^60) = K.J/(K.Q:ℝ)^47 :=
        h.pow64 _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.powBd3 13).le
      have h₂ := mul_le_mul_of_nonneg_left hIntgE (h.powBd3 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε:K.J/(K.Q:ℝ)^47*(K.Q*K.levelLam) ≤ K.logRk3 11*K.J := by
      calc _ = K.logRk3 46*K.J := by rw [LevelLevel.logEqLam]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.logRkBd2 (by norm_num)) hJA.le
    have hMat19: -(radius v.negShift*(K.logRk3 11*K.J)) ≤
        ((m:ℝ)*Real.log (q:ℕ)*(K.Q:ℝ)^13-K.J)*cPair v.negShift x.negShift := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J/(K.Q:ℝ)^47*(radius v.negShift*(K.Q*K.levelLam)) :=
            mul_le_mul hN ((RMA.matLeMul _ _).trans (mul_le_mul_of_nonneg_left ha hvAux))
              (abs_nonneg _) (by positivity)
        _ = radius v.negShift*(K.J/(K.Q:ℝ)^47*(K.Q*K.levelLam)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε hvAux
    have hMulLeNonnegLeft6 := mul_le_mul_of_nonneg_left subNeZero (mul_nonneg hvAux hJA.le)
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 diffExp.le
    have hMulNonneg12 := mul_nonneg hvAux (mul_pos hValPos hJA).le
    push_cast at hMulLeNonnegLeft49 hdist
    linarith
end Val4
end ExpBd.PrLevels
end
end
