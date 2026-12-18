import Conjectures.Goldbach.AlreadRationalRadical.TranslationMassBounds

/-! 构造素数处的分层数据，验证扩充坐标后的加法关系与迭代条件。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M14276 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
/-- LevelLevel含level及J -/
structure LevelLevel {A:AGG} (d:ArakDeg A) (n:ℕ) where
  level:PrLog d n
  J:ℝ
  Q:ℕ
  π:ℝ
  μ:ℝ
  D₀:ℝ
  D₁:ℝ
  real15:ℝ
  real22:ℝ
  ρ:ℕ
  ρ₀:ℕ
  k:ℕ
/-- 通过φ构造sm211 -/
def sm211 {σ τ:Type} (φ:(σ → ℤ) → τ → ℤ) (Z:σ → sm63):τ → sm63 :=
  fun β ω => φ (fun α => Z α ω) β
/-- 用和定义topBot5 -/
def topBot5 {B σ:Type} [Fintype B] [DecidableEq σ] (top bot:B → σ) (c:B → ℤ)
    (v:σ → ℤ):σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β*v (bot β) else 0
/-- 要求层级中top为单射 -/
def InjTop {B σ:Type} (top bot:B → σ):Prop :=
  Function.Injective top ∧ ∀ β β', top β ≠ bot β'
/-- 要求存在g满足有界条件 -/
def SgDist {A:AGG} {q:Nat.Primes} {σ:Type} [Fintype σ] (Z:σ → sm63)
    (pt:A.X q) (φ:(σ → ℤ) → σ → ℤ) (p δ:ℝ):Prop :=
  ∃ g:sgEquiv, ExpBdH (sm91 g Z) (sm211 φ Z) p ∧ dist (g • pt) pt ≤ δ
namespace LevelLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} (K:LevelLevel d n)
/-- 取levelLam为K.level.lam -/
def levelLam:ℝ := K.level.lam
/-- 用商定义logRk3 -/
def logRk3 (i:ℕ):ℝ := K.level.lam/(K.Q:ℝ)^i
/-- 取level2为K.J/(K.Q:ℝ)^13 -/
def level2:ℝ := K.J/(K.Q:ℝ)^13
/-- 取level5为√K.level.κ' -/
def level5:ℝ := √K.level.κ'
/-- 验证积满足A.IsFinGenerated -/
def SuppMonomial6 (c:ℕ) (y:A.M.F):Prop :=
  A.IsFinGenerated y ∧ BinFm.IntStep y (c*K.ρ) ∧ d.D y ≤ c*K.D₀
/-- 验证层级的BinFm.IntStep -/
def SuppMonomial5 (y:A.M.F):Prop := BinFm.IntStep y K.ρ₀ ∧ d.D y ≤ K.D₁
/-- 验证积满足A.IsFinGenerated -/
def ArHyperbolic9 (y:A.M.F):Prop :=
  A.IsFinGenerated y ∧ BinFm.IntStep y (K.Q^10*K.ρ) ∧ d.D y ≤ (K.Q:ℝ)^10*K.ρ*K.D₀
/-- 验证层级的K.SuppMonomial6 -/
def LevelH {σ:Type} [Fintype σ] [DecidableEq σ] (Z:σ → sm63) (a:σ × Fin n → ℝ≥0)
    (y:A.M.F) (e:ℝ) (i c:ℕ):Prop :=
  K.SuppMonomial6 c y ∧ SADifferentiable.ExpBd2 K.level Z a y e (i*K.π) (c*K.μ)
/-- 用求和定义logHtRk2 -/
def logHtRk2 {σ:Type} [Fintype σ] (z:σ → ℝ) (a:σ × Fin n → ℝ≥0):ℝ :=
  ∑ α, Ultralimits.eNNRealLeMetric n K.level.κ (fun j => a (α, j))*z α
/-- 要求AddLevel含hLe_4及addBd6 -/
structure AddLevel:Prop where
  hLe_4:100 ≤ K.Q
  nStrictBound:0 < n
  addBd6:n ≤ K.Q
  powBd9:(K.Q:ℝ)^60 ≤ K.J
  hPowLeLevelLam:(K.Q:ℝ)^60 ≤ K.levelLam
  toFunToLex:K.levelLam^2/3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2/5*K.levelLam^2
  hLevelNonneg:0 ≤ K.level.srScale ∧ K.level.srScale*(K.Q:ℝ)^2 ≤ K.logRk3 60
  trace:K.level.dim2 ≤ 1/(K.Q:ℝ)^60 ∧ K.level.η ≤ 1/(K.Q:ℝ)^60
  powLeAdd:2*K.level.rootAck*(K.level.dimCond:ℝ)^2 ≤ K.J/(K.Q:ℝ)^60
  low:K.Q^60*K.ρ ≤ K.level.dimCond ∧ (K.Q:ℝ)^60*K.ρ*K.D₀ ≤ K.level.ackCondition ∧
      K.J ≤ K.D₀ ∧
    K.levelLam ≤ K.ρ
  lamBinEnt2:0 ≤ K.level.rootAck2 ∧ K.level.rootAck2 ≤ K.μ ∧ (K.Q:ℝ)^20*K.D₀ ≤ K.level.η*K.μ
  logBd:(K.Q:ℝ)^60*K.μ < K.level.idealNeZero.card
  arithmeticOrder:0 < K.π ∧ (K.Q:ℝ)^60*Real.exp (-K.real15) ≤ K.π ∧
    (K.Q:ℝ)^60*Real.exp (n*K.level.real18-K.real15) ≤ K.π
  powLeLog:0 ≤ K.real15 ∧ 0 ≤ K.level.real18 ∧ K.real15+K.level.real18 ≤ K.J/(K.Q
      : ℝ)^60 ∧
    K.J/(K.Q:ℝ)^12+2*K.real15 ≤ K.real22 ∧ K.real22 ≤ 2*(K.J/(K.Q:ℝ)^12)
  sqrtBdMem:K.real15 ∈ K.level.sizes ∧
    ∀ i:ℕ, i ≤ K.Q^13+1 → K.real22+i*K.level2 ∈ K.level.sizes
  logPos: ∀ P ∈ K.level.idealNeZero, K.levelLam^3 ≤ (P:ℕ) ∧ ((P:ℕ):ℝ) ≤ 2*K.J^10
  nodes:2 ≤ K.k ∧ K.k*K.ρ₀ ≤ K.ρ ∧ K.k*K.D₁ ≤ K.D₀
/-- 要求存在y满足有界条件 -/
def LevelSizes:Prop :=
  ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (Z:σ → sm63) (z:σ → ℝ) (a:σ × Fin n → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ PosLeVec (Z α) (z α) 0) → Fintype.card σ ≤ K.Q^15 →
    ∑ x, (a x:ℝ) ≤ (K.Q:ℝ)^28 →
    ∃ y, K.SuppMonomial5 y ∧ K.LevelH Z a y (K.logRk3 60) 100 1 ∧
      d.D y ≤ K.logHtRk2 z a+K.logRk3 60*K.levelLam*K.J
/-- 要求FacCompletion含hElimGt及facBd -/
structure FacCompletion {σ:Type} [Fintype σ] [DecidableEq σ] (Z:σ → sm63) (z:σ → ℝ)
    (α γ:σ) (a:σ × Fin n → ℝ≥0) (y:A.M.F):Prop where
  hElimGt:LocMes4 Z z 0
  facBd: ∀ δ, K.real15 ≤ z δ
  card:Fintype.card σ ≤ K.Q^15
  ne:α ≠ γ
  completionE:z γ+K.real15 ≤ z α
  cardGt2:K.SuppMonomial5 y
  rep:K.LevelH Z a y (K.logRk3 60) 100 1
  lamBd6:SubMem (fun j => a (α, j)) fun j => a (γ, j)
  sum_le: ∑ x, (a x:ℝ) ≤ (K.Q:ℝ)^28
/-- 验证积满足K.FacCompletion -/
def ExpLevel:Prop :=
  ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (Z:σ → sm63) (z:σ → ℝ) (α γ:σ)
    (a:σ × Fin n → ℝ≥0) (y:A.M.F), K.FacCompletion Z z α γ a y → ∃ h:ℕ → A.M.F,
    (∀ u:ℕ, (u:ℝ) ≤ Real.exp K.J →
      K.LevelH (sm131 Z α γ 1 u) ((K.k:ℝ≥0) • a) (h u) (K.k*(2*K.logRk3 60)) 98 2)
          ∧
    K.level.PrimesCard2 K.μ fun q => ∀ m:ℕ, dist ((A.pl q).isUnitIffEval ((m:ℝ≥0) • (K.k:ℝ≥0)⁻¹ • h 0))
      ((A.pl q).isUnitIffEval ((m:ℝ≥0) • (K.k:ℝ≥0)⁻¹ • h ((q:ℕ)^m))) ≤ m*K.logRk3 60
/-- 要求存在h满足有界条件 -/
def ExpLevel2:Prop :=
  ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (Z:σ → sm63) (z:σ → ℝ) (α γ:σ)
    (a:σ × Fin n → ℝ≥0) (y:A.M.F), K.FacCompletion Z z α γ a y → ∃ h:ℕ → A.M.F,
    (∀ s:ℕ, (s:ℝ) ≤ Real.exp (3*K.J) →
      K.LevelH (sm131 Z α γ 1 (-(s:ℤ))) ((K.k:ℝ≥0) • a) (h s)
        (K.k*(2*K.logRk3 60)) 98 2) ∧
    ∀ (s u G L:ℕ) (a₀:ℤ), 0 < s → u ∣ s → 0 < L → ∃ c:ℤ, a₀ < c ∧ c ≤ a₀+L ∧
      L*AtomNonneg.logFactorization2 A u G ((h 0).step c) ((h s).step ((c:ℝ)-G*K.k)) ≤
        K.k*d.D y-d.D (h 0)+K.J
/-- 要求BaseMap含level4及level7 -/
structure BaseMap:Prop where
  level4:K.AddLevel
  level7:K.LevelSizes
  level9:K.ExpLevel
  level10:K.ExpLevel2
end LevelLevel
/-- 取level11为J/(Q:ℝ)^12+2*t^2 -/
def level11 (J t:ℝ) (Q:ℕ):ℝ := J/(Q:ℝ)^12+2*t^2
open Classical in
/-- 用插入集定义insertRange7 -/
def insertRange7 (J t:ℝ) (Q:ℕ):Finset ℝ :=
  insert (t^2) ((Finset.range (Q^13+2)).image
    fun i:ℕ => level11 J t Q+i*(J/(Q:ℝ)^13))
/-- 由level和J构造level6 -/
def level6 {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (b:ℕ) (J t:ℝ) (Q:ℕ)
    :
    LevelLevel d n where
  level := S
  J := J
  Q := Q
  π := J^(-1/2:ℝ)
  μ := J^6
  D₀ := J^2
  D₁ := J^(5/4:ℝ)
  real15 := t^2
  real22 := level11 J t Q
  ρ := ⌊J^(1/10:ℝ)⌋₊
  ρ₀ := ⌊t^(b+16)⌋₊
  k := Q^122
/-- 要求NumLevel含num及facBd -/
structure NumLevel {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (b C:ℕ) (J t:ℝ)
    (Q:ℕ):Prop where
  num:CardSizes S b J t
  facBd:LogScale n b C S.rootAck J t
  hLe_4:100 ≤ Q
  nStrictBound:0 < n
  addBd6:n ≤ Q
  hLe_6:(Q:ℝ)^200 ≤ t
  sizes:S.sizes = insertRange7 J t Q
end ExpBd.PrLevels
end
end

/- P.M93290 -/
section
noncomputable section
namespace ExpBd.PrLevels
open APF
namespace LevelLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} (K:LevelLevel d n)
/-- 按定义，将K.logRk3化为商 -/
theorem logEqLam (i:ℕ):K.logRk3 i = K.levelLam/(K.Q:ℝ)^i := rfl
/-- 改写得K.logRk3 0=K.levelLam -/
theorem logEqLam2:K.logRk3 0 = K.levelLam := by
  rw [logEqLam, pow_zero, div_one]
/-- 由logEqLam推得logRkId3 -/
theorem logRkId3 (i j:ℕ) :
    K.logRk3 i*K.logRk3 j = K.logRk3 (i+j)*K.levelLam := by
  simp only [logEqLam, pow_add]
  ring
/-- 由logEqLam推得logRk2 -/
theorem logRk2 (i:ℕ) :
    K.level2*K.logRk3 i = K.logRk3 (i+13)*K.J := by
  simp only [logEqLam, level2, pow_add]
  ring
end LevelLevel
namespace LevelLevel.AddLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n} (h:K.AddLevel)
include h
/-- 用K.Q控制100:ℝ -/
theorem starPosBdLe:(100:ℝ) ≤ K.Q := by exact_mod_cast h.hLe_4
/-- 用K.Q控制1:ℝ -/
theorem leOnePosLe2:(1:ℝ) ≤ K.Q := by linarith [h.starPosBdLe]
/-- 用K.Q控制0:ℝ -/
theorem starPos:(0:ℝ) < K.Q := by linarith [h.starPosBdLe]
/-- 用K.Q控制n -/
theorem addPosLe2:(n:ℝ) ≤ K.Q := by exact_mod_cast h.addBd6
/-- 用(K.Q:ℝ)^i控制0:ℝ -/
theorem powBd3 (i:ℕ):(0:ℝ) < (K.Q:ℝ)^i := pow_pos h.starPos i
/-- 用(K.Q:ℝ)^i控制1:ℝ -/
theorem powBd51 (i:ℕ):(1:ℝ) ≤ (K.Q:ℝ)^i := one_le_pow₀ h.leOnePosLe2
/-- 用(K.Q:ℝ)^j控制(K.Q:ℝ)^i -/
theorem powBd81 {i j:ℕ} (hij:i ≤ j):(K.Q:ℝ)^i ≤ (K.Q:ℝ)^j :=
  pow_le_pow_right₀ h.leOnePosLe2 hij
/-- 用(K.Q:ℝ)^j控制乘100的积 -/
theorem powBd37 {i j:ℕ} (hij:i < j):100*(K.Q:ℝ)^i ≤ (K.Q:ℝ)^j :=
  calc 100*(K.Q:ℝ)^i ≤ K.Q*(K.Q:ℝ)^i :=
        mul_le_mul_of_nonneg_right h.starPosBdLe (h.powBd3 i).le
    _ = (K.Q:ℝ)^(i+1) := (pow_succ' _ _).symm
    _ ≤ (K.Q:ℝ)^j := h.powBd81 hij
/-- 转换数域得100*K.Q^i≤K.Q^j -/
theorem powBd56 {i j:ℕ} (hij:i < j):100*K.Q^i ≤ K.Q^j := by
  exact_mod_cast h.powBd37 hij
/-- 转换数域得1≤K.Q^i -/
theorem oneLePow3 (i:ℕ):1 ≤ K.Q^i := by exact_mod_cast h.powBd51 i
/-- 推出1≤K.J -/
theorem oneBd6:1 ≤ K.J := (h.powBd51 60).trans h.powBd9
/-- 层级中K.J为正 -/
theorem valPos3:0 < K.J := one_pos.trans_le h.oneBd6
/-- 推出1≤K.levelLam -/
theorem oneLeLevelLam:1 ≤ K.levelLam := (h.powBd51 60).trans h.hPowLeLevelLam
/-- 层级中K.levelLam为正 -/
theorem levelLamPos:0 < K.levelLam := one_pos.trans_le h.oneLeLevelLam
/-- 用x/(K.Q:ℝ)^i控制乘100的积 -/
theorem powBd113 {x:ℝ} (hx:0 ≤ x) {i j:ℕ} (hij:i < j) :
    100*(x/(K.Q:ℝ)^j) ≤ x/(K.Q:ℝ)^i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.powBd3 j) (h.powBd3 i), mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.powBd37 hij) hx |>.trans_eq' (by ring)
/-- 清分母，把积化为商 -/
theorem pow64 (x:ℝ) {a i j:ℕ} (e:j = i+a) :
    (K.Q:ℝ)^a*(x/(K.Q:ℝ)^j) = x/(K.Q:ℝ)^i := by
  have := (h.powBd3 a).ne'
  have := (h.powBd3 i).ne'
  rw [e, pow_add]
  field_simp
/-- 层级中K.logRk3 i为正 -/
theorem logRkPos (i:ℕ):0 < K.logRk3 i := div_pos h.levelLamPos (h.powBd3 i)
/-- 比较logRk3在j和i处 -/
theorem logRkBd2 {i j:ℕ} (hij:i ≤ j):K.logRk3 j ≤ K.logRk3 i :=
  div_le_div_of_nonneg_left h.levelLamPos.le (h.powBd3 i) (h.powBd81 hij)
/-- 推出100*K.logRk3 j≤K.logRk3 i -/
theorem logRkBd {i j:ℕ} (hij:i < j) :
    100*K.logRk3 j ≤ K.logRk3 i :=
  h.powBd113 h.levelLamPos.le hij
/-- 将积写作K.logRk3值 -/
theorem logRkE {a i j:ℕ} (e:j = i+a) :
    (K.Q:ℝ)^a*K.logRk3 j = K.logRk3 i :=
  h.pow64 _ e
/-- 推出K.Q*K.logRk3 (i+1)=K.logRk3 i -/
theorem logRk4 (i:ℕ):K.Q*K.logRk3 (i+1) = K.logRk3 i := by
  simpa using h.logRkE (a := 1) (i := i) rfl
/-- 推出1≤K.logRk3 i -/
theorem oneLeLogRk {i:ℕ} (hi:i ≤ 60):1 ≤ K.logRk3 i :=
  ((one_le_div (h.powBd3 60)).2 h.hPowLeLevelLam).trans (h.logRkBd2 hi)
/-- 层级中K.level2为正 -/
theorem valPos36:0 < K.level2 := div_pos h.valPos3 (h.powBd3 13)
/-- 将积写作K.J值 -/
theorem pow81:(K.Q:ℝ)^13*K.level2 = K.J :=
  mul_div_cancel₀ _ (h.powBd3 13).ne'
/-- 推出K.level.dim2≤1 -/
theorem levelLeOne2:K.level.dim2 ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.powBd3 60)).2 (h.powBd51 60))
/-- 推出K.level.η≤1 -/
theorem levelLeOne:K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.powBd3 60)).2 (h.powBd51 60))
/-- 层级中K.D₀为正 -/
theorem valPos12:0 < K.D₀ := h.valPos3.trans_le h.low.2.2.1
/-- 推出0≤K.μ -/
theorem valNonneg10:0 ≤ K.μ := h.lamBinEnt2.1.trans h.lamBinEnt2.2.1
/-- 用K.μ控制积 -/
theorem powBd403:(K.Q:ℝ)^20*K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.powBd3 20).le).trans h.lamBinEnt2.2.2).trans
    (mul_le_of_le_one_left h.valNonneg10 h.levelLeOne)
/-- 推出1≤K.μ -/
theorem oneBd22:1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.powBd51 20) h.oneBd6).trans h.powBd403
/-- 推出x<K.level.idealNeZero.card -/
theorem xLtLevel {x:ℝ} (hx:x ≤ (K.Q:ℝ)^60*K.μ):x < K.level.idealNeZero.card :=
  hx.trans_lt h.logBd
/-- 转换数域得1≤K.ρ -/
theorem matZEqPow:1 ≤ K.ρ := by exact_mod_cast h.oneLeLevelLam.trans h.low.2.2.2
/-- 推出K.level5^2=K.level.κ' -/
theorem levelE2:K.level5^2 = K.level.κ' :=
  Real.sq_sqrt (K.level.hValueNonneg_3.trans h.toFunToLex.2.1)
/-- 多项式估算证level5的上下界 -/
theorem levelLeLevel :
    57/100*K.levelLam ≤ K.level5 ∧ K.level5 ≤ 64/100*K.levelLam := by
  have := h.levelLamPos
  obtain ⟨h₁, h₂, h₃⟩ := h.toFunToLex
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
/-- 线性组合得0<K.level5 -/
theorem levelPos:0 < K.level5 :=
  lt_of_lt_of_le (by linarith [h.levelLamPos]) h.levelLeLevel.1
/-- 以乘2/5的积约束乘n的积 -/
theorem levelLeLam:n*K.level.κ ≤ 2/5*K.Q*K.levelLam^2 :=
  calc n*K.level.κ ≤ K.Q*(2/5*K.levelLam^2) :=
        mul_le_mul h.addPosLe2 (h.toFunToLex.2.1.trans h.toFunToLex.2.2) K.level.hValueNonneg_3 h.starPos.le
    _ = _ := by ring
/-- 验证积满足K.logRk3 -/
theorem logRkBd3 :
    K.logRk3 4 ≤ (⌈K.logRk3 4⌉₊ : ℝ) ∧ (⌈K.logRk3 4⌉₊ : ℝ) ≤ 2*K.logRk3 4 ∧
      0 < ⌈K.logRk3 4⌉₊ ∧ ⌈K.logRk3 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.logRkPos 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.logRkPos 4).le, h.oneLeLogRk (i := 4) (by norm_num)]
  · exact ((h.logRkBd2 (Nat.zero_le 4)).trans_eq K.logEqLam2).trans h.low.2.2.2
end LevelLevel.AddLevel
end ExpBd.PrLevels
end
end

/- P.M96521 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
section
variable {A:AGG} {d:ArakDeg A}
/-- 构造BinFm.IntStep所需见证 -/
private theorem ceilNonposOne (U:A.M.Sub Unit):BinFm.IntStep (L2F.ofLatEl U:A.M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by norm_num),
    L2F.stepEqBot3 U (by norm_num)⟩
  have h₀:((⌈a⌉ : ℤ):ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_nonpos
  have h₁:((⌈a⌉ : ℤ):ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2F.stepEqBot2, h₀, h₁]
/-- 将D值化为N*d.D y -/
private theorem mul918 (N:ℕ) (y:A.M.F) :
    d.D ((N:ℝ≥0) • y) = N*d.D y := by
  simpa using d.natAbsEqMul2 (N:ℝ≥0) 0 y
/-- 反证得-d.deg (y.step l)≤d.D y -/
private theorem degBd13 {y:A.M.F} {R:ℕ} (xEqZero:A.IsFinGenerated y) (hy:BinFm.IntStep y R)
    (l:ℤ): -d.deg (y.step l) ≤ d.D y := by
  have hsum := d.ioc2 (AGG.CharZeroInj.triv A) xEqZero hy
  simp only [d.trivE, d.trivEqDeg] at hsum
  have nonneg: ∀ i:ℤ, 0 ≤ -d.deg (y.step i) := fun i => neg_nonneg.2 (d.nonpos _ (xEqZero.2 _))
  rw [hsum, ← Finset.sum_neg_distrib]
  by_cases hl:l ∈ Finset.Ioc (-(R:ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hl
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt l (-(R:ℤ)) with hle | hgt
    · have mono := y.anti (show ((l:ℤ):ℝ) ≤ -(R:ℝ) by exact_mod_cast hle)
      rw [hy.2.1, top_le_iff] at mono
      rw [mono, d.degEqZero2, neg_zero]
    · have hR:(R:ℤ)+1 ≤ l := by
        by_contra hc
        exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := y.anti (show (R:ℝ)+1 ≤ ((l:ℤ):ℝ) by exact_mod_cast hR)
      rw [hy.2.2, le_bot_iff] at mono
      rw [mono, d.degEqZero, neg_zero]
/-- 用对数控制d.D -/
private theorem logBd705 {C:ℝ} (hC:d.LogLog C) {y z:A.M.F} {R:ℕ}
    (hR:1 ≤ R) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:BinFm.IntStep y R) (hz:BinFm.IntStep z R) :
    d.D (APF.RMA.box y z) ≤ d.D y+d.D z+C*R*Real.log (2*R/1) := by
  simpa only [d.trivE] using d.logBd30 (AGG.CharZeroInj.triv A) hC one_pos
    (by exact_mod_cast hR) xEqZero sr8 (suppMonomialIff.2 hy) (suppMonomialIff.2 hz)
end
namespace LevelLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n}
namespace AddLevel
variable (h:K.AddLevel)
include h
/-- 用K.D₀控制对数 -/
private theorem levelBd :
    K.level.rootAck*K.level.dimCond*Real.log (2*K.level.dimCond/1) ≤ K.D₀ := by
  have c0:0 ≤ K.level.rootAck := K.level.rkRkPos2.nonneg
  have R1A:(1:ℝ) ≤ K.level.dimCond := by exact_mod_cast K.level.hOneLeDim
  have logAbs:Real.log (2*K.level.dimCond/1) ≤ 2*K.level.dimCond := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc K.level.rootAck*K.level.dimCond*Real.log (2*K.level.dimCond/1)
      ≤ K.level.rootAck*K.level.dimCond*(2*K.level.dimCond) := by gcongr
    _ = 2*K.level.rootAck*(K.level.dimCond:ℝ)^2 := by ring
    _ ≤ K.J/(K.Q:ℝ)^60 := h.powLeAdd
    _ ≤ K.J := div_le_self h.valPos3.le (h.powBd51 60)
    _ ≤ K.D₀ := h.low.2.2.1
/-- 推出BinFm.IntStep y K.level.dimCond -/
private theorem suppLevel {y:A.M.F} {c:ℕ} (hy:BinFm.IntStep y (c*K.ρ))
    (hc:c ≤ K.Q^60):BinFm.IntStep y K.level.dimCond :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)
/-- 用积控制乘c的积 -/
private theorem mulLePow119 {c:ℝ} {i:ℕ} (hc:c ≤ (K.Q:ℝ)^i) :
    c*K.D₀ ≤ (K.Q:ℝ)^i*K.ρ*K.D₀ := by
  have real37:(1:ℝ) ≤ K.ρ := by exact_mod_cast h.matZEqPow
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.powBd3 i).le real37))
    h.valPos12.le
/-- 由单调性估计积的上界 -/
private theorem powBd1007 {i j:ℕ} (hij:i ≤ j) :
    (K.Q:ℝ)^i*K.ρ*K.D₀ ≤ (K.Q:ℝ)^j*K.ρ*K.D₀ := by
  have := h.valPos12
  gcongr
  exact h.leOnePosLe2
end AddLevel
/-- 转换数域得K.level.NumHt3 y -/
theorem SuppMonomial6.low (h:K.AddLevel) {c:ℕ} {y:A.M.F} (hy:K.SuppMonomial6 c y)
    (hc:c ≤ K.Q^60):K.level.NumHt3 y :=
  ⟨hy.1, h.suppLevel hy.2.1 hc,
    hy.2.2.trans ((h.mulLePow119 (by exact_mod_cast hc)).trans h.low.2.1)⟩
/-- 由单调性得K.ArHyperbolic9 y -/
theorem SuppMonomial6.monoLeRight (h:K.AddLevel) {c:ℕ} {y:A.M.F} (hy:K.SuppMonomial6 c y)
    (hc:c ≤ K.Q^10):K.ArHyperbolic9 y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (h.mulLePow119 (by exact_mod_cast hc))⟩
/-- 整数运算得K.level.NumHt3 y -/
theorem ArHyperbolic9.low (h:K.AddLevel) {y:A.M.F} (hy:K.ArHyperbolic9 y):K.level.NumHt3 y :=
  ⟨hy.1, h.suppLevel hy.2.1 (Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)),
    hy.2.2.trans ((h.powBd1007 (by norm_num:10 ≤ 60)).trans h.low.2.1)⟩
/-- 由单调性得K.SuppMonomial6 c' y -/
theorem SuppMonomial6.mono (h:K.AddLevel) {c c':ℕ} {y:A.M.F} (hy:K.SuppMonomial6 c y)
    (hc:c ≤ c'):K.SuppMonomial6 c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.valPos12.le)⟩
/-- g•y换成y不改变D -/
theorem levelEq3 (g:sgEquiv) {y:A.M.F} (hy:A.IsFinGenerated y):d.D (g • y) = d.D y :=
  d.actAbsEq g hy
/-- 比较radius第1个输入 -/
theorem levelEq2 (g:sgEquiv) {y:A.M.F} (_hy:A.IsFinGenerated y):radius (g • y).negShift = radius y.negShift :=
  CastSeparable.isoEqEq3 g y
/-- 推出K.SuppMonomial6 c (g•y) -/
theorem SuppMonomial6.smul (_h:K.AddLevel) (g:sgEquiv) {c:ℕ} {y:A.M.F} (hy:K.SuppMonomial6 c y) :
    K.SuppMonomial6 c (g • y) :=
  ⟨hy.1.valStrictBd g, TransIsLtOne.mapTopBot hy.2.1 g, (d.actAbsEq g hy.1).trans_le hy.2.2⟩
/-- 推出K.SuppMonomial5 (g•y) -/
theorem SuppMonomial5.smul (_h:K.AddLevel) (g:sgEquiv) {y:A.M.F} (hf:A.IsFinGenerated y) (hy:K.SuppMonomial5 y) :
    K.SuppMonomial5 (g • y) :=
  ⟨TransIsLtOne.mapTopBot hy.1 g, (d.actAbsEq g hf).trans_le hy.2⟩
/-- 推出K.ArHyperbolic9 (g•y) -/
theorem ArHyperbolic9.smul (_h:K.AddLevel) (g:sgEquiv) {y:A.M.F} (hy:K.ArHyperbolic9 y) :
    K.ArHyperbolic9 (g • y) :=
  ⟨hy.1.valStrictBd g, TransIsLtOne.mapTopBot hy.2.1 g, (d.actAbsEq g hy.1).trans_le hy.2.2⟩
/-- 构造K.SuppMonomial6所需见证 -/
theorem SuppMonomial6.succBoxMem (h:K.AddLevel) {c c':ℕ} {y y':A.M.F} (hy:K.SuppMonomial6 c y)
    (hy':K.SuppMonomial6 c' y') (hc:c+c' ≤ K.Q^60):K.SuppMonomial6 (c+c'+1) (APF.RMA.box y y') := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  obtain ⟨closeA, hI', hD'⟩ := hy'
  have hB := logBd705 K.level.rkRkPos2.box K.level.hOneLeDim xEqZero closeA
    (h.suppLevel hI ((Nat.le_add_right _ _).trans hc))
    (h.suppLevel hI' ((Nat.le_add_left _ _).trans hc))
  have lamBinEnt := h.levelBd
  have hR:c*K.ρ+c'*K.ρ ≤ (c+c'+1)*K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨xEqZero.box closeA, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith
/-- 用smul推出K.SuppMonomial6 -/
theorem SuppMonomial6.valLeSz (_h:K.AddLevel) (N:ℕ) {c:ℕ} {y:A.M.F} (hy:K.SuppMonomial6 c y) :
    K.SuppMonomial6 (N*c) ((N:ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [mul918, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)
/-- 构造K.SuppMonomial6所需见证 -/
theorem SuppMonomial5.smulMonoGe (h:K.AddLevel) {y:A.M.F} (hf:A.IsFinGenerated y)
    (hy:K.SuppMonomial5 y):K.SuppMonomial6 1 ((K.k:ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, mul918]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2
/-- 验证差满足A.StepGen -/
theorem SuppMonomial6.polyE2 (_h:K.AddLevel) {c:ℕ} {y:A.M.F} (hy:K.SuppMonomial6 c y) (l:ℤ) :
    A.StepGen (y.step l) ∧ -d.deg (y.step l) ≤ c*K.D₀ :=
  ⟨hy.1.2 l, (degBd13 hy.1 hy.2.1 l).trans hy.2.2⟩
/-- 用trans推出K.ArHyperbolic9 -/
theorem valPosPrGe (h:K.AddLevel) (N:ℕ) {T:A.M.Sub Unit} {x:A.M.F}
    (hT:A.StepGen T) (hdegAux: -d.deg T ≤ (K.Q:ℝ)^9*K.D₀) (hN:N ≤ K.ρ) (hx:K.SuppMonomial6 1 x) :
    K.ArHyperbolic9 ((N:ℝ≥0) • L2F.ofLatEl T) ∧ K.ArHyperbolic9 (APF.RMA.box x ((N:ℝ≥0) • L2F.ofLatEl T)) := by
  obtain ⟨fx, hIdealDistinct, hDx⟩ := hx
  have D0Aux := h.valPos12
  have real37:(1:ℝ) ≤ K.ρ := by exact_mod_cast h.matZEqPow
  have prA:A.IsFinGenerated ((N:ℝ≥0) • L2F.ofLatEl T) := (AGG.IsFinGenerated.adjTop hT).smul _
  have hSuppMonomial:BinFm.IntStep ((N:ℝ≥0) • L2F.ofLatEl T:A.M.F) (N*1) := (ceilNonposOne T).smul N
  have hValEqOne:d.D ((N:ℝ≥0) • L2F.ofLatEl T) ≤ (K.Q:ℝ)^9*K.ρ*K.D₀ := by
    have hN':(N:ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.powBd3 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [mul918, d.degE]
    calc (N:ℝ) * -d.deg T ≤ K.ρ*((K.Q:ℝ)^9*K.D₀) := by gcongr
      _ = (K.Q:ℝ)^9*K.ρ*K.D₀ := by ring
  have hAevalNeZero_4:2 ≤ K.Q^10 :=
    le_trans (by norm_num) (h.powBd56 (i := 0) (j := 10) (by norm_num))
  have hPowEqLeMulOfPosLeft_2:K.ρ ≤ K.Q^10*K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨prA, hSuppMonomial.mono (by rw [mul_one]; exact hN.trans hPowEqLeMulOfPosLeft_2),
    hValEqOne.trans (h.powBd1007 (by norm_num))⟩, ?_⟩
  have hLeTrans117:K.ρ ≤ K.level.dimCond :=
    (Nat.le_mul_of_pos_left _ (h.oneLePow3 60)).trans h.low.1
  have hB := logBd705 K.level.rkRkPos2.box K.level.hOneLeDim fx prA
    (hIdealDistinct.mono (by rw [one_mul]; exact hLeTrans117)) (hSuppMonomial.mono (by rw [mul_one]; exact hN.trans hLeTrans117))
  have two:2*K.ρ ≤ K.Q^10*K.ρ := Nat.mul_le_mul_right _ hAevalNeZero_4
  refine ⟨fx.box prA, (hIdealDistinct.box hSuppMonomial).mono (by omega), ?_⟩
  have lamBinEnt := h.levelBd
  have colIdentityMemValuationSubring:K.D₀ ≤ (K.Q:ℝ)^9*K.ρ*K.D₀ :=
    le_mul_of_one_le_left D0Aux.le (one_le_mul_of_one_le_of_one_le (h.powBd51 9) real37)
  have hPowEqBy_90:100*((K.Q:ℝ)^9*K.ρ*K.D₀) ≤ (K.Q:ℝ)^10*K.ρ*K.D₀ := by
    have e := h.powBd37 (i := 9) (j := 10) (by norm_num)
    calc 100*((K.Q:ℝ)^9*K.ρ*K.D₀) = 100*(K.Q:ℝ)^9*K.ρ*K.D₀ := by ring
      _ ≤ (K.Q:ℝ)^10*K.ρ*K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at hDx
  linarith
/-- 改写得K.SuppMonomial6 0 0 -/
theorem evalIffZeroMul (_h:K.AddLevel):K.SuppMonomial6 0 0 :=
  ⟨AGG.IsFinGenerated.aevalIff, by rw [zero_mul]; exact BinFm.IntStep.aevalIff,
    by rw [d.depEqOne, Nat.cast_zero, zero_mul]⟩
end LevelLevel
end ExpBd.PrLevels
end
end

/- P.M20073 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
namespace NumLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {S:PrLog d n} {b C:ℕ} {J t:ℝ} {Q:ℕ}
/-- 核对(J^(1/20:ℝ))^k与幂相等 -/
private theorem pow50 {J:ℝ} (hJA:0 ≤ J) (k:ℕ) :
    (J^(1/20:ℝ))^k = J^((k:ℝ)/20) := by
  rw [← Real.rpow_mul_natCast hJA]
  ring_nf
/-- 推出q^a≤t -/
private theorem powLeJ {q t:ℝ} {a:ℕ} (hq:1 ≤ q) (ha:a ≤ 200)
    (ht:q^200 ≤ t):q^a ≤ t :=
  (pow_le_pow_right₀ hq ha).trans ht
/-- 由单调性得c*q^a≤t -/
private theorem powLeT6 {c q t:ℝ} {a:ℕ} (hc:c ≤ q) (hq:1 ≤ q) (ha:a < 200)
    (ht:q^200 ≤ t):c*q^a ≤ t :=
  calc c*q^a ≤ q*q^a := by gcongr
    _ = q^(a+1) := (pow_succ' q a).symm
    _ ≤ t := powLeJ hq (by         omega) ht
/-- 多项式估算得2*n≤(2*q)^2 -/
private theorem mulLePow52 {n q:ℝ} (hn:n ≤ q) (hq:1 ≤ q) :
    2*n ≤ (2*q)^2 := by
  nlinarith
/-- 多项式估算得-t^2≤20*-t -/
private theorem powLeMul31 {t:ℝ} (ht:20 ≤ t): -t^2 ≤ 20 * -t := by nlinarith
/-- 推出n*(11*t)-t^2≤20*-t -/
private theorem powLeMul24 {n t:ℝ} (h:11*n+20 ≤ t) (ht:0 ≤ t) :
    n*(11*t)-t^2 ≤ 20 * -t := by
  nlinarith
/-- 多项式估算得t^2+11*t≤t^3 -/
private theorem powBd530 {t:ℝ} (ht:4000 ≤ t):t^2+11*t ≤ t^3 := by nlinarith
/-- 多项式估算得2<J^2 -/
private theorem powBd20 {J:ℝ} (h:20 ≤ J):2 < J^2 := by nlinarith
/-- 由le_ceil推得normLeEval -/
theorem normLeEval (h:NumLevel S b C J t Q) :
    4000 ≤ t ∧ t^20 ≤ (S.lam:ℝ) ∧ (S.lam:ℝ)*t^29 ≤ J^(1/10:ℝ) ∧
      t^(b+30) ≤ J^(1/10:ℝ) ∧ Real.exp (-t) ≤ J⁻¹ := by
  have hQ:(100:ℝ) ≤ Q := by exact_mod_cast h.hLe_4
  have hPowEqLeTrans_33:(4000:ℝ) ≤ t :=
    calc (4000:ℝ) ≤ 100^2 := by norm_num
      _ ≤ (Q:ℝ)^2 := by gcongr
      _ ≤ (Q:ℝ)^200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ t := h.hLe_6
  have ht1Aux:(1:ℝ) ≤ t := by linarith
  have hb:20 ≤ b := h.facBd.hBBd2
  have hlam:t^b ≤ (S.lam:ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have exp154:(S.lam:ℝ) ≤ t^(b+1) := by
    have hc:(S.lam:ℝ) < t^b+1 := by
      rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have:t^b*2 ≤ t^b*t := by gcongr; linarith
    rw [pow_succ]
    linarith [one_le_pow₀ (n := b) ht1Aux]
  have oneLeExpExp:t^(b+30) ≤ J^(1/10:ℝ) := by
    have hp:(t^(b+30))^10 ≤ J := by rw [← pow_mul, Nat.mul_comm]; exact h.facBd.hPowLeJ_3
    calc t^(b+30) = ((t^(b+30))^10)^((10:ℕ):ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J^((10:ℕ):ℝ)⁻¹ := by gcongr
      _ = J^(1/10:ℝ) := by norm_num
  have hJA:0 < J := by linarith [h.facBd.hJBound]
  refine ⟨hPowEqLeTrans_33, (pow_le_pow_right₀ ht1Aux hb).trans hlam, ?_, oneLeExpExp, ?_⟩
  · calc (S.lam:ℝ)*t^29 ≤ t^(b+1)*t^29 := by gcongr
      _ = t^(b+30) := by ring
      _ ≤ J^(1/10:ℝ) := oneLeExpExp
  · rw [Real.exp_neg]
    exact inv_anti₀ hJA ((Real.exp_log hJA).symm.le.trans (Real.exp_le_exp.2 h.facBd.logBd7))
/-- 推出(level6 S b J t Q).AddLevel -/
theorem level4 (h:NumLevel S b C J t Q):(level6 S b J t Q).AddLevel := by
  obtain ⟨hPowEqLeTrans_33, hlam, hSizes_3, hSizes_2, hexpAux⟩ := h.normLeEval
  have hBy5:(20:ℝ) ≤ J := h.facBd.hJBound
  have hJ0Aux:0 ≤ J := by linarith
  have hJ1:1 ≤ J := by linarith
  have hu:J^(1/10:ℝ) = (J^(1/20:ℝ))^2 := by
    rw [pow50 hJ0Aux]; norm_num
  have hvAux:J^(1/4:ℝ) = (J^(1/20:ℝ))^5 := by
    rw [pow50 hJ0Aux]; norm_num
  have hD:J^(5/4:ℝ) = (J^(1/20:ℝ))^25 := by
    rw [pow50 hJ0Aux]; norm_num
  have hpi:J^(-1/2:ℝ) = ((J^(1/20:ℝ))^10)⁻¹ := by
    rw [pow50 hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have hValuePos_35:J = (J^(1/20:ℝ))^20 := by rw [pow50 hJ0Aux]; norm_num
  have hw0:0 ≤ J^(1/20:ℝ) := Real.rpow_nonneg hJ0Aux _
  have isLt6:(S.dimCond:ℝ) ≤ J^(1/4:ℝ) := by
    rw [h.num.dimCond]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux _)
  rw [hu] at hSizes_2 hSizes_3
  rw [hvAux] at isLt6
  generalize J^(1/20:ℝ) = w at hu hvAux hD hpi hValuePos_35 hw0 isLt6 hSizes_2 hSizes_3
  have hq:(100:ℝ) ≤ Q := by exact_mod_cast h.hLe_4
  have hq1Aux:(1:ℝ) ≤ Q := by linarith
  have ht:(Q:ℝ)^200 ≤ t := h.hLe_6
  have ht1Aux:1 ≤ t := by linarith
  have ht0Aux:0 ≤ t := by linarith
  have hb:20 ≤ b := h.facBd.hBBd2
  have hPowEqPowLePowRight_115:t^50 ≤ w^2 := (pow_le_pow_right₀ ht1Aux (by omega)).trans hSizes_2
  have htwAux:t ≤ w := by
    have h2:t^2 ≤ w^2 := (pow_le_pow_right₀ ht1Aux (by norm_num)).trans hPowEqPowLePowRight_115
    exact (pow_le_pow_iff_left₀ ht0Aux hw0 (by norm_num)).1 h2
  have hw1:1 ≤ w := ht1Aux.trans htwAux
  have hwk: ∀ {k:ℕ}, k ≠ 0 → t ≤ w^k := fun hk => htwAux.trans (le_self_pow₀ hw1 hk)
  have hLamNonneg_2:(0:ℝ) ≤ S.lam := S.lam.2
  have hLamEqLeMulOfOneLeRight_2:(S.lam:ℝ) ≤ w^2 := (le_mul_of_one_le_right hLamNonneg_2 (one_le_pow₀ ht1Aux)).trans hSizes_3
  have real60:(Q:ℝ)^60 ≤ J := by
    rw [hValuePos_35]; exact (powLeJ hq1Aux (by norm_num) ht).trans (hwk (by norm_num))
  have hc₀:S.rootAck ≤ t^2 := h.num.rootAck
  have hη:S.η = (J^2)⁻¹ := by rw [h.num.η, inv_pow]
  have hPowEqFieldSimp_3:(J^2)⁻¹*J^6 = J^4 := by field_simp
  have idealMembershipAddBound:t^4 ≤ J := by
    rw [hValuePos_35]
    exact (pow_le_pow_left₀ ht0Aux htwAux 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
  refine
    { hLe_4 := h.hLe_4
      nStrictBound := h.nStrictBound
      addBd6 := h.addBd6
      powBd9 := real60
      hPowLeLevelLam := ((powLeJ hq1Aux (by norm_num) ht).trans
        (le_self_pow₀ ht1Aux (by norm_num))).trans hlam
      toFunToLex := ?_
      hLevelNonneg := ?_
      trace := ?_
      powLeAdd := ?_
      low := ?_
      lamBinEnt2 := ?_
      logBd := ?_
      arithmeticOrder := ?_
      powLeLog := ?_
      sqrtBdMem := ?_
      logPos := ?_
      nodes := ?_ }
  · obtain ⟨k1A, k2A, -, k4⟩ := h.num.toFunToLex
    exact ⟨k1A, k2A, k4⟩
  ·
    change 0 ≤ S.srScale ∧ S.srScale*(Q:ℝ)^2 ≤ (S.lam:ℝ)/(Q:ℝ)^60
    obtain ⟨e0, e1⟩ := h.num.srScale
    refine ⟨e0, ?_⟩
    have hn:(n:ℝ) ≤ Q := by exact_mod_cast h.addBd6
    have hs: √(2*(n:ℝ)) ≤ 2*Q :=
      Real.sqrt_le_iff.2 ⟨by positivity, mulLePow52 hn hq1Aux⟩
    have hPow137:2*(Q:ℝ)^63 ≤ t^2 :=
      (powLeT6 (by linarith) hq1Aux (by norm_num) ht).trans (le_self_pow₀ ht1Aux two_ne_zero)
    calc S.srScale*(Q:ℝ)^2 ≤ (2*Q*S.lam/t^2)*(Q:ℝ)^2 := by
          gcongr; exact e1.trans (by gcongr)
      _ ≤ (S.lam:ℝ)/(Q:ℝ)^60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2*(Q:ℝ)*S.lam*(Q:ℝ)^2*(Q:ℝ)^60 = S.lam*(2*(Q:ℝ)^63) := by
              ring
          _ ≤ S.lam*t^2 := by gcongr
  ·
    change S.dim2 ≤ 1/(Q:ℝ)^60 ∧ S.η ≤ 1/(Q:ℝ)^60
    refine ⟨?_, ?_⟩
    · unfold PrLog.dim2
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120:8*(Q:ℝ)^120 ≤ w^35 :=
        (powLeT6 (by linarith) hq1Aux (by norm_num) ht).trans (hwk (by norm_num))
      calc 8*(S.dimCond:ℝ)*S.η ≤ 8*w^5*(J^2)⁻¹ := by rw [hη]; gcongr
        _ = 8*w^5/(w^20)^2 := by rw [hValuePos_35, div_eq_mul_inv]
        _ ≤ (1/(Q:ℝ)^60)^2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8*w^5*((Q:ℝ)^60)^2 = w^5*(8*(Q:ℝ)^120) := by ring
            _ ≤ w^5*w^35 := by gcongr
            _ = 1*(w^20)^2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) (real60.trans (le_self_pow₀ hJ1 two_ne_zero))
  ·
    change 2*S.rootAck*(S.dimCond:ℝ)^2 ≤ J/(Q:ℝ)^60
    rw [le_div_iff₀ (by positivity)]
    have hPowEqOneLePow:2*(Q:ℝ)^60 ≤ t := powLeT6 (by linarith) hq1Aux (by norm_num) ht
    calc 2*S.rootAck*(S.dimCond:ℝ)^2*(Q:ℝ)^60 = S.rootAck *
        (S.dimCond:ℝ)^2*(2*(Q:ℝ)^60) := by
          ring
      _ ≤ t^2*(w^5)^2*t := by gcongr
      _ = t^3*w^10 := by ring
      _ ≤ w^10*w^10 := by
        gcongr
        exact (pow_le_pow_left₀ ht0Aux htwAux 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [hValuePos_35]; ring
  ·
    change Q^60 * ⌊J^(1/10:ℝ)⌋₊ ≤ S.dimCond ∧
      (Q:ℝ)^60*(⌊J^(1/10:ℝ)⌋₊ : ℕ)*J^2 ≤ S.ackCondition ∧ J ≤ J^2 ∧
      (S.lam:ℝ) ≤ (⌊J^(1/10:ℝ)⌋₊ : ℕ)
    rw [hu]
    refine ⟨?_, ?_, le_self_pow₀ hJ1 two_ne_zero, ?_⟩
    · rw [h.num.dimCond, hvAux]
      apply Nat.le_floor
      push_cast
      calc (Q:ℝ)^60*(⌊w^2⌋₊ : ℝ) ≤ w^3*w^2 := by
            gcongr
            · exact (powLeJ hq1Aux (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = w^5 := by ring
    · rw [h.num.ackCondition]
      calc (Q:ℝ)^60*(⌊w^2⌋₊ : ℕ)*J^2 ≤ (w^18*w^2)*J^2 := by
            gcongr
            · exact (powLeJ hq1Aux (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = J^3 := by rw [hValuePos_35]; ring
    · have hc:((⌈t^b⌉₊ : ℕ):ℝ) ≤ w^2 := h.num.lam ▸ hLamEqLeMulOfOneLeRight_2
      rw [h.num.lam]
      exact_mod_cast Nat.le_floor hc
  ·
    change 0 ≤ S.rootAck2 ∧ S.rootAck2 ≤ J^6 ∧ (Q:ℝ)^20*J^2 ≤ S.η*J^6
    have hcR:S.rootAck*(S.dimCond:ℝ)^2 ≤ J^3 :=
      calc S.rootAck*(S.dimCond:ℝ)^2 ≤ t^2*(w^5)^2 := by gcongr
        _ ≤ w^10*(w^5)^2 := by
          gcongr
          exact (pow_le_pow_left₀ ht0Aux htwAux 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
        _ = J := by rw [hValuePos_35]; ring
        _ ≤ J^3 := le_self_pow₀ hJ1 (by norm_num)
    have hBy2:S.rootAck2 = 4*(J^3+S.rootAck*(S.dimCond:ℝ)^2)/(J ^
        2)⁻¹ := by
      unfold PrLog.rootAck2; rw [h.num.ackCondition, hη]
    rw [hBy2, hη, hPowEqFieldSimp_3]
    have hPSDistinct2:0 ≤ S.rootAck := S.rkRkPos2.nonneg
    refine ⟨div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm (J^6), hPowEqFieldSimp_3]
      calc 4*(J^3+S.rootAck*(S.dimCond:ℝ)^2) ≤ 8*J^3 := by linarith
        _ ≤ J*J^3 := by gcongr; linarith
        _ = J^4 := by ring
    · calc (Q:ℝ)^20*J^2 ≤ J^2*J^2 := by
            gcongr
            exact ((pow_le_pow_right₀ hq1Aux (by norm_num)).trans real60).trans
              (le_self_pow₀ hJ1 two_ne_zero)
        _ = J^4 := by ring
  ·
    change (Q:ℝ)^60*J^6 < S.idealNeZero.card
    have hcard:J^9/2 ≤ S.idealNeZero.card := h.num.hPowLeCard
    calc (Q:ℝ)^60*J^6 ≤ J*J^6 := by gcongr
      _ = J^7 := by ring
      _ < J^9/2 := by
        have:2*J^7 < J^2*J^7 := by gcongr; exact powBd20 hBy5
        linarith [show J^2*J^7 = J^9 by ring]
      _ ≤ S.idealNeZero.card := hcard
  ·
    change 0 < J^(-1/2:ℝ) ∧ (Q:ℝ)^60*Real.exp (-t^2) ≤ J^(-1/2:ℝ) ∧
      (Q:ℝ)^60*Real.exp (n*S.real18-t^2) ≤ J^(-1/2:ℝ)
    have hExpEqBy_60:Real.exp (20 * -t) ≤ (w^20)⁻¹^20 := by
      rw [← hValuePos_35, show (20:ℝ) = ((20:ℕ):ℝ) by norm_num, Real.exp_nat_mul]
      gcongr
    have hfin:(Q:ℝ)^60*Real.exp (20 * -t) ≤ J^(-1/2:ℝ) := by
      have hPowEqBd26:(Q:ℝ)^60 ≤ w^390 :=
        (powLeJ hq1Aux (by norm_num) ht).trans (hwk (by norm_num))
      calc (Q:ℝ)^60*Real.exp (20 * -t) ≤ w^390*(w^20)⁻¹^20 := by gcongr
        _ = J^(-1/2:ℝ) := by rw [hpi]; field_simp
    refine ⟨Real.rpow_pos_of_pos (by positivity:(0:ℝ) < J) _, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      exact powLeMul31 (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      rw [h.num.real18]
      exact powLeMul24 h.facBd.hPowBd14.2.1 ht0Aux
  ·
    change 0 ≤ t^2 ∧ 0 ≤ S.real18 ∧ t^2+S.real18 ≤ J/(Q:ℝ)^60 ∧
      J/(Q:ℝ)^12+2*t^2 ≤ level11 J t Q ∧
        level11 J t Q ≤ 2*(J/(Q:ℝ)^12)
    have addBd7:t^2+11*t ≤ t^3 := powBd530 hPowEqLeTrans_33
    refine ⟨sq_nonneg t, by rw [h.num.real18]; linarith, ?_, le_rfl, ?_⟩
    · rw [h.num.real18, le_div_iff₀ (by positivity)]
      calc (t^2+11*t)*(Q:ℝ)^60 ≤ t^3*t := by
            gcongr; exact powLeJ hq1Aux (by norm_num) ht
        _ = t^4 := by ring
        _ ≤ J := idealMembershipAddBound
    · have h2t:2*t^2 ≤ J/(Q:ℝ)^12 := by
        rw [le_div_iff₀ (by positivity)]
        have h12:2*(Q:ℝ)^12 ≤ t := powLeT6 (by linarith) hq1Aux (by norm_num) ht
        calc 2*t^2*(Q:ℝ)^12 = t^2*(2*(Q:ℝ)^12) := by ring
          _ ≤ t^2*t^2 := by gcongr; exact h12.trans (le_self_pow₀ ht1Aux two_ne_zero)
          _ = t^4 := by ring
          _ ≤ J := idealMembershipAddBound
      unfold level11
      linarith
  ·
    change t^2 ∈ S.sizes ∧ ∀ i:ℕ, i ≤ Q^13+1 →
      level11 J t Q+i*(J/(Q:ℝ)^13) ∈ S.sizes
    rw [h.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P hPW
    obtain ⟨p1, p2⟩ := h.num.hPowBd41 P hPW
    refine ⟨?_, p2⟩
    change (S.lam:ℝ)^3 ≤ ((P:ℕ):ℝ)
    have hLamEqDivEqMulInv:(S.lam:ℝ) ≤ J := by
      rw [hValuePos_35]; exact hLamEqLeMulOfOneLeRight_2.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam:ℝ)^3 ≤ J^3 := by gcongr
      _ ≤ J^10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change 2 ≤ Q^122 ∧ Q^122 * ⌊t^(b+16)⌋₊ ≤ ⌊J^(1/10:ℝ)⌋₊ ∧
      ((Q^122:ℕ):ℝ)*J^(5/4:ℝ) ≤ J^2
    rw [hu]
    have hValueEqZero_38:(Q:ℝ)^122 ≤ t := powLeJ hq1Aux (by norm_num) ht
    refine ⟨(show 2 ≤ Q by have := h.hLe_4; omega).trans (Nat.le_self_pow (by norm_num) Q), ?_, ?_⟩
    · apply Nat.le_floor
      push_cast
      calc (Q:ℝ)^122*(⌊t^(b+16)⌋₊ : ℝ) ≤ t*t^(b+16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t^(b+17) := by ring
        _ ≤ t^(b+30) := pow_le_pow_right₀ ht1Aux (by omega)
        _ ≤ w^2 := hSizes_2
    · push_cast
      rw [hD, hValuePos_35]
      calc (Q:ℝ)^122*w^25 ≤ w^15*w^25 := by
            gcongr; exact hValueEqZero_38.trans (hwk (by norm_num))
        _ = (w^20)^2 := by ring
end NumLevel
end ExpBd.PrLevels
end
end

/- P.M04019 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
/-- 用J^(-1/2:ℝ)控制指数 -/
private theorem expLePow18 {J t k x:ℝ} (hJA:1 ≤ J) (ht:3 ≤ t) (hk:k ≤ t)
    (hexpAux:Real.exp (-t) ≤ J⁻¹) (hx:x ≤ -t^2):k*Real.exp x ≤ J^(-1/2:ℝ) := by
  have e0 := (Real.exp_pos (-t)).le
  have h1:Real.exp x ≤ Real.exp (-t)*Real.exp (-t)*Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2:t*Real.exp (-t) ≤ 1 := by
    calc t*Real.exp (-t) ≤ Real.exp t*Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) e0
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi:J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJA
  have hi0Aux:0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h3:J⁻¹ ≤ J^(-1/2:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)
  calc k*Real.exp x ≤ t*(Real.exp (-t)*Real.exp (-t)*Real.exp (-t)) :=
        mul_le_mul hk h1 (Real.exp_pos x).le (by linarith)
    _ = (t*Real.exp (-t))*(Real.exp (-t)*Real.exp (-t)) := by ring
    _ ≤ 1*(J⁻¹*J⁻¹) := mul_le_mul h2 (mul_le_mul hexpAux hexpAux e0 hi0Aux) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3
/-- 用J^(3/2:ℝ)控制ht -/
private theorem powBd870 {J:ℝ} (hJA:9 ≤ J) (s:ℕ) (hs:(s:ℝ) ≤ Real.exp (3*J)) :
    ht (-(s:ℤ), 1) ≤ J^(3/2:ℝ) := by
  have e:ht (-(s:ℤ), 1) = Real.log ((max s 1:ℕ):ℝ) := by simp [ht]
  have h3:Real.log ((max s 1:ℕ):ℝ) ≤ 3*J := by
    have hm:(1:ℝ) ≤ ((max s 1:ℕ):ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32:J^(3/2:ℝ) = J * √J := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq:(3:ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  rw [e, h32]
  nlinarith
/-- 用J控制对数 -/
private theorem logLeJ {J t:ℝ} {k X:ℕ} (ht:186 ≤ t) (hk1Aux:1 ≤ k) (hk:(k:ℝ) ≤ t)
    (hX:(X:ℝ) ≤ J^(1/10:ℝ)) (hPowBd74:t^30 ≤ J^(1/10:ℝ))
    (hexpAux:Real.exp (-t) ≤ J⁻¹) (hJA:1 ≤ J):186*(X:ℝ)^2*Real.log (2*k*X) ≤ J := by
  have hJ0Aux:0 < J := by linarith
  set w := J^(1/10:ℝ) with hw
  have hValuePos_35:J = w^10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux.le]
    norm_num
  have ht1Aux:1 ≤ t := by linarith
  have ht2Aux:t^2 ≤ w := (pow_le_pow_right₀ ht1Aux (by norm_num)).trans hPowBd74
  have hw1:1 ≤ w := (one_le_pow₀ ht1Aux).trans ht2Aux
  have hLog9:Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp hJ0Aux]
    rw [Real.exp_neg] at hexpAux
    exact (inv_le_inv₀ (Real.exp_pos t) hJ0Aux).1 hexpAux
  rcases Nat.eq_zero_or_pos X with rfl | hXPos
  · simpa using hJ0Aux.le
  have hk1':(1:ℝ) ≤ k := by exact_mod_cast hk1Aux
  have hX1:(1:ℝ) ≤ X := by exact_mod_cast hXPos
  have hargAux:2*(k:ℝ)*X ≤ w^10 := by
    have a2:2*(k:ℝ)*X ≤ t*t*w := mul_le_mul (by nlinarith) hX (by positivity)
      (by positivity)
    have a4A:w^2 ≤ w^10 := pow_le_pow_right₀ hw1 (by norm_num)
    nlinarith
  have diffExp:Real.log (2*k*X) ≤ t :=
    (Real.log_le_log (by positivity) (hValuePos_35 ▸ hargAux)).trans hLog9
  have hLogNonneg:0 ≤ Real.log (2*k*X) := Real.log_nonneg (by nlinarith)
  have hPowEqPowLePowLeft_27:(X:ℝ)^2 ≤ w^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  have hPow11:w^3 ≤ w^10 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 186*(X:ℝ)^2*Real.log (2*k*X) ≤ t*w^2*t :=
        mul_le_mul (mul_le_mul ht hPowEqPowLePowLeft_27 (by positivity) (by linarith)) diffExp hLogNonneg (by positivity)
    _ = t^2*w^2 := by ring
    _ ≤ w*w^2 := mul_le_mul_of_nonneg_right ht2Aux (sq_nonneg w)
    _ = w^3 := by ring
    _ ≤ J := hValuePos_35 ▸ hPow11
namespace LevelLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n}
set_option maxRecDepth 4096 in
/-- 用2*K.logRk3 60控制和 -/
private theorem logRkBd5 (h:K.AddLevel) (hlam:(K.Q:ℝ)^61 ≤ K.levelLam)
    (hk:(K.k:ℝ) = (K.Q:ℝ)^122) :
    K.logRk3 60+1+K.level.lam * √(n/K.k) ≤ 2*K.logRk3 60 := by
  have hOneLeDiv:1 ≤ K.logRk3 61 := (one_le_div (h.powBd3 61)).2 hlam
  have m := h.logRkBd (i := 60) (j := 61) (by norm_num)
  have hQ := h.powBd3 120
  have relIdx2:(0:ℝ) < 1/(10*(K.Q:ℝ)^60) :=
    div_pos one_pos (mul_pos (by norm_num) (h.powBd3 60))
  have hq:(n:ℝ)/K.k ≤ (1/(10*(K.Q:ℝ)^60))^2 := by
    rw [show (1/(10*(K.Q:ℝ)^60))^2 = 1/(100*(K.Q:ℝ)^120) by ring, hk,
      div_le_div_iff₀ (h.powBd3 122) (mul_pos (by norm_num) hQ)]
    calc (n:ℝ)*(100*(K.Q:ℝ)^120) ≤ K.Q*(K.Q*(K.Q:ℝ)^120) :=
          mul_le_mul h.addPosLe2 (mul_le_mul_of_nonneg_right h.starPosBdLe hQ.le)
            (mul_pos (by norm_num) hQ).le h.starPos.le
      _ = 1*(K.Q:ℝ)^122 := by ring
  have hs: √((n:ℝ)/K.k) ≤ 1/(10*(K.Q:ℝ)^60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq relIdx2.le)
  have hl:K.level.lam * √((n:ℝ)/K.k) ≤ K.logRk3 60/10 := by
    calc K.level.lam * √((n:ℝ)/K.k) ≤ K.level.lam*(1/(10*(K.Q:ℝ)^60)) :=
          mul_le_mul_of_nonneg_left hs h.levelLamPos.le
      _ = K.logRk3 60/10 := by simp only [logRk3]; ring
  linarith
end LevelLevel
namespace NumLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {S:PrLog d n} {b C:ℕ} {J t:ℝ} {Q:ℕ}
set_option maxRecDepth 4096 in
/-- 推出(level6 S b J t Q).ExpLevel2 -/
theorem level10 (h:NumLevel S b C J t Q) :
    (level6 S b J t Q).ExpLevel2 := by
  obtain ⟨-, -, hDsimpZMod, oneInfty2, onePtD, -⟩ := TranslationMass.dsimpMod3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, primesH5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarAr,
    -⟩ := SADifferentiable.leRflPrimes
  have hN := h.level4
  obtain ⟨hCasesm_2, hCasesm_3, -, htJ, hexpAux⟩ := h.normLeEval
  set K := level6 S b J t Q
  have hQ1Aux:(1:ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) h.hLe_4:1 ≤ Q)
  have elim170: ∀ i, i ≤ 200 → (Q:ℝ)^i ≤ t := fun i hi =>
    (pow_le_pow_right₀ hQ1Aux hi).trans h.hLe_6
  have ht1Aux:(1:ℝ) ≤ t := by linarith
  have hValueEqZero_15:(K.k:ℝ) = (Q:ℝ)^122 := by simp [K, level6]
  have zeroLeCardDistinct:(K.k:ℝ) ≤ t := hValueEqZero_15 ▸ elim170 122 (by norm_num)
  have hk2Aux:2 ≤ K.k := hN.nodes.1
  have hkAux:0 < K.k := by omega
  have hJ1:(1:ℝ) ≤ J := hN.oneBd6
  have hBy76:(9:ℝ) ≤ J := by
    have := hN.powBd9
    have := pow_le_pow_right₀ hQ1Aux (by norm_num:1 ≤ 60)
    have:(100:ℝ) ≤ Q := by exact_mod_cast h.hLe_4
    simp only [K, level6] at *
    linarith
  have hLam32:(K.Q:ℝ)^61 ≤ K.levelLam :=
    (elim170 61 (by norm_num)).trans ((le_self_pow₀ ht1Aux (by norm_num)).trans hCasesm_3)
  intro σ _ _ Z z α γ a y hinAux
  have hfin:A.IsFinGenerated y := hinAux.rep.1.1
  obtain ⟨F⟩ := hDsimpZMod Z z α γ y K.ρ₀ K.k K.k (fun v:Fin K.k => ((v:ℕ):ℤ)+1) 0 hinAux.hElimGt
    hinAux.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    hkAux hfin hinAux.cardGt2.1
  have hok: ∀ s:ℕ, F.NatAbsMin (-(s:ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.sr68 (-(s:ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hMatBd:z γ+t^2 ≤ z α := hinAux.completionE
    have hπ:(K.k:ℝ)*Real.exp (z γ-z α) ≤ K.π :=
      expLePow18 hJ1 (by linarith) zeroLeCardDistinct hexpAux (by linarith)
    have hsum: ∑ x, (a x:ℝ) ≤ t^3 :=
      hinAux.sum_le.trans ((elim170 28 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num)))
    have hρ:(K.ρ₀:ℝ) ≤ t^(b+16) := Nat.floor_le (by positivity)
    have hKBd5:(K.k:ℝ) ≤ t^9 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Aux (by norm_num))
    have hPowEqLeSelfPow_5:(K.k:ℝ) ≤ t^10 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Aux (by norm_num))
    obtain ⟨-, hD, -, hrep⟩ := TranslationMass.castNonneg F S b C J t a _ _ _ (-(s:ℤ), 1) h.num h.facBd
        h.nStrictBound
      hinAux.ne hinAux.hElimGt.1 hfin hinAux.rep.2 hsum hinAux.lamBd6
      ⟨hkAux, hKBd5⟩ hPowEqLeSelfPow_5 hρ hinAux.cardGt2.2 (hok s) (powBd870 hBy76 s hs)
    have fib := onePtD F S (-(s:ℤ), 1) hfin (hok s)
    have hFibreE := hVarAr S _ _ _ _ _ _ (K.k:ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hkAux.ne':(K.k:ℝ≥0) ≠ 0)] at hFibreE
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J^2 ≤ ((2:ℕ):ℝ)*J^2
      push_cast
      nlinarith [sq_nonneg J]
    · refine primesH5 S _ _ _ _ _ _ _ _ _ hFibreE ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left
          (LevelLevel.logRkBd5 hN hLam32 hValueEqZero_15) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1:ℕ):ℝ)*J^6+J^5 ≤ ((2:ℕ):ℝ)*J^6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num:5 ≤ 6)]
  · have starIdentitySubEqAddNeg:F.dExtIff.saMvP (0, 1) := by simpa [atTopElim] using oneInfty2 F (0, 1) (by simpa using hok 0)
    have hMap_291:F.dExtIff.saMvP (((-(s:ℤ):ℤ):ℚ), 1) := by simpa [atTopElim] using oneInfty2 F _ (hok s)
    obtain ⟨c, hc1, hc2Aux, hc3⟩ := PrimesStep.sumBd.stepH20 A d K.k F.dExtIff (-(s:ℤ)) u G
        L a₀ hk2Aux (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2        hu)) starIdentitySubEqAddNeg hMap_291 hL
    refine ⟨c, hc1, hc2Aux, ?_⟩
    have e0:F.sr68 (-((0:ℕ):ℤ), 1)        = F.dExtIff.rHBd (0, 1) :=
        by simp [TranslationMass.SmEquiv.sr68,          atTopElim]
    have mvPolynomialSubring:F.sr68 (-(s:ℤ), 1) = F.dExtIff.rHBd (((-(s:ℤ):ℤ):ℚ), 1) := by
      simp only [TranslationMass.SmEquiv.sr68,          atTopElim, Int.cast_one]
    dsimp only
    rw [e0, mvPolynomialSubring]
    refine hc3.trans ?_
    have hz: ∀ v, d.D (F.dExtIff.z v) = d.D y := fun v => by
      rw [F.hTranslationE v]
      exact d.actAbsEq (F.translation v) hfin
    have hCardLeR:F.dExtIff.sumR = K.k*K.ρ₀ := by
      simp only [BinFm.Data.sumR, F.arrIdentityIdentity, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hX:((K.k*K.ρ₀:ℕ):ℝ) ≤ J^(1/10:ℝ) :=
      (Nat.cast_le.2 hN.nodes.2.1).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have hPowBd74:t^30 ≤ J^(1/10:ℝ) := (pow_le_pow_right₀ ht1Aux (by omega)).trans htJ
    have htail := logLeJ (by linarith) hkAux zeroLeCardDistinct hX hPowBd74 hexpAux hJ1
    have hMulNonneg_4:K.J = J := rfl
    unfold PrimesStep.log69
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR,
      F.diteEqLeftConstEq, hMulNonneg_4]
    linarith
end NumLevel
end ExpBd.PrLevels
end
end

/- P.M44105 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
/-- 清分母得2+√(12*R+8)≤lam/P -/
private theorem addLeLam3 {t lam P R:ℝ} {b:ℕ} (hb:20 ≤ b) (hP:1 ≤ P)
    (ht:8*P ≤ t) (hlam:t^b ≤ lam) (hR:R ≤ t^(b+16)) :
    2 + √(12*R+8) ≤ lam/P := by
  have ht1Aux:1 ≤ t := by linarith
  have hP0:0 < P := by linarith
  have htbAux:0 ≤ t^b := by positivity
  have exp148:1 ≤ t^(b+16) := one_le_pow₀ ht1Aux
  have hsq:t^(b+16)*t^4 ≤ t^b*t^b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ ht1Aux (by omega)
  have h2:(8*P)^2 ≤ t^2 := pow_le_pow_left₀ (by positivity) ht 2
  have h4:80*P^2 ≤ t^4 := by
    nlinarith [mul_le_mul h2 h2 (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hP:1 ≤ P^2) (sq_nonneg P)]
  have hbig:(12*R+8)*(2*P)^2 ≤ lam^2 := by
    have h5:t^b*t^b ≤ lam*lam := mul_le_mul hlam hlam htbAux (htbAux.trans hlam)
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity:(0:ℝ) ≤ t^(b+16))]
  have hs: √(12*R+8) ≤ lam/(2*P) :=
    Real.sqrt_le_iff.2 ⟨by have := htbAux.trans hlam; positivity,
      by rw [div_pow, le_div_iff₀ (by positivity)]; exact hbig⟩
  have hl:2 ≤ lam/(2*P) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [le_self_pow₀ ht1Aux (by omega:b ≠ 0)]
  have e:lam/P = lam/(2*P)+lam/(2*P) := by field_simp; ring
  linarith
/-- 清分母得1+lam*√(n/k)≤lam/P -/
private theorem lamBd36 {lam P n k:ℝ} (hP:0 < P) (hk:0 < k)
    (hnk:n*(4*P^2) ≤ k) (hlam:2*P ≤ lam):1+lam * √(n/k) ≤ lam/P := by
  have hs: √(n/k) ≤ 1/(2*P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h1:lam * √(n/k) ≤ lam/(2*P) :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans_eq (mul_one_div _ _)
  have h2:1 ≤ lam/(2*P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e:lam/P = lam/(2*P)+lam/(2*P) := by field_simp; ring
  linarith
/-- 用m*e控制和 -/
private theorem powLeMul23 {m X k R τ e:ℝ} (hm:1 ≤ m) (hk:1 ≤ k) (hX:X/k ≤ R)
    (hR:0 ≤ R) (hτ:τ ≤ 1) (he:2 + √(12*R+8) ≤ e) :
    2*m + √(m^2*(8*(X/k)+4)+4*m*(R+1)*τ/k) ≤ m*e := by
  have hm0:0 ≤ m := by linarith
  have h1:4*m*(R+1)*τ/k ≤ 4*m^2*(R+1) := by
    rw [div_le_iff₀ (by linarith)]
    have a:0 ≤ 4*m*(R+1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ a, mul_le_mul_of_nonneg_left hm a,
      mul_le_mul_of_nonneg_left hk (by positivity:(0:ℝ) ≤ 4*m^2*(R+1))]
  have h2:m^2*(8*(X/k)+4) ≤ m^2*(8*R+4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hsq: √(m^2*(8*(X/k)+4)+4*m*(R+1)*τ/k) ≤ m * √(12*R+8) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith⟩
  nlinarith
/-- 用J^(-1/2:ℝ)控制指数 -/
private theorem expLePow5 {t J H x:ℝ} (ht:4000 ≤ t) (hJA:1 ≤ J)
    (hexpAux:Real.exp (-t) ≤ J⁻¹) (hH:H ≤ t) (hx:x ≤ -t^2) :
    H*Real.exp x ≤ J^(-1/2:ℝ) := by
  have h1:H*Real.exp x ≤ Real.exp t*Real.exp (-t^2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2:Real.exp t*Real.exp (-t^2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3:J⁻¹ ≤ J^(-1/2:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)
  linarith
/-- 用J^(3/2:ℝ)控制ht -/
private theorem powBd400 {u:ℕ} {J:ℝ} (hJA:1 ≤ J) (hu:(u:ℝ) ≤ Real.exp J) :
    ht ((u:ℤ), 1) ≤ J^(3/2:ℝ) := by
  have h1:ht ((u:ℤ), 1) ≤ J := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u:ℤ), 1) ≤ J := h1
    _ = J^(1:ℝ) := (Real.rpow_one J).symm
    _ ≤ J^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)
namespace NumLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {S:PrLog d n} {b C:ℕ} {J t:ℝ} {Q:ℕ}
set_option maxRecDepth 4096 in
/-- 推出(level6 S b J t Q).ExpLevel -/
theorem level9 (h:NumLevel S b C J t Q) :
    (level6 S b J t Q).ExpLevel := by
  obtain ⟨-, -, hDsimpZMod, -, onePtD, -, -, stepsA, -⟩ := TranslationMass.dsimpMod3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, primesH5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarAr,
    -⟩ := SADifferentiable.leRflPrimes
  obtain ⟨-, -, -, -, -, -, -, hLam_56, -, -, -, -, hLam_55, -⟩ := maxCard
  have hN := h.level4
  obtain ⟨hCasesm_2, -, -, -, hexpAux⟩ := h.normLeEval
  set K := level6 S b J t Q
  have hPar2:(100:ℝ) ≤ Q := hN.starPosBdLe
  have hQ1Aux:(1:ℝ) ≤ Q := by linarith
  have hPow494:(0:ℝ) < (Q:ℝ)^60 := by positivity
  have elim170: ∀ i, i ≤ 200 → (Q:ℝ)^i ≤ t := fun i hi =>
    (pow_le_pow_right₀ hQ1Aux hi).trans h.hLe_6
  have ht1Aux:(1:ℝ) ≤ t := by linarith
  have hValueEqZero_15:(K.k:ℝ) = (Q:ℝ)^122 := by simp [K, level6]
  have zeroLeCardDistinct:(K.k:ℝ) ≤ t := hValueEqZero_15 ▸ elim170 122 (by norm_num)
  have hk2Aux:2 ≤ K.k := hN.nodes.1
  have hkAux:0 < K.k := by omega
  have hk1Aux:(1:ℝ) ≤ K.k := by exact_mod_cast hkAux
  have hJ1:(1:ℝ) ≤ J := hN.oneBd6
  have hρ:(K.ρ₀:ℝ) ≤ t^(b+16) := Nat.floor_le (by positivity)
  have hlam:t^b ≤ K.levelLam := by
    change t^b ≤ (S.lam:ℝ)
    rw [h.num.lam]
    exact Nat.le_ceil _
  have hE:K.logRk3 60 = K.levelLam/(Q:ℝ)^60 := rfl
  have h8Aux:8*(Q:ℝ)^60 ≤ t := by
    have e:(Q:ℝ)^61 = (Q:ℝ)^60*Q := by ring
    nlinarith [elim170 61 (by norm_num)]
  have hkeyAux:2 + √(12*(K.ρ₀:ℝ)+8) ≤ K.logRk3 60 :=
    hE ▸ addLeLam3 h.facBd.hBBd2 (one_le_pow₀ hQ1Aux) h8Aux hlam hρ
  have hErrBd:K.logRk3 60+1+K.levelLam * √(n/K.k) ≤ 2*K.logRk3 60 := by
    have hnk:(n:ℝ)*(4*((Q:ℝ)^60)^2) ≤ K.k := by
      have hn:(n:ℝ) ≤ Q := hN.addPosLe2
      have hPow588:(0:ℝ) < (Q:ℝ)^120 := by positivity
      rw [hValueEqZero_15, show ((Q:ℝ)^60)^2 = (Q:ℝ)^120 by ring,
        show (Q:ℝ)^122 = (Q:ℝ)^120*(Q*Q) by ring]
      nlinarith [mul_le_mul hn (by linarith:(4:ℝ) ≤ Q) (by norm_num) (by linarith)]
    have htbAux:t ≤ t^b := le_self_pow₀ ht1Aux (by have := h.facBd.hBBd2; omega)
    have h2:2*(Q:ℝ)^60 ≤ K.levelLam := by linarith
    have := lamBd36 hPow494 (by positivity) hnk h2
    rw [hE]
    linarith
  intro σ _ _ Z z α γ a y hinAux
  have hfin:A.IsFinGenerated y := hinAux.rep.1.1
  obtain ⟨F⟩ := hDsimpZMod Z z α γ y K.ρ₀ K.k K.k (fun v:Fin K.k => -((v:ℕ):ℤ)-1) 0 hinAux.hElimGt
    hinAux.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) hkAux hfin hinAux.cardGt2.1
  have hok: ∀ u:ℕ, F.NatAbsMin ((u:ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum: ∑ x, (a x:ℝ) ≤ t^3 :=
    hinAux.sum_le.trans ((elim170 28 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num)))
  have hnum := fun (u:ℕ) (hu:(u:ℝ) ≤ Real.exp J) =>
    TranslationMass.castNonneg F S b C J t a _ _ _ ((u:ℤ), 1) h.num h.facBd h.nStrictBound hinAux.ne hinAux.hElimGt.1 hfin
      hinAux.rep.2 hsum hinAux.lamBd6 ⟨hkAux, zeroLeCardDistinct.trans (le_self_pow₀ ht1Aux (by norm_num))⟩
      (zeroLeCardDistinct.trans (le_self_pow₀ ht1Aux (by norm_num))) hρ hinAux.cardGt2.2 (hok u) (powBd400 hJ1 hu)
  refine ⟨fun u => F.sr68 ((u:ℤ), 1), fun u hu => ?_, ?_⟩
  · have hMatBd:z γ-z α ≤ -t^2 := by
      have := hinAux.completionE
      change z γ+t^2 ≤ z α at this
      linarith
    have hπ:(K.k:ℝ)*Real.exp (z γ-z α) ≤ K.π := expLePow5 hCasesm_2 hJ1 hexpAux zeroLeCardDistinct hMatBd
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := onePtD F S ((u:ℤ), 1) hfin (hok u)
    have hFibreE := hVarAr S _ _ _ _ _ _ (K.k:ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hkAux.ne':(K.k:ℝ≥0) ≠ 0)] at hFibreE
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J^2 ≤ ((2:ℕ):ℝ)*J^2
      push_cast
      nlinarith [sq_nonneg J]
    · refine primesH5 S _ _ _ _ _ _ _ _ _ hFibreE ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left hErrBd (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1:ℕ):ℝ)*J^6+J^5 ≤ ((2:ℕ):ℝ)*J^6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num:5 ≤ 6)]
  · obtain ⟨τ₀, inl57, hCasesm_4, hMon_2⟩ := stepsA F S hfin hk2Aux fun v => by omega
    have coeff52:F.rootLog S ≤ J^(3/2:ℝ) := (hnum 0 (by simpa               using (Real.exp_pos J).le)).1
    have hDepGtE := hLam_55 S τ₀ (J^(3/2:ℝ)) 1 inl57 one_pos fun s          => (hCasesm_4 s).trans coeff52
    have hμ:2*J^(3/2:ℝ)/1 ≤ K.μ := by
      have h1:J^(3/2:ℝ) ≤ J^2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2:(2:ℝ) ≤ J^4 :=
        le_trans (by linarith [h.facBd.hJBound]) (le_self_pow₀ hJ1                (by norm_num))
      change _ ≤ J^6
      rw [div_one, show J^6 = J^2*J^4 by ring]
      nlinarith [sq_nonneg J]
    have hX:radius (F.sr68 (0, 1)).negShift/K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := FromColsSubTh.rBd2 (onePtD F S (0, 1) hfin (hok 0)).2.1
      push_cast at this
      linarith
    refine hLam_56 S _ _ _ _ hDepGtE hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hvAux:padicValInt (q:ℕ) (((q:ℕ)^m:ℕ):ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, Nat.multiplicity_prime_pow]
      have hs := hMon_2 q ((q:ℕ)^m) (pow_pos q.2.pos m)
      simp only [hvAux, NNReal.coe_natCast] at hs
      exact hs.trans (powLeMul23 (Nat.one_le_cast.2 hm) hk1Aux hX                     (Nat.cast_nonneg _) hq hkeyAux)
end NumLevel
end ExpBd.PrLevels
end
end

/- P.M29632 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
/-- 层级中eNNRealLeMetric非负 -/
private theorem ordNonneg {n:ℕ} {κ:ℝ} (hκ:0 ≤ κ) (a:Fin n → ℝ≥0) :
    0 ≤ Ultralimits.eNNRealLeMetric n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) hκ
/-- 用积控制eNNRealLeMetric -/
private theorem sumBd57 {n:ℕ} {κ:ℝ} (hκ:0 ≤ κ) (a:Fin n → ℝ≥0) :
    Ultralimits.eNNRealLeMetric n κ a ≤ n*κ * ∑ j, (a j:ℝ) := by
  rw [Ultralimits.eNNRealLeMetric, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj:((j:ℕ):ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  have ha:(0:ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]
namespace LevelLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} (K:LevelLevel d n)
/-- 逐项比较证K.logHtRk2的上下界 -/
private theorem levelNonneg {σ:Type} [Fintype σ] (z:σ → ℝ) (a:σ × Fin n → ℝ≥0)
    {B:ℝ} (hz: ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.logHtRk2 z a ∧ K.logHtRk2 z a ≤ B*(n*K.level.κ) * ∑ x, (a x:ℝ) := by
  have hκ := K.level.hValueNonneg_3
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (ordNonneg hκ _) (hz α).1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hs:0 ≤ ∑ j, (a (α, j):ℝ) := Finset.sum_nonneg fun j _ => (a (α, j)).2
  calc Ultralimits.eNNRealLeMetric n K.level.κ (fun j => a (α, j))*z α
      ≤ (n*K.level.κ * ∑ j, (a (α, j):ℝ))*B :=
        mul_le_mul (sumBd57 hκ _) (hz α).2 (hz α).1 (by positivity)
    _ = B*(n*K.level.κ) * ∑ j, (a (α, j):ℝ) := by ring
end LevelLevel
namespace NumLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {S:PrLog d n} {b C:ℕ} {J t:ℝ} {Q:ℕ}
set_option maxRecDepth 4096 in
/-- 推出(level6 S b J t Q).LevelSizes -/
theorem level7 (h:NumLevel S b C J t Q) :
    (level6 S b J t Q).LevelSizes := by
  intro σ _ _ Z z a hz hcard hsum
  have hU := h.level4
  obtain ⟨hCasesm_2, -, hlt, htbAux, -⟩ := h.normLeEval
  obtain ⟨-, transfer9⟩ := SADifferentiable.expBd84
  obtain ⟨_, _, _, _, _, _, _, _, _, _, primesH5, _⟩ := SADifferentiable.leRflPrimes
  have hPowEqRpowPosOfPos_3: ∀ i:ℕ, (0:ℝ) < (Q:ℝ)^i := hU.powBd3
  have hPowEqBd43: ∀ i:ℕ, (1:ℝ) ≤ (Q:ℝ)^i := hU.powBd51
  have hPar2: ∀ {i j:ℕ}, i < j → 100*(Q:ℝ)^i ≤ (Q:ℝ)^j := hU.powBd37
  have hPow662: ∀ {x:ℝ}, 0 ≤ x → ∀ {i j:ℕ}, i < j → 100*(x/(Q:ℝ)^j) ≤ x/(Q:ℝ)^i :=
    fun hx _ _ hij => hU.powBd113 hx hij
  have hJEqAdd: ∀ (x:ℝ) {a i j:ℕ}, j = i+a →
      (Q:ℝ)^a*(x/(Q:ℝ)^j) = x/(Q:ℝ)^i :=
    fun x _ _ _ e => hU.pow64 x e
  have elim170: ∀ i ≤ 200, (Q:ℝ)^i ≤ t := fun i hi => (hU.powBd81 hi).trans h.hLe_6
  have ht1Aux:1 ≤ t := (hPowEqBd43 0).trans (elim170 0 (by norm_num))
  have htposA:0 < t := by linarith
  have hJ1:1 ≤ J := hU.oneBd6
  have hIdealEqBy:0 < J := by linarith
  set L:ℝ := (S.lam:ℝ)
  have hL0Aux:0 ≤ L := S.lam.2
  set s:ℝ := ∑ x, (a x:ℝ)
  have hs0:0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hSMemQ:s ≤ (Q:ℝ)^28 := hsum
  have hcnAux:(Fintype.card σ:ℝ)*n ≤ t^7 := calc
    (Fintype.card σ:ℝ)*n ≤ (Q:ℝ)^15*Q :=
        mul_le_mul (by exact_mod_cast hcard) hU.addPosLe2 (Nat.cast_nonneg n) (hPowEqRpowPosOfPos_3 15).le
    _ = (Q:ℝ)^16 := by ring
    _ ≤ t^7 := (elim170 16 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num))
  have hst:s ≤ t^3 :=
    hSMemQ.trans ((elim170 28 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num)))
  obtain ⟨y, onePtD, cA3, -, hD, hunit4⟩ :=
    transfer9 S b C J t Z z 0 a h.num h.facBd hz (Real.rpow_nonneg hIdealEqBy.le _) hcnAux hst
  have hErrBd:4*s/t^3+(1+s)/t^4 ≤ 1/(Q:ℝ)^60 := by
    have h1:4*s/t^3 ≤ 4*s/t :=
      div_le_div_of_nonneg_left (by positivity) htposA (le_self_pow₀ ht1Aux (by norm_num))
    have h2:(1+s)/t^4 ≤ (1+s)/t :=
      div_le_div_of_nonneg_left (by positivity) htposA (le_self_pow₀ ht1Aux (by norm_num))
    have h3:(4*s+(1+s))/t ≤ 1/(Q:ℝ)^60 := by
      rw [div_le_div_iff₀ htposA (hPowEqRpowPosOfPos_3 60)]
      calc (4*s+(1+s))*(Q:ℝ)^60 ≤ 6*(Q:ℝ)^28*(Q:ℝ)^60 := by
            gcongr; linarith [hPowEqBd43 28]
        _ = 6*(Q:ℝ)^88 := by ring
        _ ≤ (Q:ℝ)^89 := by linarith [hPar2 (by norm_num:88 < 89), hPowEqRpowPosOfPos_3 88]
        _ ≤ 1*t := by rw [one_mul]; exact elim170 89 (by norm_num)
    rw [add_div] at h3
    linarith
  have hPowEqBy_220:100*J^(-1/2:ℝ) ≤ J^(-1/3:ℝ) := by
    have h1:100 ≤ J^(1/6:ℝ) := calc
      (100:ℝ) ≤ t := by linarith
      _ ≤ t^(b+30) := le_self_pow₀ ht1Aux (by omega)
      _ ≤ J^(1/10:ℝ) := htbAux
      _ ≤ J^(1/6:ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2:J^(-1/3:ℝ) = J^(1/6:ℝ)*J^(-1/2:ℝ) := by
      rw [← Real.rpow_add hIdealEqBy]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hIdealEqBy.le _)
  set K := level6 S b J t Q
  have hBBd8: ∀ α, 0 ≤ z α ∧ z α ≤ 2*J := fun α =>
    ⟨S.hZNonneg _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := K.levelNonneg z a hBBd8
  set X:ℝ := L^2*J with hX
  have hClBallMem:0 ≤ X := by positivity
  have hSmSF2:K.logHtRk2 z a ≤ (Q:ℝ)^29*X := by
    have hnk:n*S.κ ≤ 2/5*Q*L^2 := hU.levelLeLam
    calc K.logHtRk2 z a ≤ 2*J*(n*S.κ)*s := hg
      _ ≤ 2*J*(2/5*Q*L^2)*(Q:ℝ)^28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) hSMemQ hs0 (by positivity)
      _ = 4/5*((Q:ℝ)^29*X) := by ring
      _ ≤ (Q:ℝ)^29*X := by nlinarith [hPowEqRpowPosOfPos_3 29]
  have hAffHtEqBy:d.D y ≤ K.logHtRk2 z a+X/(Q:ℝ)^60 := by
    have hNNRealEqBy:(Q:ℝ)^100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.hLe_6)
    have e1:3 / √t*K.logHtRk2 z a ≤ 3*(X/(Q:ℝ)^71) := calc
      3 / √t*K.logHtRk2 z a ≤ 3/(Q:ℝ)^100*((Q:ℝ)^29*X) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (hPowEqRpowPosOfPos_3 100) hNNRealEqBy) hSmSF2 hg0
            (by positivity)
      _ = 3*((Q:ℝ)^29*(X/(Q:ℝ)^100)) := by ring
      _ = 3*(X/(Q:ℝ)^71) := by rw [hJEqAdd X (by norm_num:100 = 71+29)]
    have e2:X/t^13 ≤ X/(Q:ℝ)^71 :=
      div_le_div_of_nonneg_left hClBallMem (hPowEqRpowPosOfPos_3 71)
        ((elim170 71 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num)))
    have e3A:100*(X/(Q:ℝ)^71) ≤ X/(Q:ℝ)^60 :=
      hPow662 hClBallMem (by norm_num)
    have e4:0 ≤ X/(Q:ℝ)^71 := div_nonneg hClBallMem (hPowEqRpowPosOfPos_3 71).le
    have hD':d.D y ≤ (1+3 / √t)*K.logHtRk2 z a+X/t^13 := hD
    nlinarith
  have hD1:d.D y ≤ J^(5/4:ℝ) := by
    have fldRange3:L ≤ J^(1/10:ℝ) :=
      (le_mul_of_one_le_right hL0Aux (one_le_pow₀ ht1Aux)).trans hlt
    have hMulLeQ_2:2*(Q:ℝ)^29 ≤ t^29 := calc
      2*(Q:ℝ)^29 ≤ (Q:ℝ)^30 := by
          linarith [hPar2 (by norm_num:29 < 30), hPowEqRpowPosOfPos_3 29]
      _ ≤ t^29 := (elim170 30 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num))
    have finsuppSingle_53:X/(Q:ℝ)^60 ≤ (Q:ℝ)^29*X :=
      (div_le_self hClBallMem (hPowEqBd43 60)).trans (le_mul_of_one_le_left hClBallMem (hPowEqBd43 29))
    calc d.D y ≤ 2*(Q:ℝ)^29*L*L*J := by rw [hX] at hSmSF2 finsuppSingle_53 hAffHtEqBy; nlinarith
      _ ≤ t^29*L*L*J := by gcongr
      _ = (L*t^29)*L*J := by ring
      _ ≤ J^(1/10:ℝ)*J^(1/10:ℝ)*J := by gcongr
      _ = J^(6/5:ℝ) := by
          rw [← Real.rpow_add hIdealEqBy, ← Real.rpow_add_one hIdealEqBy.ne']
          norm_num
      _ ≤ J^(5/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  refine ⟨y, ⟨cA3, hD1⟩, ⟨⟨onePtD, cA3.mono ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ ht1Aux (by omega)).trans htbAux)
  · change d.D y ≤ ((1:ℕ):ℝ)*J^2
    rw [Nat.cast_one, one_mul, ← Real.rpow_two]
    exact hD1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  · refine primesH5 S Z _ y _ _ _ _ _ _ hunit4 ?_ ?_ ?_
    · rw [← Finset.sum_div, ← mul_div_assoc]
      calc L*(4*s/t^3+(1+s)/t^4) ≤ L*(1/(Q:ℝ)^60) :=
            mul_le_mul_of_nonneg_left hErrBd hL0Aux
        _ = L/(Q:ℝ)^60 := mul_one_div L _
    · change ((100:ℕ):ℝ)*J^(-1/2:ℝ) ≤ J^(-1/3:ℝ)
      exact_mod_cast hPowEqBy_220
    · change J^5 ≤ ((1:ℕ):ℝ)*J^6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · change d.D y ≤ K.logHtRk2 z a+L/(Q:ℝ)^60*L*J
    calc d.D y ≤ K.logHtRk2 z a+X/(Q:ℝ)^60 := hAffHtEqBy
      _ = K.logHtRk2 z a+L/(Q:ℝ)^60*L*J := by rw [hX]; ring
end NumLevel
end ExpBd.PrLevels
end
end

/- P.M97351 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
/-- DepCardDep含hDepPos_2及hOneBd13 -/
structure DepCardDep (K:LevelLevel d n) (dep:ι → ℕ) (τ:ι → ℝ≥0):Prop where
  hDepPos_2: ∀ l, 0 < dep l ∧ dep l ≤ n
  hOneBd13: ∀ l, τ l ≤ 1
  hCardBd10:Fintype.card (InrD dep) ≤ K.Q
/-- 按条件分段定义arFm8 -/
def arFm8 {n:ℕ} (o i:ℕ) (j:Fin n):ℝ≥0 :=
  if (j:ℕ) = o then i else if (j:ℕ) < o then 1 else 0
section dep150
variable (K:LevelLevel d n) (dep:ι → ℕ) (τ:ι → ℝ≥0)
/-- 由InrD构造DepCarrier2 -/
abbrev DepCarrier2:Type := InrD dep × Fin (K.Q^13+1)
/-- 给出层级条件 -/
abbrev DepCarrierCarrier:Type := DepCarrier2 K dep ⊕ mat2 dep
/-- 用上取整定义dep29 -/
def dep29 (l:ι):ℕ := ⌈(τ l:ℝ)*(K.Q:ℝ)^13⌉₊ + 1
/-- 逐分支定义zGtSub -/
def zGtSub (β:InrD dep):ℕ → DepCarrierCarrier K dep
  | 0 => .inr (β, false)
  | i+1 => .inl (β, Fin.ofNat _ i)
/-- 逐分支定义dep35 -/
def dep35:DepCarrierCarrier K dep → ℝ
  | .inl x => K.real22+(((x.2:ℕ)+1:ℕ):ℝ)*K.level2
  | .inr (_, false) => K.real22
  | .inr (_, true) => K.real15
/-- 按条件分段定义submatrixDep -/
def submatrixDep (x:DepCarrier2 K dep × Fin n):ℝ≥0 :=
  if (x.1.2:ℕ)+1 ≤ dep29 K τ (G.InrD.submatId x.1.1) then
    arFm8 (G.InrD.matDep x.1.1) ((x.1.2:ℕ)+1) x.2
  else 0
/-- 逐分支定义dep32 -/
def dep32:DepCarrierCarrier K dep × Fin n → ℝ≥0
  | (.inl x, j) => submatrixDep K dep τ (x, j)
  | (.inr _, _) => 0
/-- 逐分支定义dep61 -/
def dep61:DepCarrierCarrier K dep × Fin n → ℝ≥0
  | (.inl x, j) => submatrixDep K dep τ (x, j)
  | (.inr (β, false), j) => arFm8 (G.InrD.matDep β) 0 j
  | (.inr (_, true), _) => 0
/-- 逐分支定义matDep6 -/
def matDep6:mat2 dep → DepCarrierCarrier K dep
  | (β, false) => zGtSub K dep β (dep29 K τ (G.InrD.submatId β))
  | (β, true) => .inr (β, true)
/-- 逐分支定义matDep8 -/
def matDep8 (ω:ι → ℝ≥0):mat2 dep × Fin n → ℝ≥0
  | ((β, true), j) =>
    if ω (G.InrD.submatId β) = τ (G.InrD.submatId β) then arFm8 (G.InrD.matDep β) (dep29 K τ (G.InrD.submatId β)) j
    else 0
  | ((_, false), _) => 0
/-- 逐分支定义dep72 -/
def dep72 (ω:ι → ℝ≥0):DepCarrierCarrier K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => matDep8 K dep τ ω (x, j)
/-- 逐分支定义univA -/
def univA (u:ℤ) (v:DepCarrierCarrier K dep → ℤ):DepCarrierCarrier K dep → ℤ
  | .inl x => if (x.2:ℕ)+1 ≤ dep29 K τ (G.InrD.submatId x.1) then
      ∑ k ∈ Finset.range ((x.2:ℕ)+2), u^((x.2:ℕ)+1-k)*v (zGtSub K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)
/-- 由topBot5构造dep52 -/
def dep52 (z:ι → ℤ):(DepCarrierCarrier K dep → ℤ) → DepCarrierCarrier K dep → ℤ :=
  topBot5 (fun β:InrD dep => matDep6 K dep τ (β, false)) (fun β => .inr (β, true))
    fun β => z (G.InrD.submatId β)
/-- 由topBot5构造dep70 -/
def dep70 (y:ι → ℤ):(DepCarrierCarrier K dep → ℤ) → DepCarrierCarrier K dep → ℤ :=
  topBot5 (fun β:InrD dep => (Sum.inr (β, false):DepCarrierCarrier K dep)) (fun β => .inr (β, true))
    fun β => y (G.InrD.submatId β)
/-- DepDep含I及I' -/
structure DepDep where
  I:Finset MAI
  I':Finset MAI
  Z:DepCarrierCarrier K dep → sm63
  y₀:A.M.F
  yp:A.M.F
  Θ:(ι → ℝ≥0) → A.M.F
  disjointSpan:Disjoint I I'
  dependsOnInl: ∀ x, DependsOn (Z (.inl x)) (I:Set MAI)
  dependsOnInr: ∀ x, DependsOn (Z (.inr x)) (I':Set MAI)
  hElimGt:LocMes4 Z (dep35 K dep) 0
  depFilter:LocMes4 (Z ∘ matDep6 K dep τ) (dep35 K dep ∘ matDep6 K dep τ) 0
  inlDep:K.LevelH (Z ∘ Sum.inl) (submatrixDep K dep τ) y₀ (K.logRk3 60) 100 1
  dep9:K.LevelH Z (dep32 K dep τ) y₀ (K.logRk3 60) 100 1
  toPDet:K.SuppMonomial5 yp ∧ K.LevelH Z (dep61 K dep τ) yp (K.logRk3 60) 100 1
  depMatrix: ∀ ω, K.LevelH (Z ∘ matDep6 K dep τ) (matDep8 K dep τ ω) (Θ ω) (K.logRk3 60) 100 1
  depA16: ∀ ω, K.LevelH Z (dep72 K dep τ ω) (Θ ω) (K.logRk3 60) 100 1
variable {K dep τ}
/-- 取值为R.Z∘matDep6 K dep τ -/
def DepDep.fldE (R:DepDep K dep τ):mat2 dep → sm63 := R.Z ∘ matDep6 K dep τ
/-- 取层级中的isUnitIffEval -/
def DepDep.iffLinIndepSubm (R:DepDep K dep τ) (q:Nat.Primes) (m:ℕ):A.X q :=
  (A.pl q).isUnitIffEval ((m:ℝ≥0) • R.y₀)
/-- 用isUnitIffEval定义dep68 -/
def DepDep.dep68 (R:DepDep K dep τ) (q:Nat.Primes) (m:ℕ)
    (ω:ι → ℝ≥0):A.X q :=
  (A.pl q).isUnitIffEval ((m:ℝ≥0) • (APF.RMA.box R.y₀ (R.Θ ω)))
/-- 要求Val4含mem及pos -/
structure Val4 (R:DepDep K dep τ) (q:Nat.Primes) (m:ℕ):Prop where
  mem:q ∈ K.level.idealNeZero
  pos:0 < m
  lo:K.level2-K.J/(K.Q:ℝ)^60 ≤ m*Real.log (q:ℕ)
  hi:m*Real.log (q:ℕ) ≤ K.level2-K.real15
  step: ∀ (β:InrD dep) (i:ℕ), i+1 ≤ dep29 K τ (G.InrD.submatId β) →
    SgDist (A := A) (q := q) R.Z ((A.pl q).isUnitIffEval ((m:ℝ≥0) • R.yp))
      (fun v => Function.update v (zGtSub K dep β (i+1))
        (v (zGtSub K dep β (i+1))+((q:ℕ):ℤ)^m*v (zGtSub K dep β i)))
      (K.π/(K.Q:ℝ)^20) (m*K.logRk3 59)
/-- 用K.level.η控制A.scalarIm -/
def DepDep.ScalarLevel (R:DepDep K dep τ) (q:Nat.Primes) (ω:ι → ℝ≥0):Prop :=
  A.scalarIm q (((K.Q^24:ℕ):ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η
/-- 验证层级的SgDist -/
def DepDep.UnivDepH (R:DepDep K dep τ) (q:Nat.Primes) (m:ℕ):Prop :=
  SgDist R.Z (R.iffLinIndepSubm q m) (univA K dep τ (((q:ℕ):ℤ)^m)) (K.π/4)
    (m*(2*(K.Q:ℝ)^2*K.levelLam))
end dep150
section Laws
variable (K:LevelLevel d n) {dep:ι → ℕ} (q:Nat.Primes) (PrimrecConstCondition:ι → ℕ) (Λ:A.X q)
  (F:mat2 dep → sm63)
/-- 用积控制绝对值 -/
def Exp31 (z:ι → ℤ):Prop :=
  ∀ l, |(z l:ℝ)| ≤ ((q:ℕ):ℝ)^PrimrecConstCondition l*Real.exp (K.J/(K.Q:ℝ)^12)
/-- 要求存在y满足有界条件 -/
def Exp19 (z:ι → ℤ):Prop :=
  ∃ y:ι → ℤ, (∀ l, |(y l:ℝ)| ≤ Real.exp (K.J/(K.Q:ℝ)^12)) ∧
    z = fun l => y l*((q:ℕ):ℤ)^PrimrecConstCondition l
/-- 要求层级中积的上界 -/
def LogDist2:Prop := Real.log (q:ℕ)*dist Λ L2Pt.o ≤ (K.Q:ℝ)^8*K.levelLam*K.J
/-- 用和控制相反数 -/
def LevelLog:Prop :=
  ∀ (y:A.M.F) (e:ℝ), K.ArHyperbolic9 y → 0 ≤ e →
    DependsRenaming.NatDeg2 K.level F y e (10*K.π) ((K.Q:ℝ)^10*K.μ) →
    -PrimesStep.log34 d q Λ y ≤ K.logRk3 10*K.J*radius y.negShift+(K.Q:ℝ)^11 *
        K.levelLam*K.J*e +
      K.logRk3 40*K.J
/-- 要求层级中积的上界 -/
def DepMat5 (wittVec4:mat2 dep → ℝ):Prop :=
  ∀ (N:ℕ) (s t:InrD dep → ℝ≥0) (y:A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.LevelH F ((N:ℝ≥0) • G.wt dep s t) y (N*K.logRk3 50) 10 (K.Q^10) →
    N*(K.logHtRk2 wittVec4 (G.wt dep s t)-K.logRk3 9*K.levelLam*K.J) ≤
      Real.log (q:ℕ)*(A.pl q).b y Λ
/-- 要求存在h满足有界条件 -/
def ExpEquiv:Prop :=
  ∀ z, Exp19 K q PrimrecConstCondition z → ∃ h:sgEquiv,
    Real.log (q:ℕ)*dist (h • Λ) Λ ≤ K.logRk3 10*K.J ∧ ExpBdH (sm91 h F) (G.rkE dep z
        F) K.π
/-- 验证和满足Real.log -/
def LevelDepH (ω:ι → ℝ≥0) (p:A.X q):Prop :=
  ∀ x:A.M.F, K.LevelH F (G.wt dep 0 fun β => ω (G.InrD.submatId β)) x (K.logRk3 50) 10 (K.Q^10) →
    Real.log (q:ℕ)*dist p Λ ≤ K.J*(radius x.negShift+K.logRk3 10) ∧ ∀ v:A.M.F,
      Real.log (q:ℕ)*(A.pl q).b v Λ+K.J*cPair v.negShift x.negShift-K.logRk3 10*K.J*radius v.negShift ≤
        Real.log (q:ℕ)*(A.pl q).b v p
end Laws
/-- DepPrimesDep含q及Λ -/
structure DepPrimesDep (K:LevelLevel d n) (dep:ι → ℕ) (τ:ι → ℝ≥0) where
  q:Nat.Primes
  Λ:A.X q
  frame:mat2 dep → sm63
  infPlace3:mat2 dep → ℝ
  natural13:ι → ℕ
  move:(ι → ℤ) → sgEquiv
  mem:q ∈ K.level.idealNeZero
  intE:(A.pl q).intE Λ = 0
  hElimGt:LocMes4 frame infPlace3 0
  size: ∀ α, infPlace3 α ∈ K.level.sizes ∧ K.real15 ≤ infPlace3 α
  completionE: ∀ β, infPlace3 (β, true)+K.real15 ≤ infPlace3 (β, false)
  hMulLeLog_3: ∀ l, τ l*K.J ≤ natural13 l*Real.log (q:ℕ) ∧
    natural13 l*Real.log (q:ℕ) ≤ 2*K.J
  evalIff2:move 0 = 1
  im2: ∀ z, Exp31 K q natural13 z →
    ExpBdH (sm91 (move z) frame) (G.rkE dep z frame) K.π
  evalBd:LogDist2 K q Λ
  top:LevelLog K q Λ frame
  mvP4:DepMat5 K q Λ frame infPlace3
  small:ExpEquiv K q natural13 Λ frame
/-- 逐分支定义matDep9 -/
def matDep9 {dep:ι → ℕ} {N:ℕ} (q:ℕ) (PrimrecConstCondition:ι → ℕ) (z:ι → ℤ)
    (E:mat2 dep → MSS → ZMod N):mat2 dep → MSS → ZMod N
  | (β, false) => fun ω => E (β, false) ω+(z (G.InrD.submatId β):ZMod N)*E (β, true) ω
  | (β, true) => fun ω => (q:ZMod N)^PrimrecConstCondition (G.InrD.submatId β)*E (β, true) ω
/-- 定义primesSm -/
abbrev primesSm (A:AGG) (n:ℕ) (σ:Type) :=
  ∀ P:Nat.Primes, (σ → MSS → ZMod ((P:ℕ)^n)) → (A.res P).M.Sub Unit
/-- 定义Dep13 -/
def Dep13 {dep:ι → ℕ} (s t:InrD dep → ℝ≥0):Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1/2 ≤ s β ∨ 1/2 ≤ t β
namespace DepPrimesDep
variable {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} (a:DepPrimesDep K dep τ)
/-- 要求Exp31 K a.q a.natural13 z -/
abbrev NatAbsMin (z:ι → ℤ):Prop := Exp31 K a.q a.natural13 z
/-- 要求存在p满足有界条件 -/
def IntFrame (ω:ι → ℝ≥0):Prop :=
  ∃ p:A.X a.q, (A.pl a.q).intE p = 0 ∧ LevelDepH K a.q a.Λ a.frame ω p ∧
    ∀ z, a.NatAbsMin z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q:ℕ)*dist (a.move z • p) p ≤ K.logRk3 10*K.J
/-- 要求a.NatAbsMin x.y∧Dep13 x.s x.t -/
def Dep24 (x:G.DepTight dep (ι → ℤ)):Prop := a.NatAbsMin x.y ∧ Dep13 x.s x.t
/-- 定义degLog -/
def degLog (z:ι → ℤ) (T:A.M.Sub Unit):ℝ := PrimesStep.degLog d a.q (a.move z •
    a.Λ) T
/-- 用阶梯值定义primesMat -/
def primesMat (z:ι → ℤ) (s t:InrD dep → ℝ≥0) (b:ℝ):primesSm A n (mat2 dep) :=
  fun P E => (K.level.hResE P (matDep9 a.q a.natural13 z E) (G.wt dep s t)).step b
/-- 验证和满足A.StepGen -/
def HasFderiv (T:A.M.Sub Unit) (U:primesSm A n (mat2 dep)) (ϱ:ℝ) (c:ℕ):Prop :=
  A.StepGen T ∧ -d.deg T+4 ≤ c*K.D₀ ∧ K.level.PrimesCard2 (c*K.μ) fun P => P ≠ a.q ∧
    ∀ E, ZMod2 ((P:ℕ)^n) a.frame E (90*K.π) → RLat.rkDist (A.red P T) (U P E) ≤ ϱ
/-- 将app写作U值 -/
def LevelEquiv (U:primesSm A n (mat2 dep)):Prop :=
  ∀ P ∈ K.level.idealNeZero, P ≠ a.q → ∀ E, LocU (fun ω α => E α ω) →
    ∀ h:sgEquiv, (∀ α, moveVar h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
/-- IterateClass含rep及level -/
structure IterateClass where
  rep:(InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → A.M.F
  level:(InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → ℝ → ℤ
  rep3: ∀ s t, A.IsFinGenerated (rep s t)
  rep_spec: ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SuppMonomial5 (rep s t) ∧
    K.LevelH a.frame (G.wt dep s t) (rep s t) (K.logRk3 60) 100 1 ∧
    d.D (rep s t) ≤
      K.logHtRk2 a.infPlace3 (G.wt dep s t)+K.logRk3 60*K.levelLam*K.J ∧
    radius (rep s t).negShift ≤ K.Q*K.levelLam ∧
    PrimesStep.log34 d a.q a.Λ (rep s t) ≤ 2*K.logRk3 9*K.levelLam*K.J
  hLevelBd: ∀ s t b, b*K.level5 ≤ level s t b ∧
    level s t b ≤ b*K.level5+2*K.logRk3 4
  hLe_43: ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(K.logRk3 4*K.J) ≤ PrimesStep.degLog d a.q a.Λ ((rep s t).step (level s t b))
variable {a}
/-- 通过sub99构造sub29 -/
def IterateClass.sub29 (V:a.IterateClass) (x:G.DepTight dep (ι → ℤ)):A.M.Sub Unit :=
  PrimesStep.sub99 A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))
/-- 由a.primesMat构造primesMat2 -/
def IterateClass.primesMat2 (V:a.IterateClass) (x:G.DepTight dep (ι → ℤ)) :
    primesSm A n (mat2 dep) :=
  a.primesMat x.y x.s x.t (V.level x.s x.t x.β)
end DepPrimesDep
end ExpBd.PrLevels
end
end

/- P.M74046 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
omit [DecidableEq ι] [Fintype ι] in
/-- 推出dep29 K τ l≤K.Q^13+1 -/
private theorem powBd1031 {l:ι} (hτ:τ l ≤ 1):dep29 K τ l ≤ K.Q^13+1 := by
  have h:(τ l:ℝ)*(K.Q:ℝ)^13 ≤ ((K.Q^13:ℕ):ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h)
omit [DecidableEq ι] in
/-- 由dep29推得oneLePow4 -/
theorem oneLePow4 (hs:DepCardDep K dep τ) (l:ι) :
    1 ≤ dep29 K τ l ∧ dep29 K τ l ≤ K.Q^13+1 ∧
      τ l*(K.Q:ℝ)^13+1 ≤ dep29 K τ l ∧ dep29 K τ l ≤ τ l*(K.Q:ℝ)^13+2 := by
  have hx:0 ≤ (τ l:ℝ)*(K.Q:ℝ)^13 := by positivity
  refine ⟨Nat.succ_pos _, powBd1031 (hs.hOneBd13 l), ?_, ?_⟩ <;>
    simp only [dep29, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ l:ℝ)*(K.Q:ℝ)^13)]
  · linarith [Nat.ceil_lt_add_one hx]
omit [DecidableEq ι] [Fintype ι] in
/-- 用外延性求zGtSub的值 -/
private theorem depEqInl8 (β:InrD dep) {i:ℕ} (hi:i ≤ K.Q^13) :
    zGtSub K dep β (i+1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  simp only [zGtSub, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))
omit [DecidableEq ι] [Fintype ι] in
/-- 整数运算得β=β'∧i=i' -/
theorem inlEqEq {β β':InrD dep} {i i':ℕ} (hi:i ≤ K.Q^13+1) (hi':i' ≤ K.Q^13+1)
    (he:zGtSub K dep β i = zGtSub K dep β' i'):β = β' ∧ i = i' := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · simpa [zGtSub] using he
  · simp [zGtSub] at he
  · simp [zGtSub] at he
  · rw [depEqInl8 β (by omega), depEqInl8 β' (by omega)] at he
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
    exact ⟨he.1, by rw [he.2]⟩
omit [DecidableEq ι] [Fintype ι] in
/-- 分情形证zGtSub与inr不等 -/
theorem depNeInr2 (β β':InrD dep) (i:ℕ):zGtSub K dep β i ≠ .inr (β', true) := by
  cases i <;> simp [zGtSub]
omit [DecidableEq ι] [Fintype ι] in
/-- 将zGtSub值化为.inl x -/
theorem depEqInl6 (x:DepCarrier2 K dep):zGtSub K dep x.1 ((x.2:ℕ)+1) = .inl x :=
  depEqInl8 x.1 (Nat.le_of_lt_succ x.2.2)
omit [DecidableEq ι] [Fintype ι] in
/-- 整数运算，将dep35化为和 -/
theorem depEqAdd (β:InrD dep) {i:ℕ} (hi:i ≤ K.Q^13+1) :
    dep35 K dep (zGtSub K dep β i) = K.real22+i*K.level2 := by
  cases i with
  | zero => simp [zGtSub, dep35]
  | succ i =>
    rw [depEqInl8 β (by omega)]
    rfl
omit [DecidableEq ι] in
/-- 分情形，把dep61化为arFm8 -/
theorem depEqDep3 (hs:DepCardDep K dep τ) (β:InrD dep) {i:ℕ}
    (hi:i ≤ dep29 K τ (G.InrD.submatId β)) (j:Fin n) :
    dep61 K dep τ (zGtSub K dep β i, j) = arFm8 (G.InrD.matDep β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [depEqInl8 β (Nat.le_of_succ_le_succ (hi.trans (powBd1031 (hs.hOneBd13 _))))]
    exact ite_eq_left hi
omit [DecidableEq ι] [Fintype ι] in
/-- 使dep29与(i:ℕ)+1相等 -/
private theorem submatIdEqDep (hτ: ∀ l, τ l ≤ 1) (β:InrD dep) :
    ∃ i:Fin (K.Q^13+1), dep29 K τ (G.InrD.submatId β) = (i:ℕ)+1 ∧
      matDep6 K dep τ (β, false) = .inl (β, i) := by
  have h := powBd1031 (K := K) (hτ (G.InrD.submatId β))
  exact ⟨⟨_, Nat.lt_of_succ_le h⟩, rfl, depEqInl8 β (Nat.le_of_succ_le_succ h)⟩
omit [DecidableEq ι] [Fintype ι] in
/-- 按定义求matDep6的值 -/
@[simp] private theorem depEqInr5 (β:InrD dep) :
    matDep6 K dep τ (β, true) = .inr (β, true) := rfl
omit [DecidableEq ι] in
/-- 把dep32化为arFm8 -/
theorem depEqDep2 (hs:DepCardDep K dep τ) (β:InrD dep) (j:Fin n) :
    dep32 K dep τ (matDep6 K dep τ (β, false), j) =
      arFm8 (G.InrD.matDep β) (dep29 K τ (G.InrD.submatId β)) j := by
  obtain ⟨i, hi, hf⟩ := submatIdEqDep (K := K) hs.hOneBd13 β
  rw [hf, hi]
  exact ite_eq_left hi.ge
omit [DecidableEq ι] [Fintype ι] in
/-- 逐点，把arFm8化为infA -/
private theorem unfoldExtIff {o:ℕ} (ho:o < n) (i:ℕ) :
    (arFm8 (n := n) o i:Fin n → ℝ≥0) = infA ⟨o, ho⟩ i := by
  funext j
  unfold arFm8 infA
  by_cases h1:(j:ℕ) = o <;> by_cases h2:(j:ℕ) < o <;>
    simp [h1, h2, Fin.ext_iff, Fin.lt_def]
omit [DecidableEq ι] in
/-- 用leLtOrGe推出SubMem -/
theorem matLtLtLe (hs:DepCardDep K dep τ) (β:InrD dep) (i:ℕ) :
    SubMem (arFm8 (n := n) (G.InrD.matDep β) (i+1)) (arFm8 (G.InrD.matDep β) i) := by
  have ho:G.InrD.matDep β < n := lt_of_lt_of_le β.2 (hs.hDepPos_2 (G.InrD.submatId β)).2
  rw [unfoldExtIff ho, unfoldExtIff ho]
  exact leLtOrGe _ i
omit [DecidableEq ι] in
/-- 化简证matDep6为单射 -/
theorem injDep (hs:DepCardDep K dep τ):Function.Injective (matDep6 K dep τ) := by
  have hr := fun l => powBd1031 (K := K) (hs.hOneBd13 l)
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [(inlEqEq (hr _) (hr _) h).1]
  · exact (depNeInr2 β β' (dep29 K τ (G.InrD.submatId β)) h).elim
  · exact (depNeInr2 β' β (dep29 K τ (G.InrD.submatId β')) h.symm).elim
  · simp only [depEqInr5, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [h]
omit [DecidableEq ι] [Fintype ι] in
/-- 按定义得dep72 K dep τ ω x=0 -/
theorem depEqZero10 (ω:ι → ℝ≥0) :
    (∀ α j, dep72 K dep τ ω (matDep6 K dep τ α, j) = matDep8 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (matDep6 K dep τ) → dep72 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j <;> rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx ⟨(β, true), rfl⟩).elim
omit [DecidableEq ι] in
/-- 验证积满足Fintype.card -/
private theorem cardBd58 (h:K.AddLevel) (hs:DepCardDep K dep τ) :
    Fintype.card (DepCarrierCarrier K dep) ≤ 2*K.Q^14 ∧
      Fintype.card (DepCarrier2 K dep) ≤ 2*K.Q^14 ∧ Fintype.card (mat2 dep) ≤ 2*K.Q^14 := by
  have h13:K.Q^13+3 ≤ 2*K.Q^13 := by
    have := h.powBd56 (i := 0) (j := 13) (by norm_num)
    rw [pow_zero] at this
    omega
  have key:Fintype.card (InrD dep)*(K.Q^13+3) ≤ 2*K.Q^14 :=
    calc Fintype.card (InrD dep)*(K.Q^13+3) ≤ K.Q*(2*K.Q^13) :=
          Nat.mul_le_mul hs.hCardBd10 h13
      _ = 2*K.Q^14 := by ring
  simp only [DepCarrierCarrier, DepCarrier2, mat2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [key, Nat.zero_le (Fintype.card (InrD dep))]
omit [DecidableEq ι] in
/-- 验证幂满足Fintype.card -/
theorem cardBd13 (h:K.AddLevel) (hs:DepCardDep K dep τ) :
    Fintype.card (DepCarrierCarrier K dep) ≤ K.Q^15 ∧ Fintype.card (DepCarrier2 K dep) ≤ K.Q^15 ∧
      Fintype.card (mat2 dep) ≤ K.Q^15 := by
  obtain ⟨h1, h2, h3⟩ := cardBd58 h hs
  have dep131:2*K.Q^14 ≤ K.Q^15 :=
    calc 2*K.Q^14 ≤ K.Q*K.Q^14 := Nat.mul_le_mul_right _ (by linarith [h.hLe_4])
      _ = K.Q^15 := by ring
  exact ⟨h1.trans dep131, h2.trans dep131, h3.trans dep131⟩
omit [DecidableEq ι] [Fintype ι] in
/-- 用trans推出dep35 -/
theorem depBd10 (h:K.AddLevel) (x:DepCarrierCarrier K dep) :
    dep35 K dep x ∈ K.level.sizes ∧ K.real15 ≤ dep35 K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.powLeLog
  have hJA:0 ≤ K.J/(K.Q:ℝ)^12 := div_nonneg h.valPos3.le (h.powBd3 12).le
  have indep38:K.real15 ≤ K.real22 := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.sqrtBdMem.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have:0 ≤ (((y.2:ℕ)+1:ℕ):ℝ)*K.level2 :=
      mul_nonneg (Nat.cast_nonneg _) h.valPos36.le
    exact indep38.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, indep38⟩
    simpa [dep35] using h.sqrtBdMem.2 0 (Nat.zero_le _)
  · exact ⟨h.sqrtBdMem.1, le_rfl⟩
/-- 分类时用和控制arFm8 -/
private theorem addBd581 (o i:ℕ) (j:Fin n) :
    (arFm8 o i j:ℝ) ≤ (if (j:ℕ) = o then (i:ℝ) else 0)+1 := by
  unfold arFm8
  split_ifs <;> simp
/-- 分类时用i+n控制和式 -/
private theorem sumLeAdd_6P2045 (o i:ℕ): ∑ j:Fin n, (arFm8 o i j:ℝ) ≤ i+n :=
  calc ∑ j:Fin n, (arFm8 o i j:ℝ)
      ≤ ∑ j:Fin n, ((if (j:ℕ) = o then (i:ℝ) else 0)+1) :=
        Finset.sum_le_sum fun j _ => addBd581 o i j
    _ = (if o ∈ Finset.range n then (i:ℝ) else 0)+n := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k = o then (i:ℝ)
          else 0) n, Finset.sum_ite_eq']
        simp
    _ ≤ i+n := by split_ifs <;> simp
/-- 以乘3的积约束和式 -/
private theorem sumLePow26 (h:K.AddLevel) {o i:ℕ} (hi:i ≤ K.Q^13+1) :
    ∑ j:Fin n, (arFm8 o i j:ℝ) ≤ 3*(K.Q:ℝ)^13 := by
  have h1 := sumLeAdd_6P2045 (n := n) o i
  have h2:(i:ℝ) ≤ (K.Q:ℝ)^13+1 := by exact_mod_cast hi
  have h3:(K.Q:ℝ) ≤ (K.Q:ℝ)^13 := by
    simpa using h.powBd81 (i := 1) (j := 13) (by norm_num)
  linarith [h.addPosLe2, h.powBd51 13]
/-- 用基数控制和式 -/
private theorem sumLeCard5 {σ:Type} [Fintype σ] (f:σ × Fin n → ℝ≥0) (M:ℝ)
    (h: ∀ y, ∑ j, (f (y, j):ℝ) ≤ M): ∑ x, (f x:ℝ) ≤ Fintype.card σ*M := by
  rw [Fintype.sum_prod_type]
  simpa using Finset.sum_le_sum fun y (_:y ∈ Finset.univ) => h y
omit [DecidableEq ι] [Fintype ι] in
/-- 以乘3的积约束和式 -/
private theorem depLePow10 (h:K.AddLevel) (y:DepCarrier2 K dep) :
    ∑ j, (submatrixDep K dep τ (y, j):ℝ) ≤ 3*(K.Q:ℝ)^13 := by
  by_cases hc:(y.2:ℕ)+1 ≤ dep29 K τ (G.InrD.submatId y.1)
  · simpa only [submatrixDep, hc, ↓reduceIte] using
      sumLePow26 h (Nat.succ_le_of_lt y.2.2)
  · simp [submatrixDep, hc]
omit [DecidableEq ι] [Fintype ι] in
/-- 以乘3的积约束和式 -/
private theorem depLePow11 (h:K.AddLevel) (x:DepCarrierCarrier K dep) :
    ∑ j, (dep61 K dep τ (x, j):ℝ) ≤ 3*(K.Q:ℝ)^13 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact depLePow10 h y
  · exact sumLePow26 h (Nat.zero_le _)
  · simp [dep61]
omit [DecidableEq ι] [Fintype ι] in
/-- 以乘3的积约束和式 -/
private theorem depLePow13 (h:K.AddLevel) (hτ: ∀ l, τ l ≤ 1) (ω:ι → ℝ≥0)
    (x:mat2 dep): ∑ j, (matDep8 K dep τ ω (x, j):ℝ) ≤ 3*(K.Q:ℝ)^13 := by
  rcases x with ⟨β, _ | _⟩
  · simp [matDep8]
  · by_cases hc:ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
    · simpa only [matDep8, hc, ↓reduceIte] using
        sumLePow26 h (powBd1031 (hτ _))
    · simp [matDep8, hc]
/-- 用(K.Q:ℝ)^28控制乘(c:ℝ)的积 -/
private theorem cardLeOne (h:K.AddLevel) {c:ℕ} (hc:c ≤ 2*K.Q^14) :
    (c:ℝ)*(3*(K.Q:ℝ)^13) ≤ (K.Q:ℝ)^28 := by
  have hc':(c:ℝ) ≤ 2*(K.Q:ℝ)^14 := by exact_mod_cast hc
  calc (c:ℝ)*(3*(K.Q:ℝ)^13) ≤ 2*(K.Q:ℝ)^14*(3*(K.Q:ℝ)^13) := by gcongr
    _ = 6*(K.Q:ℝ)^27 := by ring
    _ ≤ K.Q*(K.Q:ℝ)^27 := by gcongr; linarith [h.starPosBdLe]
    _ = (K.Q:ℝ)^28 := by ring
omit [DecidableEq ι] in
/-- 合并求和与二重和的条件 -/
theorem depBd14 (h:K.AddLevel) (hs:DepCardDep K dep τ) :
    ∑ x, (submatrixDep K dep τ x:ℝ) ≤ (K.Q:ℝ)^28 ∧
      ∑ x, (dep61 K dep τ x:ℝ) ≤ (K.Q:ℝ)^28 ∧
      ∀ ω, ∑ x, (matDep8 K dep τ ω x:ℝ) ≤ (K.Q:ℝ)^28 := by
  obtain ⟨hI, hY, hN⟩ := cardBd58 h hs
  exact ⟨(sumLeCard5 _ _ (depLePow10 h)).trans (cardLeOne h hY),
    (sumLeCard5 _ _ (depLePow11 h)).trans (cardLeOne h hI),
    fun ω => (sumLeCard5 _ _ (depLePow13 h hs.hOneBd13 ω)).trans
      (cardLeOne h hN)⟩
/-- 将dep70化为和 -/
private theorem depEqInr3 (y:ι → ℤ) (v:DepCarrierCarrier K dep → ℤ) (β:InrD dep) :
    dep70 K dep y v (.inr (β, false)) =
      v (.inr (β, false))+y (G.InrD.submatId β)*v (.inr (β, true)) := by
  simp [dep70, topBot5]
/-- 逐点，将复合写作G.rkE值 -/
theorem depEqRk (hs:DepCardDep K dep τ) (z:ι → ℤ)
    (v:DepCarrierCarrier K dep → ℤ) :
    dep52 K dep τ z v ∘ matDep6 K dep τ = G.rkE dep z (v ∘ matDep6 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj: ∀ b:InrD dep, matDep6 K dep τ (b, false) = matDep6 K dep τ (β, false) ↔ b = β :=
      fun b => ⟨fun h => by simpa using injDep hs h, fun h => h ▸ rfl⟩
    simp [dep52, topBot5, hinj, G.rkE]
  · have hNeA: ∀ b:InrD dep, matDep6 K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := submatIdEqDep (K := K) hs.hOneBd13 b
      rw [hb]
      exact Sum.inl_ne_inr
    simp [dep52, topBot5, G.rkE, hNeA]
/-- 将dep70值化为v (.inl x) -/
theorem depEqInl5 (y:ι → ℤ) (v:DepCarrierCarrier K dep → ℤ) (x:DepCarrier2 K dep) :
    dep70 K dep y v (.inl x) = v (.inl x) := by
  simp [dep70, topBot5]
/-- 逐点，将复合写作G.rkE值 -/
theorem univEqRk3 (hs:DepCardDep K dep τ) (u:ℤ) (y:ι → ℤ)
    (v:DepCarrierCarrier K dep → ℤ) :
    univA K dep τ u (dep70 K dep y v) ∘ matDep6 K dep τ =
      G.rkE dep (fun l => y l*u^dep29 K τ l) (univA K dep τ u v ∘ matDep6 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hi, hb⟩ := submatIdEqDep (K := K) hs.hOneBd13 β
    simp only [Function.comp_apply, G.rkE, smul_eq_mul, hb, depEqInr5, univA, hi, le_refl,
      ↓reduceIte, Finset.sum_range_succ', zGtSub, depEqInl5, depEqInr3, Nat.sub_zero]
    ring
  · simp [univA, dep70, topBot5, G.rkE]
omit [DecidableEq ι] in
/-- 选取f实现univA等式 -/
theorem univEqInl (hs:DepCardDep K dep τ) (u:ℤ) (β:InrD dep) :
    ∃ f:(DepCarrier2 K dep → ℤ) → ℤ, ∀ v, univA K dep τ u v (matDep6 K dep τ (β, false)) =
      f (v ∘ Sum.inl)+u^dep29 K τ (G.InrD.submatId β)*v (.inr (β, false)) := by
  obtain ⟨i, hi, hb⟩ := submatIdEqDep (K := K) hs.hOneBd13 β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i:ℕ)+1),
    u^((i:ℕ)+1-(k+1))*w (β, Fin.ofNat _ k), fun v => ?_⟩
  simp only [hb, univA, hi, le_refl, ↓reduceIte, Finset.sum_range_succ', zGtSub, Nat.sub_zero,
    Function.comp_apply]
end ExpBd.PrLevels
end
end

/- P.M60317 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
section EqIffTrueEqZero
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {σ:Type} [Fintype σ] [DecidableEq σ]
omit [Fintype σ] in
/-- 分类时用分段式控制绝对值 -/
private theorem minIsLt {κ:ℝ} (hκ:0 ≤ κ) (x y:σ × Fin n) :
    |cardEqT σ n κ x y| ≤ if x.1 = y.1 then (n:ℝ)*κ else 0 := by
  have hm:((min (x.2:ℕ) (y.2:ℕ):ℕ):ℝ)+1 ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_lt x.2.isLt
  unfold cardEqT
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm) hκ
  · simp
/-- 逐项时用积控制extIff2 -/
private theorem sumBd26 (S:PrLog d n) (v:σ × Fin n → ℝ) :
    SADifferentiable.extIff2 S v v ≤ n*S.κ * ∑ α, (∑ j, |v (α, j)|)^2 := by
  calc SADifferentiable.extIff2 S v v = ∑ x, ∑ y, v x*cardEqT σ n S.κ x y*v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n*S.κ) * |v y| else 0) := by
        gcongr with x _ y _
        calc v x*cardEqT σ n S.κ x y*v y ≤ |v x| * |cardEqT σ n S.κ x y| * |v y| := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
          _ ≤ |v x| * (if x.1 = y.1 then (n:ℝ)*S.κ else 0) * |v y| := by
              gcongr; exact minIsLt S.hValueNonneg_3 x y
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n*S.κ) * |v (α, k)| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = n*S.κ * ∑ α, (∑ j, |v (α, j)|)^2 := by
        simp_rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
/-- 用c控制extIffA -/
private theorem cBd8 (S:PrLog d n) (a b:σ × Fin n → ℝ≥0) (B:σ → ℝ) {c:ℝ}
    (hB: ∀ α, ∑ j, |(a (α, j):ℝ)-b (α, j)| ≤ B α) (hc:0 ≤ c)
    (h:n*S.κ * ∑ α, B α^2 ≤ c^2):SADifferentiable.extIffA S a b ≤ c := by
  have hsq: ∑ α, (∑ j, |(a (α, j):ℝ)-b (α, j)|)^2 ≤ ∑ α, B α^2 := by
    gcongr with α; exact hB α
  have hnk:0 ≤ (n:ℝ)*S.κ := mul_nonneg n.cast_nonneg S.hValueNonneg_3
  rw [SADifferentiable.extIffA, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt ((sumBd26 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
end EqIffTrueEqZero
section Weights
variable {n:ℕ}
/-- 用c控制和式 -/
private theorem sumLeC {c:ℝ} (hc:0 ≤ c) (o:ℕ) :
    ∑ j:Fin n, (if (j:ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1:(Finset.univ.filter fun j:Fin n => (j:ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)
/-- 由单调性得∑j,f j≤c+n -/
private theorem sumLeAdd2 {c:ℝ} (hc:0 ≤ c) (o:ℕ) (f:Fin n → ℝ)
    (hf: ∀ j, f j ≤ (if (j:ℕ) = o then c else 0)+1): ∑ j, f j ≤ c+n := by
  calc ∑ j, f j ≤ ∑ j:Fin n, ((if (j:ℕ) = o then c else 0)+1) := by gcongr with j; exact hf j
    _ = (∑ j:Fin n, if (j:ℕ) = o then c else 0)+n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c+n := by gcongr; exact sumLeC hc o
/-- 分类时用和控制arFm8 -/
private theorem addBd711 (o i:ℕ) (j:Fin n) :
    (arFm8 o i j:ℝ) ≤ (if (j:ℕ) = o then (i:ℝ) else 0)+1 := by
  unfold arFm8
  split_ifs <;> simp
/-- 用i+n控制和式 -/
private theorem sumLeAdd_6P2005 (o i:ℕ): ∑ j:Fin n, (arFm8 o i j:ℝ) ≤ i+n :=
  sumLeAdd2 i.cast_nonneg o _ (addBd711 o i)
end Weights
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
/-- 将求和化为Fintype.card β*M^2 -/
private theorem matEqCard5 {β:Type} [Fintype β] (M:ℝ) :
    ∑ x:β × Bool, (if x.2 then M else 0)^2 = Fintype.card β*M^2 := by
  simp [Fintype.sum_prod_type]
/-- 以乘11/10的积约束和 -/
private theorem powBd1204 (h:K.AddLevel) :
    (K.Q:ℝ)^13+K.Q+1 ≤ 11/10*(K.Q:ℝ)^13 := by
  have h1 := h.powBd37 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h1
  linarith [h.leOnePosLe2]
omit [Fintype ι] [DecidableEq ι] in
/-- 分类时用分段式控制权重 -/
private theorem depEqDep {s t:InrD dep → ℝ≥0} (hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β:InrD dep)
    (b:Bool) (j:Fin n) :
    (G.wt dep s t ((β, b), j):ℝ) ≤ if (j:ℕ) = G.InrD.matDep β then 1 else 0 := by
  unfold G.wt
  split_ifs <;> simp [(hst β).1, (hst β).2]
/-- 用积控制extIffA -/
theorem levelLeLam4 (h:K.AddLevel) (hs:DepCardDep K dep τ) :
    SADifferentiable.extIffA K.level (dep32 K dep τ) (dep61 K dep τ) ≤
      7/10*(K.Q:ℝ)^2*K.levelLam := by
  have hc:(Fintype.card (InrD dep):ℝ) ≤ K.Q := by exact_mod_cast hs.hCardBd10
  refine cBd8 K.level _ _
    (Sum.elim (fun _ => 0) fun x:mat2 dep => if x.2 then 0 else (n:ℝ)) ?_
    (by have := h.levelLamPos; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [dep32, dep61]
    · calc ∑ j, |(dep32 K dep τ (.inr (β, false), j):ℝ) -
              dep61 K dep τ (.inr (β, false), j)|
            ≤ ∑ j:Fin n, (1:ℝ) := by
              gcongr with j
              simpa [dep32, dep61] using addBd711 (n := n) (G.InrD.matDep β) 0 j
        _ = _ := by simp
    · simp [dep32, dep61]
  · have hsum: ∑ α:DepCarrierCarrier K dep,
        (Sum.elim (fun _ => (0:ℝ)) (fun x:mat2 dep => if x.2 then 0 else (n:ℝ)) α)^2 =
        Fintype.card (InrD dep)*(n:ℝ)^2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have h4:0 ≤ (K.Q:ℝ)^4*K.levelLam^2 := by positivity
    calc n*K.level.κ*(Fintype.card (InrD dep)*(n:ℝ)^2)
        ≤ (2/5*K.Q*K.levelLam^2)*(K.Q*(K.Q:ℝ)^2) := by
          refine mul_le_mul h.levelLeLam ?_ (by positivity) (by positivity)
          have := h.addPosLe2
          gcongr
      _ ≤ (7/10*(K.Q:ℝ)^2*K.levelLam)^2 := by nlinarith [h4]
/-- 分类估计积的上界 -/
theorem levelLeLam2 (h:K.AddLevel) (hs:DepCardDep K dep τ) :
    K.level2*SADifferentiable.extIffA K.level (dep32 K dep τ) 0 ≤ (K.Q:ℝ)^8 *
        K.levelLam*K.J/2 := by
  have hc:(Fintype.card (InrD dep):ℝ) ≤ K.Q := by exact_mod_cast hs.hCardBd10
  have hM := powBd1204 h
  have hq1Aux:(K.Q:ℝ)^13+1 ≤ 2*(K.Q:ℝ)^13 := by linarith [h.powBd51 13]
  have hgd:SADifferentiable.extIffA K.level (dep32 K dep τ) 0 ≤ (K.Q:ℝ)^21*K.levelLam
      / 2 := by
    refine cBd8 K.level _ _
      (Sum.elim (fun _ => (K.Q:ℝ)^13+K.Q+1) fun _ => 0) ?_
      (by have := h.levelLamPos; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi:((i:ℕ):ℝ) ≤ (K.Q:ℝ)^13 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        calc ∑ j, |(dep32 K dep τ (.inl (β, i), j):ℝ)-(0:ℝ≥0)|
              ≤ ∑ j:Fin n, (arFm8 (G.InrD.matDep β) ((i:ℕ)+1) j:ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [dep32, submatrixDep]
                split_ifs <;> simp
          _ ≤ (((i:ℕ)+1:ℕ):ℝ)+n := sumLeAdd_6P2005 _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [h.addPosLe2]
      · simp [dep32]
    · have hsum: ∑ α:DepCarrierCarrier K dep,
          (Sum.elim (fun _ => (K.Q:ℝ)^13+K.Q+1) (fun _:mat2 dep => (0:ℝ)) α)^2 =
          Fintype.card (InrD dep)*((K.Q:ℝ)^13+1)*((K.Q:ℝ)^13+K.Q+1)^2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod]
      rw [hsum]
      have ideal67:0 ≤ (K.Q:ℝ)^41*K.levelLam^2 := by positivity
      calc n*K.level.κ*(Fintype.card (InrD dep)*((K.Q:ℝ)^13+1) *
            ((K.Q:ℝ)^13+K.Q+1)^2)
          ≤ (2/5*K.Q*K.levelLam^2) *
              (K.Q*(2*(K.Q:ℝ)^13)*(11/10*(K.Q:ℝ)^13)^2) := by
            refine mul_le_mul h.levelLeLam ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((K.Q:ℝ)^21*K.levelLam/2)^2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h.starPosBdLe) ideal67]
  calc K.level2*SADifferentiable.extIffA K.level (dep32 K dep τ) 0
      ≤ K.level2*((K.Q:ℝ)^21*K.levelLam/2) := by
        gcongr; exact h.valPos36.le
    _ = (K.Q:ℝ)^13*K.level2*((K.Q:ℝ)^8*K.levelLam/2) := by ring
    _ = _ := by rw [h.pow81]; ring
/-- 分类时用积控制extIffA -/
theorem levelLeLam3 (h:K.AddLevel) (hs:DepCardDep K dep τ) (ω:ι → ℝ≥0)
    (hω: ∀ l, ω l = τ l ∨ ω l = 0) :
    SADifferentiable.extIffA K.level (matDep8 K dep τ ω) (((K.Q^13:ℕ):ℝ≥0) • G.wt dep 0
        fun β => ω (G.InrD.submatId β)) ≤
      7/10*(K.Q:ℝ)^2*K.levelLam := by
  have hc:(Fintype.card (InrD dep):ℝ) ≤ K.Q := by exact_mod_cast hs.hCardBd10
  refine cBd8 K.level _ _ (fun x:mat2 dep => if x.2 then 2+(n:ℝ) else 0) ?_
    (by have := h.levelLamPos; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [matDep8, G.wt]
    · refine sumLeAdd2 (by norm_num) (G.InrD.matDep β) _ fun j => ?_
      simp only [matDep8, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ:ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
      · obtain ⟨-, -, h1, h2⟩ := oneLePow4 hs (G.InrD.submatId β)
        by_cases hj:(j:ℕ) = G.InrD.matDep β
        · simp only [hτ, hj, arFm8, ↓reduceIte]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, arFm8, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [matEqCard5]
    have h4:0 ≤ (K.Q:ℝ)^4*K.levelLam^2 := by positivity
    have hn2:2+(n:ℝ) ≤ 11/10*K.Q := by linarith [h.addPosLe2, h.starPosBdLe]
    calc n*K.level.κ*(Fintype.card (InrD dep)*(2+(n:ℝ))^2)
        ≤ (2/5*K.Q*K.levelLam^2)*(K.Q*(11/10*(K.Q:ℝ))^2) := by
          refine mul_le_mul h.levelLeLam ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7/10*(K.Q:ℝ)^2*K.levelLam)^2 := by nlinarith [h4]
/-- 合并积与求和的条件 -/
theorem depLeLam (h:K.AddLevel) (hs:DepCardDep K dep τ) (N:ℕ) (s t:InrD dep → ℝ≥0)
    (hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    SADifferentiable.extIffA K.level ((N:ℝ≥0) • G.wt dep s t) 0 ≤ N*(9/10*K.Q*K.levelLam)
        ∧
      ∑ x, (G.wt (n := n) dep s t x:ℝ) ≤ 2*K.Q := by
  have hc:(Fintype.card (InrD dep):ℝ) ≤ K.Q := by exact_mod_cast hs.hCardBd10
  have hcard: ∑ _x:mat2 dep, (1:ℝ) = 2*Fintype.card (InrD dep) := by
    simp [Fintype.card_prod]
    ring
  constructor
  · refine cBd8 K.level _ _ (fun _:mat2 dep => (N:ℝ)) ?_
      (by have := h.levelLamPos; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N:ℝ≥0) • G.wt dep s t) ((β, b), j):ℝ)-(0:ℝ≥0)|
            ≤ ∑ j:Fin n, (N:ℝ)*(if (j:ℕ) = G.InrD.matDep β then 1 else 0) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              gcongr
              exact depEqDep hst β b j
        _ ≤ N := by simpa using sumLeC (n := n) N.cast_nonneg (G.InrD.matDep β)
    · have hsum: ∑ _x:mat2 dep, (N:ℝ)^2 = 2*Fintype.card (InrD dep)*(N:ℝ)^2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hsum]
      have h2:0 ≤ (N:ℝ)^2*(K.Q:ℝ)^2*K.levelLam^2 := by positivity
      calc n*K.level.κ*(2*Fintype.card (InrD dep)*(N:ℝ)^2)
          ≤ (2/5*K.Q*K.levelLam^2)*(2*K.Q*(N:ℝ)^2) := by
            refine mul_le_mul h.levelLeLam ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((N:ℝ)*(9/10*K.Q*K.levelLam))^2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x:ℝ)
          = ∑ α:mat2 dep, ∑ j:Fin n, (G.wt dep s t (α, j):ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α:mat2 dep, (1:ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => depEqDep hst α.1 α.2 j).trans
            (sumLeC zero_le_one _)
      _ = 2*Fintype.card (InrD dep) := hcard
      _ ≤ 2*K.Q := by linarith
end ExpBd.PrLevels
end
end

/- P.M15248 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
/-- 用外延性证ZMod为单位 -/
private theorem isUnitMod7 {P q:Nat.Primes} (h:P ≠ q) (n:ℕ) :
    IsUnit ((q:ℕ):ZMod ((P:ℕ)^n)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right n <|
    (Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)
/-- 逐点核对moveVar的等式 -/
private theorem loc31 {Γ:Type} (g h:sgEquiv) (X:MSS → Γ) :
    moveVar (g*h*g⁻¹) (moveVar g X) = moveVar g (moveVar h X) := by
  funext ω
  change X (g.1.symm ((g*h*g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
section ValFilter
variable {ι:Type} {dep:ι → ℕ} {N q:ℕ}
/-- 用和定义matDep15 -/
private def matDep15 (u c:ι → ZMod N):(mat2 dep → ZMod N) →+ (mat2 dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false)+c (G.InrD.submatId β)*v (β, true)
    | (β, true) => u (G.InrD.submatId β)*v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring
/-- 逐点证matDep15为满射 -/
private theorem surjDep2 (u c:ι → ZMod N) (hu: ∀ l, IsUnit (u l)) :
    Function.Surjective (matDep15 (dep := dep) u c) := by
  intro w
  let x:InrD dep → ZMod N := fun β => ((hu (G.InrD.submatId β)).unit⁻¹:(ZMod N)ˣ)*w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false)-c (G.InrD.submatId β)*x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false)-c (G.InrD.submatId β)*x β+c (G.InrD.submatId β)*x β = w (β, false)
    ring
  · change u (G.InrD.submatId β)*(_*w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]
/-- 逐点，把matDep9化为matDep15 -/
private theorem matDepE7 (PrimrecConstCondition:ι → ℕ) (z:ι → ℤ)
    (E:mat2 dep → MSS → ZMod N) (ω:MSS) :
    (fun α => matDep9 q PrimrecConstCondition z E α ω) =
      matDep15 (fun l => (q:ZMod N)^PrimrecConstCondition l) (fun l => (z l:ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl
end ValFilter
/-- 由add_apply推得locRk -/
theorem locRk {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι]
    [DecidableEq ι] (S:PrLog d n) {dep:ι → ℕ} {F:mat2 dep → sm63} {z:ι → ℤ}
    {g:sgEquiv} {y:A.M.F} {e p p' m:ℝ} (hF: ∀ α, Loc (F α))
    (hoff:ExpBdH (sm91 g F) (G.rkE dep z F) p')
    (hy:DependsRenaming.NatDeg2 S F y e (p+p') m):DependsRenaming.NatDeg2 S F (g⁻¹ • y) e p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, zAddBd, locZMod2, zModF, -⟩ :=
      smMes
  obtain ⟨B, hB, hP⟩ := hy
  refine ⟨B, hB, fun P hPW logHt8 E hE => ?_⟩
  let N := (P:ℕ)^n
  have hgEAux := zAddBd _ (sm91 g F) (G.rkE dep z F) _ p p' (locZMod2 _ F E p hE hF g) hoff
  let Φ := matDep15 (dep := dep) (N := N) (fun _ => 1) fun l => ((-z l:ℤ):ZMod N)
  have hcast: ∀ ω, Φ (fun α => ((G.rkE dep z F α ω:ℤ):ZMod N)) =
      fun α => ((F α ω:ℤ):ZMod N) := by
    intro ω
    funext ⟨β, b⟩
    cases b
    · change (((F (β, false)+z (G.InrD.submatId β) • F (β, true)) ω:ℤ):ZMod N) +
          ((-z (G.InrD.submatId β):ℤ):ZMod N)*((F (β, true) ω:ℤ):ZMod N) =
        ((F (β, false) ω:ℤ):ZMod N)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P hPW logHt8 _ <|
    zModF _ (G.rkE dep z F) (fun α => moveVar g (E α)) (p+p') F Φ hgEAux
      (surjDep2 _ _ fun _ => isUnit_one) hcast
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk:(g*h*g⁻¹) • w = w := hw _ fun β => funext fun ω =>
      congrArg (fun v => Φ v β) <| funext fun α =>
        congrFun ((loc31 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
    rw [← mul_smul, show h*g⁻¹ = g⁻¹*(g*h*g⁻¹) by group, mul_smul, hk]
  · rwa [show A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y from AGG.res5 P g⁻¹ y,
      dist_smul]
section Frame
variable {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {N q:ℕ} [NeZero N]
/-- 用matDepE7推出LocU -/
theorem depModGt (PrimrecConstCondition:ι → ℕ) (z:ι → ℤ) (E:mat2 dep → MSS → ZMod N)
    (hq:IsUnit (q:ZMod N)) (hE:LocU fun ω α => E α ω) :
    LocU fun ω α => matDep9 q PrimrecConstCondition z E α ω := by
  have hs := surjDep2 (dep := dep) (fun l => (q:ZMod N)^PrimrecConstCondition l)
    (fun l => (z l:ZMod N)) fun l => hq.pow _
  convert hE.comp (ResGeo.cardEqSubtype _ hs) using 1
  funext ω
  exact matDepE7 PrimrecConstCondition z E ω
omit [DecidableEq ι] [Fintype ι] in
omit [NeZero N] in
/-- 逐点，把G.rkE化为matDep9 -/
theorem rk17 (PrimrecConstCondition:ι → ℕ) (z:ι → ℤ) (E:mat2 dep → MSS → ZMod N)
    (_hq:IsUnit (q:ZMod N)) (y:ι → ZMod N) (hy: ∀ l, (q:ZMod N)^PrimrecConstCondition l*y l = z l) :
    G.rkE dep y (matDep9 q PrimrecConstCondition 0 E) = matDep9 q PrimrecConstCondition z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω+((0:ι → ℤ) (G.InrD.submatId β):ZMod N)*E (β, true) ω +
        y (G.InrD.submatId β)*((q:ZMod N)^PrimrecConstCondition (G.InrD.submatId β)*E (β, true) ω) =
      E (β, false) ω+(z (G.InrD.submatId β):ZMod N)*E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl
end Frame
namespace DepPrimesDep
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} (a:DepPrimesDep K dep τ)
/-- 构造LevelEquiv所需映射 -/
theorem levelIsExact (z:ι → ℤ) (s t:InrD dep → ℝ≥0) (b:ℝ) :
    a.LevelEquiv (a.primesMat z s t b) := by
  intro P hP real31 E hE h hh
  have hF := depModGt a.natural13 z E (isUnitMod7 real31 n) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix:(fun α => moveVar h (matDep9 a.q a.natural13 z E α)) =
      matDep9 a.q a.natural13 z E := by
    funext ⟨β, b⟩ ω
    cases b
    · change moveVar h (E (β, false)) ω+_*moveVar h (E (β, true)) ω =
        E (β, false) ω+_*E (β, true) ω
      rw [hh, hh]
    · change _*moveVar h (E (β, true)) ω = _*E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.hResE P (matDep9 a.q a.natural13 z E) (G.wt dep s t)).step b) =
    (K.level.hResE P (matDep9 a.q a.natural13 z E) (G.wt dep s t)).step b
  rw [← GsGeo.stepEqAct, ← GsGeo.arLeftMat, hz.zMod_5 _ _ h hF, hfix]
/-- 用hU推出a.LevelEquiv -/
theorem evalGt22 {α:Type} (U:α → primesSm A n (mat2 dep)) (x:sm6 α)
    (hU: ∀ i, a.LevelEquiv (U i)) :
    a.LevelEquiv fun P E => x.eval fun i => U i P E := by
  intro P hP real31 E hE h hh
  induction x with
  | atom i => exact hU i P hP real31 E hE h hh
  | sup x y ihx ihy => exact (SMS.Hom.appE3 _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (SMS.Hom.appE _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)
end DepPrimesDep
end ExpBd.PrLevels
end
end

/- P.M88351 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 逐点，把matDep9化为积 -/
private theorem unitE {ι:Type} {dep:ι → ℕ} {N q:ℕ}
    (hq:IsUnit (q:ZMod N)) (PrimrecConstCondition:ι → ℕ) (z:ι → ℤ) (E:mat2 dep → MSS → ZMod N) :
    matDep9 q PrimrecConstCondition z E = fun α ω =>
      ((if α.2 then hq.unit^PrimrecConstCondition (G.InrD.submatId α.1) else 1:(ZMod N)ˣ):ZMod N) *
        G.matDep7 (dep := dep) (fun l => (z l:ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [matDep9, G.matDep7, G.rkE]
/-- 用两项之差控制RLat.rkDist -/
private theorem stepBd17 {L:Type*} [CRL L] (w:L2F L) (x x':ℝ) :
    RLat.rkDist (w.step x) (w.step x') ≤ |RLat.val (w.step x)-RLat.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [RLat.supInfCommEq, RLat.subE3 (w.anti h)]
    exact le_abs_self _
  · rw [RLat.subE3 (w.anti h), abs_sub_comm]
    exact le_abs_self _
/-- 由单调性得8/Q^34+4/Q^35≤1/Q^32 -/
private theorem powBd1143 (Q:ℝ) (hQ:100 ≤ Q) :
    8/Q^34+4/Q^35 ≤ 1/Q^32 := by
  have h0:0 < Q := by linarith
  have hPowBd80:8*Q+4 ≤ Q^3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) h0.le]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc (8*Q^35+Q^34*4)*Q^32 = (8*Q+4)*Q^66 := by ring
    _ ≤ Q^3*Q^66 := by gcongr
    _ = 1*(Q^34*Q^35) := by ring
namespace DepPrimesDep
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} (a:DepPrimesDep K dep τ)
/-- 分类时用基数和控制κ/4 -/
private theorem sumBd64 (hs:DepCardDep K dep τ) {κ:ℝ} (hκ:0 ≤ κ)
    {s t:InrD dep → ℝ≥0} (hw:Dep13 s t) :
    κ/4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x:ℝ)*cardEqT (mat2 dep) n κ x y*G.wt dep s t y := by
  have hnn: ∀ x y, 0 ≤ (G.wt (n := n) dep s t x:ℝ)*cardEqT (mat2 dep) n κ x y*G.wt dep s t y :=
    fun x y => by
      have:0 ≤ cardEqT (mat2 dep) n κ x y := by unfold cardEqT; split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.nBd2 (fun l => (hs.hDepPos_2 l).2) β
  obtain ⟨x₀, hx₀, hg⟩: ∃ x₀:mat2 dep × Fin n, 1/2 ≤ G.wt (n := n) dep s t x₀ ∧
      κ ≤ cardEqT (mat2 dep) n κ x₀ x₀ := by
    have hg: ∀ b, κ ≤ cardEqT (mat2 dep) n κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [cardEqT]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx:(1/2:ℝ) ≤ G.wt (n := n) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]
set_option maxRecDepth 4096 in
/-- 用trans推出a.HasFderiv -/
theorem stepLam (h:K.AddLevel) (hs:DepCardDep K dep τ) (N c:ℕ) (z:ι → ℤ)
    (s t:InrD dep → ℝ≥0) (y:A.M.F) (l:ℤ) (b δ:ℝ) (hN:0 < N) (hw:Dep13 s t)
    (hy:K.LevelH (G.rkE dep z a.frame) ((N:ℝ≥0) • G.wt dep s t) y (N*K.logRk3 52) 90 c)
    (hl: |(l:ℝ)/N-b| ≤ δ) :
    a.HasFderiv (y.step l) (a.primesMat z s t b) (1/(K.Q:ℝ)^32+2*δ/K.levelLam)
      (c+2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := smMes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, card125, hNV, -, real33⟩ := AtomNonneg.atomNonpos
  obtain ⟨hyA3, B, hB, hT⟩ := hy
  obtain ⟨hWEqPoly, hdegAux⟩ := hyA3.polyE2 h l
  have hlam := h.levelLamPos
  refine ⟨hWEqPoly, ?_, insert a.q B, ?_, fun P hP logHt8 => ?_⟩
  · have hmarkedA:(100:ℝ) ≤ K.D₀ := by
      have := h.powBd37 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.powBd9.trans h.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card:ℝ) ≤ B.card+1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c*K.μ+1 := by linarith
      _ ≤ ((c+2:ℕ):ℝ)*K.μ := by push_cast; nlinarith [h.oneBd22]
  rw [Finset.mem_insert, not_or] at logHt8
  refine ⟨logHt8.1, fun E hE => ?_⟩
  set E':mat2 dep → MSS → ZMod ((P:ℕ)^n) :=
    fun α ω => G.matDep7 (dep := dep) (fun l => (z l:ZMod ((P:ℕ)^n))) (fun α => E α ω) α
  have hEImpl:ZMod2 ((P:ℕ)^n) (G.rkE dep z a.frame) E' (90*K.π) :=
    hH _ a.frame E _ (G.rkE dep z a.frame) (G.matDep7 fun l => (z l:ZMod ((P:ℕ)^n))) hE
      (G.surjDep _) fun ω => by
        funext ⟨β, b⟩
        cases b <;> simp [G.matDep7, G.rkE]
  have hdy :
      dist (A.reduceFil P y) (K.level.matNeZero P E' ((N:ℝ≥0) • G.wt dep s t)) ≤ N*K.logRk3 52 :=
    hT P hP logHt8.2 E' (by exact_mod_cast hEImpl)
  have hq:IsUnit ((a.q:ℕ):ZMod ((P:ℕ)^n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => logHt8.1 (Subtype.ext e.symm)
  have hDifferentiableAtE:LocU fun ω α => matDep9 (a.q:ℕ) a.natural13 z E α ω :=
    depModGt _ z E hq hE.1
  have hunit:K.level.matNeZero P (matDep9 (a.q:ℕ) a.natural13 z E) (G.wt dep s t) =
      K.level.matNeZero P E' (G.wt dep s t) := by
    rw [unitE hq]
    exact K.level.carrier11 P hP E' _ _ hEImpl.1
  set w := K.level.hResE P (matDep9 (a.q:ℕ) a.natural13 z E) (G.wt dep s t)
  have valuationAlgebraMap_5:dist w (K.level.matNeZero P E' (G.wt dep s t)) ≤
      K.level.srScale * ∑ x, (G.wt (n := n) dep s t x:ℝ) := by
    rw [← hunit]
    exact K.level.carrier10 P hP _ _ hDifferentiableAtE
  have inlInr:(N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNpos:(0:ℝ≥0) < N := by exact_mod_cast hN
  set y':A.M.F := (N:ℝ≥0)⁻¹ • y with dep148
  have hzs:K.level.matNeZero P E' (G.wt dep s t) =
      (N:ℝ≥0)⁻¹ • K.level.matNeZero P E' ((N:ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.lam16 P hP).smul E' _ _ hEImpl.1, inv_smul_smul₀ hNpos.ne']
  have hd1Aux:dist (A.reduceFil P y') (K.level.matNeZero P E' (G.wt dep s t)) ≤ K.logRk3 52 := by
    rw [hzs, dep148, AGG.resE, RMA.distE]
    calc (((N:ℝ≥0)⁻¹:ℝ≥0):ℝ)*dist (A.reduceFil P y) (K.level.matNeZero P E' ((N:ℝ≥0) • G.wt dep s
        t))
        ≤ (((N:ℝ≥0)⁻¹:ℝ≥0):ℝ)*(N*K.logRk3 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.logRk3 52 := by push_cast; field_simp
  set e := K.logRk3 52+K.level.srScale * ∑ x, (G.wt (n := n) dep s t x:ℝ) with hedef
  have hd2Aux:dist (A.reduceFil P y') w ≤ e := by
    linarith [dist_triangle (A.reduceFil P y') (K.level.matNeZero P E' (G.wt dep s t)) w, dist_comm w
      (K.level.matNeZero P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm:w.rankMes = ProbabilityTheory.gaussianReal 0 (radius w^2).toNNReal :=
    hex.normal _ _ hDifferentiableAtE
  set v:ℝ≥0 := (radius w^2).toNNReal with hvdef
  obtain ⟨hκ₁, hκ₂, -⟩ := h.toFunToLex
  have hvAux:K.levelLam^2/12 ≤ (v:ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have transvection6:radius w^2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x:ℝ) *
        cardEqT (mat2 dep) n K.level.κ' x y*G.wt dep s t y := by
      rw [← RMA.matEqPow]
      exact hz.gram _ _ _ hDifferentiableAtE
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), transvection6]
    linarith [sumBd64 hs (K.level.hValueNonneg_3.trans hκ₂) hw]
  have hv0Aux:(0:ℝ) < v := lt_of_lt_of_le (by positivity) hvAux
  have hValEqZeroLtIff3:0 < v := by exact_mod_cast hv0Aux
  have hsq:K.levelLam/2 ≤ Real.sqrt v*Real.sqrt (2*Real.pi) := by
    rw [← Real.sqrt_mul hv0Aux.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have hSqrtEqSqrtNonneg:K.levelLam/2 ≤ Real.sqrt (2*Real.pi*v) := by
    rwa [mul_comm (2*Real.pi), Real.sqrt_mul hv0Aux.le]
  have hstepA:y'.step ((l:ℝ)/N) = y.step l := by
    rw [dep148, L2F.stepBd (inv_ne_zero hNpos.ne')]
    congr 1
    push_cast
    field_simp
  have hr := h.logRkPos 35
  have hR := real33 A P y' w v e (K.logRk3 35) ((l:ℝ)/N) hValEqZeroLtIff3 hr hnorm hd2Aux
  rw [hstepA] at hR
  have hshift:RLat.rkDist (w.step ((l:ℝ)/N)) (w.step b) ≤ 2*δ/K.levelLam := by
    refine (stepBd17 w _ _).trans ?_
    rw [hNV _ w v hValEqZeroLtIff3 hnorm, hNV _ w v hValEqZeroLtIff3 hnorm]
    refine (card125 _ _ _ (Real.sqrt_pos.2 hv0Aux)).trans ?_
    have hδ:0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ, mul_le_mul_of_nonneg_right hl hlam.le]
  have he:e ≤ 2*K.logRk3 52 := by
    have hENNRealGt := (depLeLam h hs 1 s t hw.1).2
    have relIdx2:100*K.logRk3 60 ≤ K.logRk3 52 := h.logRkBd (by norm_num)
    have hX:K.level.srScale*(K.Q:ℝ) ≤ K.logRk3 60 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith [h.leOnePosLe2]) h.hLevelNonneg.1) h.hLevelNonneg.2
    have := mul_le_mul_of_nonneg_left hENNRealGt h.hLevelNonneg.1
    rw [hedef]
    linarith [(h.logRkPos 60).le]
  have infPlace41:e/K.logRk3 35 ≤ 2/(K.Q:ℝ)^17 := by
    rw [div_le_div_iff₀ hr (h.powBd3 17)]
    have := h.logRkE (a := 17) (i := 35) (j := 52) rfl
    linarith [mul_le_mul_of_nonneg_right he (h.powBd3 17).le]
  have hsq2:2*(e/K.logRk3 35)^2 ≤ 8/(K.Q:ℝ)^34 := by
    have he0:0 ≤ e/K.logRk3 35 := div_nonneg (dist_nonneg.trans hd2Aux) hr.le
    have h1 := pow_le_pow_left₀ he0 infPlace41 2
    rw [show (2/(K.Q:ℝ)^17)^2 = 4/(K.Q:ℝ)^34 by rw [div_pow, ← pow_mul]; norm_num]
      at h1
    rw [show 8/(K.Q:ℝ)^34 = 2*(4/(K.Q:ℝ)^34) by ring]
    linarith
  have hradAux:2*K.logRk3 35/Real.sqrt (2*Real.pi*v) ≤ 4/(K.Q:ℝ)^35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hSqrtEqSqrtNonneg) (h.powBd3 35)]
    have := h.logRkE (a := 35) (i := 0) (j := 35) rfl
    rw [LevelLevel.logEqLam2] at this
    linarith
  have finsuppSingle_53 := powBd1143 (K.Q:ℝ) h.starPosBdLe
  calc RLat.rkDist (A.red P (y.step l)) (w.step b)
      ≤ RLat.rkDist (A.red P (y.step l)) (w.step ((l:ℝ)/N)) +
          RLat.rkDist (w.step ((l:ℝ)/N)) (w.step b) := RLat.relBd4 _ _ _
    _ ≤ 1/(K.Q:ℝ)^32+2*δ/K.levelLam := by linarith
end DepPrimesDep
end ExpBd.PrLevels
end
end

/- P.M51449 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.DependsRenaming
open APF APF.Ultralimits RMA
/-- 选取函数E满足ZMod2 -/
theorem exDisjointRenaming (hV:SmDisjoint):NeZeroSm13 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarVar, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p ratFunc_84 disjoint23 dist12
  obtain ⟨⟨J, hJA⟩, -⟩ := dist12.1
  obtain ⟨g, K, hK, hex⟩ := ResGeo.exDisjoint (J \ I') (I ∪ I')
  obtain ⟨-, hKI, hRenaming_2⟩:Disjoint K (J \ I') ∧ Disjoint K I ∧ Disjoint K I' := by
    simpa [Finset.disjoint_union_right] using hK
  have hfix:sm91 g V = V := funext fun α =>
    ResGeo.Renaming.zId2 (ResGeo.EquivPermH.renaming hex).1
      (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hRenaming_2⟩) (ratFunc_84 α)
  have submoduleZMod_124 := hVarVar q V E₀ p dist12 (fun α => ⟨I', ratFunc_84 α⟩) g
  rw [hfix] at submoduleZMod_124
  refine ⟨fun α => moveVar g (E₀ α), submoduleZMod_124, ?_⟩
  have hJ':DependsOn (fun ω α => E₀ α ω) ((J ∩ I' ∪ J \ I':Finset MAI):Set MAI) := by
    rwa [Finset.union_comm, Finset.sdiff_union_inter]
  have hJdAux:Disjoint (J ∩ I') (J \ I' ∪ K) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_sdiff_inter J I').symm, (hRenaming_2.mono_right Finset.inter_subset_right).symm⟩
  refine ResGeo.indepA (ResGeo.EquivPermH.dependsOn4 hex hJdAux hJ')
    (ResGeo.ILeSqLe.dependsSz I) ?_
  exact Finset.disjoint_union_left.2
    ⟨disjoint23.symm.mono_left Finset.inter_subset_right, hKI⟩
/-- 推出SmRes S I (g⁻¹•y) e (m+m') -/
theorem leRflMod (hW:MaxCard2):SgEquiv4 := by
  obtain ⟨-, -, -, -, -, -, -, primesH5, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine primesH5 S (m+m') (m+m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P-⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P:ℕ)^n), fun ω α => moveVar g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT:moveVar (g*h*g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc moveVar (g*h*g⁻¹) (fun ω α => E α ω)
          = moveVar g (moveVar h (moveVar g⁻¹ (fun ω α => E α ω))) := rfl
        _ = moveVar (g*g⁻¹) (fun ω α => E α ω) := congrArg (moveVar g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g*h*g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr:A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y := AGG.res5 P g⁻¹ y
    rw [hr, dist_smul]
    exact hd
/-- 推出NatDeg2 S F y e' p' m' -/
theorem sm9 (hW:MaxCard2):Sm24 := by
  obtain ⟨-, -, -, -, -, -, -, primesH5, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine primesH5 S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩
end ExpBd.DependsRenaming
end
end
