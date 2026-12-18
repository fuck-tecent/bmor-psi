import Conjectures.Goldbach.AlreadRationalRadical.LiftedHyperplaneModels

/-! 比较交与并对应的商空间大小，并分析模素数集合上的多项式约束。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M46990 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
section PlaceSumIdentityCondition
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ}
open Classical in
/-- 按条件分段定义suppMonomialD3 -/
def suppMonomialD3 [Infinite K] (hM:M.mass = 1) (N:Fin k → OnePoint K) (z:Fin k → M.F) (s:K × K):M.F :=
  if h: ∃ D:BinFm.Data M k, (∀ v, D.g v = BinFm.toZeroMat (N v)) ∧ D.z = z then (h.choose.h hM).fiber s else 0
open Classical in
/-- 通过frobLim构造evalE7 -/
def evalE7 [Infinite K] (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N:Fin k → OnePoint K) (z:Fin k → M.F)
    (s:OnePoint K):M.F :=
  ResGeo.frobLim p (Finset.univ.image N) (Function.extend N z 0) s
/-- 用数乘定义lab -/
def lab (W:GsGeo K) (l:ℝ≥0) {Γ:Type} (Z:MSS → Γ):W.M.F := l • W.F (PathP.F (Setoid.ker Z))
end PlaceSumIdentityCondition
variable {p:ℕ} [Fact p.Prime] [NeZero p]
/-- 用代数映射定义oneCl -/
def oneCl (s:ZMod p):OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
/-- 取zMod32为x.val:ZMod p -/
def zMod32 {n:ℕ} (x:ZMod (p^n)):ZMod p := (x.val:ZMod p)
/-- 定义实值泛函BotCases -/
def BotCases (W:ResGeo.ResGG p) (n:ℕ):Type 1 :=
  ∀ {σ:Type} [Fintype σ], (σ → MSS → ZMod (p^n)) → (σ × Fin n → ℝ≥0) → W.M.F
/-- 要求SmOnePt含和及smul -/
structure SmOnePt {W:ResGeo.ResGG p} {n:ℕ} (ζ:BotCases W n) (κ κ₁:ℝ) (l:ℝ≥0):Prop where
  add: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a b,
    LocU (fun ω α => E α ω) → ζ E (a+b) = (APF.RMA.box (ζ E a) (ζ E b))
  smul: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) (t:ℝ≥0) a,
    LocU (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a b, LocU (fun ω α => E α ω) →
    RMA.cPair (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x:ℝ)*cardEqT σ n κ x y*b y
  sub: ∀ {σ τ:Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E:σ → MSS → ZMod (p^n)) (i:τ ↪ σ) a,
    LocU (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  zMod_5: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a (g:sgEquiv),
    LocU (fun ω α => E α ω) → g • ζ E a = ζ (fun α => moveVar g (E α)) a
  mvPDvdEval: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a (α γ:σ) (β χ:ZMod (p^n)),
    α ≠ γ → IsUnit β → LocU (fun ω α => E α ω) → (∀ m, subMemL (fun j => a (α, j)) m ≤ subMemL (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β*E α ω+χ*E γ ω) a = ζ E a
  submoduleZMod_22: ∀ {Δ:Type} (E:MSS → ZMod (p^n)) (Z:MSS → Δ) (f:Δ → ZMod (p^n)) a, LocU E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    (APF.RMA.box (ζ (fun _:Unit => fun ω => E ω+f (Z ω)) a) (lab W l Z)) = (APF.RMA.box (ζ (fun _:Unit => E) a) (lab W l Z))
  mod: ∀ (E E':MSS → ZMod (p^n)) a, LocU E → LocU E' →
    dist (ζ (fun _:Unit => E) a) (ζ (fun _:Unit => E') a) ≤
      4*(l * ∑ j, a ((), j)) * √(ResGeo.H fun ω => E ω-E' ω)
  submoduleZMod_45: ∀ {Δ:Type} (E:MSS → ZMod (p^n)) (Z:MSS → Δ) a, LocU E → Indep E Z →
    RMA.cPair (ζ (fun _:Unit => E) a) (lab W 1 fun ω => (E ω, Z ω)) = eNNRealLeMetric n κ₁ fun j => a ((), j)
  yMembership: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a,
    LocU (fun ω α => E α ω) → ResGeo.StepSub W (ζ E a)
  prod: ∀ {σ Δ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) (Z:MSS → Δ) a b
    (y y':W.M.F), LocU (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → ResGeo.SmComb W Z y → ResGeo.SmComb W Z y' →
    dist (APF.RMA.box (ζ E a) y) (APF.RMA.box (ζ E b) y')^2 = dist (ζ E a) (ζ E b)^2+dist y y'^2
  mean: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a,
    LocU (fun ω α => E α ω) → (ζ E a).mom1 = 0
  tail: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a (A:ℝ≥0),
    LocU (fun ω α => E α ω) → (A*dist (ζ E a) ((ζ E a).truncate A))^2 ≤ 3*RMA.radius (ζ E a)^4
/-- 用RMA.cPair控制差 -/
def Ar5 {W:ResGeo.ResGG p} {n:ℕ} (ζ:BotCases W n) (κ:ℝ) {σ:Type} [Fintype σ] [DecidableEq σ] (α γ:σ)
    (a:σ × Fin n → ℝ≥0) (k:ℕ) (e:ℝ):Prop :=
  ∀ (E:σ → MSS → ZMod (p^n)) (N:Fin k → ZMod (p^n)) (β χ:ZMod (p^n)) (s:ZMod p),
    LocU (fun ω α => E α ω) → Function.Injective (fun v => zMod32 (N v)) → IsUnit β → s*zMod32 β = zMod32 χ →
    k*RMA.radius (ζ E a)^2-(eNNRealLeMetric n κ (fun j => a (α, j))-eNNRealLeMetric n κ fun j => a (γ, j))-e ≤
      RMA.cPair (evalE7 p (fun v => oneCl (zMod32 (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω+N v*E γ ω) a) (oneCl s))
        (ζ (Function.update E α fun ω => β*E α ω+χ*E γ ω) a)
/-- 用积定义limNe -/
def limNe {W:ResGeo.ResGG p} {n η Λ} (𝒥:ResGeo.ExpSr W n η Λ):BotCases W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2)*(ResGeo.lo η q.2.1).toNNReal
end APF.Ultralimits
end
end

/- P.M91281 -/
section
open scoped NNReal BigOperators
namespace APF.Ultralimits.IsBigAsymptotics
open RMA
/-- 给出素数误差条件 -/
def only {σ:Type} (α:σ):Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
/-- 按定义得only α u=α -/
@[simp] theorem shortEq {σ:Type} (α:σ) (u:Unit):only α u = α := rfl
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGeo.ResGG p} {n:ℕ} {ζ:BotCases W n} {κ κ₁:ℝ} {l:ℝ≥0}
  (h:SmOnePt ζ κ κ₁ l) {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → ZMod (p^n)}
  (hE:LocU fun ω α => E α ω)
include h hE
/-- 逐点核对ζ的等式 -/
theorem single23 (q:σ × Fin n) (t:ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have off: ∀ r:σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t:σ × Fin n → ℝ≥0) r = 0 :=
    fun r hr => by rw [Pi.single_eq_of_ne fun e => hr ⟨(), congrArg Prod.fst e.symm⟩]
  rw [h.sub E (only q.1) _ hE off]
  congr 1
  funext r
  simp [Pi.single_apply, Prod.ext_iff]
end APF.Ultralimits.IsBigAsymptotics
end

/- P.M36592 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.CombToNNRealThry
open RMA ResGeo
section Windows
variable {η x:ℝ}
/-- 线性组合得0<lo η x -/
theorem valPos9 (hη:η < 1/4) (hx:0 < x):0 < lo η x := mul_pos hx (by linarith)
/-- 线性组合得lo η x≤hiEnd η x -/
theorem mulLeNonnegLeftLe (hη:0 < η) (hx:0 < x):lo η x ≤ hiEnd η x := mul_le_mul_of_nonneg_left (by linarith) hx.le
/-- 线性组合得0≤winMass η -/
theorem valNonneg31 (hη:0 < η) (existsCongr:η < 1/4):0 ≤ winMass η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
/-- 改写得Real.exp (winMass η)≤1+η -/
theorem expLeAdd2 (hη:0 < η) (existsCongr:η < 1/4):Real.exp (winMass η) ≤ 1+η := by
  rw [winMass, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith
/-- 线性组合得winMass η≤1 -/
theorem oneBd72 (hη:0 < η) (existsCongr:η < 1/4):winMass η ≤ 1 := by
  linarith [Real.add_one_le_exp (winMass η), expLeAdd2 hη existsCongr]
/-- 以乘(1+η)的积约束差 -/
theorem subLeAdd4 (hη:0 < η) (existsCongr:η < 1/4) (hx:0 < x) :
    hiEnd η x-lo η x ≤ (1+η)*lo η x*winMass η := by
  have hl := valPos9 existsCongr hx
  have hw := valNonneg31 hη existsCongr
  have ratio:hiEnd η x = lo η x*Real.exp (winMass η) := by
    rw [winMass, Real.exp_log (div_pos (by linarith) (by linarith)), lo, hiEnd, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv:Real.exp (winMass η)-1 ≤ Real.exp (winMass η)*winMass η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-winMass η)) (Real.exp_pos (winMass η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (expLeAdd2 hη existsCongr) hw
  rw [ratio]
  nlinarith
end Windows
/-- 用幂的积分控制幂 -/
theorem distLeInt {L:Type*} [CRL L] (x:L2F L) (A:ℝ≥0)
    (int:Integrable (fun t:ℝ => t^(2*2)) x.rankMes) :
    (A*dist x (x.truncate A))^2 ≤ ∫ t, t^(2*2) ∂x.rankMes := by
  rw [mul_pow, L2F.distEqMax, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA:(0:ℝ) ≤ A := A.2
  have h:A*max (|t| - A) 0 ≤ t^2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0:0 ≤ A*max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2
variable {n:ℕ} {η:ℝ} {Λ:Finset ℝ} {σ:Type}
/-- 用积定义cardBd -/
def cardBd (η:ℝ) (Λ:Finset ℝ) (a:σ × Fin n → ℝ≥0) (q:σ × Λ × Fin n):ℝ≥0 :=
  a (q.1, q.2.2)*(lo η q.2.1).toNNReal
/-- 逐点证cardBd保持加法 -/
theorem cardLeMax (a b:σ × Fin n → ℝ≥0):cardBd η Λ (a+b) = cardBd η Λ a+cardBd η Λ b :=
  funext fun _ => add_mul _ _ _
/-- 证明cardBd与数乘相容 -/
theorem cardBd6 (t:ℝ≥0) (a:σ × Fin n → ℝ≥0):cardBd η Λ (t • a) = t • cardBd η Λ a :=
  funext fun _ => mul_assoc _ _ _
/-- 将subMemL化为积 -/
theorem subMem5 (a:σ × Fin n → ℝ≥0) (α:σ) (l:Λ) (m:ℕ) :
    subMemL (fun j => cardBd η Λ a (α, l, j)) m = subMemL (fun j => a (α, j)) m*(lo η l).toNNReal := by
  simp only [subMemL, cardBd, Finset.sum_mul, ite_mul, zero_mul]
/-- 把toNNReal化为lo η l -/
theorem toNNRealId13 (hη:η < 1/4) (hl: ∀ x ∈ Λ, 0 < x) (l:Λ):((lo η l).toNNReal:ℝ) = lo η l :=
  Real.coe_toNNReal _ (valPos9 hη (hl l l.2)).le
/-- 由mul_comm推得cardBdLeSum -/
theorem cardBdLeSum {l:ℝ≥0} (hη:0 < η) (hl: ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ l) (a:σ × Fin n → ℝ≥0) (α:σ)
    (x:Λ): ∑ j, cardBd η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have:(lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((mulLeNonnegLeftLe hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [cardBd, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _
/-- 逐项证交换两重求和次序 -/
theorem cardBdEqSum2 [Fintype σ] [DecidableEq σ] (hη:η < 1/4) (hl: ∀ x ∈ Λ, 0 < x) (a b:σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l:Λ, ∑ j:Fin n, ∑ j':Fin n,
      (cardBd η Λ a (α, l, j)*cardBd η Λ b (α, l, j'):ℝ)*(min (j:ℕ) j'+1)*winMass η =
    ∑ x, ∑ y, (a x:ℝ)*cardEqT σ n (∑ x ∈ Λ, lo η x^2*winMass η) x y*b y := by
  simp only [Fintype.sum_prod_type, cardEqT, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cardBd, NNReal.coe_mul, toNNRealId13 hη hl]
  ring
/-- 逐项证交换两重求和次序 -/
theorem cardEqSum (hη:η < 1/4) (hl: ∀ x ∈ Λ, 0 < x) (a:Unit × Fin n → ℝ≥0) :
    ∑ l:Λ, ∑ j:Fin n, (cardBd η Λ a ((), l, j):ℝ)*(j+1)*winMass η =
      eNNRealLeMetric n (∑ x ∈ Λ, lo η x*winMass η) fun j => a ((), j) := by
  rw [Finset.sum_comm, eNNRealLeMetric]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cardBd, NNReal.coe_mul, toNNRealId13 hη hl]
  ring
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGeo.ResGG p}
/-- 按定义，把limNe化为𝒥.comb -/
theorem expEqPoly [Fintype σ] (𝒥:ResGeo.ExpSr W n η Λ) (E:σ → MSS → ZMod (p^n)) (a:σ × Fin n → ℝ≥0) :
    limNe 𝒥 E a = 𝒥.comb E (cardBd η Λ a) := rfl
/-- 构造SmOnePt所需见证 -/
theorem lam3 (𝒥:ResGeo.ExpSr W n η Λ) (l:ℝ≥0) (hη:0 < η ∧ η < 1/4) (hl: ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ l) :
    SmOnePt (limNe 𝒥) (∑ x ∈ Λ, lo η x^2*winMass η) (∑ x ∈ Λ, lo η x*winMass η) l where
  add E a b hE := by rw [expEqPoly, cardLeMax, 𝒥.add7 E _ _ hE]; rfl
  smul E t a hE := by rw [expEqPoly, cardBd6, 𝒥.spanEq E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (cardBdEqSum2 hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  zMod_5 E a g hE := 𝒥.zMod_5 E _ g hE
  mvPDvdEval E a α γ β χ hNeA hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.mvPDvdEval E (cardBd η Λ a) α γ β χ 0 hNeA hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← subMem5, ← subMem5] at this
    simpa [expEqPoly] using this
  submoduleZMod_22 E Z f a hE hZImpl h := 𝒥.submoduleZMod_22 E Z f _ l hE hZImpl fun x =>
    (cardBdLeSum hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE hEImpl := 𝒥.powDivisibility_3 E E' (cardBd η Λ a) _ hE hEImpl (cardBdLeSum hη.1 hl a ())
  submoduleZMod_45 E Z a hE hZImpl := by
    rw [lab, one_smul]
    exact (𝒥.submoduleZMod_40 E Z _ hE hZImpl).trans (cardEqSum hη.2 (fun x hx => (hl x hx).1) a)
  yMembership E a hE := 𝒥.yMembership E _ hE
  prod E Z a b y y' hE hZImpl hy hy' := 𝒥.prod E Z _ _ y y' hE hZImpl hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (cardBd η Λ a) 2 hE
    refine (distLeInt _ A int).trans (bound.trans_eq ?_)
    norm_num [expEqPoly, Nat.doubleFactorial]
end APF.Ultralimits.CombToNNRealThry
end
end

/- P.M72296 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.CombToNNRealThry
open ResGeo Finset
variable {n:ℕ}
/-- 证明subMemL保持加法 -/
theorem subMemE (a b:Fin n → ℝ≥0) (m:ℕ):subMemL (fun j => a j+b j) m = subMemL a m+subMemL b m := by
  simp only [subMemL, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp
/-- 将subMemL值化为t*subMemL a m -/
theorem mulGt9 (t:ℝ≥0) (a:Fin n → ℝ≥0) (m:ℕ):subMemL (fun j => t*a j) m = t*subMemL a m := by
  simp only [subMemL, mul_sum, mul_ite, mul_zero]
/-- 逐项证交换两重求和次序 -/
theorem subEqSpan {ι:Type} (S:Finset ι) (a:ι → Fin n → ℝ≥0) (m:ℕ) :
    subMemL (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, subMemL (a i) m := by
  simp only [subMemL]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp
/-- 推出subMemL a j=a j+subMemL a (j+1) -/
theorem subMemE3 (a:Fin n → ℝ≥0) (j:Fin n):subMemL a j = a j+subMemL a (j+1) := by
  have single:a j = ∑ i:Fin n, if i = j then a i else 0 := by simp
  rw [single, subMemL, subMemL, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
/-- 整数运算得subMemL a m=0 -/
theorem subMemEqZero2 (a:Fin n → ℝ≥0) {m:ℕ} (h:n ≤ m):subMemL a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)
/-- 按条件分段定义zMod3 -/
def zMod3 (n m:ℕ) (j:Fin n):ℝ≥0 := if (j:ℕ)+1 = m then 1 else 0
/-- 分情形，将有限和化为f m -/
theorem zMod202 {m:ℕ} (hm:m ≤ n) (f:ℕ → ℝ) (h0:f 0 = 0) :
    ∑ j:Fin n, (zMod3 n m j:ℝ)*f (j+1) = f m := by
  rcases m with _ | m
  · simp [zMod3, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩:Fin n)]
    · simp [zMod3]
    · intro j hj
      simp [zMod3, Fin.val_ne_of_ne hj]
/-- 逐项求subMemL的值 -/
theorem subMem29 {m:ℕ} (hm:m ≤ n) (i:ℕ):subMemL (zMod3 n m) i = if i < m then 1 else 0 := by
  have := zMod202 hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [subMemL, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp
/-- 选取b控制c j -/
theorem evalEqZero15 {a a':Fin n → ℝ≥0} (h:SubMem a a'): ∃ b c:Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j*zMod3 n (j+1) i) ∧ ∀ i, a' i = b i + ∑ j, c j*zMod3 n j i := by
  have hc: ∀ m, subMemL a m = subMemL a' m+(subMemL a m-subMemL a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb: ∀ m, subMemL a' m = subMemL a (m+1)+(subMemL a' m-subMemL a (m+1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => subMemL a' j-subMemL a (j+1), fun j => subMemL a j-subMemL a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single: ∑ j:Fin n, (subMemL a j-subMemL a' j)*zMod3 n (j+1) i = subMemL a i-subMemL a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [zMod3]
      · intro j hj
        simp [zMod3, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := subMemL a (i+1)) ?_
    rw [← subMemE3, add_right_comm, add_comm _ (subMemL a (i+1)), ← hb, ← hc]
  · have single: ∑ j:Fin n, (subMemL a j-subMemL a' j)*zMod3 n j i = subMemL a (i+1)-subMemL a' (i+1) := by
      rcases lt_or_ge ((i:ℕ)+1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i+1, hi⟩:Fin n)]
        · simp [zMod3]
        · intro j hj
          simp [zMod3, Fin.val_ne_of_ne hj.symm]
      · rw [subMemEqZero2 a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [zMod3, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := subMemL a' (i+1)) ?_
    rw [← subMemE3, add_assoc, add_comm _ (subMemL a' (i+1)), ← hc, add_comm, ← hb]
/-- 转换数域，把差化为积 -/
theorem subEqSum {a a' b c:Fin n → ℝ≥0} (h: ∀ i, a i = b i + ∑ j, c j*zMod3 n (j+1) i)
    (h': ∀ i, a' i = b i + ∑ j, c j*zMod3 n j i) (κ:ℝ):eNNRealLeMetric n κ a-eNNRealLeMetric n κ a' = (∑ j, c j:ℝ)*κ := by
  have up: ∀ j:Fin n, ∑ i:Fin n, (zMod3 n (j+1) i:ℝ)*((i:ℕ)+1) = (j:ℕ)+1 := fun j => by
    simpa using zMod202 (m := j+1) j.2 (fun k => (k:ℝ)) (by simp)
  have down: ∀ j:Fin n, ∑ i:Fin n, (zMod3 n j i:ℝ)*((i:ℕ)+1) = (j:ℕ) := fun j => by
    simpa using zMod202 (m := j) j.2.le (fun k => (k:ℝ)) (by simp)
  have split: ∀ d:Fin n → Fin n → ℝ≥0, ∑ i:Fin n, ((b i + ∑ j, c j*d j i:ℝ≥0):ℝ)*((i:ℕ)+1) =
      ∑ i:Fin n, (b i:ℝ)*((i:ℕ)+1) + ∑ j, (c j:ℝ) * ∑ i:Fin n, (d j i:ℝ)*((i:ℕ)+1) := by
    intro d
    push_cast
    simp only [add_mul (b _:ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [eNNRealLeMetric, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring
variable {σ:Type} [DecidableEq σ] {Λ:Finset ℝ} {α γ:σ}
open Classical in
/-- 按条件分段定义gen -/
def gen (δ:σ) (l:Λ) (m:ℕ) (q:σ × Λ × Fin n):ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then zMod3 n m q.2.2 else 0
/-- 用和定义exMatTr -/
def exMatTr (α γ:σ) (l:Λ) (j:Fin n):σ × Λ × Fin n → ℝ≥0 := gen α l (j+1)+gen γ l j
/-- 逐点证核对函数与exMatTr相等 -/
theorem equiv9 (l:Λ) (j:Fin n):(fun q => exMatTr α γ l j (Equiv.swap α γ q.1, q.2)) = exMatTr γ α l j := by
  funext q
  simp only [exMatTr, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]
/-- 化简求exMatTr的值 -/
theorem zMod87 (hNeA:α ≠ γ) (l l':Λ) (j i:Fin n) :
    exMatTr α γ l j (α, l', i) = if l' = l then zMod3 n (j+1) i else 0 := by simp [exMatTr, gen, hNeA]
/-- 化简求exMatTr的值 -/
theorem zMod74 (hNeA:α ≠ γ) (l l':Λ) (j i:Fin n) :
    exMatTr α γ l j (γ, l', i) = if l' = l then zMod3 n j i else 0 := by simp [exMatTr, gen, hNeA.symm]
/-- 化简证exMatTr为零 -/
theorem valEqZero311 {δ:σ} (h:δ ≠ α) (h':δ ≠ γ) (l l':Λ) (j i:Fin n):exMatTr α γ l j (δ, l', i) = 0 := by
  simp [exMatTr, gen, h, h']
/-- 用差定义completionE -/
def completionE (α γ:σ) (w:σ × Λ × Fin n → ℝ≥0) (l:Λ) (m:ℕ):ℝ :=
  (subMemL (fun j => w (α, l, j)) m:ℝ)-subMemL (fun j => w (γ, l, j)) m
omit [DecidableEq σ] in
/-- 证明completionE保持加法 -/
theorem completion2 (w w':σ × Λ × Fin n → ℝ≥0) (l:Λ) (m:ℕ) :
    completionE α γ (w+w') l m = completionE α γ w l m+completionE α γ w' l m := by
  simp only [completionE, Pi.add_apply, subMemE, NNReal.coe_add]
  ring
omit [DecidableEq σ] in
/-- 将completionE化为积 -/
theorem completion6 (t:ℝ≥0) (w:σ × Λ × Fin n → ℝ≥0) (l:Λ) (m:ℕ) :
    completionE α γ (t • w) l m = t*completionE α γ w l m := by
  simp only [completionE, Pi.smul_apply, smul_eq_mul, mulGt9, NNReal.coe_mul, mul_sub]
omit [DecidableEq σ] in
/-- 将completionE展开为有限和 -/
theorem completion5 {ι:Type} (S:Finset ι) (w:ι → σ × Λ × Fin n → ℝ≥0) (l:Λ) (m:ℕ) :
    completionE α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, completionE α γ (w i) l m := by
  simp only [completionE, Finset.sum_apply, subEqSpan, NNReal.coe_sum, sum_sub_distrib]
omit [DecidableEq σ] in
/-- 用subMemL刻画completionE -/
theorem completionIffSubMem {w:σ × Λ × Fin n → ℝ≥0} {l:Λ} {m:ℕ} :
    0 ≤ completionE α γ w l m ↔ subMemL (fun j => w (γ, l, j)) m ≤ subMemL (fun j => w (α, l, j)) m := by
  rw [completionE, sub_nonneg, NNReal.coe_le_coe]
/-- 整数运算验证completionE -/
theorem completionIdL (hNeA:α ≠ γ) (l l':Λ) (j:Fin n) (m:ℕ) :
    completionE α γ (exMatTr α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [completionE, zMod87 hNeA, zMod74 hNeA]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [subMem29 (m := j+1) j.2, subMem29 j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, subMemL]
variable [Fintype σ] {η:ℝ}
/-- 用求和定义natDeg -/
def natDeg (η:ℝ) (w w':σ × Λ × Fin n → ℝ≥0):ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j)*w' (α, l, j'):ℝ)*(min (j:ℕ) j'+1)*winMass η
omit [DecidableEq σ] in
/-- 证明natDeg保持加法 -/
theorem add136 (w w' u:σ × Λ × Fin n → ℝ≥0):natDeg η (w+w') u = natDeg η w u+natDeg η w' u := by
  simp only [natDeg, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _:ℝ), add_mul (_*(u _:ℝ)),
    (add_mul) (_*(u _:ℝ)*_), sum_add_distrib]
omit [DecidableEq σ] in
/-- 将natDeg化为积 -/
theorem mul244 (t:ℝ≥0) (w u:σ × Λ × Fin n → ℝ≥0):natDeg η (t • w) u = t*natDeg η w u := by
  simp only [natDeg, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]
omit [DecidableEq σ] in
/-- 逐项证natDeg的对称性 -/
theorem sumCommEq (w u:σ × Λ × Fin n → ℝ≥0):natDeg η w u = natDeg η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _:ℝ)]
omit [DecidableEq σ] in
/-- 归纳，将natDeg展开为有限和 -/
theorem sum171 {ι:Type} (S:Finset ι) (w:ι → σ × Λ × Fin n → ℝ≥0) (u:σ × Λ × Fin n → ℝ≥0) :
    natDeg η (∑ i ∈ S, w i) u = ∑ i ∈ S, natDeg η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [natDeg]
  | cons i S hi ih => rw [sum_cons, sum_cons, add136, ih]
/-- 逐项，将natDeg展开为有限和 -/
theorem genEqMin (δ:σ) (l:Λ) {m:ℕ} (hm:m ≤ n) (u:σ × Λ × Fin n → ℝ≥0) :
    natDeg η (gen δ l m) u = ∑ j:Fin n, (u (δ, l, j):ℝ)*(min m (j+1):ℕ)*winMass η := by
  rw [natDeg, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_eq_single l fun _ h => by simp [gen, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← zMod202 hm (fun k => (u (δ, l, j):ℝ)*(min k (j+1):ℕ)*winMass η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring
/-- 逐项，将natDeg化为差 -/
theorem completion4 (l:Λ) (j:Fin n) (u:σ × Λ × Fin n → ℝ≥0) :
    natDeg η (exMatTr γ α l j) u = natDeg η (exMatTr α γ l j) u-completionE α γ u l j*winMass η := by
  have step: ∀ δ, natDeg η (gen δ l (j+1)) u = natDeg η (gen δ l j) u+subMemL (fun i => u (δ, l, i)) j*winMass η := by
    intro δ
    rw [genEqMin δ l (m := j+1) j.2, genEqMin δ l j.2.le, subMemL, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [exMatTr, exMatTr, add136, add136, step, step, completionE]
  ring
/-- 环化简，将natDeg化为积 -/
theorem add194 (hNeA:α ≠ γ) (l:Λ) (j:Fin n) :
    natDeg η (exMatTr α γ l j) (exMatTr α γ l j) = (2*j+1)*winMass η := by
  have up := zMod202 (m := j+1) j.2 (fun k => (min ((j:ℕ)+1) k:ℕ)*winMass η) (by simp)
  have down := zMod202 (m := j) j.2.le (fun k => (min (j:ℕ) k:ℕ)*winMass η) (by simp)
  nth_rw 1 [exMatTr]
  rw [add136, genEqMin α l (m := j+1) j.2, genEqMin γ l j.2.le]
  simp only [zMod87 hNeA, zMod74 hNeA, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring
omit [DecidableEq σ] in
/-- 用和式控制natDeg -/
theorem expIff (h0:0 ≤ winMass η) (h1:winMass η ≤ 1) (w:σ × Λ × Fin n → ℝ≥0) :
    natDeg η w w ≤ (n * ∑ q, (w q:ℝ))^2 := by
  have row: ∀ α l (j:Fin n), ∑ j':Fin n, (w (α, l, j)*w (α, l, j'):ℝ)*(min (j:ℕ) j'+1)*winMass η ≤
      w (α, l, j)*(n^2 * ∑ q, (w q:ℝ)) := by
    intro α l j
    have part: ∑ j', (w (α, l, j'):ℝ) ≤ ∑ q, (w q:ℝ) :=
      (sum_map univ ⟨fun j' => (α, l, j'), fun _ _ h => by simpa using h⟩ fun q => (w q:ℝ)).ge.trans
        (sum_le_univ_sum_of_nonneg fun q => (w q).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part (sq_nonneg (n:ℝ))) (w _).2)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j' _ => ?_
    have hm:((min (j:ℕ) j'+1:ℕ):ℝ) ≤ (n^2:ℕ) :=
      Nat.cast_le.2 ((Nat.succ_le_of_lt ((min_le_left _ _).trans_lt j.2)).trans (Nat.le_self_pow two_ne_zero n))
    push_cast at hm ⊢
    have hw:(0:ℝ) ≤ w (α, l, j)*w (α, l, j') := by positivity
    have := mul_le_mul hm h1 h0 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  refine (sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => row α l j).trans_eq ?_
  simp only [← sum_mul, ← Fintype.sum_prod_type' (fun l j => (w (_, l, j):ℝ)),
    ← Fintype.sum_prod_type' (fun α q => (w (α, q):ℝ))]
  ring
/-- 分类时用2控制和式 -/
theorem sumBd73 (l:Λ) (j:Fin n): ∑ q, (exMatTr α γ l j q:ℝ) ≤ 2 := by
  have one: ∀ (δ:σ) {m:ℕ}, m ≤ n → ∑ q:σ × Λ × Fin n, (gen δ l m q:ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [gen, h]]
    have := zMod202 hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [gen, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [exMatTr, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j+1) j.2, one γ j.2.le]
omit [Fintype σ] in
/-- 选取函数b控制c j -/
theorem cardBdE3 (hNeA:α ≠ γ) {a:σ × Fin n → ℝ≥0}
    (ha:SubMem (fun j => a (α, j)) fun j => a (γ, j)): ∃ (b:σ × Fin n → ℝ≥0) (c:Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, eNNRealLeMetric n κ (fun j => a (α, j))-eNNRealLeMetric n κ (fun j => a (γ, j)) = (∑ j, c j:ℝ)*κ) ∧
    ∀ (η:ℝ) (Λ:Finset ℝ), cardBd η Λ a =
      cardBd η Λ b + ∑ x:Λ × Fin n, c x.2 • (lo η x.1).toNNReal • exMatTr α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := evalEqZero15 ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, subEqSum h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have logPos: ∀ d:Fin n → ℝ≥0, ∑ l':Λ, ∑ j, c j*((lo η l').toNNReal*if l = l' then d j else 0) =
      (∑ j, c j*d j)*(lo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [cardBd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [zMod87 hNeA, logPos, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [zMod74 hNeA, logPos, or_true, ite_true, h', add_mul]
  · simp [valEqZero311 hα hγ, hα, hγ]
end APF.Ultralimits.CombToNNRealThry
end
end

/- P.M54853 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.CombToNNRealThry
open RMA ResGeo Function
variable {σ:Type} [Fintype σ] [DecidableEq σ] {α γ:σ}
section LocU
variable {R:Type} [CommRing R] [Fintype R] {E:σ → MSS → R}
/-- 用apply_update推出LocU -/
theorem updateGt (hE:LocU fun ω δ => E δ ω) (hNeA:α ≠ γ) {β:R} (hβ:IsUnit β) (χ:R) :
    LocU fun ω δ => update E α (fun ω => β*E α ω+χ*E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e:(σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β*x α+χ*x γ)
      invFun := fun y => update y α (↑β⁻¹*(y α-χ*y γ))
      left_inv := fun x => by simp [update_of_ne hNeA.symm]
      right_inv := fun y => by simp [update_of_ne hNeA.symm] }
  convert hE.comp (uniqueSymmApply e) using 1
  funext ω δ
  exact apply_update (fun _ (Z:MSS → R) => Z ω) E α _ δ
/-- 化简传递LocU条件 -/
theorem coordGt2 (hE:LocU fun ω δ => E δ ω) (hNeA:α ≠ γ):LocU fun ω => (E α ω, E γ ω) :=
  hE.comp (cardEqSubtype ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne hNeA.symm]⟩)
end LocU
section ZModCarrier
variable {p:ℕ} [Fact p.Prime] [NeZero p] {n:ℕ}
/-- 选取χ使χ=β*s.val+p*χ' -/
theorem exliftA {β χ:ZMod (p^n)} {s:ZMod p} (h:s*zMod32 β = zMod32 χ) :
    ∃ χ':ZMod (p^n), χ = β*s.val+p*χ' := by
  have cast:((β.val*s.val:ℤ):ZMod p) = ((χ.val:ℤ):ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast:ℤ → ZMod (p^n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this
/-- 选取χ实现χ等式 -/
theorem zMod34 (χ:ZMod (p^n)): ∃ χ':ZMod (p^n), χ = 1*(zMod32 χ).val+p*χ' := by
  refine ⟨(χ.val/p:ℕ), ?_⟩
  rw [zMod32, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
/-- 化简证差为单位 -/
theorem isUnitZMod {s t:ZMod p} (h:s ≠ t):IsUnit ((t.val:ZMod (p^n))-s.val) := by
  have prime:Prime (p:ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have oneDivisibility: ¬ (p:ℤ) ∣ t.val-s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.isUnit_intCast_iff_isCoprime ((t.val:ℤ)-s.val) (p^n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 oneDivisibility).pow_left)
  simpa using this
end ZModCarrier
variable {p:ℕ} [Fact p.Prime] [NeZero p] {n:ℕ} {E:σ → MSS → ZMod (p^n)}
/-- 取值为E α ω+s.val*E γ ω -/
def matZMod5 (E:σ → MSS → ZMod (p^n)) (α γ:σ) (s:ZMod p) (ω:MSS):ZMod (p^n) := E α ω+s.val*E γ ω
/-- 由update构造evNIdl -/
def evNIdl (E:σ → MSS → ZMod (p^n)) (α γ:σ) (s:ZMod p):σ → MSS → ZMod (p^n) :=
  update E α (matZMod5 E α γ s)
/-- 由update构造mvPGtBit -/
def mvPGtBit (E:σ → MSS → ZMod (p^n)) (α γ:σ) (s t:ZMod p):σ → MSS → ZMod (p^n) :=
  update (evNIdl E α γ s) γ (matZMod5 E α γ t)
section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]
/-- 按定义，将evNIdl化为和 -/
theorem update5 (s:ZMod p):evNIdl E α γ s = update E α fun ω => 1*E α ω+s.val*E γ ω := by
  simp only [one_mul]
  rfl
/-- 逐点，将mvPGtBit化为和 -/
theorem update16 (hNeA:α ≠ γ) (s t:ZMod p):mvPGtBit E α γ s t = update (evNIdl E α γ s) γ
    fun ω => ((t.val:ZMod (p^n))-s.val)*evNIdl E α γ s γ ω+1*evNIdl E α γ s α ω := by
  rw [mvPGtBit]
  congr 1
  funext ω
  simp only [evNIdl, matZMod5, update_self, update_of_ne hNeA.symm]
  ring
/-- 逐点，将复合写作mvPGtBit值 -/
theorem equiv17 (hNeA:α ≠ γ) (s t:ZMod p):mvPGtBit E α γ t s ∘ Equiv.swap α γ = mvPGtBit E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [mvPGtBit, evNIdl, update_of_ne hNeA]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [mvPGtBit, evNIdl, update_of_ne hNeA]
  · simp [mvPGtBit, evNIdl, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra
variable (hE:LocU fun ω δ => E δ ω) (hNeA:α ≠ γ)
include hE hNeA
omit [Fact p.Prime] in
/-- 验证素幂滤过的LocU -/
theorem zInfty (s:ZMod p):LocU fun ω δ => evNIdl E α γ s δ ω :=
  update5 (E := E) s ▸ updateGt hE hNeA isUnit_one _
/-- 验证素幂滤过的LocU -/
theorem equivComm {s t:ZMod p} (h:s ≠ t):LocU fun ω δ => mvPGtBit E α γ s t δ ω :=
  update16 (E := E) hNeA s t ▸ updateGt (zInfty hE hNeA s) hNeA.symm (isUnitZMod h) _
variable {W:ResGeo.ResGG p} {η:ℝ} {Λ:Finset ℝ} (𝒥:ResGeo.ExpSr W n η Λ) {w:σ × Λ × Fin n → ℝ≥0}
/-- 化简证核对update对comb的影响 -/
theorem comb8 {β:ZMod (p^n)} (hβ:IsUnit β) (χ:ZMod (p^n))
    (h: ∀ l m, subMemL (fun j => w (α, l, j)) m ≤ subMemL (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β*E α ω+χ*E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.mvPDvdEval E w α γ β χ 0 hNeA hE h
/-- 逐点证核对update对comb的影响 -/
theorem comb3 {β χ χ':ZMod (p^n)} (hβ:IsUnit β) {s:ZMod p} (hs:χ = β*s.val+p*χ')
    (h: ∀ l m, subMemL (fun j => w (α, l, j)) (m+1) ≤ subMemL (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β*E α ω+χ*E γ ω) w = 𝒥.comb (evNIdl E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.mvPDvdEval (evNIdl E α γ s) w α γ β χ' 1 hNeA (zInfty hE hNeA s) h, evNIdl, update_idem]
  congr 2
  funext ω
  simp only [hs, matZMod5, update_self, update_of_ne hNeA.symm, Fin.val_one, pow_one]
  ring
/-- 改写证核对evNIdl对comb的影响 -/
theorem comb7 (s:ZMod p) (h: ∀ l m, subMemL (fun j => w (α, l, j)) m ≤ subMemL (fun j => w (γ, l, j)) m) :
    𝒥.comb (evNIdl E α γ s) w = 𝒥.comb E w := by
  rw [update5, comb8 hE hNeA 𝒥 isUnit_one _ h]
/-- 改写证核对evNIdl对comb的影响 -/
theorem comb6 {s t:ZMod p} (hst:s ≠ t)
    (h: ∀ l m, subMemL (fun j => w (γ, l, j)) m ≤ subMemL (fun j => w (α, l, j)) m) :
    𝒥.comb (evNIdl E α γ s) w = 𝒥.comb (mvPGtBit E α γ s t) w := by
  rw [update16 hNeA, comb8 (zInfty hE hNeA s) hNeA.symm 𝒥 (isUnitZMod hst) _ h]
/-- 反证核对𝒥.comb的等式 -/
theorem comb5 {s t:ZMod p} (hst:s ≠ t)
    (h: ∀ l m, subMemL (fun j => w (γ, l, j)) m ≤ subMemL (fun j => w (α, l, j)) m) :
    𝒥.comb (evNIdl E α γ t) w = 𝒥.comb (mvPGtBit E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [comb6 hE hNeA 𝒥 hst.symm h, ← equiv17 hNeA s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (equivComm hE hNeA hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq
end APF.Ultralimits.CombToNNRealThry
end
end

/- P.M78494 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.CombToNNRealThry
open RMA ResGeo Function
variable {p:ℕ} [Fact p.Prime] [NeZero p]
omit [NeZero p] in
/-- oneCl (p:=p)为单射 -/
theorem injGtMod:Injective (oneCl (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)
/-- 用映射定义rangeBd -/
def rangeBd (T:Finset (ZMod p)):Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨oneCl, injGtMod⟩
/-- 取invFun3为z (invFun oneCl v) -/
def invFun3 {X:Type*} (z:ZMod p → X) (v:OnePoint (AlgebraicClosure (ZMod p))):X := z (invFun oneCl v)
omit [NeZero p] in
/-- 推出invFun3 z (oneCl s)=z s -/
@[simp] theorem invFunE {X:Type*} (z:ZMod p → X) (s:ZMod p):invFun3 z (oneCl s) = z s :=
  congrArg z (leftInverse_invFun injGtMod s)
omit [NeZero p] in
/-- 由rangeBd推得coeffEqRange -/
theorem coeffEqRange {X:Type*} (T:Finset (ZMod p)) (z:ZMod p → X) (f:_ → X → ℝ) :
    ∑ v ∈ rangeBd T, f v (invFun3 z v) = ∑ t ∈ T, f (oneCl t) (z t) := by
  rw [rangeBd, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (invFunE z t)
variable {W:ResGeo.ResGG p}
/-- 由frobLim构造expMemC -/
def expMemC (T:Finset (ZMod p)) (z:ZMod p → W.M.F) (s:ZMod p):W.M.F := frobLim p (rangeBd T) (invFun3 z) (oneCl s)
omit [NeZero p] in
/-- 用和式控制半径 -/
theorem sumBd29 (T:Finset (ZMod p)) (z:ZMod p → W.M.F) (s:ZMod p) :
    RMA.radius (expMemC T z s) ≤ ∑ t ∈ T, RMA.radius (z t) :=
  (sumBd5 p _ _ _).trans_eq (coeffEqRange T z fun _ => RMA.radius)
omit [NeZero p] in
/-- 用RMA.cPair控制和式 -/
theorem matBd62 (T:Finset (ZMod p)) (z:ZMod p → W.M.F) (s:ZMod p) (u:W.M.F) :
    ∑ t ∈ T, RMA.cPair (z t) u ≤ RMA.cPair (expMemC T z s) u :=
  (coeffEqRange T z fun _ x => RMA.cPair x u).ge.trans (matBd6 p _ _ _ u)
omit [NeZero p] in
/-- 用外延性，把evalE7化为expMemC -/
theorem evalIdEqUniv {k:ℕ} {N:Fin k → ZMod p} (hN:Injective N) (z:ZMod p → W.M.F) (s:ZMod p) :
    evalE7 p (fun v => oneCl (N v)) (fun v => z (N v)) (oneCl s) = expMemC (Finset.univ.map ⟨N, hN⟩) z s := by
  have statement_eq_proof_type: ∀ inst:DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => oneCl (N v)) = rangeBd (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [rangeBd]
  rw [evalE7, statement_eq_proof_type _, expMemC]
  refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 hvAux
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((injGtMod.comp hN).extend_apply _ _ t).trans (invFunE z _).symm
omit [NeZero p] in
/-- 用RMA.cPair控制和式 -/
theorem distLeMat18 {T T':Finset (ZMod p)} (hd:Disjoint T T') (h3:3 ≤ T'.card) (a r q:ZMod p → W.M.F)
    (h0: ∀ v, (a v).mom1 = 0 ∧ (r v).mom1 = 0 ∧ (q v).mom1 = 0) (ξ:ℝ≥0) (hξ:(T'.card:ℝ)-2 ≤ ξ)
    (s:ZMod p) :
    ∑ v ∈ T, (RMA.radius (expMemC T' q s)^2/ξ-dist (a v) (ξ⁻¹ • expMemC T' q v)*RMA.radius (expMemC T' q s) +
        ∑ t ∈ T', RMA.cPair (q t) (r v)) -
      RMA.radius (expMemC T' q s)*(∑ t ∈ T', RMA.radius (q t)-RMA.radius (expMemC T' q s)) ≤
    RMA.cPair (expMemC T (fun v => (APF.RMA.box (a v) (r v))) s) (expMemC T' q s) := by
  have := distLeMat3 p W.mass (rangeBd T) (rangeBd T') ((Finset.disjoint_map _).2 hd) (by rwa [rangeBd, Finset.card_map])
    (invFun3 a) (invFun3 r) (invFun3 q) (fun v => h0 _) ξ (by rwa [rangeBd, Finset.card_map]) (oneCl s)
  simp only [rangeBd, Finset.sum_map, Embedding.coeFn_mk, invFunE] at this
  exact this
variable {n:ℕ} {η:ℝ} {Λ:Finset ℝ} (𝒥:ResGeo.ExpSr W n η Λ) {σ:Type} [Fintype σ] [DecidableEq σ] {α γ:σ}
  {E:σ → MSS → ZMod (p^n)} (hE:LocU fun ω δ => E δ ω) (hNeA:α ≠ γ)
include hE
/-- 将cPair值化为natDeg η w w' -/
theorem matE95 (w w':σ × Λ × Fin n → ℝ≥0):RMA.cPair (𝒥.comb E w) (𝒥.comb E w') = natDeg η w w' :=
  𝒥.gram E w w' hE
/-- 将幂写作natDeg值 -/
theorem comb4 (w:σ × Λ × Fin n → ℝ≥0):RMA.radius (𝒥.comb E w)^2 = natDeg η w w := by
  rw [← matEqPow, matE95 𝒥 hE]
/-- 用和式控制半径 -/
theorem combLeSum (h0:0 ≤ winMass η) (h1:winMass η ≤ 1) (w:σ × Λ × Fin n → ℝ≥0) :
    RMA.radius (𝒥.comb E w) ≤ n * ∑ q, (w q:ℝ) :=
  le_of_sq_le_sq (comb4 𝒥 hE w ▸ expIff h0 h1 w) (by positivity)
include hNeA
/-- 逐点，把𝒥.poly2化为𝒥.comb -/
theorem polyEqComb (l:Λ) (j:Fin n) (s:ZMod p) :
    𝒥.poly2 l j (E α) (E γ) s = 𝒥.comb (evNIdl E α γ s) (exMatTr α γ l j) := by
  have inj:Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (evNIdl E α γ s) ⟨_, inj⟩ (exMatTr α γ l j) (zInfty hE hNeA s) fun q hq =>
    valEqZero311 (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_: ![matZMod5 E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [evNIdl]
    · simp [evNIdl, update_of_ne hNeA.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [zMod87 hNeA, zMod3, ite_and]
    · simp [zMod74 hNeA, zMod3, ite_and]
/-- 由map_map推得toNNRealComb_2 -/
theorem toNNRealComb_2 (hK:𝒥.SmMod2) (l:Λ) (j:Fin n) {T:Finset (ZMod p)} (h3:3 ≤ T.card) (s:ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (evNIdl E α γ t) (exMatTr α γ l j)
    RMA.radius (expMemC T q s)^2 = T.card^2*lo η l^2*(2*j+1)*winMass η -
      2*T.card*lo η l*(hiEnd η l-lo η l)+(hiEnd η l^2-lo η l^2) ∧
    dist (expMemC T q s) ((T.card:ℝ≥0) • q s)^2 = hiEnd η l^2-lo η l^2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (coordGt2 hE hNeA) (by rwa [Finset.card_map])
  have statement_eq_proof_type:frobLim p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (ptEmb p))
      (fun v => (lo η l).toNNReal • 𝒥.poly2 l j (E α) (E γ) (invFun (ptEmb p) v)) (ptEmb p s) = expMemC T q s := by
    rw [Finset.map_map]
    refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hvAux
    refine Eq.trans ?_ (invFunE q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (ptEmb p).injective]
    exact congrArg _ (polyEqComb 𝒥 hE hNeA l j t)
  simp only [statement_eq_proof_type, Finset.card_map, polyEqComb 𝒥 hE hNeA, mul_smul] at this
  exact this
/-- 把RMA.cPair化为natDeg -/
theorem mat574 (l:Λ) (j:Fin n) {R:σ × Λ × Fin n → ℝ≥0} (hR: ∀ l m, 0 ≤ completionE α γ R l m)
    (hR0Aux:completionE α γ R l j = 0) {t v:ZMod p} (h:v ≠ t) :
    RMA.cPair (𝒥.comb (evNIdl E α γ t) (exMatTr α γ l j)) (𝒥.comb (evNIdl E α γ v) R) = natDeg η (exMatTr α γ l j) R := by
  rw [comb6 hE hNeA 𝒥 h fun l m => completionIffSubMem.1 (hR l m),
    comb5 hE hNeA 𝒥 h fun l' m => completionIffSubMem.1 (by rw [completionIdL hNeA]; positivity),
    matE95 𝒥 (equivComm hE hNeA h), equiv9, completion4, hR0Aux, zero_mul, sub_zero]
omit hE hNeA in
/-- 清分母时用c*I控制差 -/
private theorem powLeMul64 {k k' c q ρ A d G H I:ℝ} (hk:0 ≤ k) (hk':0 < k') (hc:0 ≤ c) (hc':c ≤ 1)
    (hA:0 ≤ A) (hd:0 ≤ d) (hG:0 ≤ G) (hH:0 ≤ H) (hGLeMul_2:G ≤ k'*q)
    (hG2Aux:G^2 = k'^2*q^2-2*k'*A+d^2)
    (test:k*(G^2/(k'/c)-c/k'*d*G+k'*ρ)-G*(k'*q-G) ≤ k'*I+H*d) :
    k*(c*(c*q^2+ρ))-c*A-(k*(2*A+d*q)+H*d)/k' ≤ c*I := by
  obtain ⟨g, rfl⟩: ∃ g, G = k'*g := ⟨G/k', by field_simp⟩
  have hg:0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq:g ≤ q := le_of_mul_le_mul_left hGLeMul_2 hk'
  have low:k'*q^2-2*A ≤ k'*g^2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg:k'*g*(k'*q-k'*g) ≤ k'*A := by nlinarith [sq_nonneg d, sq_nonneg (k'*q-k'*g)]
  have node:c*(k'*q^2)-(2*A+d*q) ≤ (k'*g)^2/(k'/c)-c/k'*d*(k'*g) := by
    have e:(k'*g)^2/(k'/c)-c/k'*d*(k'*g) = c*(k'*g^2)-c*(d*g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂:c*(d*g) ≤ d*q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃:c*A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err:0 ≤ k*(2*A+d*q)+H*d := by have := hg.trans hgq; positivity
  have main:k'*(k*(c*q^2+ρ)-A-I) ≤ k*(2*A+d*q)+H*d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith
/-- 由spanEq推得toNNRealComb_3 -/
private theorem toNNRealComb_3 (hK:𝒥.SmMod2) (l:Λ) (j:Fin n) (h0:0 < lo η l) (h1:lo η l ≤ hiEnd η l) {c:ℝ≥0}
    (hc0:c ≠ 0) (hc:c ≤ 1) {R:σ × Λ × Fin n → ℝ≥0} (hR: ∀ l m, 0 ≤ completionE α γ R l m)
    (hR0Aux:completionE α γ R l j = 0) {T T':Finset (ZMod p)} (hd:Disjoint T T') (h3:3 ≤ T'.card) (s:ZMod p) :
    let P := (lo η l).toNNReal • exMatTr α γ l j
    let h := expMemC T (fun v => 𝒥.comb (evNIdl E α γ v) (c • P+R)) s
    T.card*natDeg η (c • P) (c • P+R)-c*(lo η l*(hiEnd η l-lo η l)) -
      (T.card*(2*(lo η l*(hiEnd η l-lo η l)) + √(hiEnd η l^2-lo η l^2) * √(natDeg η P P)) +
        RMA.radius h * √(hiEnd η l^2-lo η l^2))/T'.card ≤ RMA.cPair h (𝒥.comb (evNIdl E α γ s) (c • P)) := by
  intro P h
  have hL := zInfty hE hNeA
  have hk':(0:ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo:((lo η l).toNNReal:ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (evNIdl E α γ t) P with hq
  have IntCen := fun t => toNNRealComb_2 𝒥 hE hNeA hK l j h3 t
  simp only [← 𝒥.spanEq _ _ _ (hL _)] at IntCen
  simp only [𝒥.spanEq _ (T'.card:ℝ≥0) _ (hL _)] at IntCen
  have opTgt: ∀ t, dist (expMemC T' q t) ((T'.card:ℝ≥0) • q t) = √(hiEnd η l^2-lo η l^2) := fun t => by
    rw [← (IntCen t).2, Real.sqrt_sq dist_nonneg]
  have size: ∀ t, RMA.radius (q t) = √(natDeg η P P) := fun t => by
    rw [← comb4 𝒥 (hL t), Real.sqrt_sq (valNN _)]
  have logHt11: √(natDeg η P P)^2 = natDeg η P P := by rw [← size s, comb4 𝒥 (hL s)]
  have val:natDeg η P P = lo η l^2*(2*j+1)*winMass η := by
    rw [mul244, sumCommEq, mul244, add194 hNeA, hlo]
    ring
  have test := distLeMat18 hd h3 (fun v => c • q v) (fun v => 𝒥.comb (evNIdl E α γ v) R) q
    (fun v => ⟨𝒥.spanEq _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card/c) (by
      have:(T'.card:ℝ) ≤ T'.card/c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have oneInf:(fun v => (APF.RMA.box (c • q v) (𝒥.comb (evNIdl E α γ v) R))) = fun v => 𝒥.comb (evNIdl E α γ v) (c • P+R) :=
    funext fun v => by rw [𝒥.add7 _ _ _ (hL v), 𝒥.spanEq _ _ _ (hL v)]
  have stepBd2: ∀ v, dist (c • q v) (((T'.card:ℝ≥0)/c)⁻¹ • expMemC T' q v) =
      c/T'.card * √(hiEnd η l^2-lo η l^2) := fun v => by
    have:c • q v = (c/T'.card:ℝ≥0) • (T'.card:ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, RMA.distE, dist_comm, opTgt]
    rfl
  have sumSm2: ∀ v ∈ T, ∑ t ∈ T', RMA.cPair (q t) (𝒥.comb (evNIdl E α γ v) R) = T'.card*natDeg η P R := by
    intro v hvAux
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, mul244, ← mat574 𝒥 hE hNeA l j hR hR0Aux (hd.forall_ne_finset hvAux ht), ← mat4,
      ← 𝒥.spanEq _ _ _ (hL t)]
  have back:RMA.cPair h (expMemC T' q s) ≤
      T'.card*RMA.cPair h (q s)+RMA.radius h * √(hiEnd η l^2-lo η l^2) := by
    have := matLeDist h (expMemC T' q s) ((T'.card:ℝ≥0) • q s)
    rw [opTgt, matE2, NNReal.coe_natCast] at this
    linarith
  rw [oneInf, Finset.sum_congr rfl fun v hvAux => by rw [stepBd2 v, sumSm2 v hvAux]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound:RMA.radius (expMemC T' q s) ≤ T'.card * √(natDeg η P P) := by simpa [size] using sumBd29 T' q s
  have := powLeMul64 (A := lo η l*(hiEnd η l-lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (valNN _) (valNN h) bound
    (by rw [(IntCen s).1, logHt11, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.spanEq _ _ _ (hL s), matE2, mul244, sumCommEq, add136, mul244,
    sumCommEq R]
  rwa [logHt11] at this
/-- 由coe_zero推得toNNRealComb -/
theorem toNNRealComb (hK:𝒥.SmMod2) (hη:0 < η) (existsCongr:η < 1/4) (l:Λ) (j:Fin n) {L:ℝ}
    (hl:0 < l.1 ∧ hiEnd η l ≤ L) {c:ℝ≥0} (hc:c ≤ 1) {R:σ × Λ × Fin n → ℝ≥0} (hR: ∀ l m, 0 ≤ completionE α γ R l m)
    (hR0Aux:completionE α γ R l j = 0) {T:Finset (ZMod p)} (hT:2*T.card+8 ≤ p) (s:ZMod p) :
    let P := (lo η l).toNNReal • exMatTr α γ l j
    let h := expMemC T (fun v => 𝒥.comb (evNIdl E α γ v) (c • P+R)) s
    T.card*natDeg η (c • P) (c • P+R)-c*((1+η)*(lo η l^2*winMass η)) -
      2*(T.card*(2+2*n)*L^2+RMA.radius h*L)/p ≤ RMA.cPair h (𝒥.comb (evNIdl E α γ s) (c • P)) := by
  intro P h
  have h0 := valPos9 existsCongr hl.1
  have h1 := mulLeNonnegLeftLe hη hl.1
  have hL:0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := valNN h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.spanEq _ _ _ (zInfty hE hNeA s), matE2, mul244]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card:Tᶜ.card = p-T.card := by rw [Finset.card_compl, ZMod.card]
  have mulReal:(p:ℝ) ≤ 2*Tᶜ.card := by exact_mod_cast (by omega:p ≤ 2*Tᶜ.card)
  have hp:(0:ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (toNNRealComb_3 𝒥 hE hNeA hK l j h0 h1 hc0 hc hR hR0Aux disjoint_compl_right (by omega) s)
  have deg:lo η l*(hiEnd η l-lo η l) ≤ (1+η)*(lo η l^2*winMass η) :=
    (mul_le_mul_of_nonneg_left (subLeAdd4 hη existsCongr hl.1) h0.le).trans_eq (by ring)
  have hA:lo η l*(hiEnd η l-lo η l) ≤ L^2 := by nlinarith [hl.2]
  have hd: √(hiEnd η l^2-lo η l^2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq: √(natDeg η P P) ≤ n*(L*2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (expIff (valNonneg31 hη existsCongr) (oneBd72 hη existsCongr) P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (sumBd73 l j) (by positivity) hL
  have err:T.card*(2*(lo η l*(hiEnd η l-lo η l)) + √(hiEnd η l^2-lo η l^2) * √(natDeg η P P)) +
      RMA.radius h * √(hiEnd η l^2-lo η l^2) ≤ T.card*(2+2*n)*L^2+RMA.radius h*L :=
    calc _ ≤ T.card*(2*L^2+L*(n*(L*2)))+RMA.radius h*L := by gcongr
      _ = _ := by ring
  have quot:(T.card*(2+2*n)*L^2+RMA.radius h*L)/Tᶜ.card ≤
      2*(T.card*(2+2*n)*L^2+RMA.radius h*L)/p := by
    have num:0 ≤ T.card*(2+2*n)*L^2+RMA.radius h*L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left mulReal num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)
end APF.Ultralimits.CombToNNRealThry
end
end

/- P.M30832 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA CAT0 ResGeo
section Modules
variable {p m:ℕ}
/-- 用子模定义sr5 -/
abbrev sr5 (p m:ℕ):Type := Submodule (ZMod (p^(m+1))) (VecPow p m)
/-- 要求最终有bVec l∈N -/
def AtTopH4 (N:sr5 p m):Prop := ∀ᶠ l in atTop, bVec l ∈ N
/-- 要求N.FG∨AtTopH4 N -/
def ModulesH (N:sr5 p m):Prop := N.FG ∨ AtTopH4 N
/-- 由Real.logb构造logbSg -/
def logbSg (A B:sr5 p m):ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)
/-- 取值为N.map g.1.toLinearMap -/
def valStrictBd (g:stabPow p m) (N:sr5 p m):sr5 p m := N.map g.1.toLinearMap
/-- 取所给向量张成的子模 -/
def isHomMap (a:VecPow p m) (j:ℕ):sr5 p m := Submodule.span _ {(p:ZMod (p^(m+1)))^(m+1-j) • a}
/-- 用上确界定义wittVec3 -/
def wittVec3 (g:stabPow p m) {d:ℕ} (j:Fin d → ℕ):sr5 p m := ⨆ l:Fin d, isHomMap (ResGeo.column g l) (j l)
/-- 取所给向量张成的子模 -/
def signE (g:stabPow p m) (d:ℕ):sr5 p m := Submodule.span _ (ResGeo.column g '' Set.Ici d)
/-- 取所给向量张成的子模 -/
def hyp (g:stabPow p m) (l:ℕ):sr5 p m := Submodule.span _ (ResGeo.column g '' {l}ᶜ)
/-- 要求存在d满足有界条件 -/
def ArH (g:stabPow p m) (N:sr5 p m):Prop :=
  ∃ (d:ℕ) (j:Fin d → ℕ), (∀ l, j l ≤ m+1) ∧ (N = wittVec3 g j ∨ N = wittVec3 g j ⊔ signE g d)
/-- 定义RkH -/
def RkH (g:stabPow p m) (l:ℕ) (N:sr5 p m):Prop := (N.FG ∧ N ≤ hyp g l) ∨ (AtTopH4 N ∧ ResGeo.column g l ∈ N)
/-- 取所给向量张成的子模 -/
def sr63 (g:stabPow p m) (s:ZMod (p^(m+1))):sr5 p m :=
  Submodule.span _ {ResGeo.column g 0+s • ResGeo.column g 1, (p:ZMod (p^(m+1))) • ResGeo.column g 1}
end Modules
/-- 规定Cone的归纳类型 -/
inductive Cone {L:Type} [CRL L] (gen:Set (L2F L)):L2F L → Prop
  | gen {y}:y ∈ gen → Cone gen y
  | zero:Cone gen 0
  | box {y y'}:Cone gen y → Cone gen y' → Cone gen (APF.RMA.box y y')
  | smul {y} (c:ℝ≥0):Cone gen y → Cone gen (c • y)
/-- 核对rankMes与gaussianReal相等 -/
def SubEqCases {L:Type} [CRL L] (y:L2F L):Prop := y.rankMes = gaussianReal 0 (radius y^2).toNNReal
variable {p:ℕ} [Fact p.Prime]
open Classical in
/-- 按条件分段定义oneMod8 -/
def oneMod8 {M:FMS.{0} (PFC p)} (a b c:M.F) (v:OnePoint (PFC p)):M.F :=
  if v = ((0:PFC p):OnePoint (PFC p)) then a else if v = ((1:PFC p):OnePoint (PFC p)) then b else c
open Classical in
/-- 构造有限集oneMod3 -/
def oneMod3 (p:ℕ) [Fact p.Prime]:Finset (OnePoint (PFC p)) :=
  {((0:PFC p):OnePoint (PFC p)), ((1:PFC p):OnePoint (PFC p)), OnePoint.infty}
/-- 要求SFSrModules含质量及pos -/
structure SFSrModules (m:ℕ) {M:FMS.{0} (PFC p)} (κ:ℝ) (ζ:sr5 p m → M.F):Prop where
  mass:M.mass = 1
  pos:0 < κ
  bot:ζ ⊥ = 0
  top:ζ ⊤ = 0
  mod: ∀ N N', ModulesH N → ModulesH N' → (APF.RMA.box (ζ N) (ζ N')) = (APF.RMA.box (ζ (N ⊔ N')) (ζ (N ⊓ N')))
  hMatEqBot: ∀ N N':sr5 p m, N.FG → N'.FG → cPair (ζ N) (ζ N') = κ*logbSg (N ⊓ N') ⊥
  matEqMul10: ∀ N C:sr5 p m, N.FG → AtTopH4 C → cPair (ζ N) (ζ C) = -(κ*logbSg N C)
  matEqTop: ∀ C C':sr5 p m, AtTopH4 C → AtTopH4 C' → cPair (ζ C) (ζ C') = κ*logbSg ⊤ (C ⊔ C')
/-- SFFlatModules含flat及normal -/
structure SFFlatModules (m:ℕ) {M:FMS.{0} (PFC p)} (κ:ℝ) (ζ:sr5 p m → M.F):Prop extends SFSrModules m κ ζ where
  flat: ∀ g, SmulInfixl {y | Cone (ζ '' {N | ArH g N}) y}
  normal: ∀ g y, Cone (ζ '' {N | ArH g N}) y → SubEqCases y
  base: ∀ g, sm34 p (oneMod3 p) (oneMod8 (ζ (.span _ {ResGeo.column g 0})) (ζ (sr63 g 1)) (ζ (.span _ {ResGeo.column g 1}))) =
    sm34 p (oneMod3 p) (oneMod8 (ζ (sr63 g 0)) (ζ (.span _ {ResGeo.column g 0+ResGeo.column g 1})) (ζ (.span _ {ResGeo.column g 1})))
  zMod_43: ∀ g (s:ZMod p),
    frobLim p (oneMod3 p) (oneMod8 (ζ (.span _ {ResGeo.column g 0})) (ζ (sr63 g 1)) (ζ (.span _ {ResGeo.column g 1}))) (ptEmb p s) =
      (APF.RMA.box (ζ (.span _ {ResGeo.column g 0, ResGeo.column g 1})) (ζ (sr63 g s.val)))
/-- SFModules含act及ζ -/
structure SFModules (m:ℕ) (Ω:FMS.{0} (PFC p)) (κ:ℝ) where
  act:FMS.AppD (stabPow p m) Ω
  ζ:sr5 p m → Ω.F
  bGt:SFFlatModules m κ ζ
  zMod_5: ∀ g N, ModulesH N → act.lmIff g (ζ N) = ζ (valStrictBd g N)
  zMod_10: ∀ g l j, j ≤ m+1 → ∃ (M:FMS.{0} (PFC p)) (φ:Ω.toSMS.Hom M.toSMS) (h:FMS.SubAppH φ) (o:M.F),
    L2F.IsOpp (FMS.mapF φ (h Unit) (ζ (isHomMap (ResGeo.column g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = isHomMap (ResGeo.column g l) j') ∨ RkH g l N →
      L2F.stepCan (FMS.mapF φ (h Unit) (ζ (isHomMap (ResGeo.column g l) j))) o (FMS.mapF φ (h Unit) (ζ N))
variable [NeZero p] {W:ResGG p} {n:ℕ}
/-- SmModules含Ω及X -/
structure SmModules (ζ:Ultralimits.BotCases W n) (κ:ℝ) {σ:Type} (j:σ → ℕ) (E:σ × Bool → MSS → ZMod (p^n)) where
  Ω:σ → FMS.{0} (PFC p)
  X: ∀ β, SFModules (j β) (Ω β) κ
  φ: ∀ β, (Ω β).toSMS.Hom W.M.toSMS
  logAbs: ∀ β, FMS.SubAppH (φ β)
  suppE: ∀ β β' N N', β ≠ β' → ModulesH N → ModulesH N' →
    cPair (FMS.mapF (φ β) (logAbs β Unit) ((X β).ζ N)) (FMS.mapF (φ β') (logAbs β' Unit) ((X β').ζ N')) = 0
  zMod_27: ∀ β (y:ZMod (p^n)) (i:Fin n), (i:ℕ) ≤ j β →
    FMS.mapF (φ β) (logAbs β Unit) ((X β).ζ (isHomMap (bVec 0+lowDigits p (j β+1) y • bVec 1) (i+1))) =
      ζ (fun _:Unit => E (β, false)+y • E (β, true)) (Pi.single ((), i) 1)
  pairA: ∀ β (i:Fin n), (i:ℕ) ≤ j β →
    FMS.mapF (φ β) (logAbs β Unit) ((X β).ζ (isHomMap (bVec 1) (i+1))) = ζ (fun _:Unit => E (β, true)) (Pi.single ((), i) 1)
/-- 要求ValMvP含pos及zeta -/
structure ValMvP (ζ:Ultralimits.BotCases W n) (κ:ℝ):Prop where
  pos:0 < κ
  zeta: ∃ κ₁ l, Ultralimits.SmOnePt ζ κ κ₁ l
  normal: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) a,
    LocU (fun ω α => E α ω) → SubEqCases (ζ E a)
  blocks: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (j:σ → ℕ) (E:σ × Bool → MSS → ZMod (p^n)),
    (∀ β, j β < n) → LocU (fun ω α => E α ω) → Nonempty (SmModules ζ κ j E)
end APF.PPM
end
end

/- P.M44058 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.IncludeEquiv
open RMA ResGeo BinFm
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X]
omit [CAT0 X] in
/-- 线性组合证双向比较得u=w -/
theorem uEqW {u w:X} (h:radius u^2 ≤ radius w^2) (h':radius w^2 ≤ cPair u w):u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [intIoi u w]) (sq_nonneg _)))
/-- 线性组合证双向比较得x=y -/
theorem xEqY26 {x y:X} {r:ℝ} (hx:radius x^2 ≤ r) (hy:radius y^2 ≤ r) (h:r ≤ radius (CAT0.mid x y)^2) :
    x = y := by
  have cn := CAT0.distBd20 x y 0
  simp only [dist_comm (0:X)] at cn
  change radius _^2 ≤ (radius x^2+radius y^2)/2-_ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
/-- 化简得radius (CAT0.mid x y)^2≤r -/
theorem midLeR {x y:X} {r:ℝ} (hx:radius x^2 ≤ r) (hy:radius y^2 ≤ r) :
    radius (CAT0.mid x y)^2 ≤ r := by
  have cn := CAT0.distBd20 x y 0
  simp only [dist_comm (0:X)] at cn
  change radius _^2 ≤ (radius x^2+radius y^2)/2-_ at cn
  linarith [sq_nonneg (dist x y)]
/-- 改写得r≤cPair z (CAT0.mid x y) -/
theorem rLeMat3 {z x y:X} {r:ℝ} (hx:r ≤ cPair z x) (hy:r ≤ cPair z y):r ≤ cPair z (CAT0.mid x y) := by
  rw [midId, matE2]
  push_cast
  linarith [matBd z x y]
/-- 分情形时用cPair u y控制差 -/
theorem powLeMat6 {t u y:X} {δ:ℝ} (h:radius t^2 ≤ cPair t u) (opTgt:dist t y ≤ δ) :
    radius y^2-3*radius u*δ-δ^2 ≤ cPair u y := by
  have t0 := valNN t
  have u0 := valNN u
  have δ0:0 ≤ δ := dist_nonneg.trans opTgt
  have short:radius t ≤ radius u := by
    have := h.trans ((le_abs_self _).trans (matLeMul t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have triA:radius y ≤ radius t+δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl opTgt)
  have sq := pow_le_pow_left₀ (valNN y) triA 2
  have evalBd := (matLeDist u t y).trans (mul_le_mul_of_nonneg_left opTgt u0)
  rw [matE u t] at evalBd
  nlinarith [mul_le_mul_of_nonneg_right short δ0]
omit [CAT0 X] in
/-- 化简得radius w^2≤cPair u w -/
theorem powLeMat9 {u w:X} (C:ℝ)
    (h: ∀ t:ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C*t ∧ (1-C*t)*radius w'^2 ≤ cPair u w') :
    radius w^2 ≤ cPair u w := by
  have small: ∀ n:ℕ, (1:ℝ)/(n+1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' opTgt le using fun n:ℕ => h (1/(n+1)) (by positivity) (small n)
  have zero:Tendsto (fun n:ℕ => C*(1/(n+1:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim:Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) opTgt zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0:X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((contGtMat.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone
section MvPBall
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c:OnePoint K} (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c)
include hab hac hbc
/-- 比较radius第1参数的影响 -/
theorem updateIffLe {z:OnePoint K → M.F} (topA:L2F.IsOpp (z a) (z c)) (s:OnePoint K) :
    radius (frobLim p {a, b, c} z s) ≤ radius (z b) := by
  have zero:frobLim p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [offRangeEq p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), injInjEq p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, topA]
    intro v hvAux hv'
    obtain rfl:v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using hvAux
    exact Function.update_self ..
  have evalBd := distBd8 p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at evalBd
  exact evalBd
/-- 比较radius第1参数的影响 -/
theorem cardBd34 {z z':OnePoint K → M.F} {V V':M.F} (hV:L2F.IsOpp V V') (topA:L2F.IsOpp (z a) (z c))
    (hk: ∀ v ∈ ({a, b, c}:Finset (OnePoint K)), L2F.stepCan V V' (z v)) (ha:z' a = z a) (hb:z' b = z b)
    (hc:z' c = (APF.RMA.box (z c) V)):radius (sm34 p {a, b, c} z') ≤ radius (APF.RMA.box V (z b)) := by
  have sum: ∀ f:OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a+(f b+f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep:frobLim p {a, b, c} z' a = (APF.RMA.box (frobLim p {a, b, c} z a) V) := by
    have := sum6 p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvAux
    rcases hvAux with rfl | rfl | rfl <;> simp [*]
  have up := hV.matNonpos (frobLim p {a, b, c} z a)
  have pos := matBd6 p {a, b, c} z a V'
  have isNonarchimedeanFactorial := (hV.sEqStep _).1 (hk a (by simp))
  have cardFac := (hV.sEqStep _).1 (hk b (by simp))
  have toSrA := (hV.sEqStep _).1 (hk c (by simp))
  have topE := topA.matNonpos V
  have short := pow_le_pow_left₀ (valNN _) (updateIffLe p hab hac hbc topA a) 2
  rw [sum] at pos
  rw [matE V, matE V] at topE
  refine (sq_le_sq₀ (valNN _) (valNN _)).1 ?_
  rw [smId7 p _ _ a, keep, powEqMat, powEqMat, matE V]
  linarith
omit hab hac hbc [DecidableEq (OnePoint K)] in
/-- 用cPair控制幂 -/
theorem powLeMat7 {N:Finset (OnePoint K)} {z r z':OnePoint K → M.F} (e: ∀ v ∈ N, z' v = (APF.RMA.box (z v) (r v)))
    (pos: ∀ v ∈ N, ∀ s, 0 ≤ cPair (r v) (frobLim p N z s)):radius (sm34 p N z)^2 ≤ cPair (sm34 p N z) (sm34 p N z') := by
  have H := sm52 p N z
  refine H.eq.ge.trans (le_trans ?_ ((sm52 p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v hvAux => ?_) _
  have sumSm2:0 ≤ cPair (monEnd.coeffEqSupp _ (r v)) (sm34 p N z) :=
    ge_of_tendsto' (monEnd.tendstoGtMat _ _) fun s => by rw [monEnd.zId3, smId2]; exact pos v hvAux s
  rw [e v hvAux]
  linarith [monEnd.addBd8 (sm34 p N z) v (z v) (r v)]
end MvPBall
section CoprimeCardCondition
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} (a b c:M.F)
/-- 核验素幂滤过中的OnePoint -/
theorem sfNe:((0:PFC p):OnePoint (PFC p)) ≠ ((1:PFC p):OnePoint (PFC p)) :=
  fun e => zero_ne_one (OnePoint.coe_injective e)
/-- 按定义，将oneMod8值化为a -/
theorem sfEqA:oneMod8 a b c ((0:PFC p):OnePoint (PFC p)) = a := ite_eq_left rfl
/-- 按定义，将oneMod8值化为b -/
theorem sfEqB:oneMod8 a b c ((1:PFC p):OnePoint (PFC p)) = b := by
  rw [oneMod8, ite_eq_right sfNe.symm, ite_eq_left rfl]
/-- 推出oneMod8 a b c OnePoint.infty=c -/
theorem oneEqC:oneMod8 a b c OnePoint.infty = c := by
  rw [oneMod8, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
/-- 分类得P (oneMod8 a b c v) -/
theorem unfoldOnePt {P:M.F → Prop} (ha:P a) (hb:P b) (hc:P c) (v:OnePoint (PFC p)):P (oneMod8 a b c v) := by
  unfold oneMod8
  split_ifs <;> assumption
/-- 分类证oneMod8与box换序 -/
theorem unfoldEq2 (a' b' c':M.F) (v:OnePoint (PFC p)) :
    oneMod8 (APF.RMA.box a a') (APF.RMA.box b b') (APF.RMA.box c c') v = (APF.RMA.box (oneMod8 a b c v) (oneMod8 a' b' c' v)) := by
  unfold oneMod8
  split_ifs <;> rfl
variable {V V':M.F} (hV:L2F.IsOpp V V') (isNonarchimedeanFactorial:L2F.stepCan V V' a) (cardFac:L2F.stepCan V V' b) (toSrA:L2F.stepCan V V' c)
include hV isNonarchimedeanFactorial cardFac toSrA
/-- 比较radius第1参数的影响 -/
theorem cardNeLe (topA:L2F.IsOpp a c):radius (sm34 p (oneMod3 p) (oneMod8 a b (APF.RMA.box c V))) ≤ radius (APF.RMA.box V b) := by
  classical
  have := cardBd34 p sfNe (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := oneMod8 a b c)
    (z' := oneMod8 a b (APF.RMA.box c V)) hV (by rwa [sfEqA, oneEqC]) (fun v _ => unfoldOnePt isNonarchimedeanFactorial cardFac toSrA v)
    (by rw [sfEqA, sfEqA]) (by rw [sfEqB, sfEqB]) (by rw [oneEqC, oneEqC])
  rw [sfEqB] at this
  convert this
  ext v
  simp [oneMod3]
/-- 比较radius第1参数的影响 -/
theorem cardNeLe2 (topA:L2F.IsOpp b c):radius (sm34 p (oneMod3 p) (oneMod8 a b (APF.RMA.box c V))) ≤ radius (APF.RMA.box V a) := by
  classical
  have := cardBd34 p sfNe.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := oneMod8 a b c)
    (z' := oneMod8 a b (APF.RMA.box c V)) hV (by rwa [sfEqB, oneEqC]) (fun v _ => unfoldOnePt isNonarchimedeanFactorial cardFac toSrA v)
    (by rw [sfEqB, sfEqB]) (by rw [sfEqA, sfEqA]) (by rw [oneEqC, oneEqC])
  rw [sfEqA] at this
  convert this
  ext v
  simp [oneMod3, or_left_comm]
end CoprimeCardCondition
/-- 推出StabFix Z (frobLim p N z s) -/
theorem smMat32 {p:ℕ} [Fact p.Prime] {W:ResGG p} {Γ:Type} {Z:MSS → Γ} {N:Finset (OnePoint (PFC p))}
    {z:OnePoint (PFC p) → W.M.F} (hz: ∀ v ∈ N, StabFix Z (z v)) (s):StabFix Z (frobLim p N z s) := fun g hg =>
  (appRange p _ _ _ (W.act.hom g) (W.rank_act g Unit)).symm.trans (rangeOnePtEq p _ _ _ _ fun v hvAux => hz v hvAux g hg)
end APF.PPM.IncludeEquiv
end
end

/- P.M30217 -/
section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA
/-- 将映射写作gaussianReal值 -/
theorem sumEqReal2 {ι:Type} [Fintype ι] (μ:Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h: ∀ a:ι → ℝ≥0, ∃ v:ℝ≥0, μ.map (fun x => ∑ i, (a i:ℝ)*x i) = gaussianReal 0 v) (c:ι → ℝ) :
    μ.map (fun x => ∑ i, c i*x i) = gaussianReal 0 (∑ i, ∑ k, c i*c k * ∫ x, x i*x k ∂μ).toNNReal :=
  valAuxL.sumEqReal2 (X := fun i (x:ι → ℝ) => x i) measurable_pi_apply h c
/-- 逐点，把μ化为Measure.pi -/
theorem mes42 {ι:Type} [Fintype ι] (μ:Measure (ι → ℝ)) [IsProbabilityMeasure μ] (v:ι → ℝ≥0)
    (h: ∀ c:ι → ℝ, μ.map (fun x => ∑ i, c i*x i) = gaussianReal 0 (∑ i, (c i^2).toNNReal*v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  set c:ι → ℝ := fun i => φ (Pi.single i 1) with hc
  have form: ⇑φ = fun x => ∑ i, c i*x i := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, smul_eq_mul, hc, mul_comm]
  have single: ∀ i, ⇑(φ.comp (.single ℝ (fun _ => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [form, Pi.single_apply]
  rw [charFunDual_pi]
  simp only [charFunDual_eq_charFun_map_one, single, gaussianReal_map_const_mul]
  rw [form, h]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Real.coe_toNNReal _ (sq_nonneg _)]
variable {L:Type} [CRL L]
/-- 改写得SubEqCases y -/
theorem SubEqCases.valToNNRealCoe {y:L2F L} {v:ℝ≥0} (h:y.rankMes = gaussianReal 0 v):SubEqCases y := by
  rw [SubEqCases, L2F.powEqInt, h, valAuxL.gsEqV, Real.toNNReal_coe]
/-- 改写证y.rankMes为零 -/
theorem SubEqCases.subA2 {y:L2F L} (h:SubEqCases y) (h0:y ≠ 0) (a:ℝ):y.rankMes {a} = 0 := by
  have pos:0 < radius y^2 := pow_pos ((valNN y).lt_of_ne' (mt iffEqZeroDist.1 h0)) 2
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 pos).ne'
  rw [h, measure_singleton]
/-- 改写得totalRank L=1 -/
theorem SubEqCases.eNNRealLeMetric {y:L2F L} (h:SubEqCases y):totalRank L = 1 := by
  rw [← L2F.rankuniv y, h, probReal_univ]
/-- 化简得ResGeo.IntgFac y -/
theorem SubEqCases.spanGtIndicator {y:L2F L} (h:SubEqCases y):ResGeo.IntgFac y := fun k => by
  rw [h, valAuxL.gsRealId2, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gsEqFac]
  exact ⟨(intgGtReal2 _).const_mul _, (mul_comm _ _).le⟩
section Cells
variable {Ω:Type} [MeasurableSpace Ω] (C:MsSpaceCell Ω L)
/-- 归纳，把和式化为ResGeo.boxSum -/
private theorem subEqSpan {J:Type} (s:Finset J) (g:J → Lp ℝ 2 C.ν) :
    C.subMemL (∑ j ∈ s, g j) = ResGeo.boxSum s fun j => C.subMemL (g j) := by
  rw [ResGeo.boxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact C.subEqZero
  | cons j l ih => rw [List.map_cons, List.sum_cons, C.subMemE, ih, List.map_cons, List.foldr_cons]
/-- 验证总测度等于一 -/
private theorem isProbMeasAux5 (h:totalRank L = 1):IsProbabilityMeasure C.ν :=
  isProbabilityMeasure_iff_real.2 (by rw [← C.hCellEqReal _ .univ, C.hCellEqTop]; exact h)
variable {C} {z:L2F L} {μ:Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (measurableSetReal: ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g:Lp ℝ 2 C.ν} {g':Ω → ℝ} (hg:Measurable g') (eg:g =ᵐ[C.ν] g')
include measurableSetReal hg eg
/-- 把L2F.rankMeas化为映射 -/
private theorem subMem14:L2F.rankMeas (C.subMemL g) z = μ.map fun q => (g' q.1, q.2) :=
  L2F.mesE _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.subMemEqCell g hg eg]
    exact measurableSetReal _ _ (hg measurableSet_Ici)
/-- 把rankMes化为和 -/
private theorem subMemEqAdd (b:ℝ≥0):(APF.RMA.box (b • z) (C.subMemL g)).rankMes = μ.map fun q => g' q.1+b*q.2 := by
  have scale := L2F.mes13 1 b (C.subMemL g) z
  rw [L2F.evalIffEqX, ← L2F.arLeftMat, subMem14 measurableSetReal hg eg, Measure.map_map (by fun_prop) (by fun_prop)] at scale
  rw [boxMidEqL, L2F.mes9, scale, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_one, one_mul]
end Cells
section EtaleCoordinates_2
variable {J:Type} [Fintype J] (C:MsSpaceCell (J → ℝ) L) {x:J → L2F L} {f:J → Lp ℝ 2 C.ν}
  (hf: ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx: ∀ j, C.subMemL (f j) = x j)
include hf hx
/-- 使C.subMemL g与数乘相等 -/
private theorem subEqSpan2 (a:J → ℝ≥0): ∃ g:Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j:ℝ)*q j) ∧
    C.subMemL g = ResGeo.boxSum Finset.univ fun j => a j • x j := by
  refine ⟨∑ j, (a j:ℝ) • f j, ?_, by simp only [subEqSpan, C.subMemE2, hx]⟩
  have term: ∀ j, ⇑((a j:ℝ) • f j) =ᵐ[C.ν] fun q => (a j:ℝ)*q j :=
    fun j => (Lp.coeFn_smul _ _).trans ((hf j).const_smul (a j:ℝ))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => (a j:ℝ) • f j, ae_all_iff.2 term] with q sum hq
  rw [sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hq j
omit [Fintype J] in
/-- 将积分化为cPair (x j) (x k) -/
private theorem intEqMat (j k:J): ∫ q, q j*q k ∂C.ν = cPair (x j) (x k) := by
  rw [← hx, ← hx, L2F.lowE, C.subMem14, Measure.map_congr ((hf j).prodMk (hf k)),
    integral_map (by fun_prop) (by fun_prop)]
end EtaleCoordinates_2
/-- 选取函数μ满足μ.map -/
theorem sumEqReal {J:Type} [Fintype J] (C:MsSpaceCell (J → ℝ) L) {x:J → L2F L} {f:J → Lp ℝ 2 C.ν}
    (hf: ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx: ∀ j, C.subMemL (f j) = x j) {z:L2F L} (hz: ∀ a, C.MsSetCell (z.step a))
    (h: ∀ (a:J → ℝ≥0) (b:ℝ≥0), SubEqCases (APF.RMA.box (b • z) (ResGeo.boxSum Finset.univ fun j => a j • x j))) :
    ∃ μ:Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c:J → ℝ) (b:ℝ), μ.map (fun q => ∑ j, c j*q.1 j+b*q.2) = gaussianReal 0
        (∑ j, ∑ k, c j*c k*cPair (x j) (x k)+2*b * ∑ j, c j*cPair (x j) z+b^2*radius z^2).toNNReal := by
  obtain ⟨μ, _, fst, snd, measurableSetReal, -⟩ := C.realEqCell hz
  have arithmeticOrder:IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by
    rw [← (h 0 0).eNNRealLeMetric, ← L2F.rankuniv z, ← snd, map_measureReal_apply measurable_snd .univ, Set.preimage_univ])
  refine ⟨μ, arithmeticOrder, fst, measurableSetReal, fun c b => ?_⟩
  let X:Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have measGt: ∀ i, Measurable (X i) := by rintro (_ | j) <;> simp only [X, Option.elim] <;> fun_prop
  have cone: ∀ a:Option J → ℝ≥0, ∃ v:ℝ≥0, μ.map (fun q => ∑ i, (a i:ℝ)*X i q) = gaussianReal 0 v := by
    intro a
    obtain ⟨g, eg, subMemL⟩ := subEqSpan2 C hf hx fun j => a (some j)
    have normal := h (fun j => a (some j)) (a none)
    rw [SubEqCases, ← subMemL, subMemEqAdd measurableSetReal (by fun_prop) eg] at normal
    exact ⟨_, by simpa only [Fintype.sum_option, X, Option.elim, add_comm] using normal⟩
  have matrixLog: ∀ j k, ∫ q, q.1 j*q.1 k ∂μ = cPair (x j) (x k) := fun j k => by
    rw [← intEqMat C hf hx, ← fst, integral_map (by fun_prop) (by fun_prop)]
  have xz: ∀ j, ∫ q, q.1 j*q.2 ∂μ = cPair (x j) z := fun j => by
    rw [← hx, L2F.lowE, subMem14 measurableSetReal (measurable_pi_apply j) (hf j), integral_map (by fun_prop) (by fun_prop)]
  have inlEqPow: ∀ j, ∫ q, q.2*q.1 j ∂μ = cPair (x j) z := fun j => by simpa only [mul_comm] using xz j
  have zzA: ∫ q, q.2*q.2 ∂μ = radius z^2 := by
    rw [L2F.powEqInt, ← snd, integral_map (by fun_prop) (by fun_prop)]
    simp only [sq]
  have law := valAuxL.sumEqReal2 measGt cone fun i => i.elim b c
  simp only [Fintype.sum_option, X, Option.elim, matrixLog, xz, inlEqPow, zzA, Finset.sum_add_distrib] at law
  simp only [add_comm (∑ j, c j*_) (b*_)]
  rw [law]
  congr 2
  simp only [mul_comm (c _) b, mul_assoc, ← Finset.mul_sum]
  ring
/-- 把C.ν化为Measure.pi -/
theorem mes21 {J:Type} [Fintype J] (C:MsSpaceCell (J → ℝ) L) {x:J → L2F L} {f:J → Lp ℝ 2 C.ν}
    (hf: ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx: ∀ j, C.subMemL (f j) = x j)
    (h: ∀ a:J → ℝ≥0, SubEqCases (ResGeo.boxSum Finset.univ fun j => a j • x j))
    (suppE: ∀ j k, j ≠ k → cPair (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (radius (x j)^2).toNNReal := by
  have := isProbMeasAux5 C (h 0).eNNRealLeMetric
  refine mes42 _ _ fun c => (sumEqReal2 C.ν (fun a => ?_) c).trans ?_
  · obtain ⟨g, eg, subMemL⟩ := subEqSpan2 C hf hx a
    have normal := h a
    rw [SubEqCases, ← subMemL, C.subMem6, Measure.map_congr eg] at normal
    exact ⟨_, normal⟩
  · have diag: ∀ j, ∑ k, c j*c k*cPair (x j) (x k) = c j^2*radius (x j)^2 := fun j => by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by rw [suppE j k hk.symm, mul_zero],
        matEqPow, ← sq]
    simp only [intEqMat C hf hx, diag, ← Real.toNNReal_mul (sq_nonneg _)]
    rw [Real.toNNReal_sum_of_nonneg fun j _ => by positivity]
/-- 化简传递SubEqCases条件 -/
theorem commSmul {V V' z:L2F L} (o:L2F.IsOpp V V') (k:L2F.stepCan V V' z)
    (h: ∀ a b:ℝ≥0, SubEqCases (APF.RMA.box (a • z) (b • V))) (c:ℝ≥0):SubEqCases (APF.RMA.box z (c • V')) := by
  have comm:L2F.TopConst (fun _:Unit => V) fun _ => V' := ⟨fun _ => o, fun _ _ => ⟨o.constSmul, o.constConst⟩⟩
  obtain ⟨C, coord, comapBdL⟩ := comm.cellIff
  obtain ⟨f, efA, subMemL, nBound_8⟩ := L2F.univLeAdd C coord ()
  obtain ⟨μ, _, -, measurableSetReal, law⟩ := sumEqReal C (x := fun _ => V) (f := fun _ => f) (fun _ => efA) (fun _ => subMemL)
    (fun a => comapBdL _ fun _ => k a) fun a b => by simpa using h b (a ())
  have eg: ⇑((c:ℝ) • -f) =ᵐ[C.ν] fun q => ∑ j, -(c:ℝ)*q j := by
    filter_upwards [Lp.coeFn_smul (c:ℝ) (-f), Lp.coeFn_neg f, efA] with q h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃]
    simp
  have box := subMemEqAdd measurableSetReal (by fun_prop) eg 1
  rw [one_smul, C.subMemE2, nBound_8] at box
  exact .valToNNRealCoe (box.trans (law (fun _ => -c) _))
end APF.PPM
end
end

/- P.M48660 -/
section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace APF.PPM
open ResGeo RMA
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense]
/-- 化简得SubEqCases y -/
private theorem varReal {L:Type} [CRL L] {y:L2F L} {c:ℝ≥0} (h:y.rankMes = gaussianReal 0 c) :
    SubEqCases y := by
  have var: ∫ a, a^2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [SubEqCases, L2F.powEqInt, h, var, Real.toNNReal_coe]
/-- 用varReal推出SubEqCases -/
theorem spanGtIndicator2 (D:DigMod W) (hp:3 ≤ p) {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → ZMod p}
    (hE:LocU fun ω α => E α ω) (γ:σ → ℝ → ℝ≥0) (hγ: ∀ α, IsBddWt p (γ α)) :
    SubEqCases (boxSum Finset.univ fun α => D.wtFilt (γ α) (E α)) := by
  have arithmeticOrder:IsProbabilityMeasure (D.bddDegMem γ E).rankMes :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((L2F.rankuniv _).trans W.mass)⟩
  exact varReal (y := D.bddDegMem γ E) (gsReal6
    (c := ⟨∑ α, radius (D.wtFilt (γ α) (E α))^2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((L2F.memLpA _).integrable one_le_two) fun _ _ _ h => intEqIndicator D hγ hE hp h)
end APF.PPM
end
end

/- P.M91774 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.AddIsComplIff
open ResGeo
variable {p m:ℕ} [Fact p.Prime]
omit [Fact (Nat.Prime p)] in
/-- 改写证幂为零 -/
theorem zEqZero {e:ℕ} (h:m+1 ≤ e):(p:ZMod (p^(m+1)))^e = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h
omit [Fact (Nat.Prime p)] in
/-- 用c=0刻画幂 -/
theorem zModIff3 {c:ZMod (p^(m+1))}:(p:ZMod (p^(m+1)))^(m+1) ∣ c ↔ c = 0 := by
  rw [zEqZero le_rfl, zero_dvd_iff]
/-- 用p^a∣v刻画幂 -/
theorem zIffPow {a:ℕ} (h:a ≤ m+1) (v:ℕ) :
    (p:ZMod (p^(m+1)))^a ∣ (v:ZMod (p^(m+1))) ↔ p^a ∣ v := by
  have := polyIffCoeff h (v:ZMod (p^(m+1))) 0
  rw [sub_zero, polyEqMod h, polyEqMod h, map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at this
  exact this.symm
/-- 用幂刻画积 -/
theorem zModIff2 {a:ℕ} (h:a ≤ m+1) (b:ℕ) (c:ZMod (p^(m+1))) :
    (p:ZMod (p^(m+1)))^a ∣ (p:ZMod (p^(m+1)))^b*c ↔ (p:ZMod (p^(m+1)))^(a-b) ∣ c := by
  obtain ⟨v, rfl⟩ := ZMod.natCast_zmod_surjective c
  rw [← Nat.cast_pow p b, ← Nat.cast_mul, zIffPow h, zIffPow ((Nat.sub_le a b).trans h)]
  rcases le_total a b with le | le
  · rw [Nat.sub_eq_zero_of_le le, pow_zero]
    exact iff_of_true ((pow_dvd_pow p le).mul_right v) (one_dvd v)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out:p.Prime).pos b)]
/-- 改写证整数运算证幂非零 -/
theorem zNeZero12 {e:ℕ} (h:e ≤ m):(p:ZMod (p^(m+1)))^e ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out:p.Prime).one_lt]
  omega
/-- 化简证1:ZMod (p^(m+1))非零 -/
theorem one_ne_zero':(1:ZMod (p^(m+1))) ≠ 0 := by
  simp
/-- 改写证digitAt为零的判据 -/
theorem zModIff5 {c:ZMod (p^(m+1))}:digitAt p 0 c = 0 ↔ (p:ZMod (p^(m+1))) ∣ c := by
  have := zIffPow (p := p) (a := 1) (Nat.le_add_left 1 m) c.val
  rw [pow_one, pow_one, ZMod.natCast_zmod_val] at this
  rw [digitAt, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff, this]
/-- 将addOrderOf值化为p^i -/
theorem addEqPow {i:ℕ} (hi:i ≤ m+1):addOrderOf ((p:ZMod (p^(m+1)))^(m+1-i)) = p^i := by
  have pos:0 < p := (Fact.out:p.Prime).pos
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_pos pos _).ne',
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le _ _)), Nat.pow_div (Nat.sub_le _ _) pos, Nat.sub_sub_self hi]
/-- 用条件集定义box -/
def box (g:stabPow p m) (e:ℕ → ℕ):sr5 p m := {
  carrier := {a | ∀ l, (p:ZMod (p^(m+1)))^e l ∣ g.1.symm a l}, add_mem' ha hb l := by
    rw [map_add, Finsupp.add_apply]
    exact dvd_add (ha l) (hb l)
  zero_mem' l := by simp
  smul_mem' c a ha l := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (ha l).mul_left c }
variable {g:stabPow p m} {e e':ℕ → ℕ} {N:sr5 p m}
omit [Fact (Nat.Prime p)] in
/-- 按定义证属于box g e的判据 -/
theorem piGtIcc {a:VecPow p m}:a ∈ box g e ↔ ∀ l, (p:ZMod (p^(m+1)))^e l ∣ g.1.symm a l := Iff.rfl
omit [Fact (Nat.Prime p)] in
/-- 推出c•ResGeo.column g l∈box g e -/
theorem rkBox {c:ZMod (p^(m+1))} {l:ℕ} (h:(p:ZMod (p^(m+1)))^e l ∣ c) :
    c • ResGeo.column g l ∈ box g e := fun k => by
  rw [map_smul, LinearEquiv.symm_apply_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  rcases eq_or_ne k l with rfl | ne
  · rwa [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne ne]
    exact dvd_zero _
omit [Fact (Nat.Prime p)] in
/-- 逐项，将a展开为有限和 -/
theorem aEqSupp (g:stabPow p m) (a:VecPow p m):a = ∑ l ∈ (g.1.symm a).support, g.1.symm a l • ResGeo.column g l := by
  conv_lhs => rw [← g.1.apply_symm_apply a, ← (g.1.symm a).sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
omit [Fact (Nat.Prime p)] in
/-- 分情形得box g e≤N -/
theorem boxLePow (h: ∀ l, e l ≤ m → (p:ZMod (p^(m+1)))^e l • ResGeo.column g l ∈ N):box g e ≤ N := fun a ha => by
  rw [aEqSupp g a]
  refine N.sum_mem fun l _ => ?_
  obtain ⟨c, hc⟩ := ha l
  rw [hc, mul_comm, mul_smul]
  rcases le_or_gt (e l) m with le | lt
  · exact N.smul_mem c (h l le)
  · rw [zEqZero lt, zero_smul, smul_zero]
    exact N.zero_mem
omit [Fact (Nat.Prime p)] in
/-- 比较box在e和e'处 -/
theorem boxBd (h: ∀ l, e' l ≤ e l):box g e ≤ box g e' := fun _ ha l => (pow_dvd_pow _ (h l)).trans (ha l)
omit [Fact (Nat.Prime p)] in
/-- 改写证核对boxE3的box变换 -/
theorem boxE3:box g e ⊔ box g e' = box g fun l => min (e l) (e' l) := by
  refine le_antisymm (sup_le (boxBd fun _ => min_le_left _ _) (boxBd fun _ => min_le_right _ _))
    (boxLePow fun l _ => ?_)
  rcases le_total (e l) (e' l) with le | le
  · exact Submodule.mem_sup_left (rkBox (by rw [min_eq_left le]))
  · exact Submodule.mem_sup_right (rkBox (by rw [min_eq_right le]))
omit [Fact (Nat.Prime p)] in
/-- 化简证核对boxE4的box变换 -/
theorem boxE4:box g e ⊓ box g e' = box g fun l => max (e l) (e' l) := by
  refine le_antisymm (fun a ha l => ?_)
    (le_inf (boxBd fun _ => le_max_left _ _) (boxBd fun _ => le_max_right _ _))
  rcases le_total (e l) (e' l) with le | le
  · simpa only [max_eq_right le] using ha.2 l
  · simpa only [max_eq_left le] using ha.1 l
omit [Fact (Nat.Prime p)] in
/-- 化简证box为顶元 -/
theorem boxEqTop (g:stabPow p m):box g (fun _ => 0) = ⊤ := top_unique fun _ _ _ => by simp
omit [Fact (Nat.Prime p)] in
/-- 整数运算证box为底元 -/
theorem boxEqBot (g:stabPow p m):box g (fun _ => m+1) = ⊥ := bot_unique (boxLePow fun _ h => by omega)
open Classical in
omit [Fact (Nat.Prime p)] in
/-- 反证证核对span与和相等 -/
theorem spanEqBox (g:stabPow p m) (S:Set ℕ) :
    (.span _ (ResGeo.column g '' S):sr5 p m) = box g fun l => if l ∈ S then 0 else m+1 := by
  refine le_antisymm (Submodule.span_le.2 ?_) (boxLePow fun l hl => ?_)
  · rintro _ ⟨l, hl, rfl⟩
    have:(1:ZMod (p^(m+1))) • ResGeo.column g l ∈ box g fun l => if l ∈ S then 0 else m+1 :=
      rkBox (by rw [ite_eq_left hl, pow_zero])
    rwa [one_smul] at this
  · have mem:l ∈ S := by
      by_contra not
      rw [ite_eq_right not] at hl
      omega
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, mem, rfl⟩)
omit [Fact (Nat.Prime p)] in
/-- 由同余性验证IsCompl -/
theorem isComplSpan3 (g:stabPow p m) (S:Set ℕ) :
    IsCompl (.span _ (ResGeo.column g '' S):sr5 p m) (.span _ (ResGeo.column g '' Sᶜ)) := by
  rw [spanEqBox, spanEqBox, isCompl_iff, disjoint_iff, codisjoint_iff, boxE4, boxE3, ← boxEqBot g,
    ← boxEqTop g]
  constructor <;> refine congrArg _ (funext fun l => ?_) <;> by_cases hl:l ∈ S <;> simp [hl]
omit [Fact (Nat.Prime p)] in
/-- 逐点，将signE化为和 -/
theorem signEqBox (g:stabPow p m) (d:ℕ):signE g d = box g fun l => if l < d then m+1 else 0 := by
  rw [signE, spanEqBox]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl:l < d <;> simp [hl]
omit [Fact (Nat.Prime p)] in
/-- 反证，将wittVec3化为和 -/
theorem wittEqBox (g:stabPow p m) {d:ℕ} (j:Fin d → ℕ) :
    wittVec3 g j = box g fun l => if h:l < d then m+1-j ⟨l, h⟩ else m+1 := by
  refine le_antisymm (iSup_le fun l => (Submodule.span_singleton_le_iff_mem _ _).2 ?_) (boxLePow fun l hl => ?_)
  · exact rkBox (by rw [dite_eq_left l.2])
  · have lt:l < d := by
      by_contra not
      rw [dite_eq_right not] at hl
      omega
    rw [dite_eq_left lt]
    exact Submodule.mem_iSup_of_mem (⟨l, lt⟩:Fin d) (Submodule.mem_span_singleton_self _)
omit [Fact (Nat.Prime p)] in
/-- 逐点证核对和与span相等 -/
theorem wittEqSpan2 (g:stabPow p m) (d:ℕ) :
    (wittVec3 g fun _:Fin d => m+1) = .span _ (ResGeo.column g '' Set.Iio d) := by
  rw [wittEqBox, spanEqBox]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl:l < d <;> simp [hl]
omit [Fact (Nat.Prime p)] in
/-- 使ResGeo.column与和相等 -/
theorem zModE3 (s:ZMod (p^(m+1))) :
    ∃ t:stabPow p m, ResGeo.column t 0 = bVec 0+s • bVec 1 ∧ ∀ l, l ≠ 0 → ResGeo.column t l = bVec l := by
  let u:ZMod (p^(m+1)) → VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m := fun c =>
    LinearMap.id+(Finsupp.lapply 0).smulRight (c • bVec 1)
  have hSmSF10: ∀ c a, u c a = a+a 0 • c • bVec 1 := fun _ _ => rfl
  have inv: ∀ c, (u c).comp (u (-c)) = LinearMap.id := fun c => LinearMap.ext fun a => by
    rw [LinearMap.comp_apply, hSmSF10, hSmSF10]
    simp
  have inv':(u (-s)).comp (u s) = LinearMap.id := by simpa using inv (-s)
  have off: ∀ l, l ≠ 0 → u s (bVec l) = bVec l := fun l hl => by
    rw [hSmSF10, Finsupp.single_eq_of_ne hl.symm, zero_smul, add_zero]
  refine ⟨⟨LinearEquiv.ofLinearMap (u s) (u (-s)) (inv s) inv', ?_⟩, ?_, off⟩
  · exact (Filter.eventually_ne_atTop 0).mono off
  · change u s (bVec 0) = _
    rw [hSmSF10, Finsupp.single_eq_same, one_smul]
end APF.PPM.AddIsComplIff
end
end

/- P.M28404 -/
section
open Filter
noncomputable section
namespace APF.PPM.SupportedFrange
open APF.ResGeo
variable {p m:ℕ}
/-- 通过supported构造co -/
abbrev co (p m:ℕ) (s:Set ℕ):sr5 p m := Finsupp.supported _ _ s
/-- 把hyp化为补集 -/
theorem sgEqFinsupp (a:ℕ):hyp (1:stabPow p m) a = co p m {a}ᶜ := (Finsupp.supported_eq_span_single _ _).symm
/-- 把张成空间化为co -/
theorem smId68 (a:ℕ):Submodule.span _ {(bVec a:VecPow p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]
/-- 化简证属于hyp的判据 -/
theorem sgModIff2 {a:ℕ} {v:VecPow p m}:v ∈ hyp (1:stabPow p m) a ↔ v a = 0 := by
  simp [sgEqFinsupp, Finsupp.mem_supported']
/-- 改写得(co p m s).FG -/
theorem finsuppEqSpanSingle (s:Finset ℕ):(co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)
/-- 改写得AtTopH4 (co p m s) -/
theorem cofinEqAtTopSubset {s:Set ℕ} (hs:sᶜ.Finite):AtTopH4 (co p m s) := by
  rw [AtTopH4, ← Nat.cofinite_eq_atTop]
  exact hs.subset fun l hl hs => hl (Finsupp.single_mem_supported (ZMod (p^(m+1))) 1 hs)
/-- 构造IsCompl所需见证 -/
theorem isCompl2 (s:Set ℕ):IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ]⟩
/-- 用add_mem_sup推出IsCompl -/
theorem isComplSm {a:ℕ} {v:VecPow p m} (h:v a = 1):IsCompl (Submodule.span _ {v}) (hyp (1:stabPow p m) a) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hc:c = 0 := by simpa [h] using sgModIff2.1 hw'
    rw [hc, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    rw [← add_sub_cancel (w a • v) w]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (sgModIff2.2 (by simp [h]))
/-- 化简验证AtTopH4 -/
theorem sgZMod11 (a:ℕ):AtTopH4 (hyp (1:stabPow p m) a) := sgEqFinsupp (p := p) (m := m) a ▸ cofinEqAtTopSubset (by simp)
/-- 由k.mapRange构造adjTop -/
def adjTop (k:ℕ →₀ ℤ) (c:ℤ):ℕ →₀ ℤ := k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)
/-- 用外延性得adjTop k 0=0 -/
theorem valEqZero113 (k:ℕ →₀ ℤ):adjTop k 0 = 0 := by
  ext l
  simp [adjTop]
/-- 按定义求adjTop的值 -/
theorem finsuppApplyEq (k:ℕ →₀ ℤ) {c:ℤ} (hc:c ≠ 0) (l:ℕ):adjTop k c l = if k l = c then 1 else 0 := by
  rw [adjTop, Finsupp.mapRange_apply]
  exact if_congr ⟨And.left, fun h => ⟨h, h ▸ hc⟩⟩ rfl rfl
/-- 反证得∑c∈s,c•adjTop k c=k -/
theorem sumEqP (k:ℕ →₀ ℤ) {s:Finset ℤ} (hs:k.frange ⊆ s): ∑ c ∈ s, c • adjTop k c = k := by
  ext l
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (k l)]
  · by_cases h:k l = 0 <;> simp [adjTop, h]
  · intro c _ hc
    simp [adjTop, hc.symm]
  · intro hl
    have h:k l = 0 := by_contra fun h => hl (hs (Finsupp.mem_frange.2 ⟨h, l, rfl⟩))
    simp [h]
/-- 把补集化为上确界 -/
theorem finsuppUnionNe (k:ℕ →₀ ℤ) (c:ℤ):co p m {l | k l = c}ᶜ = ⨆ c':{c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]
  congr 1
  ext l
  simp
/-- 用交与并展开N -/
theorem nE14 {k:ℕ →₀ ℤ} {N:sr5 p m} (e:N = ⨆ c, N ⊓ co p m {l | k l = c}) (c:ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm (e.le.trans (iSup_le fun c' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne c' c with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finsupp.supported_mono fun l (hl:k l = c') => hl.trans_ne ne))
end APF.PPM.SupportedFrange
end
end

/- P.M61352 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {K:Type} [Field K] {M:FMS.{0} K}
section Plane
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ)
/-- 化简验证L2F.IsOpp -/
theorem SFModules.spanSF (v:VecPow p m):L2F.IsOpp (X.ζ (.span _ {bVec 0+v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c:IsCompl (.span _ {bVec 0+v.erase 0}) (hyp (1:stabPow p m) 0) := SupportedFrange.isComplSm (by simp)
  rw [L2F.IsOpp, X.bGt.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inr (SupportedFrange.sgZMod11 0)), c.sup_eq_top,
    c.inf_eq_bot, X.bGt.top, X.bGt.bot, boxEqTop]
/-- 组合MatMod数据得到mvP3 -/
def SFModules.mvP3 (v:VecPow p m):MatMod Ω := ⟨_, _, X.spanSF v⟩
/-- 取finsuppEqAdd为X.mvP3 (z•bVec 1) -/
def SFModules.finsuppEqAdd (z:ZMod (p^(m+1))):MatMod Ω := X.mvP3 (z • bVec 1)
/-- 把up化为X.ζ -/
theorem SFModules.algEqRk (z:ZMod (p^(m+1))):(X.finsuppEqAdd z).up = X.ζ (isHomMap (bVec 0+z • bVec 1) (m+1)) := by
  simp [SFModules.finsuppEqAdd, SFModules.mvP3, isHomMap]
/-- 按定义，把degEv化为X.ζ -/
theorem SFModules.stabEq2 (z:ZMod (p^(m+1))):(X.finsuppEqAdd z).degEv = X.ζ (hyp 1 0) := rfl
end Plane
variable {p n:ℕ}
/-- 用连乘定义coeff9 -/
def coeff9 (ξ:WittVector p K) (I:Fin n →₀ ℕ):K := ∏ j:Fin n, (ξ.coeff j^p^(n-1-j))^I j
/-- 要求IsLocalIdeal含zero及deg -/
structure IsLocalIdeal (N:MatMod M) (D:ℕ) (f:WittVector p K → mvMat M) (co:(Fin n →₀ ℕ) → mvMat M):Prop where
  zero:co 0 = 1
  deg: ∀ I a, N.degMinpoly p D a*co I = co I*N.degMinpoly p D (a+I.degree)
  up: ∀ ξ a b, b < a → N.degMinpoly p D a*f ξ*N.degMinpoly p D b = 0
  poly: ∀ ξ a (k:ℕ), N.degMinpoly p D a*f ξ*N.degMinpoly p D (a+k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, coeff9 ξ I • (co I*N.degMinpoly p D (a+k))
/-- PrStab含U及U_zero -/
structure PrStab [Fact p.Prime] (L:ZMod (p^n) → MatMod M) (D:ℕ) (c:ℝ) where
  U:WittVector p K → (mvMat M)ˣ
  U_zero:U 0 = 1
  co:(Fin n →₀ ℕ) → mvMat M
  optionEquivLeftCoeff:(Fin n →₀ ℕ) → mvMat M
  smE:IsLocalIdeal (L 0) D (fun ξ => (U ξ).1) co
  hGt_6:IsLocalIdeal (L 0) D (fun ξ => (U ξ)⁻¹.1) optionEquivLeftCoeff
  mvPNeEval: ∀ φ, (∀ z, (L z).CommuteIsHom φ) → (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (optionEquivLeftCoeff I)
  adjLeSm: ∀ T, (∀ z, (L z).MsSetCell T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (optionEquivLeftCoeff I) T
  castGtNe: ∀ ξ ε, SuccH (sgSub ((U ε)⁻¹*(U ξ)⁻¹*U (ξ+ε)) • (L 0).up) (L 0).up (c/(p:ℝ)^D)
  pt: ∀ z:ℤ, SuccH (sgSub (U z) • (L 0).up) (L z).up (c/(p:ℝ)^D)
end APF.PPM
end
end

/- P.M00706 -/
section
open Filter
open scoped BigOperators
noncomputable section
namespace APF.PPM
open ResGeo
variable {p m:ℕ}
/-- 通过supported构造low -/
def low (p m d:ℕ):sr5 p m := Finsupp.supported _ _ (Set.Iio d)
/-- 要求存在g实现column等式 -/
def SgRk (a:VecPow p m):Prop := ∃ g:stabPow p m, ResGeo.column g 0 = a
variable [Fact p.Prime] {A A' N N' C C':sr5 p m} {g g':stabPow p m} {d:ℕ} {j:Fin d → ℕ}
/-- 改写得N.FG↔Finite N -/
theorem iffIffFin:N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p^(m+1))), fun _ => Module.Finite.of_finite⟩
/-- 推出N.FG↔∃d,N≤low p m d -/
theorem lowIff:N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id)+1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have:Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact iffIffFin.2 (Finite.of_injective _ (Submodule.inclusion_injective le))
/-- 反证得¬ N.FG -/
theorem AtTopH4.notIffMem (h:AtTopH4 N): ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := lowIff.1 fg
  obtain ⟨l, mem, facBd⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have:l ∈ (bVec l:VecPow p m).support := by simp
  exact absurd (le mem this) (not_lt.2 facBd)
omit [Fact (Nat.Prime p)] in
/-- 由单调性得AtTopH4 N' -/
theorem AtTopH4.mono (h:AtTopH4 N) (le:N ≤ N'):AtTopH4 N' := Eventually.mono h fun _ hl => le hl
omit [Fact (Nat.Prime p)] in
/-- 推出AtTopH4 (N⊓N') -/
theorem AtTopH4.degLeN (h:AtTopH4 N) (h':AtTopH4 N'):AtTopH4 (N ⊓ N') := h.and h'
omit [Fact (Nat.Prime p)] in
/-- ⊤:sr5 p m满足AtTopH4 -/
theorem ofForallUpwards:AtTopH4 (⊤ : sr5 p m) := .of_forall fun _ => trivial
omit [Fact (Nat.Prime p)] in
/-- 推出AtTopH4 (signE g d) -/
theorem filterGeTop (g:stabPow p m) (d:ℕ):AtTopH4 (signE g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed facBd
  exact Submodule.subset_span ⟨l, facBd, fixed⟩
omit [Fact (Nat.Prime p)] in
/-- 推出AtTopH4 (hyp g l) -/
theorem filterNeTop (g:stabPow p m) (l:ℕ):AtTopH4 (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩
omit [Fact (Nat.Prime p)] in
/-- 推出(isHomMap a i).FG -/
theorem smSingleton (a:VecPow p m) (i:ℕ):(isHomMap a i).FG := Submodule.fg_span_singleton _
omit [Fact (Nat.Prime p)] in
/-- 推出(wittVec3 g j).FG -/
theorem smSup (g:stabPow p m) (j:Fin d → ℕ):(wittVec3 g j).FG := Submodule.fg_iSup _ fun _ => smSingleton _ _
/-- 群作用中有(low p m d).FG -/
theorem lowA (d:ℕ):(low p m d).FG := lowIff.2 ⟨d, le_rfl⟩
/-- 构造N.FG所需见证 -/
theorem leLowIff (h:N'.FG) (le:N ≤ N'):N.FG := by
  obtain ⟨d, le'⟩ := lowIff.1 h
  exact lowIff.2 ⟨d, le.trans le'⟩
omit [Fact (Nat.Prime p)] in
/-- 由单调性得ModulesH (N⊔N') -/
theorem ModulesH.smEqTop (h:ModulesH N) (h':ModulesH N'):ModulesH (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)
/-- 分情形得ModulesH (N⊓N') -/
theorem ModulesH.degLeN (h:ModulesH N) (h':ModulesH N'):ModulesH (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (leLowIff h inf_le_left)
  · exact h'.imp (fun h' => leLowIff h' inf_le_right) h.degLeN
omit [Fact (Nat.Prime p)] in
/-- 由单调性得ModulesH N -/
theorem ArH.inlInr11 (h:ArH g N):ModulesH N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (smSup g j)
  · exact .inr ((filterGeTop g d).mono le_sup_right)
omit [Fact (Nat.Prime p)] in
/-- 群作用中有ModulesH N -/
theorem RkH.inlInr11 {l:ℕ} (h:RkH g l N):ModulesH N := h.imp And.left And.left
omit [Fact (Nat.Prime p)] in
/-- 按定义，将low化为和 -/
private theorem lowEqAddP2282 (d:ℕ):low p m d = wittVec3 1 fun _:Fin d => m+1 := by
  rw [AddIsComplIff.wittEqSpan2, low, Finsupp.supported_eq_span_single]
  rfl
omit [Fact (Nat.Prime p)] in
/-- 化简验证IsCompl -/
private theorem isComplGtAdd2 (g:stabPow p m) (d:ℕ):IsCompl (wittVec3 g fun _:Fin d => m+1) (signE g d) := by
  simpa only [AddIsComplIff.wittEqSpan2, signE, Set.compl_Iio] using AddIsComplIff.isComplSpan3 g (Set.Iio d)
omit [Fact (Nat.Prime p)] in
/-- 推出IsCompl (low p m d) (signE 1 d) -/
private theorem isComplLow2 (d:ℕ):IsCompl (low p m d) (signE 1 d) := lowEqAddP2282 (p := p) (m := m) d ▸ isComplGtAdd2 1 d
omit [Fact (Nat.Prime p)] in
/-- 改写得C=C⊓low p m d⊔signE 1 d -/
theorem cEqLow (h: ∀ l, d ≤ l → bVec l ∈ C):C = C ⊓ low p m d ⊔ signE 1 d := by
  have le:signE 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (isComplLow2 d).sup_eq_top, inf_top_eq]
omit [Fact (Nat.Prime p)] in
/-- 推出IsCompl (low p m d) (signE 1 d) -/
theorem isComplLow (d:ℕ):IsCompl (low p m d) (signE 1 d) :=
  isComplLow2 d
omit [Fact (Nat.Prime p)] in
/-- 化简验证IsCompl -/
theorem isComplSpan (g:stabPow p m) (l:ℕ):IsCompl (.span _ {ResGeo.column g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using AddIsComplIff.isComplSpan3 g {l}
omit [Fact (Nat.Prime p)] in
/-- 验证群作用的IsCompl -/
theorem isComplGtAdd (g:stabPow p m) (d:ℕ):IsCompl (wittVec3 g fun _:Fin d => m+1) (signE g d) :=
  isComplGtAdd2 g d
omit [Fact (Nat.Prime p)] in
/-- 推出valStrictBd 1 N=N -/
theorem nId2 (N:sr5 p m):valStrictBd 1 N = N :=
  Submodule.map_id N
omit [Fact (Nat.Prime p)] in
/-- 核对valStrictBd的等式 -/
theorem mul18 (g g':stabPow p m) (N:sr5 p m):valStrictBd (g*g') N = valStrictBd g (valStrictBd g' N) :=
  Submodule.map_comp _ _ N
omit [Fact (Nat.Prime p)] in
/-- 证明valStrictBd保持并 -/
theorem smSupEq:valStrictBd g (N ⊔ N') = valStrictBd g N ⊔ valStrictBd g N' := Submodule.map_sup _ _ _
omit [Fact (Nat.Prime p)] in
/-- 证明valStrictBd保持交 -/
theorem smInfEq:valStrictBd g (N ⊓ N') = valStrictBd g N ⊓ valStrictBd g N' := Submodule.map_inf _ g.1.injective
omit [Fact (Nat.Prime p)] in
/-- 群作用中valStrictBd为底元 -/
theorem moveEqBot:valStrictBd g (⊥ : sr5 p m) = ⊥ := Submodule.map_bot _
omit [Fact (Nat.Prime p)] in
/-- 核对valStrictBd与span相等 -/
theorem span21 (s:Set (VecPow p m)):valStrictBd g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s
omit [Fact (Nat.Prime p)] in
/-- 把valStrictBd化为isHomMap -/
theorem spanSingletonEq (a:VecPow p m) (i:ℕ):valStrictBd g (isHomMap a i) = isHomMap (g.1 a) i := by
  rw [isHomMap, span21, Set.image_singleton, map_smul, isHomMap]
omit [Fact (Nat.Prime p)] in
/-- 把valStrictBd化为wittVec3 -/
theorem mul282:valStrictBd g (wittVec3 g' j) = wittVec3 (g*g') j := by
  rw [wittVec3, valStrictBd, Submodule.map_iSup]
  exact iSup_congr fun l => spanSingletonEq _ _
omit [Fact (Nat.Prime p)] in
/-- 将valStrictBd值化为hyp (g*g') l -/
theorem mul72 (l:ℕ):valStrictBd g (hyp g' l) = hyp (g*g') l := by
  rw [hyp, span21, ← Set.image_comp]
  rfl
omit [Fact (Nat.Prime p)] in
/-- 改写得(valStrictBd g N).FG↔N.FG -/
theorem iffInvCancel:(valStrictBd g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← nId2 N, ← inv_mul_cancel g, mul18]
  exact h.map _
omit [Fact (Nat.Prime p)] in
/-- 用AtTopH4 N刻画AtTopH4 -/
theorem iffEv:AtTopH4 (valStrictBd g N) ↔ AtTopH4 N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl:a = bVec l := g.1.injective (e.trans fixed.symm)
  exact ha
omit [Fact (Nat.Prime p)] in
/-- 推出ModulesH (valStrictBd g N) -/
theorem ModulesH.valStrictBd (h:ModulesH N) (g:stabPow p m):ModulesH (valStrictBd g N) := h.imp iffInvCancel.2 iffEv.2
omit [Fact (Nat.Prime p)] in
/-- 推出RkH (g*g') l (valStrictBd g N) -/
theorem RkH.valStrictBd {l:ℕ} (h:RkH g' l N) (g:stabPow p m):RkH (g*g') l (valStrictBd g N) := by
  refine h.imp (fun h => ⟨iffInvCancel.2 h.1, ?_⟩) fun h => ⟨iffEv.2 h.1, _, h.2, rfl⟩
  rw [← mul72]
  exact Submodule.map_mono h.2
omit [Fact (Nat.Prime p)] in
/-- 用low p m d控制valStrictBd -/
private theorem lowBd7 (h:stabGL.ActsBelow g d):valStrictBd g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, span21]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)
omit [Fact (Nat.Prime p)] in
/-- 双向比较证明lowE7 -/
theorem lowE7 (g:stabPow p m): ∀ᶠ d in atTop,
    valStrictBd g (low p m d) = low p m d ∧ signE g d = signE 1 d ∧ (wittVec3 g fun _:Fin d => m+1) = low p m d := by
  filter_upwards [stabGL.atTopSg g, stabGL.atTopSg g⁻¹] with d h h'
  have comapBdL:valStrictBd g (low p m d) = low p m d := by
    refine le_antisymm (lowBd7 h) ?_
    conv_lhs => rw [← nId2 (low p m d), ← mul_inv_cancel g, mul18]
    exact Submodule.map_mono (lowBd7 h')
  refine ⟨comapBdL, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← comapBdL, lowEqAddP2282, mul282, mul_one]
omit [Fact (Nat.Prime p)] in
/-- 化简求isHomMap的值 -/
theorem addEqSpan (a:VecPow p m):isHomMap a (m+1) = .span _ {a} := by simp [isHomMap]
omit [Fact (Nat.Prime p)] in
/-- 改写得isHomMap a 0=⊥ -/
theorem bot11 (a:VecPow p m):isHomMap a 0 = ⊥ := by
  rw [isHomMap, AddIsComplIff.zEqZero (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]
omit [Fact (Nat.Prime p)] in
/-- 改写得isHomMap a i≤isHomMap a i' -/
theorem powDvdModLe (a:VecPow p m) {i i':ℕ} (h:i ≤ i'):isHomMap a i ≤ isHomMap a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p:ZMod (p^(m+1))) (Nat.sub_le_sub_left h (m+1))
  rw [isHomMap, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
/-- 逐点证reduceP非零 -/
private theorem valNeZero288 (g:stabPow p m) (l:ℕ):reduceP (ResGeo.column g l) ≠ 0 := fun zero => by
  have sm89:(p:ZMod (p^(m+1)))^m • ResGeo.column g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := AddIsComplIff.zModIff5.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, AddIsComplIff.zEqZero le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at sm89
  exact AddIsComplIff.zNeZero12 le_rfl sm89
/-- 推出SgRk a↔reduceP a≠0 -/
theorem iffIffVal {a:VecPow p m}:SgRk a ↔ reduceP a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ valNeZero288 g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := derE (fun _:Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩
/-- 推出SgRk (ResGeo.column g l) -/
theorem rk4 (g:stabPow p m) (l:ℕ):SgRk (ResGeo.column g l) :=
  iffIffVal.2 (valNeZero288 g l)
omit [Fact (Nat.Prime p)] in
/-- 分类证属于wittVec3的判据 -/
theorem valEqZero195 (_hj: ∀ l, j l ≤ m+1) {a:VecPow p m}:a ∈ wittVec3 g j ↔
    (∀ l:Fin d, (p:ZMod (p^(m+1)))^(m+1-j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [AddIsComplIff.wittEqBox, AddIsComplIff.piGtIcc]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), AddIsComplIff.zModIff3] using h l
  · by_cases hl:l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, AddIsComplIff.zModIff3] using h.2 l (not_lt.1 hl)
/-- 用幂刻画isHomMap -/
theorem zModDvd (hj: ∀ l, j l ≤ m+1) {a:VecPow p m} {i:ℕ} (hi:i ≤ m+1):isHomMap a i ≤ wittVec3 g j ↔
    (∀ l:Fin d, (p:ZMod (p^(m+1)))^(i-j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p:ZMod (p^(m+1)))^i ∣ g.1.symm a l := by
  rw [isHomMap, Submodule.span_singleton_le_iff_mem, valEqZero195 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [AddIsComplIff.zModIff2 (Nat.sub_le _ _), show m+1-j l-(m+1-i) = i-j l by omega]
  · rw [← AddIsComplIff.zModIff3, AddIsComplIff.zModIff2 le_rfl, Nat.sub_sub_self hi]
omit [Fact (Nat.Prime p)] in
/-- 逐点核对wittVec3的等式 -/
theorem transLeLt {d':ℕ} (h:d ≤ d') :
    wittVec3 g j = wittVec3 g fun l:Fin d' => if hl:(l:ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [AddIsComplIff.wittEqBox, AddIsComplIff.wittEqBox]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl:l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]
omit [Fact (Nat.Prime p)] in
/-- 由wittEqBox推得add208 -/
theorem add208 {d':ℕ} (h:d ≤ d'):wittVec3 g j ⊔ signE g d =
    (wittVec3 g fun l:Fin d' => if hl:(l:ℕ) < d then j ⟨l, hl⟩ else m+1) ⊔ signE g d' := by
  rw [AddIsComplIff.wittEqBox, AddIsComplIff.wittEqBox, AddIsComplIff.signEqBox, AddIsComplIff.signEqBox, AddIsComplIff.boxE3, AddIsComplIff.boxE3]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl:l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl':l < d' <;> simp [hl, hl']
omit [Fact (Nat.Prime p)] in
/-- 将交写作wittVec3值 -/
theorem add229 (hj: ∀ l, j l ≤ m+1) :
    (wittVec3 g j ⊔ signE g d) ⊓ (wittVec3 g fun _:Fin d => m+1) = wittVec3 g j := by
  have le:wittVec3 g j ≤ wittVec3 g fun _:Fin d => m+1 := iSup_mono fun l => powDvdModLe _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (isComplGtAdd2 g d).symm.inf_eq_bot, sup_bot_eq]
omit [Fact (Nat.Prime p)] in
/-- 对l归纳，将wittVec3化为并 -/
private theorem castSucc16 (j:Fin (d+1) → ℕ) :
    wittVec3 g j = (wittVec3 g fun l:Fin d => j l.castSucc) ⊔ isHomMap (ResGeo.column g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l:Fin d => isHomMap (ResGeo.column g l) (j l.castSucc)) l)
  · exact le_iSup (fun l:Fin (d+1) => isHomMap (ResGeo.column g l) (j l)) l.castSucc
  · exact le_iSup (fun l:Fin (d+1) => isHomMap (ResGeo.column g l) (j l)) (Fin.last d)
omit [Fact (Nat.Prime p)] in
/-- 对l归纳，将wittVec3化为并 -/
private theorem leAntisymmSupLeEq2 (i i':ℕ):wittVec3 g ![i, i'] = isHomMap (ResGeo.column g 0) i ⊔ isHomMap (ResGeo.column g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right
omit [Fact (Nat.Prime p)] in
/-- 改写证使ResGeo.column与和相等 -/
theorem add117 (g:stabPow p m) (s): ∃ g':stabPow p m, ResGeo.column g' 0 = ResGeo.column g 0+s • ResGeo.column g 1 ∧
    (∀ l, l ≠ 0 → ResGeo.column g' l = ResGeo.column g l) ∧ sr63 g s = wittVec3 g' ![m+1, m] := by
  obtain ⟨t, zero, off⟩ := AddIsComplIff.zModE3 (p := p) (m := m) s
  have zero':ResGeo.column (g*t) 0 = ResGeo.column g 0+s • ResGeo.column g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have hSdiffSubset: ∀ l, l ≠ 0 → ResGeo.column (g*t) l = ResGeo.column g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g*t, zero', hSdiffSubset, ?_⟩
  rw [leAntisymmSupLeEq2, addEqSpan, zero', hSdiffSubset 1 one_ne_zero, isHomMap, Nat.add_sub_cancel_left, pow_one, sr63, Submodule.span_insert]
omit [Fact (Nat.Prime p)] in
/-- 改写证核对span与wittVec3相等 -/
theorem smId29 (g:stabPow p m):(.span _ {ResGeo.column g 0, ResGeo.column g 1}:sr5 p m) = wittVec3 g ![m+1, m+1] := by
  rw [leAntisymmSupLeEq2, addEqSpan, addEqSpan, Submodule.span_insert]
/-- 分情形证relIndex非零 -/
theorem smNeZero2 (h:A.FG ∨ AtTopH4 N):N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin: ∀ A:sr5 p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have:Finite A.toAddSubgroup := iffIffFin.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le:signE 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top:low p m d ⊔ N = ⊤ := top_unique ((isComplLow2 d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (lowA d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero
omit [Fact (Nat.Prime p)] in
/-- 改写得logbSg A N=0 -/
theorem valEqZero595 (h:A ≤ N):logbSg A N = 0 := by
  rw [logbSg, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]
omit [Fact (Nat.Prime p)] in
/-- 改写得logbSg A (A⊓N)=logbSg A N -/
theorem addInfLeftEq (A N:sr5 p m):logbSg A (A ⊓ N) = logbSg A N := by
  rw [logbSg, logbSg, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl
omit [Fact (Nat.Prime p)] in
/-- 改写得logbSg (A⊔N) N=logbSg A N -/
theorem smSupSgEq (A N:sr5 p m):logbSg (A ⊔ N) N = logbSg A N := by
  rw [logbSg, logbSg, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]
/-- 按定义，将logbSg化为和 -/
theorem nE11 {N'':sr5 p m} (h₁:N'' ≤ N') (h₂:N' ≤ N) (h:N.FG ∨ AtTopH4 N'') :
    logbSg N N'' = logbSg N N'+logbSg N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := smNeZero2 h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [logbSg, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl
/-- 环化简证logbSg保持加法 -/
theorem bot10 (h:N.FG) (h':N'.FG):logbSg (N ⊔ N') ⊥ + logbSg (N ⊓ N') ⊥ = logbSg N ⊥ + logbSg N' ⊥ := by
  rw [nE11 bot_le le_sup_right (.inl (h.sup h')), nE11 (N := N) bot_le inf_le_left (.inl h), smSupSgEq,
    addInfLeftEq]
  ring
/-- 将logbSg的底元值化为i -/
private theorem botEqI2 (g:stabPow p m) (l:ℕ) {i:ℕ} (hi:i ≤ m+1):logbSg (isHomMap (ResGeo.column g l) i) ⊥ = i := by
  have code3: ∀ x:VecPow p m, (Submodule.span (ZMod (p^(m+1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj:Function.Injective (LinearMap.toSpanSingleton (ZMod (p^(m+1))) _ (ResGeo.column g l)) := fun c c' e => by
    have:g.1 (c • bVec l) = g.1 (c' • bVec l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (ResGeo.column g l)).toAddMonoidHom inj
    ((p:ZMod (p^(m+1)))^(m+1-i))
  rw [AddIsComplIff.addEqPow hi] at order
  have one_lt:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
  rw [logbSg, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, isHomMap, code3, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]
/-- 归纳，将logbSg展开为求和 -/
theorem botEqSum (hj: ∀ l, j l ≤ m+1):logbSg (wittVec3 g j) ⊥ = ∑ l, (j l:ℝ) := by
  induction d with
  | zero => rw [valEqZero595 (A := wittVec3 g j) (iSup_le fun l:Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low:(wittVec3 g fun l:Fin d => j l.castSucc) ≤ wittVec3 g fun _:Fin d => m+1 :=
      iSup_mono fun l => powDvdModLe _ (hj _)
    have high:isHomMap (ResGeo.column g d) (j (Fin.last d)) ≤ signE g d :=
      ((powDvdModLe _ (hj _)).trans (addEqSpan _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have cNePow := bot10 (smSup g fun l:Fin d => j l.castSucc) (smSingleton (ResGeo.column g d) (j (Fin.last d)))
    rw [((isComplGtAdd2 g d).disjoint.mono low high).eq_bot, valEqZero595 le_rfl, add_zero, ← castSucc16,
      ih fun l => hj _, botEqI2 g d (hj _)] at cNePow
    rw [cNePow, Fin.sum_univ_castSucc]
/-- 推出logbSg (isHomMap a i)⊥=i -/
theorem botEqI {a:VecPow p m} (ha:SgRk a) {i:ℕ} (hi:i ≤ m+1):logbSg (isHomMap a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact botEqI2 g 0 hi
omit [Fact (Nat.Prime p)] in
/-- 由单调性验证logbSg -/
theorem bot23 (h:IsCompl A A') (hN:N = N ⊓ A ⊔ N ⊓ A') :
    logbSg N A' = logbSg (N ⊓ A) ⊥ ∧ logbSg ⊤ (N ⊔ A') = logbSg A N := by
  constructor
  · have disjointSpan:N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← addInfLeftEq N A']
    conv_lhs => enter [1]; rw [hN]
    rw [smSupSgEq, ← addInfLeftEq, disjointSpan]
  · have top:A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part:N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right:N ⊓ A' ≤ A')]
    have meet:A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, smSupSgEq, ← addInfLeftEq, meet, addInfLeftEq]
end APF.PPM
end
end

/- P.M76041 -/
section
open Filter
open scoped BigOperators
noncomputable section
namespace APF.PPM.ValMat
open ResGeo
variable {p m d:ℕ}
/-- 由lift推得relationGen2 -/
theorem relationGen2 {L:Type} [PartialOrder L] {a b:L} (fin:(Set.Icc a b).Finite) (le:a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩:Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)
/-- 用数乘定义gen -/
def gen (g:stabPow p m) (j:Fin d → ℕ) (l:Fin d):VecPow p m := (p:ZMod (p^(m+1)))^(m+1-j l) • column g l
/-- 推出gen g j l∈wittVec3 g j -/
theorem evalNeZero2 (g:stabPow p m) (j:Fin d → ℕ) (l:Fin d):gen g j l ∈ wittVec3 g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)
/-- 用量化式刻画wittVec3 g j≤N -/
theorem mulLeTr {g:stabPow p m} {j:Fin d → ℕ} {N:sr5 p m}:wittVec3 g j ≤ N ↔ ∀ l, gen g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)
/-- 改写证幂为零 -/
theorem zEqZero14:(p:ZMod (p^(m+1)))^(m+1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
/-- 选取h满足stabGL.ActsBelow -/
theorem locE5 (l₀:Fin d) (c:Fin d → ZMod (p^(m+1))) (h₀:c l₀ = 0) :
    ∃ h:stabPow p m, stabGL.ActsBelow h d ∧ ∀ l:Fin d, column h l = bVec l-c l • bVec l₀ := by
  let ψ:Module.Dual (ZMod (p^(m+1))) (VecPow p m) := -∑ l:Fin d, c l • Finsupp.lapply (l:ℕ)
  have opTgt: ∀ l:Fin d, ψ (bVec l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  have signE: ∀ l, d ≤ l → ψ (bVec l) = 0 := fun l hl => by
    have ne: ∀ k:Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, ne]
  have unit:IsUnit (1+ψ (bVec l₀)) := by simp [opTgt, h₀]
  refine ⟨SuppIsDns.linDilatransvection ψ (bVec l₀) unit (eventually_atTop.2 ⟨d, signE⟩),
    SuppIsDns.sa42 _ _ signE (SuppIsDns.singleEval (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [column, SuppIsDns.add81, opTgt, neg_smul, sub_eq_add_neg]
/-- 选取h满足stabGL.ActsBelow -/
theorem sgEqGen (g:stabPow p m) {j:Fin d → ℕ} (hj: ∀ l, j l ≤ m+1) (l₀:Fin d)
    (χ:Fin d → ZMod (p^(m+1))) (h₀:χ l₀ = 0) (hχ: ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h:stabPow p m, stabGL.ActsBelow h d ∧ ∀ l, gen (g*h) j l = gen g j l-χ l • gen g j l₀ := by
  obtain ⟨h, hinAux, hfr⟩ := locE5 l₀ (fun l => χ l*(p:ZMod (p^(m+1)))^(j l-j l₀)) (by simp [h₀])
  have exMatFull: ∀ l:Fin d, column (g*h) l = column g l-(χ l*(p:ZMod (p^(m+1)))^(j l-j l₀)) • column g l₀ :=
    fun l => by rw [show column (g*h) l = g.1 (column h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, hinAux, fun l => ?_⟩
  rw [gen, exMatFull, smul_sub, gen, gen, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m+1-j l+(j l-j l₀) = m+1-j l₀ by omega]
variable [Fact p.Prime]
/-- 分类证c为单位 -/
theorem isUnitDvdC (c:ZMod (p^(m+1))):IsUnit c ∨ (p:ZMod (p^(m+1))) ∣ c := by
  have:NeZero (p^(m+1)) := ⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h:p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out:p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))
section Cover
variable {N₁ N:sr5 p m} {v:VecPow p m}
omit [Fact p.Prime]
/-- 选取c使x-c•v∈N₁ -/
theorem exNatDiscr (evalEqFderiv:N₁ ⋖ N) (hvAux:v ∈ N) (hv₁:v ∉ N₁) {x:VecPow p m} (hx:x ∈ N) :
    ∃ c:ZMod (p^(m+1)), x-c • v ∈ N₁ := by
  have lt:N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (evalEqFderiv.eq_or_eq lt.le (sup_le evalEqFderiv.le ((Submodule.span_singleton_le_iff_mem _ _).2 hvAux))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩
/-- 反证证数乘属于N₁ -/
theorem zModMem6 (evalEqFderiv:N₁ ⋖ N) (hvAux:v ∈ N):(p:ZMod (p^(m+1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := exNatDiscr evalEqFderiv (N.smul_mem _ hvAux) hp hvAux
  have nil:IsNilpotent (c*(p:ZMod (p^(m+1)))) :=
    ⟨m+1, by rw [mul_pow, zEqZero14, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p^(m+1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover
/-- 由gen推得wittVec138 -/
theorem wittVec138 {g:stabPow p m} {j:Fin d → ℕ} (hj: ∀ l, j l ≤ m+1) {N₁:sr5 p m} (evalEqFderiv:N₁ ⋖ wittVec3 g j)
    {l₀:Fin d} (h₀:gen g j l₀ ∉ N₁) (h: ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = wittVec3 g (Function.update j l₀ (j l₀-1)) := by
  have pos:0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [gen, e, zEqZero14])
  set j' := Function.update j l₀ (j l₀-1)
  have statement_eq_proof_type: ∀ l, l ≠ l₀ → gen g j' l = gen g j l := fun l hl => by simp [gen, j', hl]
  have lower:gen g j' l₀ = (p:ZMod (p^(m+1))) • gen g j l₀ := by
    have := hj l₀
    rw [gen, gen, smul_smul, ← pow_succ', show j' l₀ = j l₀-1 by simp [j'],
      show m+1-(j l₀-1) = m+1-j l₀+1 by omega]
  have le:wittVec3 g j' ≤ N₁ := mulLeTr.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ zModMem6 evalEqFderiv (evalNeZero2 g j l)
    · exact (statement_eq_proof_type l hl).symm ▸ h l hl
  have span:wittVec3 g j ≤ wittVec3 g j' ⊔ .span _ {gen g j l₀} := mulLeTr.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (statement_eq_proof_type l hl ▸ evalNeZero2 g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (evalEqFderiv.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases isUnitDvdC c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (evalNeZero2 g j' l₀))
/-- 选取h满足stabGL.ActsBelow -/
theorem sgEqVec {g:stabPow p m} {j:Fin d → ℕ} (hj: ∀ l, j l ≤ m+1) {N₁:sr5 p m} (evalEqFderiv:N₁ ⋖ wittVec3 g j) :
    ∃ (h:stabPow p m) (l₀:Fin d), stabGL.ActsBelow h d ∧ 0 < j l₀ ∧ wittVec3 g j = wittVec3 (g*h) j ∧
      N₁ = wittVec3 (g*h) (Function.update j l₀ (j l₀-1)) := by
  classical
  have some:(Finset.univ.filter fun l => gen g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt mulLeTr.2 evalEqFderiv.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice: ∀ l, ∃ c:ZMod (p^(m+1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → gen g j l-c • gen g j l₀ ∈ N₁) := fun l => by
    by_cases hl:l = l₀ ∨ gen g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := exNatDiscr evalEqFderiv (evalNeZero2 g j l₀) h₀ (evalNeZero2 g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ smulMemIffOfIsUnit_2 smulMemIffOfIsUnit using choice
  obtain ⟨h, hinAux, hgen⟩ := sgEqGen g hj l₀ χ (χ₀ l₀ rfl) smulMemIffOfIsUnit_2
  have fixed:gen (g*h) j l₀ = gen g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have statement_eq_proof_type:wittVec3 g j = wittVec3 (g*h) j := le_antisymm
    (mulLeTr.2 fun l => by
      rw [← sub_add_cancel (gen g j l) (χ l • gen g j l₀), ← hgen, ← fixed]
      exact add_mem (evalNeZero2 _ j l) (Submodule.smul_mem _ _ (evalNeZero2 _ j l₀)))
    (mulLeTr.2 fun l => hgen l ▸ sub_mem (evalNeZero2 g j l) (Submodule.smul_mem _ _ (evalNeZero2 g j l₀)))
  obtain ⟨pos, eq⟩ := wittVec138 hj (statement_eq_proof_type ▸ evalEqFderiv) (fixed ▸ h₀) fun l hl => hgen l ▸ smulMemIffOfIsUnit l hl
  exact ⟨h, l₀, hinAux, pos, statement_eq_proof_type, eq⟩
end APF.PPM.ValMat
end
end

/- P.M59303 -/
section
noncomputable section
namespace APF.PPM
open ResGeo
variable {p m:ℕ} [Fact p.Prime] {N N₀:sr5 p m}
/-- 由relationGen2推得relationGen3 -/
private theorem relationGen3 (hN:N.FG) (le:N₀ ≤ N):Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin:(N:Set (VecPow p m)).Finite := iffIffFin.1 hN
  refine ValMat.relationGen2 (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2
omit [Fact p.Prime] in
/-- 双向比较，将low化为和 -/
private theorem lowEqAddP2245 (d:ℕ):low p m d = wittVec3 (1:stabPow p m) fun _:Fin d => m+1 := by
  have gen: ∀ l:Fin d, ValMat.gen (1:stabPow p m) (fun _ => m+1) l = bVec l := fun l => by
    rw [ValMat.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (ValMat.mulLeTr.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (ValMat.evalNeZero2 1 _ ⟨l, hl⟩)
/-- 选取g满足stabGL.ActsBelow -/
theorem tendstoBd2 {d:ℕ} (h:N ≤ low p m d): ∃ (g:stabPow p m) (j:Fin d → ℕ),
    stabGL.ActsBelow g d ∧ stabGL.ActsBelow g⁻¹ d ∧ (∀ l, j l ≤ m+1) ∧ N = wittVec3 g j := by
  have chain := relationGen3 (lowA d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, SuppIsDns.smEqElim d, SuppIsDns.sa39 (SuppIsDns.smEqElim d), fun _ => le_rfl, lowEqAddP2245 d⟩
  | head evalEqFderiv _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := ValMat.sgEqVec hj evalEqFderiv
    refine ⟨g*g', _, SuppIsDns.sa30 hg hg', SuppIsDns.sa39 (SuppIsDns.sa30 hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)
/-- 由同余性得∃g,ArH g N -/
theorem ModulesH.fEqCoeff (h:ModulesH N): ∃ g, ArH g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := lowIff.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := tendstoBd2 hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := tendstoBd2 (N := N ⊓ low p m d) inf_le_right
    have statement_eq_proof_type:signE g d = signE 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [statement_eq_proof_type, ← eq]; exact cEqLow hd)⟩
/-- 对chain归纳得P N -/
theorem chainClear (hN:N.FG) (le:N₀ ≤ N) {P:sr5 p m → Prop} (h₀:P N₀)
    (step: ∀ (g:stabPow p m) (d:ℕ) (j:Fin d → ℕ) (l:Fin d), (∀ l, j l ≤ m+1) → j l ≤ m → N₀ ≤ wittVec3 g j →
      P (wittVec3 g j) → P (wittVec3 g (Function.update j l (j l+1)))):P N := by
  have chain := relationGen3 hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain evalEqFderiv ih =>
    have below := ih (leLowIff hN evalEqFderiv.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := lowIff.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := tendstoBd2 hd
    obtain ⟨g', l, -, pos, statement_eq_proof_type, rfl⟩ := ValMat.sgEqVec hj evalEqFderiv
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← statement_eq_proof_type] at up
end APF.PPM
end
end
