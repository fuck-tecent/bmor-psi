import Conjectures.Goldbach.AlreadRationalRadical.PolynomialResidueSlices
import Conjectures.Goldbach.AlreadRationalRadical.CoordinateRenamings
import Conjectures.Goldbach.AlreadRationalRadical.TensorPowerValues

/-! 将滤过的平移组成直和，研究饱和族在矩阵作用下的秩与归一化极限。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M16932 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
section
namespace SatF
end SatF
open APF.BinFm.SatF
variable (𝔟 lim3:SatF M)
/-- 把suppIdeal化为piSp -/
theorem SatF.constE (S:M.Sub Unit) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (q:ℕ) :
    (const S).suppIdeal g q = piSp fun _ => S := ComapEqTrunc.constE hg S q
section
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
include hg
/-- 二元型滤过中函数单调 -/
theorem SatF.monotoneGtSm (q:ℕ):Monotone fun e => ((𝔟.b e).comap (symMat g e)).map (trunc K q e) :=
  ComapEqTrunc.monotoneGtTrunc (ComapEqTrunc.chartA 𝔟 hg) q
/-- 将rank值化为q*𝔟.rank -/
theorem SatF.mul17 (q:ℕ):FMS.rank (𝔟.suppIdeal g q) = q*𝔟.rank := ComapEqTrunc.mul17 𝔟 hg q
/-- 把映射化为𝔟.fiber -/
theorem SatF.coordE:(𝔟.suppIdeal g 1).map (coordA K 1 0) = 𝔟.fiber (oneMat g) := ComapEqTrunc.coordE 𝔟 hg
/-- 将映射写作𝔟.suppIdeal值 -/
theorem SatF.truncE {q q':ℕ} (h:q ≤ q'):(𝔟.suppIdeal g q').map (trunc K q q') = 𝔟.suppIdeal g q :=
  ComapEqTrunc.trunc6 (ComapEqTrunc.chartA 𝔟 hg) h
/-- 将逆像写作𝔟.suppIdeal值 -/
theorem SatF.comapSm12 (q i:ℕ):(𝔟.suppIdeal g (q+i)).comap (polyMat (X^i) q (q+i)) = 𝔟.suppIdeal g q :=
  ComapEqTrunc.comapSm45 (ComapEqTrunc.chartA 𝔟 hg) q i
/-- 用𝔟.suppIdeal控制映射 -/
theorem SatF.chartMatLe (r:K[X]) (q:ℕ):(𝔟.suppIdeal g q).map (polyMat r q q) ≤ 𝔟.suppIdeal g q :=
  ComapEqTrunc.powLeReflLe (ComapEqTrunc.chartA 𝔟 hg) r q
end
/-- 用lim3.suppIdeal g q控制suppIdeal -/
theorem SatF.iSupMonoSubmSysLe2 {𝔟 lim3:SatF M} (h:𝔟 ≤ lim3) (g:Matrix (Fin 2) (Fin 2) K) (q:ℕ):𝔟.suppIdeal g q ≤ lim3.suppIdeal g q :=
  iSup_mono fun e => SMS.Sub.monoE _ (SMS.Sub.monotoneSetoid _ (h e))
/-- 证明和式的收敛性 -/
theorem SatF.tendstoGt5 {k:ℕ} (g:Fin k → Matrix (Fin 2) (Fin 2) K) (hg: ∀ v, (g v).det ≠ 0)
    (mat15:Pairwise fun v w => g v 0 0*g w 0 1 ≠ g v 0 1*g w 0 0) (q:Fin k → ℕ)
    (Λ: ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => FMS.rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap (mat66 (g v) (q v) _)) -
      FMS.rank (𝔟.b e)) atTop (𝓝 (∑ v, FMS.rank (M := M) (𝔟.suppIdeal (g v) (q v) ⊓ Λ v))) :=
  ComapEqTrunc.tendstoGt5 𝔟 q hg mat15 Λ
section
variable {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
  (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
include hφ
/-- 作用保持秩 -/
theorem appSupCongr (ι:Type) [Fintype ι] (A:M.Sub ι):FMS.rank (M := N) (φ.app ι A) = FMS.rank A :=
  ComapEqTrunc.appSupCongr φ hφ A
/-- 把fiber化为φ.app -/
theorem SatF.app5 (p:K × K):(𝔟.hom φ).fiber p = φ.app Unit (𝔟.fiber p) := by
  rw [fiber, fiber, ComapEqTrunc.appE7 φ hφ]
  exact iSup_congr fun e => (φ.app_map _ _).symm
/-- 按定义，把suppIdeal化为φ.app -/
theorem SatF.app22 (g:Matrix (Fin 2) (Fin 2) K) (q:ℕ):(𝔟.hom φ).suppIdeal g q = φ.app (Fin q) (𝔟.suppIdeal g q) := by
  rw [suppIdeal, suppIdeal, ComapEqTrunc.appE7 φ hφ]
  exact iSup_congr fun e => by rw [φ.app_map, φ.app_comap]; rfl
/-- 验证iffSupCongr -/
theorem SatF.iffSupCongr:(𝔟.hom φ).rank = 𝔟.rank ∧ ((𝔟.hom φ).HasDeg ↔ 𝔟.HasDeg) ∧ (𝔟.hom φ).degree = 𝔟.degree :=
  ComapEqTrunc.iffAndSelf fun e => ComapEqTrunc.appSupCongr φ hφ (𝔟.b e)
end
/-- 将fiber写作𝔟.fiber值 -/
theorem SatF.algEqAdd (γ:GL (Fin 2) K) (p:K × K) :
    (𝔟.algMap7 γ).fiber p = 𝔟.fiber (γ 0 0*p.1+γ 0 1*p.2, γ 1 0*p.1+γ 1 1*p.2) :=
  iSup_congr fun e => (SMS.Sub.hIdL _ _ _).trans (by rw [mat38])
/-- 将suppIdeal写作𝔟.suppIdeal值 -/
theorem SatF.algMap41 (γ:GL (Fin 2) K) (g:Matrix (Fin 2) (Fin 2) K) (q:ℕ) :
    (𝔟.algMap7 γ).suppIdeal (g*γ) q = 𝔟.suppIdeal g q := by
  refine iSup_congr fun e => congrArg (SMS.Sub.map _) ?_
  rw [matE16, ← SMS.Sub.comapEqV]
  exact congrArg (SMS.Sub.comap _) (ComapEqTrunc.comapEqA (matNeZero2 γ.det_ne_zero e) _)
/-- 核验二元型滤过中的algMap7 -/
theorem SatF.algMap32 (γ:GL (Fin 2) K) :
    (𝔟.algMap7 γ).rank = 𝔟.rank ∧ ((𝔟.algMap7 γ).HasDeg ↔ 𝔟.HasDeg) ∧ (𝔟.algMap7 γ).degree = 𝔟.degree :=
  ComapEqTrunc.iffAndSelf fun e => ComapEqTrunc.subInfBotEq (ComapEqTrunc.comapEqBot2 (matNeZero2 γ.det_ne_zero e)) _
/-- 将fiber写作𝔟.fiber值 -/
theorem SatF.pull3 (Λ:Frobenius K) (p:K × K) (hp:p ≠ 0):(𝔟.pull Λ).fiber p = 𝔟.fiber (Λ.φ p.1, Λ.φ p.2) :=
  ComapEqTrunc.pull3 𝔟 Λ hp
/-- 合并秩与积的条件 -/
theorem SatF.pull2 (Λ:Frobenius K) :
    (𝔟.pull Λ).rank = 𝔟.rank ∧ ((𝔟.pull Λ).HasDeg ↔ 𝔟.HasDeg) ∧ (𝔟.pull Λ).degree = Λ.q*𝔟.degree :=
  ⟨ComapEqTrunc.pull11 𝔟 Λ, ComapEqTrunc.pullIff2 𝔟 Λ, ComapEqTrunc.pull2 𝔟 Λ⟩
/-- 将suppIdeal写作GradedFam.pull值 -/
theorem SatF.pullEqFam (Λ:Frobenius K) (s:OnePoint K) (n:ℕ) :
    (𝔟.pull Λ).suppIdeal (toZeroMat s) n = GradedFam.pull Λ.q (𝔟.suppIdeal (toZeroMat (Λ.up 1 s))) n := by
  rw [ComapEqTrunc.finCasesEq2, ComapEqTrunc.pullEqFam 𝔟 Λ (by simp [matEqOne2])]
end
end BinFm
end APF
end
end

/- P.M96835 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 由sub42构造sub25 -/
def sub25 (z:M.F) (q:ℕ):L2F (M.Sub (Fin q)) := sub42 fun i:Fin q => z.shift (i:ℕ)
/-- 由piSp构造mulEqPr -/
def mulEqPr (z:M.F) (R:ℕ):M.Sub (Fin (2*R)) := piSp fun i:Fin (2*R) => z.step (R-i)
namespace SatF
variable (𝔟:SatF M)
/-- 用差定义matUnder -/
def matUnder (g:Matrix (Fin 2) (Fin 2) K) (z:M.F) (R:ℕ):ℝ :=
  FMS.rank (M := M) (𝔟.suppIdeal g (2*R) ⊓ mulEqPr z R)-R*𝔟.rank
/-- 用商定义intSubr -/
def intSubr (g:Matrix (Fin 2) (Fin 2) K) (z:M.F):ℝ := limUnder atTop fun q:ℕ =>
  (cPair (sub25 z q) (L2F.ofLatEl (𝔟.suppIdeal g q))-cPair (sub25 (0:M.F) q) (L2F.ofLatEl (𝔟.suppIdeal g q)))/q
/-- 用并定义oneLeVal -/
def oneLeVal (g:Matrix (Fin 2) (Fin 2) K) (z:M.F) (R j:ℕ):M.Sub Unit :=
  (𝔟.suppIdeal g (2*R+1) ⊓ piSp fun i:Fin (2*R+1) =>
    z.step (R-i+if (i:ℕ) < j then 1 else 0)).map (coordA K _ j) ⊔ z.step (R-j+1)
end SatF
/-- 用上确界定义sub12 -/
def SatF.sub12 (𝔟:SatF M) (g:Matrix (Fin 2) (Fin 2) K) (c:TSmul M):M.Sub Unit :=
  ⨆ j:Fin (2*c.R+1), 𝔟.oneLeVal g c.z c.R j ⊓ c.z'.step (j-c.R)
/-- SaturatedFil含阶梯值及fin -/
structure SaturatedFil (M:FMS.{0} K) where
  step:ℝ → SatF M
  fin:(Set.range step).Finite
  deg: ∀ a, (step a).HasDeg
  anti:Antitone step
  left: ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a-ε) a, step s = step a
  low: ∃ a, step a = SatF.const ⊤
  high: ∃ a, step a = SatF.const ⊥
namespace SaturatedFil
variable (c c':SaturatedFil M)
/-- 构造IsL2Fil所需见证 -/
theorem stepGt {L:Type*} [CRL L] (f:SatF M → L) (hf:Monotone f) (ht:f (SatF.const ⊤) = ⊤)
    (hb:f (SatF.const ⊥) = ⊥):IsL2Fil fun a => f (c.step a) := by
  refine IsL2Fil.lowInt (fun a b h => hf (c.anti h)) (fun a => ?_) ?_ ?_
  · obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
  · obtain ⟨a, h⟩ := c.low; exact ⟨a, by rw [h, ht]⟩
  · obtain ⟨a, h⟩ := c.high; exact ⟨a, by rw [h, hb]⟩
/-- 验证二元型滤过的IsL2Fil -/
theorem stepGt2 (p:K × K):IsL2Fil fun a => (c.step a).fiber p :=
  c.stepGt (·.fiber p) (fun _ _ h => SatF.iSupMonoSubmSysLe h p) (SatF.constEqS _ p) (SatF.constEqS _ p)
/-- 取fiber为(c.stepGt2 p).toL2F -/
def fiber (p:K × K):M.F := (c.stepGt2 p).toL2F
/-- 验证二元型滤过的IsL2Fil -/
theorem stepGt21 (g:Matrix (Fin 2) (Fin 2) K) (hg:g.det ≠ 0) (q:ℕ):IsL2Fil fun a => (c.step a).suppIdeal g q :=
  c.stepGt (·.suppIdeal g q) (fun _ _ h => SatF.iSupMonoSubmSysLe2 h g q) ((SatF.constE _ hg q).trans subEqTop)
    ((SatF.constE _ hg q).trans subEqBot6)
/-- 用toL2F定义suppIdeal -/
def suppIdeal (g:Matrix (Fin 2) (Fin 2) K) (hg:g.det ≠ 0) (q:ℕ):L2F (M.Sub (Fin q)) := (c.stepGt21 g hg q).toL2F
/-- 用积分定义rHEqSupp -/
def rHEqSupp:ℝ := ∫ a, (c.step a).degree
/-- 由limUnder构造limCofinite -/
def limCofinite:ℝ := limUnder cofinite fun s:K => cPair (c.fiber (s, 1)) (c'.fiber (s, 1))
/-- 定义matStep -/
def matStep:ℝ := √(c.limCofinite c+c'.limCofinite c'-2*c.limCofinite c')
/-- 用积分定义matUnder -/
def matUnder (g:Matrix (Fin 2) (Fin 2) K) (z:M.F) (R:ℕ):ℝ :=
  ∫ a, ((c.step a).matUnder g z R-if a < 0 then z.mom1 else 0)
/-- 用积分定义intSubr -/
def intSubr (g:Matrix (Fin 2) (Fin 2) K) (z:M.F):ℝ :=
  ∫ a, ((c.step a).intSubr g z-if a < 0 then z.mom1 else 0)
end SaturatedFil
end BinFm
end APF
end
end

/- P.M98531 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
open SMS SMS.Sub
/-- 用外延性求arAct的值 -/
theorem arEqLE (q e:ℕ) (x:Fin e → M.W) (i:Fin q) :
    arAct M.W (trunc K q e) x i = if h:(i:ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [arEqSum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e':(i:ℕ) = j => h (e' ▸ j.2), zero_smul]
/-- 将arAct值化为Fin.cons 0 x -/
theorem arCons (q:ℕ) (x:Fin q → M.W) :
    arAct M.W (polyMat (X^1:K[X]) q (q+1)) x = Fin.cons 0 x := by
  funext r
  rw [arEqSum]
  simp only [polyMat, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]
namespace SatF
variable (𝔟:SatF M) {g:Matrix (Fin 2) (Fin 2) K}
/-- 用秩定义truncA -/
def truncA (g:Matrix (Fin 2) (Fin 2) K) (q:ℕ) (X:ℕ → M.Sub Unit):ℝ :=
  FMS.rank (M := M) (𝔟.suppIdeal g q ⊓ piSp fun i:Fin q => X i)
/-- 改写得𝔟.truncA g 0 X=0 -/
theorem valEqZero173 (X:ℕ → M.Sub Unit):𝔟.truncA g 0 X = 0 := by
  rw [truncA, sId2 (_ ⊓ _) ⊥, FMS.rank_bot]
/-- 将𝔟.truncA化为和 -/
theorem add212 (hg:g.det ≠ 0) {q:ℕ} {X:ℕ → M.Sub Unit} (h:X q = ⊤) :
    𝔟.truncA g (q+1) X = 𝔟.truncA g q X+𝔟.rank := by
  have pre:(piSp fun i:Fin (q+1) => X i) = (piSp fun i:Fin q => X i).comap (trunc K q (q+1)) := by
    refine aEqB fun x => ?_
    simp only [Sub.sysActIff, iffEquiv, arEqLE, Fin.forall_fin_succ', Fin.val_last, h, Sub.xMemSub, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have fueterPolyaConjectureStatement := FMS.rankMapKer (trunc K q (q+1)) (𝔟.suppIdeal g (q+1))
  rw [𝔟.truncE hg q.le_succ, 𝔟.mul17 hg, 𝔟.mul17 hg] at fueterPolyaConjectureStatement
  rw [truncA, truncA, FMS.rankMapKer (trunc K q (q+1)), pre, comapSm2, 𝔟.truncE hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.monotoneSetoid _ bot_le)]
  push_cast at fueterPolyaConjectureStatement
  linarith
/-- 化简核对𝔟.truncA的等式 -/
theorem add150 (hg:g.det ≠ 0) {q:ℕ} {X:ℕ → M.Sub Unit} (h:X 0 = ⊥) :
    𝔟.truncA g (q+1) X = 𝔟.truncA g q fun i => X (i+1) := by
  rw [truncA, truncA, ← FMS.subInfBotEq (smsSub5 (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.comapSm12 hg q 1, inf_comm (Sub.comap _ _), comapSm2, inf_comm]
  congr 2
  refine aEqB fun x => ?_
  simp only [Sub.specIffTop, iffEquiv, arCons, Fin.forall_fin_succ, Fin.val_zero, h, Sub.subIff3, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩
/-- 归纳，将𝔟.truncA化为和 -/
theorem add177 (hg:g.det ≠ 0) {q:ℕ} {X:ℕ → M.Sub Unit} (h: ∀ i ≥ q, X i = ⊤) (n:ℕ) :
    𝔟.truncA g (q+n) X = 𝔟.truncA g q X+n*𝔟.rank := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.add212 hg (h _ (by omega)), ih]; push_cast; ring
/-- 对n归纳核对𝔟.truncA的等式 -/
theorem add246 (hg:g.det ≠ 0) (q:ℕ) {n:ℕ} {X:ℕ → M.Sub Unit} (h: ∀ i < n, X i = ⊥) :
    𝔟.truncA g (q+n) X = 𝔟.truncA g q fun i => X (i+n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.add150 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl
/-- 逐点，把𝔟.truncA化为秩 -/
theorem arCoordEq (hg:g.det ≠ 0) (X:ℕ → M.Sub Unit) :
    𝔟.truncA g 1 X = FMS.rank (M := M) (𝔟.fiber (oneMat g) ⊓ X 0) := by
  have co: ∀ x:Fin 1 → M.W, arAct M.W (coordA K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [arEqSum, coordA]
  have ker:SMS.Sub.comap (M := M.toSMS) (coordA K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.sysActIff, co] at hx
    exact Sub.subIff3.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.subIff3.1 hx) ())
  rw [truncA, ← FMS.subInfBotEq ker, ← 𝔟.coordE hg, ← comapSm2]
  congr 3
  exact aEqB fun x => by simp [iffEquiv, co]
end SatF
end BinFm
end APF
end
end

/- P.M05482 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
open SMS SMS.Sub
section ElimRow
variable {u:Matrix (Fin 2) (Fin 2) K}
/-- 用系数定义distBd6 -/
private def distBd6 (u:Matrix (Fin 2) (Fin 2) K) (q e:ℕ):Matrix (Fin q) (Fin q) K := fun i j =>
  (rowPoly u 0^(j:ℕ)*rowPoly u 1^(e-1-j)).coeff i
/-- 核对系数与分段式相等 -/
private theorem coeff195 (hu:u 0 1 = 0) (i j n:ℕ):(rowPoly u 0^j*rowPoly u 1^n).coeff i =
    if j ≤ i then u 0 0^j*(rowPoly u 1^n).coeff (i-j) else 0 := by
  rw [rowPoly, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]
/-- 由mul_apply推得truncEqBd -/
private theorem truncEqBd (hu:u 0 1 = 0) {q e:ℕ} (h:q ≤ e) :
    trunc K q e*symMat u e = distBd6 u q e*trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj:(j:ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, symMat, distBd6]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e':(k:ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [symMat, coeff195 hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]
/-- 反证证行列式非零 -/
private theorem distNeZero (hu:u 0 1 = 0) (hd:u.det ≠ 0) (q e:ℕ):(distBd6 u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [distBd6, coeff195 hu, ite_eq_right (not_le.2 (show (i:ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [distBd6, coeff195 hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [rowPoly] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩
/-- 分类时用piSp控制映射 -/
private theorem distBdBd6 (hu:u 0 1 = 0) (q e:ℕ) {X:ℕ → M.Sub Unit} (hX:Monotone X) :
    (piSp fun i:Fin q => X i).map (distBd6 u q e) ≤ piSp fun i:Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquiv _ _).2 fun i => ?_
  have sum:(fun _:Unit => arAct M.W (distBd6 u q e) x i) = ∑ j, distBd6 u q e i j • fun _:Unit => x j := by
    funext _
    simp [arEqSum]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj:(j:ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((iffEquiv _ _).1 hx j))
  · rw [distBd6, coeff195 hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _
/-- 比较truncA在u*g和g处 -/
private theorem mulBd168 (𝔟:SatF M) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (hu:u 0 1 = 0)
    (hd:u.det ≠ 0) (q:ℕ) {X:ℕ → M.Sub Unit} (hX:Monotone X):𝔟.truncA (u*g) q X ≤ 𝔟.truncA g q X := by
  have hg':(u*g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.monotoneGtSm hg' q
  rw [SatF.truncA, inf_comm, SatF.suppIdeal, CRL.infLeInfLeftBdEq mono.directed_le]
  refine (CRL.isLUBGt (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (RLat.strictMonotoneLe (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker:SMS.Sub.comap (M := M.toSMS) (distBd6 u q (max e q)) ⊥ = ⊥ :=
    comapSmEqBot (Matrix.nonsing_inv_mul _ (distNeZero hu hd q _).isUnit)
  rw [FMS.subCardEq, ← FMS.subInfBotEq ker, SatF.truncA, inf_comm (𝔟.suppIdeal g q)]
  refine RLat.strictMonotoneLe ((leInfInfLeLeftLe _ _ _).trans (inf_le_inf (distBdBd6 hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.hIdL, ← truncEqBd hu (le_max_right e q), ← Sub.hIdL, matE16, ← Sub.comapEqV]
  exact Sub.monoE _ (comapLeB _ _)
/-- 比较truncA在g'和g处 -/
private theorem matInvRightLe (𝔟:SatF M) {g g':Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (hg':g'.det ≠ 0)
    {a:K} (h:g' 0 = a • g 0) (q:ℕ) {X:ℕ → M.Sub Unit} (hX:Monotone X) :
    𝔟.truncA g' q X ≤ 𝔟.truncA g q X := by
  have e:g' = g'*g⁻¹*g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu:(g'*g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd:(g'*g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact mulBd168 𝔟 hg hu hd q hX
/-- 改写证g'换成g不改变truncA -/
theorem SatF.hgMatEq3 (𝔟:SatF M) {g g':Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (hg':g'.det ≠ 0)
    {a:K} (h:g' 0 = a • g 0) (q:ℕ) {X:ℕ → M.Sub Unit} (hX:Monotone X) :
    𝔟.truncA g' q X = 𝔟.truncA g q X := by
  have ha:a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (matInvRightLe 𝔟 hg hg' h q hX)
    (matInvRightLe 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end ElimRow
/-- 由同余性证app与piSp换序 -/
theorem app25 {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS) {J:Type} [Fintype J] (A:J → M.Sub Unit) :
    φ.app J (piSp A) = piSp (M := N) fun j => φ.app Unit (A j) := by
  simp only [piSp, ← Finset.inf_univ_eq_iInf, φ.appEqInf]
  exact congrArg _ (funext fun j => φ.app_comap _ _)
/-- 将truncA写作𝔟.truncA值 -/
theorem SatF.appMat4 (𝔟:SatF M) {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (g:Matrix (Fin 2) (Fin 2) K) (q:ℕ)
    (X:ℕ → M.Sub Unit):(𝔟.hom φ).truncA g q (fun i => φ.app Unit (X i)) = 𝔟.truncA g q X := by
  rw [SatF.truncA, SatF.truncA, 𝔟.app22 φ hφ, ← app25 φ fun i:Fin q => X i, ← φ.appE, appSupCongr φ hφ]
/-- 二元型滤过中有p*j+r<p*m -/
private theorem addLtTop {p m:ℕ} (j:Fin m) (r:Fin p):p*j+r < p*m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)
/-- 属于(a.pull p (p*m)).1的判据 -/
private theorem frameIff {p m:ℕ} (a:GradedFam M) (x:Fin (p*m) → M.W) :
    x ∈ (a.pull p (p*m)).1 ↔ ∀ r:Fin p, (fun j:Fin m => x ⟨p*j+r, addLtTop j r⟩) ∈ (a m).1 := by
  rw [GradedFam.pull, FMS.iffInfLeFin]
  refine forall_congr' fun r => ?_
  have count:(p*m+p-1-r)/p = m := by
    have := r.2
    rw [show p*m+p-1-r = p-1-r+p*m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast: ∀ k (hk:k = m) (t:Matrix (Fin k) (Fin (p*m)) K),
      (∀ j i, t j i = if (i:ℕ) = p*j+r then 1 else 0) →
      (arAct M.W t x ∈ (a k).1 ↔ (fun j:Fin m => x ⟨p*j+r, addLtTop j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [arAct10 (fun j => ⟨p*j+r, addLtTop j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl
/-- 将truncA展开为有限和 -/
theorem SatF.pullEqSum (𝔟:SatF M) (Λ:Frobenius K) (s:OnePoint K) (m:ℕ) (X:ℕ → M.Sub Unit) :
    (𝔟.pull Λ).truncA (toZeroMat s) (Λ.q*m) X =
      ∑ r:Fin Λ.q, 𝔟.truncA (toZeroMat (Λ.up 1 s)) m fun j => X (Λ.q*j+r) := by
  let e:Fin m × Fin Λ.q ≃ Fin (Λ.q*m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he: ∀ j r, e (j, r) = ⟨Λ.q*j+r, addLtTop j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [SatF.truncA]
  rw [← FMS.smsEqSum, ← FMS.comapSel e, 𝔟.pullEqFam]
  congr 1
  refine aEqB fun x => ?_
  rw [comapSmIff2, Sub.smsIff]
  simp only [Sub.iffIff, frameIff, iffEquiv, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, addLtTop j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j
end BinFm
end APF
end
end

/- P.M91655 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- Data含g及行列式 -/
structure Data (M:FMS.{0} K) (k:ℕ) where
  g:Fin k → Matrix (Fin 2) (Fin 2) K
  det: ∀ v, (g v).det ≠ 0
  pairwise_point_ne:Pairwise fun v w => g v 0 0*g w 0 1 ≠ g v 0 1*g w 0 0
  z:Fin k → M.F
  R:Fin k → ℕ
  int: ∀ v, IntStep (z v) (R v)
namespace Data
variable {k:ℕ} (D:Data M k)
/-- 用求和定义sumR -/
def sumR:ℕ := ∑ v, D.R v
/-- 用和定义degNeEval -/
def degNeEval (v:Fin k) (p:K × K):K := D.g v 0 0*p.1+D.g v 0 1*p.2
/-- 要求二元型滤过中传递p条件 -/
def saMvP (p:K × K):Prop := p ≠ 0 ∧ ∀ v, D.degNeEval v p ≠ 0
/-- 用下确界定义sections -/
def sections (e:ℕ):M.Sub (Fin e) :=
  ⨅ v, (piSp fun j:Fin e => (D.z v).step (D.R v-j)).map (symMat (D.g v) e)
/-- 取二元型滤过中的上确界 -/
def generatedSections (e e':ℕ):M.Sub (Fin e') := ⨆ i:Fin (e'-e+1), (D.sections e).map (polyMat (X^(i:ℕ)) e e')
/-- 用连乘定义vanPoly -/
def vanPoly:K[X] := ∏ v, rowPoly (D.g v) 0^(2*D.R v)
/-- 用逆像定义saturatedFam -/
def saturatedFam (e:ℕ):GradedFam M := fun e' =>
  (D.generatedSections (min e (2*D.sumR+1)) (e'+2*D.sumR)).comap (polyMat D.vanPoly e' (e'+2*D.sumR))
/-- 用差定义matZMod -/
def matZMod (e:ℕ):ℝ := FMS.rank (D.sections e)-FMS.rank (D.sections (e-1))
/-- 用toNat定义sectionAt -/
def sectionAt (a:ℝ):ℕ := ((D.sumR:ℤ) - ⌈a⌉ + 1).toNat
/-- 用求和定义mat240 -/
def mat240 (𝔟:SatF M):ℝ := ∑ v, 𝔟.matUnder (D.g v) (D.z v) (D.R v)-𝔟.degree
/-- 用求和定义TotalTop -/
def TotalTop (c:SaturatedFil M):ℝ := ∑ v, c.matUnder (D.g v) (D.z v) (D.R v)-c.rHEqSupp
end Data
end BinFm
end APF
end
end

/- P.M17947 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 环化简，把积分化为和 -/
private theorem intId26 {f f':ℝ → ℝ} (hf:Integrable f) (R:ℝ) (low: ∀ a ≤ R, f' a = f a)
    (high: ∀ a > R, f' a = f (a-1)): ∫ a, f' a = (∫ a, f a) + ∫ a in (R-1)..R, f a := by
  have e:f' = fun a => (Set.Iic R).indicator f a+(Set.Ioi (R-1)).indicator f (a-1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R-1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R-1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring
/-- 由zero_add推得tendstoGtTop71 -/
private theorem tendstoGtTop71 {c:ℕ → ℝ} {N:ℕ} {m:ℝ} (h: ∀ q ≥ N, c (q+1) = c q+m) :
    Tendsto (fun q:ℕ => c q/q) atTop (𝓝 m) := by
  have lin: ∀ q ≥ N, c q = c N-N*m+q*m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N-N*m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have:(q:ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp
/-- 推出∃m,Tendsto c atTop (𝓝 m) -/
private theorem exTendstoTop2 {c:ℕ → ℝ}
    (h: ∀ ε > 0, ∃ (c':ℕ → ℝ) (m:ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q-c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, opTgt⟩ := h (ε/3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε/3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (opTgt q)
  have h₂ := abs_le.1 (opTgt N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
section
variable {J:Type} [Fintype J]
/-- 将幂展开为求和 -/
theorem dist61 (x y:J → M.F):dist (sub42 x) (sub42 y)^2 = ∑ j, dist (x j) (y j)^2 := by
  simp only [intIoi, ← matEqPow, mat142, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
/-- 逐点，把L2F.ofLatEl化为sub42 -/
theorem stepExactsGt (S:J → M.Sub Unit):L2F.ofLatEl (piSp S) = sub42 fun j => L2F.ofLatEl (S j) := by
  apply APF.L2F.ext
  funext a
  change _ = piSp fun j => (L2F.ofLatEl (S j)).step a
  simp only [L2F.stepEqBot2]
  split_ifs
  exacts [subEqTop.symm, rfl, subEqBot6.symm]
end
/-- 按定义，把阶梯值化为piSp -/
theorem step13 (z:M.F) (q:ℕ) (a:ℝ):(sub25 z q).step a = piSp fun i:Fin q => z.step (a-(i:ℕ)) := rfl
/-- 将dist值化为√q*dist z z' -/
theorem dist40 (z z':M.F) (q:ℕ):dist (sub25 z q) (sub25 z' q) = √q*dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, sub25, sub25, dist61]
  simp [L2F.dist17]
/-- 改写证转换数域得z.LowS R -/
theorem lowTopLeIff {z:M.F} {R:ℕ} (h:IntStep z R):z.LowS R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have:(R:ℤ)+1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this
namespace SatF
variable (𝔟:SatF M) {g:Matrix (Fin 2) (Fin 2) K}
/-- 用差定义mat209 -/
def mat209 (g:Matrix (Fin 2) (Fin 2) K) (z:M.F) (q:ℕ):ℝ :=
  cPair (sub25 z q) (L2F.ofLatEl (𝔟.suppIdeal g q))-cPair (sub25 (0:M.F) q) (L2F.ofLatEl (𝔟.suppIdeal g q))
/-- 由𝔟.truncA构造stepA5 -/
def stepA5 (g:Matrix (Fin 2) (Fin 2) K) (q:ℕ) (z:M.F) (a:ℝ):ℝ := 𝔟.truncA g q fun i => z.step (a-i)
/-- 由同余性证函数可积 -/
theorem intgGtStep11 (g:Matrix (Fin 2) (Fin 2) K) (q:ℕ) (z z':M.F) :
    Integrable fun a => 𝔟.stepA5 g q z a-𝔟.stepA5 g q z' a := by
  have := (L2F.intgGtStep (𝔟.suppIdeal g q) (sub25 z q)).sub
    (L2F.intgGtStep (𝔟.suppIdeal g q) (sub25 z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)
/-- 将差展开为积分 -/
theorem matEqStep (g:Matrix (Fin 2) (Fin 2) K) (z z':M.F) (q:ℕ) :
    𝔟.mat209 g z q-𝔟.mat209 g z' q = ∫ a, (𝔟.stepA5 g q z a-𝔟.stepA5 g q z' a) := by
  rw [mat209, mat209, sub_sub_sub_cancel_right, matE, matE (sub25 z' q), L2F.stepE3,
    L2F.stepE3, ← integral_sub (L2F.intgGtStep _ _) (L2F.intgGtStep _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)
/-- 推出𝔟.mat209 g 0 q=0 -/
theorem matEqZero32 (g:Matrix (Fin 2) (Fin 2) K) (q:ℕ):𝔟.mat209 g 0 q = 0 := sub_self _
/-- 将𝔟.mat209展开为积分 -/
theorem integrableEqStep_2 (g:Matrix (Fin 2) (Fin 2) K) (z:M.F) (q:ℕ) :
    𝔟.mat209 g z q = ∫ a, (𝔟.stepA5 g q z a-𝔟.stepA5 g q 0 a) := by
  rw [← matEqStep, matEqZero32, sub_zero]
variable (hg:g.det ≠ 0)
include hg
/-- 将𝔟.stepA5化为和 -/
theorem step78 {z:M.F} {R:ℝ} (hz:z.LowS R) {q:ℕ} {a:ℝ} (h:a ≤ q-R) (n:ℕ) :
    𝔟.stepA5 g (q+n) z a = 𝔟.stepA5 g q z a+n*𝔟.rank :=
  𝔟.add177 hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n
/-- 化简核对𝔟.stepA5的等式 -/
theorem step72 {z:M.F} {R:ℝ} (hz:z.LowS R) (q:ℕ) {a:ℝ} (h:R < a) :
    𝔟.stepA5 g (q+1) z a = 𝔟.stepA5 g q z (a-1) := by
  rw [stepA5, 𝔟.add150 hg (hz.high _ (by simpa using h)), stepA5]
  simp only [Nat.cast_succ, sub_sub, add_comm]
/-- 将stepA5值化为R*𝔟.rank -/
theorem stepEqMul {R:ℕ} {a:ℝ} (h:a ∈ Set.Ioc (R-1:ℝ) R):𝔟.stepA5 g (2*R) 0 a = R*𝔟.rank := by
  have bot: ∀ i < R, (0:M.F).step (a-i) = ⊥ := fun i hi => by
    have:(i:ℝ)+1 ≤ R := by exact_mod_cast hi
    exact L2F.constEqBot3 (by linarith [h.1])
  have top := 𝔟.add177 hg (q := 0) (X := fun i => (0:M.F).step (a-(i+R:ℕ)))
    (fun i _ => L2F.constEqTop2 (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [valEqZero173, zero_add, zero_add] at top
  rw [two_mul, stepA5, 𝔟.add246 hg R bot, top]
/-- 将𝔟.mat209化为和 -/
theorem mat699 {z:M.F} {R:ℕ} (hz:z.LowS R) {q:ℕ} (hq:2*R ≤ q):𝔟.mat209 g z (q+1) =
    𝔟.mat209 g z q + ∫ a in (R-1:ℝ)..R, (𝔟.stepA5 g (2*R) z a-R*𝔟.rank) := by
  have h0:(0:M.F).LowS R := L2F.antiA.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [integrableEqStep_2, integrableEqStep_2, intId26 (𝔟.intgGtStep11 g (2*R+n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le:a ≤ (2*R:ℕ)-R := by push_cast; linarith [ha.2]
    rw [𝔟.step78 hg hz le, 𝔟.step78 hg h0 le, 𝔟.stepEqMul hg ha]
    ring
  · intro a ha
    have le:a ≤ (2*R+n:ℕ)-R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.step78 hg hz le, 𝔟.step78 hg h0 le]
    ring
  · intro a ha
    rw [𝔟.step72 hg hz _ ha, 𝔟.step72 hg h0 _ ha]
/-- 分情形时用积控制两项之差 -/
theorem matDist (z z':M.F) (q:ℕ) :
    |𝔟.mat209 g z q/q-𝔟.mat209 g z' q/q| ≤ √𝔟.rank*dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq':(0:ℝ) < q := by exact_mod_cast hq
  have h := matLeDist2 (L2F.ofLatEl (𝔟.suppIdeal g q)) (sub25 z q) (sub25 z' q)
  rw [← Real.sqrt_sq (valNN _), L2F.pow5, FMS.subCardEq, 𝔟.mul17 hg, dist40,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', mat209, mat209, sub_sub_sub_cancel_right, matE,
    matE (sub25 z' q)]
  exact h
/-- 证明积分的收敛性 -/
theorem tendstoGtMat19 {z:M.F} {R:ℕ} (hz:z.LowS R):Tendsto (fun q:ℕ => 𝔟.mat209 g z q/q)
    atTop (𝓝 (∫ a in (R-1:ℝ)..R, (𝔟.stepA5 g (2*R) z a-R*𝔟.rank))) :=
  tendstoGtTop71 fun _ hq => 𝔟.mat699 hg hz hq
/-- 由mul_zero推得tendstoGtMat3 -/
theorem tendstoGtMat3 (z:M.F):Tendsto (fun q:ℕ => 𝔟.mat209 g z q/q) atTop (𝓝 (𝔟.intSubr g z)) := by
  refine tendsto_nhds_limUnder (exTendstoTop2 fun ε hε => ?_)
  have lim := (L2F.tendstoGtDist2 z).const_mul √𝔟.rank
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.tendstoGtMat19 hg (R := n) (L2F.lowEqLeft z n),
    fun q => (𝔟.matDist hg _ _ q).trans hn.le⟩
/-- 将𝔟.intSubr展开为积分 -/
theorem step47 {z:M.F} {R:ℕ} (hz:z.LowS R) :
    𝔟.intSubr g z = ∫ a in (R-1:ℝ)..R, (𝔟.stepA5 g (2*R) z a-R*𝔟.rank) :=
  tendsto_nhds_unique (𝔟.tendstoGtMat3 hg z) (𝔟.tendstoGtMat19 hg hz)
/-- 用积控制两项之差 -/
theorem subLeDist18 (z z':M.F): |𝔟.intSubr g z-𝔟.intSubr g z'| ≤ √𝔟.rank*dist z z' :=
  le_of_tendsto' ((𝔟.tendstoGtMat3 hg z).sub (𝔟.tendstoGtMat3 hg z')).abs (𝔟.matDist hg z z')
end SatF
end BinFm
end APF
end
end

/- P.M49649 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 化简证geodesicPt与sub42换序 -/
theorem subLeIffGt {J:Type} [Fintype J] (x y:J → M.F) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) :
    geodesicPt (sub42 x) (sub42 y) t = sub42 fun j => geodesicPt (x j) (y j) t := by
  simp only [toNNRealId2 _ _ ht, stepIdExactsGt, stepSumGt]
/-- 逐点，把sub25化为平移 -/
theorem natAbs11 (z:M.F) (a:ℝ) (q:ℕ):sub25 (z.shift a) q = (sub25 z q).shift a := by
  apply APF.L2F.ext
  funext b
  simp only [L2F.natAbsEqStep, step13, sub_right_comm]
namespace SatF
variable (𝔟 lim3:SatF M) {g:Matrix (Fin 2) (Fin 2) K}
/-- 环化简，将𝔟.mat209化为和 -/
theorem mat352 (hg:g.det ≠ 0) (z:M.F) (a:ℝ) (q:ℕ) :
    𝔟.mat209 g (z.shift a) q = 𝔟.mat209 g z q+a*𝔟.rank*q := by
  rw [mat209, mat209, natAbs11, L2F.mat33, L2F.matIdEq, FMS.subCardEq, 𝔟.mul17 hg]
  ring
/-- 把mat209化为积 -/
theorem constEqMat3 (hg:g.det ≠ 0) (S:M.Sub Unit) (z:M.F) (q:ℕ) :
    (const S).mat209 g z q = cPair (L2F.ofLatEl S) z*q := by
  rw [mat209, constE S hg, stepExactsGt, sub25, sub25, mat142, mat142, ← Finset.sum_sub_distrib]
  simp [L2F.mat33, matE z, mul_comm]
/-- 比较stepA5在z和z'处 -/
theorem stepBd36 (q:ℕ) {z z':M.F} (h: ∀ a, z.step a ≤ z'.step a) (a:ℝ) :
    𝔟.stepA5 g q z a ≤ 𝔟.stepA5 g q z' a :=
  FMS.strictrank.monotone (inf_le_inf_left _ (subTopUniqueLe fun _ => h _))
/-- 比较mat209在z和z'处 -/
theorem matBd98 {z z':M.F} (h: ∀ a, z.step a ≤ z'.step a) (q:ℕ):𝔟.mat209 g z q ≤ 𝔟.mat209 g z' q := by
  rw [← sub_nonneg, matEqStep]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.stepBd36 q h a)
/-- 化简估计差的上界 -/
theorem matBd94 (hConstBd:lim3 ≤ 𝔟) {z z':M.F} (h: ∀ a, z.step a ≤ z'.step a) (q:ℕ) :
    lim3.mat209 g z' q-lim3.mat209 g z q ≤ 𝔟.mat209 g z' q-𝔟.mat209 g z q := by
  rw [matEqStep, matEqStep]
  refine integral_mono (lim3.intgGtStep11 g q z' z) (𝔟.intgGtStep11 g q z' z) fun a => ?_
  have le := RLat.relBd3 (inf_le_inf_left (𝔟.suppIdeal g q) ((subTopUniqueLe fun _ => h _ :
    (sub25 z q).step a ≤ (sub25 z' q).step a))) (lim3.suppIdeal g q)
  simp only [RLat.rel, inf_right_comm _ _ (lim3.suppIdeal g q), inf_eq_right.2 (iSupMonoSubmSysLe2 hConstBd g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))
/-- 化简证g'换成g不改变mat209 -/
theorem mat298 {g':Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (hg':g'.det ≠ 0) {a:K}
    (h:g' 0 = a • g 0) (z:M.F) (q:ℕ):𝔟.mat209 g' z q = 𝔟.mat209 g z q := by
  have step: ∀ (y:M.F) b, 𝔟.stepA5 g' q y b = 𝔟.stepA5 g q y b := fun y b =>
    𝔟.hgMatEq3 hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [integrableEqStep_2, step]
/-- 将mat209写作𝔟.mat209值 -/
theorem appMat3 {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (z:M.F) (q:ℕ) :
    (𝔟.hom φ).mat209 g (FMS.mapF φ hφ z) q = 𝔟.mat209 g z q := by
  have step: ∀ (y:M.F) b, (𝔟.hom φ).stepA5 g q (FMS.mapF φ hφ y) b = 𝔟.stepA5 g q y b := fun y b =>
    𝔟.appMat4 φ hφ g q fun i => y.step (b-i)
  have zero:(0:N.F) = FMS.mapF φ hφ 0 := (L2F.const6 _ _ _ 0).symm
  simp only [integrableEqStep_2, zero, step]
/-- 逐项，将stepA5展开为有限和 -/
theorem pullEqStep (Λ:Frobenius K) (s:OnePoint K) (m:ℕ) (z:M.F) (a:ℝ) :
    (𝔟.pull Λ).stepA5 (toZeroMat s) (Λ.q*m) ((Λ.q:ℝ≥0) • z) a =
      ∑ r:Fin Λ.q, 𝔟.stepA5 (toZeroMat (Λ.up 1 s)) m z ((a-(r:ℕ))/Λ.q) := by
  have hq:(Λ.q:ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [stepA5, pullEqSum]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [L2F.stepBd (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring
/-- 转换数域，把mat209化为积 -/
theorem pullEqMat (Λ:Frobenius K) (s:OnePoint K) (m:ℕ) (z:M.F) :
    (𝔟.pull Λ).mat209 (toZeroMat s) ((Λ.q:ℝ≥0) • z) (Λ.q*m) =
      Λ.q*(Λ.q*𝔟.mat209 (toZeroMat (Λ.up 1 s)) z m) := by
  have hq:(Λ.q:ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.intgGtStep11 (toZeroMat (Λ.up 1 s)) m z 0
  rw [integrableEqStep_2, ← RMA.valEqZero10 (X := M.F) (Λ.q:ℝ≥0)]
  simp only [pullEqStep, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r:Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r:ℕ),
    Finset.sum_congr rfl fun (r:Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.stepA5 (toZeroMat (Λ.up 1 s)) m z (a/Λ.q)-𝔟.stepA5 (toZeroMat (Λ.up 1 s)) m 0 (a/Λ.q)) (r:ℕ)),
    Measure.integral_comp_div fun a => 𝔟.stepA5 (toZeroMat (Λ.up 1 s)) m z a-𝔟.stepA5 (toZeroMat (Λ.up 1 s)) m 0 a,
    ← integrableEqStep_2]
  simp
/-- 将𝔠.intSubr化为和 -/
theorem add260 {N:FMS.{0} K} {𝔠:SatF N} {g':Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
    (hg':g'.det ≠ 0) {z:M.F} {z':N.F} {m:ℝ} (h: ∀ q, 𝔠.mat209 g' z' q = 𝔟.mat209 g z q+m*q) :
    𝔠.intSubr g' z' = 𝔟.intSubr g z+m := by
  refine tendsto_nhds_unique (𝔠.tendstoGtMat3 hg' z') (((𝔟.tendstoGtMat3 hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]
/-- 化简得𝔟.rank≤M.mass -/
theorem monotoneLeTopLe:𝔟.rank ≤ M.mass := by
  rw [← 𝔟.tendstoUniqueEq (p := (1, 0)) (by simp)]
  exact FMS.strictrank.monotone le_top
end SatF
end BinFm
end APF
end
end

/- P.M38925 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 用discretize定义natAbsInlBd -/
abbrev natAbsInlBd (z:M.F) (θ:ℝ):M.F := (z.shift θ).discretize 1 0 one_pos
/-- 将阶梯值写作z.step值 -/
theorem step20 (z:M.F) (θ a:ℝ):(natAbsInlBd z θ).step a = z.step (⌈a⌉ - θ) := by simp
/-- 构造IntStep所需见证 -/
theorem lowLeRfl2 (z:M.F) (θ:ℝ) (n:ℕ):IntStep ((natAbsInlBd z θ).truncate n) n := by
  refine ⟨fun a => ?_, (L2F.lowEqLeft _ n).low _ le_rfl, (L2F.lowEqLeft _ n).high _ (by simp)⟩
  have low:((⌈a⌉ : ℤ):ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high:((⌈a⌉ : ℤ):ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [L2F.stepE, step20, NNReal.coe_natCast, low, high, Int.ceil_intCast]
/-- 分类估计阶梯值的上界 -/
theorem stepBd35 {z z':M.F} (h: ∀ a, z.step a ≤ z'.step a) (A:ℝ≥0) (a:ℝ) :
    (z.truncate A).step a ≤ (z'.truncate A).step a := by
  simp only [L2F.stepE]
  split_ifs
  exacts [le_rfl, h a, le_rfl]
/-- 用和控制半径 -/
theorem addBd378 (z:M.F) {θ:ℝ} (hθ:θ ∈ Set.Ioc (0:ℝ) 1) (n:ℕ) :
    radius ((natAbsInlBd z θ).truncate n) ≤ √M.mass+(radius z + √M.mass) := by
  have clip := (L2F.lipschitzGtLam (n:ℝ≥0)).dist_le_mul (natAbsInlBd z θ) 0
  rw [(L2F.antiA.mono (NNReal.coe_nonneg _)).lamE2, NNReal.coe_one, one_mul] at clip
  have round := L2F.distLeMul (θ := 0) one_pos (z.shift θ)
  rw [one_mul, dist_comm] at round
  have const:radius ((0:M.F).shift θ) ≤ √M.mass := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [L2F.natAbsEqConst]
    have := L2F.powBd60 (x := (L2F.const θ:M.F)) (R := 1)
      (L2F.constEqTop2 (by linarith [hθ.1])) fun a ha => L2F.constEqBot3 (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.shift θ) ((0:M.F).shift θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (L2F.dist17 z 0 θ).le const))))
namespace SatF
variable (𝔟:SatF M) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
include hg
/-- 把𝔟.intSubr化为𝔟.matUnder -/
theorem stepIntEq {z:M.F} {R:ℕ} (hz:IntStep z R):𝔟.intSubr g z = 𝔟.matUnder g z R := by
  rw [𝔟.step47 hg (lowTopLeIff hz), intervalIntegral.integral_congr_ae (g := fun _ => 𝔟.matUnder g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step: ∀ i:ℕ, z.step (a-i) = z.step (R-i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [stepA5, step]
  rfl
/-- 比较intSubr在z和z'处 -/
theorem leLeDivLe {z z':M.F} (h: ∀ a, z.step a ≤ z'.step a):𝔟.intSubr g z ≤ 𝔟.intSubr g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendstoGtMat3 hg z) (𝔟.tendstoGtMat3 hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.matBd98 h q) q.cast_nonneg
/-- 化简得𝔟.intSubr g 0=0 -/
theorem valEqZero313:𝔟.intSubr g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendstoGtMat3 hg 0) (by simp [matEqZero32])
/-- 由mul_zero推得tendstoGtTop13 -/
theorem tendstoGtTop13 (z:M.F):Tendsto (fun n:ℕ => 𝔟.intSubr g (z.truncate n)) atTop (𝓝 (𝔟.intSubr g z)) := by
  have lim := (L2F.tendstoGtDist2 z).const_mul √𝔟.rank
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.subLeDist18 hg _ _
/-- 将𝔟.intSubr展开为积分 -/
theorem intId18 (z:M.F) (n:ℕ) :
    𝔟.intSubr g (z.truncate n) = ∫ θ in (0:ℝ)..1, 𝔟.intSubr g ((natAbsInlBd z θ).truncate n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.stepA5 g (2*n) (z.truncate n) a-n*𝔟.rank) n
  rw [sub_zero] at flip
  rw [𝔟.step47 hg (R := n) (L2F.lowEqLeft z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1:ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt:θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.stepIntEq hg (lowLeRfl2 z θ n), matUnder, stepA5, truncA, mulEqPr]
  congr 4
  funext i
  have hi:((i:ℕ):ℝ)+1 ≤ 2*n := by exact_mod_cast i.2
  have i0:(0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  simp only [L2F.stepE, step20, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring
/-- 将𝔟.intSubr展开为积分 -/
theorem int12 (z:M.F):𝔟.intSubr g z = ∫ θ in (0:ℝ)..1, 𝔟.intSubr g (natAbsInlBd z θ) := by
  refine tendsto_nhds_unique (𝔟.tendstoGtTop13 hg z) ?_
  simp only [𝔟.intId18 hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.rank*(√M.mass+(radius z + √M.mass))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendstoGtTop13 hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.leLeDivLe hg (stepBd35 (fun a => ?_) _)).aestronglyMeasurable
    rw [step20, step20]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.subLeDist18 hg ((natAbsInlBd z θ).truncate n) 0
    rw [𝔟.valEqZero313 hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (addBd378 z hθ n) (Real.sqrt_nonneg _))
end SatF
/-- 分类证差可积 -/
theorem SaturatedFil.integrableEqStep_2 (c:SaturatedFil M) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (z:M.F) (q:ℕ) :
    Integrable (fun a => (c.step a).mat209 g z q-if a ≤ 0 then z.mom1*q else 0) ∧
    cPair (sub25 z q) (c.suppIdeal g hg q)-cPair (sub25 (0:M.F) q) (c.suppIdeal g hg q) =
      ∫ a, ((c.step a).mat209 g z q-if a ≤ 0 then z.mom1*q else 0) := by
  have mean:(sub25 z q).mom1-(sub25 (0:M.F) q).mom1 = z.mom1*q := by
    have := SatF.constEqMat3 hg ⊤ z q
    rw [SatF.mat209, SatF.constE _ hg, subEqTop, matE, matE (sub25 0 q)] at this
    simpa only [L2F.topEqConst, L2F.matEqMul, one_mul] using this
  have e: ∀ a, ((c.step a).mat209 g z q-if a ≤ 0 then z.mom1*q else 0) =
      (cPair (L2F.ofLatEl ((c.suppIdeal g hg q).step a)) (sub25 z q)-if a ≤ 0 then (sub25 z q).mom1 else 0) -
      (cPair (L2F.ofLatEl ((c.suppIdeal g hg q).step a)) (sub25 0 q)-if a ≤ 0 then (sub25 (0:M.F) q).mom1 else 0) := by
    intro a
    rw [SatF.mat209, matE, matE (sub25 0 q), ← mean]
    change _ = cPair (L2F.ofLatEl ((c.step a).suppIdeal g q)) _-_-(cPair (L2F.ofLatEl ((c.step a).suppIdeal g q)) _-_)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(L2F.intgGtStep2 _ _).sub (L2F.intgGtStep2 _ _), ?_⟩
  rw [integral_sub (L2F.intgGtStep2 _ _) (L2F.intgGtStep2 _ _), ← L2F.integrableEqStep, ← L2F.integrableEqStep,
    matE, matE (sub25 0 q)]
/-- 证明积分的收敛性 -/
theorem SaturatedFil.tendstoGtStep8 (c:SaturatedFil M) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (z:M.F) :
    Tendsto (fun q:ℕ => ∫ a, ((c.step a).mat209 g z q-if a ≤ 0 then z.mom1*q else 0)/q) atTop
      (𝓝 (c.intSubr g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e:c.intSubr g z = ∫ a, ((c.step a).intSubr g z-if a ≤ 0 then z.mom1 else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div: ∀ q:ℕ, 0 < q → ∀ a, ((c.step a).mat209 g z q-if a ≤ 0 then z.mom1*q else 0)/q =
      (c.step a).mat209 g z q/q-if a ≤ 0 then z.mom1 else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.mass*radius z + |z.mom1|)
    (.of_forall fun q => ((c.integrableEqStep_2 hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha:a ∈ Set.Icc (min lo 0) (max hi 1)
    · have evalBd := (c.step a).matDist hg z 0 q
      rw [SatF.matEqZero32, zero_div, sub_zero] at evalBd
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (evalBd.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).monotoneLeTopLe) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top:c.step a = SatF.const ⊤ :=
        le_antisymm (fun e => le_top.trans (SatF.constEqTop e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, SatF.constEqMat3 hg, ite_eq_left h.2.le, L2F.topEqConst, L2F.matEqMul, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot:c.step a = SatF.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e => (SatF.constEqBot2 e).le.trans bot_le
      rw [bot, SatF.constEqMat3 hg, ite_eq_right (by linarith [h.2]), L2F.botEqZero, matEqZero2, zero_mul, sub_self]
  · refine (((c.step a).tendstoGtMat3 hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm
end BinFm
end APF
end
end

/- P.M75561 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
section PadicPure
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (𝔟 lim3:SatF M) (c c':SaturatedFil M)
/-- 化简证sub25与box换序 -/
theorem distDistGt (z z':M.F) (q:ℕ):sub25 (APF.RMA.box z z') q = (APF.RMA.box (sub25 z q) (sub42 fun _ => z')) := by
  simp only [sub25, stepSumGt, L2F.natAbsE2]
/-- 将距离展开为积 -/
theorem dist37 (z z':M.F) (q:ℕ):dist (sub25 z q) (sub25 z' q)^2 = q*dist z z'^2 := by
  rw [dist40, mul_pow, Real.sq_sqrt q.cast_nonneg]
/-- 化简证sub25与geodesicPt换序 -/
theorem hpStepEq (z z':M.F) (q:ℕ) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) :
    sub25 (geodesicPt z z' t) q = geodesicPt (sub25 z q) (sub25 z' q) t := by
  simp only [sub25, subLeIffGt _ _ ht, lipschitzEqEq (L2F.isoGtAbs _) z z' ht]
/-- 二元型滤过中c.rHEqSupp非负 -/
theorem SaturatedFil.valNonneg33:0 ≤ c.rHEqSupp := integral_nonneg fun a => (c.step a).valNonneg33
include hg
/-- 验证tendstoGtMat2 -/
theorem SatF.tendstoGtMat2 (z:M.F):Tendsto (fun q:ℕ => (cPair (sub25 z q) (L2F.ofLatEl (𝔟.suppIdeal g q)) -
    cPair (sub25 (0:M.F) q) (L2F.ofLatEl (𝔟.suppIdeal g q)))/q) atTop (𝓝 (𝔟.intSubr g z)) := 𝔟.tendstoGtMat3 hg z
/-- 化简证明tendstoGtMat2 -/
theorem SaturatedFil.tendstoGtMat2 (z:M.F):Tendsto (fun q:ℕ => (cPair (sub25 z q) (c.suppIdeal g hg q) -
    cPair (sub25 (0:M.F) q) (c.suppIdeal g hg q))/q) atTop (𝓝 (c.intSubr g z)) := by
  simpa only [(c.integrableEqStep_2 hg z _).2, integral_div] using c.tendstoGtStep8 hg z
/-- 把𝔟.intSubr化为𝔟.matUnder -/
theorem SatF.natAbsInlBdEq {z:M.F} {R:ℕ} (hz:IntStep z R):𝔟.intSubr g z = 𝔟.matUnder g z R :=
  𝔟.stepIntEq hg hz
/-- 推出c.intSubr g z=c.matUnder g z R -/
theorem SaturatedFil.natAbsInlBdEq {z:M.F} {R:ℕ} (hz:IntStep z R):c.intSubr g z = c.matUnder g z R := by
  simp only [SaturatedFil.intSubr, SaturatedFil.matUnder, SatF.natAbsInlBdEq hg _ hz]
/-- 将𝔟.intSubr展开为积分 -/
theorem SatF.natAbs8 (z:M.F) :
    𝔟.intSubr g z = ∫ θ in (0:ℝ)..1, 𝔟.intSubr g ((z.shift θ).discretize 1 0 one_pos) := 𝔟.int12 hg z
/-- 推出𝔟.intSubr g 0=0 -/
theorem SatF.isConstructibleIdeal:𝔟.intSubr g 0 = 0 := 𝔟.valEqZero313 hg
/-- 将𝔟.intSubr化为和 -/
theorem SatF.natAbsEqAdd2 (z:M.F) (a:ℝ):𝔟.intSubr g (z.shift a) = 𝔟.intSubr g z+a*𝔟.rank :=
  𝔟.add260 hg hg (𝔟.mat352 hg z a)
/-- 把intSubr化为cPair -/
theorem SatF.constEqMat2 (S:M.Sub Unit) (z:M.F):(SatF.const S).intSubr g z = cPair (L2F.ofLatEl S) z := by
  have := (SatF.const S).add260 hg hg (z := 0) (z' := z) (m := cPair (L2F.ofLatEl S) z) fun q => by
    rw [SatF.constEqMat3 hg, SatF.matEqZero32, zero_add]
  rwa [SatF.isConstructibleIdeal hg, zero_add] at this
/-- 比较intSubr在z和z'处 -/
theorem SatF.stepLeTendstoLe {z z':M.F} (h: ∀ a, z.step a ≤ z'.step a):𝔟.intSubr g z ≤ 𝔟.intSubr g z' :=
  𝔟.leLeDivLe hg h
/-- 线性组合估计差的上界 -/
theorem SatF.subBd11 (hConstBd:lim3 ≤ 𝔟) {z z':M.F} (h: ∀ a, z.step a ≤ z'.step a) :
    𝔟.intSubr g z-lim3.intSubr g z ≤ 𝔟.intSubr g z'-lim3.intSubr g z' := by
  have := le_of_tendsto_of_tendsto' ((lim3.tendstoGtMat3 hg z').sub (lim3.tendstoGtMat3 hg z))
    ((𝔟.tendstoGtMat3 hg z').sub (𝔟.tendstoGtMat3 hg z)) fun q => by
      simpa only [← sub_div] using div_le_div_of_nonneg_right (𝔟.matBd94 lim3 hConstBd h q) q.cast_nonneg
  linarith
/-- 化简证g'换成g不改变intSubr -/
theorem SatF.addHgEq {g':Matrix (Fin 2) (Fin 2) K} (hg':g'.det ≠ 0) {a:K} (h:g' 0 = a • g 0) (z:M.F) :
    𝔟.intSubr g' z = 𝔟.intSubr g z := by
  simpa using 𝔟.add260 hg hg' (m := 0) fun q => by rw [𝔟.mat298 hg hg' h, zero_mul, add_zero]
omit hg in
/-- 将intSubr写作𝔟.intSubr值 -/
theorem SatF.algMap34 (γ:GL (Fin 2) K) (z:M.F):(𝔟.algMap7 γ).intSubr (g*γ) z = 𝔟.intSubr g z := by
  simp only [SatF.intSubr, SatF.algMap41]
/-- 将intSubr写作𝔟.intSubr值 -/
theorem SatF.monotoneZeroLeOneEq {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (z:M.F) :
    (𝔟.hom φ).intSubr g (FMS.mapF φ hφ z) = 𝔟.intSubr g z := by
  simpa using 𝔟.add260 hg hg (m := 0) fun q => by rw [𝔟.appMat3 φ hφ, zero_mul, add_zero]
omit hg in
/-- 转换数域，把intSubr化为积 -/
theorem SatF.pullEqMul (Λ:Frobenius K) (s:OnePoint K) (z:M.F) :
    (𝔟.pull Λ).intSubr (toZeroMat s) ((Λ.q:ℝ≥0) • z) = Λ.q*𝔟.intSubr (toZeroMat (Λ.up 1 s)) z := by
  have det: ∀ v:OnePoint K, (toZeroMat v).det ≠ 0 := fun v => by rw [matEqOne2]; exact one_ne_zero
  have hq:(Λ.q:ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendstoGtMat3 (det s) _).comp (tendsto_id.const_mul_atTop' Λ.q_pos))
    (((𝔟.tendstoGtMat3 (det _) z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, 𝔟.pullEqMat, Nat.cast_mul, mul_div_mul_left _ _ hq, mul_div_assoc]
end PadicPure
end BinFm
end APF
end
end

/- P.M47583 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
open SMS SMS.Sub
/-- 逐点，把arAct化为x 0 -/
private theorem arF (q:ℕ) (x:Fin (q+1) → M.W):arAct M.W (coordA K (q+1) 0) x = fun _ => x 0 := by
  funext u
  simp [arEqSum, coordA]
/-- 用外延性，将coordA化为积 -/
private theorem coord14 (q:ℕ):coordA K (q+1) 0 = coordA K 1 0*trunc K 1 (q+1) := by
  ext u j
  simp [Matrix.mul_apply, coordA, trunc, eq_comm]
namespace SatF
variable (𝔟:SatF M) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
include hg
/-- 分情形时用和控制𝔟.truncA -/
theorem addBd426 (q:ℕ) (X:ℕ → M.Sub Unit):𝔟.truncA g (q+1) X ≤
    FMS.rank (M := M) (𝔟.fiber (oneMat g) ⊓ X 0)+𝔟.truncA g q fun i => X (i+1) := by
  have lead:(𝔟.suppIdeal g (q+1)).map (coordA K (q+1) 0) = 𝔟.fiber (oneMat g) := by
    rw [coord14, ← Sub.hIdL, 𝔟.truncE hg (by omega), 𝔟.coordE hg]
  have sumSm2 := 𝔟.add150 hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at sumSm2
  rw [← sumSm2, truncA, FMS.rankMapKer (coordA K (q+1) 0), truncA, inf_assoc]
  refine add_le_add (FMS.strictrank.monotone ((leInfInfLeLeftLe _ _ _).trans (inf_le_inf lead.le ?_)))
    (FMS.strictrank.monotone (inf_le_inf_left _ fun x hx => (iffEquiv _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [arF]
    exact (iffEquiv _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (iffEquiv _ x).1 hx.1 i.succ) i
    exact arF q x ▸ hx.2
/-- 归纳时用和式控制𝔟.truncA -/
theorem sumBd128 (q:ℕ) (X:ℕ → M.Sub Unit) :
    𝔟.truncA g q X ≤ ∑ i:Fin q, FMS.rank (M := M) (𝔟.fiber (oneMat g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [valEqZero173]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.addBd426 hg q X).trans (add_le_add_right (ih _) _)
/-- 将rank值化为𝔟.rank -/
theorem mulEq4:FMS.rank (𝔟.fiber (oneMat g)) = 𝔟.rank := by
  simpa [truncA, subEqTop, 𝔟.mul17 hg] using (𝔟.arCoordEq hg fun _ => ⊤).symm
/-- 将𝔟.truncA展开为有限和 -/
theorem sum382 (q:ℕ) {X:ℕ → M.Sub Unit} (hX: ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.truncA g q X = ∑ i:Fin q, FMS.rank (M := M) (𝔟.fiber (oneMat g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [valEqZero173]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.add150 hg h, Fin.sum_univ_succ, ih fun i => (hX (i+1)).imp_right fun h' j hj =>
        h' (j+1) (by omega)]
      simp [h, FMS.rank_bot]
    · simp [truncA, h, subEqTop, 𝔟.mul17 hg, 𝔟.mulEq4 hg]
/-- 分情形时用积控制𝔟.mat209 -/
theorem matBd138 (z:M.F) (q:ℕ):𝔟.mat209 g z q ≤ cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z*q := by
  have const: ∀ (y:M.F) a, (SatF.const (𝔟.fiber (oneMat g))).stepA5 g q y a =
      ∑ i:Fin q, FMS.rank (M := M) (𝔟.fiber (oneMat g) ⊓ y.step (a-(i:ℕ))) := fun y a => by
    rw [stepA5, truncA, constE _ hg, smsSubGt, sum7]
  rw [← constEqMat3 hg, integrableEqStep_2, integrableEqStep_2]
  refine integral_mono (intgGtStep11 _ g q z 0) (intgGtStep11 _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.sumBd128 hg q fun i => z.step (a-i))
    (𝔟.sum382 hg q (X := fun i => (0:M.F).step (a-i)) fun i => ?_).ge
  rcases le_or_gt (a-i) 0 with h | h
  · exact .inr fun j hj => L2F.constEqTop2 (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (L2F.constEqBot3 h)
/-- 用cPair控制𝔟.intSubr -/
theorem matBd3 (z:M.F):𝔟.intSubr g z ≤ cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  refine le_of_tendsto (𝔟.tendstoGtMat3 hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.matBd138 hg z q)
end SatF
end BinFm
end APF
end
end

/- P.M74142 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 线性组合估计差的上界 -/
theorem rangeStep10.matBd59 {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] (p p' y y':X) :
    cPair y y' - √(dist p p'^2+radius y^2-2*(cPair p' y-cPair p y))*radius y' ≤ cPair p' y'-cPair p y' := by
  have opTgt:dist (APF.RMA.box p y) p' ≤ √(dist p p'^2+radius y^2-2*(cPair p' y-cPair p y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := matBd p' p y
    rw [intIoi, intIoi, powEqMat, matE _ p', matE p p']
    linarith
  have h₁ := (matLeDist y' _ _).trans (mul_le_mul_of_nonneg_left opTgt (valNN y'))
  have h₂ := matBd y' p y
  rw [matE y y', matE p' y', matE p y']
  linarith
namespace SaturatedFil
variable (c:SaturatedFil M) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
/-- 用差定义botBotGt -/
def botBotGt (z z':M.F) (q:ℕ):ℝ := cPair (sub25 z' q) (c.suppIdeal g hg q)-cPair (sub25 z q) (c.suppIdeal g hg q)
/-- 由botBotGt推得tendstoGtTop33 -/
theorem tendstoGtTop33 (z z':M.F) :
    Tendsto (fun q:ℕ => c.botBotGt hg z z' q/q) atTop (𝓝 (c.intSubr g z'-c.intSubr g z)) := by
  simpa only [botBotGt, ← sub_div, sub_sub_sub_cancel_right] using (c.tendstoGtMat2 hg z').sub (c.tendstoGtMat2 hg z)
end SaturatedFil
/-- 二元型滤过中有a≤b -/
theorem rangeStep10.aLeB12 {u v:ℕ → ℝ} {a b:ℝ} (hu:Tendsto (fun q:ℕ => u q/q) atTop (𝓝 a))
    (hvAux:Tendsto (fun q:ℕ => v q/q) atTop (𝓝 b)) (h: ∀ q, u q ≤ v q):a ≤ b :=
  le_of_tendsto_of_tendsto' hu hvAux fun q => div_le_div_of_nonneg_right (h q) q.cast_nonneg
/-- 由congr'推得tendstoGtTop17 -/
theorem rangeStep10.tendstoGtTop17 (a:ℝ):Tendsto (fun q:ℕ => q*a/q) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]
/-- 改写得√q*a*(√q*b)=q*(a*b) -/
theorem rangeStep10.mul361 (q:ℕ) (a b:ℝ): √q*a*(√q*b) = q*(a*b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt q.cast_nonneg]
end BinFm
end APF
end
end

/- P.M76271 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
namespace SatF
/-- 推出𝔟≤const⊤ -/
theorem constBd (𝔟:SatF M):𝔟 ≤ const ⊤ := fun e => le_top.trans (constEqTop e).ge
/-- 推出const⊥≤𝔟 -/
theorem constBd2 (𝔟:SatF M):const ⊥ ≤ 𝔟 := fun e => (constEqBot2 e).le.trans bot_le
/-- 推出𝔟.degLeN lim3≤𝔟 -/
theorem infLeLeftInfLeRightLe (𝔟 lim3:SatF M):𝔟.degLeN lim3 ≤ 𝔟 := fun _ => inf_le_left
/-- 推出𝔟.degLeN lim3≤lim3 -/
theorem infLeRightInfEqLeftLe (𝔟 lim3:SatF M):𝔟.degLeN lim3 ≤ lim3 := fun _ => inf_le_right
/-- 逐点得𝔟.degLeN lim3=𝔟 -/
theorem infEqLeftInfEqRightEq {𝔟 lim3:SatF M} (h:𝔟 ≤ lim3):𝔟.degLeN lim3 = 𝔟 := SatF.ext (funext fun e => inf_eq_left.2 (h e))
/-- 逐点得𝔟.degLeN lim3=lim3 -/
theorem infEqRightConstEq {𝔟 lim3:SatF M} (h:lim3 ≤ 𝔟):𝔟.degLeN lim3 = lim3 :=
  SatF.ext (funext fun e => inf_eq_right.2 (h e))
/-- 改写证秩为零 -/
theorem constEqZero6:(const (⊥ : M.Sub Unit)).rank = 0 := by rw [constE3, FMS.rank_bot]
end SatF
namespace SaturatedFil
variable (c c':SaturatedFil M)
/-- 用积分定义degNeEval -/
def degNeEval (χ:SatF M → ℝ):ℝ := ∫ a, (χ (c.step a)-if a ≤ 0 then χ (SatF.const ⊤) else 0)
/-- 双向比较证函数可积 -/
theorem intgGtStep14 {χ:SatF M → ℝ} (h₀:χ (SatF.const ⊥) = 0) :
    Integrable fun a => χ (c.step a)-if a ≤ 0 then χ (SatF.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact intgGtSub c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => (SatF.constBd _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha:c.step a ≤ _).antisymm (SatF.constBd2 _)) χ h₀
/-- χ换成χ'不改变degNeEval -/
theorem lowEq {χ χ':SatF M → ℝ} (h: ∀ a, χ (c.step a) = χ' (c.step a)):c.degNeEval χ = c.degNeEval χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [degNeEval, ← hlo, h]
/-- 化简得c.degNeEval χ=0 -/
theorem lEqZero {χ:SatF M → ℝ} (h: ∀ 𝔟, χ 𝔟 = 0):c.degNeEval χ = 0 := by simp [degNeEval, h]
/-- 比较degNeEval在χ和χ'处 -/
theorem intTopLe {χ χ':SatF M → ℝ} (h₀:χ (SatF.const ⊥) = 0) (h₀':χ' (SatF.const ⊥) = 0)
    (top:χ (SatF.const ⊤) = χ' (SatF.const ⊤)) (h: ∀ a, χ (c.step a) ≤ χ' (c.step a)):c.degNeEval χ ≤ c.degNeEval χ' :=
  integral_mono (c.intgGtStep14 h₀) (c.intgGtStep14 h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _
/-- 核对r*c.degNeEval χ与积相等 -/
theorem mul280 (r:ℝ) (χ:SatF M → ℝ):r*c.degNeEval χ = c.degNeEval fun 𝔟 => r*χ 𝔟 := by
  simp only [degNeEval, ← integral_const_mul, mul_sub, mul_ite, mul_zero]
open Classical in
/-- 将c.degNeEval展开为有限和 -/
theorem fin7 {χ:SatF M → ℝ} (h₀:χ (SatF.const ⊥) = 0) :
    c.degNeEval χ = ∑ S ∈ c.fin.toFinset, χ S*c.degNeEval fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split: ∀ a, ∑ S ∈ c.fin.toFinset, χ S*(if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [mul280]
  simp only [degNeEval]
  rw [← integral_finsetSum _ fun S _ => c.intgGtStep14 (χ := fun 𝔟 => χ S*if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]
/-- 由lim推得tendstoGt27 -/
theorem tendstoGt27 {ι:Type*} {l:Filter ι} {χ:ι → SatF M → ℝ} {χ₀:SatF M → ℝ}
    (h₀: ∀ i, χ i (SatF.const ⊥) = 0) (h₀':χ₀ (SatF.const ⊥) = 0)
    (lim: ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.degNeEval (χ i)) l (𝓝 (c.degNeEval χ₀)) := by
  simp only [fun i => c.fin7 (h₀ i), c.fin7 h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a
/-- 把c.intSubr化为c.degNeEval -/
theorem intUpwardsEq {g:Matrix (Fin 2) (Fin 2) K} {z:M.F} (top:(SatF.const ⊤).intSubr g z = z.mom1) :
    c.intSubr g z = c.degNeEval (·.intSubr g z) := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with a ha
  simp only [top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
/-- 由c.degNeEval构造valEq -/
def valEq:ℝ := c.degNeEval fun 𝔟 => c'.degNeEval fun lim3 => (𝔟.degLeN lim3).rank
end SaturatedFil
/-- 要求MonoTopValEq含mono及top -/
structure MonoTopValEq {L:Type*} [CRL L] (f:SatF M → L) (q:ℝ):Prop where
  mono:Monotone f
  top:f (SatF.const ⊤) = ⊤
  val_eq: ∀ 𝔟, val (f 𝔟) = q*𝔟.rank
/-- 构造MonoTopValEq所需见证 -/
theorem oneMulGt {p:K × K} (hp:p ≠ 0):MonoTopValEq (fun 𝔟:SatF M => 𝔟.fiber p) 1 :=
  ⟨fun _ _ h => SatF.iSupMonoSubmSysLe h p, SatF.constEqS _ p, fun 𝔟 => (𝔟.tendstoUniqueEq hp).trans (one_mul _).symm⟩
/-- 构造MonoTopValEq所需见证 -/
theorem constMulGt {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (q:ℕ) :
    MonoTopValEq (fun 𝔟:SatF M => 𝔟.suppIdeal g q) q :=
  ⟨fun _ _ h => SatF.iSupMonoSubmSysLe2 h g q, (SatF.constE _ hg q).trans subEqTop, fun 𝔟 => 𝔟.mul17 hg q⟩
namespace MonoTopValEq
variable {L:Type*} [CRL L] {f:SatF M → L} {q:ℝ} (h:MonoTopValEq f q) {c c':SaturatedFil M} {x y:L2F L}
include h
/-- 用val控制乘q的积 -/
theorem leInfInfLeLeftLe2 (𝔟 lim3:SatF M):q*(𝔟.degLeN lim3).rank ≤ val (f 𝔟 ⊓ f lim3) :=
  h.val_eq _ ▸ L2F.strictMonotoneLe (le_inf (h.mono (𝔟.infLeLeftInfLeRightLe lim3)) (h.mono (𝔟.infLeRightInfEqLeftLe lim3)))
/-- 由单调性，将积写作val值 -/
theorem mul690 {𝔟 lim3:SatF M} (le:𝔟 ≤ lim3):q*(𝔟.degLeN lim3).rank = val (f 𝔟 ⊓ f lim3) := by
  rw [SatF.infEqLeftInfEqRightEq le, inf_eq_left.2 (h.mono le), h.val_eq]
/-- 由单调性，将积写作val值 -/
theorem mul696 {𝔟 lim3:SatF M} (le:lim3 ≤ 𝔟):q*(𝔟.degLeN lim3).rank = val (f 𝔟 ⊓ f lim3) := by
  rw [SatF.infEqRightConstEq le, inf_eq_right.2 (h.mono le), h.val_eq]
/-- 改写得f (SatF.const⊥)=⊥ -/
theorem numEqOne:f (SatF.const ⊥) = ⊥ := CRL.aEqBot (by rw [h.val_eq, SatF.constEqZero6, mul_zero])
/-- 改写证val为零 -/
theorem constEqZero8 (S:L):val (f (SatF.const ⊥) ⊓ S) = 0 := by rw [h.numEqOne, bot_inf_eq, CRL.val_bot]
/-- 改写证val为零 -/
theorem constEqZero7 (S:L):val (S ⊓ f (SatF.const ⊥)) = 0 := by rw [inf_comm, h.constEqZero8]
/-- 把cPair x y化为c.degNeEval -/
theorem mat270 (hx: ∀ a, x.step a = f (c.step a)) (y:L2F L) :
    cPair x y = c.degNeEval fun 𝔟 => cPair (L2F.ofLatEl (f 𝔟)) y := by
  simp only [L2F.integrableEqStep x, SaturatedFil.degNeEval, hx, h.top, L2F.top3]
/-- 以交的值计算配对 -/
theorem mat770 (hx: ∀ a, x.step a = f (c.step a)) (hy: ∀ a, y.step a = f (c'.step a)) :
    cPair x y = c.degNeEval fun 𝔟 => c'.degNeEval fun lim3 => val (f 𝔟 ⊓ f lim3) := by
  rw [h.mat270 hx]
  refine congrArg _ (funext fun 𝔟 => ?_)
  simp only [matE _ y, h.mat270 hy, L2F.mat29, inf_comm (f 𝔟)]
/-- 化简得q*c.valEq c'≤cPair x y -/
theorem mulLeMat3 (hx: ∀ a, x.step a = f (c.step a)) (hy: ∀ a, y.step a = f (c'.step a)) :
    q*c.valEq c' ≤ cPair x y := by
  have bot := fun 𝔟 => (h.mul696 (SatF.constBd2 𝔟)).trans (h.constEqZero7 _)
  have bot' := fun 𝔟 => (h.mul690 (SatF.constBd2 𝔟)).trans (h.constEqZero8 _)
  simp only [h.mat770 hx hy, SaturatedFil.valEq, SaturatedFil.mul280]
  exact c.intTopLe (c'.lEqZero bot') (c'.lEqZero fun _ => h.constEqZero8 _)
    (c'.lowEq fun _ => h.mul696 (SatF.constBd _)) fun a =>
      c'.intTopLe (bot _) (h.constEqZero7 _) (h.mul690 (SatF.constBd _)) fun _ => h.leInfInfLeLeftLe2 _ _
/-- 分情形得q*c.valEq c=radius x^2 -/
theorem mulEqPow7 (hx: ∀ a, x.step a = f (c.step a)):q*c.valEq c = radius x^2 := by
  simp only [← matEqPow, h.mat770 hx hx, SaturatedFil.valEq, SaturatedFil.mul280]
  refine c.lowEq fun a => c.lowEq fun b => ?_
  rcases le_total a b with le | le
  exacts [h.mul696 (c.anti le), h.mul690 (c.anti le)]
end MonoTopValEq
/-- 由tendstoGt27推得tendstoGtMat5 -/
theorem SaturatedFil.tendstoGtMat5 [Infinite K] (c c':SaturatedFil M) :
    Tendsto (fun s:OnePoint K => cPair (c.fiber (homCoords s)) (c'.fiber (homCoords s))) cofinite (𝓝 (c.valEq c')) := by
  have read := fun s => oneMulGt (M := M) (valNeZero4 s)
  simp only [fun s => (read s).mat770 (c := c) (c' := c') (x := c.fiber (homCoords s)) (y := c'.fiber (homCoords s))
    (fun _ => rfl) fun _ => rfl]
  refine c.tendstoGt27 (fun s => c'.lEqZero fun _ => (read s).constEqZero8 _) (c'.lEqZero fun 𝔟 => ?_) fun a =>
    c'.tendstoGt27 (fun s => (read s).constEqZero7 _) ?_ fun b => SatF.tendstoGt2 (c.deg a) (c'.deg b)
  · rw [SatF.infEqLeftInfEqRightEq (SatF.constBd2 _), SatF.constEqZero6]
  · rw [SatF.infEqRightConstEq (SatF.constBd2 _), SatF.constEqZero6]
/-- 核验二元型滤过中的Tendsto -/
theorem tendstoGtCofin6 {F:K × K → ℝ} {r:ℝ} (h:Tendsto (fun s:OnePoint K => F (homCoords s)) cofinite (𝓝 r)) :
    Tendsto (fun s:K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite
/-- 推出c.limCofinite c'=c.valEq c' -/
theorem SaturatedFil.matEqEq [Infinite K] (c c':SaturatedFil M):c.limCofinite c' = c.valEq c' :=
  (tendstoGtCofin6 (F := fun p => cPair (c.fiber p) (c'.fiber p)) (c.tendstoGtMat5 c')).limUnder_eq
end BinFm
end APF
end
end

/- P.M11857 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 选取ε使x.step s=x.step a -/
theorem rangeStep10.iocEqStep2 {L:Type*} [CRL L] {x:L2F L} (hx:(Set.range x.step).Finite) (a:ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a-ε) a, x.step s = x.step a := by
  have fin:((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, opTgt⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.tendstoGtStep a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a-l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e:val (x.step s) = val (x.step a) := by
    by_contra ne
    exact opTgt ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (RLat.aEqB3 (x.anti lt.le) e.le).symm
/-- 由单调性得a≤b -/
private theorem aLeB11 {a b C:ℝ} (h: ∀ δ > 0, a ≤ b+C*δ):a ≤ b := by
  have lim:Tendsto (fun δ:ℝ => b+C*δ) (𝓝[>] 0) (𝓝 (b+C*0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)
namespace SaturatedFil
/-- 用阶梯值定义stepConst2 -/
def stepConst2 (y:M.F) (hy:(Set.range y.step).Finite):SaturatedFil M where
  step a := SatF.const (y.step a)
  fin := (hy.image SatF.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (SatF.constEqZero _).1
  anti _ _ h _ := subTopUniqueLe fun _ => y.anti h
  left a := (rangeStep10.iocEqStep2 hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (L2F.stepA2 hy).low.imp fun _ => congrArg _
  high := (L2F.stepA2 hy).high.imp fun _ => congrArg _
/-- 逐点得(stepConst2 y hy).fiber p=y -/
theorem stepEqY (y:M.F) (hy) (p:K × K):(stepConst2 y hy).fiber p = y :=
  L2F.ext (funext fun _ => SatF.constEqS _ p)
/-- 逐点，把suppIdeal化为sub42 -/
theorem stepConstE (y:M.F) (hy) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (q:ℕ) :
    (stepConst2 y hy).suppIdeal g hg q = sub42 fun _ => y :=
  L2F.ext (funext fun _ => SatF.constE _ hg q)
variable (c:SaturatedFil M)
/-- 将radius值化为√(c.valEq c) -/
theorem oneSqEq {p:K × K} (hp:p ≠ 0):radius (c.fiber p) = √(c.valEq c) := by
  rw [← one_mul (c.valEq c), (oneMulGt hp).mulEqPow7 (x := c.fiber p) fun _ => rfl, Real.sqrt_sq (valNN _)]
/-- 用积控制差 -/
theorem matLeDist9 (z z':M.F) (s:OnePoint K) :
    cPair z (c.fiber (homCoords s))-cPair z' (c.fiber (homCoords s)) ≤ √(c.valEq c)*dist z z' := by
  rw [matE z, matE z', ← c.oneSqEq (valNeZero4 s)]
  exact matLeDist _ z z'
variable [Infinite K]
/-- 由stepEqY推得tendstoGtMat21 -/
theorem tendstoGtMat21 (y:M.F) (hy):Tendsto (fun s:OnePoint K => cPair y (c.fiber (homCoords s))) cofinite
    (𝓝 ((stepConst2 y hy).valEq c)) := by
  simpa only [stepEqY] using (stepConst2 y hy).tendstoGtMat5 c
/-- 选取r满足Tendsto -/
theorem tendstoGtMat10 (z:M.F) :
    ∃ r, Tendsto (fun s:OnePoint K => cPair z (c.fiber (homCoords s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, opTgt⟩ := z.rangeStrictBd2 (ε := ε/4/(√(c.valEq c)+1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at opTgt
  refine ⟨Metric.ball ((stepConst2 y hy).valEq c) (ε/2), ?_, fun u hu v hvAux =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu hvAux).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.tendstoGtMat21 y hy) (ε/4) (by positivity)] with s hs
  have h₁ := c.matLeDist9 z y s
  have h₂ := c.matLeDist9 y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]
/-- 用cPair控制乘q的积 -/
theorem mulLeMat5 {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) {z:M.F} {r:ℝ}
    (hr:Tendsto (fun s:OnePoint K => cPair z (c.fiber (homCoords s))) cofinite (𝓝 r)) (q:ℕ) :
    q*r ≤ cPair (c.suppIdeal g hg q) (sub42 fun _ => z) := by
  refine aLeB11 (C := q * √(c.valEq c)+radius (c.suppIdeal g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, opTgt⟩ := z.rangeStrictBd2 hδ
  have h₁:r-(stepConst2 y hy).valEq c ≤ √(c.valEq c)*δ :=
    le_of_tendsto' (hr.sub (c.tendstoGtMat21 y hy)) fun s =>
      (c.matLeDist9 z y s).trans (mul_le_mul_of_nonneg_left opTgt.le (Real.sqrt_nonneg _))
  have h₂ := (constMulGt hg q).mulLeMat3 (c := stepConst2 y hy) (c' := c) (x := (stepConst2 y hy).suppIdeal g hg q)
    (y := c.suppIdeal g hg q) (fun _ => rfl) fun _ => rfl
  rw [stepConstE, matE] at h₂
  have sum:dist (sub42 fun _:Fin q => y) (sub42 fun _ => z) ≤ √q*δ := by
    rw [← Real.sqrt_sq dist_nonneg, dist61, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left opTgt.le (Real.sqrt_nonneg _)
  have h₃ := (matLeDist (c.suppIdeal g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (valNN _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith
end SaturatedFil
end BinFm
end APF
end
end

/- P.M74262 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
section PadicPure
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (𝔟 lim3:SatF M) (c c':SaturatedFil M)
include hg
variable [Infinite K]
omit hg in
/-- 验证tendstoGtMat7 -/
theorem SaturatedFil.tendstoGtMat7 :
    Tendsto (fun s:OnePoint K => cPair (c.fiber (homCoords s)) (c'.fiber (homCoords s))) cofinite (𝓝 (c.limCofinite c')) :=
  c.matEqEq c' ▸ c.tendstoGtMat5 c'
omit hg in
/-- 用cPair控制c.limCofinite -/
theorem SaturatedFil.matBd73 {p:K × K} (hp:p ≠ 0):c.limCofinite c' ≤ cPair (c.fiber p) (c'.fiber p) := by
  rw [c.matEqEq, ← one_mul (c.valEq c')]
  exact (oneMulGt hp).mulLeMat3 (fun _ => rfl) fun _ => rfl
omit hg in
/-- 按定义，将c.limCofinite化为幂 -/
theorem SaturatedFil.pow8 {p:K × K} (hp:p ≠ 0):c.limCofinite c = radius (c.fiber p)^2 := by
  rw [c.matEqEq, ← one_mul (c.valEq c)]
  exact (oneMulGt hp).mulEqPow7 fun _ => rfl
/-- 用cPair控制乘q的积 -/
theorem SaturatedFil.mulLeMat7 (q:ℕ):q*c.limCofinite c' ≤ cPair (c.suppIdeal g hg q) (c'.suppIdeal g hg q) :=
  c.matEqEq c' ▸ (constMulGt hg q).mulLeMat3 (fun _ => rfl) fun _ => rfl
/-- 按定义，把幂化为积 -/
theorem SaturatedFil.powEqMul10 (q:ℕ):radius (c.suppIdeal g hg q)^2 = q*c.limCofinite c :=
  c.matEqEq c ▸ ((constMulGt hg q).mulEqPow7 fun _ => rfl).symm
/-- 将radius化为积 -/
private theorem SaturatedFil.mul662 (q:ℕ):radius (c.suppIdeal g hg q) = √q * √(c.limCofinite c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.powEqMul10 hg, Real.sqrt_sq (valNN _)]
/-- 以平方根项估计距离 -/
private theorem SaturatedFil.distLeMul61 (q:ℕ):dist (c.suppIdeal g hg q) (c'.suppIdeal g hg q) ≤ √q*c.matStep c' := by
  rw [SaturatedFil.matStep, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [intIoi, c.powEqMul10 hg, c'.powEqMul10 hg]
  linarith [SaturatedFil.mulLeMat7 hg c c' q]
omit hg in
/-- 选取r满足Tendsto -/
theorem SaturatedFil.tendstoGtMat15 (z:M.F) :
    ∃ r, Tendsto (fun s:OnePoint K => cPair z (c.fiber (homCoords s))) cofinite (𝓝 r) := c.tendstoGtMat10 z
/-- 用c.intSubr控制和 -/
theorem SaturatedFil.addBd8 (z z':M.F) {r:ℝ}
    (hr:Tendsto (fun s:OnePoint K => cPair z' (c.fiber (homCoords s))) cofinite (𝓝 r)) :
    c.intSubr g z+r ≤ c.intSubr g (APF.RMA.box z z') := by
  refine le_sub_iff_add_le'.1 (rangeStep10.aLeB12 (rangeStep10.tendstoGtTop17 r) (c.tendstoGtTop33 hg z _) fun q => ?_)
  have := matBd (c.suppIdeal g hg q) (sub25 z q) (sub42 fun _ => z')
  rw [SaturatedFil.botBotGt, distDistGt, matE, matE (sub25 z q)]
  linarith [c.mulLeMat5 hg hr q]
omit [Infinite K] in
/-- 用cPair控制c.intSubr -/
theorem SaturatedFil.matBd3 (z:M.F):c.intSubr g z ≤ cPair z (c.fiber (oneMat g)) := by
  have hp:oneMat g ≠ 0 := fun h => hg (by
    rw [oneMat, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const: ∀ S, (SatF.const S).intSubr g z = cPair (L2F.ofLatEl ((SatF.const S).fiber (oneMat g))) z := fun S => by
    rw [SatF.constEqMat2 hg, SatF.constEqS]
  have bot:cPair (L2F.ofLatEl ((SatF.const ⊥).fiber (oneMat g))) z = 0 := by rw [SatF.constEqS, L2F.botEqZero, matEqZero2]
  rw [c.intUpwardsEq (by rw [SatF.constEqMat2 hg, L2F.top3]), matE,
    (oneMulGt hp).mat270 (c := c) (fun _ => rfl)]
  exact c.intTopLe ((const _).trans bot) bot (const _) fun a => (c.step a).matBd3 hg z
/-- 用积控制差 -/
theorem SaturatedFil.subLeDist7 (z z':M.F) :
    (c.intSubr g z-c.intSubr g z')-(c'.intSubr g z-c'.intSubr g z') ≤ dist z z'*c.matStep c' := by
  refine rangeStep10.aLeB12 (u := fun q => c.botBotGt hg z' z q-c'.botBotGt hg z' z q) ?_ (rangeStep10.tendstoGtTop17 _) fun q => ?_
  · simpa only [sub_div] using (c.tendstoGtTop33 hg z' z).sub (c'.tendstoGtTop33 hg z' z)
  have := (matLeDist3 (sub25 z q) (sub25 z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (SaturatedFil.distLeMul61 hg c c' q) dist_nonneg)
  rw [dist40, rangeStep10.mul361] at this
  rw [SaturatedFil.botBotGt, SaturatedFil.botBotGt]
  linarith
/-- 用积控制差 -/
theorem SaturatedFil.subLeDist (z z':M.F):c.intSubr g z-c.intSubr g z' ≤ dist z z' * √(c.limCofinite c) := by
  refine rangeStep10.aLeB12 (c.tendstoGtTop33 hg z' z) (rangeStep10.tendstoGtTop17 _) fun q => ?_
  rw [SaturatedFil.botBotGt, matE, matE (sub25 z' q), ← rangeStep10.mul361, ← dist40, ← c.mul662 hg, mul_comm]
  exact matLeDist _ _ _
omit [Infinite K] in
/-- 由mul_div_assoc推得leConstMul -/
theorem SaturatedFil.leConstMul:IsGeodesicallyConcave (c.intSubr g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.tendstoGtMat2 hg z).const_mul _).add ((c.tendstoGtMat2 hg z').const_mul _))
    (c.tendstoGtMat2 hg _) fun q => ?_
  have := mat147 (c.suppIdeal g hg q) (sub25 z q) (sub25 z' q) t ht
  simp only [← mul_div_assoc, ← add_div, hpStepEq z z' q ht, matE _ (c.suppIdeal g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
/-- 清分母估计差的上界 -/
theorem SaturatedFil.matLeGam (z z':M.F) :
    c.limCofinite c' - √(dist z z'^2+c.limCofinite c-2*(c.intSubr g z'-c.intSubr g z)) * √(c'.limCofinite c') ≤
      c'.intSubr g z'-c'.intSubr g z := by
  refine le_of_tendsto_of_tendsto (((((c.tendstoGtTop33 hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.tendstoGtTop33 hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos:(0:ℝ) < q := by exact_mod_cast hq
  have mvPEqLam := rangeStep10.matBd59 (sub25 z q) (sub25 z' q) (c.suppIdeal g hg q) (c'.suppIdeal g hg q)
  have root:dist (sub25 z q) (sub25 z' q)^2+radius (c.suppIdeal g hg q)^2-2*c.botBotGt hg z z' q =
      q*(dist z z'^2+c.limCofinite c-2*(c.botBotGt hg z z' q/q)) := by
    rw [dist37, c.powEqMul10 hg]
    field_simp
  rw [← SaturatedFil.botBotGt, ← SaturatedFil.botBotGt, root, Real.sqrt_mul pos.le, c'.mul662 hg, rangeStep10.mul361] at mvPEqLam
  rw [le_div_iff₀' pos]
  linarith [SaturatedFil.mulLeMat7 hg c c' q]
omit [Infinite K] in
/-- 用积控制差 -/
theorem SatF.subLeMat (_h:𝔟.HasDeg) (_h':lim3.HasDeg) (z:M.F) :
    𝔟.intSubr g z-lim3.intSubr g z ≤ radius z * √(𝔟.rank+lim3.rank-2*(𝔟.degLeN lim3).rank) := by
  refine rangeStep10.aLeB12 (u := fun q => 𝔟.mat209 g z q-lim3.mat209 g z q) ?_ (rangeStep10.tendstoGtTop17 _) fun q => ?_
  · simpa only [sub_div] using (𝔟.tendstoGtMat3 hg z).sub (lim3.tendstoGtMat3 hg z)
  have opTgt:dist (L2F.ofLatEl (𝔟.suppIdeal g q)) (L2F.ofLatEl (lim3.suppIdeal g q)) ≤ √q * √(𝔟.rank+lim3.rank-2*(𝔟.degLeN lim3).rank) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [intIoi, L2F.pow5, L2F.pow5, L2F.mat29, (constMulGt hg q).val_eq,
      (constMulGt hg q).val_eq]
    linarith [(constMulGt hg q).leInfInfLeLeftLe2 𝔟 lim3]
  have := (matLeDist3 (sub25 z q) (sub25 0 q) _ _).trans (mul_le_mul_of_nonneg_left opTgt dist_nonneg)
  rw [dist40, rangeStep10.mul361] at this
  rw [SatF.mat209, SatF.mat209, radius]
  linarith
/-- 化简证c.matUnder的上下界 -/
theorem limLeMat (c:SaturatedFil M) (z:M.F) (R:ℕ) (hz:IntStep z R) :
    limUnder cofinite (fun s:K => cPair z (c.fiber (s, 1))) ≤ c.matUnder g z R ∧
      c.matUnder g z R ≤ cPair z (c.fiber (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.tendstoGtMat15 z
  have zero:c.intSubr g 0 = 0 := by simp [SaturatedFil.intSubr, SatF.isConstructibleIdeal hg, L2F.valEqZero6]
  rw [← c.natAbsInlBdEq hg hz, (tendstoGtCofin6 (F := fun p => cPair z (c.fiber p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, xIdL] using c.addBd8 hg 0 z hr, c.matBd3 hg z⟩
end PadicPure
end BinFm
end APF
end
end

/- P.M76341 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace AntiSucc
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 以交的值计算配对 -/
theorem matEqRange5 {z:M.F} {R:ℕ} (h:IntStep z R) (S:M.Sub Unit) {n:ℕ} (hn:2*R ≤ n) :
    cPair (L2F.ofLatEl S) z+(n-R)*FMS.rank S = ∑ i ∈ Finset.range n, FMS.rank (M := M) (S ⊓ z.step (R-i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.matEqRange2]
    push_cast
    ring
  | succ n hn ih =>
    have hn':(2*R:ℝ) ≤ n := by exact_mod_cast hn
    have top:z.step (R-n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring
/-- 归纳，把二重和化为有限和 -/
theorem range48 (a:ℕ → ℝ) (n:ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e+1), a j = ∑ j ∈ Finset.range n, (n-j:ℝ)*a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n+1:ℕ)-j:ℝ)*a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
/-- 推出𝔟≤SatF.const⊤ -/
theorem constBd (𝔟:SatF M):𝔟 ≤ SatF.const ⊤ := SatF.iffIffConst.2 fun e => le_top.trans (SatF.constEqTop e).ge
/-- 推出SatF.const⊥≤𝔟 -/
theorem constBd2 (𝔟:SatF M):SatF.const ⊥ ≤ 𝔟 := SatF.iffIffConst.2 fun e => (SatF.constEqBot2 e).le.trans bot_le
/-- 证明几乎处处相等 -/
private theorem volume5 (r:ℝ):(fun a:ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]
/-- 证明c.step a可积 -/
theorem intgGtStep4 (c:SaturatedFil M) (χ:SatF M → ℝ) (h₀:χ (SatF.const ⊥) = 0) {r:ℝ}
    (h₁:χ (SatF.const ⊤) = r):Integrable fun a => χ (c.step a)-if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := intgGtSub c.anti c.fin (fun a ha => (constBd _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha:c.step a ≤ _).antisymm (constBd2 _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ volume5 _))
/-- 由同余性证cPair可积 -/
theorem integrableEqStep {L:Type*} [CRL L] (x y:L2F L) :
    Integrable (fun a => cPair (L2F.ofLatEl (x.step a)) y-if a < 0 then y.mom1 else 0) ∧
      cPair x y = ∫ a, (cPair (L2F.ofLatEl (x.step a)) y-if a < 0 then y.mom1 else 0) :=
  ⟨(x.intgGtStep2 y).congr (EventuallyEq.rfl.sub (volume5 _)),
    (x.integrableEqStep y).trans (integral_congr_ae (EventuallyEq.rfl.sub (volume5 _)))⟩
/-- 把matUnder化为cPair -/
theorem constEqMat {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) {z:M.F} {R:ℕ} (hz:IntStep z R)
    (S:M.Sub Unit):(SatF.const S).matUnder g z R = cPair (L2F.ofLatEl S) z := by
  rw [← SatF.natAbsInlBdEq hg _ hz, SatF.constEqMat2 hg]
/-- 化简求c.limCofinite的值 -/
theorem matEq5 (c c':SaturatedFil M):c.limCofinite c' = c'.limCofinite c := by simp only [SaturatedFil.limCofinite, matE]
/-- 反证得√x≤C -/
theorem sqrtBd8 {x C:ℝ} (hC:0 ≤ C) (h:x ≤ C * √x): √x ≤ C := by
  by_contra! lt
  have pos:0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]
end AntiSucc
end BinFm
end APF
end
end

/- P.M47215 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 取mulDiag为z.step m -/
def mulDiag (z:M.F) (m:ℤ):M.Sub Unit := z.step m
/-- 二元型滤过中mulDiag z反单调 -/
theorem antitone2 (z:M.F):Antitone (mulDiag z) := fun _ _ h => z.anti (Int.cast_le.2 h)
/-- 改写得z.step a=mulDiag z m -/
theorem step25 (z:M.F) {a:ℝ} {m:ℤ} (h:a = m):z.step a = mulDiag z m := by rw [h, mulDiag]
/-- 转换数域得mulDiag z m=⊤ -/
theorem top8 {z:M.F} {R:ℕ} (h:IntStep z R) {m:ℤ} (hm:m ≤ -R):mulDiag z m = ⊤ :=
  top_le_iff.1 (h.2.1.ge.trans (z.anti (by exact_mod_cast hm)))
/-- 转换数域得mulDiag z m=⊥ -/
theorem bot6 {z:M.F} {R:ℕ} (h:IntStep z R) {m:ℤ} (hm:(R:ℤ) < m):mulDiag z m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans h.2.2.le)
variable (c:TSmul M)
/-- 以c.z'为首项构造swap -/
def swap:TSmul M := ⟨c.z', c.z, c.R, (boxMidEqL _ _).trans c.topA, c.isIntIff⟩
/-- 取trLeCard为c.iccIff.choose m -/
def trLeCard (m:ℤ):M.toSMS.saEnd := c.iccIff.choose m
/-- 取degMinpoly为(trLeCard c m).1 -/
def degMinpoly (m:ℤ):M.W →ₗ[K] M.W := (trLeCard c m).1
/-- 按定义证明linFunEq -/
theorem linFunEq (m:ℤ) (w:M.W):(trLeCard c m).1 w = degMinpoly c m w := rfl
/-- 合并嵌套的degMinpoly -/
theorem linFunEq2 (m:ℤ) (w:M.W):degMinpoly c m (degMinpoly c m w) = degMinpoly c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.iccIff.choose_spec.1 m)) w
/-- 由同余性证degMinpoly为零 -/
theorem valEqZero144 {l m:ℤ} (h:l ≠ m) (w:M.W):degMinpoly c l (degMinpoly c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.iccIff.choose_spec.2.1 l m h)) w
/-- 将有限和化为w -/
theorem iccEqW (w:M.W): ∑ m ∈ Finset.Icc (-(c.R:ℤ)) c.R, degMinpoly c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.iccIff.choose_spec.2.2.1) w
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  exact h
/-- 改写证degMinpoly属于analyticAtE -/
private theorem stepMem6 (m:ℤ) (w:M.W):degMinpoly c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).analyticAtE := by
  rw [← c.iccIff.choose_spec.2.2.2.1 m]
  exact iffEndIff.2 ⟨w, wMemSub w, rfl⟩
/-- degMinpoly属于analyticAtE -/
theorem stepMemMem (m:ℤ) (w:M.W):degMinpoly c m w ∈ (mulDiag c.z m).analyticAtE := (stepMem6 c m w).1
/-- 改写证degMinpoly属于analyticAtE -/
theorem stepNegMem (m:ℤ) (w:M.W):degMinpoly c m w ∈ (mulDiag c.z' (-m)).analyticAtE := by
  rw [← step25 _ (Int.cast_neg m).symm]
  exact (stepMem6 c m w).2
/-- 用Sub.sub18控制Sub.sub3 -/
private theorem subBd34 {l m:ℤ} (h:l ≠ m) :
    Sub.sub3 (c.iccIff.choose m) (⊤ : M.Sub Unit) ≤ Sub.sub18 (trLeCard c l) ⊥ := uLeV fun _ hw => by
  obtain ⟨v, -, rfl⟩ := iffEndIff.1 hw
  exact iffIffSub5.2 (subIff11.2 (valEqZero144 c h v))
variable {c} {m:ℤ} {w:M.W}
/-- 改写证属于analyticAtE的判据 -/
theorem iffIccIff:w ∈ (mulDiag c.z m).analyticAtE ↔ ∀ l < m, degMinpoly c l w = 0 := by
  constructor
  · intro hw l hl
    have:mulDiag c.z m ≤ Sub.sub18 (trLeCard c l) ⊥ :=
      (c.iccIff.choose_spec.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => subBd34 c (hl.trans_le hi).ne)
    exact subIff11.1 (iffIffSub5.1 (hALe this hw))
  · intro h
    rw [← iccEqW c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge l m).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact hALe (antitone2 _ hl) (stepMemMem c l w)
/-- 改写证属于analyticAtE的判据 -/
theorem iffStep:w ∈ (mulDiag c.z' (-m)).analyticAtE ↔ ∀ l > m, degMinpoly c l w = 0 := by
  constructor
  · intro hw l hl
    have:mulDiag c.z' (-m) ≤ Sub.sub18 (trLeCard c l) ⊥ :=
      (step25 _ (Int.cast_neg m).symm).symm.trans_le <|
        (c.iccIff.choose_spec.2.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => subBd34 c (hi.trans_lt hl).ne')
    exact subIff11.1 (iffIffSub5.1 (hALe this hw))
  · intro h
    rw [← iccEqW c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge m l).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact hALe (antitone2 _ (neg_le_neg hl)) (stepNegMem c l w)
/-- 逐项得w=w' -/
theorem wE36 {w':M.W} (h: ∀ l, -(c.R:ℤ) ≤ l → l ≤ c.R → degMinpoly c l w = degMinpoly c l w'):w = w' := by
  rw [← iccEqW c w, ← iccEqW c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2
/-- 化简得degMinpoly c m w=0 -/
theorem valEqZero281 (h:(c.R:ℤ) < m) (w:M.W):degMinpoly c m w = 0 := by
  simpa only [bot6 c.int h, subIff11] using stepMemMem c m w
/-- 化简得degMinpoly c m w=0 -/
theorem valEqZero175 (h:m < -(c.R:ℤ)) (w:M.W):degMinpoly c m w = 0 := by
  simpa only [bot6 c.isIntIff (lt_neg_of_lt_neg h), subIff11] using stepNegMem c m w
/-- 改写证整数运算得w=0 -/
theorem valEqZero134 (h:w ∈ (mulDiag c.z (m+1)).analyticAtE) (h':w ∈ (mulDiag c.z' (-m)).analyticAtE):w = 0 :=
  wE36 fun l _ _ => by
    rw [map_zero]
    exact (lt_or_ge m l).elim (iffStep.1 h' l) fun hl => iffIccIff.1 h l (by omega)
/-- w-degMinpoly c m w属于analyticAtE -/
theorem subMemAdd (h:w ∈ (mulDiag c.z m).analyticAtE):w-degMinpoly c m w ∈ (mulDiag c.z (m+1)).analyticAtE :=
  iffIccIff.2 fun l hl => by
    rcases eq_or_ne l m with rfl | hNeA
    · rw [map_sub, linFunEq2, sub_self]
    · rw [map_sub, valEqZero144 c hNeA, iffIccIff.1 h l (by omega), sub_self]
/-- w-degMinpoly c m w属于analyticAtE -/
theorem subMem12 (h:w ∈ (mulDiag c.z' (-m)).analyticAtE):w-degMinpoly c m w ∈ (mulDiag c.z' (-(m-1))).analyticAtE :=
  iffStep.2 fun l hl => by
    rcases eq_or_ne l m with rfl | hNeA
    · rw [map_sub, linFunEq2, sub_self]
    · rw [map_sub, valEqZero144 c hNeA, iffStep.1 h l (by omega), sub_self]
/-- 推出degMinpoly c m w=w -/
theorem wId6 (h:w ∈ (mulDiag c.z m).analyticAtE) (h':w ∈ (mulDiag c.z' (-m)).analyticAtE):degMinpoly c m w = w :=
  (sub_eq_zero.1 (valEqZero134 (subMemAdd h) (Submodule.sub_mem _ h' (stepNegMem c m w)))).symm
/-- 用PairingsAt刻画L2F.PairingsAt -/
theorem swapIff {S:M.Sub Unit}:L2F.PairingsAt (swap c).z (swap c).z' S ↔ L2F.PairingsAt c.z c.z' S := by
  rw [L2F.PairingsAt, L2F.PairingsAt, add_comm]; rfl
/-- 用交与并展开sub27 -/
theorem add96 (c:TSmul M) (S:M.Sub Unit) :
    c.sub27 Unit S = ⨆ m:ℤ, ((S ⊓ mulDiag c.z m) ⊔ mulDiag c.z (m+1)) ⊓ mulDiag c.z' (-m) := by
  have one: ∀ U:M.Sub Unit, (piSp fun _:Unit => U) = U := fun U =>
    Sub.ext fun x => (iffEquiv _ x).trans ⟨fun h => h (), fun h _ => h⟩
  simp only [TSmul.sub27, one, mulDiag, Int.cast_add, Int.cast_one, Int.cast_neg]
/-- 改写证degMinpoly属于analyticAtE -/
theorem addLeSupMem {S:M.Sub Unit} (h:w ∈ S.analyticAtE) (h':w ∈ (mulDiag c.z m).analyticAtE):degMinpoly c m w ∈ (c.sub27 Unit S).analyticAtE := by
  rw [add96]
  refine hALe (le_iSup (fun m => ((S ⊓ mulDiag c.z m) ⊔ mulDiag c.z (m+1)) ⊓ mulDiag c.z' (-m)) m)
    (iffIffAddIff.2 ⟨subIff16.2 ⟨w, iffIffAddIff.2 ⟨h, h'⟩, ?_⟩, stepNegMem c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (subMemAdd h')
end BinFm.IntSub
end APF
end
end

/- P.M33883 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 由piSp构造subA -/
def subA (s:ℤ → M.Sub Unit) (n:ℕ) (N:ℤ):M.Sub (Fin n) := piSp fun i:Fin n => s (N-i)
/-- 用量化式刻画x∈(subA s n N).1 -/
theorem prLePow {s:ℤ → M.Sub Unit} {n:ℕ} {N:ℤ} {x:Fin n → M.W} :
    x ∈ (subA s n N).1 ↔ ∀ i:Fin n, x i ∈ (s (N-i)).analyticAtE := iffEquiv _ x
/-- 推出subA s n N≤subA s' n N' -/
theorem suppMonomialLe {s s':ℤ → M.Sub Unit} {n:ℕ} {N N':ℤ} (h: ∀ i:ℕ, s (N-i) ≤ s' (N'-i)) :
    subA s n N ≤ subA s' n N' := subTopUniqueLe fun i => h i
/-- 比较subA在N+1和N处 -/
theorem addBd64 {s:ℤ → M.Sub Unit} (hs:Antitone s) (n:ℕ) (N:ℤ):subA s n (N+1) ≤ subA s n N :=
  suppMonomialLe fun _ => hs (by omega)
/-- 把mulEqPr z R化为subA -/
theorem mul300 (z:M.F) (R:ℕ):mulEqPr z R = subA (mulDiag z) (2*R) R := by
  simp only [mulEqPr, subA, mulDiag, Int.cast_sub, Int.cast_natCast]
/-- 逐点，把arAct化为Fin.cons -/
theorem arCons {n:ℕ} (x:Fin n → M.W) :
    arAct M.W (polyMat (X^1:K[X]) n (n+1)) x = (Fin.cons 0 x:Fin (n+1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [arEqSum, polyMat]
  · simp [arEqSum, polyMat, coeff_X_pow, Fin.val_inj]
/-- 用外延性求arAct的值 -/
theorem arEqLE {q q':ℕ} (h:q ≤ q') (x:Fin q' → M.W) :
    arAct M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  arAct10 (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x
/-- 用外延性，将arAct值化为x j -/
theorem arAct23 {e:ℕ} (j:Fin e) (x:Fin e → M.W):arAct M.W (coordA K e j) x () = x j :=
  congrFun (arAct10 (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()
variable {g:Matrix (Fin 2) (Fin 2) K} (𝔟:SatF M) (s:ℤ → M.Sub Unit) {n:ℕ} {N:ℤ}
/-- 用交定义freeLePow -/
def freeLePow (g:Matrix (Fin 2) (Fin 2) K) (n:ℕ) (N:ℤ):M.Sub (Fin n) := 𝔟.suppIdeal g n ⊓ subA s n N
/-- 用subA s n N控制freeLePow -/
theorem infLeRightLe:freeLePow 𝔟 s g n N ≤ subA s n N := inf_le_right
variable (hg:g.det ≠ 0)
include hg
/-- 用x刻画Fin.cons -/
theorem addIff23 {x:Fin n → M.W} :
    (Fin.cons 0 x:Fin (n+1) → M.W) ∈ (𝔟.suppIdeal g (n+1)).1 ↔ x ∈ (𝔟.suppIdeal g n).1 := by
  rw [← arCons, ← sysActIff, 𝔟.comapSm12 hg]
/-- 分情形，把freeLePow化为映射 -/
theorem addEqPow7 (h:s (N+1) = ⊥) :
    freeLePow 𝔟 s g (n+1) (N+1) = (freeLePow 𝔟 s g n N).map (polyMat (X^1) n (n+1)) := by
  have idx: ∀ i:Fin n, N+1-(i.succ:ℕ) = N-i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀:y 0 = 0 := by simpa [h, subIff11] using prLePow.1 hy.2 0
    have e:(Fin.cons 0 (Fin.tail y):Fin (n+1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(addIff23 𝔟 hg).1 (e.symm ▸ hy.1), prLePow.2 fun i => ?_⟩, (arCons _).trans e⟩
    rw [← idx]
    exact prLePow.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [arCons]
    refine ⟨(addIff23 𝔟 hg).2 hx.1, prLePow.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact prLePow.1 hx.2 i
/-- 把映射化为freeLePow -/
theorem trunc10 (h:s (N-n) = ⊤) :
    (freeLePow 𝔟 s g (n+1) N).map (trunc K n (n+1)) = freeLePow 𝔟 s g n N := by
  have e:subA s (n+1) N = (subA s n N).comap (trunc K n (n+1)) := Sub.ext fun x => by
    rw [sysActIff, arEqLE n.le_succ, prLePow, prLePow, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, wMemSub, and_true]
    rfl
  rw [freeLePow, e, comapSm2, 𝔟.truncE hg n.le_succ, freeLePow]
/-- 核对freeLePow对秩的影响 -/
theorem add572 (h:s (N+1) = ⊥):FMS.rank (freeLePow 𝔟 s g (n+1) (N+1)) = FMS.rank (freeLePow 𝔟 s g n N) := by
  rw [addEqPow7 𝔟 s hg h, FMS.rankMapKer (polyMat (X^1) n (n+1)) (freeLePow 𝔟 s g n N),
    smsSub5 (by simp) n 1 (by simp), inf_bot_eq, FMS.rank_bot, add_zero]
/-- 线性组合，将FMS.rank化为和 -/
theorem add617 (h:s (N-n) = ⊤):FMS.rank (freeLePow 𝔟 s g (n+1) N) = FMS.rank (freeLePow 𝔟 s g n N)+𝔟.rank := by
  have ker:Sub.comap (trunc K n (n+1)) (⊥ : M.Sub (Fin n)) ≤ subA s (n+1) N := fun x hx => by
    rw [sysActIff, arEqLE n.le_succ, subIff3] at hx
    refine prLePow.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, wMemSub]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := FMS.rankMapKer (trunc K n (n+1)) (freeLePow 𝔟 s g (n+1) N)
  have h₂ := FMS.rankMapKer (trunc K n (n+1)) (𝔟.suppIdeal g (n+1))
  rw [trunc10 𝔟 s hg h, freeLePow, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.truncE hg n.le_succ, 𝔟.mul17 hg, 𝔟.mul17 hg] at h₂
  push_cast at h₂
  rw [freeLePow]
  linarith
/-- 把差化为秩 -/
theorem add153 (h₀:s (N+1) = ⊥) (h₁:s (N-n) = ⊤) :
    FMS.rank (freeLePow 𝔟 s g (n+1) N)-FMS.rank (freeLePow 𝔟 s g (n+1) (N+1)) = 𝔟.rank := by
  rw [add572 𝔟 s hg h₀, add617 𝔟 s hg h₁, add_sub_cancel_left]
end BinFm.IntSub
end APF
end
end

/- P.M83498 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 取mat112为1 -/
def mat112 (K:Type) [Field K] (n:ℕ):Matrix Unit (Fin n) K := fun _ _ => 1
/-- 将arAct展开为求和 -/
theorem arEqSum3 {n:ℕ} (x:Fin n → M.W):arAct M.W (mat112 K n) x () = ∑ i, x i := by
  simp only [arEqSum, mat112, one_smul]
variable (c:TSmul M) (n:ℕ) (N:ℤ)
/-- 由subA构造wittVec3 -/
def wittVec3:M.Sub (Fin n) := subA (fun m => mulDiag c.z m ⊓ mulDiag c.z' (-m)) n N
/-- 用映射定义lead -/
def lead (S:M.Sub (Fin n)):M.Sub Unit := ((S ⊔ subA (mulDiag c.z) n (N+1)) ⊓ wittVec3 c n N).map (mat112 K n)
/-- 用有限和定义suppMonomial16 -/
def suppMonomial16 (x:Fin n → M.W):M.W := ∑ i:Fin n, degMinpoly c (N-i) (x i)
variable {c n N}
/-- 比较degMinpoly第3个输入 -/
theorem subE63 (x:Fin n → M.W) (i:Fin n):degMinpoly c (N-i) (suppMonomial16 c n N x) = degMinpoly c (N-i) (x i) := by
  rw [suppMonomial16, map_sum, Finset.sum_eq_single i (fun k _ hk => valEqZero144 c (by omega) _) (by simp), linFunEq2]
/-- 比较lead在S和S'处 -/
theorem leadBd {S S':M.Sub (Fin n)} (h:S ≤ S'):lead c n N S ≤ lead c n N S' :=
  monoE _ (inf_le_inf_right _ (sup_le_sup_right h _))
/-- 化简证属于subA的判据 -/
private theorem addIff40 {x:Fin n → M.W} :
    x ∈ (subA (mulDiag c.z) n (N+1)).1 ↔ ∀ i:Fin n, x i ∈ (mulDiag c.z (N-i+1)).analyticAtE := by
  simp only [prLePow, add_sub_right_comm]
/-- 推出degMinpoly c (N-i) (d i)=d i -/
private theorem sub145 {d:Fin n → M.W} (hd:d ∈ (wittVec3 c n N).1) (i:Fin n) :
    degMinpoly c (N-i) (d i) = d i := wId6 (prLePow.1 hd i).1 (prLePow.1 hd i).2
/-- 函数属于(wittVec3 c n N).1 -/
private theorem subVec (x:Fin n → M.W):(fun i:Fin n => degMinpoly c (N-i) (x i)) ∈ (wittVec3 c n N).1 :=
  prLePow.2 fun _ => iffIffAddIff.2 ⟨stepMemMem c _ _, stepNegMem c _ _⟩
variable {S:M.Sub (Fin n)} (hS:S ≤ subA (mulDiag c.z) n N)
include hS
/-- 逐项证属于analyticAtE的判据 -/
theorem leadIff {w:M.W}:w ∈ (lead c n N S).analyticAtE ↔ ∃ x ∈ S.1, suppMonomial16 c n N x = w := by
  simp only [lead, arActIff3, arEqSum3]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := addIff3.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← sub145 hd' i, Pi.add_apply, map_add, iffIccIff.1 (addIff40.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨addIff3.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, subVec x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (addIff40.2 fun i => subMemAdd (prLePow.1 (hS hx) i))
/-- 逐项，将FMS.rank化为差 -/
theorem leadEqSub:FMS.rank (lead c n N S) = FMS.rank S-FMS.rank (M := M) (S ⊓ subA (mulDiag c.z) n (N+1)) := by
  set P := subA (mulDiag c.z) n (N+1)
  have ker:(S ⊔ P) ⊓ wittVec3 c n N ⊓ Sub.comap (mat112 K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀:suppMonomial16 c n N d = 0 := by
      have := congrFun (subIff3.1 (sysActIff.1 hd.2)) ()
      rw [arEqSum3] at this
      exact (Finset.sum_congr rfl fun i _ => sub145 hd.1.2 i).trans this
    refine subIff3.2 (funext fun i => ?_)
    rw [← sub145 hd.1.2 i, ← subE63, h₀, map_zero, Pi.zero_apply]
  have disjointSpan:(S ⊔ P) ⊓ wittVec3 c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    subIff3.2 (funext fun i => valEqZero134 (addIff40.1 hd.2 i) (prLePow.1 hd.1.2 i).2)
  have span:(S ⊔ P) ⊓ wittVec3 c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht:(x-fun i:Fin n => degMinpoly c (N-i) (x i)) ∈ P.1 :=
      addIff40.2 fun i => subMemAdd (prLePow.1 (hS hx) i)
    refine addIff3.2 ⟨_, ⟨addIff3.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, subVec x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := FMS.rankMapKer (mat112 K n) ((S ⊔ P) ⊓ wittVec3 c n N)
  have h₂ := FMS.rankinf ((S ⊔ P) ⊓ wittVec3 c n N) P
  have h₃ := FMS.rankinf S P
  rw [ker, FMS.rank_bot] at h₁
  rw [disjointSpan, span, FMS.rank_bot] at h₂
  rw [lead]
  linarith
omit hS
variable {g:Matrix (Fin 2) (Fin 2) K} (𝔟:SatF M)
/-- 由lead构造detLogIff -/
def detLogIff (g:Matrix (Fin 2) (Fin 2) K) (c:TSmul M):M.Sub Unit :=
  lead c (2*c.R+1) c.R (freeLePow 𝔟 (mulDiag c.z) g (2*c.R+1) c.R)
variable (hg:g.det ≠ 0)
include hg
/-- 将rank值化为𝔟.rank -/
theorem addBotEq (c:TSmul M):FMS.rank (detLogIff 𝔟 g c) = 𝔟.rank := by
  rw [detLogIff, leadEqSub (infLeRightLe _ _), ← add153 𝔟 (mulDiag c.z) hg (N := c.R) (n := 2*c.R)
    (bot6 c.int (by omega)) (top8 c.int (by omega)), freeLePow, inf_assoc,
    inf_eq_right.2 (addBd64 (antitone2 _) _ _), freeLePow]
/-- 用外延性核对lead的等式 -/
private theorem lead7 (h:(c.R:ℤ) ≤ N) :
    lead c (n+1) (N+1) (freeLePow 𝔟 (mulDiag c.z) g (n+1) (N+1)) = lead c n N (freeLePow 𝔟 (mulDiag c.z) g n N) := by
  have cons: ∀ x:Fin n → M.W, suppMonomial16 c (n+1) (N+1) (Fin.cons 0 x) = suppMonomial16 c n N x := fun x => by
    simp [suppMonomial16, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [iffIffSub3, iffIffSub3, leadIff (infLeRightLe _ _), leadIff (infLeRightLe _ _),
    addEqPow7 𝔟 _ hg (bot6 c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, arCons, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, arCons, cons]⟩
/-- 用外延性核对lead的等式 -/
private theorem lead8 (h:N-n < -c.R) :
    lead c (n+1) N (freeLePow 𝔟 (mulDiag c.z) g (n+1) N) = lead c n N (freeLePow 𝔟 (mulDiag c.z) g n N) := by
  have init: ∀ x:Fin (n+1) → M.W, suppMonomial16 c (n+1) N x = suppMonomial16 c n N (arAct M.W (trunc K n (n+1)) x) :=
    fun x => by
      rw [arEqLE n.le_succ, suppMonomial16, Fin.sum_univ_castSucc, Fin.val_last, valEqZero175 h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [iffIffSub3, iffIffSub3, leadIff (infLeRightLe _ _), leadIff (infLeRightLe _ _),
    ← trunc10 𝔟 _ hg (top8 c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩
/-- 归纳，把lead化为detLogIff -/
theorem lead2 (h₀:(c.R:ℤ) ≤ N) (h₁:N+c.R < n):lead c n N (freeLePow 𝔟 (mulDiag c.z) g n N) = detLogIff 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩: ∃ b, n = 2*c.R+1+a+b := ⟨n-(2*c.R+1+a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, lead8 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [detLogIff, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← lead7 𝔟 hg (N := c.R+a) (by omega), Nat.cast_succ, add_assoc (c.R:ℤ)]
      rfl
end BinFm.IntSub
end APF
end
end

/- P.M20613 -/
section
open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace DetSucc
open SMS.Sub FMS ComapEqTrunc
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 逐点证polyMat保持加法 -/
theorem add326 (p q:K[X]) (e e':ℕ):polyMat (p+q) e e' = polyMat p e e'+polyMat q e e' := by
  ext i j
  simp [polyMat, add_mul]
/-- 用外延性，将polyMat化为数乘 -/
theorem mul392 (c:K) (p:K[X]) (e e':ℕ):polyMat (C c*p) e e' = c • polyMat p e e' := by
  ext i j
  simp [polyMat, mul_assoc]
/-- 用外延性，将ValNat.val化为积 -/
theorem pow389 (p:K × K) {d j:ℕ} (h:j ≤ d):ValNat.val p d (X^j) = p.1^j*p.2^(d-j) := by
  rw [ValNat.range11, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]
/-- 用外延性，把积化为数乘 -/
theorem mulEqEval2 (p:K × K) {q:K[X]} {m e e':ℕ} (hq:q.natDegree ≤ m) (he:e' = e+m) :
    monomialRow p e'*polyMat q e e' = ValNat.val p m q • monomialRow p e := by
  ext u j
  obtain ⟨d, rfl⟩: ∃ d, e = d+1 := ⟨e-1, by have := j.2; omega⟩
  obtain rfl:e' = m+d+1 := by omega
  have hj:(j:ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := ValNat.algMap2 p hq ((natDegree_X_pow_le (j:ℕ)).trans hj)
  rw [ValNat.range11, pow389 p hj] at h
  exact h
/-- 选取j满足不等条件 -/
theorem powNeZero6 {p:K × K} (hp:p ≠ 0) (m:ℕ): ∃ j ≤ m, ValNat.val p m (X^j) ≠ 0 := by
  by_cases h:p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [pow389 p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [pow389 p le_rfl, h]⟩
set_option maxHeartbeats 800000 in
/-- 选取u控制u.natDegree -/
theorem isHomEqAdd {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) {n:ℕ} {p:K[X]}
    (hp:p.natDegree ≤ n+1) :
    ∃ (u:K[X]) (c:K), u.natDegree ≤ n ∧ p = rowPoly g 0*u+C c*rowPoly g 1^(n+1) := by
  obtain ⟨y, hy⟩ := ValNat.xEqMat hg (ValNat.prodGt (n+2) p)
  rw [ValNat.matEqProdGt2] at hy
  have deg:p.degree < (n+2:ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (ValNat.matLtE2 g fun j:Fin (n+1) => y j.succ)), ?_⟩
  rw [ValNat.fId4 deg (ValNat.matLtE2 g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n+2-1-(j+1) = n+1-1-j by omega]
    ring
  · simp
/-- 计算comap在底元处的值 -/
theorem comapEqSub4 {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (q m:ℕ) :
    comap (mat66 g q (m+q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMat (rowPoly g 0^q) m (m+q)) := by
  refine comapEqTop2 ?_ fun x hx => ?_
  · ext i j
    exact congrFun (ValNat.matEqZero62 hg q (ValNat.degLtE3 j)) i
  · obtain ⟨f, hf, rfl⟩ := ValNat.degEqProdGt x
    obtain ⟨u, hu, rfl⟩ := ValNat.analyticNeAt hg hf hx
    exact ⟨_, ValNat.matEqProdGt _ hu _⟩
section CMProps
variable {𝒰:Set (M.Sub Unit)} {ι J:Type} [Fintype ι] [Fintype J] {A:J → M.Sub ι}
/-- 验证j满足SMS.GeneratedBy -/
theorem smsSub (h: ∀ j, SMS.GeneratedBy 𝒰 ι (A j)):SMS.GeneratedBy 𝒰 ι (⨅ j, A j:M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ SMS.GeneratedBy.infGtPow _ fun j _ => h j
/-- 验证j满足SMS.GeneratedBy -/
theorem smsSub12 (h: ∀ j, SMS.GeneratedBy 𝒰 ι (A j)):SMS.GeneratedBy 𝒰 ι (⨆ j, A j:M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ SMS.GeneratedBy.srSup _ fun j _ => h j
end CMProps
variable {e e' e'':ℕ}
/-- 用上确界定义isUnitGtElim -/
def isUnitGtElim (A:M.Sub (Fin e)) (e':ℕ):M.Sub (Fin e') :=
  ⨆ i:Fin (e'-e+1), A.map (polyMat (X^(i:ℕ)) e e')
variable {A:M.Sub (Fin e)}
/-- 整数运算得isUnitGtElim A e'≤B -/
theorem atomBd (he:e ≤ e') {B:M.Sub (Fin e')}
    (h: ∀ i, i+e ≤ e' → A.map (polyMat (X^i) e e') ≤ B):isUnitGtElim A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)
/-- 用isUnitGtElim控制映射 -/
theorem sumRangeLe {p:K[X]} (hp:p.natDegree+e ≤ e'):A.map (polyMat p e e') ≤ isUnitGtElim A e' := by
  have sum:polyMat p e e' = ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • polyMat (X^i) e e' := by
    ext i j
    conv_lhs => rw [polyMat, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, polyMat, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine sumLeB2 _ _ fun i hi => (matLeS _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl
/-- 双向比较得isUnitGtElim A e=A -/
theorem aE22 (A:M.Sub (Fin e)):isUnitGtElim A e = A := by
  refine le_antisymm (atomBd le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, one11, SMS.Sub.matEqS]
  · simpa [one11] using sumRangeLe (A := A) (p := 1) (e' := e) (by simp)
/-- 化简证isUnitGtElim为底元 -/
theorem subEqBot17 (e e':ℕ):isUnitGtElim (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [isUnitGtElim]
/-- 比较isUnitGtElim在A和B处 -/
theorem iSupMonoLe {A B:M.Sub (Fin e)} (h:A ≤ B) (e':ℕ):isUnitGtElim A e' ≤ isUnitGtElim B e' :=
  iSup_mono fun _ => monoE _ h
/-- 改写得isUnitGtElim (a e) e'≤a e' -/
theorem atomPowLe {a:GradedFam M} (ha:a.FamIsSaturated) (he:e ≤ e'):isUnitGtElim (a e) e' ≤ a e' :=
  atomBd he fun i hi => eqZeroOrPosSubsingletonLe ha fun j hj => by rw [natDegree_X_pow]; omega
/-- 用isUnitGtElim控制映射 -/
theorem eBd3 (he:e ≤ e') {q:K[X]} (hq:q.natDegree+e' ≤ e'') :
    (isUnitGtElim A e').map (polyMat q e' e'') ≤ isUnitGtElim A e'' := by
  refine comapSmIff.2 (atomBd he fun i hi => comapSmIff.1 ?_)
  rw [hIdL, eId2 q (by simpa using hi)]
  exact sumRangeLe (by have := natBd11 q i; omega)
/-- 比较isUnitGtElim第1参数的影响 -/
theorem eBd4 (he:e ≤ e') (heAux:e' ≤ e''):isUnitGtElim A e'' ≤ isUnitGtElim (isUnitGtElim A e') e'' := by
  refine atomBd (he.trans heAux) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩: ∃ a b, i = b+a ∧ a+e ≤ e' ∧ b+e' ≤ e'' :=
    ⟨min i (e'-e), i-min i (e'-e), by omega, by omega, by omega⟩
  rw [pow_add, ← eId2 _ (e' := e') (by simpa using ha), ← hIdL]
  exact (monoE _ (sumRangeLe (by simpa using ha))).trans (sumRangeLe (by simpa using hb))
/-- 将映射写作A.map值 -/
theorem exEqLeLeAntisymmEq {p:K × K} (hp:p ≠ 0) (he:e ≤ e'):(isUnitGtElim A e').map (monomialRow p e') = A.map (monomialRow p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine comapSmIff.2 (atomBd he fun i hi => comapSmIff.1 ?_)
    rw [hIdL, mulEqEval2 p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact matLeS _ _ _
  · obtain ⟨j, hj, val⟩ := powNeZero6 hp m
    rw [← smulSmulEq val.isUnit, ← mulEqEval2 p (by simpa using hj) rfl, ← hIdL]
    exact monoE _ (sumRangeLe (by rw [natDegree_X_pow]; omega))
section Pair
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
include hg
/-- 用并控制isUnitGtElim -/
theorem addLePow97 (j:ℕ):isUnitGtElim A (e+j+1) ≤
    (isUnitGtElim A (e+j)).map (linMat (g 0 0) (g 0 1) (e+j)) ⊔ A.map (polyMat (rowPoly g 1^(j+1)) e (e+j+1)) := by
  refine atomBd (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := isHomEqAdd hg (p := X^i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, add326, mul392]
  refine (addBd21 _ _ _).trans (sup_le_sup ?_ (matLeS _ _ _))
  rw [← eId2 _ (e' := e+j) (by omega), ← hIdL, mat30]
  exact monoE _ (sumRangeLe (by omega))
/-- 用映射控制逆像 -/
theorem comapLeSub (n:ℕ) :
    comap (polyMat (rowPoly g 1^n) (e+1) (e+n+1)) ((⊤ : M.Sub _).map (linMat (g 0 0) (g 0 1) (e+n))) ≤
      (⊤ : M.Sub _).map (linMat (g 0 0) (g 0 1) e) := by
  have hp:oneMat g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker: ∀ d, (⊤ : M.Sub _).map (linMat (g 0 0) (g 0 1) d) = comap (monomialRow (oneMat g) (d+1)) ⊥ := fun d => by
    rw [smsSub2 hp, oneMat, neg_neg]
  have val:ValNat.val (oneMat g) n (rowPoly g 1^n) ≠ 0 := by
    rw [ValNat.matMatEqPow]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [oneMat] at h
    linear_combination h
  rw [ker, ker, comapEqV, mulEqEval2 _ (ValNat.natLeN g 1 n) (by omega),
    comapSm6 val.isUnit]
/-- 用映射控制交 -/
theorem addBd175 {a:GradedFam M} (ha:a.FamIsSaturated) (sat:FamTrunc a (rowPoly g 1) 1) (e j:ℕ) :
    isUnitGtElim (a e) (e+j+1) ⊓ (a (e+j)).map (linMat (g 0 0) (g 0 1) (e+j)) ≤
      (isUnitGtElim (a e) (e+j)).map (linMat (g 0 0) (g 0 1) (e+j)) := by
  have hl:(g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := monoE (linMat (g 0 0) (g 0 1) (e+j)) (atomPowLe ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (addLePow97 hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [sId2 (a 0) ⊥, SMS.Sub.subEqBot2, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := ValNat.natLeN g 1
  have eReal5 := ValNat.natLeOne2 g 0
  have logA16 := ValNat.natLeOne2 g 1
  obtain ⟨f₂, -, rfl⟩:f ∈ ((⊤ : M.Sub _).map (linMat (g 0 0) (g 0 1) d)).1 := by
    have := comapLeSub (M := M) hg (e := d) (j+1)
    rw [show d+(j+1) = d+1+j by omega] at this
    exact this (sysActIff.2 ⟨f₁, xMemSub _, e₁⟩)
  have comm:polyMat (rowPoly g 1^(j+1)) (d+1) (d+1+j+1)*linMat (g 0 0) (g 0 1) d =
      linMat (g 0 0) (g 0 1) (d+1+j)*polyMat (rowPoly g 1^(j+1)) d (d+1+j) := by
    rw [mat30, mat30, eId2 _ (by have := natLeOne (g 0 0) (g 0 1); omega),
      eId2 _ (by have := deg (j+1); omega), mul_comm]
  rw [arAct4, comm, ← arAct4] at e₁ ⊢
  have e₂:f₁ = arAct M.W (polyMat (rowPoly g 1^(j+1)) d (d+1+j)) f₂ :=
    sub_eq_zero.1 (subIff3.1 ((ValSucc.comapEqBot3 hl _).le (sysActIff.2 (subIff3.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂:f₂ ∈ (a d).1 := ((sat.pow (j+1)).comap_eq d _ (by omega)).le (sysActIff.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← eId2 _ (e' := d+1) (by omega), ← arAct4]
  exact sumRangeLe (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair
end DetSucc
end BinFm
end APF
end
end

/- P.M93096 -/
section
open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace DetSucc
open SMS.Sub FMS ComapEqTrunc
variable {K:Type} [Field K] {M:FMS.{0} K}
variable {U:ℕ → M.Sub Unit}
/-- 由piSp构造maxIdealMem -/
def maxIdealMem (U:ℕ → M.Sub Unit):GradedFam M := fun e => piSp fun j:Fin e => U j
/-- 用maxIdealMem控制映射 -/
theorem sumActLe (hU:Monotone U) {e e':ℕ} {T:Matrix (Fin e') (Fin e) K}
    (hT: ∀ (i:Fin e') (j:Fin e), (i:ℕ) < j → T i j = 0):(maxIdealMem U e).map T ≤ maxIdealMem U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquiv _ _).2 fun i => ?_
  have sum:(fun _:Unit => arAct M.W T x i) = ∑ j, T i j • fun _:Unit => x j := by
    funext u
    simp [arEqSum]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i:ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((iffEquiv _ x).1 hx j))
/-- 用maxIdealMem控制映射 -/
theorem truncBd (hU:Monotone U) (q e:ℕ):(maxIdealMem U e).map (trunc K q e) ≤ maxIdealMem U q :=
  sumActLe hU fun _ _ h => ite_eq_right h.ne
/-- 推出(maxIdealMem U).FamIsSaturated -/
theorem mat623 (hU:Monotone U):(maxIdealMem U).FamIsSaturated := fun α β e =>
  sumActLe hU fun i j h => by simp [linMat, h.ne, show (i:ℕ) ≠ j+1 by omega]
/-- 把逆像化为maxIdealMem -/
theorem comapSm78 (hU:Monotone U) (α:K) {β:K} (hβ:β ≠ 0) (e:ℕ) :
    (maxIdealMem U (e+1)).comap (linMat α β e) = maxIdealMem U e := by
  refine le_antisymm ?_ (comapSmIff.1 (mat623 hU α β e))
  refine (monotoneSetoid _ (comapSmIff.1 (truncBd hU e (e+1)))).trans_eq ?_
  have entry: ∀ i j:Fin e, (trunc K e (e+1)*linMat α β e) i j =
      (if (i:ℕ) = j+1 then α else 0)+if (i:ℕ) = j then β else 0 := fun i j => by
    simp [suppEqSucc, trunc]
  rw [comapEqV]
  refine comapSm27 (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h':(i:ℕ) < j := h
  simp [entry, h'.ne, show (i:ℕ) ≠ j+1 by omega]
/-- 把maxIdealMem化为逆像 -/
theorem comapSm74 (hU:Monotone U) {q:ℕ} (hq:U q = ⊤) (e:ℕ) :
    maxIdealMem U e = (maxIdealMem U q).comap (trunc K q e) := by
  refine le_antisymm (comapSmIff.1 (truncBd hU q e)) fun x hx => (iffEquiv _ x).2 fun j => ?_
  rcases lt_or_ge (j:ℕ) q with h | h
  · have coeff:arAct M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [arEqSum, trunc, Fin.val_inj]
    simpa only [coeff] using (iffEquiv _ _).1 (sysActIff.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (xMemSub _))
variable {g:Matrix (Fin 2) (Fin 2) K}
/-- 用映射定义exMvIdeal -/
def exMvIdeal (g:Matrix (Fin 2) (Fin 2) K) (U:ℕ → M.Sub Unit):GradedFam M := fun e => (maxIdealMem U e).map (symMat g e)
/-- 把exMvIdeal化为逆像 -/
theorem comapSm28 (hg:g.det ≠ 0) (hU:Monotone U) {q:ℕ} (hq:U q = ⊤) (e:ℕ) :
    exMvIdeal g U e = (maxIdealMem U q).comap (mat66 g q e) := by
  have unit := (matNeZero2 hg e).isUnit
  rw [exMvIdeal, comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    comapSm74 hU hq e, comapEqV, mat66]
/-- 由det_fin_two推得mat458 -/
theorem mat458 (hg:g.det ≠ 0) (α β:K) (e:ℕ):linMat α β e*symMat g e = symMat g (e+1) *
    linMat ((α*g 1 1-β*g 1 0)/g.det) ((g 0 0*β-g 0 1*α)/g.det) e := by
  rw [ValSucc.add104]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring
/-- 推出(exMvIdeal g U).FamIsSaturated -/
theorem hMatE (hg:g.det ≠ 0) (hU:Monotone U):(exMvIdeal g U).FamIsSaturated := fun α β e => by
  rw [exMvIdeal, exMvIdeal, hIdL, mat458 hg, ← hIdL]
  exact monoE _ (mat623 hU _ _ e)
/-- 把逆像化为exMvIdeal -/
theorem comapSm23 (hg:g.det ≠ 0) (hU:Monotone U) {α β:K} (h:g 0 0*β-g 0 1*α ≠ 0) (e:ℕ) :
    (exMvIdeal g U (e+1)).comap (linMat α β e) = exMvIdeal g U e := by
  rw [← comapEqA2 (matNeZero2 hg e) (comap _ _), comapEqV, mat458 hg, ← comapEqV, exMvIdeal,
    comapEqA (matNeZero2 hg _), comapSm78 hU _ (div_ne_zero h hg), exMvIdeal]
end DetSucc
end BinFm
end APF
end
end

/- P.M57330 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] (Λ:Frobenius K) {M:FMS.{0} K}
/-- 给出子模系条件 -/
def SatF.at (𝔟:SatF M) (Λ:Frobenius K) (f:ℕ):OnePoint K → M.Sub Unit := fun s => 𝔟.fiber (homCoords (Λ.down f s))
/-- 验证子模系的𝔟.HasDeg -/
def SuccH (x:OnePoint K → M.Sub Unit) (f:ℕ) (𝔟:SatF M) (ε:ℝ):Prop :=
  𝔟.HasDeg ∧ ∀ s, RLat.rkDist (x s) (𝔟.at Λ f s) ≤ ε
/-- 要求在子模系中要求存在f -/
def SMonOnePt (x:OnePoint K → M.Sub Unit):Prop := ∀ ε > 0, ∃ f 𝔟, SuccH Λ x f 𝔟 ε
/-- 取满足SMonOnePt Λ x的子型 -/
def monEnd2 (Λ:Frobenius K) (M:FMS.{0} K):Type := {x:OnePoint K → M.Sub Unit // SMonOnePt Λ x}
section
namespace monEnd2
end monEnd2
open APF.BinFm.monEnd2
variable {Λ}
namespace monEnd2
/-- 赋予monEnd2 Λ M偏序 -/
instance:PartialOrder (monEnd2 Λ M) := Subtype.partialOrder _
end monEnd2
/-- 逐点得x=y -/
theorem monEnd2.ext {x y:monEnd2 Λ M} (h: ∀ s, x.1 s = y.1 s):x = y := Subtype.ext (funext h)
/-- 化简得SMonOnePt Λ (𝔟.at Λ f) -/
theorem monEnd2.genEnd {𝔟:SatF M} (h:𝔟.HasDeg) (f:ℕ):SMonOnePt Λ (𝔟.at Λ f) := fun ε hε =>
  ⟨f, 𝔟, h, fun s => by simp [RLat.rkDist, hε.le]⟩
/-- 组合monEnd2数据得到gen -/
def monEnd2.gen (Λ:Frobenius K) (f:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg):monEnd2 Λ M := ⟨_, genEnd h f⟩
/-- 用秩定义rkLeMinpoly -/
def monEnd2.rkLeMinpoly (x:monEnd2 Λ M):ℝ := FMS.rank (x.1 OnePoint.infty)
/-- 用上确界定义rHEqSupp -/
def monEnd2.rHEqSupp (x:monEnd2 Λ M):ℝ≥0∞ :=
  ⨆ (ε:ℝ) (_:0 < ε), ⨅ (f:ℕ) (𝔟:SatF M) (_:SuccH Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degree/Λ.Q f)
/-- 用商定义sMonMonomial -/
def SatF.sMonMonomial (𝔟:SatF M) (Λ:Frobenius K) (f:ℕ) (s:OnePoint K) (z:M.F):ℝ :=
  𝔟.intSubr (toZeroMat (Λ.down f s)) (Λ.Q f • z)/Λ.Q f
end
end BinFm
end APF
end
end

/- P.M01681 -/
section
noncomputable section
namespace APF.KerEqFin
/-- 选取I满足Disjoint -/
theorem disjointEqMove (I:Finset MAI): ∃ (I':Finset MAI) (g:renamingGroup MAI), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (coordPart I).move g.1 = coordPart I' ∧ (outsidePartL I).move g.1 = outsidePartL I' := by
  obtain ⟨σ, size, -, indepFunGt, fix⟩ := nId4 I ∅
  obtain ⟨g, hg, -, move⟩ := renamingEqBd σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, indepFunGt.symm.mono_left Finset.subset_union_right, hg, move I⟩
variable {N:Type} [CoordAlph N] [DecidableEq N] {I:Finset N}
/-- 换指标核对degMinpoly的等式 -/
private theorem filterE3 {g:Equiv.Perm (SampSpace N)} (hg:Renaming g I) (p:SampSpace N → Prop) :
    ContDifferentiable.degMinpoly (fun a => p (g (extendZero I a))) = ContDifferentiable.degMinpoly fun a => p (extendZero I a) := by
  classical
  let e:((n:I) → Fin (CoordAlph.size (n:N))) → (n:I) → Fin (CoordAlph.size (n:N)) :=
    fun a n => g (extendZero I a) n
  have comm: ∀ a, extendZero I (e a) = g (extendZero I a) := fun a => funext fun n => by
    by_cases hn:n ∈ I
    · simp [extendZero, hn, e]
    · rw [ElimH.iffElim.1 (hg.1 _) n hn]
      simp [extendZero, hn]
  have inj:Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [extendZero] using this
  unfold ContDifferentiable.degMinpoly
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]
/-- 化简证核对degMinpoly与积相等 -/
private theorem mul634 {α β:Type} (f:SampSpace N → α) (f':SampSpace N → β)
    (h:partEnt I (Setoid.ker f ⊓ Setoid.ker f') = partEnt I (Setoid.ker f)+partEnt I (Setoid.ker f')) (a:α) (b:β) :
    ContDifferentiable.degMinpoly (fun c => (f (extendZero I c), f' (extendZero I c)) = (a, b)) =
      ContDifferentiable.degMinpoly (fun c => f (extendZero I c) = a)*ContDifferentiable.degMinpoly fun c => f' (extendZero I c) = b := by
  have ker: ∀ {γ:Type} (k:SampSpace N → γ), partEnt I (Setoid.ker k) = ContDifferentiable.H fun c => k (extendZero I c) := fun k =>
    (szGtQuotient I _).trans (ContDifferentiable.leUnfoldEq fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair:Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using ContDifferentiable.mul311 h a b
/-- 选取k满足Renaming -/
theorem renamingEqMove {Y Y':SampPart N} (hY:Y.IsSuppOn I) (hY':Y'.IsSuppOn I) {g:Equiv.Perm (SampSpace N)}
    (hg:Renaming g I) (h:partEnt I (Y ⊓ Y') = partEnt I Y+partEnt I Y')
    (h':partEnt I (Y ⊓ Y'.move g) = partEnt I Y+partEnt I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker:Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.move11 hY').1
  obtain ⟨k, hk, e⟩ := algNumsEqConj I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := mul634 (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only [Setoid.ker_mk_eq] using h) a b
      have ackMembershipLeCard := mul634 (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show ContDifferentiable.degMinpoly (fun c => Quotient.mk Y' (g.symm (extendZero I c)) = b) = _ from
        filterE3 hg.fderivE fun ω => Quotient.mk Y' ω = b, ← law, ContDifferentiable.degMinpoly, ContDifferentiable.degMinpoly,
        div_left_inj₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at ackMembershipLeCard
      unfold univFilter27
      convert ackMembershipLeCard.symm
  have back: ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [ElimH.elimInrIff, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [ElimH.elimInrIff, ElimH.elimInrIff, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]
/-- 选取k满足Disjoint -/
theorem disjointEqMove2 {I:Finset MAI} {Y Y':SampPart MAI} (hY:Y.IsSuppOn I) (hY':Y'.IsSuppOn I)
    (h:partEnt I (Y ⊓ Y') = partEnt I Y+partEnt I Y') :
    ∃ (k:renamingGroup MAI) (I':Finset MAI), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).IsSuppOn I' := by
  obtain ⟨I', g, hd, hg, hSetoid_3, -⟩ := disjointEqMove I
  have left:I ⊆ I ∪ I' := Finset.subset_union_left
  have on:(Y'.move g.1).IsSuppOn I' := hSetoid_3.ge.trans ((SampPart.moveIff _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := renamingEqMove ((ElimH.valBdBd left).trans hY)
    ((ElimH.valBdBd left).trans hY') hg
    (by rw [disjointLeTopEq left (le_inf hY hY'), disjointLeTopEq left hY, disjointLeTopEq left hY', h])
    (by rw [unionEqAdd2 hd hY on, disjointLeTopEq left hY, disjointLeTopEq Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩
end APF.KerEqFin
end
end

/- P.M37047 -/
section
open Finset Filter Topology
namespace APF
namespace TensVal
variable {P:Type} (F:TensVal P)
/-- 构造valSr.Spec所需见证 -/
theorem spec {V:Type} [Fintype V] [DecidableEq V] [Inhabited V] (y:V → P) :
    valSr.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0:0 < F.g y+1 := by linarith [F.valNonneg17 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.exp40 y (F.g y+1), F.g y+1, id,
    F.exp38 y (by linarith) h0, h0, ?_⟩
  ext u v
  rw [id, id, F.exp50 y h0, mul_div_cancel₀ _ h0.ne']
/-- 用和控制F.d c z^2 -/
theorem distBd5 {x v c:P} {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) (h₁:F.d x c = r*F.d x v)
    (h₂:F.d c v = (1-r)*F.d x v) (z:P) :
    F.d c z^2 ≤ (1-r)*F.d x z^2+r*F.d v z^2-r*(1-r)*F.d x v^2 :=
  CatIsMaxIff.MatZeroLocus.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr ⟨h₁, h₂⟩ 3
/-- 改写估计和的上界 -/
theorem distBd4 (a b c e:P) :
    F.d a c^2+F.d b e^2 ≤ F.d a b^2+F.d b c^2+F.d c e^2+F.d e a^2 := by
  have := valSr.powBd300 (F.spec ![a, b, c, e]) 0 1 2 3
  rw [F.orCommEq b c, F.orCommEq e a]
  exact this
end TensVal
end APF
end
