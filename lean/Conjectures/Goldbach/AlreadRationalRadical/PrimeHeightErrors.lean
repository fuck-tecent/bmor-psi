import Conjectures.Goldbach.AlreadRationalRadical.SymmetricLevelBounds
import Conjectures.Goldbach.AlreadRationalRadical.FilteredCoordinateTranslations
import Conjectures.Goldbach.AlreadRationalRadical.PairedResidueBounds
import Conjectures.Goldbach.AlreadRationalRadical.WittMonomialDegrees

/-! 在各素数处比较分步生成的子模，把高度估计中的局部误差合并。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M84051 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {k:ℕ} (hM:M.mass = 1)
omit [Infinite K] in
/-- 分情形证明pairwiseNeFin -/
private theorem pairwiseNeFin {a b:OnePoint K} (h:a ≠ b) :
    BinFm.toZeroMat a 0 0*BinFm.toZeroMat b 0 1 ≠ BinFm.toZeroMat a 0 1*BinFm.toZeroMat b 0 0 := by
  cases a <;> cases b <;> simp_all [BinFm.toZeroMat, eq_comm]
/-- 由v和v构造dAux -/
private def dAux {N:Fin k → OnePoint K} (hN:Function.Injective N) {z:Fin k → M.F} {ρ:Fin k → ℕ}
    (hz: ∀ v, BinFm.IntStep (z v) (ρ v)):BinFm.Data M k where
  g v := BinFm.toZeroMat (N v)
  det v := by rw [BinFm.matEqOne2]; exact one_ne_zero
  pairwise_point_ne _ _ h := pairwiseNeFin (hN.ne h)
  z := z
  R := ρ
  int := hz
omit [Infinite K] in
/-- 反证证N为单射 -/
private theorem inj23 (D:BinFm.Data M k) {N:Fin k → OnePoint K}
    (hg: ∀ v, ∃ c:K, D.g v 0 = c • BinFm.toZeroMat (N v) 0):Function.Injective N := fun v w e => by
  by_contra hvw
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨c', hc'⟩ := hg w
  refine D.pairwise_point_ne hvw ?_
  simp only [hc, hc', e, Pi.smul_apply, smul_eq_mul]
  ring
/-- 将suppMonomialD3化为fiber -/
theorem suppMonomialEq (D:BinFm.Data M k) (N:Fin k → OnePoint K) (hg: ∀ v, ∃ c:K, D.g v 0 = c • BinFm.toZeroMat (N v) 0)
    {s:K × K} (_hs:s ≠ 0):suppMonomialD3 hM N D.z s = (D.h hM).fiber s := by
  have ex: ∃ D':BinFm.Data M k, (∀ v, D'.g v = BinFm.toZeroMat (N v)) ∧ D'.z = D.z :=
    ⟨dAux (inj23 D hg) D.int, fun _ => rfl, rfl⟩
  have statement_eq_proof_type := BinFm.natAbs4 ex.choose D (.refl _) 0 (fun v => (ex.choose_spec.1 v).symm ▸ hg v)
    (fun v => by simp [ex.choose_spec.2, L2F.natAbsEqX]) (by simp) s 1 one_ne_zero
  rw [suppMonomialD3, dite_eq_left ex]
  simpa [L2F.natAbsEqX] using statement_eq_proof_type.symm
/-- 将suppMonomialD3化为saturatedFil -/
private theorem dId3 {N:Fin k → OnePoint K} (hN:Function.Injective N) {z:Fin k → M.F} {ρ:Fin k → ℕ}
    (hz: ∀ v, BinFm.IntStep (z v) (ρ v)) {s:K × K} (hs:s ≠ 0):suppMonomialD3 hM N z s = (dAux hN hz).saturatedFil.fiber s :=
  suppMonomialEq hM (dAux hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
open Classical in
omit [Field K] [Infinite K] in
/-- 把有限和化为求和 -/
private theorem coeffEqRange {N:Fin k → OnePoint K} (hN:Function.Injective N) (f:OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := Finset.sum_image hN.injOn
variable (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
/-- 分情形求evalE7的值 -/
theorem evalEqMonomial {N:Fin k → OnePoint K} (hN:Function.Injective N) {z:Fin k → M.F}
    (hz: ∀ v, ∃ ρ, BinFm.IntStep (z v) ρ) (s:OnePoint K):evalE7 p N z s = suppMonomialD3 hM N z (BinFm.homCoords s) := by
  choose ρ hz using hz
  rw [dId3 hM hN hz (BinFm.valNeZero4 s)]
  refine ResGeo.singleLeZeroLeEq p _ _ s _ N (by simp) (fun v => ?_) fun v => (hN.extend_apply z 0 v).symm
  change BinFm.toZeroMat (N v) 0 0*(BinFm.homCoords (N v)).1+BinFm.toZeroMat (N v) 0 1*(BinFm.homCoords (N v)).2 = 0
  cases N v <;> simp [BinFm.toZeroMat, BinFm.homCoords]
omit hM in
/-- 化简合并距离与半径的条件 -/
theorem distBd22 {N:Fin k → OnePoint K} (hN:Function.Injective N) (z z':Fin k → M.F) (s:OnePoint K) :
    dist (evalE7 p N z s) (evalE7 p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ RMA.radius (evalE7 p N z s) ≤ ∑ v, RMA.radius (z v) :=
  ⟨(ResGeo.distBd8 p _ _ _ s).trans_eq (by simp only [coeffEqRange hN, hN.extend_apply]),
    (ResGeo.sumBd5 p _ _ s).trans_eq (by simp only [coeffEqRange hN, hN.extend_apply])⟩
omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W:GsGeo K) {Γ Δ:Type}
end APF.Ultralimits
end
end

/- P.M55885 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
/-- 线性组合证k对和的封闭性 -/
theorem powLeMat10 {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {h u z:X} {k:ℕ} (hk:0 < k) {r e δ:ℝ}
    (hh:RMA.radius h ≤ k*r) (hz:RMA.radius z = r) (matA:k*r^2-e ≤ RMA.cPair h z) (opTgt:dist u h ≤ δ) :
    k*r^2-e-δ*r ≤ RMA.cPair u z ∧ dist ((k:ℝ≥0)⁻¹ • u) z ≤ δ/k + √(2*e/k) := by
  have pos:(0:ℝ) < k := Nat.cast_pos.2 hk
  have hr:0 ≤ r := hz ▸ RMA.valNN z
  constructor
  · have evalBd := RMA.matLeDist z h u
    rw [RMA.matE z h, RMA.matE z u, hz, dist_comm] at evalBd
    linarith [mul_le_mul_of_nonneg_left opTgt hr]
  · refine (dist_triangle _ ((k:ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right opTgt pos.le
    · have norm:(RMA.radius h/k)^2 ≤ r^2 :=
        pow_le_pow_left₀ (div_nonneg (RMA.valNN h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod:r^2-e/k ≤ RMA.cPair h z/k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [RMA.intIoi, RMA.val3, RMA.mat4, hz, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith
/-- 用矩阵定义exMvIdeal -/
abbrev exMvIdeal (N:ℤ):Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]
/-- 将D.degNeEval化为差 -/
theorem mul160 {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ} (D:BinFm.Data M k) {v:Fin k} {N:ℤ}
    (hg:D.g v = matZ K (exMvIdeal N)) (s₁ s₂:ℤ):D.degNeEval v (s₁, s₂) = (s₁-N*s₂:ℤ) := by
  simp [BinFm.Data.degNeEval, hg, matZ, sub_eq_add_neg]
section Field
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGeo.ResGG p} {n k:ℕ}
/-- 将zMod32值化为x:ZMod p -/
theorem zMod37 (hn:0 < n) (x:ℤ):zMod32 (x:ZMod (p^n)) = (x:ZMod p) := by
  rw [zMod32, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]
omit [NeZero p] in
/-- 超极限中oneCl (p:=p)为单射 -/
theorem injGtMod:Function.Injective (oneCl (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)
/-- ζ E a换成ζ E' a不改变半径 -/
theorem sqEqNonnegEq2 {ζ:BotCases W n} {κ κ₁:ℝ} {l:ℝ≥0} (h:SmOnePt ζ κ κ₁ l) {σ:Type} [Fintype σ] [DecidableEq σ]
    {E E':σ → MSS → ZMod (p^n)} (hE:LocU fun ω α => E α ω) (hEImpl:LocU fun ω α => E' α ω) (a) :
    RMA.radius (ζ E a) = RMA.radius (ζ E' a) := by
  rw [← sq_eq_sq₀ (RMA.valNN _) (RMA.valNN _), ← RMA.matEqPow, ← RMA.matEqPow, h.gram E a a hE,
    h.gram E' a a hEImpl]
omit [NeZero p] in
/-- 反证，把D.rHBd化为evalE7 -/
theorem eval33 (D:BinFm.Data W.M k) {N:Fin k → ℤ} (hg: ∀ v, D.g v = matZ _ (exMvIdeal (N v)))
    (hN:Function.Injective fun v => (N v:ZMod p)) {s₁ s₂:ℤ} (h₂:(s₂:ZMod p) ≠ 0) (off:D.saMvP (s₁, s₂)) :
    D.rHBd (s₁, s₂) = evalE7 p (fun v => oneCl (N v:ZMod p)) D.z (oneCl ((s₁:ZMod p)/s₂)) := by
  have h₂':(s₂:AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point:((s₁, s₂):AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂:AlgebraicClosure (ZMod p)) • BinFm.homCoords (oneCl ((s₁:ZMod p)/(s₂:ZMod p))) := by
    simp [BinFm.homCoords, oneCl, mul_div_cancel₀ _ h₂']
  have mvPIffEval: ∀ v, ∃ c:AlgebraicClosure (ZMod p), D.g v 0 = c • BinFm.toZeroMat (oneCl (N v:ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, BinFm.toZeroMat, oneCl, matZ]⟩
  have scalar := BinFm.natAbs4 D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (BinFm.homCoords (oneCl ((s₁:ZMod p)/s₂))) _ h₂'
  rw [evalEqMonomial W.mass p (N := fun v => oneCl (N v:ZMod p)) (injGtMod.comp hN) fun v => ⟨_, D.int v⟩,
    suppMonomialEq W.mass D _ mvPIffEval (by simp [BinFm.homCoords, oneCl]), ← D.stepVarEq off, point, scalar]
  simp
end Field
/-- 用b控制幂 -/
theorem distRes {A:AGG} {k:ℕ} (E:AGG.SuppDeg A k) {N:Fin k → ℤ} (hg: ∀ v, E.exIsFac v = exMvIdeal (N v))
    (P:Nat.Primes) {s₁ s₂:ℤ} {b:ℝ}
    (smAux71: ∀ E', E.ResH P E' → E'.saMvP (s₁, s₂) → dist (A.reduceFil P (E.rHBd (atTopElim (s₁, s₂)))) (E'.rHBd (s₁, s₂))^2 ≤ b)
    (hN:Function.Injective fun v => (N v:ZMod P)) (h₂:(s₂:ZMod P) ≠ 0)
    (h₁: ∀ v, ((s₁-N v*s₂:ℤ):ZMod P) ≠ 0) :
    dist (A.reduceFil P (E.rHBd (atTopElim (s₁, s₂)))) (evalE7 (K := AlgebraicClosure (ZMod P)) P (fun v => oneCl (N v:ZMod P))
      (fun v => A.reduceFil P (E.z v)) (oneCl ((s₁:ZMod P)/s₂)))^2 ≤ b := by
  have up: ∀ {x:ℤ}, (x:ZMod P) ≠ 0 → (x:AlgClosZMod P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (AlgClosZMod P) P _).1 e))
  obtain ⟨E', red⟩ := E.exResInt P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have mvPIffEval: ∀ v, E'.g v = matZ _ (exMvIdeal (N v)) := fun v => hg v ▸ red.1 v
  have off:E'.saMvP (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (mul160 E' (mvPIffEval v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← eval33 (W := A.res P) E' mvPIffEval hN h₂ off]
  exact smAux71 E' red off
end APF.Ultralimits.PrimesMass
end
end

/- P.M82282 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.L2F
open RMA
variable {L:Type*} [CRL L] {T K:L} {x:L2F L} {c:ℝ}
/-- 以乘c的积约束差 -/
theorem matLeMul2 (h:K ≤ T) (hc:T ⊓ x.step c ≤ K) :
    cPair (ofLatEl T) x-cPair (ofLatEl K) x ≤ c*(val T-val K) := by
  have:Fact (K ≤ T) := ⟨h⟩
  have le:rkBd K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [constEqTop2 ha]; exact le_top
    · rw [constEqBot3 ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := cardBd15 le
  rwa [rkEqMat, cardEqC] at mean
/-- 分情形时用差控制乘c的积 -/
theorem mulLeMat2 (h:K ≤ T) (hc:T ≤ x.step c):c*(val T-val K) ≤ cPair (ofLatEl T) x-cPair (ofLatEl K) x := by
  have:Fact (K ≤ T) := ⟨h⟩
  have le:const c ≤ rkBd K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [constEqTop2 ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [constEqBot3 ha]; exact bot_le
  have mean := cardBd15 le
  rwa [rkEqMat, cardEqC] at mean
/-- 用阶梯值控制交 -/
theorem stepBd6 (x y:L2F L) (a b:ℝ):x.step a ⊓ y.step b ≤ (APF.RMA.box x y).step (a+b) :=
  stepBd3 x y a b
end APF.L2F
namespace APF.Ultralimits
open RMA RLat
namespace IndepH

end IndepH
end APF.Ultralimits
end
end

/- P.M69696 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.InfLeSupIsLat
open RMA
section Order
variable {L:Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r:ℕ} {Y Z:ℤ → L}
end Order
section OneMod
variable {K:Type} [Field K] {M:FMS.{0} K} {y y':M.F} {ρ ρ':ℕ}
/-- 构造BinFm.IntStep所需见证 -/
theorem ceilNonposOne (U:M.Sub Unit):BinFm.IntStep (L2F.ofLatEl U:M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by simp), L2F.stepEqBot3 U (by simp)⟩
  have low:((⌈a⌉ : ℤ):ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high:((⌈a⌉ : ℤ):ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [L2F.stepEqBot2, low, high]
end OneMod
section BdH
variable {L:Type*} [CRL L] {y y' w w':L2F L}
end BdH
section HyperbolicPoints
variable {A:AGG} (d:ArakDeg A) {y y':A.M.F} {ρ ρ':ℕ}
end HyperbolicPoints
end APF.Ultralimits.InfLeSupIsLat
end
end

/- P.M84128 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F
variable {L:Type*} [CRL L] {a:ℝ} {k:ℝ≥0} {y u v:L2F L}
/-- 取minMax10为min (max (t-a) 0) k -/
def minMax10 (a:ℝ) (k:ℝ≥0) (t:ℝ):ℝ := min (max (t-a) 0) k
/-- 取值为max (min t a) (t+-k) -/
def maxMin9 (a:ℝ) (k:ℝ≥0) (t:ℝ):ℝ := max (min t a) (t + -k)
/-- 推出0≤minMax10 a k t≤k -/
theorem minMaxNonneg (t:ℝ):0 ≤ minMax10 a k t ∧ minMax10 a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩
/-- 逐点得maxMin9 a k+minMax10 a k=id -/
theorem maxMinEqE:maxMin9 a k+minMax10 a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, maxMin9, minMax10, id, min_def, max_def]
  split_ifs <;> linarith
/-- 展开得PrimesPmin (maxMin9 a k) -/
theorem maxMin8 (a:ℝ) (k:ℝ≥0):PrimesPmin (maxMin9 a k) := by
  refine ⟨fun s t h => by unfold maxMin9; gcongr, 1+k, fun t => ?_⟩
  have sum:maxMin9 a k t+minMax10 a k t = t := congrFun maxMinEqE t
  obtain ⟨h₀, h₁⟩ := minMaxNonneg (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]
/-- 推出LipschitzWith 1 (maxMin9 a k) -/
theorem lipschitzMaxMin (a:ℝ) (k:ℝ≥0):LipschitzWith 1 (maxMin9 a k) := by
  have evalBd := (LipschitzWith.id.min_const a).max (show Isometry (fun t:ℝ => t + -(k:ℝ)) from Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _).lipschitzWith
  rwa [max_self] at evalBd
/-- 由comp构造sumSm2 -/
def sumSm2 (a:ℝ) (k:ℝ≥0) (y:L2F L):L2F L := comp (maxMin9 a k) (maxMin8 a k) y
/-- 核对阶梯值与分段式相等 -/
theorem step10 (c:ℝ):(sumSm2 a k y).step c = if c ≤ a then y.step c else y.step (c+k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine IntAemeasurable.step21 _ _ fun b => ?_
    simp only [maxMin9, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine IntAemeasurable.step21 _ _ fun b => ?_
    simp only [maxMin9, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]
/-- 分类得(sumSm2 a k y).LowS (r+k) -/
theorem lowStep {r:ℝ} (h:y.LowS r):(sumSm2 a k y).LowS (r+k) where
  low c hc := by
    rw [step10]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [step10]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])
/-- 用dist u v控制距离 -/
theorem distBd62 (u v:L2F L):dist (sumSm2 a k u) (sumSm2 a k v) ≤ dist u v := by
  simpa only [sumSm2, NNReal.coe_one, one_mul] using
    (lipschitzWith4 (maxMin8 a k) (lipschitzMaxMin a k)).dist_le_mul u v
/-- 验证加权度数的u.step -/
def Step12 (y u:L2F L):Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c
/-- 分类得Step12 y (sumSm2 a k y) -/
theorem stepH5:Step12 y (sumSm2 a k y) := fun c => by
  rw [step10]
  split_ifs <;> simp
end APF.Ultralimits.AMAlg
end
end

/- P.M65033 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F
section Shift
variable {L:Type*} [CRL L] (a:ℝ) (k:ℝ≥0) (y:L2F L)
variable (hm:APF.totalRank L = 1)
include hm
end Shift
section OneMod
variable {K:Type} [Field K] {M:FMS.{0} K} {y:M.F} {ρ:ℕ} (a:ℤ) (k:ℕ)
/-- 转换数域证明iffCeilLe3 -/
private theorem iffCeilLe3 (c:ℝ) (n:ℤ):((⌈c⌉ : ℤ):ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le
/-- 由单调性传递BinFm.IntStep条件 -/
theorem suppMonomial10 (h:BinFm.IntStep y ρ):BinFm.IntStep (sumSm2 a k y) (ρ+k) := by
  refine .lowLeRfl (fun c => ?_) ((lowStep h.exComputableCase).mono (by simp))
  simp only [step10, NNReal.coe_natCast, iffCeilLe3, ← h.1 c]
  rw [h.1 (c+k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]
end OneMod
section HyperbolicPoints

end HyperbolicPoints
end APF.Ultralimits.AMAlg
end
end

/- P.M99433 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomNonneg
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 对各项的对数加权求和 -/
def logFactorization2 (A:AGG) (m:ℕ) (φ:ℝ) (U U':A.M.Sub Unit):ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ*AddNeTopLeAdd.relOver5 ℓ (φ*m.factorization ℓ) U U'
/-- 以对数和定义primesLog4 -/
def primesLog4 (A:AGG) (U U':A.M.Sub Unit):ℝ :=
  ∑' ℓ:Nat.Primes, Real.log ℓ*A.locJoinDefect ℓ U U'
/-- 逐分支定义sm468 -/
def sm468 {α:Type}:sm6 α → ℕ
  | .atom _ => 1
  | .sup x y => sm468 x+sm468 y
  | .inf x y => sm468 x+sm468 y
/-- 逐分支定义sm464 -/
def sm464 {α:Type} (g:α → ℝ):sm6 α → ℝ
  | .atom a => g a
  | .sup x y => sm464 g x+sm464 g y
  | .inf x y => sm464 g x+sm464 g y
/-- 逐分支定义sm298 -/
def sm298 (A:AGG) (P:Nat.Primes) {α:Type} (f:α → A.M.Sub Unit):sm6 α → ℝ
  | .atom _ => 0
  | .sup x y => sm298 A P f x+sm298 A P f y+A.locJoinDefect P (x.eval f) (y.eval f)
  | .inf x y => sm298 A P f x+sm298 A P f y+A.locJoinDefect P (x.eval f) (y.eval f)
/-- 给出步长条件 -/
def SubFactorization2:Prop := ∀ (A:AGG) (m:ℕ) (φ:ℝ) (U U':A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logFactorization2 A m φ U U' ∧ logFactorization2 A m φ U U' ≤ Real.log m*φ*rel U U'
/-- 要求步长中和的下界 -/
def SubFactorization:Prop :=
  ∀ (A:AGG) (m:ℕ) (φ:ℝ) (U U' hGt_10:A.M.Sub Unit), 0 ≤ φ →
    logFactorization2 A m φ U hGt_10 ≤ logFactorization2 A m φ U U'+logFactorization2 A m φ U' hGt_10
/-- 定义SubLog -/
def SubLog:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (U U':A.M.Sub Unit), A.StepGen U → A.StepGen U' →
    0 ≤ primesLog4 A U U' ∧ primesLog4 A U U' ≤ 4-d.deg U-d.deg U' ∧
    d.deg U+d.deg U'-4 ≤ d.deg (U ⊔ U') ∧ d.deg U+d.deg U'-4 ≤ d.deg (U ⊓ U')
/-- 要求A.StepGen对和的封闭性 -/
def SubSm2:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (α:Type) (f:α → A.M.Sub Unit) (D:ℝ) (x:sm6 α),
    x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) →
      A.StepGen (x.eval f) ∧ -d.deg (x.eval f)+4 ≤ sm468 x*(D+4)
/-- 要求存在B满足有界条件 -/
def PrimesSummCond:Prop :=
  ∀ (f:Nat.Primes → ℝ) (X η:ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P:Nat.Primes => Real.log P*f P) →
    ∑' P:Nat.Primes, Real.log P*f P ≤ X → 0 < η →
    ∃ B:Finset Nat.Primes, (B.card:ℝ) ≤ X/(η*Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η
/-- 在步长中要求存在有限集 -/
def PrimesLog9:Prop := ∀ (s:Finset Nat.Primes) (f:Nat.Primes → ℝ) (X η:ℝ),
  (∀ P ∈ s, 0 ≤ f P) → ∑ P ∈ s, Real.log P*f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card:ℝ) ≤ X/(η*Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η
/-- 要求存在B满足有界条件 -/
def SubSm5:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (α:Type) (f:α → A.M.Sub Unit) (D η:ℝ) (x:sm6 α),
    x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B:Finset Nat.Primes,
      (B.card:ℝ) ≤ sm468 x*(4+sm468 x*(D+4))/(η*Real.log 2) ∧
      ∀ P, P ∉ B → sm298 A P f x ≤ sm468 x*η
/-- 要求A.locJoinDefect同时作上界 -/
def PrimesSub23:Prop :=
  ∀ (A:AGG) (_:ArakDeg A) (P:Nat.Primes) (U U':A.M.Sub Unit), A.StepGen U → A.StepGen U' →
    rkDist (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' ∧
    rkDist (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.locJoinDefect P U U'
/-- 用和控制rkDist -/
def PrimesSub19:Prop :=
  ∀ (A:AGG) (_:ArakDeg A) (P:Nat.Primes) (α:Type) (f:α → A.M.Sub Unit)
    (V:α → (A.res P).M.Sub Unit) (x:sm6 α), x.ForAllA (fun a => A.StepGen (f a)) →
    rkDist (A.red P (x.eval f)) (x.eval V) ≤
      sm464 (fun a => rkDist (A.red P (f a)) (V a)) x+sm298 A P f x
/-- 要求存在B满足有界条件 -/
def SubSm3:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (α:Type) (f:α → A.M.Sub Unit) (D η:ℝ) (x:sm6 α),
    x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B:Finset Nat.Primes,
      (B.card:ℝ) ≤ sm468 x*(4+sm468 x*(D+4))/(η*Real.log 2) ∧
      ∀ P, P ∉ B → ∀ V:α → (A.res P).M.Sub Unit,
        rkDist (A.red P (x.eval f)) (x.eval V) ≤
          sm464 (fun a => rkDist (A.red P (f a)) (V a)) x+sm468 x*η
/-- 用b'控制绝对值 -/
def Sqrt16:Prop := ∀ (d b b':ℝ), 0 < d →
  |gsReal d b-gsReal d b'| ≤ |b-b'| / (d*Real.sqrt (2*Real.pi))
/-- 核对val (y.step c)与gsReal相等 -/
def GsStep:Prop := ∀ (L:Type) [CRL L] (y:L2F L) (v:ℝ≥0), 0 < v →
  y.rankMes = ProbabilityTheory.gaussianReal 0 v →
    ∀ c:ℝ, val (y.step c) = gsReal (Real.sqrt v) c
/-- 用和控制rkDist -/
def GsDist2:Prop :=
  ∀ (L:Type) [CRL L] (x w:L2F L) (v:ℝ≥0) (e r b:ℝ), 0 < v → 0 < r →
    w.rankMes = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    rkDist (x.step b) (w.step b) ≤ 2*(e/r)^2+2*r/Real.sqrt (2*Real.pi*v)
/-- 用和控制rkDist -/
def PrimesRes3:Prop :=
  ∀ (A:AGG) (P:Nat.Primes) (y:A.M.F) (w:(A.res P).M.F) (v:ℝ≥0) (e r b:ℝ),
    0 < v → 0 < r → w.rankMes = ProbabilityTheory.gaussianReal 0 v →
    dist (A.reduceFil P y) w ≤ e →
    rkDist (A.red P (y.step b)) (w.step b) ≤ 2*(e/r)^2+2*r/Real.sqrt (2*Real.pi*v)
/-- 验证步长的SubFactorization2 -/
def Sqrt5:Prop :=
  SubFactorization2 ∧ SubFactorization ∧ SubLog ∧ SubSm2 ∧
    PrimesSummCond ∧ PrimesLog9 ∧ SubSm5 ∧ PrimesSub23 ∧ PrimesSub19 ∧
    SubSm3 ∧ Sqrt16 ∧ GsStep ∧ GsDist2 ∧
    PrimesRes3
end ExpBd.AtomNonneg
end
end

/- P.M33283 -/
section
namespace ExpBd.AtomNonneg
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 由card_unit推得hUDegBd -/
theorem hUDegBd:SubLog := by
  intro A d U U' hU hU'
  have h := d.degBd hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at h
  have hs := d.nonpos _ (AGG.smsSup hU hU')
  have hi := d.nonpos _ (AGG.smsInf hU hU')
  have h0:0 ≤ primesLog4 A U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  unfold primesLog4 at h0 ⊢
  exact ⟨h0, by linarith, by linarith, by linarith⟩
/-- 归纳证A.StepGen对和的封闭性 -/
theorem atomExp:SubSm2 := by
  intro A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨exp15, ha⟩ := hx
    refine ⟨exp15, ?_⟩
    change -d.deg (f a)+4 ≤ ((1:ℕ):ℝ)*(D+4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hUDegBd A d _ _ wyA wz
    refine ⟨AGG.smsSup wyA wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f)+4 ≤ ((sm468 y+sm468 z:ℕ):ℝ)*(D+4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hUDegBd A d _ _ wyA wz
    refine ⟨AGG.smsInf wyA wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f)+4 ≤ ((sm468 y+sm468 z:ℕ):ℝ)*(D+4)
    push_cast
    linarith
/-- 比较log在2和P:ℕ处 -/
private theorem logBd65 (P:Nat.Primes):Real.log 2 ≤ Real.log (P:ℕ) :=
  Real.log_le_log two_pos (mod_cast P.2.two_le)
/-- 用积控制η*Real.log 2 -/
private theorem logBd195 {f:Nat.Primes → ℝ} {η:ℝ} (hη:0 < η) (P:Nat.Primes)
    (h:η < f P):η*Real.log 2 ≤ Real.log (P:ℕ)*f P := by
  rw [mul_comm η]
  exact mul_le_mul (logBd65 P) h.le hη.le (Real.log_natCast_nonneg _)
/-- 选取B控制B.card -/
theorem filterSubset:PrimesLog9 := by
  classical
  intro s f X η hf hX hη
  refine ⟨s.filter (η < f ·), Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ (mul_pos hη (Real.log_pos one_lt_two)), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun P hP => logBd195 hη P (Finset.mem_filter.1 hP).2).trans
      (le_trans ?_ hX)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf P hP)
  · exact not_lt.1 fun h => hP (Finset.mem_filter.2 ⟨hPs, h⟩)
/-- 选取有限集控制B.card -/
theorem logPos4:PrimesSummCond := by
  intro f X η hf hs hX hη
  have hc:0 < η*Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hfin:{P:Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))).subset
      fun P hP => not_lt.2 (logBd195 hη P hP)
  obtain ⟨B, -, hB, hP⟩ := filterSubset hfin.toFinset f X η (fun P _ => hf P)
    ((hs.sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (hf P)).trans hX) hη
  exact ⟨B, hB, fun P logHt8 => not_lt.1 fun h => not_lt.2 (hP P (hfin.mem_toFinset.2 h) logHt8) h⟩
/-- 选取a使q a -/
private theorem smForAllD {α:Type} {q:α → Prop}: ∀ {x:sm6 α}, x.ForAllA q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => smForAllD (x := x) h.1
  | .inf x _, h => smForAllD (x := x) h.1
/-- 选取有限集控制B.card -/
private theorem evalLeAdd6 (A:AGG) (d:ArakDeg A) {α:Type} (f:α → A.M.Sub Unit)
    (D η N:ℝ) (hη:0 < η) (hD:0 ≤ D+4) (y z:sm6 α)
    (hy:y.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)))
    (hz:z.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)))
    (hN:((sm468 y+sm468 z:ℕ):ℝ) ≤ N)
    (ihy:(sm468 y:ℝ) ≤ N → ∃ B:Finset Nat.Primes,
      (B.card:ℝ) ≤ ((sm468 y:ℝ)-1)*((4+N*(D+4))/(η*Real.log 2)) ∧
      ∀ P, P ∉ B → sm298 A P f y ≤ ((sm468 y:ℝ)-1)*η)
    (ihz:(sm468 z:ℝ) ≤ N → ∃ B:Finset Nat.Primes,
      (B.card:ℝ) ≤ ((sm468 z:ℝ)-1)*((4+N*(D+4))/(η*Real.log 2)) ∧
      ∀ P, P ∉ B → sm298 A P f z ≤ ((sm468 z:ℝ)-1)*η) :
    ∃ B:Finset Nat.Primes, (B.card:ℝ) ≤
        (((sm468 y+sm468 z:ℕ):ℝ)-1)*((4+N*(D+4))/(η*Real.log 2)) ∧
      ∀ P, P ∉ B → sm298 A P f y+sm298 A P f z +
        A.locJoinDefect P (y.eval f) (z.eval f) ≤ (((sm468 y+sm468 z:ℕ):ℝ)-1)*η := by
  push_cast at hN ⊢
  have ny:(0:ℝ) ≤ sm468 y := Nat.cast_nonneg _
  have nz:(0:ℝ) ≤ sm468 z := Nat.cast_nonneg _
  obtain ⟨hIh, hBy, hy'⟩ := ihy (by linarith)
  obtain ⟨BddDeg3, hunit5, hz'⟩ := ihz (by linarith)
  obtain ⟨wyA, valueEqZero_14⟩ := atomExp A d α f D y hy
  obtain ⟨wz, totalDegreeEqElim⟩ := atomExp A d α f D z hz
  obtain ⟨-, hi, -, -⟩ := hUDegBd A d _ _ wyA wz
  have transcendentalZMod := mul_le_mul_of_nonneg_right hN hD
  obtain ⟨EffectiveFormInjectiveCondition, isOpen33, ho⟩ := logPos4 (fun P => A.locJoinDefect P (y.eval f) (z.eval f))
    (4+N*(D+4)) η (fun P => ENNReal.toReal_nonneg) (AddNeTopLeAdd.summGtLog3 d wyA wz)
    (by unfold primesLog4 at hi; linarith) hη
  refine ⟨hIh ∪ BddDeg3 ∪ EffectiveFormInjectiveCondition, ?_, fun P hP => ?_⟩
  · have hc:((hIh ∪ BddDeg3 ∪ EffectiveFormInjectiveCondition).card:ℝ) ≤ hIh.card+BddDeg3.card+EffectiveFormInjectiveCondition.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · simp only [Finset.mem_union, not_or] at hP
    linarith [hy' P hP.1.1, hz' P hP.1.2, ho P hP.2]
/-- 选取有限集控制B.card -/
private theorem mulBd389 (A:AGG) (d:ArakDeg A) {α:Type}
    (f:α → A.M.Sub Unit) (D η N:ℝ) (hη:0 < η) (hD:0 ≤ D+4) (x:sm6 α)
    (hx:x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a))) (hN:(sm468 x:ℝ) ≤ N) :
    ∃ B:Finset Nat.Primes,
      (B.card:ℝ) ≤ ((sm468 x:ℝ)-1)*((4+N*(D+4))/(η*Real.log 2)) ∧
      ∀ P, P ∉ B → sm298 A P f x ≤ ((sm468 x:ℝ)-1)*η := by
  induction x with
  | atom a => exact ⟨∅, by simp [sm468], fun P _ => by simp [sm468, sm298]⟩
  | sup y z ih ih' =>
    exact evalLeAdd6 A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
  | inf y z ih ih' =>
    exact evalLeAdd6 A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
/-- 选取有限集控制B.card -/
theorem expNonpos:SubSm5 := by
  intro A d α f D η x hx hη
  obtain ⟨a, exp15, ha⟩ := smForAllD hx
  have hD:0 ≤ D := by linarith [d.nonpos _ exp15]
  obtain ⟨B, hB, hP⟩ :=
    mulBd389 A d f D η _ hη (by linarith) x hx le_rfl
  have hn:(0:ℝ) ≤ sm468 x := Nat.cast_nonneg _
  have hK:0 ≤ (4+(sm468 x:ℝ)*(D+4))/(η*Real.log 2) :=
    div_nonneg (by positivity) (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith
end ExpBd.AtomNonneg
end

/- P.M12104 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.PrimesStep
open APF APF.AGG RMA
variable {A:AGG} (d:ArakDeg A)
/-- 用和定义degLog -/
def degLog (q:Nat.Primes) (n:A.X q) (T:A.M.Sub Unit):ℝ :=
  d.deg T+Real.log q*A.grpPrimes q T n
/-- 用差定义log34 -/
def log34 (q:Nat.Primes) (n:A.X q) (y:A.M.F):ℝ :=
  d.D y-Real.log q*(A.pl q).b y n
/-- 用差定义log60 -/
def log60 (A:AGG) (q:Nat.Primes) (U U':A.M.Sub Unit):ℝ :=
  AtomNonneg.primesLog4 A U U'-Real.log q*A.locJoinDefect q U U'
/-- 以对数和定义log69 -/
def log69 {k:ℕ} (E:SuppDeg A k):ℝ :=
  ∑ v, d.D (E.z v)-d.D (E.rHBd (0, 1))+186*(E.sumR:ℝ)^2*Real.log (2*E.H*E.sumR)
/-- 用app定义sub99 -/
abbrev sub99 (A:AGG) (g:renamingGroup MAI) (T:A.M.Sub Unit):A.M.Sub Unit :=
  (A.act.hom g).app Unit T
/-- 用差定义matMonomial -/
def matMonomial {A:AGG} (q:Nat.Primes) (z x:A.M.F):ℝ :=
  (A.pl q).b z ((A.pl q).isUnitIffEval x)-cPair x.negShift z.negShift
/-- 要求存在a满足有界条件 -/
def Step10:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (k:ℕ) (E:SuppDeg A k) (s:ℤ) (u G L:ℕ) (a₀:ℤ), 2 ≤ k → s ≠ 0 →
    (u:ℤ) ∣ s → E.saMvP (0, 1) → E.saMvP ((s:ℚ), 1) → 0 < L → ∃ a:ℤ, a₀ < a ∧ a ≤ a₀+L ∧
      L*AtomNonneg.logFactorization2 A u G ((E.rHBd (0, 1)).step a) ((E.rHBd ((s:ℚ), 1)).step ((a:ℝ) -
          G*k)) ≤
        log69 d E
/-- 定义PrimesEquiv4 -/
def PrimesEquiv4:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (q:Nat.Primes) (g:renamingGroup MAI) (n:A.X q),
    (∀ T, A.grpPrimes q (sub99 A g T) (g • n) = A.grpPrimes q T n) ∧
    (∀ T, A.StepGen T → degLog d q (g • n) (sub99 A g T) = degLog d q n T) ∧
    (∀ y, A.IsFinGenerated y → log34 d q (g • n) (A.toGsGeo.actFil g y) = log34 d q n y) ∧
    ∀ y z, A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z
/-- 定义PrimesInt5 -/
def PrimesInt5:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (q:Nat.Primes) (n n':A.X q), (A.pl q).intE n = 0 →
    (A.pl q).intE n' = 0 →
    (∀ T, |degLog d q n T-degLog d q n' T| ≤ Real.log q*dist n n') ∧
    (∀ y, |log34 d q n y-log34 d q n' y| ≤ Real.log q*(radius y.negShift*dist n n')) ∧
    (∀ S T:A.M.Sub Unit, |A.grpPrimes q S n-A.grpPrimes q T n| ≤ √(RLat.rkDist S T)*dist n L2Pt.o) ∧
    (∀ y, A.IsFinGenerated y → -log34 d q n y ≤ Real.log q*dist n L2Pt.o*radius y.negShift) ∧
    ∀ y w:A.M.F, log34 d q ((A.pl q).isUnitIffEval w) y ≤ d.D y-Real.log q*cPair y.negShift w.negShift
/-- 用和控制log34 -/
def PrimesInt9:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (q:Nat.Primes) (n:A.X q), (A.pl q).intE n = 0 →
    (∀ (T:A.M.Sub Unit) (c:ℝ≥0),
      log34 d q n (c • L2F.ofLatEl T) = -(c*degLog d q n T)) ∧
    ∀ (C:ℝ) (y z:A.M.F) (R:ℕ), d.LogLog C → 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R →
      BinFm.IntStep z R →
      log34 d q n (APF.RMA.box y z) ≤
        log34 d q n y+log34 d q n z+C*R*Real.log (2*R)
/-- 定义PrimesSub3 -/
def PrimesSub3:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (q:Nat.Primes) (n:A.X q)
    (S T:A.M.Sub Unit), A.StepGen S → A.StepGen T → 0 ≤ log60 A q S T ∧
    degLog d q n S+degLog d q n T+log60 A q S T ≤
      degLog d q n (S ⊔ T)+degLog d q n (S ⊓ T)+4
/-- A.IsFinGenerated对和的封闭性 -/
def PrimesInt8:Prop :=
  ∀ (A:AGG) (d:ArakDeg A) (q:Nat.Primes) (n:A.X q) (y:A.M.F) (R L:ℕ) (a:ℤ),
    (A.pl q).intE n = 0 → A.IsFinGenerated y → BinFm.IntStep y R → 0 < L →
    A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y) ∧
    BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y) (R+L) ∧
    d.D (Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y) ≤ d.D y ∧
    radius (Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y).negShift ≤ radius y.negShift ∧
    (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y) =
      Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) (A.reduceFil P y)) ∧ ∃ c:ℤ, a < c ∧ c ≤ a+L ∧
      log34 d q n (Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y)-log34 d q n y ≤
        L*degLog d q n (y.step c)
/-- 用log60控制对数和 -/
def PrimesSub20:Prop :=
  ∀ (A:AGG) (_:ArakDeg A) (q:Nat.Primes) (U U':A.M.Sub Unit), A.StepGen U → A.StepGen U' →
    (∀ (m:ℕ) (φ φ':ℝ), 0 ≤ φ → φ ≤ φ' → AtomNonneg.logFactorization2 A m φ U U' ≤ AtomNonneg.logFactorization2
        A m φ' U U') ∧
    (∀ (m:ℕ) (φ:ℝ) (V:A.M.Sub Unit), 0 ≤ φ → ¬ (q:ℕ) ∣ m → AtomNonneg.logFactorization2 A m φ (U ⊔
        U') V ≤
          AtomNonneg.logFactorization2 A m φ U V+AtomNonneg.logFactorization2 A m φ U' V+log60 A q U
              U' ∧
        AtomNonneg.logFactorization2 A m φ V (U ⊓ U') ≤
          AtomNonneg.logFactorization2 A m φ V U+AtomNonneg.logFactorization2 A m φ V U'+log60 A q U
              U') ∧
    ∀ (ι:Type) [Fintype ι] (m:ι → ℕ) (φ:ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q:ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f)*φ f*RLat.rel U U'-AtomNonneg.logFactorization2 A (m f) (φ f) U U') ≤
        log60 A q U U'
/-- 定义SgEquivSub2 -/
def SgEquivSub2:Prop :=
  ∀ (A:AGG) (g:renamingGroup MAI) (m:ℕ) (φ:ℝ) (U U':A.M.Sub Unit),
    AtomNonneg.logFactorization2 A m φ (sub99 A g U) (sub99 A g U') = AtomNonneg.logFactorization2
        A m φ U U'
/-- 用b控制和 -/
def PrimesMat12:Prop :=
  ∀ (A:AGG) (q:Nat.Primes) (x Θ T:A.M.F),
    (A.pl q).b T ((A.pl q).isUnitIffEval x)+cPair T.negShift Θ.negShift-radius T.negShift * √(2*matMonomial q Θ x) ≤
      (A.pl q).b T ((A.pl q).isUnitIffEval (APF.RMA.box x Θ))
/-- 用积控制matMonomial -/
def PrimesMonomial8:Prop :=
  ∀ (A:AGG) (_:ArakDeg A) (q:Nat.Primes) (w Θ:A.M.F) (R N:ℕ)
    (m:ℝ≥0), A.IsFinGenerated w → A.IsFinGenerated Θ → BinFm.IntStep w R → BinFm.IntStep Θ R → 0 < N →
    matMonomial q (m • Θ) (m • w) ≤ m*(A.scalarIm q ((N:ℝ≥0) • w) Θ+m*radius Θ.negShift^2/(2*N))
/-- StepLipschitz含stepH20及evalE25 -/
structure StepLipschitz:Prop where
  stepH20:Step10
  evalE25:PrimesEquiv4
  lipschitz:PrimesInt5
  succBoxMem:PrimesInt9
  primes12:PrimesSub3
  stepDeg:PrimesInt8
  logFactorization2:PrimesSub20
  sumCongr2:SgEquivSub2
  mvPEqLam:PrimesMat12
  matMonomial:PrimesMonomial8
end ExpBd.PrimesStep
end
end

/- P.M66005 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.PrimesStep
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub APF.CSys
/-- 用ratIm控制E.sections -/
theorem addLeEvalNe {A:AGG} {k:ℕ} (E:SuppDeg A k) (s:ℤ) (j:ℕ) (hk:2 ≤ k)
    (hs:E.saMvP ((s:ℚ), 1)) :
    E.sections (j+1) ≤ ratIm (BinFm.symMat !![1, -s; 0, 1] (j+1))
      (BinFm.piSp fun i:Fin (j+1) => (E.rHBd ((s:ℚ),
        1)).step ((E.sumR:ℝ)-j-(i:ℕ)*k)) := by
  set g:Matrix (Fin 2) (Fin 2) ℚ := matZ ℚ !![1, -s; 0, 1] with hg
  have det:g.det ≠ 0 := by simp [hg, matZ, Matrix.det_fin_two]
  have pt:oneMat g = ((s:ℚ), 1) := by simp [hg, matZ, oneMat]
  have idx:E.sectionAt ((E.sumR:ℝ)-j) = j+1 := by
    rw [Data.sectionAt, show ((E.sumR:ℝ)-j:ℝ) = ((E.sumR-j:ℤ):ℝ) by push_cast; rfl,
      Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR:ℝ)-j) (j+1)
  rw [pt, E.stepVarEq hs,
    show E.saturatedFil.step ((E.sumR:ℝ)-j) = E.saturatedHull (j+1) from congrArg E.saturatedHull idx] at suppIdeal
  have one:trunc ℚ (j+1) (j+1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low:(E.sections (j+1)).comap (symMat g (j+1)) ≤ (E.saturatedHull (j+1)).suppIdeal g (j+1) :=
    le_iSup_of_le (j+1)
      (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j+1)).isUnit
  rw [ratIm, IsCoprimeInt.castRHEq2, ← hg]
  have back:E.sections (j+1) =
      ((E.sections (j+1)).comap (symMat g (j+1))).map (symMat g (j+1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
      comapEqV, Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have:(0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  have hk':(2:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
/-- 用A.localReal控制T -/
theorem relLeAdd3 {A:AGG} {k:ℕ} (E:SuppDeg A k) (ℓ:Nat.Primes) (s u:ℤ)
    (j G:ℕ) (hk:2 ≤ k) (hs:s ≠ 0) (hu:u ∣ s) (h₀:E.saMvP (0, 1))
      (hs':E.saMvP ((s:ℚ), 1)) :
    (A.pl ℓ).T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR:ℝ)-j)))
        ((A.pl ℓ).T.subA ((G:ℝ)*padicValInt ℓ u)
          (A.realize ℓ ((E.rHBd ((s:ℚ), 1)).step ((E.sumR:ℝ)-j-G*k)))) ≤
      A.localReal ℓ (PadicPure.ev 0 (j+1)) (E.sections (j+1)) := by
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V:Fin (j+1) → A.M.Sub Unit :=
    fun i => (E.rHBd ((s:ℚ), 1)).step ((E.sumR:ℝ)-j-(i:ℕ)*k)
  set Z := T.subA ((G:ℝ)*padicValInt ℓ u)
    (A.realize ℓ ((E.rHBd ((s:ℚ), 1)).step ((E.sumR:ℝ)-j-G*k)))
  have e0:ratIm (PadicPure.ev 0 (j+1)) (E.sections (j+1)) = (E.rHBd (0, 1)).step ((E.sumR:ℝ)-j) := by
    have q:atTopElim ((0:ℤ), (1:ℤ)) = ((0:ℚ), 1) := by simp [atTopElim]
    have := IsCoprimeInt.evalNeEqStep E (p := ((0:ℤ), (1:ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hPadicValIntEqBy_2:(padicValInt ℓ u:ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hu)
    exact_mod_cast h.resolve_left hs
  have term: ∀ i:Fin (j+1), T.scale ((i:ℕ)*padicValInt ℓ s) (A.realize ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.isPurerank ℓ (V i)).1
    rcases lt_or_ge (i:ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1:T.scale ((i:ℕ)*padicValInt ℓ s) (A.realize ℓ (V i)) ≤ A.realize ℓ (V i) := by
        have := subNonnegLe (T := T) (mul_nonneg (Nat.cast_nonneg (i:ℕ))
          (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [sId hC.1] at this
      refine h1.trans ((A.realize ℓ).mono (L2F.anti _ ?_))
      have:((i:ℕ):ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux:(0:ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((monotoneA _ hC.1 hSSIdMem).2 hC.2.1).trans (subNonnegLe ?_ hSSIdMem)
      have:(G:ℝ) ≤ (i:ℕ) := by exact_mod_cast hi
      have h0:(0:ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1:(0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
      nlinarith
  have key:(A.realize ℓ (E.sections (j+1))).map (PadicPure.ev 0 (j+1)) ≤ Z := by
    have split := IsCoprimeInt.adjugateEqOne (g := !![1, -s; 0, 1])
      (by simp [Matrix.det_fin_two]) (j+1)
    refine (monoE _ ((A.realize ℓ).mono (addLeEvalNe E s j hk hs'))).trans ?_
    rw [grpOver3 ℓ split, SMS.Sub.hIdL, PadicPure.ev, mat38]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
    rw [← PadicPure.ev, grpEqUniv]
    refine PadicPure.univLeZ _ _ fun i => ?_
    rw [PadicPure.dep2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPurerank ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      PadicPure.padicInt2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR:ℝ)-j))) Z
      ≤ T.rel (A.realize ℓ (ratIm (PadicPure.ev 0 (j+1)) (E.sections (j+1))))
          ((A.realize ℓ (E.sections (j+1))).map (PadicPure.ev 0 (j+1))) +
        T.rel ((A.realize ℓ (E.sections (j+1))).map (PadicPure.ev 0 (j+1))) Z := by
        rw [e0]
        exact MSys.relBd2 _ _ _ _
    _ = A.localReal ℓ (PadicPure.ev 0 (j+1)) (E.sections (j+1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl
end ExpBd.PrimesStep
end
end

/- P.M67521 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrimesStep
open APF APF.AGG RMA
/-- 把有限和化为二重和 -/
private theorem ioc7 (f:ℤ → ℝ) {m n k:ℤ} (hmn:m ≤ n) (hnk:n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]
/-- 按定义证明ioc8 -/
private theorem ioc8 (f:ℤ → ℝ) (m n c:ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i+c) = ∑ j ∈ Finset.Ioc (m+c) (n+c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl
/-- 核对阶梯值与分段式相等 -/
private theorem step31 {A:AGG} (y:A.M.F) (a i:ℤ) (L:ℕ) :
    (Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y).step (i:ℝ) =
      if i ≤ a then y.step (i:ℝ) else y.step ((i+L:ℤ):ℝ) := by
  rw [Ultralimits.AMAlg.step10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]
/-- 线性组合，把积分化为和 -/
private theorem step58 {A:AGG} {y:A.M.F} {R:ℕ}
    (hy:BinFm.IntStep y R) (a:ℤ) (L:ℕ) (χ:A.M.Sub Unit → ℝ) (h₀:χ ⊥ = 0) (h₁:χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a+L), χ (y.step (i:ℝ)) := by
  set z := Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y
  set N := R+L+a.natAbs
  have hN:(N:ℤ) = R+L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have halAux := neg_abs_le a
  have hau := le_abs_self a
  rw [(hy.lam2 (by omega:R ≤ N)).stepEqIoc χ h₀ h₁,
    ((Ultralimits.AMAlg.suppMonomial10 a L hy).lam2 (by omega:R+L ≤ N)).stepEqIoc χ h₀ h₁, hN]
  set M:ℤ := R+L + |a|
  have high: ∑ j ∈ Finset.Ioc M (M+L), χ (y.step (j:ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj:(R:ℝ) < j := by exact_mod_cast (show (R:ℤ) < j by grind)
      rw [hy.exComputableCase.high _ hj, h₀]
  have below: ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i:ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i:ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [z, step31, (Finset.mem_Ioc.1 hi).2]
  have above: ∑ i ∈ Finset.Ioc a M, χ (z.step (i:ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i+(L:ℤ):ℤ):ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [z, step31, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := ioc8 (fun j => χ (y.step (j:ℝ))) a M L
  have := ioc7 (fun i => χ (y.step (i:ℝ))) (by omega: -M ≤ a) (by omega:a ≤ M)
  have := ioc7 (fun i => χ (y.step (i:ℝ))) (by omega:a ≤ a+L)
    (by omega:a+L ≤ M)
  have := ioc7 (fun i => χ (y.step (i:ℝ))) (by omega:a+L ≤ M)
    (by omega:M ≤ M+L)
  have := ioc7 (fun i => χ (z.step (i:ℝ))) (by omega: -M ≤ a) (by omega:a ≤ M)
  linarith
/-- 核对sumSm2与L2F.const相等 -/
private theorem const7 {A:AGG} (a c:ℝ) (k:ℝ≥0) :
    Ultralimits.AMAlg.sumSm2 a k (L2F.const c:A.M.F) = L2F.const (max (min c a) (c-k)) := by
  apply L2F.ext
  funext t
  simp only [Ultralimits.AMAlg.step10, L2F.constEqBot]
  have hk:(0:ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind
/-- A.IsFinGenerated对和的封闭性 -/
theorem stepDeg:PrimesInt8 := by
  intro A d q n y R L a hn hfin hlab hL
  have hStepE := step58 hlab a L d.deg d.degEqZero d.degEqZero2
  have fEqSum := step58 hlab a L (fun S => A.grpPrimes q S n)
    (subEqZero5 q n) (subEqZero4 q hn)
  set z := Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) y
  have hz:A.IsFinGenerated z := hfin.subBd6 Ultralimits.AMAlg.stepH5
  have hm:APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have logPos: ∑ i ∈ Finset.Ioc a (a+L), d.deg (y.step (i:ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, Ultralimits.AMAlg.suppMonomial10 a L hlab, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [ArakDeg.D]
    linarith
  · have center:dist y (L2F.const (L2F.mom1 y)) = radius y.negShift := by
      have e := L2F.distEqPow3 hm y (L2F.mom1 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (valNN _) two_ne_zero).1 e
    calc radius z.negShift
        ≤ dist z (L2F.const (max (min (L2F.mom1 y) (a:ℝ)) (L2F.mom1 y-(L:ℝ≥0)))) :=
          L2F.distBd72 hm _ _
      _ = dist z (Ultralimits.AMAlg.sumSm2 (a:ℝ) (L:ℝ≥0) (L2F.const (L2F.mom1 y):A.M.F)) := by
          rw [const7]
      _ ≤ dist y (L2F.const (L2F.mom1 y)) := Ultralimits.AMAlg.distBd62 _ _
      _ = radius y.negShift := center
  · apply L2F.ext
    funext c
    rw [AGG.resEqRed, Ultralimits.AMAlg.step10, Ultralimits.AMAlg.step10]
    split_ifs <;> rfl
  · obtain ⟨c, hc, powMemO⟩ := (Finset.Ioc a (a+L)).exists_max_image
      (fun j:ℤ => degLog d q n (y.step (j:ℝ))) ⟨a+L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [degLog, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [log34, degLog, ArakDeg.D]
    rw [stepE5 q hz.1 hn, stepE5 q hfin.1 hn, fEqSum, mul_add]
    linarith
end ExpBd.PrimesStep
end
end

/- P.M04268 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.PrimesStep
open APF APF.AGG RMA
variable {A:AGG} (d:ArakDeg A) {k:ℕ}
/-- 由sum_nbij'推得rangeEqIoc -/
private theorem rangeEqIoc (y:A.M.F) (R:ℕ) :
    ∑ e ∈ Finset.range (2*R), d.deg (y.step ((R:ℝ)-e)) =
      ∑ i ∈ Finset.Ioc (-(R:ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R:ℤ)-e) (fun i => ((R:ℤ)-i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range, Finset.mem_Ioc] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro e _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro e _
    push_cast
    rfl
/-- 用和控制对数和 -/
private theorem logLeDeg2 (E:SuppDeg A k) (h₀:E.saMvP (0, 1)) (s:Finset Nat.Primes)
    (e:ℕ) :
    ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e+1)) (E.sections (e+1))*Real.log ℓ ≤
      d.deg (E.sections e)-d.deg (E.sections (e+1))+d.deg ((E.rHBd (0, 1)).step ((E.sumR:ℝ)-e)) +
        4*lamBinEnt (2*e+2) := by
  have word := finA E.toData E.fin
  have part: ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e+1)) (E.sections (e+1))*Real.log ℓ ≤
      A.globalDefect (PadicPure.ev 0 (e+1)) (E.sections (e+1)) := by
    simp only [mul_comm _ (Real.log _)]
    exact (summGtLog (d.summable _ _ (word (e+1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq:atTopElim (0, 1) = ((0:ℚ), (1:ℚ)) := by simp [atTopElim]
  have im:ratIm (PadicPure.ev 0 (e+1)) (E.sections (e+1)) =
      (E.rHBd (0, 1)).step ((E.sumR:ℝ)-e) := by
    simpa [hq] using IsCoprimeInt.evalNeEqStep (p := (0, 1)) E (by rw [hq]; exact h₀) e
  have ev := PadicPure.intLeAdd d (word (e+1))
  have mul := PadicPure.degBd5 d (word e)
  have h₁:lamBinEnt (e+1+1) ≤ lamBinEnt (2*e+2) := monotone4 (by omega)
  have h₂:lamBinEnt (2*e+1) ≤ lamBinEnt (2*e+2) := monotone4 (by omega)
  rw [ArakDeg.intDefect, PadicPure.addEqEvalNe2 E h₀, im] at ev
  linarith
/-- 用log69 d E控制对数和 -/
theorem rangeBd34 (E:SuppDeg A k) (h₀:E.saMvP (0, 1))
    (s:Finset Nat.Primes) :
    ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ*Real.log ℓ ≤ log69 d E := by
  have word := finA E.toData E.fin
  have hq:atTopElim (0, 1) = ((0:ℚ), (1:ℚ)) := by simp [atTopElim]
  have lab:BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    simpa [hq] using IsCoprimeInt.oneInfty (p := (0, 1)) E (by rw [hq]; exact h₀)
  have hD := d.ioc2 (CharZeroInj.triv A) (imSubset E.toData E.fin (0, 1)) lab
  simp only [d.trivE, d.trivEqDeg] at hD
  have lhs: ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ*Real.log ℓ = ∑ e ∈ Finset.range (2*E.sumR),
      ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e+1)) (E.sections (e+1))*Real.log ℓ := by
    simp only [PadicPure.rangeA2, Finset.sum_mul]
    exact Finset.sum_comm
  have hz:0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.valNonneg4 (E.fin v)
  rw [log69, lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv:d.D (E.rHBd (0, 1)) = 0 := by simp [hD, hR]
    simp only [hSLeUniv, hR, mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  have one: ∀ e ∈ Finset.range (2*E.sumR),
      ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e+1)) (E.sections (e+1))*Real.log ℓ ≤
        (d.deg (E.sections e)-d.deg (E.sections (e+1))) +
          d.deg ((E.rHBd (0, 1)).step ((E.sumR:ℝ)-e))+4*lamBinEnt (4*E.sumR) := fun e he => by
    have step := logLeDeg2 d E h₀ s e
    have matEqPlace:lamBinEnt (2*e+2) ≤ lamBinEnt (4*E.sumR) := monotone4 (by have := Finset.mem_range.1 he; omega)
    linarith
  have steps: ∑ e ∈ Finset.range (2*E.sumR), d.deg ((E.rHBd (0, 1)).step ((E.sumR:ℝ)-e)) =
      -d.D (E.rHBd (0, 1)) := by
    rw [rangeEqIoc, hD, neg_neg]
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub', steps,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  push_cast at sum
  have gam := RedEmptyLeft.logLeDeg E d hR (e := 2*E.sumR) (by omega) ∅
  simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gam
  have top := d.nonpos _ (word 0)
  have powLeAdd := PadicPure.logBd9 hR (PadicPure.oneBd4 E hR)
  linarith
end ExpBd.PrimesStep
end
end

/- P.M80180 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.PrimesStep
open APF APF.AGG RMA
/-- 反证时用rangeA2控制有限和 -/
private theorem factorizationBd2 {A:AGG} (d:ArakDeg A) {k:ℕ} (E:SuppDeg A k) {s:ℤ}
    {u G:ℕ} (hk:2 ≤ k) (hs:s ≠ 0) (hu:(u:ℤ) ∣ s) (h₀:E.saMvP (0, 1))
    (hs':E.saMvP ((s:ℚ), 1)) (ℓ:Nat.Primes) (W:Finset ℤ) :
    ∑ a ∈ W, AddNeTopLeAdd.relOver5 ℓ ((G:ℝ)*u.factorization ℓ) ((E.rHBd (0, 1)).step a)
      ((E.rHBd ((s:ℚ), 1)).step ((a:ℝ)-G*k)) ≤ PadicPure.rangeA2 E ℓ := by
  set f:ℤ → ℝ := fun a => AddNeTopLeAdd.relOver5 ℓ ((G:ℝ)*u.factorization ℓ)
    ((E.rHBd (0, 1)).step a) ((E.rHBd ((s:ℚ), 1)).step ((a:ℝ)-G*k)) with hf
  have hI₀:BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((0:ℚ), (1:ℚ))) (by simp)
    rwa [E.toData.stepVarEq h₀] at h
  have hI₁:BinFm.IntStep (E.rHBd ((s:ℚ), 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((s:ℚ), (1:ℚ))) (by simp)
    rwa [E.toData.stepVarEq hs'] at h
  have hEBd2:(0:ℝ) ≤ G*k := by positivity
  set I:Finset ℤ := (Finset.range (2*E.sumR)).image fun j:ℕ => (E.sumR:ℤ)-j with hI
  have hout: ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR:ℤ)) with h | h
    · have hc:(a:ℝ) ≤ -(E.sumR:ℝ) := by exact_mod_cast h
      have e₀:(E.rHBd (0, 1)).step (a:ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.rHBd (0, 1)).anti hc)
      have e₁:(E.rHBd ((s:ℚ), 1)).step ((a:ℝ)-G*k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.rHBd ((s:ℚ), 1)).anti (by linarith))
      simp only [hf, AddNeTopLeAdd.relOver5, e₀,         e₁, CSys.subA]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR:(E.sumR:ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.sumR-a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc:(E.sumR:ℝ)+1 ≤ a := by exact_mod_cast hR
      have e₀:(E.rHBd (0, 1)).step (a:ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.rHBd (0, 1)).anti hc)
      simp only [hf, AddNeTopLeAdd.relOver5, e₀, AGG.subEqBot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
  have hinAux: ∀ j ∈ Finset.range (2*E.sumR),
      f ((E.sumR:ℤ)-j) ≤ A.localDefect ℓ (PadicPure.ev 0 (j+1)) (E.sections (j+1)) := by
    intro j _
    have h := relLeAdd3 E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, AddNeTopLeAdd.relOver5, AGG.toRealE]
    push_cast
    exact ENNReal.toReal_mono
      (AGG.matNe ℓ (d.summable _ _ (AGG.finA E.toData E.fin (j+1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2*E.sumR), f ((E.sumR:ℤ)-j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ PadicPure.rangeA2 E ℓ := Finset.sum_le_sum hinAux
/-- 选取a控制a₀ -/
theorem stepH23:Step10 := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f:ℤ → ℝ := fun a => AtomNonneg.logFactorization2 A u G ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s:ℚ), 1)).step ((a:ℝ)-G*k)) with hf
  have hsum: ∑ a ∈ Finset.Ioc a₀ (a₀+L), f a ≤ log69 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀+L), f a
        = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀+L),
            AddNeTopLeAdd.relOver5 ℓ ((G:ℝ)*u.factorization ℓ) ((E.rHBd (0, 1)).step a)
              ((E.rHBd ((s:ℚ), 1)).step ((a:ℝ)-G*k)) := by
          simp only [hf, AtomNonneg.logFactorization2, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, PadicPure.rangeA2 E ℓ*Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (factorizationBd2 d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ log69 d E := rangeBd34 d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀+L))
    ⟨a₀+1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L:ℝ)*f a)
    (g := fun _ => log69 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩
end ExpBd.PrimesStep
end
end

/- P.M72871 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.AtomNonneg
open APF RLat
open MeasureTheory ProbabilityTheory Set
/-- 用平方根控制gaussianReal -/
private theorem gsLeReal (a a':ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹*(a'-a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2*Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹*(a'-a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
/-- 用平方根控制两项之差 -/
private theorem sqrtIci {d b b':ℝ} (hd:0 < d) (h:b ≤ b') :
    |gsReal d b-gsReal d b'| ≤ (b'-b)/(d*Real.sqrt (2*Real.pi)) := by
  have hsetAux: ∀ c:ℝ, {z:ℝ | c ≤ d*z} = Ici (c/d) := fun c => by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have hbdAux:b/d ≤ b'/d := div_le_div_of_nonneg_right h hd.le
  have split:gaussianReal 0 1 (Ici (b/d)) =
      gaussianReal 0 1 (Ico (b/d) (b'/d))+gaussianReal 0 1 (Ici (b'/d)) := by
    rw [← Ico_union_Ici_eq_Ici hbdAux]
    exact measure_union (disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e:gsReal d b-gsReal d b' = (gaussianReal 0 1 (Ico (b/d) (b'/d))).toReal := by
    simp only [gsReal, hsetAux, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnn:0 ≤ (Real.sqrt (2*Real.pi))⁻¹*(b'/d-b/d) :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sub_nonneg.2 hbdAux)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gsLeReal _ _)).trans (le_of_eq ?_)
  field_simp
/-- 用平方根控制两项之差 -/
theorem leAbsComm2:Sqrt16 := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci hd h
/-- 用外延性，把val化为平方根 -/
theorem lawScale:GsStep := by
  intro L _ y v _ law c
  have scale:(gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v) using 2
    · simp
    · ext
      simp
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    gsReal]
  rfl
/-- 用平方根控制rkDist -/
theorem lawSqrt3:GsDist2 := by
  intro L _ x w v e r b hvAux hr law hd
  have hsvAux:0 < Real.sqrt (v:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hvAux)
  have hvalAux := lawScale L w v hvAux law
  have e1:Real.sqrt (2*Real.pi*v) = Real.sqrt v*Real.sqrt (2*Real.pi) := by
    rw [mul_comm (2*Real.pi), Real.sqrt_mul v.coe_nonneg]
  have completionE: ∀ a:ℝ, rel (w.step (a-r)) (w.step a) ≤ r/Real.sqrt (2*Real.pi*v) := by
    intro a
    rw [rel, inf_eq_right.2 (w.anti (by linarith)), hvalAux, hvalAux, e1]
    have h := leAbsComm2 (Real.sqrt v) (a-r) a hsvAux
    rw [show a-r-a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have trBd2: ∀ (p q:L2F L) (a:ℝ), dist p q ≤ e →
      rel (p.step a) (q.step (a-r)) ≤ (e/r)^2 := by
    intro p q a h
    have c := L2F.relLeDist p q a hr
    have h2:dist p q^2 ≤ e^2 := pow_le_pow_left₀ dist_nonneg h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 := (relBd2 _ (w.step (b-r)) _).trans (add_le_add (trBd2 x w b hd) (completionE b))
  have t := relBd2 (w.step b) (w.step (b+r)) (x.step b)
  have c2 := trBd2 w x (b+r) (by rwa [dist_comm])
  have g2 := completionE (b+r)
  rw [add_sub_cancel_right] at c2 g2
  rw [rel2, mul_div_assoc]
  linarith
/-- 用平方根控制rkDist -/
theorem lawLawSqrt:PrimesRes3 :=
  fun A P y w v e r b hvAux hr law hd =>
    lawSqrt3 _ (A.reduceFil P y) w v e r b hvAux hr law hd
end ExpBd.AtomNonneg
end
end

/- P.M33969 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.PrimesStep
open APF APF.AGG RMA
/-- 逐点，把b化为A.grpPrimes -/
private theorem stepIocEq3 {A:AGG} (q:Nat.Primes) (T:A.M.Sub Unit) {n:A.X q}
    (hn:(A.pl q).intE n = 0):(A.pl q).b (L2F.ofLatEl T) n = A.grpPrimes q T n := by
  have e:(fun a => A.grpPrimes q ((L2F.ofLatEl T).step a) n) =
      (Set.Ioc 0 1).indicator fun _ => A.grpPrimes q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop T h₀, subEqZero4 q hn,
        Set.indicator_of_notMem fun (h:a ∈ Set.Ioc (0:ℝ) 1) => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 T h₁, subEqZero5 q n,
        Set.indicator_of_notMem fun (h:a ∈ Set.Ioc (0:ℝ) 1) => h.2.not_gt h₁]
  have fin:(Set.range (L2F.ofLatEl T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥}:Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [L2F.stepEqTop T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [L2F.stepEqS T h₀ h₁]
    · simp [L2F.stepEqBot3 T h₁]
  rw [stepE5 q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp
/-- 改写得(A.pl q).b 0 n=0 -/
private theorem valEqZero1066 {A:AGG} (q:Nat.Primes) (n:A.X q):(A.pl q).b 0 n = 0 := by
  have h := (A.pl q).natAbsEqMul 0 0 (0:A.M.F) n
  rwa [L2F.natAbsEqX, RMA.zero_smul', NNReal.coe_zero, zero_mul] at h
/-- 由valEqZero1066推得hnPolyLog -/
theorem hnPolyLog:PrimesInt5 := by
  intro A d q n n' hn hn'
  have diffExp:0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := CSys.ClCmp.distUnit (T := (A.pl q).T) (A.isPurerank q T).1 n n'
    simp only [degLog, grpPrimes]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg diffExp]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL y 0).2.2.2.2 n n' hn hn'
    rw [valEqZero1066, valEqZero1066, sub_zero, sub_zero, L2F.valEqZero42] at h
    simp only [log34]
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg diffExp, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL (L2F.ofLatEl S) (L2F.ofLatEl T)).2.2.2.2 n L2Pt.o hn (A.pl q).intEqZero
    rw [(A.pl q).valEqZero16, (A.pl q).valEqZero16, sub_zero, sub_zero, stepIocEq3 q S hn,
      stepIocEq3 q T hn] at h
    have hc:dist (L2F.ofLatEl S).negShift (L2F.ofLatEl T).negShift ≤ √(RLat.rkDist S T) := by
      refine (L2F.distBd2 (A.pl q).totalRank_eq_one _ _).trans_eq ?_
      rw [← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.valNonneg4 hy
    have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl q).distBd13 y n)) diffExp
    simp only [log34]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).matEqDist y w).1 diffExp
    simp only [log34]
    linarith
/-- 用对数控制log34 -/
theorem logNonneg3:PrimesInt9 := by
  intro A d q n hn
  have diffExp:0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR xEqZero sr8 hy hz => ?_⟩
  · have hD := d.natAbsEqMul2 c 0 (L2F.ofLatEl T)
    have hb := (A.pl q).natAbsEqMul c 0 (L2F.ofLatEl T) n
    rw [L2F.natAbsEqX] at hD hb
    simp only [log34, degLog, hD, hb, d.degE, stepIocEq3 q T hn]
    ring
  · have hy':StepLog y 1 R := suppMonomialIff.2 hy
    have hz':StepLog z 1 R := suppMonomialIff.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) xEqZero sr8 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.scalarBd3 one_pos xEqZero sr8 hy' hz' q n hn) diffExp
    have part := (d.summGtLog2 one_pos xEqZero sr8 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [ArakDeg.primesLog] at box
    simp only [mul_add, mul_sub] at col
    simp only [log34]
    linarith
end ExpBd.PrimesStep
end
end

/- P.M60654 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomNonneg
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 推出val (A.red P U)=val U -/
private theorem red13 (A:AGG) (P:Nat.Primes) (U:A.M.Sub Unit) :
    val (A.red P U) = val U :=
  A.rank_red P U
/-- 用A.locJoinDefect控制差 -/
private theorem redBd4 (A:AGG) (d:ArakDeg A) (P:Nat.Primes)
    {U U':A.M.Sub Unit} (h:A.StepGen U) (h':A.StepGen U') :
    val (A.red P (U ⊔ U'))-val (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' := by
  have fin := AGG.matNe P
    (d.summable (Matrix.fromCols (1:Matrix Unit Unit ℤ) 1) _ (AGG.smsSubmodules h h'))
  have cast: ∀ (K:Type) [CommRing K],
      matZ K (Matrix.fromCols (1:Matrix Unit Unit ℤ) (1:Matrix Unit Unit ℤ)) =
        Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.map_red_le_and_rel_le P (Matrix.fromCols (1:Matrix Unit Unit ℤ) 1) (AGG.dirSp U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FMS.relEqSub le, ← AGG.toRealE, ← AGG.mat86] at bound
  simpa only [AGG.dirSp, cast, A.red_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS,
    FMS.subCardEq] using bound
/-- A.locJoinDefect同时作上界 -/
theorem bdRedBd2:PrimesSub23 := by
  intro A d P U U' h h'
  have bound := redBd4 A d P h h'
  rw [supInfCommEq, subE3 ((A.red P).mono.le_map_sup U U'),
    subE3 ((A.red P).mono.map_inf_le U U')]
  have := val_sup_add_val_inf U U'
  have := val_sup_add_val_inf (A.red P U) (A.red P U')
  simp only [red13] at *
  constructor <;> linarith
/-- 改写证证rkDist对并次可加 -/
private theorem addBd39 {L:Type*} [Lattice L] [RLat L] (a a' b b':L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b+rkDist a' b' := by
  have := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at this
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']
/-- 改写证证rkDist对交次可加 -/
private theorem addBd31 {L:Type*} [Lattice L] [RLat L] (a a' b b':L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b+rkDist a' b' := by
  have := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at this
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']
/-- 对x归纳得A.StepGen (x.eval f) -/
private theorem evalLeLevel (A:AGG) {α:Type} (f:α → A.M.Sub Unit) (x:sm6 α)
    (hx:x.ForAllA fun a => A.StepGen (f a)):A.StepGen (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ihx ihy => exact AGG.smsSup (ihx hx.1) (ihy hx.2)
  | inf x y ihx ihy => exact AGG.smsInf (ihx hx.1) (ihy hx.2)
/-- 归纳时用和控制rkDist -/
theorem atomSm:PrimesSub19 := by
  intro A d P α f V x hx
  induction x with
  | atom a => simp [sm6.eval, sm464, sm298]
  | sup x y ihx ihy =>
    have e := (bdRedBd2 A d P _ _ (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)).1
    simp only [sm6.eval, sm464, sm298]
    linarith [ihx hx.1, ihy hx.2, addBd39 (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), relBd4 (A.red P (x.eval f ⊔ y.eval f))
      (A.red P (x.eval f) ⊔ A.red P (y.eval f)) (x.eval V ⊔ y.eval V)]
  | inf x y ihx ihy =>
    have e := (bdRedBd2 A d P _ _ (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)).2
    simp only [sm6.eval, sm464, sm298]
    linarith [ihx hx.1, ihy hx.2, addBd31 (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), relBd4 (A.red P (x.eval f ⊓ y.eval f))
      (A.red P (x.eval f) ⊓ A.red P (y.eval f)) (x.eval V ⊓ y.eval V)]
/-- 选取有限集控制B.card -/
theorem expNonposSm:SubSm3 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := expNonpos A d α f D η x hx hη
  exact ⟨B, hB, fun P logHt8 V => (atomSm A d P α f V x (hx.mono fun _ h => h.1)).trans
    (add_le_add le_rfl (hP P logHt8))⟩
end ExpBd.AtomNonneg
end
end

/- P.M71080 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.PrimesStep
open APF APF.AGG RMA
section appA7
variable {T:CSys} {Γ:Type} [Group Γ] (a:T.Action Γ) (g:Γ)
/-- 逐点证作用保持limTop2 -/
private theorem app41 {S n:T.Sub Unit} (hS:S ∈ T.C Unit) (hn:n ∈ T.C Unit) :
    T.limTop2 (a.app g S) (a.app g n) = T.limTop2 S n := by
  unfold CSys.limTop2 CSys.comapNe
  congr 1
  funext φ
  simp only [SMS.Sub.nId]
  have hp := T.scaleC (-φ) _ hS
  have hi := (T.C Unit).inf_mem hn hp
  rw [← a.scale g (-φ) S hS, ← a.degLeN g hn hp, a.rel g _ hi _ hS, a.rel g _ hS _ hi]
/-- 构造s.sup所需见证 -/
private theorem supEqApp2 {α:Type} (s:Finset α) (f:α → T.Sub Unit)
    (hf: ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(a.numEqOne g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩
/-- 展开证整理subA与app的次序 -/
private theorem app60 (φ:ℝ) {S:T.Sub Unit} (hS:S ∈ T.C Unit) :
    T.subA φ (a.app g S) = a.app g (T.subA φ S) := by
  unfold CSys.subA
  rw [a.sup g _ hS _ (T.scaleC _ _ CSys.hSSIdMem), a.app8]
end appA7
/-- A.realize属于(A.pl q).T.C Unit -/
private theorem mvPNeIsHom (A:AGG) (q:Nat.Primes) (S:A.M.Sub Unit) :
    A.realize q S ∈ (A.pl q).T.C Unit :=
  (A.isPurerank q S).1.1
/-- 展开核对A.grpPrimes的等式 -/
private theorem unfoldAppEq3 (A:AGG) (q:Nat.Primes) (g:renamingGroup MAI) (n:A.X q)
    (S:A.M.Sub Unit):A.grpPrimes q (sub99 A g S) (g • n) = A.grpPrimes q S n := by
  unfold AGG.grpPrimes sub99
  rw [← A.localAct_realize q g Unit S]
  exact app41 (A.localAct q) g (mvPNeIsHom A q S) ((A.pl q).T.L_le_C Unit n.pt.2)
/-- 逐点核对A.scalarIm的等式 -/
private theorem scalarIm14 (A:AGG) (q:Nat.Primes) (g:renamingGroup MAI) (y z:A.M.F) :
    A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z := by
  unfold AGG.scalarIm
  refine congrArg (fun f:ℝ → ℝ => ∫ x, f x) ?_
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toGsGeo.sgAbsEq2]
  simp only [GsGeo.stepEqAct, ← map_inf, ← A.localAct_realize q g Unit]
  have h := supEqApp2 (A.localAct q) g s (fun a => A.realize q (y.step a ⊓ z.step (c-a)))
    fun _ => mvPNeIsHom A q _
  rw [h.1, (A.localAct q).rel g _ (mvPNeIsHom A q _) _ h.2]
/-- 由degLog推得degAct -/
theorem degAct:PrimesEquiv4 := by
  intro A d q g n
  refine ⟨unfoldAppEq3 A q g n, fun S hS => ?_, fun y hy => ?_, scalarIm14 A q g⟩
  · rw [degLog, degLog, unfoldAppEq3, sub99, d.act g S hS]
  · rw [log34, log34, d.actAbsEq g hy, (A.placeEq q g y y n).2]
/-- 展开核对relOver5的等式 -/
private theorem hUOverEq (A:AGG) (ℓ:Nat.Primes) (g:renamingGroup MAI) (φ:ℝ)
    (U U':A.M.Sub Unit) :
    AddNeTopLeAdd.relOver5 ℓ φ (sub99 A g U) (sub99 A g U') =
      AddNeTopLeAdd.relOver5 ℓ φ U U' := by
  have hU' := mvPNeIsHom A ℓ U'
  have hW:(A.pl ℓ).T.subA φ (A.realize ℓ U') ∈ (A.pl ℓ).T.C Unit :=
    ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.scaleC _ _ CSys.hSSIdMem)
  unfold AddNeTopLeAdd.relOver5 sub99
  rw [← A.localAct_realize ℓ g Unit U, ← A.localAct_realize ℓ g Unit U', app60 (A.localAct ℓ) g φ hU',
    (A.localAct ℓ).rel g _ (mvPNeIsHom A ℓ U) _ hW]
/-- 由hUOverEq推得sumCongr2 -/
theorem sumCongr2:SgEquivSub2 := fun A g m φ U U' =>
  Finset.sum_congr rfl fun ℓ _ => by rw [hUOverEq]
end ExpBd.PrimesStep
end
end

/- P.M22911 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomNonneg
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 将Real.log m*φ*r展开为对数和 -/
theorem log138 (m:ℕ) (φ r:ℝ) :
    Real.log m*φ*r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ*(φ*m.factorization ℓ*r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p:ℕ => Real.log p*(φ*m.factorization p*r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
/-- 逐项比较证明logBd371 -/
theorem logBd371 {s:Finset Nat.Primes} {f f':Nat.Primes → ℝ}
    (h: ∀ ℓ, f ℓ ≤ f' ℓ): ∑ ℓ ∈ s, Real.log ℓ*f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ*f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
/-- 推出0≤φ*m.factorization ℓ -/
theorem factorizationNonneg2 {m:ℕ} {φ:ℝ} (hφ:0 ≤ φ) (ℓ:Nat.Primes) :
    0 ≤ φ*m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
/-- 改写核对φ条件 -/
theorem sumNonnegNonneg:SubFactorization2 := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [log138]
  exact logBd371 fun ℓ =>
    AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg2 hφ ℓ) U U'
/-- 化简估计和的下界 -/
theorem logDistrib:SubFactorization := by
  intro A m φ U U' hGt_10 hφ
  simp only [logFactorization2, ← Finset.sum_add_distrib, ← mul_add]
  exact logBd371 fun ℓ =>
    AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg2 hφ ℓ) U U' hGt_10
end ExpBd.AtomNonneg
end
end

/- P.M48787 -/
section
noncomputable section
namespace ExpBd.AtomNonneg
/-- 构造SubFactorization2所需见证 -/
theorem atomNonpos:Sqrt5 :=
  ⟨sumNonnegNonneg, logDistrib, hUDegBd, atomExp,
    logPos4, filterSubset, expNonpos, bdRedBd2, atomSm,
    expNonposSm, leAbsComm2, lawScale, lawSqrt3,
    lawLawSqrt⟩
end ExpBd.AtomNonneg
end
end

/- P.M87996 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExpBd.PrimesStep
open APF APF.AGG RMA
open APF.Ultralimits.IndepH (valEqZero7)
/-- 用log60控制对数和 -/
private theorem logBd626 {A:AGG} (d:ArakDeg A) (q:Nat.Primes)
    {U U':A.M.Sub Unit} (hU:A.StepGen U) (hU':A.StepGen U') {s:Finset Nat.Primes} (hs:q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ*A.locJoinDefect ℓ U U' ≤ log60 A q U U' := by
  have h: ∑ ℓ ∈ insert q s, Real.log ℓ*A.locJoinDefect ℓ U U' ≤ AtomNonneg.primesLog4 A U U' :=
    (AddNeTopLeAdd.summGtLog3 d hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold log60
  linarith
/-- 推出q∉valEqZero7 m -/
private theorem qNotMem2 {q:Nat.Primes} {m:ℕ} (h: ¬ (q:ℕ) ∣ m):q ∉ valEqZero7 m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))
/-- 用对数和控制对数 -/
private theorem logBd231 {A:AGG} (d:ArakDeg A) {m:ℕ} {φ:ℝ} (hφ:0 ≤ φ)
    {U U':A.M.Sub Unit} (hU:A.StepGen U) (hU':A.StepGen U') :
    Real.log m*φ*RLat.rel U U'-AtomNonneg.logFactorization2 A m φ U U' ≤
      ∑ ℓ ∈ valEqZero7 m, Real.log ℓ*A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', AtomNonneg.log138]
  simp only [AtomNonneg.logFactorization2, ← Finset.sum_add_distrib, ← mul_add]
  exact AtomNonneg.logBd371 fun ℓ =>
    AddNeTopLeAdd.relLeAdd ℓ d (AtomNonneg.factorizationNonneg2 hφ ℓ) hU hU'
/-- 由card_unit推得finCl -/
theorem finCl:PrimesSub3 := by
  intro A d q n S T hS hT
  refine ⟨by simpa using logBd626 d q hS hT (Finset.notMem_empty q), ?_⟩
  have hdegAux := d.degBd hS hT
  have hb := mul_le_mul_of_nonneg_left (AGG.addBd86 q d hS hT n) (Real.log_natCast_nonneg q)
  simp only [Fintype.card_unit, Nat.cast_one] at hdegAux
  unfold degLog log60 AtomNonneg.primesLog4
  linarith
/-- 用log60控制对数和 -/
theorem hULogBd:PrimesSub20 := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact AtomNonneg.logBd371 fun ℓ =>
      have hHbmax_3 := AtomNonneg.factorizationNonneg2 hφ ℓ
      have hle':φ*_ ≤ φ'*_ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      ENNReal.toReal_mono (AddNeTopLeAdd.relNe4 (A.isPurerank ℓ U).1.2.1 (hHbmax_3.trans hle') _)
        ((A.pl ℓ).T.relBd _ (StrictSupLeSupRight.shiftMonotoneLe hle' _))
  · have hs := logBd626 d q hU hU' (qNotMem2 hq)
    have hHbmax_3 := AtomNonneg.factorizationNonneg2 (m := m) hφ
    have hsup:AtomNonneg.logFactorization2 A m φ (U ⊔ U') V ≤ AtomNonneg.logFactorization2 A m φ U V +
        AtomNonneg.logFactorization2 A m φ U' V +
        ∑ ℓ ∈ valEqZero7 m, Real.log ℓ*A.locJoinDefect ℓ U U' := by
      simp only [AtomNonneg.logFactorization2, ← Finset.sum_add_distrib, ← mul_add]
      exact AtomNonneg.logBd371
          fun ℓ => AddNeTopLeAdd.addBd76 ℓ d (hHbmax_3 ℓ) hU hU' V
    have hinf:AtomNonneg.logFactorization2 A m φ V (U ⊓ U') ≤ AtomNonneg.logFactorization2 A m φ V U +
        AtomNonneg.logFactorization2 A m φ V U' +
        ∑ ℓ ∈ valEqZero7 m, Real.log ℓ*A.locJoinDefect ℓ U U' := by
      simp only [AtomNonneg.logFactorization2, ← Finset.sum_add_distrib, ← mul_add]
      exact AtomNonneg.logBd371
          fun ℓ => AddNeTopLeAdd.addBd75 ℓ d (hHbmax_3 ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjointSpan:Set.PairwiseDisjoint (Finset.univ:Finset ι) fun f => valEqZero7 (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ hDecE =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 hDecE)
    have hq':q ∉ Finset.univ.biUnion fun f => valEqZero7 (m f) := by
      simpa using fun f => qNotMem2 (hq f)
    refine (Finset.sum_le_sum fun f _ => logBd231 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjointSpan]
    exact logBd626 d q hU hU' hq'
end ExpBd.PrimesStep
end
end

/- P.M10438 -/
section
open scoped NNReal
open Filter Topology
noncomputable section
namespace ExpBd.PrimesStep
open APF APF.AGG RMA CAT0 ExpBd.NegRev
/-- 线性组合证清分母得d^2≤2*c -/
private theorem powLeMul72 {r c N a b D d:ℝ} (hr:0 < r) (hc:0 ≤ c)
    (hN:1 ≤ N) (card126:c ≤ N*r^2) (ha0:0 ≤ a) (ha:a ≤ r) (hb0Aux:0 ≤ b)
    (hb:b ≤ (N-1)*r) (hD:N*r^2-c ≤ r*D)
    (hcmp:d^2 ≤ (1-1/N)*a^2+1/N*b^2-1/N*(1-1/N)*D^2) :
    d^2 ≤ 2*c := by
  have inlInr:0 < N := by linarith
  have ht0Aux:0 ≤ 1/N := by positivity
  have hs:0 ≤ 1-1/N := by rw [sub_nonneg, div_le_one inlInr]; exact hN
  have hDl:N*r-c/r ≤ D := by
    have h:N*r-D ≤ c/r := by rw [le_div_iff₀ hr]; nlinarith
    linarith
  have hMulEqSubNonneg:0 ≤ N*r-c/r := by rw [sub_nonneg, div_le_iff₀ hr]; nlinarith
  have hD2Aux := pow_le_pow_left₀ hMulEqSubNonneg hDl 2
  have ha2Aux := pow_le_pow_left₀ ha0 ha 2
  have hb2 := pow_le_pow_left₀ hb0Aux hb 2
  have key:(1-1/N)*r^2+1/N*((N-1)*r)^2
      - 1/N*(1-1/N)*(N*r-c/r)^2 =
        (1-1/N)*(2*c-1/N*(c^2/r^2)) := by
    field_simp
    ring
  have hq:0 ≤ 1/N*(c^2/r^2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left ha2Aux hs
  have h2 := mul_le_mul_of_nonneg_left hb2 ht0Aux
  have h3 := mul_le_mul_of_nonneg_left hD2Aux (mul_nonneg ht0Aux hs)
  have h4:(1-1/N)*(2*c-1/N*(c^2/r^2)) ≤ (1-1/N)*(2*c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith
/-- 清分母得W*B≤N*W^2+I+T^2/(2*N) -/
private theorem mulLePow26 {W B I T N:ℝ} (hN:0 < N)
    (h:B^2 = (N*W)^2+T^2+2*(N*I)):W*B ≤ N*W^2+I+T^2/(2*N) := by
  refine le_of_mul_le_mul_left ?_ hN
  have e:N*(T^2/(2*N)) = T^2/2 := by field_simp
  rw [mul_add, mul_add, e]
  nlinarith [sq_nonneg (N*W-B)]
section PlaceA
variable {𝔏:Type} [CRL 𝔏] (v:GeoPlace 𝔏)
/-- 用积控制两项之差 -/
private theorem subLeDist10 (y:L2F 𝔏) (n n':v.T.toLatSys.X) :
    |v.b y n-v.b y n'| ≤ radius y.negShift*dist n n' :=
  (v.intgIdL y y).2.2.1.subLeDist11 n n'
/-- 用半径控制距离 -/
private theorem distBd93 (x Θ:L2F 𝔏):dist (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x) ≤ radius Θ.negShift := by
  refine (v.intgIdL _ _).1.trans_eq ?_
  rw [← addNegRevEq2, dist_comm, dist4]
/-- 用v.b控制和 -/
private theorem matBd52 (x Θ T:L2F 𝔏) :
    v.b T (v.isUnitIffEval x)+cPair T.negShift Θ.negShift-radius T.negShift * √(2*(v.b Θ (v.isUnitIffEval x)-cPair x.negShift Θ.negShift)) ≤
      v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) := by
  set r := radius Θ.negShift with aevalCoeff_6
  set c := v.b Θ (v.isUnitIffEval x)-cPair x.negShift Θ.negShift
  have hc:0 ≤ c := by
    have := (v.matEqDist Θ x).1
    rw [matE] at this
    linarith
  have hT0Aux:0 ≤ radius T.negShift := dist_nonneg
  have h01Aux := distBd93 v x Θ
  have hCoeNatCast_3 := subLeDist10 v T (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x)
  have hCoeNatCast := matLeMul T.negShift Θ.negShift
  rw [← aevalCoeff_6] at h01Aux hCoeNatCast
  rcases (show (0:ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at h01Aux hCoeNatCast
    rw [le_antisymm h01Aux dist_nonneg, mul_zero] at hCoeNatCast_3
    rw [mul_zero] at hCoeNatCast
    have := abs_le.1 hCoeNatCast_3
    have := abs_le.1 hCoeNatCast
    have:0 ≤ radius T.negShift * √(2*c) := mul_nonneg hT0Aux (Real.sqrt_nonneg _)
    linarith
  set K := v.b T (v.isUnitIffEval x)-cPair T.negShift x.negShift
  have bound: ∀ N:ℕ, 1 ≤ (N:ℝ) → c ≤ N*r^2 →
      v.b T (v.isUnitIffEval x)+cPair T.negShift Θ.negShift-radius T.negShift * √(2*c)-K/N ≤ v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) := by
    intro N hN card126
    have inlInr:(0:ℝ) < N := by linarith
    set p₀ := v.isUnitIffEval x
    set p₁ := v.isUnitIffEval (APF.RMA.box x Θ)
    set filterIdentity := v.isUnitIffEval (APF.RMA.box x ((N:ℝ≥0) • Θ))
    have hCoeNatCast_2:(APF.RMA.box x ((N:ℝ≥0) • Θ)).negShift = (APF.RMA.box x.negShift ((N:ℝ≥0) • Θ.negShift)) := by
      rw [← addNegRevEq2, L2F.eqNeSimpEq]
    have ht:(1/N:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one inlInr]; exact hN⟩
    set m := geodesicPt p₀ filterIdentity (1/N)
    have hLogEqBy_13:dist p₁ filterIdentity ≤ (N-1)*r := by
      refine (v.intgIdL _ _).1.trans ?_
      rw [hCoeNatCast_2, ← addNegRevEq2]
      refine (distBd _ _ _ _).trans ?_
      have mvPEqLam:dist Θ.negShift ((N:ℝ≥0) • Θ.negShift) = radius Θ.negShift*((N:ℝ)-1) := by
        have h := mulMatGe Θ.negShift 1 (N:ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, mvPEqLam, mul_comm]
    have hSqrtEqBy:cPair Θ.negShift x.negShift+N*r^2 ≤ v.b Θ filterIdentity := by
      refine le_trans ?_ (v.matEqDist Θ _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, matEqPow, NNReal.coe_natCast]
    have hLtOfLeOfLt2:N*r^2-c ≤ r*dist p₀ filterIdentity := by
      have := abs_le.1 (subLeDist10 v Θ filterIdentity p₀)
      rw [matE] at hSqrtEqBy
      rw [dist_comm]
      linarith
    have hm:dist p₁ m ≤ √(2*c) := Real.le_sqrt_of_sq_le <|
      powLeMul72 hr hc hN card126 dist_nonneg h01Aux dist_nonneg hLogEqBy_13 hLtOfLeOfLt2
        (distle p₀ filterIdentity p₁ ht)
    have mat170 := v.distZero T p₀ filterIdentity (1/N) ht
    have hadmAux:cPair T.negShift x.negShift+N*cPair T.negShift Θ.negShift ≤ v.b T filterIdentity := by
      refine le_trans ?_ (v.matEqDist T _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, NNReal.coe_natCast]
    have hlip := abs_le.1 (subLeDist10 v T m p₁)
    have hMulLeT:radius T.negShift*dist m p₁ ≤ radius T.negShift * √(2*c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm hT0Aux
    have hMulLeNonnegLeft14 := mul_le_mul_of_nonneg_left hadmAux ht.1
    have e1:1/N*(cPair T.negShift x.negShift+N*cPair T.negShift Θ.negShift) =
        cPair T.negShift x.negShift/N+cPair T.negShift Θ.negShift := by
      field_simp
    have e2:K/N = 1/N*v.b T p₀-cPair T.negShift x.negShift/N := by simp only [K]; ring
    rw [e1] at hMulLeNonnegLeft14
    rw [e2]
    linarith
  have lim:Tendsto (fun N:ℕ ↦ v.b T (v.isUnitIffEval x)+cPair T.negShift Θ.negShift-radius T.negShift * √(2*c)-K/N)
      atTop (𝓝 (v.b T (v.isUnitIffEval x)+cPair T.negShift Θ.negShift-radius T.negShift * √(2*c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c/r^2))
  refine eventually_atTop.2 ⟨N₀, fun N hN ↦ ?_⟩
  have hN':(N₀:ℝ) ≤ N := by exact_mod_cast hN
  refine bound N (by linarith [le_max_left 1 (c/r^2)]) ?_
  have h := (le_max_right 1 (c/r^2)).trans (hN₀.trans hN')
  rwa [div_le_iff₀ (by positivity)] at h
end PlaceA
/-- 用b控制和 -/
theorem matBd148:PrimesMat12 := fun A q x Θ T ↦ matBd52 (A.pl q) x Θ T
/-- 以乘m的积约束matMonomial -/
theorem smHN4:PrimesMonomial8 := by
  intro A d q w Θ R N m sm37 hMvP24 hw hΘ hN
  have hN':(0:ℝ) < N := by exact_mod_cast hN
  have hvol:(A.pl q).intE ((A.pl q).isUnitIffEval (m • w)) = 0 :=
    ((A.pl q).intgIdL (m • w) (m • w)).2.1
  have toSm3:StepLog ((N:ℝ≥0) • w) 1 ((N*R:ℕ):ℝ) :=
    suppMonomialIff.2 (by simpa using hw.smul N)
  have mΘ:StepLog Θ 1 ((N*R:ℕ):ℝ) :=
    (suppMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.scalarBd3 one_pos (sm37.smul _) hMvP24 toSm3 mΘ q _ hvol
  have h1 := ((A.pl q).matEqDist ((N:ℝ≥0) • w) (m • w)).1
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, matEqPow] at h1
  have h2 := (abs_le.1 ((A.pl q).distBd13 (APF.RMA.box ((N:ℝ≥0) • w) Θ) ((A.pl q).isUnitIffEval (m • w)))).2
  rw [(A.pl q).dist5, L2F.eqNeSimpEq, val3] at h2
  have h3 := (A.pl q).natAbsEqMul m 0 Θ ((A.pl q).isUnitIffEval (m • w))
  rw [L2F.natAbsEqX] at h3
  have hsq := powEqMat ((N:ℝ≥0) • w.negShift) Θ.negShift
  rw [← L2F.eqNeSimpEq, addNegRevEq2, L2F.eqNeSimpEq, val3, mat4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatE28 := mulLePow26 (W := radius w.negShift) (B := radius (APF.RMA.box ((N:ℝ≥0) • w) Θ).negShift)
    (I := cPair w.negShift Θ.negShift) (T := radius Θ.negShift) hN' hsq
  unfold matMonomial
  rw [h3, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9]
  have hm:(0:ℝ) ≤ m := m.2
  have hb:(A.pl q).b Θ ((A.pl q).isUnitIffEval (m • w)) ≤ A.scalarIm q ((N:ℝ≥0) • w) Θ
      + m*radius w.negShift*radius (APF.RMA.box ((N:ℝ≥0) • w) Θ).negShift-N*m*radius w.negShift^2 := by
    nlinarith
  have hm2Aux := mul_le_mul_of_nonneg_left hMatE28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e:(m:ℝ)*(m*radius Θ.negShift^2/(2*N)) = m*m*(radius Θ.negShift^2/(2*N)) := by ring
  rw [mul_add, e]
  linarith
end ExpBd.PrimesStep
end
end

/- P.M44023 -/
section
namespace ExpBd.PrimesStep
/-- 构造StepLipschitz所需见证 -/
theorem sumBd:StepLipschitz :=
  ⟨stepH23, degAct, hnPolyLog, logNonneg3, finCl,
    stepDeg, hULogBd, sumCongr2, matBd148, smHN4⟩
end ExpBd.PrimesStep
end

/- P.M22662 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGeo.ResGG p} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
/-- 验证素数误差的SmOnePt -/
theorem sumMem5 (𝒥:ResGeo.ExpSr W n η Λ) (l:ℝ≥0) (hη:0 < η ∧ η < 1/4) (hl: ∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) :
    SmOnePt (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x^2*ResGeo.winMass η) (∑ x ∈ Λ, ResGeo.lo η x*ResGeo.winMass η) l :=
  CombToNNRealThry.lam3 𝒥 l hη hl
end APF.Ultralimits
end
end

/- P.M48730 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
open RMA
/-- 推出Loc (ResGeo.sm60 z 0) -/
theorem loc9 (z:ℝ):Loc (ResGeo.sm60 z 0) := ⟨_, ResGeo.dependsSm z 0⟩
/-- 用外延性证fderivEqAdd非正 -/
theorem mesNonpos {z:ℝ} (hz:0 ≤ z):fderivEqAdd (prodMes.map (ResGeo.sm60 z 0)) (mes4 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := ResGeo.sm83 (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep:DependsOn (fun ω => ResGeo.sm60 z 0 ω ∈ S) (I:Set MAI) := fun ω ω' e => by
    simp only [ResGeo.dependsIffInr.2 hI e]
  have card:((ArHeights6.box z).card:ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [ArHeights6.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter:(ArHeights6.box z:Set ℤ) ∩ S = ((ArHeights6.box z).filter (· ∈ S):Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (msA (loc9 z)) MeasurableSet.of_discrete, ArHeights6.mesEqUnif,
    unifEqNcard (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← ResGeo.smUnivEq dep] at this
  simpa [eventProb, ArHeights6.box, Set.preimage] using this
/-- 选取函数E控制eventProb -/
theorem zLeExp (z:ℝ) (q:ℕ) [NeZero q]: ∃ E:Unit → MSS → ZMod q, (LocU fun ω α => E α ω) ∧
    (0 ≤ z → (eventProb fun ω => ∃ α, E α ω ≠ (ResGeo.sm60 z 0 ω:ZMod q)) ≤ 2*q/Real.exp z) := by
  have hq:1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbMeasMeas (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := IdxDiscrete.zLeMes (q := q) (Z := fun _:Unit => ResGeo.sm60 z 0) fun _ => loc9 z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [IdxDiscrete.mes26 (Z := fun ω => ResGeo.sm60 z 0 ω % (q:ℤ)) ((loc9 z).comp (· % (q:ℤ)))]
  refine (addBd17 _ ((mes4 z).map (· % (q:ℤ))) _).trans ?_
  linarith [IdxDiscrete.discreteSpaceLe (loc9 z) (· % (q:ℤ)) (mes4 z), mesNonpos hz, mesLeExp z hq]
/-- 取srMem为(Real.log J)⁻¹^2 -/
abbrev srMem (J:ℝ):ℝ := (Real.log J)⁻¹^2
/-- 多项式估算得0<srMem J<1/4 -/
theorem valNonneg19 {J:ℝ} (h:3 ≤ Real.log J):0 < srMem J ∧ srMem J < 1/4 := by
  refine ⟨by positivity, ?_⟩
  rw [srMem, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
/-- 用基数定义idealNeZero -/
abbrev idealNeZero (J:ℝ):ℕ := ((Finset.Icc ⌈J^10⌉₊ ⌊2*J^10⌋₊).filter Nat.Prime).card
/-- 定义PrimesCarrier -/
abbrev PrimesCarrier (A:AGG) (n:ℕ) (J:ℝ) (Λ:Finset ℝ):Type 1 :=
  ∀ p:Nat.Primes, J^10 ≤ (p:ℕ) → (p:ℕ) ≤ 2*J^10 → ResGeo.ExpSr (p := p) (A.res p) n (srMem J) Λ
variable {A:AGG} (d:ArakDeg A) {n:ℕ} {J:ℝ} {Λ:Finset ℝ} (𝒥:PrimesCarrier A n J Λ)
open Classical in
/-- 用积控制距离 -/
def RedFun (C:ℕ) (l:Λ) (j:Fin n) (z:ℝ) (L:MSS → ℤ) (y:A.M.F) (suppLeLog:Finset ℕ):Prop :=
  A.IsFinGenerated y ∧ y.mom1 = 0 ∧ y.step (Real.log J+2) = ⊥ ∧ y.step (-(Real.log J+2)) = ⊤ ∧
    d.D y ≤ (1+3 / √(Real.log J))*(j+1)*ResGeo.lo (srMem J) l*ResGeo.winMass (srMem J)*z+Real.log J^C ∧
    (suppLeLog.card:ℝ) ≤ (Real.log J)⁻¹^5*idealNeZero J ∧
    ∀ (p:Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E:MSS → ZMod ((p:ℕ)^n)) (I:Finset MAI), LocU E →
      SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I → ResGeo.sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹^4 →
      dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _:Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2*(Real.log J)⁻¹^5
/-- 用有限和定义zilberHeights -/
abbrev zilberHeights (J:ℝ) (Λ:Finset ℝ):ℝ := ∑ l ∈ Λ, ResGeo.lo (srMem J) l^2*ResGeo.winMass (srMem J)
/-- 用有限和定义srMem3 -/
abbrev srMem3 (J:ℝ) (Λ:Finset ℝ):ℝ := ∑ l ∈ Λ, ResGeo.lo (srMem J) l*ResGeo.winMass (srMem J)
/-- 要求PrimesResErr含largeAux及mem -/
structure PrimesResErr (b C:ℕ) (J:ℝ) (Λ:Finset ℝ) (ζ: ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n):Prop where
  largeAux:3 ≤ Real.log J
  mem: ∀ l ∈ Λ, 0 < l ∧ ResGeo.hiEnd (srMem J) l ≤ Real.log J^b
  card:(Λ.card:ℝ) ≤ 2*Real.log J^2
  matNeZero: ∃ 𝒥:PrimesCarrier A n J Λ, (∀ P h h', (𝒥 P h h').SmMod2 ∧ @ζ P = @limNe _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l:Λ) (j:Fin n) (z:ℝ) (L:MSS → ℤ), C*Real.log J ≤ z → z ≤ 2*J → ResGeo.MesUnif J z L →
      ∃ y suppLeLog, RedFun d 𝒥 C l j z L y suppLeLog
/-- 要求PrimesSmErr含mean及高度 -/
structure PrimesSmErr (c:ℝ) (b C:ℕ) (J κ:ℝ) (ζ: ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n) (j:Fin n) (z:ℝ)
    (L:MSS → ℤ) (y:A.M.F) (suppLeLog:Finset ℕ) (err:Nat.Primes → ℝ):Prop where
  mean: |y.mom1| ≤ 4*Real.log J^2
  valueNonneg_13: ∀ P, 0 ≤ err P
  height: ∀ T:Finset Nat.Primes, d.D y + ∑ P ∈ T, err P*Real.log P ≤
    (1+3 / √(Real.log J))*(j+1)*κ*z +
      2*Real.log J^2*(Real.log J^b*Real.log J^C+2*c*(Real.log J^(b+5))^2)
  hCardLeLog:(suppLeLog.card:ℝ) ≤ 2*(Real.log J)⁻¹^3*idealNeZero J
  red: ∀ P:Nat.Primes, J^10 ≤ (P:ℕ) → (P:ℕ) ≤ 2*J^10 → P.1 ∉ suppLeLog →
    ∀ E:Unit → MSS → ZMod ((P:ℕ)^n), (LocU fun ω α => E α ω) →
    (eventProb fun ω => ∃ α, E α ω ≠ (L ω:ZMod _)) ≤ J⁻¹^4 → dist (A.reduceFil P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2*Real.log J^2*(2+Real.log J^b*(2*(Real.log J)⁻¹^5) + √(8*Real.log J^(b+5)*err P))
variable {d 𝒥} {C:ℕ} {l:Λ} {j:Fin n} {z:ℝ} {L:MSS → ℤ} {y:A.M.F} {suppLeLog:Finset ℕ}
/-- 推出y.LowS (Real.log J+2) -/
theorem RedFun.exComputableCase (h:RedFun d 𝒥 C l j z L y suppLeLog):y.LowS (Real.log J+2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩
open Classical in
/-- 用对数控制距离 -/
theorem RedFun.polyE (h:RedFun d 𝒥 C l j z L y suppLeLog) (hL:Loc L) {P:Nat.Primes} (h₁ h₂) (hP:P.1 ∉ suppLeLog)
    {E:Unit → MSS → ZMod ((P:ℕ)^n)} (hE:LocU fun ω α => E α ω)
    (hat:(eventProb fun ω => ∃ α, E α ω ≠ (L ω:ZMod _)) ≤ J⁻¹^4) :
    dist (A.reduceFil P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2*(Real.log J)⁻¹^5 := by
  have hEImpl:LocU (E ()) := (ResGeo.iffIndep.1 hE).1 ()
  obtain ⟨I, hI⟩ := hEImpl.1.evalEqZero hL
  have contDiffAtA:DependsOn (E ()) (I:Set MAI) := fun _ _ e => congrArg Prod.fst (hI e)
  have matrixIdentityToLieHom:DependsOn L (I:Set MAI) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep:DependsOn (fun ω => E () ω ≠ L ω) (I:Set MAI) := fun _ _ e => by simp only [contDiffAtA e, matrixIdentityToLieHom e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hEImpl (ResGeo.dependsIffInr.1 contDiffAtA) (ResGeo.dependsIffInr.1 matrixIdentityToLieHom) ?_
  rw [← ResGeo.smUnivEq dep]
  exact (IdxDiscrete.mesSmLe fun ω hω => ⟨(), hω⟩).trans hat
open Classical in
/-- 逐点，将函数展开为有限和 -/
theorem toNNRealId10 (η:ℝ) (j:Fin n) :
    (fun q:Unit × Λ × Fin n => (Pi.single ((), j) 1:Unit × Fin n → ℝ≥0) (q.1, q.2.2)*(ResGeo.lo η q.2.1).toNNReal) =
      ∑ l:Λ, (ResGeo.lo η l).toNNReal • fun q:Unit × Λ × Fin n => if q.2 = (l, j) then (1:ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e:j' = j <;> simp [e]
/-- 用下取整控制乘N的积 -/
theorem sqrtBd4 {t:ℝ} (ht:3 ≤ t) (b:ℕ) {N:ℕ} (hN:(N:ℝ) ≤ 2*t^2) :
    N*(⌈t^b*(t+2)⌉₊ + 1) ≤ ⌊t^(b+5)⌋₊ := by
  have u:1 ≤ t^b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t^b*(t+2) by positivity)).le
  have expE:2*(t+4) ≤ t^3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N:ℝ)*(⌈t^b*(t+2)⌉₊ + 1) ≤ 2*t^2*(t^b*(t+4)) := by
        gcongr
        linarith
    _ = t^b*t^2*(2*(t+4)) := by ring
    _ ≤ t^b*t^2*t^3 := by gcongr
    _ = t^(b+5) := by ring
/-- 选取y满足A.IsFinGenerated -/
theorem PrimesResErr.exErrLog {c:ℝ} (hA:d.NumMap c) {b:ℕ} {ζ} (h:PrimesResErr d b C J Λ ζ) (j:Fin n)
    (hz:C*Real.log J ≤ z) (hz':z ≤ 2*J) (size:ResGeo.MesUnif J z L): ∃ y suppLeLog err,
      (A.IsFinGenerated y ∧ BinFm.IntStep y ⌊Real.log J^(b+5)⌋₊) ∧ PrimesSmErr d c b C J (zilberHeights J Λ) ζ j z L y suppLeLog err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, existsCongr⟩ := valNonneg19 ht
  have hΛ: ∀ l ∈ Λ, 0 ≤ ResGeo.lo (srMem J) l ∧ ResGeo.lo (srMem J) l ≤ Real.log J^b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.detLog
  choose y₀ hAdd33 lift using fun l => h l j z L hz hz' size
  choose y₁ fin lab ht₁ opTgt using fun l:Λ =>
    suppLeDist d (lift l).1 (lift l).exComputableCase (ResGeo.lo (srMem J) l).toNNReal
  have coe: ∀ l:Λ, ((ResGeo.lo (srMem J) l).toNNReal:ℝ) = ResGeo.lo (srMem J) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at lab ht₁
  set t := Real.log J
  have t₀:0 < t := by linarith
  have hUnivEqCard:((Finset.univ:Finset Λ).card:ℝ) ≤ 2*t^2 := by simpa using card
  have algMapIff: ∀ {f:Λ → ℝ} {m:ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2*t^2*m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right hUnivEqCard hm))
  have range := sqrtBd4 ht b hUnivEqCard
  have floor:(⌊t^(b+5)⌋₊ : ℝ) ≤ t^(b+5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, core14, sum⟩ := exErrMonomial d y₁ hA (r := ⌈t^b*(t+2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith:1 ≤ t))) fin
    (fun l => (lab l).lam2 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion hAdd33, err, ⟨sum.fin, core14.lam2 range⟩, ?_, sum.valueNonneg_13, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one: ∀ l, |(y₁ l).mom1| ≤ 2 := fun l => by
      have := (L2F.subLeDist2 (TransIsLtOne.matE7 A) _ _).trans (opTgt l)
      rwa [L2F.mul2, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).mom1) Finset.univ, algMapIff zero_le_two one]
  ·
    have one: ∀ l:Λ, d.D (y₁ l)-(1+3 / √t)*(j+1)*(ResGeo.lo (srMem J) l^2*ResGeo.winMass (srMem J))*z ≤
        t^b*t^C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := algMapIff (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => ResGeo.lo (srMem J) l^2*ResGeo.winMass (srMem J)] at all
    have powLeAdd:(Finset.univ:Finset Λ).card*(2*c*(⌊t^(b+5)⌋₊ : ℝ)^2) ≤
        2*t^2*(2*c*(t^(b+5))^2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union:((Finset.univ.biUnion hAdd33).card:ℝ) ≤ ∑ l, ((hAdd33 l).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((algMapIff (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2*t^2*(t⁻¹^5*_) = 2*t⁻¹^3*_
    field_simp
  ·
    have zero:(𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).spanEq E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (ResGeo.lo (srMem J) l).toNNReal • fun q => if q.2 = (l, j) then (1:ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).add7 E u v hE
    have one: ∀ l:Λ, dist (A.reduceFil P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((ResGeo.lo (srMem J) l).toNNReal • fun q => if q.2 = (l, j) then (1:ℝ≥0) else 0)) ≤
        2+t^b*(2*t⁻¹^5) := fun l => by
      have round := ((AGG.distBd3 P).dist_le_mul _ _).trans ((one_mul _).trans_le (opTgt l))
      have red := (lift l).polyE hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).spanEq E _ _ hE]
      rw [AGG.resE] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [RMA.distE, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have polyMvP2:(Finset.univ:Finset Λ).card * √(8*(⌊t^(b+5)⌋₊ : ℝ)*err P) ≤
        2*t^2 * √(8*t^(b+5)*err P) := by
      have := sum.valueNonneg_13 P
      gcongr
    rw [(hζ P h₁ h₂).2, limNe, toNNRealId10]
    linarith [algMapIff (by positivity) one]
end APF.Ultralimits.BddDeg
end
end

/- P.M66229 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
/-- 取值为⌈Real.log J^b⌉₊ -/
abbrev lePrimes (b:ℕ) (J:ℝ):ℕ := ⌈Real.log J^b⌉₊
variable {b:ℕ} {J:ℝ}
/-- 推出Real.log J^b≤lePrimes b J -/
theorem logBd17:Real.log J^b ≤ lePrimes b J := Nat.le_ceil _
end APF.Ultralimits.BddDeg
end
end

/- P.M40564 -/
section
open MeasureTheory
noncomputable section
namespace ExpBd
open APF APF.Ultralimits
/-- 在剩余界中要求存在有限集 -/
def DependsEquiv:Prop := ∀ {σ:Type} [Fintype σ] (Z Z':σ → sm63) (I:Finset MAI)
  (π:ℝ), (∀ α, DependsOn (Z α) (I:Set MAI)) → (∀ α, DependsOn (Z' α) (I:Set MAI)) →
  fderivEqAdd (mes12 Z) (mes12 Z') ≤ π →
  ∃ g:sgEquiv, Renaming g.1 I ∧ ExpBdH (sm91 g Z) Z' π
/-- 要求在剩余界中要求存在g -/
def LocEquiv:Prop := ∀ {σ:Type} [Fintype σ] (Z Z':σ → sm63) (π:ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → fderivEqAdd (mes12 Z) (mes12 Z') ≤ π →
  ∃ g:sgEquiv, ExpBdH (sm91 g Z) Z' π
/-- 要求存在g控制eventProb -/
def SgLoc4:Prop := ∀ (X:sm63) (x π:ℝ), PosLeVec X x π → 0 ≤ x →
  ∃ g:sgEquiv, eventProb (fun ω => moveVar g (ResGeo.sm60 x 0) ω ≠ X ω) ≤ π
/-- 要求在剩余界中要求存在g -/
def SgEquiv3:Prop := ∀ {σ:Type} [Fintype σ] (Z Z':σ → sm63)
  (z:σ → ℝ) (π π':ℝ), LocMes4 Z z π → LocMes4 Z' z π' →
  ∃ g:sgEquiv, ExpBdH (sm91 g Z) Z' (π+π')
/-- 展开得ExpBdH (sm91 g Z) Z' π -/
private theorem unfoldLeEqLe {σ:Type} (g:sgEquiv) (Z Z':σ → sm63) (π:ℝ)
    (h:prodMes.real {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    ExpBdH (sm91 g Z) Z' π := by
  unfold ExpBdH eventProb
  refine le_of_eq_of_le (congrArg prodMes.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl
/-- 验证mes12 Z总测度为一 -/
private instance instIsProbabilityMeasureInProofP1978 {σ:Type} (Z:σ → sm63) :
    IsProbabilityMeasure (mes12 Z) := by
  unfold mes12
  infer_instance
/-- 选取g满足Renaming -/
theorem hZDepends2:DependsEquiv := by
  intro σ _ Z Z' I π hZImpl hZ' hπ
  have d:DependsOn (fun ω α => Z α ω) (I:Set MAI) := fun _ _ e => funext fun α => hZImpl α e
  have d':DependsOn (fun ω α => Z' α ω) (I:Set MAI) := fun _ _ e => funext fun α => hZ' α e
  have m := msA ⟨I, d⟩
  have m' := msA ⟨I, d'⟩
  obtain ⟨g, hg, hoff⟩ := ResGeo.renamingBd d d' (ε := π) fun A => by
    have := realBd (mes12 Z) (mes12 Z') A
    rw [mes12, mes12, map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, unfoldLeEqLe g Z Z' π hoff⟩
/-- 选取g满足ExpBdH -/
theorem hZBd:LocEquiv := by
  intro σ _ Z Z' π hZImpl hZ' hπ
  obtain ⟨g, hg⟩ := realBd2 (ResGeo.Loc.prodSubms hZImpl) (ResGeo.Loc.prodSubms hZ')
  exact ⟨g, unfoldLeEqLe g Z Z' π (hg.trans hπ)⟩
/-- 选取g控制eventProb -/
theorem analyticLoc:SgLoc4 := by
  intro X x π hX hx
  have analyticAtA := BddDeg.loc9 x
  obtain ⟨g, hg⟩ := realBd2 analyticAtA hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (addBd17 _ (mes4 x) _).trans ?_
  rw [absMesEq (mes4 x)]
  linarith [BddDeg.mesNonpos hx, hX.2]
/-- 选取g满足ExpBdH -/
theorem hZAddBd:SgEquiv3 := by
  intro σ _ Z Z' z π π' hZImpl hZ'
  refine hZBd Z Z' (π+π') hZImpl.1 hZ'.1 ?_
  refine (addBd17 _ (Measure.pi fun α => mes4 (z α)) _).trans ?_
  rw [absMesEq (Measure.pi fun α => mes4 (z α))]
  exact add_le_add hZImpl.2 hZ'.2
end ExpBd
end
end

/- P.M86999 -/
section
noncomputable section
namespace ExpBd
/-- 验证剩余界的Sm67 -/
def SmDisjoint:Prop :=
  Sm67 ∧ Sm65 ∧ SmEquiv13 ∧
  SmLoc9 ∧ Sm66 ∧ SmExp11 ∧ SmDepends5 ∧
  Disjoint2 ∧ DisjointDepends ∧ SmEquiv14 ∧ SgSm3 ∧
  DependsEquiv ∧ LocEquiv ∧ SgLoc4 ∧ SmExp10 ∧ NeZeroSm18 ∧
  NeZeroSm15 ∧ NeZeroSm21 ∧ NeZeroSm14 ∧ NeZeroSm16 ∧ NeZeroSm22 ∧
  NeZeroSm19 ∧ NeZeroSm20 ∧ Sm70 ∧ ZSm2 ∧ NeZeroSm2 ∧ NeZeroSm17 ∧
  Sm74 ∧ SmExp13 ∧ SgEquiv3
/-- 构造Sm67所需见证 -/
theorem smMes:SmDisjoint :=
  ⟨smCond16, smCond25, locMes,
    mesRealBd, sm11, keyBd, inlInrAbsNonneg2,
    disjointH, smRkH, smLeEqLe,
    expBd63, hZDepends2, hZBd,
    analyticLoc, mesMes, expBd74,
    finsuppMod, addLeAdd, locZMod, pushNot5,
    polyZMod, hbRightInv, hELoc2, sm13,
    zSmH, expBd70, zHom2, sm30, keySingletonIff,
    hZAddBd⟩
end ExpBd
end
end

/- P.M37323 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.NatLtLtMul
open ResGeo
section LocU
variable {Γ Δ:Type} [Fintype Γ] [Fintype Δ]
/-- 用基数控制H Z -/
theorem logBd28 [AddCommGroup Γ] {Z:MSS → Γ} (h:Loc Z):H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := isRatLeSqrt Γ h
  have hS:LocU fun ω => E ω+Z ω := (hi.mvPDvdEval hE fun z => Equiv.addRight z).1
  have h₁:H (pairV E Z) ≤ H (pairV E fun ω => E ω+Z ω) := logBdLe (hE.1.evalEqZero hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := addBd24 hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end LocU
end APF.Ultralimits.NatLtLtMul
end
end

/- P.M11445 -/
section
open scoped NNReal OnePoint
noncomputable section
namespace APF.PPM.ValNegSingleton
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {a b:ℕ} (h:a ≠ b)
/-- 由X.powBd16构造mat152 -/
abbrev mat152 (a b:ℕ):MatMod Ω := X.powBd16 (submatEqMul a b)
/-- 由X.ζ构造poly2 -/
abbrev poly2 (a b:ℕ) (s:ZMod (p^(m+1))):Ω.F := X.ζ (primrecGtUnpair2 0 a b s)
/-- 由ceilA构造wfDvdComap -/
abbrev wfDvdComap (a b:ℕ) (s:OnePoint (PFC p)):Ω.F := ceilA (X.nlA a) (poly2 X a b 1) s
/-- 由elimBdMem构造relIdx -/
abbrev relIdx (a b:ℕ) (s:OnePoint (PFC p)):Ω.F := elimBdMem (X.ζ (eval2 (bVec a))) (poly2 X a b 1) (X.ζ (eval2 (bVec b))) s
omit [Fact p.Prime] in
/-- 推出ModulesH (eval2 v) -/
theorem eval59 (v:VecPow p m):ModulesH (eval2 v) := .inl (Submodule.fg_span_singleton v)
/-- 改写证up为零 -/
theorem valEqZero306 (a:ℕ) (c:ℝ):(X.nlA a).up.rankMes {c} = 0 := by
  rw [X.aevalId2L, X.eval27 (a := a) Finsupp.single_eq_same, X.evalIdEqZero2]
include h
/-- 把up化为X.ζ -/
theorem matEqSpan2:(mat152 X a b).up = X.ζ (.span _ {bVec a, bVec b}) := by rw [(X.powEqSr _ (finsuppApplyMem h)).1, span74 h]
/-- 核验剩余几何中的mat152 -/
theorem matPoly2 (s:ZMod (p^(m+1))):(mat152 X a b).DifferentiableIcc (poly2 X a b s) :=
  X.powBd24 (.inl (evalSup 0 s)) (leLeSupLe ((spanBd12 0 s).trans (span74 h).ge))
/-- 核验剩余几何中的mat152 -/
theorem mat415 (s:OnePoint (PFC p)):(mat152 X a b).DifferentiableIcc (wfDvdComap X a b s) :=
  topKeep (X.powBd86 _ _).1 (matPoly2 X h 1) (X.powBd86 _ _).2 s
/-- 把APF.RMA.box化为X.ζ -/
theorem matEqEvalE:(APF.RMA.box ((X.nlA a).degEv) ((mat152 X a b).up)) = X.ζ (eval2 (bVec b)) := by
  rw [X.smBdEq, matEqSpan2 X h, X.bGt.mod _ _ (.inr (filterNeTop 1 a)) (.inl (smSpan11 _ _)), spanEqSr, spanEqEval h,
    X.bGt.top, boxMidEqL, boxEqTop]
/-- 把relIdx化为APF.RMA.box -/
theorem mat215 (s:OnePoint (PFC p)):relIdx X a b s = (APF.RMA.box (wfDvdComap X a b s) ((mat152 X a b).up)) := by
  rw [relIdx, ← matEqEvalE X h, ← X.aevalId2L]
  exact keepSumEq (X.powBd86 _ _).1 (matPoly2 X h 1) (X.powBd86 _ _).2 s
/-- 把relIdx化为APF.RMA.box -/
theorem polyE67:relIdx X a b (1:PFC p) = (APF.RMA.box (poly2 X a b 1) ((mat152 X a b).up)) := by
  obtain ⟨g, h₀, h₁⟩ := rk6 (p := p) (m := m) h
  have fib := X.bGt.zMod_43 g 1
  rw [sr7 h₀ h₁, sr7 h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, boxMidEqL, ← matEqSpan2 X h] at fib
  have one:ptEmb (K := PFC p) p ((1:ZMod p):OnePoint (ZMod p)) = (1:PFC p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PFC p)))
  rwa [one] at fib
/-- 将wfDvdComap值化为poly2 X a b 1 -/
theorem poly27:wfDvdComap X a b (1:PFC p) = poly2 X a b 1 :=
  (mat152 X a b).topA.equivEqZero (mat415 X h _) (matPoly2 X h 1) ((mat215 X h _).symm.trans (polyE67 X h))
/-- 将数乘写作relIdx值 -/
theorem sub162 (s:PFC p):X.a (sgZMod26 p m a b) • relIdx X a b s = relIdx X a b (1-s:PFC p) := by
  obtain ⟨g, h₀, h₁⟩ := rk6 (p := p) (m := m) h
  have base := congrArg (BinFm.monEnd.rHBd · ((1-s:PFC p):OnePoint (PFC p))) (X.bGt.base g)
  simp only [smId2, sr7 h₀ h₁, h₀, h₁] at base
  rw [relIdx, actIffEq, X.zModSubfldEq _ (eval59 _), X.zModSubfldEq _ (eval59 _), X.zModSubfldEq _ (.inl (evalSup 0 1)), aevalId3L, aevalId3L,
    sgMod3 h, sgEqSF2 h, sgEqSF h, eval43, ← sf7]
  exact base.symm
/-- 将数乘写作wfDvdComap值 -/
theorem sub77 (s:PFC p):X.a (sgZMod26 p m a b) • wfDvdComap X a b s = wfDvdComap X a b (1-s:PFC p) := by
  have fix := X.sfEqBd (sgZMod39 (p := p) (m := m) h)
  have up:X.a (sgZMod26 p m a b) • (mat152 X a b).up = (mat152 X a b).up := congrArg MatMod.up fix
  have degEv:X.a (sgZMod26 p m a b) • (mat152 X a b).degEv = (mat152 X a b).degEv := congrArg MatMod.degEv fix
  have comapBdL := sg17.comapBdL (X.a (sgZMod26 p m a b)) (mat415 X h s)
  rw [up, degEv] at comapBdL
  refine (mat152 X a b).topA.equivEqZero comapBdL (mat415 X h _) ?_
  rw [← mat215 X h, ← sub162 X h, mat215 X h, sg17.boxE, up]
/-- 由sgZMod26推得torEqSm -/
theorem torEqSm (D:ℕ) (t:(PFC p)ˣ):X.a (sgZMod26 p m a b) • sgSub ((X.nlA a).tor p D t)⁻¹ • poly2 X a b 1 =
    X.a (sm42 a (bVec b)) • sgSub ((X.nlA a).tor p D t)⁻¹ • poly2 X a b (-1) := by
  have fix:X.sf8 (finsuppLapply_3 b (-1)) (X.nlA a) = X.nlA a := X.sfEqBd (finsuppLapply_5 _ b _)
  rw [sgZMod26, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (finsuppLapply_3 b (-1))), X.torEqSF, fix, mul_smul,
    X.zModSubfldEq _ (.inl (evalSup 0 1)), finsuppLapplyEqMul h, one_mul, Units.val_neg, Units.val_one]
/-- 改写验证SuccH -/
theorem smTor (D:ℕ) {σ τ:(PFC p)ˣ} (e:(σ:PFC p)+τ = 1) :
    SuccH (X.a (sm42 a (bVec b)) • sgSub ((X.nlA a).tor p D σ)⁻¹ • poly2 X a b (-1))
      (sgSub ((X.nlA a).tor p D τ)⁻¹ • poly2 X a b 1) (6/(p:ℝ)^D) := by
  have pow:1-(σ:PFC p)^p^D = (τ:PFC p)^p^D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (sfTor (valEqZero306 X a) (poly27 X h) D σ).smul (X.a (sgZMod26 p m a b))
  rw [sub77 X h, torEqSm X h, pow] at left
  have both := left.symm.trans (sfTor (valEqZero306 X a) (poly27 X h) D τ)
  rwa [← add_div, show (3:ℝ)+3 = 6 by norm_num] at both
/-- 核验剩余几何中的TorH -/
theorem polyA29 (D:ℕ):(X.nlA a).TorH p D 1 (poly2 X a b 1) :=
  outPr12 p (stepBd2 (valEqZero306 X a) (poly27 X h)) D
end APF.PPM.ValNegSingleton
end
end

/- P.M82057 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
namespace SFModules
/-- 用数乘定义arg4 -/
def arg4 (i a b:ℕ) (s:ZMod (p^(m+1))) (D:ℕ) (t:(PFC p)ˣ):Ω.F :=
  sgSub ((X.nlA a).tor p D t)⁻¹ • X.ζ (primrecGtUnpair2 i a b s)
/-- 验证群作用的AtTopH -/
def SFSm (i a b:ℕ):Prop :=
  AtTopH p (ι := {q:(PFC p)ˣ × (PFC p)ˣ // (q.1:PFC p)+q.2 = 1})
    (fun D q => X.a (sm42 a (bVec b)) • X.arg4 i a b (-1) D q.1.1) fun D q => X.arg4 i a b 1 D q.1.2
/-- 构造X.Sr6所需见证 -/
theorem srFinsupp3 {a b:ℕ} (h:a ≠ b) {s:ZMod (p^(m+1))} (hs:IsUnit s) :
    X.Sr6 (Finsupp.single a 1) (primrecGtUnpair2 0 a b s) := by
  obtain ⟨u, rfl⟩ := hs
  have one:X.Sr6 (Finsupp.single a 1) (primrecGtUnpair2 0 a b 1) := ⟨1, .of_forall fun D _ => ValNegSingleton.polyA29 X h D⟩
  have exMatFull := one.map (finsuppLapply_5 u b _) (.inl (ValNegSingleton.evalSup 0 1))
  rwa [ValNegSingleton.finsuppLapplyEqMul h, one_mul] at exMatFull
/-- 群作用中有X.SFSm 0 a b -/
theorem ofForallTor {a b:ℕ} (h:a ≠ b):X.SFSm 0 a b :=
  ⟨6, .of_forall fun D q => ValNegSingleton.smTor X h D q.2⟩
end SFModules
end APF.PPM
end
end

/- P.M35835 -/
section
open Filter
noncomputable section
namespace APF.PPM.DisjointApply
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
  {a b c d i D:ℕ} {k:ℕ →₀ ℤ} {N:sr5 p m} {s q:ZMod (p^(m+1))}
/-- 推出sgSub (n.tor p D t)•y=y -/
theorem torEqY {n:MatMod Ω} {y:Ω.F} (h:n.DifferentiableIcc y) (D:ℕ) (t:(PFC p)ˣ):sgSub (n.tor p D t) • y = y :=
  sgEqX fun a => MatMod.stabA (h a) _
/-- 推出sgSub (n.tor p D t)⁻¹•y=y -/
theorem torEqY2 {n:MatMod Ω} {y:Ω.F} (h:n.DifferentiableIcc y) (D:ℕ) (t:(PFC p)ˣ):sgSub (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, torEqY h]
/-- 由map_inv推得torEqSF3 -/
theorem torEqSF3 (g:stabPow p m) (n:MatMod Ω) (D:ℕ) (t:(PFC p)ˣ) (y:Ω.F) :
    X.a g • sgSub (n.tor p D t)⁻¹ • y = sgSub ((X.sf8 g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.torEqSF, mul_smul]
/-- 由torEqSF3推得powBdE8 -/
theorem powBdE8 {g:stabPow p m} (h:SrSF g k k) (D:ℕ) (t:(PFC p)ˣ) (y:Ω.F) :
    X.a g • sgSub ((X.powBd16 k).tor p D t)⁻¹ • y = sgSub ((X.powBd16 k).tor p D t)⁻¹ • X.a g • y := by
  rw [torEqSF3, X.sfEqBd h]
omit [Fact (Nat.Prime p)] in
/-- 改写得SrSF (g*g') k k -/
theorem mul844 {g g':stabPow p m} (h:SrSF g k k) (h':SrSF g' k k):SrSF (g*g') k k := fun w => by
  rw [mul18, h' w, h w]
/-- 用和定义starE -/
abbrev starE (a c:ℕ):ℕ →₀ ℤ := Finsupp.single a 1+Finsupp.single c 1
omit [Fact (Nat.Prime p)] in
/-- 化简验证SrSF -/
theorem star31 (h:SubIffFam a b c d):SrSF (sgZMod16 q a b c d) (starE a c) (starE a c) :=
  mul844 (sm133 (by simp [h.ac, h.ac.symm]) q)
    (sm133 (by simp [h.differentiableOnE.symm, h.toAffPt, h.ad.symm, h.cd.symm]) q)
/-- 构造X.Sr6所需见证 -/
theorem srFinsupp2 (h:a ≠ b) (hs:IsUnit s):X.Sr6 (Finsupp.single a 1) (primrecGtUnpair2 i a b s) := by
  obtain ⟨c, d, h⟩ := exEraseNotSupp h
  have f₀:X.Sr6 (starE a c) (primrecGtUnpair2 0 c d s) := .add
    (.srCond2 (.inl (evalSup _ _ _ _)) (finsuppSingle15 (supLeLe2 h.ac h.ad))) (X.srFinsupp3 h.cd hs)
  have f₁ := f₀.map (star31 (q := (p:ZMod (p^(m+1)))^i) h) (.inl (evalSup _ _ _ _))
  have fg := (iffInvCancel (g := sgZMod16 ((p:ZMod (p^(m+1)))^i) a b c d)).2 (evalSup 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e:((starE a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [sgMod2 h, e] at f₂
/-- 用数乘定义evalIff5 -/
def evalIff5 (a c:ℕ) (N:sr5 p m) (D:ℕ) (t:(PFC p)ˣ):Ω.F := sgSub ((X.powBd16 (starE a c)).tor p D t)⁻¹ • X.ζ N
/-- 化简验证AtTopH -/
theorem evalIffGt2 (h:SubIffFam a b c d) (hs:IsUnit s) (t:ι → (PFC p)ˣ) :
    AtTopH p (fun D x => evalIff5 X a c (primrecGtUnpair2 i a b s) D (t x)) fun D x => X.arg4 i a b s D (t x) := by
  have k:(X.powBd16 (Finsupp.single c 1)).DifferentiableIcc (X.ζ (primrecGtUnpair2 i a b s)) :=
    X.powBd24 (.inl (evalSup _ _ _ _)) (finsuppSingle15 (supLeLe2 h.ac.symm h.toAffPt.symm))
  have := SFModules.powBdGt ((srFinsupp2 X (i := i) h.differentiableOnE hs).evalEqZero_3 ι) (AtTopForall.zeroStab fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, torEqY k] at this
  simp only [map_inv (MatMod.tor _ _ _)] at this
  exact this
/-- 化简证a保持数乘 -/
theorem sm173 (h:SubIffFam a b c d) (t:(PFC p)ˣ) :
    X.a (sm42 a (bVec b)*sm42 c (bVec d)) • X.arg4 i a b s D t = X.a (sm42 a (bVec b)) • X.arg4 i a b s D t := by
  have g:SrSF (sm42 c (bVec d:VecPow p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using sm133 (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1:ZMod (p^(m+1)))
  rw [map_mul, mul_smul, SFModules.arg4, SFModules.nlA, powBdE8 X g, X.zModSubfldEq _ (.inl (evalSup _ _ _ _)),
    smEqN _ (supLeLe2 h.ac.symm h.toAffPt.symm)]
/-- 取满足(q.1:PFC p)+q.2=1的子型 -/
abbrev IsCMCond (p:ℕ) [Fact p.Prime]:Type := {q:(PFC p)ˣ × (PFC p)ˣ // (q.1:PFC p)+q.2 = 1}
/-- 用smul推出AtTopH -/
theorem isCMCondSubm2 (h:SubIffFam a b c d):AtTopH p (ι := IsCMCond p)
    (fun D x => X.a (sm42 a (bVec b)*sm42 c (bVec d)) • evalIff5 X a c (valStrictBd (sgZMod16 q a b c d) (primrecGtUnpair2 0 c d (-1))) D x.1.1)
    fun D x => evalIff5 X a c (valStrictBd (sgZMod16 q a b c d) (primrecGtUnpair2 0 c d 1)) D x.1.2 := by
  have comm:sm42 a (bVec b)*sm42 c (bVec d) = sm42 c (bVec d)*sm42 a (bVec b:VecPow p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [mul106, smEqErase, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.toAffPt.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base:AtTopH p (ι := IsCMCond p)
      (fun D x => X.a (sm42 c (bVec d)*sm42 a (bVec b)) • evalIff5 X c a (primrecGtUnpair2 0 c d (-1)) D x.1.1)
      fun D x => evalIff5 X c a (primrecGtUnpair2 0 c d 1) D x.1.2 := by
    refine ((evalIffGt2 X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [sm173 X h.symm]
    exact (X.ofForallTor h.cd).trans (evalIffGt2 X h.symm isUnit_one _).symm
  have move: ∀ s D t, evalIff5 X a c (valStrictBd (sgZMod16 q a b c d) (primrecGtUnpair2 0 c d s)) D t =
      X.a (sgZMod16 q a b c d) • evalIff5 X c a (primrecGtUnpair2 0 c d s) D t := fun s D t => by
    rw [evalIff5, evalIff5, show starE c a = starE a c from add_comm _ _, powBdE8 X (star31 h),
      X.zModSubfldEq _ (.inl (evalSup _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, smEqZMod h]
  simp only [map_mul X.a (sgZMod16 q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (sgZMod16 q a b c d)
/-- 核对evalIff5对box的影响 -/
theorem evalIffE9 (h:SubIffFam a b c d) (hi:i ≤ m) (t:(PFC p)ˣ) :
    (APF.RMA.box (evalIff5 X a c (valStrictBd (sgZMod16 ((p:ZMod (p^(m+1)))^i) a b c d) (primrecGtUnpair2 0 c d s)) D t) (X.ζ (natNeEval2 1 c d))) =
      (APF.RMA.box (APF.RMA.box (evalIff5 X a c (primrecGtUnpair2 i a b s) D t) (X.ζ (natNeEval2 (p^(m+1-i)) c d))) (X.ζ (natNeEval2 1 c d))) := by
  have fix: ∀ q, sgSub ((X.powBd16 (starE a c)).tor p D t)⁻¹ • X.ζ (natNeEval2 q c d) = X.ζ (natNeEval2 q c d) := fun q =>
    torEqY2 (X.powBd24 (.inl evalSup2) (finsuppSupLe _)) D t
  have finSuccEquivGtScalarColumnImage:Disjoint (primrecGtUnpair2 i a b s) (natNeEval2 ((p:ZMod (p^(m+1)))^(m+1-i)) c d) :=
    (isComplSr h.cd).disjoint.symm.mono
      (le_inf (supLeLe2 h.ac.symm h.toAffPt.symm) (supLeLe2 h.ad.symm h.valLePow.symm)) oneSupLeSupLe
  rw [← fix 1, ← fix (p^(m+1-i)), evalIff5, evalIff5, ← sg17.boxE, ← sg17.boxE, ← sg17.boxE,
    ← X.eval11 (.inl (evalSup _ _ _ _)) (.inl evalSup2) finSuccEquivGtScalarColumnImage,
    X.bGt.mod _ _ (.inl (iffInvCancel.2 (evalSup _ _ _ _))) (.inl evalSup2),
    X.bGt.mod (_ ⊔ _) _ (.inl ((evalSup _ _ _ _).sup evalSup2)) (.inl evalSup2), sgMod4 h, sgEqZMod h hi, disjointLeftEq h,
    sup_assoc, sup_eq_right.2 oneSupLeSupLe]
/-- 将数乘写作X.ζ值 -/
theorem sm117 (h:SubIffFam a b c d):X.a (sm42 a (bVec b)*sm42 c (bVec d)) • X.ζ (natNeEval2 q c d) = X.ζ (natNeEval2 q c d) := by
  rw [X.zModSubfldEq _ (.inl evalSup2), mul18, smId64 h.cd, smEqN _ (supLeSubmSubfldLe h.ac h.ad)]
/-- 化简验证AtTopH -/
theorem isCMCondSubm (h:SubIffFam a b c d) (hi:i ≤ m):AtTopH p (ι := IsCMCond p)
    (fun D x => (APF.RMA.box (APF.RMA.box (X.a (sm42 a (bVec b)) • X.arg4 i a b (-1) D x.1.1) (X.ζ (natNeEval2 (p^(m+1-i)) c d))) (X.ζ (natNeEval2 1 c d))))
    fun D x => (APF.RMA.box (APF.RMA.box (X.arg4 i a b 1 D x.1.2) (X.ζ (natNeEval2 (p^(m+1-i)) c d))) (X.ζ (natNeEval2 1 c d))) := by
  have r := (isCMCondSubm2 X (q := p^i) h).box (AtTopH.reflA fun _ _ => X.ζ (natNeEval2 1 c d))
  conv at r => enter [2, D, x]; rw [← sm117 X h, ← sg17.boxE]
  simp only [evalIffE9 X h hi, sg17.boxE, sm117 X h] at r
  have l := (evalIffGt2 X (i := i) h isUnit_one.neg fun x:IsCMCond p => x.1.1).smul
    fun _ _ => X.a (sm42 a (bVec b)*sm42 c (bVec d))
  simp only [sm173 X h] at l
  exact ((l.symm.box (.reflA _)).box (.reflA _)).trans
    (r.trans (((evalIffGt2 X h isUnit_one _).box (.reflA _)).box (.reflA _)))
/-- 要求存在A满足有界条件 -/
def SrSF2 (a c d:ℕ) (x:Ω.F):Prop := ∃ (A B:sr5 p m) (n:MatMod Ω) (D:ℕ) (t:(PFC p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.degEv = X.ζ (hyp 1 a) ∧
    x = sgSub (n.tor p D t)⁻¹ • X.ζ B
/-- 构造SrSF2所需见证 -/
theorem leInfA (h:SubIffFam a b c d) (t:(PFC p)ˣ):SrSF2 X a c d (X.arg4 i a b s D t) :=
  ⟨_, _, X.nlA a, D, t, ⟨eval141 _, le_inf (evalIdBd (by simp [h.ac.symm])) (evalIdBd (by simp [h.ad.symm]))⟩,
    ⟨evalSup _ _ _ _, le_inf (supLeLe2 h.ac.symm h.toAffPt.symm) (supLeLe2 h.ad.symm h.valLePow.symm)⟩,
    X.aevalId2L a, X.smBdEq a, rfl⟩
/-- 用le_inf推出SrSF2 -/
theorem sm409 (h:SubIffFam a b c d) (t:(PFC p)ˣ):SrSF2 X a c d (X.a (sm42 a (bVec b)) • X.arg4 i a b s D t) := by
  refine ⟨valStrictBd (sm42 a (bVec b)) (eval2 (bVec a)), primrecGtUnpair2 i a b (s+1), X.sf8 (sm42 a (bVec b)) (X.nlA a), D, t,
    ⟨iffInvCancel.2 (eval141 _), ?_⟩,
    ⟨evalSup _ _ _ _, le_inf (supLeLe2 h.ac.symm h.toAffPt.symm) (supLeLe2 h.ad.symm h.valLePow.symm)⟩, ?_, ?_, ?_⟩
  · rw [aevalId3L, smEqErase]
    exact le_inf (evalIdBd (by simp [h.ac.symm, h.toAffPt.symm]))
      (evalIdBd (by simp [h.ad.symm, h.valLePow.symm]))
  · rw [← X.zModSubfldEq _ (.inl (eval141 _)), ← X.aevalId2L]; rfl
  · rw [← smEqN (bVec b) (le_refl (hyp 1 a)), ← X.zModSubfldEq _ (.inr (filterNeTop _ _)), ← X.smBdEq]; rfl
  · rw [SFModules.arg4, torEqSF3, X.zModSubfldEq _ (.inl (evalSup _ _ _ _)), ← submEqAdd h.differentiableOnE, one_smul]
variable {X} {x:Ω.F}
omit [Fact (Nat.Prime p)] in
/-- 验证交满足AtTopH4 -/
theorem sr263:AtTopH4 (hyp 1 c ⊓ hyp 1 d:sr5 p m) := (filterNeTop _ _).degLeN (filterNeTop _ _)
/-- 由up推得comapBdL -/
theorem SrSF2.comapBdL (h:SubIffFam a b c d) (hx:SrSF2 X a c d x) :
    (X.oneLtLog evalSup2 sr263 (isComplSr h.cd)).DifferentiableIcc x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, degEv, rfl⟩ := hx
  have le := fun {N} => X.bGt.toSFSrModules.comapHA (N := N) evalSup2 sr263 (isComplSr h.cd)
  refine MatMod.CommuteIsHom.comapBdL (MatMod.CommuteIsHom.fderivE (MatMod.topStabIff ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact degEv ▸ X.bGt.toSFSrModules.comapHA2 evalSup2 sr263 (isComplSr h.cd) (.inr (filterNeTop _ _))
      (.inl (supLeSubmSubfldLe h.ac h.ad))
/-- 验证条件集满足X.Over -/
theorem SrSF2.over (h:SubIffFam a b c d) (hx:SrSF2 X a c d x) :
    ∀ l ∈ ({c, d}:Finset ℕ), X.Over {N | RkH 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, degEv, rfl⟩ := hx
  obtain ⟨le, ne⟩:(hyp 1 c ⊓ hyp 1 d:sr5 p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .mvPE (.fderivE (.instMulIdCard ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact degEv ▸ .zeta (.inr ⟨filterNeTop _ _, sgModIff.2 (Finsupp.single_eq_of_ne ne)⟩)
/-- 由单调性得AtTopH p x y -/
theorem srBGt (h:SubIffFam a b c d) (hi:i ≤ m) {x y:ℕ → ι → Ω.F} (hx: ∀ D l, SrSF2 X a c d (x D l))
    (hy: ∀ D l, SrSF2 X a c d (y D l))
    (r:AtTopH p (fun D l => (APF.RMA.box (APF.RMA.box (x D l) (X.ζ (natNeEval2 (p^(m+1-i)) c d))) (X.ζ (natNeEval2 1 c d))))
      fun D l => (APF.RMA.box (APF.RMA.box (y D l) (X.ζ (natNeEval2 (p^(m+1-i)) c d))) (X.ζ (natNeEval2 1 c d)))):AtTopH p x y := by
  let n := X.oneLtLog evalSup2 sr263 (isComplSr h.cd)
  have z:n.DifferentiableIcc (X.ζ (natNeEval2 (p^(m+1-i)) c d)) :=
    X.bGt.toSFSrModules.comapHA evalSup2 sr263 (isComplSr h.cd) (.inl evalSup2) (.inl oneSupLeSupLe)
  obtain ⟨e, he⟩ := AtTopH.equivEqZero n.topA (fun D l => n.topA.stepA ((hx D l).comapBdL h) z)
    (fun D l => n.topA.stepA ((hy D l).comapBdL h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine SFModules.indEmpty 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact zEqRk (p := p) (m := m) c d i ▸ hD l
variable (X) in
/-- 群作用中有X.SFSm i a b -/
theorem srBGtSm (hi:i ≤ m) (h:a ≠ b):X.SFSm i a b := by
  obtain ⟨c, d, h⟩ := exEraseNotSupp h
  exact srBGt h hi (fun _ _ => sm409 X h _) (fun _ _ => leInfA X h _) (isCMCondSubm X h hi)
end APF.PPM.DisjointApply
end
end

/- P.M93595 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo
namespace PrNeZero10
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {Γ:Type} [Fintype Γ]
/-- 改写得CtrEqv x -/
theorem eqvLoc {x y:(MSS → Γ) → W.M.F} (h: ∀ E, LocU E → x E = y E) (hy:CtrEqv y):CtrEqv x where
  eqv g E hE := by rw [h E hE, h _ (hE.locA g), hy.eqv g E hE]
  isCentered E hE := h E hE ▸ hy.isCentered E hE
/-- 改写得Le x z -/
theorem act8 [AddCommGroup Γ] {x y z:(MSS → Γ) → W.M.F} (h: ∀ E, LocU E → x E = y E) (hy:Le y z):Le x z :=
  fun E E' hE => by rw [h _ (show LocU fun ω => E ω+E' ω from (hE.addGt id).computableGt), h E hE.computableGt, hy E E' hE]
/-- 改写传递CtrEqv条件 -/
theorem eqvSmulGt {x:(MSS → Γ) → W.M.F} (hx:CtrEqv x) (c:ℝ≥0):CtrEqv fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  isCentered E hE := (hx.isCentered E hE).smul c
/-- 逐点得pre 1 x=lowExt x -/
theorem pre4 {j:ℕ} (x:PPF W j):pre 1 x = lowExt x :=
  funext fun L => by simp only [pre, lowExt, one_smul]
/-- 逐点，把pre化为数乘 -/
theorem preE {j:ℕ} (c:ℝ≥0) (x:PPF W j):pre c (fun E => c • x E) = fun E => c • lowExt x E :=
  funext fun L => by simp only [pre, lowExt, RMA.boxE]
/-- 把logLeRk3化为lowExt -/
theorem add600 {D:DigMod W} {η l:ℝ} (L:GoodTower D η l) (i j:ℕ) :
    logLeRk3 L (i+1) (j+1) = lowExt (logLeRk3 L i j) := by
  simp only [logLeRk3]
/-- 构造CtrEqv所需见证 -/
theorem goodRefl [NeZero p] [W.IsDense] (pre5:PrNeZero8) {D:DigMod W} {η l:ℝ} (hparA:ResGeo.WinOK p η l)
    (L:GoodTower D η l): ∀ i j, CtrEqv (logLeRk3 L i j) ∧ Le (logLeRk3 L i j) (entF W)
  | 0, j => ⟨(L.good j).ctrEqv, (L.good j).succHG hparA⟩
  | i+1, 0 => ⟨(L.good 0).ctrEqv, (L.good 0).succHG hparA⟩
  | i+1, j+1 => by
    obtain ⟨hn, hle⟩ := goodRefl pre5 hparA L i j
    have h := pre5 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [pre4, one_smul] at h
    rw [add600]
    exact ⟨h.1, h.2.1⟩
end PrNeZero10
open PrNeZero10 in
/-- 验证数乘满足NumHt -/
theorem succPre (pre8:PrNeZero49) (pre5:PrNeZero8)
    (pre9:PrNeZero53) (pre7:PrNeZero52):PrNeZero10 := by
  intro p _ _ W _ n i j l ρ t J η D L hN hparA hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, pre8 L hN hparA hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩: ∃ j', j = j'+1 := ⟨j-1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (hiN η l) q, pre9 hN.idealLeOne hN.sum hq, ?_⟩
    have eq := pre7 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.eqvRefl.2.2
    have hu := goodRefl pre5 hparA L i (j+1)
    have h := pre5 hm (liftLeCard (hq.eqvRefl.2.2.eqv.smul ρ) l)
    refine ⟨eqvLoc eq h.1, act8 eq ?_⟩
    have := h.2.2 _ (eqvSmulGt hu.1 l) hle
    rwa [preE] at this
end Arithmetic.E.DnsEstimates
end
end

/- P.M80285 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
/-- 把boxSum s x化为APF.RMA.box -/
theorem spanNotErase:PrNeZero6 := by
  intro p _ _ W _ σ Γ _ _ Z x s i hZImpl hx hi
  obtain ⟨𝒦, span19, hmem, -⟩ := matCondMem hZImpl hx
  rw [← span4 span19 (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]
end Arithmetic.E.DnsEstimates
end
end
