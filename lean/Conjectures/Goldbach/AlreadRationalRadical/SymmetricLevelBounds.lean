import Conjectures.Goldbach.AlreadRationalRadical.RecursiveTensorFamilies
import Conjectures.Goldbach.AlreadRationalRadical.ModularIntersectionQuotients

/-! 对称条件下逐层比较有限族的基数，估计每一步产生的附加项。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType93 {T:Sort*} (_:T) := T

/- P.M11882 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.TransIsLtOne
open RMA
section Lattice
variable {L:Type*} [CRL L]
end Lattice
section OneMod
variable {K:Type} [Field K] {M:FMS.{0} K} {y:M.F} {ρ:ℕ}
/-- 构造BinFm.IntStep所需见证 -/
theorem inlOnePos {r:ℝ} (h:y.LowS r) {θ:ℝ} (hθ:θ ∈ Set.Ico (0:ℝ) 1) :
    BinFm.IntStep ((y.discretize 1 θ one_pos).shift (-θ)) (⌈r⌉₊ + 1) := by
  have step: ∀ a, ((y.discretize 1 θ one_pos).shift (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
  have hr := Nat.le_ceil r
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩
  · rw [step, Int.ceil_neg, Int.floor_natCast]
    refine h.low _ ?_
    push_cast
    linarith [hθ.2]
  · rw [step, Int.ceil_add_one, Int.ceil_natCast]
    refine h.high _ ?_
    push_cast
    linarith [hθ.1]
/-- 推出BinFm.IntStep (A.actFil g y) ρ -/
theorem mapTopBot {A:GsGeo K} {y:A.M.F} (h:BinFm.IntStep y ρ) (g:renamingGroup MAI):BinFm.IntStep (A.actFil g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (SMS.Hom.appEqTop _),
    (congrArg _ h.2.2).trans (SMS.Hom.appEqBot _)⟩
end OneMod
section HyperbolicPoints
variable {A:AGG} (d:ArakDeg A) {y z:A.M.F}
/-- 推出totalRank (A.M.Sub Unit)=1 -/
theorem matE7 (A:AGG):totalRank (A.M.Sub Unit) = 1 := A.mass
/-- 化简得d.D (y.shift c)=d.D y -/
theorem natAbs5 (y:A.M.F) (c:ℝ):d.D (y.shift c) = d.D y := by
  simpa using d.natAbsEqMul2 1 c y
/-- 选取y满足A.IsFinGenerated -/
theorem exAlgRange (xEqZero:A.IsFinGenerated y) (t:ℝ≥0): ∃ y', A.IsFinGenerated y' ∧ d.D y' ≤ t*d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, BinFm.IntStep y ρ → BinFm.IntStep y' (⌈(t:ℝ)*ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.mul24 (xEqZero.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).shift (-θ), ((xEqZero.smul t).inlBd θ one_pos).natAbsA _, ?_, ?_,
    fun ρ h => inlOnePos (h.exComputableCase.smul t) hθ⟩
  · rw [natAbs5, ← d.natAbsEqMul2 t 0 y, L2F.natAbsEqX]
    exact hD
  · have shift := L2F.dist14 (matE7 A) ((t • y).discretize 1 θ one_pos) (-θ)
    have round := L2F.distLeMul (θ := θ) one_pos (t • y)
    rw [matE7, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).shift (-θ)) ((t • y).discretize 1 θ one_pos) (t • y), hθ.2]
/-- 用和控制d.D -/
theorem logBd70 {C:ℝ} (hC:0 ≤ C) (box:d.LogLog C) {r:ℕ} (hr:1 ≤ r) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z)
    (hy:BinFm.IntStep y r) (hz:BinFm.IntStep z r):d.D (APF.RMA.box y z) ≤ d.D y+d.D z+2*C*(r:ℝ)^2 := by
  have hr':(1:ℝ) ≤ r := by exact_mod_cast hr
  have main := d.logBd30 (AGG.CharZeroInj.triv A) box one_pos hr' xEqZero sr8 (suppMonomialIff.2 hy) (suppMonomialIff.2 hz)
  simp only [d.trivE, div_one] at main
  have log:Real.log (2*r) ≤ 2*r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith:(0:ℝ) ≤ r))
  linarith
end HyperbolicPoints
end APF.Ultralimits.TransIsLtOne
end
end

/- P.M61577 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
open RMA
variable {A:AGG} (d:ArakDeg A) {y z:A.M.F}
/-- 选取y满足A.IsFinGenerated -/
theorem suppLeDist (xEqZero:A.IsFinGenerated y) {r:ℝ} (hy:y.LowS r) (t:ℝ≥0) :
    ∃ y', A.IsFinGenerated y' ∧ BinFm.IntStep y' (⌈(t:ℝ)*r⌉₊ + 1) ∧ d.D y' ≤ t*d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.mul24 (xEqZero.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).shift (-θ), ((xEqZero.smul t).inlBd θ one_pos).natAbsA _,
    TransIsLtOne.inlOnePos (hy.smul t) hθ, ?_, ?_⟩
  · rw [TransIsLtOne.natAbs5, ← d.natAbsEqMul2 t 0 y, L2F.natAbsEqX]
    exact hD
  · have shift := L2F.dist14 (TransIsLtOne.matE7 A) ((t • y).discretize 1 θ one_pos) (-θ)
    have round := L2F.distLeMul (θ := θ) one_pos (t • y)
    rw [TransIsLtOne.matE7, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).shift (-θ)) ((t • y).discretize 1 θ one_pos) (t • y), hθ.2]
/-- 用和控制对数 -/
theorem scalarLePow {C:ℝ} (hA:d.NumMap C) {r:ℕ} (hr:1 ≤ r) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z)
    (hy:BinFm.IntStep y r) (hz:BinFm.IntStep z r) (T:Finset Nat.Primes) :
    d.D (APF.RMA.box y z) + ∑ P ∈ T, A.scalarIm P y z*Real.log P ≤ d.D y+d.D z+2*C*(r:ℝ)^2 := by
  have hr':(1:ℝ) ≤ r := by exact_mod_cast hr
  have my := suppMonomialIff.2 hy
  have idealMvPolynomial := suppMonomialIff.2 hz
  have box := hA.box y z 1 r one_pos hr' xEqZero sr8 my idealMvPolynomial
  have part := (d.summGtLog2 one_pos xEqZero sr8 my idealMvPolynomial).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y z)
  have log:Real.log (2*r) ≤ 2*r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith:(0:ℝ) ≤ r))
  simp only [ArakDeg.primesLog, div_one] at box
  simp only [mul_comm (A.scalarIm _ y z)]
  linarith
variable {ι:Type} (y:ι → A.M.F)
/-- 要求BoxH含fin及mean -/
structure BoxH (C:ℝ) (ρ:ℕ) (s:Finset ι) (Y:A.M.F) (err:Nat.Primes → ℝ):Prop where
  fin:A.IsFinGenerated Y
  mean:Y.mom1 = ∑ l ∈ s, (y l).mom1
  valueNonneg_13: ∀ P, 0 ≤ err P
  height: ∀ T:Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P*Real.log P ≤ ∑ l ∈ s, d.D (y l)+s.card*(2*C*(ρ:ℝ)^2)
  red: ∀ (P:Nat.Primes) {W:Type} [AddCommMonoid W] (f:W → (A.res P).M.F) (a:ι → W), f 0 = 0 →
    (∀ u v, f (u+v) = (APF.RMA.box (f u) (f v))) →
    dist (A.reduceFil P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.reduceFil P (y l)) (f (a l))+s.card * √(8*ρ*err P)
/-- 选取Y满足BinFm.IntStep -/
theorem exErrMonomial {C:ℝ} (hA:d.NumMap C) {r ρ:ℕ} (hρ:1 ≤ ρ) (fin: ∀ l, A.IsFinGenerated (y l))
    (lab: ∀ l, BinFm.IntStep (y l) r) (s:Finset ι) (hs:s.card*r ≤ ρ) :
    ∃ Y err, BinFm.IntStep Y (s.card*r) ∧ BoxH d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _), .aevalIff, by simp [L2F.valEqZero6], fun _ => le_rfl,
      fun T => by simp [d.depEqOne], fun P W _ f a f₀ _ => ?_⟩
    have:A.reduceFil P 0 = 0 := by simpa using AGG.resE P 0 (0:A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, core14, h⟩ := ih (by omega)
    have hSuppEqLab:BinFm.IntStep (y l) ρ := (lab l).lam2 (by omega)
    have hSuppEqLam:BinFm.IntStep Y ρ := core14.lam2 (by omega)
    have col := fun P => AGG.scalarNonneg P (y l) Y
    refine ⟨(APF.RMA.box (y l) Y), fun P => A.scalarIm P (y l) Y+err P, ((lab l).castBox core14).lam2 ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.valueNonneg_13 P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [L2F.addE, h.mean, Finset.sum_cons]
    · have step := scalarLePow d hA hρ (fin l) h.fin hSuppEqLab hSuppEqLam T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.distLeIm one_pos (fin l) h.fin (suppMonomialIff.2 hSuppEqLab) (suppMonomialIff.2 hSuppEqLam) P).1
      have mono: ∀ {e:ℝ}, e ≤ A.scalarIm P (y l) Y+err P → √(8*ρ*e) ≤ √(8*ρ*(A.scalarIm P (y l) Y+err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.valueNonneg_13 P)))
      have toLexE := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := distBd (A.reduceFil P (y l)) (A.reduceFil P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have triA := dist_triangle (A.reduceFil P (APF.RMA.box (y l) Y)) (APF.RMA.box (A.reduceFil P (y l)) (A.reduceFil P Y)) (APF.RMA.box (f (a l)) (f (∑ l ∈ s, a l)))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]
end APF.Ultralimits.BddDeg
end
end

/- P.M80834 -/
section
namespace APF.DCB.LevelRed.DualNum
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {𝒜:SmCand} {D IsSymmSubCondition X Λ R:Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] [Fintype Λ] [Fintype R]
  {π:D → Equiv.Perm X} {cl:mid6 D IsSymmSubCondition → Bool → Fin 𝒜.z → Λ} {c c₁ N K B:ℕ}
  {n:mid6 D IsSymmSubCondition → X → (R → F) → ℕ} {V:(R → F) → (𝒜.sm23 → 𝒜.W) → sm3}
section data
variable {z:ℕ} [Fact (2 ≤ z)] (n) (bit:(FamSym D IsSymmSubCondition × X) × Fin z → Bool ⊕ Unit → R) (o:X) (ω:R → F) (g:FamSym D IsSymmSubCondition)
/-- 通过ω构造smCard2 -/
def smCard2 (j:Fin z):dualNum := fun b => ω (bit ((g, o), j) b)
/-- 由injInj构造evalGtE -/
def evalGtE:sm69 :=
  (injInj (n · · ω) o g, fun row => sgEval (RowSm row (toAffPt (injInj (n · · ω) o g)) fun j => encodeBd2 (smCard2 bit o ω g j)))
/-- 由sgEval构造inl11 -/
def inl11:ℕ := sgEval fun j:Fin z => j < toAffPt (injInj (n · · ω) o g) ∧ (encodeBd2 (smCard2 bit o ω g j)).isRight
variable {n} {Γ:RealDep (Fin z) z}
omit [Fintype X] [Fintype R] in
/-- 由单调性传递MonoH条件 -/
lemma monoCard (hn: ∀ k o, MonoH Γ c (n k o)) :
    MonoH Γ (card (FamSym D IsSymmSubCondition)*(14*c+1400+2)+(14*c+1400)) (evalGtE n bit o) := by
  refine MonoH.prodSubms fun g => ?_
  have len:MonoH Γ _ fun ω => injInj (n · · ω) o g := (hn (toAffPt6 g) o).evalEqZero (hn (exp5 g) o)
  exact (len.evalEqZero (MonoH.prodSubms fun row => len.cardGt12 (fun t:Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < toAffPt s ∧ t.2 < elimRow row (encodeBd2 b)) (sr5.fin.inlMemInr (sr5.coeffEqSupp _)))).mono (by simp; omega)
end data
/-- 用积定义sm303 -/
def sm303 (π:D → Equiv.Perm X) (cl:mid6 D IsSymmSubCondition → Bool → Fin 𝒜.z → Λ) (n:mid6 D IsSymmSubCondition → X → (R → F) → ℕ)
    (bit:(FamSym D IsSymmSubCondition × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ:Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → sm3)
    (ω:R → F) (a:X × FrameH D IsSymmSubCondition → Λ → 𝒜.W):sm3 :=
  adjTop (sumSm2 π cl (n · · ω) a) * ∏ g, ∏ o, mul50 (𝓦 := 𝒜.relativeAt3) ψ (toAffPt (injInj (n · · ω) o g))
    (ofNat2 cl g (injInj (n · · ω) o g)) (fun j => encodeBd2 (smCard2 bit o ω g j))
    (∀ j:Fin 𝒜.z, ActValid (j < toAffPt (injInj (n · · ω) o g)) (smCard2 bit o ω g j)) fun v => a (injInj2 π g v o)
/-- 按左右分支定义lab' -/
abbrev lab' {U:Type} (lab:R → Option (ℕ × Bool)) (i:ℕ):R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim lab fun r => r.2.elim (fun c => some (i, c)) fun _ => none
/-- 选取V满足DepSmDep -/
lemma pSExpand {lab:R → Option (ℕ × Bool)} {ψ:Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → sm3} (ok:𝒜.SrLam)
    (hk:𝒜.k < 𝒜.km) (hψ: ∀ x, ConstSaturation 𝒜.𝓕.D (𝒜.P.i₀+𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x+ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR:DepSmDep 𝒜.P 𝒜.k 𝒜.f lab V) (hn: ∀ k o ω, n k o ω ≤ 𝒜.z) (h1:card R ≤ 𝒜.nb)
    (h2:card (X × FrameH D IsSymmSubCondition)*𝒜.Γ.logLeRk2 c ≤ 𝒜.nb) (h3:card ((FamSym D IsSymmSubCondition × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h:mvP2 𝒜 c N (ValH 𝒜.σ₁ lab) V fun ω (a:X × FrameH D IsSymmSubCondition → Λ → 𝒜.W) => adjTop (∀ k o (j:Fin 𝒜.z), j < n k o ω →
      a (valLtOne3 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (valLtOne3 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', DepSmDep 𝒜.P (𝒜.k+1) 𝒜.f (lab' (U := (FamSym D IsSymmSubCondition × X) × Fin 𝒜.z) lab (𝒜.P.i₀+𝒜.k)) V' ∧
      mvP2 (𝒜.next 1) c N (ValH 𝒜.σ₁ (lab' lab (𝒜.P.i₀+𝒜.k))) V'
        (sm303 (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := mvP2.polyE2 (U := (FamSym D IsSymmSubCondition × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => sumSm2 π cl (n · · κ) a) _
    (fun κ a u => matA30 (ψ · (unifEqRoot π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < toAffPt (injInj (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => sm41 (ψ · (unifEqRoot π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < toAffPt (injInj (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => actMat (ok.1 ▸ hψ _)) (fun κ a u => matEqInl5) (fun κ a u b => submEqZero6) h1 h2 h3
    (h.congr fun κ a => by rw [prodId, mul11]; exact (propextExactsEq (condIffInj (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [sm303, Fintype.prod_prod_type (α₁ := FamSym D IsSymmSubCondition × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (smEqMulE _).symm)
variable {bit:(FamSym D IsSymmSubCondition × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G:(R → F) → Prop}
omit [Fintype X] [Fintype Λ] [Fintype R] in
/-- 由单调性传递MonoH条件 -/
lemma monoGtSm (A:IsCptIsOpenCond 𝒜.W) (o:X) (hμ:MonoH 𝒜.Γ c₁ (evalGtE n bit o)) (g:FamSym D IsSymmSubCondition) (v:Fin 4) (j:Option (Fin 𝒜.z)) :
    MonoH 𝒜.Γ (19*c₁+6000) fun ω => sm256 (𝓦 := 𝒜.relativeAt3) A (!opt (evalGtE n bit o ω)) (toAffPt (injInj (n · · ω) o g))
      (ofNat2 cl g (injInj (n · · ω) o g)) (fun j => encodeBd2 (smCard2 bit o ω g j))
      (∀ j:Fin 𝒜.z, ActValid (j < toAffPt (injInj (n · · ω) o g)) (smCard2 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.cardGt12 (fun j => bit ((g, o), j)) (fun j s b => ¬ ActValid (j < toAffPt (s g).1) b) sr5.fin).map
      fun m _ => adjTop (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have maximalEqLog := MonoH.prodSubms fun i:Fin 8 => hμ.cardGt12 (fun t:Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < toAffPt (s g).1 ∧ t.2 < elimRow (!opt s) (encodeBd2 b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (sr5.fin.inlMemInr (sr5.coeffEqSupp _))
    refine ((((hμ.evalEqZero (MonoH.cardGt9 (bit ((g, o), j)))).evalEqZero maximalEqLog).map fun s => sm262 (𝓦 := 𝒜.relativeAt3) A (!opt s.1.1)
      (toAffPt (s.1.1 g).1) (ofNat2 cl g (s.1.1 g).1) v j (encodeBd2 s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [sm256, Option.elim, rkLeMinpoly, ← depE3]; rfl
omit [Fintype R] in
/-- 逐项比较传递mvP2条件 -/
lemma mvPGtBit {A:IsCptIsOpenCond 𝒜.W} {ψ:Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → sm3} (hA: ∀ row s side, 𝒜.RelativeAt _ (A row s side))
    (hψ: ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hμ: ∀ o, MonoH 𝒜.Γ c₁ (evalGtE n bit o)) (hn: ∀ k o ω, n k o ω ≤ K) (hK:2*K ≤ 𝒜.z)
    (hB: ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h:mvP2 𝒜 c N G V (sm303 π cl n bit ψ)) :
    mvP2 𝒜 (c+card (FamSym D IsSymmSubCondition × Fin 4)+(19*c₁+6000)+3+2) (N+(13*B+4*card (FamSym D IsSymmSubCondition)*card X)) G V
      fun ω a => adjTop (InlInj π cl (n · · ω) (evalGtE n bit · ω) (fun o => opt (evalGtE n bit o ω)) a) := by
  refine (mvP2.opMvP2 (SmBind := fun ω a => adjTop (sumSm2 π cl (n · · ω) a)) ((sr5.coeffEqSupp Bool).inlMemInr sr5.fin) ?_ (injInj2 π) (injInjInj π)
    (fun g o v u => ?_) (fun g o => monoGtSm A o (hμ o) g)
    (fun g o ω => mulRow (𝓦 := 𝒜.relativeAt3) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (mul11 ..).symm
  · have := 𝒜.hz.out; simp [sr5]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => LenH (toAffPt (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := injInjBd (n := (n · · ω)) o g; have := hn (toAffPt6 g) o ω; omega
  · have h1: ∑ g, ∑ o, n (toAffPt6 g) o ω ≤ B := le_trans (by rw [sum117]; omega) (hB ω hω)
    have h2: ∑ g, ∑ o, toAffPt (injInj (n · · ω) o g)*4 ≤ ∑ g, ∑ o, n (toAffPt6 g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (injInjBd (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith
omit [Fintype X] [Fintype Λ] [Fintype R] in
/-- 由单调性传递MonoH条件 -/
lemma monoGt {μ:X → (R → F) → FamSym D IsSymmSubCondition → sm69} {op:X → (R → F) → Bool} (hn: ∀ k o, MonoH 𝒜.Γ c₁ (n k o))
    (hμ: ∀ o, MonoH 𝒜.Γ c₁ (μ o)) (ho: ∀ o, MonoH 𝒜.Γ c₁ (op o)) (q p o) :
    MonoH 𝒜.Γ (card (isLeftIsRight D IsSymmSubCondition)*(c₁+2)+3*c₁+4) fun ω => valLePow π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((MonoH.prodSubms fun k:isLeftIsRight D IsSymmSubCondition => hn k o).evalEqZero ((ho o).evalEqZero (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => condInl cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).evalEqZero (ho o)).mono (by omega)).map fun s => cond4 cl s.1 s.2 g p
omit [Fintype R] in
/-- 由同余性传递mvP2条件 -/
lemma mvPCard {μ:X → (R → F) → FamSym D IsSymmSubCondition → sm69} {op:X → (R → F) → Bool} (ho: ∀ o, MonoH 𝒜.Γ c₁ (op o))
    (hμ: ∀ o ω g, (μ o ω g).1 = injInj (n · · ω) o g)
    (h:mvP2 𝒜 c N G V fun ω a => adjTop (InlInj π cl (n · · ω) (μ · ω) (op · ω) a)) :
    mvP2 𝒜 (card (FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition)+c+2*c₁+414) N G V fun ω (a:X → srMvP2 D IsSymmSubCondition Λ 𝒜.z → 𝒜.W) =>
      adjTop (∀ q o p (j:Fin 𝒜.z), j < (valLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (sumLeIsNonarchimedean π q (valLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((valLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (sumLeIsNonarchimedean π q (valLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((valLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.surjIffVal (fun ω x => saInl π (op x.1 ω) x) (fun y => ((degEqVal π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [saInl])
    fun y => (ho ((degEqVal π y.2.2)⁻¹ y.1)).map fun s => saInl π s ((degEqVal π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => propextExactsEq (iffAssocCongr (hμ · ω) a)
section good
variable {U:Type} [Fintype U] {lab:R → Option (ℕ × Bool)} {i σ:ℕ} {ω:R ⊕ U × (Bool ⊕ Unit) → F}
/-- 化简传递ValH条件 -/
lemma valGtInl (h:ValH σ (lab' lab i) ω):ValH σ lab fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
/-- 用σ控制sgEval -/
lemma inrBd4 (h:ValH σ (lab' lab i) ω) (b:Bool):sgEval (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good
omit [Fintype R] in
/-- 反证时用2*(𝒜.z*σ)控制和式 -/
lemma inlLeCard {σ:ℕ} {ω:R → F} (h: ∀ b, sgEval (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, inl11 n bit o ω g^2 ≤ 2*(𝒜.z*σ) := by
  have one: ∀ o g, inl11 n bit o ω g ≤ ∑ b, sgEval fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [inl11, sum17, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (inl33 h0.2) (by simp [smCard2, *])
  have all: ∑ o, ∑ g, inl11 n bit o ω g ≤ 2*σ := calc
    _ ≤ ∑ b, sgEval fun u => ω (bit u (.inl b)) = 1 := by
      simp only [sum30 (α := FamSym D IsSymmSubCondition × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2*σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z*inl11 n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((candLe fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith
omit [Fintype Λ] in
omit [Fintype R] in
/-- 用和控制和式 -/
lemma bitLeCard {δ Ψ:ℝ} (hδ:0 < δ) {σ:ℕ} {ω:R → F} (hn: ∀ k o, n k o ω ≤ 𝒜.z)
    (h: ∀ b, sgEval (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ: ∑ k, ∑ o, (n k o ω:ℝ)^2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((valLePow π cl (n · · ω) (evalGtE n bit · ω) (fun o => opt (evalGtE n bit o ω)) q p o).valA2:ℝ))^2/finInf q ≤
      (1+δ)*(Ψ/640+card (FamSym D IsSymmSubCondition)*card X)+(1+δ⁻¹)*(2*(𝒜.z*σ)) := by
  have node: ∀ o, ∑ q, (∑ p, ((valLePow π cl (n · · ω) (evalGtE n bit · ω) (fun o => opt (evalGtE n bit o ω)) q p o).valA2:ℝ))^2 /
      finInf q ≤ (1+δ)*((∑ k, (n k o ω:ℝ)^2)/640+card (FamSym D IsSymmSubCondition)) +
        (1+δ⁻¹) * ∑ g, (inl11 n bit o ω g:ℝ)^2 := fun o => by
    have h1 := dimLeCard hδ (evalGtE n bit o ω) (inl11 n bit o ω) fun g =>
      addEqIsRight (c := toAffPt (injInj (n · · ω) o g))
        (by have := injInjBd (n := (n · · ω)) o g; have := hn (toAffPt6 g) o; omega) _
    have h2:0 ≤ δ * ∑ k:isLeftIsRight D IsSymmSubCondition, (n k o ω:ℝ)^2 := by positivity
    rw [finInfEqDim, sum117]
    simp only [evalGtE, injInj] at h1 ⊢
    linarith
  have mvPLeRk: ∑ o, ∑ g, (inl11 n bit o ω g:ℝ)^2 ≤ 2*(𝒜.z*σ) := by exact_mod_cast inlLeCard h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X:ℝ)]
  gcongr
end
end APF.DCB.LevelRed.DualNum
end

/- P.M72769 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 按两类分支定义srMvPS -/
abbrev srMvPS (D IsSymmSubCondition:Type) :=
  Σ q:isLeftIsRight D IsSymmSubCondition ⊕ FamSym D IsSymmSubCondition, Fin (q.elim (fun _ => 640) fun _ => 1279)
open APF.DCB.LevelRed.DualNum in
/-- 选取c满足GsDist -/
theorem star (D IsSymmSubCondition:Type) [Fintype D] [Fintype IsSymmSubCondition] (c:ℕ) {δ:ℝ} (hδ:0 < δ) :
    ∃ c', ∀ (𝒜:SmCand) (X:Type) [Fintype X] (π:D → Equiv.Perm X) nR N K (B:ℕ) (Ψ:ℝ), 𝒜.SrLam → 𝒜.k < 𝒜.km →
    smZMod 𝒜.𝓕 𝒜.p (𝒜.P.i₀+𝒜.k) →
    GsDist 𝒜 c nR N (fun (k:D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition) b o => (valLtOne3 π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c'*(K+1) < 𝒜.z → card X*card (D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition)*Ψ ≤ B^2 → nR ≤ 𝒜.nb →
    c'*card X*𝒜.Γ.logLeRk2 c' ≤ 𝒜.nb →
    GsDist (𝒜.next 1) c' (nR+c'*card X*𝒜.z) (N+c'*(B+card X)) (fun (k:srMvPS D IsSymmSubCondition) b => sumLeIsNonarchimedean π k.1 b)
      (c'*(K+1)) ((1+δ)*(Ψ/640)+c'*card X+c'*(𝒜.z*𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩: ∃ ε:ℝ, 0 < ε ∧ (1+ε)^2 = 1+δ :=
    ⟨√(1+δ)-1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1+δ+2*((1+ε)*(1+ε⁻¹)))
  obtain ⟨c₁, hc₁⟩: ∃ c₁, c₁ = card (FamSym D IsSymmSubCondition)*(14*c+1400+2)+(14*c+1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (isLeftIsRight D IsSymmSubCondition ⊕ FamSym D IsSymmSubCondition) (Fin 5) finInf (by rintro (_ | _) <;> simp)
    (card (isLeftIsRight D IsSymmSubCondition)*(c₁+2)+card (FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition)+card (FamSym D IsSymmSubCondition × Fin 4)+22*c₁+7000) hε
  obtain ⟨c', hc'⟩: ∃ c', c' = 2*c₂+40+(t+4)*card (FamSym D IsSymmSubCondition)+t+card (FrameH D IsSymmSubCondition)+c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, lab, V, hR, hExp22, hst, hobAux, hK, hΨ⟩ hz hB hnb htLeRk => ?_⟩
  have hG:4*card (FamSym D IsSymmSubCondition) ≤ (t+4)*card (FamSym D IsSymmSubCondition) := Nat.mul_le_mul_right _ (by omega)
  have hVal8:c₂*(2*K+1)+40*(K+1) ≤ c'*(K+1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K+1) (by omega:2*c₂+40 ≤ c'))
  obtain ⟨V', hHK6, s₁⟩ := pSExpand ok hk hψ hExp22 (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (powBdLe (by omega))) htLeRk)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (sr5.fin.mono (by omega)) powBd79)) htLeRk) hst
  obtain ⟨n', hn'⟩: ∃ n':mid6 D IsSymmSubCondition → X → (R ⊕ ((FamSym D IsSymmSubCondition × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have hMonoEqHn: ∀ k o, MonoH 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (hobAux k o).comp _
  have hK': ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have hMulLeLam: ∀ ω, ValH 𝒜.σ₁ (lab' lab (𝒜.P.i₀+𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω:ℝ)^2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (valGtInl hω)
  have hμ := fun o => hc₁ ▸ monoCard (fun u b => Sum.inr (u, b)) o hMonoEqHn
  have mvPIffEval: ∀ ω o g row, (evalGtE n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8*toAffPt (evalGtE n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    rowLeMul (c := toAffPt (injInj (n' · · ω) o g)) (by have := injInjBd (n := (n' · · ω)) o g; have := hK' (toAffPt6 g) o ω; omega)
  have s₂ := DualNum.mvPGtBit (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => expLeY (hMulLeLam ω hω) hB) s₁
  have s₃ := mvPCard (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => sumLeIsNonarchimedean π q b) _ (2*K) _ (3*B) _ _ V' hHK6
    (fun q b => (sumLeIsNonarchimedean π q b).injective)
    (fun q p o => (monoGt (fun k o => (hMonoEqHn k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => expBd10 (fun _ _ => rfl) (mvPIffEval ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (bddDegMem4 (fun _ _ => rfl) (mvPIffEval ω)).trans (Nat.mul_le_mul_left 3 (expLeY (hMulLeLam ω hω) hB)))
    fun ω hω => bitLeCard (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (inrBd4 hω)
      (hMulLeLam ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have:card (FamSym D IsSymmSubCondition)*3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod,        Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card           X*𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega:31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega:4*card (FamSym D IsSymmSubCondition) ≤ c')]
  · have pos:0 ≤ (1+ε)*(1+ε⁻¹) := by positivity
    have h1:((1+δ)*card (FamSym D IsSymmSubCondition)+c₂:ℝ) ≤ c' := by
      have:t*card (FamSym D IsSymmSubCondition)+c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2:(2*((1+ε)*(1+ε⁻¹)):ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega:t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity:(0:ℝ) ≤ 𝒜.z*𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith
end
end APF.DCB.LevelRed
end

/- P.M60069 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {hyp:ZeroSm2 → AMAlgD → ℕ → Prop} {D IsSymmSubCondition X:Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X]
/-- 将card化为和 -/
lemma card111:card (FrameH D IsSymmSubCondition) = 2*(card D*card D)+card IsSymmSubCondition := by simp
/-- 化简合并和与基数的条件 -/
lemma card137:card (srMvPS D IsSymmSubCondition)+card (FamSym D IsSymmSubCondition) = 640*card (D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition) ∧
    card (FamSym D IsSymmSubCondition) ≤ card (srMvPS D IsSymmSubCondition) := by
  have kinds:card (isLeftIsRight D IsSymmSubCondition)+(card (FamSym D IsSymmSubCondition)+card (FamSym D IsSymmSubCondition)) = card (D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition) := by
    rw [← Fintype.card_of_bijective (elimSubty (D := D) (IsSymmSubCondition := IsSymmSubCondition)), Fintype.card_sum, Fintype.card_sum]
  have sum:card (srMvPS D IsSymmSubCondition) = card (isLeftIsRight D IsSymmSubCondition)*640+card (FamSym D IsSymmSubCondition)*1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega
/-- 使2的幂与2*(d*d)+σ相等 -/
private lemma logPos3 {d:ℕ} (hd:0 < d) :
    ∃ a σ, 2^a = 2*(d*d)+σ ∧ 2^a ≤ 8*(d*d) ∧ 2^a ≤ 2*σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4*(d*d))
  have high := Nat.pow_log_le_self 2 (x := 4*(d*d)) (by positivity)
  refine ⟨Nat.log 2 (4*(d*d))+1, 2^(Nat.log 2 (4*(d*d))+1)-2*(d*d), ?_, ?_, ?_⟩ <;> omega
section Count
variable (h8Aux:card (FrameH D IsSymmSubCondition) ≤ 8*(card D*card D)) (h2:card (FrameH D IsSymmSubCondition) ≤ 2*card IsSymmSubCondition)
include h8Aux in
/-- 用幂控制乘40960的积 -/
lemma cardBd180:40960*card (srMvPS D IsSymmSubCondition) ≤ (40960*card D)^5 := by
  have h := (Nat.le_add_right _ _).trans_eq (card137 (D := D) (IsSymmSubCondition := IsSymmSubCondition)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960*card (srMvPS D IsSymmSubCondition)
      ≤ 40960*(640*(card D*(8*(card D*card D)*(8*(card D*card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960^2*card D^5 := by ring
    _ ≤ 40960^5*card D^5 := by gcongr; norm_num
    _ = (40960*card D)^5 := (mul_pow ..).symm
include h8Aux h2 in
/-- 用积控制基数 -/
lemma cardBd191:(card (srMvPS D IsSymmSubCondition):ℝ) ≤ (1-4*40960⁻¹)*640*card (D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition) := by
  have part:card (D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition) ≤ 16*card (FamSym D IsSymmSubCondition) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D*(card (FrameH D IsSymmSubCondition)*card (FrameH D IsSymmSubCondition)) ≤ card D*(8*(card D*card D)*(2*card IsSymmSubCondition)) := by gcongr
      _ = 16*card (FamSym D IsSymmSubCondition) := by simp only [Fintype.card_prod]; ring
  have hCastLe9 := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (card137 (D := D) (IsSymmSubCondition := IsSymmSubCondition)).1
  push_cast at hCastLe9 sum
  linarith
end Count
omit [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] in
/-- SmBd2对逆元的封闭性 -/
private lemma mulGt54 {prodGe1 s:ℕ} {π:D → Equiv.Perm X} (h:SmBd2 prodGe1 s π) :
    SmBd2 prodGe1 s fun k:srMvPS D IsSymmSubCondition => sumLeIsNonarchimedean π k.1 true*(sumLeIsNonarchimedean π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hCommState_2, comm⟩ := h
  have hSgEquivEqBy2: ∀ l:FrameH D IsSymmSubCondition, degEqVal π l ∈ sgEquiv3 e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have hSgEquivEqBy3: ∀ (q:isLeftIsRight D IsSymmSubCondition ⊕ FamSym D IsSymmSubCondition) b, sumLeIsNonarchimedean π q b ∈ sgEquiv3 e := by
    rintro (k | g) (_ | _)
    exacts [hSgEquivEqBy2 _, mul_mem (hSgEquivEqBy2 _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, hCommState_2, fun k => mul_mem (hSgEquivEqBy3 _ _) (inv_mem (hSgEquivEqBy3 _ _))⟩
/-- 用和控制乘x'的积 -/
private lemma mulLePow62 {x x' d L c:ℕ} {δ Ψ toAffinePoint_50 Φ toExtA:ℝ} (hδ:0 ≤ δ) (hx:x' ≤ toExtA) (hΦ:x*d*Ψ ≤ Φ)
    (h:x'*L^2*toAffinePoint_50 ≤ (1+δ)*x*Ψ+c*x'^2) :
    x'*(d*(L*L):ℕ)*toAffinePoint_50 ≤ (1+δ)*Φ+(d*c:ℕ)*toExtA^2 :=
  calc x'*(d*(L*L):ℕ)*toAffinePoint_50 = d*(x'*L^2*toAffinePoint_50) := by push_cast; ring
    _ ≤ d*((1+δ)*x*Ψ+c*x'^2) := by gcongr
    _ = (1+δ)*(x*d*Ψ)+(d*c:ℕ)*x'^2 := by push_cast;       ring
    _ ≤ (1+δ)*Φ+(d*c:ℕ)*toExtA^2 := by gcongr
/-- 用幂控制和 -/
private lemma powBd898 {u B:ℕ} {δ Φ toExtA:ℝ} (hValueNonneg:0 ≤ δ) (hδ:δ ≤ 1) (hClBallMem:0 ≤ toExtA) (hX:toExtA ≤ B)
    (hΦ:Φ ≤ B^2):(1+δ)*Φ+u*toExtA^2 ≤ ((u+2)*B:ℕ)^2 :=
  calc (1+δ)*Φ+u*toExtA^2 ≤ (1+δ)*B^2+u*B^2 := by gcongr
    _ ≤ (1+1:ℝ)*B^2+u*B^2 := by gcongr
    _ = (u+2:ℝ)*B^2 := by ring
    _ ≤ (u+2:ℝ)^2*B^2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u+2)*B:ℕ)^2 := by push_cast; ring
/-- 用和控制乘x的积 -/
private lemma addLePow120 {x A m u c t:ℕ} {δ y Ψ Φ toExtA:ℝ} (hValueNonneg:0 ≤ δ) (hδ:4*δ ≤ 1) (hΨ:0 ≤ Ψ) (hΦ:0 ≤ Φ)
    (hx:x ≤ toExtA) (hy0:0 ≤ y) (hy:y ≤ toExtA) (hm:m ≤ (1-4*δ)*640*A) (ht:u+2*(m*c) ≤ t)
    (h:x*A*Ψ ≤ (1+δ)*Φ+u*toExtA^2) :
    x*m*((1+δ)*(Ψ/640)+c*x+c*y) ≤ (1-δ)*Φ+t*toExtA^2 := by
  have hX:0 ≤ toExtA := hy0.trans hy
  have ht':(u+2*(m*c):ℝ) ≤ t := by exact_mod_cast ht
  have pos:0 ≤ 1-4*δ := by linarith
  have once:(1-4*δ)*(1+δ) ≤ 1 := by nlinarith
  have valuationDistinct_2:(1-4*δ)*(1+δ)*(1+δ) ≤ 1-δ := by nlinarith [mul_nonneg hValueNonneg (mul_nonneg hValueNonneg hValueNonneg)]
  have main:x*m*((1+δ)*(Ψ/640)) ≤ (1-δ)*Φ+u*toExtA^2 :=
    calc x*m*((1+δ)*(Ψ/640)) ≤ x*((1-4*δ)*640*A)*((1+δ)*(Ψ/640)) := by gcongr
      _ = (1-4*δ)*(1+δ)*(x*A*Ψ) := by ring
      _ ≤ (1-4*δ)*(1+δ)*((1+δ)*Φ+u*toExtA^2) := by gcongr
      _ = (1-4*δ)*(1+δ)*(1+δ)*Φ+(1-4*δ)*(1+δ)*(u*toExtA^2) := by ring
      _ ≤ (1-δ)*Φ+1*(u*toExtA^2) := by gcongr
      _ = (1-δ)*Φ+u*toExtA^2 := by ring
  calc x*m*((1+δ)*(Ψ/640)+c*x+c*y)
      = x*m*((1+δ)*(Ψ/640))+m*c*(x*x+x*y) := by ring
    _ ≤ (1-δ)*Φ+u*toExtA^2+m*c*(toExtA*toExtA+toExtA*toExtA) := by gcongr
    _ = (1-δ)*Φ+(u+2*(m*c))*toExtA^2 := by ring
    _ ≤ (1-δ)*Φ+t*toExtA^2 := by gcongr
/-- 改写得card X'*2≤card X -/
private lemma cardBd148 {X' C L:Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL:2 ≤ card L) (ε:X' × (C → L) ≃ X):card X'*2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))
/-- 选取t满足OrderSm -/
lemma exCardMerge (hh: ∀ 𝓕 p j, hyp 𝓕 p j → smZMod 𝓕 p j) {a:ℕ} (hL:card (FrameH D IsSymmSubCondition) = 2^a)
    (hL2:2 ≤ card (FrameH D IsSymmSubCondition))
    (mvP4:(card (srMvPS D IsSymmSubCondition):ℝ) ≤ (1-4*40960⁻¹)*640*card (D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition)) (c:ℕ) :
    ∃ t f, OrderSm hyp D (srMvPS D IsSymmSubCondition) 1 (1-40960⁻¹) (1/2) c t f := by
  have hδ:(0:ℝ) < 40960⁻¹ := by norm_num
  have hCardEqPow_4:card (zMod a) = 2^a := by simp
  obtain ⟨c₁, merge⟩ := condLeCard D (zMod a) (FrameH D IsSymmSubCondition) (Fin (2*card D+1)) (by simp)
    (Fintype.equivOfCardEq (hCardEqPow_4.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D IsSymmSubCondition c₁ hδ
  obtain ⟨t, h₁, hOffDiag, hd, hLam8, hcountA⟩: ∃ t, c₁ ≤ t ∧ c₁*c₂+c₂ ≤ t ∧ card D+1 ≤ t ∧
      card D*c₁+2*(card (srMvPS D IsSymmSubCondition)*c₂) ≤ t ∧ 6+c₂*(card D*c₁+3) ≤ t :=
    ⟨c₁+(c₁*c₂+c₂)+(card D+1)+(card D*c₁+2*(card (srMvPS D IsSymmSubCondition)*c₂))+(6+c₂*(card D*c₁+3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2*card D+1) → zMod a),
    fun 𝒜 nR N K prodGe1 s B toExtA Φ ok hy injRingHom sd hΦ H => ?_⟩
  have hX := H.valNonneg108
  obtain ⟨X, _, _, π, Ψ, hCommState, sym, state, contDiffAtE⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.mulLtPow (by omega))
  obtain ⟨toAffinePoint_50, hMergeLift, hMergeLift_2⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.addStrictBd2 h₁) (contDiffAtE.trans hΦ)
  have mulReal:(card X':ℝ)*2 ≤ toExtA :=
    le_trans (by exact_mod_cast cardBd148 (hL2.trans_eq (hL.trans hCardEqPow_4.symm)) ε) hCommState
  have hCard118:(card X':ℝ) ≤ toExtA := by linarith
  have hXB:card X' ≤ B := by exact_mod_cast hCard118.trans sd.nodes
  have hState := mulLePow62 hδ.le hCard118 contDiffAtE hMergeLift_2
  rw [← Fintype.card_prod, ← Fintype.card_prod] at hState
  have load:c₂*(c₁*(K+1)+1) ≤ t*(K+1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ hOffDiag)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D*c₁+2)*B) toAffinePoint_50 ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) hMergeLift (load.trans_lt sd.load)
    (hState.trans (powBd898 hδ.le (by norm_num) hX sd.nodes hΦ)) sd.idxBd
    (sd.mulBd59 (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count:N+6*B+c₂*((card D*c₁+2)*B+card X') ≤ N+t*B :=
    calc N+6*B+c₂*((card D*c₁+2)*B+card X') ≤ N+6*B+c₂*((card D*c₁+2)*B+B) := by gcongr
      _ = N+(6+c₂*(card D*c₁+3))*B := by ring
      _ ≤ N+t*B := by gcongr
  obtain ⟨Y, _, e, hCommState_2, comm⟩ := mulGt54 (IsSymmSubCondition := IsSymmSubCondition) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, hCommState_2.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.valLtOne3 (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have mvPowerSeriesConstantCoeff_4:0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.valNonneg3) contDiffAtE
  exact addLePow120 hδ.le (by norm_num) hMergeLift.valNonneg3 mvPowerSeriesConstantCoeff_4 hCard118 (by positivity) (sd.inlLeCard (by omega)) mvP4 hLam8 hState
/-- 选取σ控制0 -/
lemma cardPos5 (hh: ∀ 𝓕 p j, hyp 𝓕 p j → smZMod 𝓕 p j) (D:Type) [Fintype D] (hD:0 < card D) :
    ∃ σ, 0 < card (srMvPS D (Fin σ)) ∧ 40960*card (srMvPS D (Fin σ)) ≤ (40960*card D)^5 ∧
      ∀ c, ∃ t f, OrderSm hyp D (srMvPS D (Fin σ)) 1 (1-40960⁻¹) (1/2) c t f := by
  obtain ⟨a, σ, ha, h8Aux, h2⟩ := logPos3 hD
  have hL:card (FrameH D (Fin σ)) = 2^a := by rw [card111, Fintype.card_fin, ha]
  have hdd := Nat.mul_pos hD hD
  have hσ:0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ card137.2, cardBd180 (hL ▸ h8Aux), exCardMerge hh hL (by omega)
    (cardBd191 (hL ▸ h8Aux) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity
end
end APF.DCB.LevelRed
end

/- P.M57481 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {D D' D'':Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp:ZeroSm2 → AMAlgD → ℕ → Prop}
/-- 推出SgSm hyp D D 0 1 1 -/
lemma SgSm.reflA:SgSm hyp D D 0 1 1 := iffCongr.2 fun c => ⟨c+1, 0, OrderSm.reflA c⟩
/-- 构造SgSm所需见证 -/
lemma SgSm.trans {e e' l l' w w'} (h:SgSm hyp D D' e l w) (h':SgSm hyp D' D'' e' l' w') (hAlgNeZero:0 ≤ l) (hl:0 ≤ l')
    (hw0:0 < w) (hw:w ≤ 1):SgSm hyp D D'' (e+e') (l'*l) (w'*w) := by
  refine iffCongr.2 fun c => ?_
  obtain ⟨a, f, first⟩ := iffCongr.1 h c
  obtain ⟨b, g, second⟩ := iffCongr.1 h' a
  obtain ⟨m, t, hc⟩ := exExGeNonneg hAlgNeZero hl hw0 a b
  exact ⟨t, g+f, first.trans second hc hAlgNeZero hw0.le hw⟩
/-- 构造SgSm所需见证 -/
theorem imp26 (D:Type) [Fintype D] {r:ℕ} (hr:0 < r):SgSm hyp D (Σ _:D, Fin r) 0 2 1 :=
  iffCongr.2 fun c => (exCardComm D hr c).imp fun _t h => ⟨0, h⟩
/-- 选取D控制0 -/
theorem cardPos2 (hh: ∀ 𝓕 p j, hyp 𝓕 p j → smZMod 𝓕 p j) (D:Type) [Fintype D] (hD:0 < card D) :
    ∃ (D':Type) (_:Fintype D'), 0 < card D' ∧ 40960*card D' ≤ (40960*card D)^5 ∧
    SgSm hyp D D' 1 (1-(40960:ℝ)⁻¹) (1/2) := by
  obtain ⟨σ, pos, size, move⟩ := cardPos5 hh D hD
  exact ⟨srMvPS D (Fin σ), inferInstance, pos, size, iffCongr.2 move⟩
/-- 验证二进循环的SgSm -/
theorem elimCardLam (D:Type) {G₁ G:Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld:ℕ} (hk:2^k ≤ 4*card D) (port:D × Bool ↪ zMod k) {f₁:G₁ → Equiv.Perm (zMod k)}
    {fl:G → Equiv.Perm (zMod k)} (hh: ∀ 𝓕 p j, hyp 𝓕 p j → RelativeEquiv 𝓕 p j fl β ld)
    (hR:smFld f₁ (card G) β (ld+1) lam):SgSm hyp D (elimCard G₁ G) 1 (192*lam+24) 1 :=
  iffCongr.2 (exElimLam D hk port hh hR)
/-- 选取c使InjNat hyp D c f e -/
lemma oneLtLog {e l w} (h:SgSm hyp D D e l w) (hl:l ≤ 1/8) (hw:w ≤ 1/2): ∃ c f, InjNat hyp D c f e := by
  obtain ⟨c, f, move⟩ := iffCongr.1 h 0
  obtain ⟨C, hC⟩ := move.oneLtLog hl hw
  exact ⟨C, f, hC⟩
/-- 选取D控制0 -/
private lemma cardPos12 (hh: ∀ 𝓕 p j, hyp 𝓕 p j → smZMod 𝓕 p j) (D:Type) [Fintype D] (hD:0 < card D) (j:ℕ) :
    ∃ (D':Type) (_:Fintype D'), 0 < card D' ∧ 40960*card D' ≤ (40960*card D)^5^j ∧
      SgSm hyp D D' j ((1-(40960:ℝ)⁻¹)^j) ((1/2)^j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using SgSm.reflA⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', logGt_2, moveEqStep⟩ := cardPos2 hh D' pos
    refine ⟨D'', inferInstance, pos', logGt_2.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1-_), pow_succ' (1/2)]
      exact move.trans moveEqStep (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
/-- 多项式估算得2*d≤2^k -/
private lemma mulLePow35 {e p k g d:ℕ} (he:2 ≤ e) (hk:(2+2*(6*e+2)*p+4*p)^2 ≤ k)
    (hg:g^(2*p) ≤ 2^k) (hd:e*d ≤ (e*(6*(4^(k.sqrt+1)*g)))^p):2*d ≤ 2^k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent:(e*6+2*(k.sqrt+1))*(2*p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2*(6*e+2)*p) (by omega:1 ≤ k.sqrt)]
  have base:e*6*4^(k.sqrt+1) ≤ 2^(e*6+2*(k.sqrt+1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have equivGt:(e*6*4^(k.sqrt+1))^(2*p) ≤ 2^k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact sub7 exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e*(6*(4^(k.sqrt+1)*g)))^p)^2 = (e*6*4^(k.sqrt+1))^(2*p)*g^(2*p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2^k*2^k := Nat.mul_le_mul equivGt hg
    _ = (2^k)^2 := (sq _).symm
/-- 选取r控制0 -/
private lemma pEqInl {k:ℕ} (hD:0 < card D) (hk:2*card D ≤ 2^k) :
    ∃ r, 0 < r ∧ 2^k ≤ 4*card (Σ _:D, Fin r) ∧ Nonempty ((Σ _:D, Fin r) × Bool ↪ zMod k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2^k) (2*card D)
  have high := Nat.lt_mul_div_succ (2^k) (by omega:0 < 2*card D)
  generalize 2^k/(2*card D) = r at pos low high
  have hCard74:card (Σ _:D, Fin r) = card D*r := by simp
  have hCardEqPow_3:card (zMod k) = 2^k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [hCard74]
    nlinarith
  · rw [Fintype.card_prod, hCard74, hCardEqPow_3, Fintype.card_bool]
    linarith
/-- 选取n控制4 -/
theorem inlStrictBd (hC:LamEquiv):EquivPerm3 := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity:(0:ℝ) < 1/(16*(192*lam+24)))
    (by norm_num:1-(40960:ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0:j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have mulReal:(1/2:ℝ)^j ≤ 1/2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2*5^j, (2+2*(6*40960+2)*5^j+4*5^j)^2, fun k hk G _ fl β ld hG hEBd2 hβ hLdNonneg => ?_⟩
  obtain ⟨f₁, equivGt⟩ := hC k (k.sqrt+1) (card G) β (ld+1) (Nat.lt_succ_sqrt k).le hβ hLdNonneg
  have:Nonempty (Fin (2*4^(k.sqrt+1))) := ⟨⟨0, by positivity⟩⟩
  have:Nonempty G := Fintype.card_pos_iff.1 hG
  have hCardEqSqrt:card (elimCard (Fin (2*4^(k.sqrt+1))) G) = 6*(4^(k.sqrt+1)*card G) := by
    rw [card57, Fintype.card_fin]
    ring
  have hSqrt25:0 < 4^(k.sqrt+1)*card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := cardPos12 (hyp := fun 𝓕 p j => smZMod 𝓕 p j ∧ RelativeEquiv 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (elimCard (Fin (2*4^(k.sqrt+1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := pEqInl pos (mulLePow35 (by norm_num) hk hEBd2 (hCardEqSqrt ▸ size))
  have round := (stars.trans (imp26 D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (elimCardLam _ fill port (fun _ _ _ => And.right) equivGt) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := oneLtLog round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩
end
end APF.DCB.LevelRed
end

/- P.M60497 -/
section
namespace APF.DCB.ClogLeClog
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
/-- 选取W₁控制乘W的积 -/
lemma powBd618 {x c c₂ C η k W G w v:ℕ} (hx:64*c ≤ x) (hc:0 < c) (h0:0 < c₂) (hC:c₂ ≤ 2^C)
    (hG:c₂ ≤ G) (hw:0 < w) (hη:2*η ≤ k+1) (hW:W*2^k*(x*w) ≤ v) (hvAux:G*2^η*(x*w) ≤ v) :
    ∃ W₁ W' k', W*(2*2^η) ≤ W₁ ∧ G ≤ W₁ ∧ x*(W₁*(3*2^η)*w) ≤ 12*v ∧
      v ≤ x*(W₁*(3*2^η)*w) ∧ c*W₁ ≤ c₂*W' ∧ c₂*(3*2^η) ≤ 2^k' ∧ k' ≤ η+2+C ∧
      W'*2^k'*w ≤ v := by
  have x0:0 < x := by omega
  obtain ⟨d, hd⟩: ∃ d, d = 2^η*(x*w) := ⟨_, rfl⟩
  have d0:0 < d := by rw [hd]; positivity
  obtain ⟨W₁, hW₁⟩: ∃ W₁, W₁ = 4*v/d := ⟨_, rfl⟩
  have up:W₁*d ≤ 4*v := hW₁ ▸ Nat.div_mul_le_self _ _
  have lo:4*v < W₁*d+d := hW₁ ▸ Nat.lt_div_mul_add d0
  have intE:x*(W₁*(3*2^η)*w) = 3*(W₁*d) := by rw [hd]; ring
  have differentiableAt33:G*d ≤ v := by rwa [hd, ← mul_assoc]
  have h2:G ≤ W₁ := hW₁ ▸ (Nat.le_div_iff_mul_le d0).2 (by omega)
  have hd1Aux:d ≤ W₁*d := Nat.le_mul_of_pos_left _ (by omega)
  have cl := clogLeMul h0
  refine ⟨W₁, c*W₁/c₂+1, η+2+Nat.clog 2 c₂, ?_, h2, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · refine hW₁ ▸ (Nat.le_div_iff_mul_le d0).2 ?_
    calc W*(2*2^η)*d = 2*(W*2^(2*η)*(x*w)) := by rw [hd]; ring
      _ ≤ 2*(W*2^(k+1)*(x*w)) := by gcongr
      _ = 4*(W*2^k*(x*w)) := by ring
      _ ≤ 4*v := by omega
  · exact (Nat.lt_mul_div_succ _ h0).le
  · calc c₂*(3*2^η) ≤ 2^Nat.clog 2 c₂*(4*2^η) :=
          Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) (by omega)
      _ = _ := by ring
  · have := (Nat.clog_le_iff_le_pow one_lt_two).2 hC
    omega
  · have e1:(c*W₁/c₂+1)*c₂ ≤ 2*(c*W₁) := by
      have := Nat.div_mul_le_self (c*W₁) c₂
      have:W₁ ≤ c*W₁ := Nat.le_mul_of_pos_left _ hc
      rw [add_mul]; omega
    refine Nat.le_of_mul_le_mul_left ?_ x0
    calc x*((c*W₁/c₂+1)*2^(η+2+Nat.clog 2 c₂)*w)
        = 4*((c*W₁/c₂+1)*2^Nat.clog 2 c₂)*d := by rw [hd]; ring
      _ ≤ 4*((c*W₁/c₂+1)*(2*c₂))*d := by gcongr
      _ = 8*((c*W₁/c₂+1)*c₂)*d := by ring
      _ ≤ 8*(2*(c*W₁))*d := by gcongr
      _ = 16*c*(W₁*d) := by ring
      _ ≤ 16*c*(4*v) := by gcongr
      _ = 64*c*v := by ring
      _ ≤ x*v := by gcongr
variable {x c c₂ C:ℕ} {V:Val.{0}} {frameA:Frame} {T h i₀ i₁ v₀ K n v M:ℕ}
/-- 由单调性传递HFH条件 -/
lemma exLogCard (H:ValFrame2 x c c₂ C) (E:FrameFlat V frameA x C T h i₀ i₁ v₀ K n) (hx:64*c ≤ x) (hc:0 < c) (h0:0 < c₂)
    (hC:c₂ ≤ 2^C) (hv₀:x*v₀ ≤ v) (hT:C*v ≤ 2^T) {i W N k η τ w:ℕ} {p:AddBoxD} (hi:i₀ ≤ i)
    (hi':i+(3+p.epA) ≤ i₁) (hN:N ≤ 2^k) (hk:k ≤ 2*η) (hη:2*η ≤ k+1) (hτ:(τ+η+1)^5 ≤ w)
    (hτ':C*(2*(η+2)+1) ≤ w) (hn:n ∣ w) (hw:48*T ≤ w) (hW:W*2^k*(x*w) ≤ v)
    (hvAux:2^(T/2+C)*2^η*(x*w) ≤ v) (hM:(C+5*10^15)*(K*v*logAbs w) ≤ M)
    (next: ∀ W' k', k' ≤ η+2+C → W'*2^k'*w ≤ v → HFH frameA T h (i+3) p W' (2^k') (2*(η+2)+C) w) :
    HFH frameA T h i (⟨3, M, M, 0, 12*v⟩+p) W N τ (x*w) := by
  obtain ⟨hF, -, pSL, -, tNotMem, K0, -⟩ := id E
  obtain ⟨W₁, W', k', a1, a2, a3, a4A, ackBd2, ackBd3, a7, ackBd5⟩ := powBd618 (G := 2^(T/2+C)) hx hc h0 hC
    (hC.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega) hη hW hvAux
  have x0:0 < x := by omega
  obtain ⟨v₁, hv₁⟩: ∃ v₁, v₁ = W₁*(3*2^η)*w := ⟨_, rfl⟩
  have b1A:v₁ ≤ v := by
    have:12*v₁ ≤ x*v₁ := Nat.mul_le_mul_right _ (by omega)
    rw [← hv₁] at a3; omega
  have b2A:W₁*(3*2^η) ≤ v₁ := hv₁ ▸ Nat.le_mul_of_pos_right _ (by omega)
  have b3A:w ≤ 3*2^η*w := Nat.le_mul_of_pos_left _ (by positivity)
  have step := H V frameA T h i₀ i₁ v₀ K n E i W₁ W' (3*2^η) (η+2) (2*(η+2)) w p hi (by omega)
    (by rw [pow_add]; omega) le_rfl hτ' hn (by omega) a2 ((Nat.mul_le_mul_left _ (b2A.trans b1A)).trans hT) (by omega)
    (Nat.le_of_mul_le_mul_left (hv₀.trans a4A) x0) ackBd2 (frame27 (next W' k' a7 ackBd5) le_rfl ackBd3 le_rfl le_rfl)
  have pad:W*2^(2*η)*(x*w) ≤ 2*v :=
    calc W*2^(2*η)*(x*w) ≤ W*2^(k+1)*(x*w) := by gcongr
      _ = 2*(W*2^k*(x*w)) := by ring
      _ ≤ 2*v := by omega
  have sr23 := frame38 (τ := τ) (hN.trans (Nat.pow_le_pow_right two_pos hk)) (hτ.trans (Nat.le_mul_of_pos_left _ x0))
    pad (frame27 step a1 le_rfl (by omega) le_rfl)
  refine frame40 sr23 ?_ (hF.midFldGt hi (by omega) hi')
  have c1:v ≤ K*v*logAbs w := (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (valPos49 w))
  have c2:C*K*v₁*logAbs w ≤ C*(K*v*logAbs w) := by
    calc C*K*v₁*logAbs w ≤ C*K*v*logAbs w := by gcongr
      _ = _ := by ring
  rw [add_mul] at hM
  rw [← hv₁] at a3 ⊢
  refine ⟨le_rfl, ?_, ?_, le_rfl, ?_⟩
  · show C*K*v₁*logAbs w+p.cm+40*(2*v) ≤ M+p.cm
    omega
  · show C*K*v₁*logAbs w+p.s+(2*10^15*(2*v)+40*(2*v)) ≤ M+p.s
    omega
  · show x*v₁+p.S+0 ≤ 12*v+p.S
    omega
/-- 用powSucc推出HFH -/
lemma sgIffMat (H:ValFrame2 x c c₂ C) (E:FrameFlat V frameA x C T h i₀ i₁ v₀ K n) (hx:64*c ≤ x) (hc:0 < c) (h0:0 < c₂)
    (hC:c₂ ≤ 2^C) (hv₀:x*v₀ ≤ v) (hT:C*v ≤ 2^T) {B R w u:ℕ} (hB:2*C+5 ≤ B) (hR:2*B ≤ R)
    (hIsGtOne:(R+2*B+4)^5 ≤ w) (hLogBd49:C*(B+6) ≤ w) (hn:n ∣ w) (hw:48*T ≤ w)
    (hvAux:2^(T/2+C)*2^B*u ≤ v) (hM:(C+5*10^15)*(K*v*logAbs u) ≤ M)
    (hM':2004*(2*C+7)^2*v ≤ M) (l:ℕ) :
    ∀ i W N k τ, i₀ ≤ i → i+3*l ≤ i₁ → N ≤ 2^k → k ≤ 2^l+2*C+5 → k ≤ B → τ ≤ R → x^l*w ≤ u →
      W*2^k*(x^l*w) ≤ v → HFH frameA T h i ⟨3*l, (l+1)*M, (l+1)*M, 0, 12*l*v⟩ W N τ (x^l*w) := by
  have hF := E.1
  induction l with
  | zero =>
    intro i W N k τ hi hi' hN hk hKLePow hτ _ hW
    rw [pow_zero, one_mul] at hW ⊢
    have hw':R+2*B+4 ≤ w := (Nat.le_self_pow (by norm_num) _).trans hIsGtOne
    refine frame40 (frame54 (b := 2*w) hN (by omega)) ⟨le_rfl, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩
      (hF.midFldGt hi (by omega) hi')
    calc W*(1002*(N*(2*w)*(k+1)^2)) ≤ W*(1002*(2^k*(2*w)*(2*C+7)^2)) := by
          gcongr W*(1002*(?_*(2*w) * ?_^2)); omega
      _ = 2004*(2*C+7)^2*(W*2^k*w) := by ring
      _ ≤ 2004*(2*C+7)^2*v := Nat.mul_le_mul_left _ hW
      _ ≤ (0+1)*M := by omega
  | succ l ih =>
    intro i W N k τ hi hi' hN hk hKLePow hτ hu hW
    have x0:0 < x := by omega
    have e:x^(l+1)*w = x*(x^l*w) := by ring
    rw [e] at hu hW ⊢
    rw [pow_succ] at hk
    have w1A:w ≤ x^l*w := Nat.le_mul_of_pos_left _ (pow_pos x0 l)
    have w2A:x^l*w ≤ u := (Nat.le_mul_of_pos_left _ x0).trans hu
    have L := exLogCard (η := (k+1)/2) (τ := τ) (M := M)
      (p := ⟨3*l, (l+1)*M, (l+1)*M, 0, 12*l*v⟩) H E hx hc h0 hC hv₀ hT hi
      (show i+(3+3*l) ≤ i₁ by omega)
      hN (by omega) (by omega) (((Nat.pow_le_pow_left (by omega) 5).trans hIsGtOne).trans w1A)
      (((Nat.mul_le_mul_left _ (by omega)).trans hLogBd49).trans w1A) (hn.mul_left _) (hw.trans w1A) hW
      (le_trans (by gcongr; omega) hvAux) (le_trans (by gcongr; exact powSucc w2A) hM)
      fun W' k' a b => ih (i+3) W' _ k' _ (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) w2A b
    refine frame40 L ⟨?_, ?_, ?_, le_rfl, ?_⟩ (hF.midFldGt hi (by omega) hi')
    · show 3+3*l ≤ 3*(l+1)
      omega
    · exact (show M+(l+1)*M = (l+1+1)*M by ring).le
    · exact (show M+(l+1)*M = (l+1+1)*M by ring).le
    · exact (show 12*v+12*l*v = 12*(l+1)*v by ring).le
end
end APF.DCB.ClogLeClog
end

/- P.M57599 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 以3*L为首项构造cA2 -/
def cA2 (C K L v u:ℕ):AddBoxD :=
  ⟨3*L, C*K*L*v*logAbs u, C*K*L*v*logAbs u, 0, C*L*v⟩
/-- 验证参数选择的HFH -/
def SecIsSec (x C C':ℕ):Prop := ∀ (V:Val.{0}) (frameA:Frame) (T h i₀ i₁ v₀ K n:ℕ), FrameFlat V frameA x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v:ℕ), i₀ ≤ i → i+3*L ≤ i₁ → L = Nat.log 2 k+1 → N ≤ 2^k → C'*(τ+k+T)^5 ≤ w →
    n ∣ w → W*2^k*(x^L*w) ≤ v → 2^(T/2+C')*2^k*(x^L*w) ≤ v → C'*v₀ ≤ v →
    C'*v ≤ 2^T → HFH frameA T h i (cA2 C' K L v (x^L*w)) W N τ (x^L*w)
/-- 整数运算得∃C',SecIsSec x C C' -/
theorem maxIdealId {x c c₂ C:ℕ} (h1:2 ≤ c) (h2:c^8 ≤ x) (h3:c₂^2 ≤ 2^C) (h4:x ≤ C) (h5:2 ≤ c₂)
    (H:ValFrame2 x c c₂ C) :
    ∃ C', SecIsSec x C C' := by
  obtain ⟨A, hA⟩: ∃ A, A = C+5*10^15+2004*(2*C+7)^2 := ⟨_, rfl⟩
  refine ⟨(8*C+28)^5+C*(2*C+12)+2*A+3*C+48, ?_⟩
  generalize hC':(8*C+28)^5+C*(2*C+12)+2*A+3*C+48 = C'
  intro V frameA T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW hvAux hv₀ hT
  obtain ⟨hF, -, pSL, -, -, K0, -⟩ := id E
  have hx:64*c ≤ x :=
    calc 64*c ≤ c^7*c := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h1 7))
      _ ≤ x := by rwa [← pow_succ]
  obtain ⟨S, hS⟩: ∃ S, S = τ+k+T := ⟨_, rfl⟩
  rw [← hS] at hw
  have logBd: ∀ a ≤ C', a*S ≤ w := fun a ha => (Nat.mul_le_mul ha (Nat.le_self_pow (by norm_num) S)).trans hw
  have sublatSub:C ≤ C*S := Nat.le_mul_of_pos_right _ (by omega)
  have tags:(τ+2*(k+2*C+5)+2*(k+2*C+5)+4)^5 ≤ w :=
    calc _ ≤ ((8*C+28)*S)^5 := Nat.pow_le_pow_left (by rw [add_mul, mul_assoc]; omega) 5
      _ ≤ C'*S^5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw
  have addr:C*(k+2*C+5+6) ≤ w :=
    calc _ ≤ C*((2*C+12)*S) := Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega)
      _ ≤ w := by rw [← mul_assoc]; exact logBd _ (by omega)
  have many:2^(T/2+C)*2^(k+2*C+5)*(x^L*w) ≤ v := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hvAux
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨y, hy⟩: ∃ y, y = K*v*logAbs (x^L*w) := ⟨_, rfl⟩
  have valuationLePow_5:v ≤ y := hy ▸ (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (ClogLeClog.valPos49 _))
  have all := ClogLeClog.sgIffMat (M := A*y) H E hx (by omega) (by omega) ((Nat.le_self_pow two_ne_zero c₂).trans h3)
    ((Nat.mul_le_mul_right _ (by omega)).trans hv₀) ((Nat.mul_le_mul_right _ (by omega)).trans hT)
    (B := k+2*C+5) (by omega) (Nat.le_add_left _ τ) tags addr hn
    ((Nat.mul_le_mul_left _ (by omega)).trans (logBd 48 (by omega))) many
    (hy ▸ Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) valuationLePow_5) L i W N k τ hi hi' hN
    (by have := Nat.lt_pow_succ_log_self one_lt_two k; rw [hL]; omega) (by omega) (by omega) le_rfl hW
  have dimA:(L+1)*(A*y) ≤ C'*K*L*v*logAbs (x^L*w) :=
    calc (L+1)*(A*y) ≤ 2*L*(A*y) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*A*(L*y) := by ring
      _ ≤ C'*(L*y) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hy]; ring
  exact ClogLeClog.frame40 all ⟨le_rfl, dimA, dimA, le_rfl, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))⟩
    (hF.midFldGt hi (by omega) hi')
/-- 构造XB所需见证 -/
def ValFrame3 (x C C':ℕ):Prop := ∀ (V:Val.{0}) (frameA:Frame) (T h i₀ i₁ v₀ K n:ℕ), FrameFlat V frameA x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L:ℕ), i₀ ≤ i → i+3*L ≤ i₁ → L = Nat.log 2 T+1 → (τ+T)^C' ≤ u → N*u ≤ v →
    2^(3*T/4+C')*u ≤ v → C'*v₀ ≤ v → C'*v ≤ 2^T →
    XB frameA T h i (cA2 C' K L v u+⟨0, 0, 0, v/u*(τ+T)^11, 0⟩) N τ u
/-- 选取C使ValFrame3 x C C'' -/
theorem existsC {x C C':ℕ} (h1:2 ≤ x) (H:SecIsSec x C C'): ∃ C'', ValFrame3 x C C'' := by
  refine ⟨10^6*C'+10^19+2*x, ?_⟩
  generalize hC'':10^6*C'+10^19+2*x = C''
  intro V frameA T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hN hvAux hv₀ hT
  obtain ⟨hF, -, pSL, n0, tNotMem, K0, -⟩ := id E
  have rkEqSm: ∀ e ≤ C'', (τ+T)^e ≤ u := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hu
  have u0:0 < u := rkEqSm 0 (by omega)
  have ArithmeticSubmoduleMatrixCarrier:v/u*u ≤ v := Nat.div_mul_le_self v u
  have ValuationSubringRelativeInequality:v/u ≤ v := Nat.div_le_self v u
  have small: ∀ a ≤ C'', a*v ≤ 2^T := fun a ha => (Nat.mul_le_mul_right _ ha).trans hT
  have facBd: ∀ e ≤ 3*T/4+C'', 2^e*u ≤ v := fun e he =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans hvAux
  obtain ⟨W, k, hk, hW, red⟩ := ClogLeClog.exFrameFlat (V := V) (frameA := frameA) (h := h) (i := i) pSL
    ((Nat.le_div_iff_mul_le u0).2 hN) ((Nat.le_div_iff_mul_le u0).2 (facBd _ (by omega)))
    (by have := small 16 (by omega); omega) (rkEqSm 12 (by omega)) ArithmeticSubmoduleMatrixCarrier (by have := small 1 (by omega); omega)
  have hL':Nat.log 2 k+1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨w, w1A, w2A, smSym, smAux20⟩ := ClogLeClog.powBd320 (x := x) (C := C') (u := u) (by omega) (by omega) n0 tNotMem (hL ▸ hL')
    ((Nat.pow_le_pow_left (Nat.le_add_left T τ) _).trans (rkEqSm _ (by omega)))
  generalize hl:Nat.log 2 k+1 = l at hL' w2A smSym
  have inner := H V frameA T h i₀ i₁ v₀ K n E i W (2^k) k k w l (49152*v) hi (by omega) hl.symm le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans smAux20) w1A
    (calc W*2^k*(x^l*w) ≤ 24576*(v/u)*(2*u) := Nat.mul_le_mul hW smSym
      _ = 49152*(v/u*u) := by ring
      _ ≤ 49152*v := by omega)
    (calc 2^(T/2+C')*2^k*(x^l*w) ≤ 2^(T/2+C')*2^k*(2*u) := Nat.mul_le_mul_left _ smSym
      _ = 2^(T/2+C'+k+1)*u := by ring
      _ ≤ v := facBd _ (by omega)
      _ ≤ 49152*v := by omega)
    (((Nat.mul_le_mul_right _ (by omega)).trans hv₀).trans (by omega))
    (by rw [← mul_assoc]; exact small _ (by omega))
  have out := red _ (hF.midFldGt hi (by omega) (show i+3*l ≤ i₁ by omega)) (ClogLeClog.frame27 inner le_rfl le_rfl le_rfl w2A)
  have valuationLePow_5:v ≤ K*L*v*logAbs u :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos K0 (by omega))).trans (Nat.le_mul_of_pos_right _ (ClogLeClog.valPos49 u))
  have dimA:C'*K*l*(49152*v)*logAbs (x^l*w)+10^19*v ≤ C''*K*L*v*logAbs u+0 :=
    calc C'*K*l*(49152*v)*logAbs (x^l*w)+10^19*v
        ≤ C'*K*L*(49152*v)*(8*logAbs u)+10^19*(K*L*v*logAbs u) := by
          gcongr; exact (ClogLeClog.powSucc smSym).trans (ClogLeClog.mulBd92 u)
      _ = (393216*C'+10^19)*(K*L*v*logAbs u) := by ring
      _ ≤ C''*(K*L*v*logAbs u) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine ClogLeClog.frame33 out ⟨?_, dimA, dimA, le_rfl, ?_⟩ (hF.midFldGt hi (by omega) hi')
  · show 3*l+0 ≤ 3*L+0
    omega
  · calc C'*l*(49152*v)+0 = 49152*C'*l*v := by ring
      _ ≤ C''*L*v := by gcongr; omega
end
end APF.DCB
end

/- P.M90471 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
namespace LtRight
/-- 以E为首项构造bkA -/
def bkA (K E Y:ℕ):AddBoxD := ⟨E, K*Y, K*Y, 0, Y⟩
section boxFrame2
variable (p q:AddBoxD)
/-- 按定义得(p+q).epA=p.epA+q.epA -/
@[simp] lemma add91:(p+q).epA = p.epA+q.epA := rfl
/-- 按定义得(p+q).cm=p.cm+q.cm -/
@[simp] lemma add92:(p+q).cm = p.cm+q.cm := rfl
/-- 按定义得(p+q).s=p.s+q.s -/
@[simp] lemma add95:(p+q).s = p.s+q.s := rfl
/-- 按定义得(p+q).α=p.α+q.α -/
@[simp] lemma add114:(p+q).α = p.α+q.α := rfl
/-- 按定义得(p+q).S=p.S+q.S -/
@[simp] lemma add103:(p+q).S = p.S+q.S := rfl
end boxFrame2
/-- 推出frameA.Flat i (i+e) h -/
lemma frameFlat {frameA:Frame} {i₀ i₁ i e h:ℕ} (H:frameA.Flat i₀ i₁ h) (a:i₀ ≤ i) (b:i+e ≤ i₁) :
    frameA.Flat i (i+e) h := H.midFldGt a ((Nat.le_add_right i e).trans b) b
/-- 比较logAbs在a和b处 -/
lemma powSucc {a b:ℕ} (h:a ≤ b):logAbs a ≤ logAbs b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3
/-- 参数选择中有1≤logAbs a -/
lemma oneBd45 (a:ℕ):1 ≤ logAbs a := Nat.one_le_pow _ _ (Nat.succ_pos _)
variable [V:Val] {frameA:Frame} {T h i W W' N N' τ τ' v v' b b' k:ℕ} {p q:AddBoxD}
/-- 推出HFH frameA T h i q W' N' τ' v' -/
lemma HFH.mono (H:HFH frameA T h i p W N τ v) (e:p.Le q) (hF:frameA.Flat i (i+q.epA) h) (h1:W' ≤ W) (h2:N' ≤ N)
    (h3:τ' ≤ τ) (h4:v' ≤ v):HFH frameA T h i q W' N' τ' v' := fun Q J smEnd Kv _ _ _ _ a b c d =>
  (H Q J smEnd Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF
/-- 推出CardBox frameA T h i q W' N' b' -/
lemma CardBox.mono (H:CardBox frameA T h i p W N b) (e:p.Le q) (hF:frameA.Flat i (i+q.epA) h) (h1:W' ≤ W) (h2:N' ≤ N)
    (h3:b' ≤ b):CardBox frameA T h i q W' N' b' := fun Q J smEnd Kv _ _ _ _ a b c =>
  (H Q J smEnd Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF
/-- 用srMap推出CardBox -/
lemma CardBox.sub9 (hN:N ≤ 2^k):CardBox frameA T h i ⟨0, 0, W*(1000*N*(b+1)*(k+1)^2), 0, 0⟩ W N b := by
  intro Q J smEnd Kv _ _ _ _ hQ hJA hb
  have hp:SmVal (W*(1000*N*(b+1)*(k+1)^2)) fun x:Q × J × (smEnd ⊕ Kv) → F =>
      ∏ q, DeductionA fun p => x (q, p) := by
    let := Val.aevalEqZero_2
    refine sm27 (smGtProd fun q => smGt5 (smCard8 (hJA.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.srMap (@StarCastGtH.detLog Val.aevalEqZero_2 _ _ _ _ _ hp) fun x => SignExacts.inlMemInr fun g => SignExacts.inlMemInr fun q => SignExacts.adjTop _
/-- 由单调性验证HFH -/
lemma CardBox.isPullbackSpec (H:CardBox frameA T h i p W N b) (hN:N ≤ 2^k) (hb:τ+v+2*k+3 ≤ b) :
    HFH frameA T h i (p+⟨0, W*N*b, W*N*b+W*N*b, 0, 0⟩) W N τ v := by
  intro Q J smEnd Kv _ _ _ _ hQ hJA ht hvAux
  refine Box.use ((cardSm5 T k Q J smEnd Kv (hJA.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ hJA ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega
/-- 由单调性验证CardBox -/
lemma frame60 {G β L B n d τ₁ τ₂ s a:ℕ} (EvalEvalCondition:0 < G) (hValuePos_27:0 < β) (constZeroA:0 < B) (hN:N ≤ G*B*β)
    (hvAux:b'+1 ≤ L*d) (hb:L*d+b'+1 ≤ b) (hn:B+L*2^d ≤ n) (h1:n*β ≤ 2^τ₁)
    (h2:G*n ≤ 2^τ₂) (hs:10^8*(L+1)*W*(G*n*β)*(b+τ₁+τ₂) ≤ s)
    (ha:10*L*W*(G*n*β)*(b+τ₁+τ₂) ≤ a)
    (H:HFH frameA T h i p (W*(L*G)) (2*(n*β)) τ₁ b)
    (H':HFH frameA T h (i+p.epA) q (W*L) (2*(G*n)) τ₂ (β*b)) (hF:frameA.Flat i (i+(p.epA+q.epA)) h) :
    CardBox frameA T h i (p+q+⟨0, a, s+a, 0, 0⟩) W N b' := by
  intro Q J smEnd Kv _ _ _ _ hQ hJA ht
  have R := cardSm6 (T := T) (b := b) Q J smEnd Kv EvalEvalCondition hValuePos_27 constZeroA (hJA.trans hN) (le_trans (by omega) hvAux)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => SignExacts.inlMemInr fun g => SignExacts.inlMemInr fun q => SignExacts.adjTop _)
    (fun x => SignExacts.inlMemInr fun g => SignExacts.inlMemInr fun q => SignExacts.adjTop _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr
end LtRight
end
end APF.DCB
end

/- P.M61071 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
namespace LtRight
variable {V:Val.{0}} {frameA:Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n:ℕ}
/-- 用mono推出HFH -/
lemma isHomEqMat (H:ValFrame2 x c c₂ C) (E:FrameFlat V frameA x C T h i₀ i₁ v₀ K n) (c1:1 ≤ c) (ofRealIdentity:c ≤ x) (hOneBd57:1 ≤ c₂)
    {k w Λ R:ℕ} {p:AddBoxD} (hn:n ∣ w) (hn':48*n ≤ w) (r:ℕ): ∀ i U N τ, i₀ ≤ i → i+(3*r+p.epA) ≤ i₁ →
    c₂^r*N ≤ 2^k → 2*k ≤ τ → C*(τ+r*C+1) ≤ w → 2^(T/2+C) ≤ U →
    C*(c^r*(c₂^r*U*N)) ≤ 2^T → T ≤ N → v₀ ≤ c₂^r*U*N*w → c₂^r*U*N*(x^r*w) ≤ R →
    logAbs (x^r*w) ≤ Λ → HFH frameA T h (i+3*r) p (c^r*U) (c₂^r*N) (τ+r*C) w →
    HFH frameA T h i (⟨3*r, r*(C*K*R*Λ), r*(C*K*R*Λ), 0, r*(x*R)⟩+p) (c₂^r*U) N τ
      (x^r*w) := by
  have x1:1 ≤ x := c1.trans ofRealIdentity
  have w1A:1 ≤ w := le_trans (by have := E.2.2.2.1; omega) hn'
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    exact HFH.mono B (by simp [AddBoxD.Le]) (frameFlat E.1 hi (by simpa using hi')) (by simp) (by simp) (by simp) (by simp)
  | succ r ih =>
    intro i U N τ hi hi' hN hτ hw hU hT hadmAux hvAux hR hΛ B
    have wxA:w ≤ x^r*w := Nat.le_mul_of_pos_left _ (by positivity)
    have hPowEqGcongr_5:x^r*w ≤ x^(r+1)*w := by gcongr; omega
    have nonUnitalSubalgebra:N ≤ c₂*N := Nat.le_mul_of_pos_left _ hOneBd57
    have e1:c₂^r*(c₂*N) = c₂^(r+1)*N := by ring
    have e2:c₂^r*(c*U)*(c₂*N) = c*(c₂^(r+1)*U*N) := by ring
    have hValueNonneg_27 := (powSucc hPowEqGcongr_5).trans hΛ
    have B' := ih (i+3) (c*U) (c₂*N) (τ+C) (by omega) (by omega) (e1 ▸ hN) (by omega)
      (le_of_eq_of_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left _ c1)) (le_of_eq_of_le (by ring) hT)
      (hadmAux.trans nonUnitalSubalgebra) (by rw [e2, mul_assoc c]; exact hvAux.trans (Nat.le_mul_of_pos_left _ c1))
      (by
        calc c₂^r*(c*U)*(c₂*N)*(x^r*w) = c*(c₂^(r+1)*U*N*(x^r*w)) := by ring
          _ ≤ x*(c₂^(r+1)*U*N*(x^r*w)) := by gcongr
          _ = c₂^(r+1)*U*N*(x^(r+1)*w) := by ring
          _ ≤ R := hR)
      hValueNonneg_27 (by convert B using 1 <;> ring)
    have hR':c₂^(r+1)*U*N*(x^r*w) ≤ R := le_trans (by gcongr) hR
    have S := H V frameA T h i₀ i₁ v₀ K n E i (c₂^(r+1)*U) (c₂^r*(c*U)) N k τ (x^r*w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hN) hτ
      (le_trans (Nat.mul_le_mul_left C (by omega)) (hw.trans wxA)) (hn.mul_left _) (hn'.trans wxA)
      (hU.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (le_trans (Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (by positivity))) hT)
      (hadmAux.trans (Nat.le_mul_of_pos_right _ (w1A.trans wxA))) (hvAux.trans (by gcongr)) (le_of_eq (by ring)) B'
    have a1:C*K*(c₂^(r+1)*U*N*(x^r*w))*logAbs (x^r*w) ≤ C*K*R*Λ := by gcongr
    have a2:x*(c₂^(r+1)*U*N*(x^r*w)) ≤ x*R := by gcongr
    refine HFH.mono S ?_ (frameFlat E.1 hi (by simpa using hi')) le_rfl le_rfl le_rfl (le_of_eq (by ring))
    simp only [AddBoxD.Le, add91, add92, add95, add114, add103, insA, add_one_mul]
    omega
/-- 取ofNat2为5*C+60 -/
def ofNat2 (C:ℕ):ℕ := 5*C+60
/-- 选取w使n≤w -/
lemma mulLeAdd16 {k r:ℕ} (n0:0 < n) (hn:n ≤ k) (hr:r*C+1 ≤ k) :
    ∃ w, n ∣ w ∧ 48*n ≤ w ∧ C*(4*k+r*C+1) ≤ w ∧ k ≤ w ∧ 4*k+r*C+w+2*(2*k)+3 ≤ ofNat2 C*k := by
  have h1 := Nat.lt_mul_div_succ ((5*C+48)*k) n0
  have h2 := Nat.mul_div_le ((5*C+48)*k) n
  have h3:C*(4*k+r*C+1) ≤ C*(5*k) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨n*((5*C+48)*k/n+1), dvd_mul_right _ _, ?_, ?_, ?_, ?_⟩
  · nlinarith [(C*k).zero_le]
  · nlinarith [(C*k).zero_le]
  · nlinarith [(C*k).zero_le]
  · rw [ofNat2]; nlinarith [(C*k).zero_le]
/-- 构造HFH所需见证 -/
lemma frame55 (H:ValFrame2 x c c₂ C) (E:FrameFlat V frameA x C T h i₀ i₁ v₀ K n) (c1:1 ≤ c) (ofRealIdentity:c ≤ x) (xC:x ≤ C)
    (hOneBd57:1 ≤ c₂) {i U N k r w Λ R:ℕ} {p:AddBoxD} (hn:n ∣ w) (hn':48*n ≤ w)
    (hw:C*(4*k+r*C+1) ≤ w) (hw':4*k+r*C+w+2*(2*k)+3 ≤ ofNat2 C*k) (hi:i₀ ≤ i)
    (hi':i+(3*r+p.epA) ≤ i₁) (hN:c₂^r*N ≤ 2^(2*k)) (hU:2^(T/2+C) ≤ U) (hadmAux:T ≤ N)
    (hvAux:v₀ ≤ c₂^r*U*N*w) (hR:c₂^r*U*N*(x^r*w) ≤ R)
    (hR':c^r*U*2^(2*k)*(ofNat2 C*k) ≤ R) (hT:C*R ≤ 2^T) (hΛ:logAbs (x^r*w) ≤ Λ)
    (B:CardBox frameA T h (i+3*r) p (c^r*U) (2^(2*k)) (ofNat2 C*k)) :
    HFH frameA T h i (p+bkA K (3*r) ((r*C+2)*Λ*R)) (c₂^r*U) N (4*k) (x^r*w) := by
  have w1A:1 ≤ w := le_trans (by have := E.2.2.2.1; omega) hn'
  have K1:1 ≤ K := E.2.2.2.2.2.1
  have hOneBd:1 ≤ Λ := (oneBd45 _).trans hΛ
  have B1A := CardBox.isPullbackSpec B le_rfl hw'
  have B2A := HFH.mono B1A (q := p+⟨0, R, R+R, 0, 0⟩)
    (by simp only [AddBoxD.Le, add91, add92, add95, add114, add103]; omega)
    (frameFlat E.1 (by omega) (by simp only [add91]; omega)) le_rfl hN le_rfl le_rfl
  have a0:c^r*(c₂^r*U*N) ≤ R :=
    calc c^r*(c₂^r*U*N) = c₂^r*U*N*(c^r*1) := by ring
      _ ≤ c₂^r*U*N*(x^r*w) := by gcongr
      _ ≤ R := hR
  have MatDet := isHomEqMat H E c1 ofRealIdentity hOneBd57 hn hn' r i U N (4*k) hi (by simp only [add91]; omega) hN (by omega) hw hU
    ((Nat.mul_le_mul_left C a0).trans hT) hadmAux hvAux hR hΛ B2A
  have a1:R ≤ Λ*R := Nat.le_mul_of_pos_left _ hOneBd
  have a2:Λ*R ≤ K*(Λ*R) := Nat.le_mul_of_pos_left _ K1
  have a3:r*(x*R) ≤ r*(C*(Λ*R)) := by gcongr
  have e1:K*((r*C+2)*Λ*R) = r*(C*K*R*Λ)+2*(K*(Λ*R)) := by ring
  have e2:(r*C+2)*Λ*R = r*(C*(Λ*R))+2*(Λ*R) := by ring
  refine HFH.mono MatDet ?_ (frameFlat E.1 hi (by simp only [add91, bkA]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [AddBoxD.Le, add91, add92, add95, add114, add103, bkA]
  omega
/-- 用mono推出HFH -/
lemma frame47 (H:SecIsSec x C C') (E:FrameFlat V frameA x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R:ℕ} (hi:i₀ ≤ i)
    (hi':i+3*l ≤ i₁) (hl:Nat.log 2 T+3 ≤ l) (inlInr_2:0 < N) (hN:N ≤ 2^(3*T)) (hτ:τ ≤ 3*T)
    (x1:1 ≤ x) (hn:n ∣ w) (hw:C'*(7*T)^5 ≤ w) (hW:2^(T/2+C') ≤ W)
    (hvAux:C'*v₀ ≤ W*N*(x^l*w)) (hR:W*N*(x^l*w) ≤ R) (hT:C'*(2*R) ≤ 2^T)
    (hΛ:logAbs (x^l*w) ≤ Λ):HFH frameA T h i (bkA K (3*l) (2*C'*l*Λ*R)) W N τ (x^l*w) := by
  obtain ⟨k, k1A, k2A, k3⟩: ∃ k, N ≤ 2^k ∧ 2^k ≤ 2*N ∧ k ≤ 3*T := by
    refine ⟨Nat.clog 2 N, Nat.le_pow_clog one_lt_two N, ?_, (Nat.clog_le_iff_le_pow one_lt_two).2 hN⟩
    rcases Nat.eq_or_lt_of_le (show 1 ≤ N from inlInr_2) with rfl | submoduleMatrix
    · simp
    · have := Nat.pow_pred_clog_lt_self 2 submoduleMatrix
      have e:Nat.clog 2 N = (Nat.clog 2 N).pred+1 := (Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two submoduleMatrix)).symm
      rw [e, pow_succ]; omega
  have pSL:T ≠ 0 := by have := E.2.2.1; omega
  have Ll:Nat.log 2 k+1 ≤ l := by
    have h1:Nat.log 2 k ≤ Nat.log 2 (T*2*2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two pSL] at h1
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le Ll
  have euA:x^(Nat.log 2 k+1)*(x^d*w) = x^l*w := by rw [hd]; ring
  have B := H V frameA T h i₀ i₁ v₀ K n E i W N k τ (x^d*w) _ (W*2^k*(x^l*w)) hi (by omega) rfl k1A
    (le_trans (by gcongr; omega) (hw.trans (Nat.le_mul_of_pos_left _ (by positivity)))) (hn.mul_left _) (by rw [euA])
    (by rw [euA]; gcongr) (hvAux.trans (by gcongr))
  have a0:W*2^k*(x^l*w) ≤ 2*R :=
    calc W*2^k*(x^l*w) ≤ W*(2*N)*(x^l*w) := by gcongr
      _ = 2*(W*N*(x^l*w)) := by ring
      _ ≤ 2*R := by gcongr
  have B' := B ((Nat.mul_le_mul_left _ a0).trans hT)
  rw [euA] at B'
  have hOneBd:1 ≤ Λ := (oneBd45 _).trans hΛ
  have a1:C'*K*(Nat.log 2 k+1)*(W*2^k*(x^l*w))*logAbs (x^l*w) ≤ K*(2*C'*l*Λ*R) :=
    calc _ ≤ C'*K*l*(2*R)*Λ := by gcongr
      _ = _ := by ring
  have a2:C'*(Nat.log 2 k+1)*(W*2^k*(x^l*w)) ≤ 2*C'*l*Λ*R :=
    calc _ ≤ C'*l*(2*R) := by gcongr
      _ = 2*C'*l*1*R := by ring
      _ ≤ _ := by gcongr
  exact HFH.mono B' ⟨Nat.mul_le_mul_left 3 Ll, a1, a1, le_rfl, a2⟩ (frameFlat E.1 hi hi') le_rfl le_rfl le_rfl le_rfl
end LtRight
end
end APF.DCB
end

/- P.M71124 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
namespace LtRight
variable {V:Val.{0}} {frameA:Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n:ℕ}
/-- 取intE为W*2^(2*k)*(k+1) -/
def intE (W k:ℕ):ℕ := W*2^(2*k)*(k+1)
/-- 要求存在W满足有界条件 -/
def GenElim (V:Val.{0}) (frameA:Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁:ℕ):Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ intE W k → D*intE W k ≤ 2^T →
    ∃ W', W ≤ W' ∧ intE W k ≤ intE W' (k/μ) ∧ 2*intE W' (k/μ) ≤ A*intE W k ∧
      ∀ p:AddBoxD, i+(p.epA+E) ≤ i₁ → CardBox frameA T h (i+e) p W' (2^(2*(k/μ))) (b*(k/μ)) →
        CardBox frameA T h i (p+bkA K E (D*intE W k)) W (2^(2*k)) (b*k)
/-- 选取B控制0 -/
lemma mulLeCard2 {γ L k k':ℕ} (hValuePos_30:0 < γ) (hLNonneg:0 < L) (h:L*γ ≤ 2^k') (hk:k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L*2^k' ≤ B ∧ γ*B ≤ 2^(2*k') ∧ G*2^(2*k') = 8*2^(2*k) ∧
      4*2^(2*k) ≤ G*(γ*B) ∧ G*(γ*B) ≤ 8*2^(2*k) := by
  have e:2^(2*(k-k')+3)*2^(2*k') = 8*2^(2*k) := by
    rw [← pow_add, show 8 = 2^3 from rfl, ← pow_add]; congr 1; omega
  have h1:L*2^k' ≤ 2^(2*k')/γ := by
    rw [Nat.le_div_iff_mul_le hValuePos_30, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2^(2*k')) γ
  have h3 := Nat.lt_mul_div_succ (2^(2*k')) hValuePos_30
  have constZeroA:0 < 2^(2*k')/γ := lt_of_lt_of_le (by positivity) h1
  generalize 2^(2*k')/γ = B at *
  have h4:2^(2*k') ≤ 2*(γ*B) := by nlinarith
  refine ⟨B, _, constZeroA, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2^(2*(k-k')+3)) h4
  rw [e, mul_left_comm] at this
  omega
/-- 取lePosLeft为2*μ*ofNat2 C+1 -/
def lePosLeft (C μ:ℕ):ℕ := 2*μ*ofNat2 C+1
/-- 改写证ofNat2对和的封闭性 -/
lemma addBd58 {μ X k k':ℕ} (valueNeZero_2:0 < μ) (mvPA:0 < k') (h1:μ*k' ≤ k) (h2:k ≤ 2*μ*k')
    (hX:(4*ofNat2 C+2)*μ ≤ X):ofNat2 C*k+1 ≤ lePosLeft C μ*k' ∧ lePosLeft C μ*k'+ofNat2 C*k+1 ≤ X*k' ∧
      lePosLeft C μ*(k'+1) ≤ 2*(2*ofNat2 C+1)*(k+1) := by
  have a1 := Nat.mul_le_mul_left (ofNat2 C) h2
  have a2 := Nat.mul_le_mul_left (ofNat2 C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have a4A:k' ≤ μ*k' := Nat.le_mul_of_pos_left _ valueNeZero_2
  have ackBd2:lePosLeft C μ*(k'+1) ≤ lePosLeft C μ*(2*k') := Nat.mul_le_mul_left _ (by omega)
  rw [lePosLeft] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
/-- 用trans推出GenElim -/
lemma exLogCard (H:ValFrame2 x c c₂ C) (H':SecIsSec x C C') (E:FrameFlat V frameA x C T h i₀ i₁ v₀ K n) (c1:1 ≤ c) (ofRealIdentity:c ≤ x)
    (xC:x ≤ C) (hOneBd57:1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁:ℕ} (tendstoGtAtTop:0 < r) (valueNeZero_2:0 < μ)
    (hX:(4*ofNat2 C+2)*μ ≤ x^r) (hl:Nat.log 2 T+3 ≤ l) (hn:n ∣ w₀) (hw₀:C'*(7*T)^5 ≤ w₀)
    (hT₀:T ≤ w₀) (hΛ:logAbs (x^l*w₀*(x^r*(ofNat2 C*T))) ≤ Λ) (hκ:κ*μ ≤ k₀) (hOneBd3:n ≤ κ)
    (hCardBd13:r*C+1 ≤ κ) (leMulOfPosLeft_2:lePosLeft C μ*(4*(x^l*w₀)*c₂^r) ≤ 2^κ) (hW₁:2^(T/2+C) ≤ W₀)
    (hW₂:2^(T/2+C') ≤ W₀) (hv₁:(C'+1)*v₀ ≤ v₁) :
    GenElim V frameA T h i₀ i₁ K (ofNat2 C) μ (3*r) (32*(2*ofNat2 C+1)*c^r) (3*r+3*l)
      ((r*C+2+2*C'*l+3*10^8)*Λ*(8*lePosLeft C μ*x^r*ofNat2 C)) k₀ W₀ v₁ := by
  intro i W k hi hk hkT hW hvAux hD
  have SgEquivSubH:10^8 ≤ T := E.2.2.1
  have K1:1 ≤ K := E.2.2.2.2.2.1
  have x1:1 ≤ x := c1.trans ofRealIdentity
  have hOneBd:1 ≤ Λ := (oneBd45 _).trans hΛ
  have hLeLeft5:60 ≤ ofNat2 C := Nat.le_add_left _ _
  have hLeIffMulLe:κ ≤ k/μ := (Nat.le_div_iff_mul_le valueNeZero_2).2 (by omega)
  have k1A := Nat.mul_div_le k μ
  have mat41 := Nat.lt_mul_div_succ k valueNeZero_2
  generalize k/μ = k' at *
  have mvPA:0 < k' := by omega
  have k2A:k ≤ 2*μ*k' := by linarith [Nat.mul_le_mul_left μ mvPA]
  have k3:k' ≤ k := (Nat.le_mul_of_pos_left _ valueNeZero_2).trans k1A
  obtain ⟨l1, l2A, expLeNorm⟩ := addBd58 valueNeZero_2 mvPA k1A k2A hX
  obtain ⟨w, w1A, w2A, smSym, smAux20, hValEqMax⟩ := mulLeAdd16 (C := C) (r := r) E.2.2.2.1 (hOneBd3.trans hLeIffMulLe) (hCardBd13.trans hLeIffMulLe)
  have hLNonneg:0 < lePosLeft C μ := Nat.succ_pos _
  generalize lePosLeft C μ = L at *
  have hLeMulOfPosLeft:0 < w₀ := by omega
  have hPowEqLeMulOfPosLeft_3:T ≤ x^l*w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩: ∃ β, β = x^l*w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ leMulOfPosLeft_2 hPowEqLeMulOfPosLeft_3
  have hValuePos_27:0 < β := by omega
  obtain ⟨B, G, constZeroA, EvalEvalCondition, g1, g2, contMap, sgAux2, decayLog⟩ := mulLeCard2 (by positivity) hLNonneg
    (leMulOfPosLeft_2.trans (Nat.pow_le_pow_right two_pos hLeIffMulLe)) k3
  obtain ⟨g, hg⟩: ∃ g, g = c₂^r*G*(2*B)*β := ⟨_, rfl⟩
  rw [show G*(4*β*c₂^r*B) = 2*g by rw [hg]; ring] at sgAux2 decayLog
  obtain ⟨b, hb⟩: ∃ b, b = x^r*w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩: ∃ R, R = 8*L*x^r*ofNat2 C*intE W k := ⟨_, rfl⟩
  rw [mul_assoc (_*Λ) _ (intE W k), ← hR] at hD ⊢
  have mvPEval:w ≤ ofNat2 C*k := le_trans (by omega) (Nat.mul_le_mul_left _ k3)
  have b1A:L*k'+ofNat2 C*k+1 ≤ b := l2A.trans (hb ▸ Nat.mul_le_mul_left _ smAux20)
  have b2A:w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have b3A:b ≤ x^r*(ofNat2 C*T) := by rw [hb]; gcongr; exact mvPEval.trans (by gcongr)
  have b4A:b+4*k'+(2*k+3) ≤ 2*b := by have := Nat.mul_le_mul_right k hLeLeft5; omega
  have logLeMul:k+1 ≤ L*k' := by have := Nat.mul_le_mul_right k hLeLeft5; omega
  have R1A:W*L*(2*g)*b ≤ R :=
    calc W*L*(2*g)*b ≤ W*L*(8*2^(2*k))*(x^r*(ofNat2 C*(k+1))) := by
          rw [hb]; gcongr; exact mvPEval.trans (by gcongr; omega)
      _ = R := by rw [hR, intE]; ring
  have R2A:intE W k ≤ W*L*(2*g)*w :=
    calc intE W k = W*2^(2*k)*(k+1) := rfl
      _ ≤ W*(2*g)*(L*w) := by
          gcongr
          · omega
          · exact logLeMul.trans (Nat.mul_le_mul_left _ smAux20)
      _ = _ := by ring
  have e0:c^r*(W*L*G)*2^(2*k') = c^r*(W*L)*(8*2^(2*k)) := by rw [← contMap]; ring
  have SubmoduleEvalCondition:c^r*(W*L*G)*2^(2*k')*(ofNat2 C*k') ≤ R :=
    calc _ ≤ x^r*(W*L)*(8*2^(2*k))*(ofNat2 C*(k+1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, intE]; ring
  have hMulEqLeMulOfPosLeft_4:R ≤ Λ*R := Nat.le_mul_of_pos_left _ hOneBd
  have ValFrame2:W ≤ W*L := Nat.le_mul_of_pos_right _ hLNonneg
  have hMulEqLeMulOfPosRight_4:W ≤ W*L*G := ValFrame2.trans (Nat.le_mul_of_pos_right _ EvalEvalCondition)
  refine ⟨c^r*(W*L*G), hMulEqLeMulOfPosRight_4.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp sm39 => ?_⟩
  · calc intE W k = 1*W*(1*2^(2*k))*(k+1) := by rw [intE]; ring
      _ ≤ c^r*W*(8*2^(2*k))*(L*(k'+1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact logLeMul.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [intE, e0]; ring
  · calc 2*intE (c^r*(W*L*G)) k' = 16*c^r*(W*2^(2*k))*(L*(k'+1)) := by rw [intE, e0]; ring
      _ ≤ 16*c^r*(W*2^(2*k))*(2*(2*ofNat2 C+1)*(k+1)) := by gcongr
      _ = _ := by rw [intE]; ring
  have eD:(r*C+2+2*C'*l+3*10^8)*Λ*R =
      (r*C+2)*Λ*R+2*C'*l*Λ*R+3*10^8*(Λ*R) := by ring
  have e1:c₂^r*(W*L*G)*(2*(2*B*β)) = W*L*(2*g) := by rw [hg]; ring
  have e2:W*L*(2*(c₂^r*G*(2*B)))*(x^l*(w₀*b)) = W*L*(2*g)*b := by rw [hg, hβ]; ring
  have e3A:x^l*(w₀*b) = β*b := by rw [hβ]; ring
  have e4:c₂^r*(2*(2*B*β)) = 4*β*c₂^r*B := by ring
  have liftExistsNatGe:c₂^r*G*(2*B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ hValuePos_27
  have impLieMem:2*g ≤ 2^(2*k+3) := by rw [pow_add]; omega
  have subDep_3:2*(2*B*β) ≤ 2^(2*k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (e4 ▸ g2)
  have v1:(C'+1)*v₀ ≤ W*L*(2*g)*w := hv₁.trans (hvAux.trans R2A)
  have b0A:0 < b := by omega
  have hMulEqMulLeMulLeft:logAbs (β*b) ≤ Λ := (powSucc (Nat.mul_le_mul_left _ b3A)).trans hΛ
  have v2:v₀ ≤ (C'+1)*v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3:C'*v₀ ≤ (C'+1)*v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1:C*R ≤ (r*C+2)*Λ*R :=
    calc C*R = (1*C+0)*1*R := by ring
      _ ≤ _ := by gcongr <;> omega
  have T2A:C'*(2*R) ≤ 2*C'*l*Λ*R :=
    calc C'*(2*R) = 2*C'*1*1*R := by ring
      _ ≤ _ := by gcongr; omega
  have SpanAct:β ≤ 2*B*β := Nat.le_mul_of_pos_left _ (by omega)
  have BsA := frame55 H E c1 ofRealIdentity xC hOneBd57 (U := W*L*G) (N := 2*(2*B*β)) (R := R) (Λ := Λ) w1A w2A smSym hValEqMax hi
    (by omega) (e4 ▸ g2) (hW₁.trans (hW.trans hMulEqLeMulOfPosRight_4)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact R1A)
    SubmoduleEvalCondition (by omega)
    (hb ▸ (powSucc (Nat.le_mul_of_pos_left _ hValuePos_27)).trans hMulEqMulLeMulLeft) sm39
  have BtA := frame47 H' E (i := i+(p.epA+3*r)) (W := W*L) (N := 2*(c₂^r*G*(2*B)))
    (τ := 2*k+3) (w := w₀*b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2*k+3 ≤ 3*T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ b0A)) (hW₂.trans (hW.trans ValFrame2))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ b2A))) (e2 ▸ R1A) (by omega) (e3A ▸ hMulEqMulLeMulLeft)
  rw [e3A] at BtA
  rw [← hb, show c₂^r*(W*L*G) = W*(L*(c₂^r*G)) by ring] at BsA
  have endA := frame60 (N := 2^(2*k)) (s := 2*10^8*R) (a := 10*R) (by positivity) hValuePos_27 constZeroA
    (by have:2*(c₂^r*G*B*β) = g := by rw [hg]; ring
        omega) l1 b1A (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2*k' ≤ 4*k' by omega)))
    (by omega)
    (calc _ ≤ 10^8*(2*L)*W*g*(2*b) := by rw [← hg]; gcongr; omega
      _ = 2*10^8*(W*L*(2*g)*b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10*L*W*g*(2*b) := by rw [← hg]; gcongr
      _ = 10*(W*L*(2*g)*b) := by ring
      _ ≤ _ := by gcongr) BsA BtA (frameFlat E.1 hi (by simp only [add91, bkA]; omega))
  refine CardBox.mono endA ?_ (frameFlat E.1 hi (by simp only [add91, bkA]; omega)) le_rfl le_rfl le_rfl
  have ratFuncAlgebraicClosure:Λ*R ≤ K*(Λ*R) := Nat.le_mul_of_pos_left _ K1
  simp only [AddBoxD.Le, add91, add92, add95, add114, add103, bkA, eD, mul_add K, mul_left_comm K (3*10^8)]
  omega
end LtRight
end
end APF.DCB
end

/- P.M98439 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
namespace LtRight
variable {V:Val.{0}} {frameA:Frame} {T h i₀ i₁ K:ℕ}
/-- 用one_le_pow推出CardBox -/
lemma sgIffMat {b μ e A E D k₀ W₀ v₁:ℕ} (H:GenElim V frameA T h i₀ i₁ K b μ e A E D k₀ W₀ v₁) (hF:frameA.Flat i₀ i₁ h)
    (K1:1 ≤ K) (valueNeZero_2:0 < μ) (card2:e ≤ E) (A2:2 ≤ A) (hD:4000*(b+1) ≤ D) (j:ℕ): ∀ i W k, i₀ ≤ i →
    i+j*E ≤ i₁ → k < μ^j → k ≤ T → W₀ ≤ W → v₁ ≤ intE W k → A^j*D*intE W k ≤ 2^T →
    CardBox frameA T h i ⟨j*E, K*(A^j*D*intE W k), K*(A^j*D*intE W k)*(k₀+1)^2, 0, A^j*D*intE W k⟩
      W (2^(2*k)) (b*k) := by
  have plain: ∀ j i W k, i₀ ≤ i → i+j*E ≤ i₁ → k ≤ k₀ →
      CardBox frameA T h i ⟨j*E, K*(A^j*D*intE W k), K*(A^j*D*intE W k)*(k₀+1)^2, 0, A^j*D*intE W k⟩
        W (2^(2*k)) (b*k) := fun j i W k hi hi' hk => by
    refine CardBox.mono (CardBox.sub9 le_rfl) ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (frameFlat hF hi hi')
      le_rfl le_rfl le_rfl
    calc W*(1000*2^(2*k)*(b*k+1)*(2*k+1)^2)
        ≤ W*(1000*2^(2*k)*((b+1)*(k+1))*(2*(k₀+1))^2) := by
          gcongr
          · linarith [b.zero_le, k.zero_le]
          · omega
      _ = 1*(1*(4000*(b+1))*intE W k)*(k₀+1)^2 := by rw [intE]; ring
      _ ≤ K*(A^j*D*intE W k)*(k₀+1)^2 := by gcongr; exact Nat.one_le_pow _ _ (by omega)
  induction j with
  | zero => exact fun i W k hi hi' hk _ _ _ _ => plain 0 i W k hi hi' (by simp at hk; omega)
  | succ j ih =>
    intro i W k hi hi' hk hT hW hvAux hvol
    rcases le_or_gt k k₀ with hk₀ | hk₀
    · exact plain _ i W k hi hi' hk₀
    have A1:1 ≤ A^j := Nat.one_le_pow _ _ (by omega)
    have a1:2*(D*intE W k) ≤ A^(j+1)*D*intE W k :=
      calc 2*(D*intE W k) = 1*2*D*intE W k := by ring
        _ ≤ A^j*A*D*intE W k := by gcongr
    obtain ⟨W', w1A, w2A, smSym, B⟩ := H i W k hi hk₀ hT hW hvAux (by omega)
    have a2:2*(A^j*D*intE W' (k/μ)) ≤ A^(j+1)*D*intE W k :=
      calc 2*(A^j*D*intE W' (k/μ)) = A^j*D*(2*intE W' (k/μ)) := by ring
        _ ≤ A^j*D*(A*intE W k) := by gcongr
        _ = _ := by ring
    rw [add_one_mul] at hi'
    have B' := B _ (by simpa only [add_assoc] using hi') (ih (i+e) W' (k/μ) (by omega) (by omega)
      ((Nat.div_lt_iff_lt_mul valueNeZero_2).2 hk) ((Nat.div_le_self _ _).trans hT) (hW.trans w1A) (hvAux.trans w2A) (by omega))
    refine CardBox.mono B' ?_ (frameFlat hF hi (by simpa only [add_one_mul] using hi')) le_rfl le_rfl le_rfl
    generalize A^(j+1)*D*intE W k = y, A^j*D*intE W' (k/μ) = y', D*intE W k = y'' at *
    have a3:y'+y'' ≤ y := by omega
    have a4A := Nat.mul_le_mul_left K a3
    have ackBd2 := Nat.mul_le_mul_right ((k₀+1)^2) a4A
    have ackBd3:K*y'' ≤ K*y''*(k₀+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [AddBoxD.Le, add91, add92, add95, add114, add103, bkA, add_one_mul]
    rw [mul_add] at a4A ackBd2
    rw [add_mul] at ackBd2
    omega
/-- 选取r控制0 -/
lemma evalEqDer {e x c:ℕ} (a d:ℕ) (a0:0 < a) (d0:0 < d) (x2Aux:2 ≤ x) (h:c^e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d*μ ≤ x^r ∧ (a*c^r)^e ≤ μ^2 := by
  have a1:1 ≤ a^e := Nat.one_le_pow _ _ a0
  obtain ⟨r, hr⟩: ∃ r, r = 2*a^e*d*d := ⟨_, rfl⟩
  have h1:r ≤ x^r := (Nat.lt_pow_self x2Aux).le
  have h2:2*a^e*d ≤ x^r/d := (Nat.le_div_iff_mul_le d0).2 (hr ▸ h1)
  have h3 := Nat.lt_mul_div_succ (x^r) d0
  have h4:2 ≤ x^r/d := le_trans (by nlinarith) h2
  refine ⟨r, x^r/d, by rw [hr]; positivity, h4, Nat.mul_div_le _ _, ?_⟩
  generalize x^r/d = μ at *
  calc (a*c^r)^e = a^e*(c^e)^r := by rw [mul_pow, pow_right_comm]
    _ ≤ a^e*x^r := by gcongr
    _ ≤ a^e*(d*(2*μ)) := Nat.mul_le_mul_left _ (h3.le.trans (by gcongr; omega))
    _ = 2*a^e*d*μ := by ring
    _ ≤ μ*μ := by gcongr
    _ = μ^2 := (sq μ).symm
/-- 用幂律得A^(Nat.log μ k+1)≤z^2 -/
lemma logLePow9 {e A μ k z:ℕ} (e1:1 ≤ e) (hA:A^e ≤ μ^2) (hk:k^2 ≤ z^e) (z1A:1 ≤ z) (hz:A ≤ z) :
    A^(Nat.log μ k+1) ≤ z^2 := by
  rw [pow_succ, sq]
  refine Nat.mul_le_mul ?_ hz
  rcases k.eq_zero_or_pos with rfl | mvPA
  · simpa using z1A
  refine (Nat.pow_le_pow_iff_left (by omega:e ≠ 0)).1 (le_trans ?_ hk)
  calc (A^Nat.log μ k)^e = (A^e)^Nat.log μ k := pow_right_comm ..
    _ ≤ (μ^2)^Nat.log μ k := by gcongr
    _ = (μ^Nat.log μ k)^2 := pow_right_comm ..
    _ ≤ k^2 := by gcongr; exact Nat.pow_log_le_self μ mvPA.ne'
/-- 参数选择中有a≤l^a -/
lemma logBd5 {l:ℕ} (l2A:2 ≤ l) (a:ℕ):a ≤ l^a := (Nat.lt_pow_self l2A).le
/-- 参数选择中有a≤2^(a*l) -/
lemma aLePow11 {l:ℕ} (l1:1 ≤ l) (a:ℕ):a ≤ 2^(a*l) :=
  (logBd5 le_rfl a).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ l1))
/-- 用2的幂控制积 -/
lemma powBd341 {x a n T l:ℕ} (expLeNorm:3 ≤ l) (hT:T ≤ 2^l) (hn:n ≤ T) :
    x^(l+1)*(n*(a*(7*T)^5)) ≤ 2^((2*x+a+11)*l) :=
  calc x^(l+1)*(n*(a*(7*T)^5)) ≤ (2^x)^(2*l)*(2^l*(2^(a*l)*(2^l*2^l)^5)) := by
        gcongr ?_*(?_*(?_*(?_ * ?_)^5))
        · exact (Nat.pow_le_pow_left (logBd5 le_rfl x) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
        · exact hn.trans hT
        · exact aLePow11 (by omega) a
        · exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos expLeNorm)
    _ = _ := by simp only [← pow_mul, ← pow_add]; congr 1; ring
/-- 整数运算得logAbs y≤(g+1)^3*l^3 -/
lemma logLePow {y g l:ℕ} (l1:1 ≤ l) (h:y ≤ 2^(g*l)):logAbs y ≤ (g+1)^3*l^3 := by
  have h1 := (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow one_lt_two _)
  rw [logAbs, ← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3
end LtRight
end
end APF.DCB
end

/- P.M19861 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 构造CardBox所需见证 -/
def ValFrame (e x C C':ℕ):Prop := ∀ (V:Val.{0}) (frameA:Frame) (T h i₀ i₁ v₀ K n:ℕ), FrameFlat V frameA x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v:ℕ), i₀ ≤ i → i+lam ≤ i₁ → k ≤ T → k^2 ≤ z^e → C' ≤ z → (Nat.log 2 T+2)^C' ≤ lam →
    C'*(n+(Nat.log 2 T+2)^2) ≤ k₀ → W*2^(2*k)*(k+1) ≤ v → 2^(T/2+2*k+k₀)*T^C' ≤ v →
    C'*v₀ ≤ v → z^2*lam*v ≤ 2^T →
    CardBox frameA T h i ⟨lam, z^2*lam*K*v, z^2*lam*K*v*(k₀+1)^2, 0, z^2*lam*v⟩ W (2^(2*k)) k
open LtRight in
/-- 选取C使ValFrame e x C C'' -/
theorem totalEqZero {e x c c₂ C C':ℕ} (h0:1 ≤ e) (h1:2 ≤ c) (h2:c^e ≤ x) (_h3:c₂^2 ≤ 2^C) (h4:x ≤ C)
    (h5:2 ≤ c₂) (H:ValFrame2 x c c₂ C) (H':SecIsSec x C C'): ∃ C'', ValFrame e x C C'' := by
  have ofRealIdentity:c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have hLeLeft5:60 ≤ ofNat2 C := Nat.le_add_left _ _
  obtain ⟨r, μ, tendstoGtAtTop, μ2, hX, hA⟩ := evalEqDer (32*(2*ofNat2 C+1)) (4*ofNat2 C+2) (by omega) (by omega)
    (h1.trans ofRealIdentity) h2
  obtain ⟨A, eA⟩: ∃ A, A = 32*(2*ofNat2 C+1)*c^r := ⟨_, rfl⟩
  obtain ⟨hExBd, eβ⟩: ∃ g, g = 2*x+(C'+1)+11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩: ∃ γ, γ = r*C+1+(lePosLeft C μ*4*c₂^r+hExBd) := ⟨_, rfl⟩
  obtain ⟨D₁, hC25⟩: ∃ D₁, D₁ = 8*lePosLeft C μ*x^r*ofNat2 C := ⟨_, rfl⟩
  obtain ⟨δ, hPowEqDivDiv⟩: ∃ δ, δ = (r*C+2+4*C'+3*10^8)*(hExBd+(x^r*ofNat2 C+1)+1)^3*D₁ := ⟨_, rfl⟩
  obtain ⟨C'', q1A, q2A, q3A, q4A, q5, q6⟩: ∃ C'', γ*μ ≤ C'' ∧ A ≤ C'' ∧ δ+4 ≤ C'' ∧ 3*r+6+2 ≤ C'' ∧
      2*(C'+1) ≤ C'' ∧ C ≤ C'' := ⟨γ*μ+A+(δ+4)+(3*r+8)+2*(C'+1)+C, by omega⟩
  refine ⟨C'', fun V frameA T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz hCz hlam hk₀ hv1 hv2Aux hOne14 hPowEqMap => ?_⟩
  have SgEquivSubH:10^8 ≤ T := E.2.2.1
  have n0:0 < n := E.2.2.2.1
  have A2:2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩: ∃ l, l = Nat.log 2 T+2 := ⟨_, rfl⟩
  rw [← el] at hlam hk₀
  have expLeNorm:3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT:T ≤ 2^l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have instNoIndexOfNat: ∀ a, a ≤ C'' → l^a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans hlam
  have hβ := powBd341 (x := x) (a := C'+1) expLeNorm hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have w1A:(C'+1)*(7*T)^5 ≤ n*((C'+1)*(7*T)^5) := Nat.le_mul_of_pos_left _ n0
  have w2A:T ≤ (C'+1)*(7*T)^5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7*T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have smSym:n ∣ n*((C'+1)*(7*T)^5) := dvd_mul_right _ _
  generalize n*((C'+1)*(7*T)^5) = w₀ at *
  have hΛ:logAbs (x^(l+1)*w₀*(x^r*(ofNat2 C*T))) ≤ (hExBd+(x^r*ofNat2 C+1)+1)^3*l^3 := by
    refine logLePow (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x^r)]
    gcongr
    exact aLePow11 (by omega) _
  have real50:n+l^2 ≤ γ*(n+l^2) := Nat.le_mul_of_pos_left _ (by omega)
  have hPowEqMulLeMulLeft:γ*l ≤ γ*(n+l^2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have hMulEqLeMulOfPosRight:γ ≤ γ*l := Nat.le_mul_of_pos_right _ (by omega)
  have hPow188:lePosLeft C μ*(4*(x^(l+1)*w₀)*c₂^r) ≤ 2^(γ*(n+l^2)) :=
    calc _ = lePosLeft C μ*4*c₂^r*(x^(l+1)*w₀) := by ring
      _ ≤ 2^(lePosLeft C μ*4*c₂^r*l)*2^(hExBd*l) := Nat.mul_le_mul (aLePow11 (by omega) _) hβ
      _ ≤ 2^(γ*l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos hPowEqMulLeMulLeft
  have hCEqLeMulOfPosRight:C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := exLogCard H H' E (by omega) ofRealIdentity h4 (by omega) (l := l+1) (κ := γ*(n+l^2)) (k₀ := k₀)
    (W₀ := 2^(T/2+k₀)) tendstoGtAtTop (by omega) hX (by omega) smSym (le_trans (by gcongr; omega) w1A) (w2A.trans w1A) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) hPow188
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← hC25] at Lv
  have hOneBd := oneBd45 (x^(l+1)*w₀*(x^r*(ofNat2 C*T)))
  generalize logAbs (x^(l+1)*w₀*(x^r*(ofNat2 C*T))) = Λ at *
  obtain ⟨D, eD⟩: ∃ D, D = (r*C+2+2*C'*(l+1)+3*10^8)*Λ*D₁ := ⟨_, rfl⟩
  rw [← eD] at Lv
  have D1:4000*(ofNat2 C+1) ≤ D :=
    calc 4000*(ofNat2 C+1) ≤ (0+3*10^8)*1*(8*1*1*ofNat2 C) := by omega
      _ ≤ D := by
          rw [eD, hC25]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2:D ≤ lam :=
    calc D ≤ (r*C+2+4*C'+3*10^8)*l*((hExBd+(x^r*ofNat2 C+1)+1)^3*l^3)*D₁ := by
          rw [eD]
          gcongr
          have a1:r*C+2+3*10^8 ≤ (r*C+2+3*10^8)*l := Nat.le_mul_of_pos_right _ (by omega)
          have a2:C'*(l+1) ≤ C'*(2*l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ*l^4 := by rw [hPowEqDivDiv]; ring
      _ ≤ l^δ*l^4 := Nat.mul_le_mul_right _ (logBd5 (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact instNoIndexOfNat _ q3A
  have hj:(Nat.log μ k+1)*(3*r+3*(l+1)) ≤ lam :=
    calc _ ≤ l*((3*r+6)*l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2:r ≤ r*l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3*r+6)*l^2 := by ring
      _ ≤ l^(3*r+6)*l^2 := Nat.mul_le_mul_right _ (logBd5 (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact instNoIndexOfNat _ q4A
  have hg := logLePow9 (μ := μ) h0 (eA ▸ hA) hz (by omega) (q2A.trans hCz)
  have P0:0 < 2^(2*k)*(k+1) := by positivity
  have unifIffSr:W ≤ v/(2^(2*k)*(k+1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have IsOpenConvexCondition:2^(T/2+k₀) ≤ v/(2^(2*k)*(k+1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ hv2Aux)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have InlIdentityReprCondition := Nat.div_mul_le_self v (2^(2*k)*(k+1))
  have IdealMvP2 := Nat.lt_mul_div_succ v P0
  generalize v/(2^(2*k)*(k+1)) = W' at *
  have hMap_35:2^(2*k)*(k+1) ≤ W'*(2^(2*k)*(k+1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) IsOpenConvexCondition)
  rw [mul_add_one, mul_comm _ W'] at IdealMvP2
  rw [← mul_assoc W'] at InlIdentityReprCondition IdealMvP2 hMap_35
  change intE W' k ≤ v at InlIdentityReprCondition
  have ContainsCard7:v ≤ 2*intE W' k := by rw [intE]; omega
  have y:A^(Nat.log μ k+1)*D*intE W' k ≤ z^2*lam*v := by gcongr
  have adjoinRootRoot:K*(A^(Nat.log μ k+1)*D*intE W' k) ≤ z^2*lam*K*v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := sgIffMat Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k+1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk IsOpenConvexCondition (by have := Nat.mul_le_mul_right v₀ q5; linarith) (y.trans hPowEqMap)
  exact CardBox.mono B ⟨hj, adjoinRootRoot, Nat.mul_le_mul_right _ adjoinRootRoot, le_rfl, y⟩ (frameFlat E.1 hi hi') unifIffSr le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))
end
end APF.DCB
end

/- P.M39054 -/
section
open Finset
noncomputable section
namespace APF.FlatR.BlankFlat
open Flat (Vleft)
/-- PostCarrier2含L及X -/
structure PostCarrier2:Type 1 where
  L:Type
  X:L → Type
  [blank4:Fintype L]
  [blank3:DecidableEq L]
  [hFinPlaceE: ∀ l, Fintype (X l)]
  d:L → EuPl
  wt: ∀ l, X l → ℝ
  blank: ∀ l, X l
  hBlankEqZero: ∀ l, wt l (blank l) = 0
/-- 实现projectionType93实例 -/
instance gi1027x22x0:projectionType93 @PostCarrier2.blank4 := @PostCarrier2.blank4
/-- 实现projectionType93实例 -/
instance gi1027x22x1:projectionType93 @PostCarrier2.blank3 := @PostCarrier2.blank3
/-- 实现projectionType93实例 -/
instance gi1027x22x2:projectionType93 @PostCarrier2.hFinPlaceE := @PostCarrier2.hFinPlaceE
/-- 规定curveSubm的归纳类型 -/
inductive curveSubm (L:Type):Type
  | o | z | t
  | hidAux (l:L)
  deriving DecidableEq
namespace curveSubm
variable {L:Type}
/-- 由toFun构造isomorphic2 -/
def isomorphic2 (L:Type):Option (Option (Option L)) ≃ curveSubm L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => hidAux l
  invFun | o => none | z => some none | t => some (some none) | hidAux l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl
/-- 赋予curveSubm L有限枚举 -/
instance [Fintype L]:Fintype (curveSubm L) := Fintype.ofEquiv _ (isomorphic2 L)
/-- 把连乘化为积 -/
theorem prod_eq [Fintype L] {M:Type} [CommMonoid M] (f:curveSubm L → M) :
    ∏ v, f v = f o*f z*f t * ∏ l, f (hidAux l) := by
  rw [← (isomorphic2 L).prod_comp]
  simp only [Fintype.prod_option, mul_assoc]
  rfl
/-- 把求和化为和 -/
theorem sum_eq [Fintype L] {M:Type} [AddCommMonoid M] (f:curveSubm L → M) :
    ∑ v, f v = f o+f z+f t + ∑ l, f (hidAux l) := by
  rw [← (isomorphic2 L).sum_comp]
  simp only [Fintype.sum_option, add_assoc]
  rfl
/-- 取值为curveSubm.rec O Z K X -/
abbrev evalEqZero_3 (O Z K:Type) (X:L → Type):curveSubm L → Type := curveSubm.rec O Z K X
/-- 取值为curveSubm.rec a b k x -/
def rec4 {O Z K:Type} {X:L → Type} (a:O) (b:Z) (k:K) (x: ∀ l, X l): ∀ v, evalEqZero_3 O Z K X v :=
  curveSubm.rec a b k x
/-- 由p和x构造encodeBd -/
def encodeBd (O Z K:Type) (X:L → Type):O × Z × K × (∀ l, X l) ≃ ∀ v, evalEqZero_3 O Z K X v where
  toFun p := rec4 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (hidAux l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl
/-- 选取a使x=rec4 a b k y -/
theorem ptsNeMvPoly {O Z K:Type} {X:L → Type} (x: ∀ v, evalEqZero_3 O Z K X v): ∃ a b k y, x = rec4 a b k y :=
  ⟨_, _, _, _, ((encodeBd O Z K X).right_inv x).symm⟩
end curveSubm
/-- 由curveSubm.rec构造surjIffVal -/
def PostCarrier2.surjIffVal (H:PostCarrier2) (h s:ℝ):curveSubm H.L → EuPl := curveSubm.rec 0 !₂[0, h] !₂[0, s] H.d
/-- sr5含O及Z -/
structure sr5 (H:PostCarrier2) (K:Type):Type 1 where
  O:Type
  Z:Type
  [blank5:Fintype O]
  [zMod_35:Fintype Z]
  T:O → Z → K → (∀ l, H.X l) → ℚ
  w:O → ℝ
/-- 为@sr5.blank5给出projectionType93 -/
instance gi1027x73x0:projectionType93 @sr5.blank5 := @sr5.blank5
/-- 为sr5.zMod_35给出projectionType93 -/
instance gi1027x73x1:projectionType93 @sr5.zMod_35 := @sr5.zMod_35
namespace sr5
variable {H:PostCarrier2} {K:Type} [Fintype K]
/-- 由V和X构造recZMod -/
abbrev recZMod (A:sr5 H K) (h s:ℝ):kronT where
  V := curveSubm H.L
  X := curveSubm.evalEqZero_3 A.O A.Z K H.X
  hFinPlaceE := curveSubm.rec A.blank5 A.zMod_35 inferInstance H.hFinPlaceE
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.hidAux l)
  y := H.surjIffVal h s
  wt := curveSubm.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  finsuppStrictBd := 0
variable {A B C:sr5 H K} {h s G:ℝ}
/-- 把suppLeUniv化为和 -/
theorem recEqSum (A:sr5 H K) (h s:ℝ) (a b k x) :
    (A.recZMod h s).suppLeUniv (curveSubm.rec4 a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  have:(A.recZMod h s).suppLeUniv (curveSubm.rec4 a b k x) = A.w a+0+0 + ∑ l, H.wt l (x l)+0 :=
    congrArg (· + (0:ℝ)) (curveSubm.sum_eq _)
  simpa using this
/-- 把suppLeUniv化为A.w a -/
theorem recMod (A:sr5 H K) (h s:ℝ) (a b k):(A.recZMod h s).suppLeUniv (curveSubm.rec4 a b k H.blank) = A.w a := by
  simp [recEqSum, H.hBlankEqZero]
/-- 要求存在P满足有界条件 -/
def MesEquiv (A B:sr5 H K):Prop :=
  ∃ (P:A.O → B.O → ℚ) (Q:A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a'*Q b b'*B.T a' b' k x) ∧ ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'
/-- 由prod_ite_zero推得evalNe -/
theorem MesEquiv.evalNe (hr:A.MesEquiv B) (h s:ℝ):(A.recZMod h s).ZXH (B.recZMod h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M:curveSubm H.L → (∀ v, (A.recZMod h s).X v) → (∀ v, (B.recZMod h s).X v) → ℚ := fun v x x' =>
    curveSubm.rec (P (x .o) (x' .o)) (Q (x .z) (x' .z)) (if x' .t = x .t then 1 else 0)
      (fun l => if x' (.hidAux l) = x (.hidAux l) then 1 else 0) v
  have key: ∀ a b k x a' b' k' x', ∏ v, M v (curveSubm.rec4 a b k x) (curveSubm.rec4 a' b' k' x') =
      if k' = k ∧ x' = x then P a a'*Q b b' else 0 := fun a b k x a' b' k' x' => by
    rw [curveSubm.prod_eq]
    change P a a'*Q b b'*(if k' = k then 1 else 0) * ∏ l, (if x' l = x l then (1:ℚ) else 0) = _
    rw [prod_ite_zero]
    by_cases hk:k' = k <;> simp [hk, funext_iff]
  refine kronT.MatIsSymmCases.evalNe (prodLoc (H.surjIffVal h s) M ?_ ?_ ?_)
  · rintro (_ | _ | _ | l) x₁ x₂ x₁' x₂' e e'
    · simp only [M, e .o rfl, e' .o rfl]
    · simp only [M, e .z rfl, e' .z rfl]
    · simp only [M, e .t rfl, e' .t rfl]
    · simp only [M, e (.hidAux l) rfl, e' (.hidAux l) rfl]
  · intro x
    obtain ⟨a, b, k, x, rfl⟩ := curveSubm.ptsNeMvPoly x
    refine (hT a b k x).trans (Eq.trans ?_ (@Equiv.sum_comp _ _ _ _ (_) _ (curveSubm.encodeBd B.O B.Z K H.X) _))
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    change _ = ∑ k', ∑ x', (∏ v, M v (curveSubm.rec4 a b k x) (curveSubm.rec4 a' b' k' x'))*B.T a' b' k' x'
    simp [key, ite_and]
  · intro x x' _ h1
    obtain ⟨a, b, k, x, rfl⟩ := curveSubm.ptsNeMvPoly x
    obtain ⟨a', b', k', x', rfl⟩ := curveSubm.ptsNeMvPoly x'
    rw [key] at h1
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := ite_ne_right_iff.1 h1
    rw [recEqSum, recEqSum]
    exact add_le_add_left (hw _ _ (left_ne_zero_of_mul h2)) _
omit [Fintype K] in
/-- 构造MesEquiv所需映射 -/
theorem MesEquiv.iteMulNeRightIff (f:A.O → B.O) (g:A.Z → B.Z) (hT: ∀ a b, A.T a b = B.T (f a) (g b))
    (hw: ∀ a, A.w a ≤ B.w (f a)):A.MesEquiv B := by
  classical
  refine ⟨fun a a' => if a' = f a then 1 else 0, fun b b' => if b' = g b then 1 else 0, fun a b k x => ?_,
    fun a a' h => ?_⟩
  · simp [hT, ite_mul]
  · rw [(ite_ne_right_iff.1 h).1]
    exact hw a
/-- 由O和Z构造add -/
abbrev add (A B:sr5 H K):sr5 H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w
omit [Fintype K] in
/-- 由sum_sum_type推得elimSumType -/
theorem MesEquiv.elimSumType (hr:A.MesEquiv B) (C:sr5 H K):(sr5.add A C).MesEquiv (sr5.add B C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0,
    Sum.elim (fun b => Sum.elim (Q b) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;> simp [hT]
  · rintro (a | a) (a' | a') h
    · exact hw a a' h
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
omit [Fintype K] in
/-- 由le_rfl推得swapLeRfl -/
theorem swapLeRfl (A B:sr5 H K):(sr5.add A B).MesEquiv (sr5.add B A) :=
  .iteMulNeRightIff Sum.swap Sum.swap (by rintro (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) <;> exact le_rfl)
omit [Fintype K] in
/-- 由le_rfl推得equivSumAssoc -/
theorem equivSumAssoc (A B C:sr5 H K):(sr5.add (sr5.add A B) C).MesEquiv (sr5.add A (sr5.add B C)) :=
  .iteMulNeRightIff (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> exact le_rfl)
omit [Fintype K] in
/-- 由le_rfl推得equivAssoc2 -/
theorem equivAssoc2 (A B C:sr5 H K):(sr5.add A (sr5.add B C)).MesEquiv (sr5.add (sr5.add A B) C) :=
  .iteMulNeRightIff (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) <;> exact le_rfl)
omit [Fintype K] in
/-- 按定义得A.MesEquiv (sr5.add A B) -/
theorem inlLeRfl2 (A B:sr5 H K):A.MesEquiv (sr5.add A B) := .iteMulNeRightIff .inl .inl (fun _ _ => rfl) fun _ => le_rfl
end sr5
end APF.FlatR.BlankFlat
end
end

/- P.M76178 -/
section
open Finset
noncomputable section
namespace APF.FlatR.BlankFlat
open Flat (Vleft)
/-- 构造有限集evalMem -/
def evalMem (L:Type) [DecidableEq L]:Finset (curveSubm L) := {.o, .z}
/-- 化简得curveSubm.o∈evalMem L -/
theorem aevalMemMem {L:Type} [DecidableEq L]:curveSubm.o ∈ evalMem L := by simp [evalMem]
/-- 用Vleft控制h -/
theorem PostCarrier2.hLeVleft (H:PostCarrier2) {h:ℝ} (hh:0 ≤ h) (s:ℝ):h ≤ Vleft fun v:evalMem H.L => H.surjIffVal h s v :=
  (distEqT hh).ge.trans (distLeVleft (fun v:evalMem H.L => H.surjIffVal h s v) ⟨.o, aevalMemMem⟩ ⟨.z, by simp [evalMem]⟩)
/-- 用s+Real.pi*R控制Vleft -/
theorem PostCarrier2.vleftLeAdd2 (H:PostCarrier2) {h s R:ℝ} (hh:0 ≤ h) (hs:h ≤ s) (hR:0 ≤ R) (hd: ∀ l, ‖H.d l‖ ≤ R) :
    Vleft (H.surjIffVal h s) ≤ s+Real.pi*R := by
  refine vleftLeAdd _ (hh.trans hs) hR ?_
  rintro (_ | _ | _ | l)
  exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]
namespace sr5
variable {H:PostCarrier2} {K:Type} [Fintype K] {A B C:sr5 H K} (F:Flat) {h s G:ℝ}
/-- 取值为(A.recZMod h s).ex F G -/
abbrev ex (A:sr5 H K) (F:Flat) (h s G:ℝ):ℝ := (A.recZMod h s).ex F G
/-- 推出A.ex F h s G≤B.ex F h s G -/
theorem MesEquiv.sumLeCard (hr:A.MesEquiv B) (hG:0 < G):A.ex F h s G ≤ B.ex F h s G := (hr.evalNe h s).sumLeCard F hG
open Classical in
/-- 定义evRange -/
abbrev evRange (A:sr5 H K) (p:A.O → A.Z → Prop):sr5 H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }
/-- 用A.ex F h s G控制ex -/
theorem addBd166 (A:sr5 H K) (α:A.O → ℕ) (β:A.Z → ℕ) (e:ℕ) (he: ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a+β b)
    (hG:0 < G):(A.evRange fun a b => α a+β b = e).ex F h s G ≤ A.ex F h s G := by
  let g: ∀ v, (A.recZMod h s).X v → ℕ := curveSubm.rec α β (fun _ => 0) fun _ _ => 0
  have hg: ∀ x: ∀ v, (A.recZMod h s).X v, ∑ v, g v (x v) = α (x .o)+β (x .z) := fun x => by
    rw [curveSubm.sum_eq]
    simp [g]
  have := (sum103 (A.recZMod h s) g e fun x hx => hg x ▸ he _ _ _ _ hx).sumLeCard F hG
  simp only [hg] at this
  convert this using 1
  refine congrArg (fun T => ((A.recZMod h s).evalIffShift T).ex F G) (funext fun x => ?_)
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl
/-- 由curveSubm.rec构造lab -/
def lab (A B:sr5 H K) (h s:ℝ): ∀ v, ((sr5.add A B).recZMod h s).X v → Bool :=
  curveSubm.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true
/-- 由evalMem推得recEvalMem -/
theorem recEvalMem (A B:sr5 H K) (h s:ℝ):((sr5.add A B).recZMod h s).ExpMul2 (evalMem H.L) (lab A B h s) := by
  intro x hx
  obtain ⟨a, b, k, x, rfl⟩ := curveSubm.ptsNeMvPoly x
  have hab:a.isLeft = b.isLeft := by
    rcases a with a | a <;> rcases b with b | b <;> first | rfl | exact absurd rfl hx
  intro u hu v hvAux
  simp only [evalMem, mem_insert, mem_singleton] at hu hvAux
  rcases hu with rfl | rfl <;> rcases hvAux with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]
omit [Fintype K] in
/-- 验证evRange满足A.MesEquiv -/
theorem isLeft6 (A B:sr5 H K):A.MesEquiv ((sr5.add A B).evRange fun a _ => a.isLeft = true) :=
  .iteMulNeRightIff .inl .inl (fun _ _ => by funext k x; simp) fun _ => le_rfl
omit [Fintype K] in
/-- 验证evRange满足B.MesEquiv -/
theorem isLeft5 (A B:sr5 H K):B.MesEquiv ((sr5.add A B).evRange fun a _ => a.isLeft = false) :=
  .iteMulNeRightIff .inr .inr (fun _ _ => by funext k x; simp) fun _ => le_rfl
omit [Fintype K] in
/-- 由le_rfl推得isLeftE4 -/
theorem isLeftE4 (A B:sr5 H K):((sr5.add A B).evRange fun a _ => a.isLeft = true).MesEquiv A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = a then 1 else 0) 0, Sum.elim (fun b b' => if b' = b then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
    · exact absurd rfl h
omit [Fintype K] in
/-- 由absurd推得isLeftE3 -/
theorem isLeftE3 (A B:sr5 H K):((sr5.add A B).evRange fun a _ => a.isLeft = false).MesEquiv B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a' = a then 1 else 0, Sum.elim 0 fun b b' => if b' = b then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
/-- 分情形时用和控制ex -/
theorem addBd182 (A B:sr5 H K) (hG:0 < G) (hV:Vleft (H.surjIffVal h s) ≤ G) :
    (sr5.add A B).ex F h s G ≤ A.ex F h s G+B.ex F h s G := by
  let T:Bool → (∀ v, ((sr5.add A B).recZMod h s).X v) → ℚ := fun c =>
    (((sr5.add A B).evRange fun a _ => a.isLeft = c).recZMod h s).T
  have hT: ∑ c, T c = ((sr5.add A B).recZMod h s).T := by
    funext x
    rw [Fintype.sum_bool]
    cases hx:(x .o).isLeft <;> simp [T, hx]
  have := kronT.hasGtFac F ((sr5.add A B).recZMod h s) T hG hV
  rw [hT, Fintype.sum_bool] at this
  exact this.trans (add_le_add ((isLeftE4 A B).sumLeCard F hG) ((isLeftE3 A B).sumLeCard F hG))
/-- 用ex控制和 -/
theorem addBd160 (A B:sr5 H K) (hG:0 < G) (hh:G ≤ h) :
    A.ex F h s G+B.ex F h s G ≤ (sr5.add A B).ex F h s G := by
  have := kronT.sumBd33 F ((sr5.add A B).recZMod h s) (evalMem H.L) (lab A B h s) (recEvalMem A B h s) aevalMemMem hG
    (hh.trans (H.hLeVleft (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at this
  exact (add_le_add ((isLeft6 A B).sumLeCard F hG) ((isLeft5 A B).sumLeCard F hG)).trans this
/-- 用积控制ex -/
def Le (F:Flat) (h s G c:ℝ) (A B:sr5 H K):Prop := ∀ Z:sr5 H K, (sr5.add A Z).ex F h s G ≤ c*(sr5.add B Z).ex F h s G
variable {F} {c c':ℝ}
/-- 改写得Le F h s G 1 A B -/
theorem MesEquiv.le (hr:A.MesEquiv B) (hG:0 < G):Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact (hr.elimSumType Z).sumLeCard F hG
/-- 改写得Le F h s G (c*c') A C -/
theorem Le.trans (h₁:Le F h s G c A B) (h₂:Le F h s G c' B C) (hc:0 ≤ c):Le F h s G (c*c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)
/-- 化简得Le F h s G c A C -/
theorem Le.mulOne2 (h₁:Le F h s G c A B) (h₂:B.MesEquiv C) (hc:0 ≤ c) (hG:0 < G):Le F h s G c A C := by
  simpa only [mul_one] using h₁.trans (h₂.le hG) hc
/-- 化简得Le F h s G c A C -/
theorem MesEquiv.oneZeroLeOne (h₁:A.MesEquiv B) (h₂:Le F h s G c B C) (hG:0 < G):Le F h s G c A C := by
  simpa only [one_mul] using (h₁.le hG).trans h₂ zero_le_one
/-- 高斯模型中传递Le条件 -/
theorem Le.elimSumType (h₁:Le F h s G c A B) (C:sr5 H K) (hc:0 ≤ c) (hG:0 < G) :
    Le F h s G c (sr5.add A C) (sr5.add B C) := fun Z =>
  ((equivSumAssoc A C Z).sumLeCard F hG).trans ((h₁ _).trans (mul_le_mul_of_nonneg_left ((equivAssoc2 B C Z).sumLeCard F hG) hc))
/-- 高斯模型中传递Le条件 -/
theorem Le.mulOneA (h₁:Le F h s G c A B) (C:sr5 H K) (hc:0 ≤ c) (hG:0 < G) :
    Le F h s G c (sr5.add C A) (sr5.add C B) :=
  (swapLeRfl C A).oneZeroLeOne ((h₁.elimSumType C hc hG).mulOne2 (swapLeRfl B C) hc hG) hG
end sr5
end APF.FlatR.BlankFlat
end
end

/- P.M89947 -/
section
open Finset
noncomputable section
namespace APF.FlatR.BlankFlat.sr5
variable {H:PostCarrier2} {K K':Type} [Fintype K] [Fintype K']
open Classical in
/-- 由O和Z构造symNe -/
abbrev symNe (K:Type) [Fintype K] (P:sr5 H K'):sr5 H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w
/-- 由O和Z构造midFldGt -/
abbrev midFldGt (Y:sr5 H K) {ι:Type} [Fintype ι] (J:ι → Y.O):sr5 H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)
/-- 逐点证明symNe2 -/
theorem symNe2 (P P':sr5 H K'):((sr5.add P P').symNe K).MesEquiv (sr5.add (P.symNe K) (P'.symNe K)) := by
  refine .iteMulNeRightIff id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp
variable (Y:sr5 H K) {ι:Type} [Fintype ι] (J:ι → Y.O)
/-- 由O和Z构造triA -/
abbrev triA:sr5 H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.symNe K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.midFldGt J).symNe K).T i b
  w := Sum.elim Y.w (Y.midFldGt J).w
/-- 由sum_sum_type推得triSymNe -/
theorem triSymNe:(triA Y J).MesEquiv (sr5.add (Y.symNe K) (Y.midFldGt J)) := by
  classical
  refine ⟨Sum.elim (fun a => Sum.elim (fun a' => if a' = a then 1 else 0) 0)
      fun i => Sum.elim (fun a' => if a' = J i then 1 else 0) fun i' => if i' = i then -1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b then if c.1.2 = c.2 then 1 else 0 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
  · rintro (a | i) (a' | i') h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact absurd rfl h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact (congrArg (Y.midFldGt J).w (ite_ne_right_iff.1 h).1).ge
variable {F:Flat} {h s G:ℝ}
/-- 用absurd推出Le -/
theorem symNeTri (hG:0 < G):Le F h s G 1 (sr5.add Y ((Y.midFldGt J).symNe K)) (triA Y J) := by
  intro Z
  let α:(sr5.add (triA Y J) Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β:(sr5.add (triA Y J) Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (MesEquiv.sumLeCard F ?_ hG) (addBd166 F (sr5.add (triA Y J) Z) α β 1 ?_ hG)
  · refine .iteMulNeRightIff id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]
/-- 验证高斯模型的Le -/
theorem valBd3 (hG:0 < G):Le F h s G 1 (sr5.add Y ((Y.midFldGt J).symNe K)) (sr5.add (Y.symNe K) (Y.midFldGt J)) :=
  (symNeTri Y J hG).mulOne2 (triSymNe Y J) zero_le_one hG
end APF.FlatR.BlankFlat.sr5
end
end

/- P.M66197 -/
section
open Finset
noncomputable section
namespace APF.FlatR.BlankFlat
open Flat (Vleft)
/-- 化简证核对T与分段式相等 -/
theorem itePropextEq {M:Type} [Fintype M] [DecidableEq M] (y:Fin 2 → EuPl) (z:Fin 2 → M) :
    (kronT.mvPE M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]
/-- 化简证suppLeUniv为零 -/
theorem valEqZero503 {M V:Type} [Fintype M] [Fintype V] [DecidableEq V] (y:V → EuPl) (z):(kronT.mvPE M y).suppLeUniv z = 0 := by
  simp [kronT.suppLeUniv, kronT.mvPE]
/-- 环化简，把suppLeUniv化为和 -/
theorem inl4 (a b:kronT) (z):(a.mul b).suppLeUniv z = a.suppLeUniv (fun v => z (.inl v))+b.suppLeUniv fun v => z (.inr v) := by
  have:(a.mul b).suppLeUniv z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v)))+(a.finsuppStrictBd+b.finsuppStrictBd) :=
    congrArg (· + (a.finsuppStrictBd+b.finsuppStrictBd)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [kronT.suppLeUniv]
  ring
/-- 按定义，把ex化为基数 -/
theorem expE40 (F:Flat) (G:ℝ) (M:Type) [Fintype M] [Nonempty M] (p q:EuPl) :
    (kronT.mvPE M ![p, q]).ex F G = Real.exp (dist p q*Real.log (Fintype.card M)/G) := by
  classical
  have h0:(kronT.mvPE M ![p, q]).T ≠ 0 := fun h => by
    have := (itePropextEq _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [kronT.ex, ite_eq_right h0, kronT.zEqVleft, vleftEqDist]
namespace sr5
variable {H:PostCarrier2} {K K':Type} [Fintype K] [Fintype K'] (F:Flat) {h s G:ℝ}
open Classical in
/-- 由O和Z构造exMatDiagonal -/
abbrev exMatDiagonal (J:Type) [Fintype J] (X:sr5 H K):sr5 H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2
section exMatDiagonal
variable {J J':Type} [Fintype J] [Fintype J'] (X:sr5 H K)
omit [Fintype K] in
/-- 按定义证明itePropext -/
theorem itePropext (e:J → J') (he:Function.Injective e):(exMatDiagonal J X).MesEquiv (exMatDiagonal J' X) := by
  classical
  exact .iteMulNeRightIff (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl
omit [Fintype K] in
/-- 由le_rfl推得elimInl7 -/
theorem elimInl7:(exMatDiagonal (Option J) X).MesEquiv (sr5.add X (exMatDiagonal J X)) := by
  classical
  refine .iteMulNeRightIff (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl
omit [Fintype K] in
/-- 由le_rfl推得elimExacts -/
theorem elimExacts:(sr5.add X (exMatDiagonal J X)).MesEquiv (exMatDiagonal (Option J) X) := by
  classical
  refine .iteMulNeRightIff (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl
/-- 用外延性，把ex化为积 -/
theorem exp47 [Nonempty J] (hG:0 < G) (hh:0 ≤ h) :
    (exMatDiagonal J X).ex F h s G = Real.exp (h*Real.log (Fintype.card J)/G)*X.ex F h s G := by
  classical
  let b:kronT := (kronT.mvPE J ![0, !₂[0, h]]).mul (X.recZMod h s)
  let r:(∀ v, ((exMatDiagonal J X).recZMod h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (curveSubm.rec4 (x .o).2 (x .z).2 (x .t) fun l => x (.hidAux l))
  have key:((exMatDiagonal J X).recZMod h s).ZXH b ∧ b.ZXH ((exMatDiagonal J X).recZMod h s) := by
    refine pushInj r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.hidAux l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0:Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1:Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.hidAux l))]
    · refine Eq.trans ?_ (congrArg (· * _) (itePropextEq _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨curveSubm.rec4 (x (.inl (0:Fin 2)), x (.inr .o)) (x (.inl (1:Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.hidAux l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := curveSubm.ptsNeMvPoly x
      rw [recEqSum, inl4]
      exact ((congrArg₂ (· + ·) (valEqZero503 _ _) (recEqSum X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.sumLeCard F hG) (key.2.sumLeCard F hG)).trans ?_
  rw [kronT.mul46, expE40, distEqT hh]
end exMatDiagonal
/-- 分类时用基数控制ex -/
theorem symNeLeExp [Nonempty K] (P:sr5 H K') (hG:0 < G) (hs:h ≤ s) :
    (P.symNe K).ex F h s G ≤ P.ex F h h G*Real.exp ((s-h)*Real.log (Fintype.card K)/G) := by
  classical
  let b:kronT := (P.recZMod h h).mul (kronT.mvPE K ![!₂[0, h], !₂[0, s]])
  let r:(∀ v, ((P.symNe K).recZMod h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (curveSubm.rec4 (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.hidAux l)) ![(x .z).2, x .t]
  have key:((P.symNe K).recZMod h s).ZXH b := by
    refine keyZero r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.hidAux l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (itePropextEq _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := curveSubm.ptsNeMvPoly x
      rw [recEqSum, inl4]
      exact ((congrArg₂ (· + ·) (recEqSum P h h a c.1.1 c.1.2 x) (valEqZero503 _ _)).trans (add_zero _)).ge
  refine (key.sumLeCard F hG).trans_eq ?_
  rw [kronT.mul46, expE40, distEqSub hs]
open Classical in
/-- 由O和Z构造smMem2 -/
abbrev smMem2 (H:PostCarrier2) (K:Type) [Fintype K]:sr5 H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0
/-- 用ex控制基数 -/
theorem expLeSmMem [Nonempty K] (hG:0 < G) (hs:0 ≤ s) :
    Real.exp (s*Real.log (Fintype.card K)/G) ≤ (smMem2 H K).ex F h s G := by
  classical
  have key:(kronT.mvPE K ![0, !₂[0, s]]).ZXH ((smMem2 H K).recZMod h s) := by
    refine keyZero (fun x:Fin 2 → K => curveSubm.rec4 (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0:Fin 2) rfl, rfl, e (1:Fin 2) rfl, rfl]
    · exact (itePropextEq _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (valEqZero503 _ _).trans_le (recMod (smMem2 H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.sumLeCard F hG)
  rw [expE40, distEqT hs]
open Classical in
/-- 由O和Z构造mvPEqEval -/
abbrev mvPEqEval (H:PostCarrier2) (k₀:K) (g:ℝ):sr5 H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g
/-- 双向比较，把ex化为指数 -/
theorem evalNeZero_6 (k₀:K) (g:ℝ) (hG:0 < G):(mvPEqEval H k₀ g).ex F h s G = Real.exp (g/G) := by
  classical
  let b:kronT := (kronT.mvPE (V := Empty) Unit Empty.elim).up g
  have hb: ∀ x, b.T x = 1 := fun x => by simp [b, kronT.up, kronT.mvPE]
  have hx:((mvPEqEval H k₀ g).recZMod h s).T (curveSubm.rec4 () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key:b.ZXH ((mvPEqEval H k₀ g).recZMod h s) ∧ ((mvPEqEval H k₀ g).recZMod h s).ZXH b := by
    refine pushInj (fun _ => curveSubm.rec4 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e:Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := curveSubm.ptsNeMvPoly x
      obtain ⟨rfl, rfl⟩:k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e:Empty => e.elim, rfl⟩
    · rw [recMod]
      simp [b, kronT.suppLeUniv, kronT.up, kronT.mvPE]
  have h0:b.T ≠ 0 := fun e => one_ne_zero ((hb fun e:Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.sumLeCard F hG) (key.1.sumLeCard F hG)).trans ?_
  rw [kronT.ex, ite_eq_right h0, kronT.zMod21, kronT.zEqVleft]
  simp
/-- 按定义，比较ex在h和h'处 -/
theorem recLeRflLe (P:sr5 H K) [Subsingleton P.Z] (h h' s:ℝ) (hG:0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (keyZero (a := P.recZMod h s) (b := P.recZMod h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).sumLeCard F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.hidAux l) rfl]
end sr5
end APF.FlatR.BlankFlat
end
end

/- P.M95573 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
/-- 通过subtype构造valEqZero7 -/
def valEqZero7 (m:ℕ):Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
end IndepH
end APF.Ultralimits
end
end
