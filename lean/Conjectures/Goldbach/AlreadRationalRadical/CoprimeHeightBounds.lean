import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.AdditivePrimeLevels
import Conjectures.Goldbach.AlreadRationalRadical.PrimePowerSupportLifts

/-! 用幂塔控制成对互素条件所需的参数，并估计滤过的一阶矩与层间距离。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M86419 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS APF.RMA APF.ResGeo APF.PPM
open APF.PPM.WittGeo
open APF.PPM.WittGeo.MesGeLeDual
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
  {σ:Type} [Fintype σ] [DecidableEq σ] {j:σ → ℕ} {E:σ × Bool → MSS → ZMod (p^n)}
section ModelValuationSubringCondition
variable (d:CardSubMemH ζ κ j E)
/-- 分情形求isHomA的值 -/
private theorem isHom12 (β:σ) {i:ℕ} (hi:i ≤ j β+1) :
    isHomA (d.b.logAbs β) ((d.b.X β).ζ (isHomMap (bVec 0) i)) = ζ E (inrEqPow n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [bot11, (d.b.X β).bGt.bot, valEqZero186, valEqZero87 h d.valE2, isHomA, FMS.coneEqZero]
  · have lt:i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [addEqSingle h d.valE2 _ ⟨i, lt⟩, lowDigits] using
      d.b.zMod_27 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)
/-- 核对isHomA与ζ相等 -/
private theorem isHomEqAdd4 (β:σ) {i:ℕ} (hi:i ≤ j β) :
    isHomA (d.b.logAbs β) ((d.b.X β).ζ (isHomMap (bVec 1) (i+1))) = ζ E (inrEqPow n (β, true) (i+1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.pairA β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (addEqSingle h d.valE2 (β, true) ⟨i, _⟩).symm
/-- 把up化为isHomA -/
private theorem prodEqIsHom (β:σ) (z:ZMod (p^(j β+1))) :
    (d.prod5 β z).up = isHomA (d.b.logAbs β) ((d.b.X β).ζ (isHomMap (bVec 0+z • bVec 1) (j β+1))) :=
  congrArg (isHomA (d.b.logAbs β)) ((d.b.X β).algEqRk z)
/-- 把up化为isHomA -/
private theorem prodEqIsHom2 (β:σ) :
    (d.prod5 β 0).up = isHomA (d.b.logAbs β) ((d.b.X β).ζ (isHomMap (bVec 0) (j β+1))) := by
  rw [prodEqIsHom, zero_smul, add_zero]
/-- 逐分支定义prod108 -/
private def prod108:σ × Bool → APF.PPM.MatMod W.M
  | (β, false) => d.prod5 β 0
  | (β, true) => d.uEqLex β
/-- 将up写作ζ值 -/
private theorem prodEqAdd: ∀ q, (prod108 d q).up = ζ E (inrEqPow n q (j q.1+1))
  | (β, false) => (prodEqIsHom2 d β).trans (isHom12 d β le_rfl)
  | (β, true) => isHomEqAdd4 d β le_rfl
/-- 由d.C.comapSm构造sub185 -/
private def sub185:MsSpaceCell (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.comapSm (flat σ) (flat σ).measurable
/-- 使f q与几乎处处相等 -/
private theorem subEqAdd5: ∃ f:σ × Bool → Lp ℝ 2 (sub185 d).ν,
    (∀ q, f q =ᵐ[(sub185 d).ν] fun x => x q) ∧
      ∀ q, (sub185 d).subMemL (f q) = ζ E (inrEqPow n q (j q.1+1)) := by
  have cells: ∀ q a, (sub185 d).cell {x | a ≤ x q} = (prod108 d q).up.step a ∧
      (sub185 d).cell {x | a ≤ -x q} = (prod108 d q).degEv.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.cellIff2.hCellEqProd β a, d.cellIff2.hCellEqProd2 β a⟩
    · exact ⟨d.cellIff2.hCellEqStep β a, d.cellIff2.hCellEqStep_2 β a⟩
  choose f hf subMemL _ using L2F.univLeAdd (sub185 d) cells
  exact ⟨f, hf, fun q => (subMemL q).trans (prodEqAdd d q)⟩
include d in
/-- 用normal推出SubEqCases -/
private theorem spanGtAdd3 (w:(σ × Bool) × Fin n → ℝ≥0) (a:σ × Bool → ℝ≥0) (b:ℝ≥0) :
    SubEqCases (APF.RMA.box (b • ζ E w) (boxSum Finset.univ fun q => a q • ζ E (inrEqPow n q (j q.1+1)))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.valE2, ← sumEqSpan2 h d.valE2, ← h.add E _ _ d.valE2]
  exact d.ex.normal E _ d.valE2
include d in
/-- 按定义求cPair的值 -/
private theorem matEqAdd36 (q q':σ × Bool) :
    cPair (ζ E (inrEqPow n q (j q.1+1))) (ζ E (inrEqPow n q' (j q'.1+1))) =
      if q = q' then (j q.1+1)*κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [matEqMin7 h d.valE2 _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl
/-- 用和定义ar279 -/
private def ar279 (n:ℕ) (j:σ → ℕ) (β:σ):(σ × Bool) × Fin n → ℝ≥0 :=
  inrEqPow n (β, false) (j β)+inrEqPow n (β, true) 1+inrEqPow n (β, false) (j β+1)
/-- 改写求APF.RMA.box的值 -/
private theorem prodE2 (β:σ):(APF.RMA.box (d.addGerm β) ((d.prod5 β 0).up)) = ζ E (ar279 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [CardSubMemH.addGerm, isHomA, FMS.coneE, ar279, h.add E _ _ d.valE2, h.add E _ _ d.valE2,
    ← isHom12 d β (j β).le_succ, ← isHomEqAdd4 d β (Nat.zero_le _),
    ← isHom12 d β le_rfl, prodEqIsHom2]
/-- 由prodE2推得stepA -/
private theorem stepA (β:σ) (a:ℝ) :
    (sub185 d).MsSetCell ((ζ E (ar279 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, subMemL⟩ := subEqAdd5 d
  rw [← prodE2 d, show (d.prod5 β 0).up = _ from prodEqAdd d (β, false), ← subMemL]
  exact ((sub185 d).subMem9 (fun b G hG => d.stepA10 β b _ ((flat σ).measurable hG)) _
    0).2 a F hF
/-- 用和定义single43 -/
private def single43 (j:σ → ℕ) (β:σ):σ × Bool → ℝ :=
  Pi.single (β, false) ((2*j β+1)/(j β+1):ℝ)+Pi.single (β, true) (1/(j β+1):ℝ)
/-- 清分母，把求和化为和 -/
private theorem singleEqAdd8 (β:σ) (x:σ × Bool → ℝ) :
    ∑ q, single43 j β q*x q = x (β, false)+(j β*x (β, false)+x (β, true))/(j β+1) := by
  simp only [single43, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring
include d in
/-- 将cPair化为和 -/
private theorem matEqMin16 (β:σ) (q:σ × Bool) {i:ℕ} (hi:i ≤ n) :
    cPair (ζ E (inrEqPow n q i)) (ζ E (ar279 n j β)) =
      (if q = (β, false) then (min i (j β):ℕ)*κ else 0) +
        (if q = (β, true) then (min i 1:ℕ)*κ else 0) +
        if q = (β, false) then (min i (j β+1):ℕ)*κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [ar279, mat232 h d.valE2, mat232 h d.valE2, matEqMin7 h d.valE2 _ _ hi (d.lt β).le,
    matEqMin7 h d.valE2 _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), matEqMin7 h d.valE2 _ _ hi (d.lt β)]
include d in
/-- 清分母，将cPair化为积 -/
private theorem matEqSingle4 (β:σ) (q:σ × Bool) :
    cPair (ζ E (inrEqPow n q (j q.1+1))) (ζ E (ar279 n j β)) =
      single43 j β q*((j q.1+1)*κ) := by
  rw [matEqMin16 d β q (d.lt _), single43, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁:q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂:q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]
include d in
/-- 环化简，把幂化为积 -/
private theorem powEqAdd18 (β:σ):radius (ζ E (ar279 n j β))^2 = (4*j β+2)*κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← matEqPow]
  nth_rw 2 [ar279]
  rw [mat232 h d.valE2, mat232 h d.valE2]
  simp only [matE (ζ E (ar279 n j β))]
  rw [matEqMin16 d β _ (d.lt β).le, matEqMin16 d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    matEqMin16 d β _ (d.lt β)]
  simp
  ring
/-- 清分母，把求和化为差 -/
private theorem singleEqAdd6 (β:σ) :
    ∑ q, single43 j β q^2*((j q.1+1)*κ) =
      (4*j β+2)*κ-2*κ*(j β/(j β+1)) := by
  simp only [pow_two, mul_assoc, singleEqAdd8]
  simp [single43]
  field_simp
  ring
/-- 验证阶梯值满足d.C.MsSetCell -/
private theorem prodStep (β:σ) (c:ℝ) :
    d.C.MsSetCell ((APF.RMA.box (d.addGerm β) ((d.prod5 β 0).up)).step c) := fun F hF => by
  have h := stepA d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back:flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← prodE2 d] at h
/-- 用阶梯值控制交 -/
private theorem cellLeProd (β:σ) (c c':ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (fractionSr ζ j E (Pi.single β (p^j β)) (Pi.single β 1) 0).step c' ≤
      (APF.RMA.box (d.addGerm β) ((d.prod5 β 0).up)).step (c+c') := by
  rw [d.singleEqProd2, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.cellIff2.hCellEqProd, ← d.matE5]
  exact L2F.stepBd3 _ _ c c'
/-- 用指数控制秩 -/
private theorem lelengthzero (β:σ) (A:Set (srA σ)) (c s:ℝ) (hA:MeasurableSet A) (hs:0 ≤ s)
    (h: ∀ ω ∈ A, (ω β).1+(j β*(ω β).1+(ω β).2)/(j β+1)+s ≤ c) :
    rank (d.C.cell A ⊓ (APF.RMA.box (d.addGerm β) ((d.prod5 β 0).up)).step c) ≤
      Real.exp (-s^2/(4*κ))*d.C.ν.real A := by
  obtain ⟨f, hf, subMemL⟩ := subEqAdd5 d
  obtain ⟨μ, _, fst, measurableSetReal, law⟩ :=
    sumEqReal (sub185 d) hf subMemL (stepA d β) (spanGtAdd3 d _)
  have pos := d.ex.pos
  have back:flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have mvPolyEqEval:0 ≤ (j β:ℝ)/(j β+1) ∧ (j β:ℝ)/(j β+1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := realLeExp μ (v := fun q => (j q.1+1)*κ) (r := single43 j β)
    (N := (4*j β+2)*κ) (w := 2*κ) (fun q => by positivity)
    (by rw [singleEqAdd6]; nlinarith [mvPolyEqEval.1]) (by positivity)
    (by rw [singleEqAdd6]; nlinarith [mvPolyEqEval.2])
    (fun c b => by simpa only [matEqAdd36 d, matEqSingle4 d, powEqAdd18 d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' hs (a := c) fun x hx => by rw [singleEqAdd8]; exact h _ hx
  rw [measurableSetReal _ _ hA', fst, show (sub185 d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (sub185 d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, show 2*(2*κ) = 4*κ by ring] at tail
  rw [prodE2 d]
  exact tail
end ModelValuationSubringCondition
/-- 选取X实现toMatZeroLocus等式 -/
theorem prodStep2:PrNeZero81 := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.midMem with
    Ξ := fun β c => (APF.RMA.box (d.addGerm β) ((d.prod5 β 0).up)).step c
    comapBdL := prodStep d
    inf_le := cellLeProd d
    tail := fun β A c s hA hs h => lelengthzero d β A c s hA hs h }, rfl⟩
end Arithmetic.AbcPoly
end
end

/- P.M76083 -/
section
noncomputable section
namespace Arithmetic.AbcPoly
open APF.PPM.WittGeo (midCl)
open APF.PPM.WCP (ProjH inrE psIdl finsuppWt)
open APF.PPM.WCP.ProdEqOneDep (expEqIci add292 finsuppEqPow5)
section Degrees
variable {p:ℕ} {ι:Type} [Fintype ι] {dep:ι → ℕ}
/-- 证明dep31保持加法 -/
private theorem add1040 (ω:ι → ℝ) (t s:inrE dep → ℕ) :
    dep31 p ω (t+s) = dep31 p ω t+dep31 p ω s := by
  simp only [dep31, elimInrDep5, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]
/-- 推出dep31 p ω s=finsuppWt p ω s -/
private theorem finsuppWt6 (ω:ι → ℝ) (s:ProjH dep) :
    dep31 p ω s = finsuppWt p ω s := by
  rw [finsuppWt, expEqIci]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [elimInrDep5]
  ring
variable (p) in
/-- 定义FinsuppWt2 -/
private def FinsuppWt2 (a:ProjH dep) (t u:inrE dep → ℕ):Prop :=
  (∀ ω:ι → ℝ, dep31 p ω u = dep31 p ω t+finsuppWt p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β
/-- 整数运算得FinsuppWt2 p (a+b) t u -/
private theorem addFinsupp {a b:ProjH dep} {t e u:inrE dep → ℕ} (hb:FinsuppWt2 p b t e)
    (ha:FinsuppWt2 p a e u):FinsuppWt2 p (a+b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, add292]
    ring
  · have hsum: ∑ β, (a+b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega
/-- 化简得FinsuppWt2 p s t (t+s) -/
private theorem addApply (t:inrE dep → ℕ) (s:ProjH dep):FinsuppWt2 p s t (t+s) := by
  refine ⟨fun ω => by rw [add1040, finsuppWt6], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]
end Degrees
/-- 逐项，比较finsuppWt第3个输入 -/
private theorem finsuppWtId5 {p:ℕ} {ι:Type} {dep:ι → ℕ} {β:inrE dep} {s:ProjH dep}
    (hs:(∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ finsuppWt p 1 s = 1/(p:ℝ)^β.1.2)
    (ω:ι → ℝ):finsuppWt p ω s = finsuppWt p ω (Finsupp.single β 1) := by
  have key:finsuppWt p ω s = ω β.1.1*finsuppWt p 1 s := by
    rw [finsuppWt, finsuppWt, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, finsuppEqPow5]
  ring
namespace PrInrDep
variable {p:ℕ} [Fact p.Prime] {ι:Type} [DecidableEq ι] {dep:ι → ℕ} (Z:PrInrDep p dep)
/-- 要求R t u -/
private def MatAlg (R:(inrE dep → ℕ) → (inrE dep → ℕ) → Prop) (f:Z.N.toSMS.saEnd):Prop :=
  ∀ t u, Z.G.π u*f*Z.G.π t ≠ 0 → R t u
/-- 将有限和化为1 -/
private theorem suppEqOne2: ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total
/-- 逐项，将f展开为二重和 -/
private theorem tEqSupp2 (f:Z.N.toSMS.saEnd) :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u*f*Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u)*f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.suppEqOne2, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
/-- 逐项，将积展开为有限和 -/
private theorem mulEqSupp3 (f g:Z.N.toSMS.saEnd) (t u:inrE dep → ℕ) :
    Z.G.π u*(f*g)*Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u*f*Z.G.π e*(Z.G.π e*g*Z.G.π t) := by
  rw [show f*g = f*(∑ e ∈ Z.G.π.support, Z.G.π e)*g by rw [Z.suppEqOne2, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]
/-- 改写得Z.MatAlg R 0 -/
private theorem mulZeroZeroMul (R:(inrE dep → ℕ) → (inrE dep → ℕ) → Prop):Z.MatAlg R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim
/-- 分类得Z.MatAlg R (f+g) -/
private theorem toFunMapAdd12 {R:(inrE dep → ℕ) → (inrE dep → ℕ) → Prop} {f g:Z.N.toSMS.saEnd}
    (hf:Z.MatAlg R f) (hg:Z.MatAlg R g):Z.MatAlg R (f+g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases rEqZero:Z.G.π u*f*Z.G.π t = 0
  · rw [rEqZero, zero_add] at h
    exact hg t u h
  · exact hf t u rEqZero
/-- 求和保持Z.MatAlg -/
private theorem sumMem99 {R:(inrE dep → ℕ) → (inrE dep → ℕ) → Prop} {κ:Type} (s:Finset κ)
    (f:κ → Z.N.toSMS.saEnd) (h: ∀ k ∈ s, Z.MatAlg R (f k)):Z.MatAlg R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.MatAlg R) (fun _ _ => Z.toFunMapAdd12) (Z.mulZeroZeroMul R) h
/-- 改写得Z.MatAlg R (c•f) -/
private theorem mulSmulAssoc {R:(inrE dep → ℕ) → (inrE dep → ℕ) → Prop} {f:Z.N.toSMS.saEnd}
    (c:midCl p) (hf:Z.MatAlg R f):Z.MatAlg R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])
/-- 改写得Z.MatAlg R'' (f*g) -/
private theorem rAux {R R' R'':(inrE dep → ℕ) → (inrE dep → ℕ) → Prop}
    {f g:Z.N.toSMS.saEnd} (hf:Z.MatAlg R f) (hg:Z.MatAlg R' g)
    (h: ∀ t e u, R' t e → R e u → R'' t u):Z.MatAlg R'' (f*g) := fun t u hNeA => by
  rw [Z.mulEqSupp3] at hNeA
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeA
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))
/-- 分类得Z.MatAlg R f -/
private theorem mulSupp {R:(inrE dep → ℕ) → (inrE dep → ℕ) → Prop}
    {f:Z.N.toSMS.saEnd} (s:inrE dep → ℕ) (hf: ∀ t, f*Z.G.π t = Z.G.π (t+s)*f)
    (hR: ∀ t, R t (t+s)):Z.MatAlg R f := fun t u hNeA => by
  by_cases hu:u = t+s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.suppE u _ hu, zero_mul] at hNeA
    exact (hNeA rfl).elim
/-- 分次算子中有Z.MatAlg R' f -/
private theorem dep122 {R R':(inrE dep → ℕ) → (inrE dep → ℕ) → Prop} {f:Z.N.toSMS.saEnd}
    (hf:Z.MatAlg R f) (h: ∀ t u, R t u → R' t u):Z.MatAlg R' f :=
  fun t u hNeA => h t u (hf t u hNeA)
section dep168
variable [Fintype ι]
/-- 化简得Z.MatAlg (FinsuppWt2 p 0) 1 -/
private theorem mat225:Z.MatAlg (FinsuppWt2 p 0) 1 :=
  Z.mulSupp 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using addApply (p := p) t 0
/-- 用addApply推出Z.MatAlg -/
private theorem finsuppSingle47 (β:inrE dep) :
    Z.MatAlg (FinsuppWt2 p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.toFunMapAdd12 (Z.mulSupp (Pi.single β 1) (Z.atTopAlgebraMap β) fun t => ?_)
    (Z.sumMem99 _ _ fun s hs => Z.mulSupp s (Z.hMulEqAdd β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact addApply t _
  · have hl := Z.hSuppMem β s hs
    have hNeA:s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [finsuppWt, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 hNeA
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(addApply (p := p) t s).1, finsuppWtId5 hl]
    · have h1:1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega
/-- 用mat225推出Z.MatAlg -/
private theorem finsuppSingle48 (β:inrE dep) (k:ℕ) :
    Z.MatAlg (FinsuppWt2 p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β)^k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.mat225
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.rAux ih (Z.finsuppSingle47 β) fun _ _ _ hb ha => addFinsupp hb ha
/-- 用mat225推出Z.MatAlg -/
private theorem mvPMonomial6 (a:ProjH dep) :
    Z.MatAlg (FinsuppWt2 p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.mat225
  | add a b ha hb =>
    rw [← mul_one (1:midCl p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.rAux ha hb fun _ _ _ hb' ha' => addFinsupp hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.finsuppSingle48 β k
end dep168
/-- 对m归纳得IsNilpotent (Z.ϱ ψ) -/
private theorem isNilpotent19 [Finite ι] (ψ:psIdl (midCl p) dep)
    (hψ:MvPolynomial.constantCoeff ψ = 0):IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have ms45:Z.MatAlg (fun t u => ∑ β, t β+1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.sumMem99 _ _ fun a ha => ?_
    have ha0:a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1:1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.mulSmulAssoc _ (Z.dep122 (Z.mvPMonomial6 a) fun t u h => by have := h.2; omega)
  have hpowA: ∀ m:ℕ, Z.MatAlg (fun t u => ∑ β, t β+m ≤ ∑ β, u β) (Z.ϱ ψ^m) := fun m => by
    induction m with
    | zero =>
      exact Z.mulSupp 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.rAux ih ms45 fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top+1, ?_⟩
  rw [Z.tEqSupp2 (Z.ϱ ψ^(top+1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra hNeA
  have hle: ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := hpowA (top+1) t u hNeA
  omega
end PrInrDep
/-- 改写证Z.ϱ φ为单位 -/
theorem depMvP4:AddPderiv := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.mvPMonomial6 a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ:MvPolynomial.constantCoeff (φ-1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.isNilpotent19 (φ-1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h
end Arithmetic.AbcPoly
end
end

/- P.M76110 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS
open APF.PPM (sm6)
open APF.PPM.WittGeo (midCl SASupp evalEqZero3 fIff)
open APF.PPM.WCP (ProjH inrE psIdl finsuppWt smDep10 smDep9 valLtOne2)
section CMProps
variable {ι V:Type} {L:Type*} [Lattice L]
/-- 归纳时用求值控制f (.t v T θ) -/
private theorem evalBd20 (f:IhCases ι V → L) (w:V) (ws:List V) (T:Finset ι)
    (θ:ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (zMod41 w ws T θ).eval f := by
  intro v hvAux
  unfold zMod41 sm6.sm45
  induction ws with
  | nil =>
    rw [List.mem_singleton] at hvAux
    subst hvAux
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, sm6.eval]
    rcases List.mem_cons.1 hvAux with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right
/-- 归纳得(zMod41 w ws T θ).ForAllA q -/
private theorem forAll25 (q:IhCases ι V → Prop) (w:V) (ws:List V) (T:Finset ι)
    (θ:ℝ) (h: ∀ v, q (.t v T θ)):(zMod41 w ws T θ).ForAllA q := by
  unfold zMod41 sm6.sm45
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, sm6.ForAllA]
    exact ⟨h u, ih⟩
end CMProps
section Cells
variable {p:ℕ} {ι:Type} {dep:ι → ℕ}
/-- 反证时用G.midFldGt s'控制sub3 -/
private theorem sHzeroLe [Fact p.Prime] {N:FMS.{0} (midCl p)} {κ:Type} (G:SASupp N κ)
    (f:N.toSMS.saEnd) {s s':Set κ}
    (h: ∀ u t, t ∈ s → G.π u*f*G.π t ≠ 0 → u ∈ s') :
    (G.midFldGt s).sub3 f ≤ G.midFldGt s' := by
  classical
  refine G.sBd3 fun t ht => ?_
  have hzeroA:G.degMinpoly s'ᶜ*f*G.π t = 0 := by
    simp only [SASupp.degMinpoly, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra hNeA
      exact hu (h u t ht hNeA)
    · simp
  have hsplit:f*G.π t = G.degMinpoly s'*(f*G.π t) := by
    have h1:G.degMinpoly s'+G.degMinpoly s'ᶜ = 1 := by
      rw [← G.unionEqAdd disjoint_compl_right, Set.union_compl_self, G.univEqOne2]
    calc f*G.π t = (G.degMinpoly s'+G.degMinpoly s'ᶜ)*(f*G.π t) := by rw [h1, one_mul]
      _ = G.degMinpoly s'*(f*G.π t) := by rw [add_mul, ← mul_assoc      (G.degMinpoly s'ᶜ), hzeroA, add_zero]
  change (Sub.sub3 (G.degMinpoly {t}) ⊤).sub3 f ≤ Sub.sub3 (G.degMinpoly s') ⊤
  rw [← Sub.mul15, G.inlEqSingleEq, hsplit, Sub.mul15]
  exact Sub.monotoneLLe _ le_top
/-- 反证时用Z.G.midFldGt控制sub3 -/
private theorem hneSuppLe [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift:AddPderiv) (Z:PrInrDep p dep) (ω:ι → ℝ) (φ:psIdl (midCl p) dep)
    {s s':Set (inrE dep → ℕ)}
    (h: ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      dep31 p ω u = dep31 p ω t+finsuppWt p ω a → u ∈ s') :
    (Z.G.midFldGt s).sub3 (Z.ϱ φ) ≤ Z.G.midFldGt s' := by
  refine sHzeroLe Z.G _ fun u t ht hNeA => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u*Z.ϱ (MvPolynomial.monomial a 1)*Z.G.π t ≠ 0 := by
    by_contra hallAux
    simp only [not_exists, not_and, ne_eq, not_not] at hallAux
    apply hNeA
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm:MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1:midCl p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, hallAux a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)
/-- 将dep31展开为有限和 -/
private theorem depIdentity_76P148 [Fintype ι] [DecidableEq ι] (T:Finset ι)
    (t:inrE dep → ℕ) :
    dep31 p (valLtOne2 T) t = ∑ β ∈ evalEqZero3 dep T, elimInrDep5 p t β := by
  simp only [dep31, valLtOne2, evalEqZero3, Finset.sum_filter, ite_mul, one_mul, zero_mul]
/-- 展开得0≤elimInrDep5 p t β -/
private theorem valNonneg419 (t:inrE dep → ℕ) (β:inrE dep):0 ≤ elimInrDep5 p t β := by
  unfold elimInrDep5
  positivity
/-- 改写证dep31非负 -/
private theorem sumNonnegOneApplyLe [Fintype ι] (t:inrE dep → ℕ) :
    0 ≤ dep31 p (1:ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact valNonneg419 t β
end Cells
/-- 用bot_le推出PrimesSub2 -/
theorem hdistLog:DepTransfer := by
  intro scale shift len signE opTgt word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := distBd6 (Fintype.card (inrE dep)) n a e σ
  obtain ⟨hΔ, hArId2, heN, hMulEqMulNonneg_5, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b:ℝ := (Fintype.card (inrE dep):ℝ) with hb
  have hb1:(1:ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1:(1:ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.completionE
  have hσ1:1 ≤ σ := by nlinarith
  have hCardEqLeAddRight:σ ≤ p := (le_self_pow₀ hσ1 (by norm_num:(3:ℕ) ≠ 0)).trans S.prime
  have hNpos:0 < P.N := by linarith
  have hAdd324:(1+e)*P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1+e)*P.N) (x*P.N) z (w :: ws) T (mul_pos (by linarith) hNpos)
      hAdd324 hz
  have hT':T'.Nonempty := hT.mono hTT'
  have hSignE := signE p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (zMod41 w ws T (x+x'+e))
    (forAll25 _ w ws T _ fun _ => hT)
  have argument6 := opTgt p ι dep n a e σ S z T' x' hT'
  set Jm := (zMod41 w ws T (x+x'+e)).eval S.Z.cardE
  have hBaseChange3: ∀ v ∈ w :: ws, S.Z.cardE (.t v T (x+x'+e)) ≤ Jm :=
    evalBd20 S.Z.cardE w ws T _
  have hLiftEqLeSupRight:S.Z.L.lift (S.X.psIdl P) ≤ Jm := le_sup_right.trans (hBaseChange3 w List.mem_cons_self)
  set sz:Set (inrE dep → ℕ) :=
    {t | ∑ β ∈ evalEqZero3 dep T', (elimInrDep5 p t β-P.Δ+6) ≤ x'*P.N} with htLeRk
  have hzeroA:(S.Z.G.midFldGt sz).sub3 (S.Z.ϱ 0) ≤ Jm := by
    rw [map_zero, Sub.botE]
    exact bot_le
  have haddAux: ∀ f g, (S.Z.G.midFldGt sz).sub3 (S.Z.ϱ f) ≤ Jm →
      (S.Z.G.midFldGt sz).sub3 (S.Z.ϱ g) ≤ Jm → (S.Z.G.midFldGt sz).sub3 (S.Z.ϱ (f+g)) ≤ Jm :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.addBd11 _ _ _).trans (sup_le hf hg)
  have hsub:evalEqZero3 dep T ⊆ evalEqZero3 dep T' := fun β hβ => by
    simp only [evalEqZero3, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard:((evalEqZero3 dep T').card:ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have hlowAux: ∀ v ∈ w :: ws, ∀ φ ∈ smDep10 p dep (midCl p) (valLtOne2 T) (x*P.N),
      (S.Z.G.midFldGt sz).sub3 (S.Z.ϱ (S.E v*φ)) ≤ Jm := by
    intro v hvAux φ hφ
    rw [map_mul, Sub.mul15]
    refine (Sub.monotoneLLe _ (hneSuppLe shift S.Z.toPrInrDep (valLtOne2 T) φ
      (s' := {t | ∑ β ∈ evalEqZero3 dep T, (elimInrDep5 p t β-P.Δ+6) ≤ (x+x'+e)*P.N})
      ?_)).trans
      (le_sup_left.trans (hBaseChange3 v hvAux))
    intro c hc u t ht hut
    have hc':finsuppWt p (valLtOne2 T) c ≤ x*P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [depIdentity_76P148, depIdentity_76P148] at hut
    have hmono :
        ∑ β ∈ evalEqZero3 dep T, elimInrDep5 p t β ≤ ∑ β ∈ evalEqZero3 dep T', elimInrDep5 p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => valNonneg419 t β
    rw [htLeRk] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1:((evalEqZero3 dep T').card:ℝ)*P.Δ ≤ b*P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2:0 ≤ ((evalEqZero3 dep T).card:ℝ)*(P.Δ-6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hAddBd17: ∀ χ ∈ smDep9 p dep (midCl p) 1 ((1+e)*P.N),
      (S.Z.G.midFldGt sz).sub3 (S.Z.ϱ χ) ≤ Jm := by
    intro χ hχ
    refine (hneSuppLe shift S.Z.toPrInrDep 1 χ ?_).trans
      (hSignE.2.2.1.trans hLiftEqLeSupRight)
    intro c hc u t _ hut
    have hc':(1+e)*P.N ≤ finsuppWt p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := sumNonnegOneApplyLe (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have hzmAux:S.Z.cardE (.t z T' x') ≤ Jm := by
    refine sup_le ?_ hLiftEqLeSupRight
    obtain ⟨y, hy, χ, hχ, hScale_3⟩ := Submodule.mem_sup.1 hE
    rw [← hScale_3]
    refine haddAux y χ ?_ (hAddBd17 χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.midFldGt sz).sub3 (S.Z.ϱ f) ≤ Jm) hy
      (fun v f hf => ?_) hzeroA haddAux
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.midFldGt sz).sub3 (S.Z.ϱ f) ≤ Jm) hf
      (fun hvAux g hg => ?_) hzeroA haddAux
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact hlowAux v hvAux φ hφ
  set laurentSeries := szZMod S.X.toMatZeroLocus P (.t z T' x')
  set J := (zMod41 w ws T (x+x'+e)).eval (szZMod S.X.toMatZeroLocus P)
  have hLaurentSeriesEqSupLe:laurentSeries ≤ S.X.M P := sup_le inf_le_left hSignE.2.1
  have hSmEqLeSupRight:S.X.smMat5 P ≤ laurentSeries := hSignE.1.trans le_sup_right
  have hlen := ((len p (inrE dep) (fIff dep) S.Ω S.Z.N (σ^2) (1/(4*σ)) 3 S.X.toMatZeroLocus P S.Z.G
    (elimInrDep5 p) S.Z.L laurentSeries J hLaurentSeriesEqSupLe).1 hSmEqLeSupRight (hSignE.1.trans hW.1.1) hW.1.2).1
  have hrel:RLat.rel (S.Z.L.lift laurentSeries) (S.Z.L.lift J) ≤
      RLat.rel (S.Z.L.lift laurentSeries) (S.Z.cardE (.t z T' x')) :=
    sub_le_sub_left (RLat.strict.monotone (inf_le_inf_left _ (hzmAux.trans hW.2.1))) _
  have hSpaceMvP:0 < σ := by linarith
  have hsum:(18/5*b+3/4)/σ+1/(4*σ) = (18/5*b+1)/σ := by
    field_simp
    ring
  calc RLat.rel laurentSeries J ≤ RLat.rel (S.Z.L.lift laurentSeries) (S.Z.L.lift J)+1/(4*σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18/5*b+3/4)/σ+1/(4*σ) := by linarith [argument6.2]
    _ = (18/5*b+1)/σ := hsum
    _ ≤ 5*b/σ := div_le_div_of_nonneg_right (by linarith) hSpaceMvP.le
end Arithmetic.AbcPoly
end
end

/- P.M84465 -/
section
namespace Arithmetic.AbcPoly
open APF.PPM.WCP (inrE)
/-- 由v和s构造elimInrDep10 -/
private def elimInrDep10 {ι:Type} (dep:ι → ℕ):inrE dep ≃ Σ l, Fin (dep l) where
  toFun v := ⟨v.1.1, v.1.2, v.2⟩
  invFun s := ⟨(s.1, s.2), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- 将Fintype.card展开为求和 -/
private theorem cardEqDep {ι:Type} [Fintype ι] (dep:ι → ℕ) :
    Fintype.card (inrE dep) = ∑ l, dep l := by
  rw [Fintype.card_congr (elimInrDep10 dep), Fintype.card_sigma]
  simp
/-- 把求和化为二重和 -/
private theorem elimInrEqRange {ι:Type} [Fintype ι] (dep:ι → ℕ) (g:ℕ → ℝ) :
    ∑ β:inrE dep, g β.1.2 = ∑ l, ∑ j ∈ Finset.range (dep l), g j := by
  refine (Fintype.sum_equiv (elimInrDep10 dep) _ (fun s => g s.2.1) fun _ => rfl).trans ?_
  rw [Fintype.sum_sigma]
  simp [Fin.sum_univ_eq_sum_range (fun j => g j)]
/-- 用Nat.log 2 n+2控制harmonic -/
private theorem harmonicLeLog (n:ℕ):(harmonic n:ℝ) ≤ Nat.log 2 n+2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2:((n:ℕ):ℝ) < (2:ℝ)^(Nat.log 2 n+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
  have h3:Real.log n < ((Nat.log 2 n+1:ℕ):ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by exact_mod_cast hn) h2
  have h4 := Real.log_two_lt_d9
  have h5 := harmonic_le_one_add_log n
  push_cast at h3
  have hk:(0:ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith
/-- 用2^m控制指数 -/
private theorem expLePow31 (m:ℕ):Real.exp ((m:ℝ)/2) ≤ 2^m := by
  have h:Real.exp (1/2) ≤ 2 := by
    have := Real.log_two_gt_d9
    calc Real.exp (1/2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  calc Real.exp ((m:ℝ)/2) = Real.exp (1/2)^m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 2^m := pow_le_pow_left₀ (Real.exp_pos _).le h m
/-- 用Real.exp m控制(2:ℝ)的幂 -/
private theorem powLeExp4 (m:ℕ):(2:ℝ)^m ≤ Real.exp m := by
  have h:(2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  calc (2:ℝ)^m ≤ Real.exp 1^m := pow_le_pow_left₀ two_pos.le h m
    _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]
/-- 用指数控制乘6的积 -/
private theorem mulLeExp12 (m b:ℕ) (hb:b ≤ m) :
    6*(b:ℝ) ≤ Real.exp (((sqrtLog m:ℕ)-1:ℝ)^2/4) := by
  set s := Nat.sqrt (Nat.log 2 (6*m)+1)
  have hs:Nat.log 2 (6*m)+1 < (s+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self s)
  have h6Aux:6*m < 2^(Nat.log 2 (6*m)+1) := Nat.lt_pow_succ_log_self one_lt_two _
  have hpowA:6*b ≤ 2^((s+1)^2) :=
    (Nat.mul_le_mul_left 6 hb).trans (h6Aux.le.trans (Nat.pow_le_pow_right two_pos hs.le))
  have heq:(((sqrtLog m:ℕ)-1:ℝ)^2/4) = (((s+1)^2:ℕ):ℝ) := by
    simp only [sqrtLog]
    push_cast
    ring
  rw [heq]
  calc 6*(b:ℝ) ≤ ((2^((s+1)^2):ℕ):ℝ) := by exact_mod_cast hpowA
    _ ≤ _ := by
      have h := powLeExp4 ((s+1)^2)
      push_cast at h ⊢
      exact h
/-- 由hBEqDep推得depLog -/
theorem depLog:DepCard4 := by
  intro ι _ dep n c E a b F hNeA hDepPos_3 hc hE ha hb hF
  obtain ⟨l₀⟩ := hNeA
  set A := sqrtLog (c*n)
  set B := Fintype.card (inrE dep) with hBdefA
  set L := Nat.log 2 n
  have hn:1 ≤ n := lt_of_lt_of_le (hDepPos_3 l₀).1 (hDepPos_3 l₀).2
  have hc₁:1 ≤ c := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨l₀⟩) hc
  have hBEqDep:B = ∑ l, dep l := cardEqDep dep
  have hcnAux:1 ≤ c*n := Nat.mul_le_mul hc₁ hn
  have hB:B ≤ c*n := by
    rw [hBEqDep]
    calc ∑ l, dep l ≤ ∑ _l:ι, n := Finset.sum_le_sum fun l _ => (hDepPos_3 l).2
      _ = Fintype.card ι*n := by simp
      _ ≤ c*n := Nat.mul_le_mul_right _ hc
  have hB₁:1 ≤ B := by
    rw [hBEqDep]
    exact lt_of_lt_of_le (hDepPos_3 l₀).1
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₀))
  have hA:3 ≤ A := Nat.le_add_left 3 _
  subst ha hb hF
  refine ⟨by exact_mod_cast hA, mulLeExp12 _ _ hB, ?_, ?_⟩
  · set X := c*(L+2)*n^2*A^2
    set Q := 128*n^3*A^2*(c*n)^4*E^4
    have hAevalEqDerivation:logLog c n E = 4*2^X*Q^(c*n) := rfl
    have hQ:0 < Q := by
      simp only [Q]
      apply Nat.pos_of_ne_zero
      simp
      omega
    have hQ':(0:ℝ) < Q := by exact_mod_cast hQ
    have hToRealEqENNReal_2:(0:ℝ) < B := by exact_mod_cast hB₁
    have hToRealEqENNReal:(0:ℝ) < A := by exact_mod_cast (by omega:0 < A)
    have hnpos:(0:ℝ) < n := by exact_mod_cast hn
    have hEpos:(0:ℝ) < E := by exact_mod_cast (by omega:0 < E)
    have hB0 := hToRealEqENNReal_2.ne'
    have hA0Aux := hToRealEqENNReal.ne'
    have hn0Aux := hnpos.ne'
    have hE0 := hEpos.ne'
    set K:ℝ := ((1/(E:ℝ)/(2*(B:ℝ)))^2/((n:ℝ)*(A:ℝ)))^2 with hLog4
    have hK: ∀ j:ℕ, j+1 ≤ n → 1/(Q:ℝ) ≤ K/(8*((j:ℝ)+1)) := by
      intro j hj
      have hj':(j:ℝ)+1 ≤ n := by exact_mod_cast hj
      have integer17:(B:ℝ) ≤ c*n := by exact_mod_cast hB
      have hD:K/(8*((j:ℝ)+1)) =
          1/(128*(B:ℝ)^4*(E:ℝ)^4*(n:ℝ)^2*(A:ℝ)^2*((j:ℝ)+1)) := by
        rw [hLog4]
        field_simp
        ring
      rw [hD]
      apply one_div_le_one_div_of_le
      · have:(0:ℝ) < (j:ℝ)+1 := by positivity
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hToRealEqENNReal_2 4))
          (pow_pos hEpos 4)) (pow_pos hnpos 2)) (pow_pos hToRealEqENNReal 2)) this
      calc (128:ℝ)*(B:ℝ)^4*(E:ℝ)^4*(n:ℝ)^2*(A:ℝ)^2*((j:ℝ)+1)
          ≤ 128*((c:ℝ)*n)^4*(E:ℝ)^4*(n:ℝ)^2*(A:ℝ)^2*n := by gcongr
        _ = (Q:ℝ) := by simp only [Q]; push_cast; ring
    have hprodA:(1/(Q:ℝ))^(c*n) ≤ ∏ β:inrE dep, K/(8*((β.1.2:ℝ)+1)) := by
      calc (1/(Q:ℝ))^(c*n) ≤ (1/(Q:ℝ))^B :=
            pow_le_pow_of_le_one (by positivity) ((div_le_one hQ').mpr (by exact_mod_cast hQ)) hB
        _ = ∏ _β:inrE dep, 1/(Q:ℝ) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun β _ =>
            hK β.1.2 (by have := β.2; have := (hDepPos_3 β.1.1).2; omega)
    have hH: ∑ β:inrE dep, 1/((β.1.2:ℝ)+1) ≤ c*(L+2) := by
      refine (elimInrEqRange dep fun j:ℕ => 1/((j:ℝ)+1)).trans_le ?_
      calc ∑ l, ∑ j ∈ Finset.range (dep l), 1/((j:ℝ)+1) ≤ ∑ _l:ι, ((L:ℝ)+2) := by
            refine Finset.sum_le_sum fun l _ => ?_
            have h1: ∑ j ∈ Finset.range (dep l), 1/((j:ℝ)+1) = harmonic (dep l) := by
              simp [harmonic]
            rw [h1]
            refine (harmonicLeLog _).trans ?_
            have h2:Nat.log 2 (dep l) ≤ L := Nat.log_mono_right (hDepPos_3 l).2
            have h3:(Nat.log 2 (dep l):ℝ) ≤ L := by exact_mod_cast h2
            linarith
        _ = Fintype.card ι*((L:ℝ)+2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ c*(L+2) := by
            have:(Fintype.card ι:ℝ) ≤ c := by exact_mod_cast hc
            gcongr
    have hsum: ∑ β:inrE dep, -((n:ℝ)*A)^2/(2*(β.1.2+1)) =
        -(((n:ℝ)*A)^2/2) * ∑ β:inrE dep, 1/((β.1.2:ℝ)+1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← div_div]
      ring
    have hexpAux:((2:ℝ)^X)⁻¹ ≤
        Real.exp (∑ β:inrE dep, -((n:ℝ)*A)^2/(2*(β.1.2+1))) := by
      rw [hsum]
      have hX:(X:ℝ) = c*(L+2)*n^2*A^2 := by simp only [X]; push_cast; ring
      calc ((2:ℝ)^X)⁻¹ ≤ (Real.exp ((X:ℝ)/2))⁻¹ := by
            gcongr
            exact expLePow31 X
        _ = Real.exp (-((X:ℝ)/2)) := (Real.exp_neg _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [hX]
          have hnA:0 ≤ ((n:ℝ)*A)^2/2 := by positivity
          nlinarith [hH]
    have hcmAux:elimInrDep9 dep n A (1/E) =
        Real.exp (∑ β:inrE dep, -((n:ℝ)*A)^2/(2*(β.1.2+1))) *
          (∏ β:inrE dep, K/(8*((β.1.2:ℝ)+1)))/2 := by
      unfold elimInrDep9
      rw [← hBdefA, ← hLog4, Real.exp_sum, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun β _ => ?_
      ring
    rw [hcmAux, hAevalEqDerivation]
    push_cast
    calc (2:ℝ)
        = 4*2^X*(Q:ℝ)^(c*n)*(((2:ℝ)^X)⁻¹*(1/(Q:ℝ))^(c*n)/2) := by
          rw [one_div_pow]
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  · have h1:B^3 ≤ (c*n)^4 :=
      (Nat.pow_le_pow_left hB 3).trans (Nat.pow_le_pow_right hcnAux (by norm_num))
    have h2:n ≤ n^3 := Nat.le_self_pow (by norm_num) n
    have h3:A ≤ A^2 := Nat.le_self_pow (by norm_num) A
    have h4:E^2 ≤ E^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h5:128*n^3*A^2*(c*n)^4*E^4 ≤
        (128*n^3*A^2*(c*n)^4*E^4)^(c*n) := Nat.le_self_pow (by omega) _
    have h6Aux:1 ≤ 2^(c*(L+2)*n^2*A^2) := Nat.one_le_two_pow
    have key:320*B^3*n*A*E^2 ≤ logLog c n E := by
      calc 320*B^3*n*A*E^2 ≤ 4*(128*n^3*A^2*(c*n)^4*E^4) := by
            calc 320*B^3*n*A*E^2 ≤ 512*(c*n)^4*n^3*A^2*E^4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul (by norm_num) h1) h2) h3) h4
              _ = _ := by ring
        _ ≤ 4*2^(c*(L+2)*n^2*A^2) *
              (128*n^3*A^2*(c*n)^4*E^4)^(c*n) := by
            exact (Nat.mul_le_mul_left 4 (h5.trans (Nat.le_mul_of_pos_left _ h6Aux))).trans_eq
              (mul_assoc _ _ _).symm
    exact_mod_cast key
end Arithmetic.AbcPoly
end

/- P.M16142 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS
open APF.PPM.WittGeo (midCl srA MatZeroLocus BindD degNeEval eval3 exCastSubmat morGt fIff evalEqZero3)
open APF.PPM.WittGeo.ProbabilityMono (ArHeights2 msSetBd2 sum175
  single52 singleEqMorGt cellEqFIff evalIdEqSum)
section Sets
variable {B:Type}
/-- 用外延性，将P.sr28化为交 -/
private theorem sr33 (P:BindD):P.sr28 \ P.srCl = P.sr28 ∩
    ((⋃ β:B, {ω:srA B | P.A+P.Δ ≤ morGt ω β}) ∪ ⋃ β:B, {ω:srA B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [BindD.sr28, BindD.srCl, BindD.sr49, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨hvAux, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (hvAux β).2) hβ
    · exact (not_le.2 (hx β).2) hβ
/-- P.srCl包含于P.sr28 -/
private theorem srInc2 (P:BindD):(P.srCl:Set (srA B)) ⊆ P.sr28 :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets
section mEA
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ}
  {Ω:FMS.{0} (midCl p)} {κ:ℝ}
/-- 化简证使rank (g S)与rank S相等 -/
private theorem exSub10 (X:MatZeroLocus p Ω j κ) (P:BindD) (z:B → ℤ) :
    ∃ g:Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.smMat5 P) = X.smMat5 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level: ∀ s t c, s ≤ t → ArHeights2 X.C g {ω | c ≤ degNeEval s t ω} := fun s t c h =>
    ⟨msSetBd2 s t c, by rw [← X.one7, hg, X.fix z s t c h]⟩
  have v: ∀ β c, ArHeights2 X.C g {ω | c ≤ morGt ω β} := fun β c => by
    simpa only [singleEqMorGt] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x: ∀ β c, ArHeights2 X.C g {ω:srA B | c ≤ (ω β).2} := fun β c => by
    simpa only [single52] using level 0 (Pi.single β 1) c zero_le
  have M:ArHeights2 X.C g P.sr28 := by
    have:P.sr28 = ⋂ β:B, ({ω:srA B | P.A ≤ morGt ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [BindD.sr28]
    rw [this]
    exact .memInter fun β => (v β P.A).eval24 (x β 0)
  have K:ArHeights2 X.C g (P.sr28 \ P.srCl) := by
    rw [sr33]
    exact M.eval24 ((ArHeights2.indicatorA2 fun β => v β _).mvPNeEval2 (ArHeights2.indicatorA2 fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩
/-- 环化简，把差化为real -/
private theorem cellEqReal (X:MatZeroLocus p Ω j κ) (P:BindD) {E:Set (srA B)}
    (hE:MeasurableSet E) :
    rank (X.C.cell E ⊓ X.M P)-rank (X.C.cell E ⊓ X.smMat5 P) = (exCastSubmat j κ).real (E ∩ P.srCl) := by
  have hM := P.msSetSr (B := B)
  have hK := hM.diff (P.msSetSr2 (B := B))
  rw [MatZeroLocus.M, MatZeroLocus.smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hE hK,
    cellEqFIff X (hE.inter hM), cellEqFIff X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (srInc2 P))
      (hE.inter P.msSetSr2)]
  ring
/-- 把差化为real -/
private theorem subEqReal2 (X:MatZeroLocus p Ω j κ) (P:BindD) (z:B → ℤ) (s t:B → ℝ≥0) (c:ℝ) :
    rank (X.Y z s t c ⊓ X.M P)-rank (X.Y z s t c ⊓ X.smMat5 P) =
      (exCastSubmat j κ).real ({ω | c ≤ degNeEval s t ω} ∩ P.srCl) := by
  obtain ⟨g, len, hg, hM, hK⟩ := exSub10 X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.one7]
  exact cellEqReal X P (msSetBd2 s t c)
end mEA
/-- 改写证f.1为单射 -/
private theorem inj109 {p:ℕ} [Fact p.Prime] {M:FMS.{0} (midCl p)}
    {f:M.toSMS.saEnd} (h:IsUnit f):Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹:M.toSMS.saEnd).1) fun x => ?_
  calc (↑u⁻¹:M.toSMS.saEnd).1 ((u:M.toSMS.saEnd).1 x)
      = ((↑u⁻¹ * ↑u:M.toSMS.saEnd)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl
/-- 构造CardLift所需见证 -/
theorem shiftLen:Lift23 := by
  intro _ shift len cardBd2 signE p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (PPM.WCP.inrE dep)
  set P := distBd6 b n a e σ
  obtain ⟨eReal_11, fix3, -⟩ := signE p ι dep n a e σ S
  have hKM:S.X.smMat5 P ≤ S.X.M P := eReal_11.trans fix3
  have hσ:0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb':(0:ℝ) < b := by exact_mod_cast hb1
    have hn':(0:ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj:Function.Injective f.1 :=
    inj109 ((shift p ι dep S.Z.toPrInrDep).2 _ (hd.aevalIffSumAlgEquiv z))
  set U := evalEqZero3 dep T
  have hUne:U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c:ℝ := U.card*P.A-θ*P.N with hc
  set H:Set (PPM.WCP.inrE dep → ℕ) :=
    {t | ∑ β ∈ U, (elimInrDep5 p t β-P.Δ+6) ≤ θ*P.N}
  set Y := S.X.Y (fun β => z β.1.1) (eval3 U) 0 c
  have hQ:(S.Z.G.midFldGt H).sub3 f ≤ S.Z.L.lift Y := by
    refine (Sub.galConnectionSub f).l_le (S.Z.G.coordLeZero fun t ht => (Sub.galConnectionSub f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split: ∑ β ∈ U, (P.A+P.Δ-6-elimInrDep5 p t β) +
        ∑ β ∈ U, (elimInrDep5 p t β-P.Δ+6) = U.card*P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht': ∑ β ∈ U, (elimInrDep5 p t β-P.Δ+6) ≤ θ*P.N := ht
    linarith
  have log161:S.Z.L.lift Y ≤ S.Z.L.lift (szZMod S.X.toMatZeroLocus P (.t z T θ)) := by
    rw [← S.Z.L.hLiftE Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le eReal_11)
  simp only [FIffDep.cardE, szZMod]
  refine ⟨sup_le (hQ.trans log161) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (fIff dep) S.Ω S.Z.N (σ^2) (1/(4*σ)) 3 S.X.toMatZeroLocus P S.Z.G (elimInrDep5 p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.smMat5 P) (S.X.psIdl P) (sup_le inf_le_right hKM)).1 le_sup_right eReal_11 fix3).2
  have join:Y ⊓ S.X.M P ⊔ S.X.smMat5 P ⊔ S.X.psIdl P = S.X.M P ⊓ Y ⊔ S.X.psIdl P := by
    rw [sup_assoc, sup_eq_right.2 eReal_11, inf_comm]
  rw [join, S.Z.L.hLiftE] at two
  have hME_2 := (S.Z.L.length Y).2
  have hEval5 := subEqReal2 S.X.toMatZeroLocus P (fun β => z β.1.1) (eval3 U) 0 c
  set E' := {ω:srA (PPM.WCP.inrE dep) | c+9*U.card ≤ degNeEval (eval3 U) 0 ω}
  have mE':MeasurableSet E' := msSetBd2 _ _ _
  have hCell6 := (S.Z.L.length (S.X.C.cell E')).1
  have hMEId := cellEqReal S.X.toMatZeroLocus P mE'
  have sumsA: ∀ ω:srA (PPM.WCP.inrE dep), degNeEval (eval3 U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [sum175, evalIdEqSum]
  have hsub:S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.midFldGt H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.sSubLe fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, eval80⟩ := ht
    have hlinAux:c+9*U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← sumsA]; exact hω
    have powNeZero: ∀ β ∈ U, elimInrDep5 p t β-P.Δ+6 ≤ P.A+9-(ω β).1 := fun β _ => by
      have := (abs_le.1 (eval80 β)).1
      simp only [BindD.y] at this
      linarith
    have total := Finset.sum_le_sum powNeZero
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (elimInrDep5 p t β-P.Δ+6) ≤ θ*P.N
    linarith
  have hME:rank ((S.Z.G.midFldGt H).sub3 f) = rank (S.Z.G.midFldGt H) :=
    ComplUnion.addZero2 inj _
  have diteEqLeftOfEqTrue := powSucc hsub
  have cplx14 := cardBd2 _ (fIff dep) σ c (9*U.card) U hσ (by positivity) hUne
  have cover:{ω | c ≤ degNeEval (eval3 U) 0 ω} ∩ P.srCl ⊆ (E' ∩ P.srCl) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c+9*U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep:c+9*U.card ≤ degNeEval (eval3 U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have hSc4:c ≤ degNeEval (eval3 U) 0 ω := hω
      rw [sumsA] at hSc4 deep
      exact .inr ⟨hSc4, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := exCastSubmat (fIff dep) (σ^2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have triA := RLat.relBd2 (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.psIdl P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.psIdl P)) ((S.Z.G.midFldGt H).sub3 f ⊔ S.Z.L.lift (S.X.psIdl P))
  have sup := RLat.relLeReal (S.Z.L.lift Y) ((S.Z.G.midFldGt H).sub3 f) (S.Z.L.lift (S.X.psIdl P))
  have hRel6:RLat.rel (S.Z.L.lift Y) ((S.Z.G.midFldGt H).sub3 f) =
      rank (S.Z.L.lift Y)-rank ((S.Z.G.midFldGt H).sub3 f) := by
    rw [RLat.rel, inf_eq_right.2 hQ]
    rfl
  have card:(U.card:ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound:2/5*(9*U.card)/σ+3*(1/(4*σ)) ≤ (18/5*b+3/4)/σ := by
    rw [show 2/5*(9*(U.card:ℝ))/σ+3*(1/(4*σ)) = (18/5*U.card+3/4)/σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith
end Arithmetic.AbcPoly
end
end

/- P.M43350 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS
open APF.PPM.WittGeo (midCl BindD MatZeroLocus fIff exCastSubmat)
open APF.PPM.WCP (inrE)
section Chain
variable {K:Type} [Field K] {M:FMS.{0} K} {κ:Type} [DecidableEq κ]
/-- 化简证映射保持rank -/
private theorem subLeProd (V:Finset κ → M.Sub Unit) (f:κ → M.toSMS.saEnd) (c:ℝ)
    (short: ∀ I β, β ∉ I → rank (V I ⊓ Sub.sub18 (f β) ⊥) ≤ c)
    (atTopAlgebraMap: ∀ I β, β ∉ I → (V I).sub3 (f β) ≤ V (insert β I)) :
    ∀ l:List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      rank (V I ⊓ Sub.sub18 (l.map f).prod ⊥) ≤ l.length*c ∧
        (V I).sub3 (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot:Sub.sub18 (1:M.toSMS.saEnd) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.aId4 _).ge.trans ((Sub.galConnectionSub _).l_u_le _))
    simp [bot, FMS.rank_bot, Sub.aId4]
  | β :: l, hl, I, hI => by
    obtain ⟨hFalse2, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      subLeProd V f c short atTopAlgebraMap l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ:β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, hFalse2⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [sub6 (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((powSucc (le_inf ?_ ?_)).trans (short _ β hβ))
        ((powSucc (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.monotoneLLe _ inf_le_left).trans ih₂
      · refine (Sub.galConnectionSub _).le_u ?_
        rw [← Sub.mul15]
        exact (Sub.galConnectionSub _).l_le inf_le_right
    · rw [Sub.mul15, List.toFinset_cons, Finset.union_insert]
      exact (Sub.monotoneLLe _ ih₂).trans (atTopAlgebraMap _ β hβ)
end Chain
section Shift
variable {p:ℕ} [Fact p.Prime] {ι:Type} [DecidableEq ι] {dep:ι → ℕ}
/-- 核对Z.ν β^k*Z.G.π t与积相等 -/
private theorem powEqSingle3 (Z:PrInrDep p dep) (β:inrE dep) (k:ℕ) (t:inrE dep → ℕ) :
    Z.ν β^k*Z.G.π t = Z.G.π (t+k • Pi.single β 1)*Z.ν β^k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.atTopAlgebraMap, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      (add_comm) (Pi.single β 1)]
/-- 清分母时用Z.G.midFldGt控制sub3 -/
private theorem icoLeInsert (Z:PrInrDep p dep) (h:ℕ) (lo hi:ℝ)
    (I:Finset (inrE dep)) (β:inrE dep) (hβ:β ∉ I) :
    (Z.G.midFldGt {t | ∀ β', elimInrDep5 p t β'-(if β' ∈ I then (h:ℝ) else 0) ∈ Set.Ico lo hi}).sub3
        (Z.ν β^(p^β.1.2*h)) ≤
      Z.G.midFldGt {t | ∀ β',
        elimInrDep5 p t β'-(if β' ∈ insert β I then (h:ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.sBdSubIdLe (φ := fun t => t+(p^β.1.2*h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.sSubLe ?_)
  · rw [powEqSingle3, mul_assoc, powEqSingle3, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩-β'
    have hp:((p:ℝ)^β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | hNeA
    · have e:elimInrDep5 p (t+(p^β'.1.2*h) • Pi.single β' 1) β' = elimInrDep5 p t β'+h := by
        simp only [elimInrDep5, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀:elimInrDep5 p t β'-(if β' ∈ I then (h:ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change elimInrDep5 p (t+(p^β'.1.2*h) • Pi.single β' 1) β'-_ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e:elimInrDep5 p (t+(p^β.1.2*h) • Pi.single β 1) β' = elimInrDep5 p t β' := by
        simp [elimInrDep5, Pi.single_eq_of_ne hNeA]
      change elimInrDep5 p (t+(p^β.1.2*h) • Pi.single β 1) β'-_ ∈ _
      simp only [e, Finset.mem_insert, hNeA, false_or]
      exact ht β'
end Shift
/-- 用div_nonneg推出DepBox -/
theorem boxBlock:Lift5 := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := distBd6 (Fintype.card (inrE dep)) n a e σ
  obtain ⟨v, hvAux, hdesc2, hSuppEq2, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀:0 ≤ v := by
    refine le_trans ?_ hvAux
    have:0 ≤ elimInrDep9 dep n a e := by
      unfold elimInrDep9
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.srCl ∩ {ω | ∀ β, P.Δ+6 ≤ P.y ω β ∧ P.y ω β < 2*P.Δ}
  have hE:MeasurableSet E := by
    have := P.msSr (B := inrE dep)
    refine P.msSetSr2.inter ?_
    measurability
  have hFIffEqBy:(exCastSubmat (fIff dep) (σ^2)).real E ≤ rank (S.Z.L.lift (S.X.C.cell E)) := by
    have matMass:E ∩ P.sr28 = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have hAlgClosId3:E ∩ (P.sr28 \ P.srCl) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell:rank (S.X.C.cell E) = (exCastSubmat (fIff dep) (σ^2)).real E := by
      rw [← S.X.law]
      exact S.X.C.hCellEqReal E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [MatZeroLocus.M, MatZeroLocus.smMat5, ← S.X.C.hCellE _ _ hE P.msSetSr,
      ← S.X.C.hCellE _ _ hE (P.msSetSr.diff P.msSetSr2), matMass, hAlgClosId3,
      S.X.C.cellEqBot, FMS.rank_bot, sub_zero, cell] at len
    linarith
  have hPowBd12:v ≤ rank (S.Z.box (P.Δ+3) (2*P.Δ+3)) := by
    refine hdesc2.trans (hFIffEqBy.trans (powSucc ((S.Z.L.lift_le _ hE).trans (S.Z.G.sSubLe ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩-β
    have opTgt := abs_le.1 (hd β)
    have hDep_3 := hω β
    constructor <;> linarith
  let V:Finset (inrE dep) → S.Z.N.Sub Unit := fun I => S.Z.G.midFldGt {t | ∀ β',
    elimInrDep5 p t β'-(if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ+3) (2*P.Δ+3)}
  let c := Real.exp (-(a-1)^2/4)*(3*v) +
    (exCastSubmat (fIff dep) (σ^2)).real {ω | ∃ β', P.R ≤ (ω β').2}+1/(2*σ)
  have short: ∀ I β, β ∉ I →
      rank (V I ⊓ Sub.sub18 (S.Z.ν β^(p^β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hSuppEq2 I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (subLeProd V (fun β => S.Z.ν β^(p^β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => icoLeInsert S.Z.toPrInrDep _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have powBd418:rank (S.Z.box (P.Δ+3) (2*P.Δ+3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (inrE dep)*c := by
    have boxLePow:S.Z.box (P.Δ+3) (2*P.Δ+3) ≤ V ∅ := by
      refine S.Z.G.sSubLe fun t ht _ β' => ?_
      simpa using ht β'
    refine (powSucc (inf_le_inf_right _ boxLePow)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx:Real.exp (-(a-1)^2/4)*(6*Fintype.card (inrE dep)) ≤ 1 := by
    calc Real.exp (-(a-1)^2/4)*(6*Fintype.card (inrE dep))
        ≤ Real.exp (-(a-1)^2/4)*Real.exp ((a-1)^2/4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb:(0:ℝ) ≤ Fintype.card (inrE dep) := Nat.cast_nonneg _
  have h₁:(Fintype.card (inrE dep):ℝ)*(Real.exp (-(a-1)^2/4)*(3*v)) ≤ v/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂:(Fintype.card (inrE dep):ℝ) *
      (exCastSubmat (fIff dep) (σ^2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (inrE dep)*(1/σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃:(Fintype.card (inrE dep):ℝ)*c ≤
      v/2+3/2*(Fintype.card (inrE dep):ℝ)/σ := by
    have e₁:(Fintype.card (inrE dep):ℝ)*(1/σ) = Fintype.card (inrE dep)/σ := by ring
    have e₂:(Fintype.card (inrE dep):ℝ)*(1/(2*σ)) = Fintype.card (inrE dep)/σ/2 := by
      ring
    have e₃:3/2*(Fintype.card (inrE dep):ℝ)/σ =
        3/2*(Fintype.card (inrE dep)/σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith
end Arithmetic.AbcPoly
end
end

/- P.M83101 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF
open APF.PPM.WittGeo (MatZeroLocus srA BindD degNeEval morGt ms4)
open APF.PPM.WCP (inrE)
section mEA
variable {B:Type} (P:BindD)
/-- 线性组合证(ω β).2的上下界 -/
private theorem subBd77 {ω:srA B} (h:ω ∈ P.srCl) (β:B) :
    P.y ω β-P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [BindD.srCl, BindD.sr49, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have hvAux := (h.1 β)
  simp only [BindD.y, morGt] at hvAux ⊢
  constructor <;> linarith [hvAux.1, hvAux.2]
/-- 化简证P.srCl包含于P.sr28 -/
private theorem srInc5:(P.srCl:Set (srA B)) ⊆ P.sr28 := by
  intro ω h
  simp only [BindD.srCl, BindD.sr49, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩
/-- 验证条件集满足MeasurableSet -/
private theorem measurableSetBoundP156 [Finite B] (τ:B → ℝ) (r:ℝ) :
    MeasurableSet {ω:srA B | ∀ β, |P.y ω β-τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.msSr).sub_const _)) measurable_const
end mEA
variable {p:ℕ} {ι:Type} [Fintype ι] {dep:ι → ℕ}
/-- 将dep31 p 1 t展开为求和 -/
private theorem depEqSum4 (t:inrE dep → ℕ):dep31 p 1 t = ∑ β, elimInrDep5 p t β := by
  simp [dep31]
/-- 线性组合合并和与积的条件 -/
private theorem cardLeBd [Fact p.Prime] [DecidableEq ι] {n:ℕ} {a e σ:ℝ} (scale:DistBd)
    (S:PrDep p dep n a e σ) :
    3*(Fintype.card (inrE dep):ℝ) +
        Fintype.card (inrE dep)*(distBd6 (Fintype.card (inrE dep)) n a e σ).Δ ≤
      e*(distBd6 (Fintype.card (inrE dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (inrE dep):ℝ)*(distBd6 (Fintype.card (inrE dep)) n a e σ).Δ ∧
    (distBd6 (Fintype.card (inrE dep)) n a e σ).N ≤ (distBd6 (Fintype.card (inrE dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, zModCastHom_3, -, -, hPowEqLeTrans_2, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb:(1:ℝ) ≤ Fintype.card (inrE dep) := by exact_mod_cast S.sizes.blocks
  have hn:(1:ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR:(distBd6 (Fintype.card (inrE dep)) n a e σ).R = σ^2 := rfl
  have hΔ:3 ≤ (distBd6 (Fintype.card (inrE dep)) n a e σ).Δ := by linarith
  have hσ:1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith:(0:ℝ) ≤ Fintype.card (inrE dep))]
  · rw [hR]
    nlinarith
/-- 反证时用dep31 p 1 t控制基数 -/
private theorem cardBd299 {P:BindD} {t:inrE dep → ℕ} {ω:srA (inrE dep)} (hO:ω ∈ P.sr50)
    (hg:ω ∈ P.srCl) (hω: ∀ β, |P.y ω β-elimInrDep5 p t β| ≤ 3) :
    P.N-3*Fintype.card (inrE dep) ≤ dep31 p 1 t := by
  obtain ⟨-, aMemB⟩ := hO
  have hsum:P.N ≤ ∑ β, (ω β).2 := by
    rcases aMemB with ⟨β, hβ⟩ | h
    · simp only [BindD.srCl, BindD.sr49, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key: ∑ β, ((ω β).2-3) ≤ ∑ β, elimInrDep5 p t β := Finset.sum_le_sum fun β _ => by
    linarith [(subBd77 P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [depEqSum4]
  linarith
/-- 用cellBd推出SmLift -/
theorem scaleDep:Lift27 := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨hMatBd, hSize_8, real33⟩ := cardLeBd scale S
  have he := S.sizes.completionE.1
  set P := distBd6 (Fintype.card (inrE dep)) n a e σ
  have hO: ∀ {t:inrE dep → ℕ} {ω:srA (inrE dep)}, ω ∈ P.sr50 → ω ∈ P.srCl →
      (∀ β, |P.y ω β-elimInrDep5 p t β| ≤ 3) → (1-e)*P.N ≤ dep31 p 1 t :=
    fun hO hg hω => by linarith [cardBd299 (p := p) hO hg hω]
  have pr23 := P.msSetSr (B := inrE dep)
  have hAintA := P.msSetSr3 (B := inrE dep)
  have hRLeG := P.msSetSr2 (B := inrE dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.cellBd (pr23.diff hRLeG) hAintA
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra hO'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO'
    refine hg ⟨fun β => ⟨(hM β).1, hO'.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [hO'.2]
  · exact S.X.C.cellBd hAintA pr23 Set.inter_subset_left.eventuallySubset
  · refine S.Z.G.coordLeZero fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.cellBd (hRLeG.inter (measurableSetBoundP156 _ _ _)) hAintA
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨srInc5 _ hg, .inr ?_⟩)
    have key: ∑ β, (elimInrDep5 p t β-(3+P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(subBd77 _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht':(1+e)*P.N ≤ ∑ β, elimInrDep5 p t β := by
      simpa [depEqSum4] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ hAintA).trans
      (S.Z.G.sSubLe fun t ⟨ω, ⟨hO', hg⟩, hω⟩ _ => hO hO' hg hω)
  · intro w γ hw
    have hlinAux:MeasurableSet {ω:srA (inrE dep) | γ*P.N ≤ degNeEval 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (ms4 _ _)
    have hMulEqMap:szZMod S.X.toMatZeroLocus P (.c w γ) =
        S.X.C.cell (P.sr28 ∩ {ω | γ*P.N ≤ degNeEval 0 (fun β => w β.1.1) ω} ∪ P.sr50) := by
      rw [szZMod, S.X.one7, MatZeroLocus.M, MatZeroLocus.psIdl, ← S.X.C.hCellE _ _ pr23 hlinAux,
        ← S.X.C.hCell2 _ _ (pr23.inter hlinAux) hAintA]
    rw [hMulEqMap]
    refine (S.Z.L.lift_le _ ((pr23.inter hlinAux).union hAintA)).trans
      (S.Z.G.sSubLe fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | hO'
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, degNeEval, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key: ∑ β, ((w β.1.1:ℝ)*(ω β).2-3) ≤ ∑ β, (w β.1.1:ℝ)*elimInrDep5 p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0:(0:ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1:(w β.1.1:ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc:(ω β).2-3 ≤ elimInrDep5 p t β := by
            linarith [(subBd77 _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ dep31 p (fun l => (w l:ℝ)) t
      simp only [dep31]
      nlinarith
    · exact .inr (hO hO' hg hω)
end Arithmetic.AbcPoly
end
end

/- P.M55470 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS APF.PPM.WittGeo
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ}
  {Ω:FMS.{0} (midCl p)} {κ:ℝ}
/-- 用条件集定义sr292 -/
private def sr292 (P:BindD) (D:ℕ) (H:Set (B → ℕ)):Set (srA B) :=
  {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 选取h实现mvPEqZero等式 -/
private theorem existsToNatMorGtP152 (P:BindD) (D:ℕ) {ω:srA B} (hω:ω ∈ P.srCl) :
    ∃ h:B → ℕ, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β := by
  refine ⟨fun β => (MatZeroLocus.mvPEqZero (p := p) P D ω β).toNat, fun β => ?_⟩
  have hvAux := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [morGt] at hvAux
  have: ⌊(ω β).1*(p:ℝ)^D⌋ ≤ ⌊(P.A+P.Δ)*(p:ℝ)^D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [MatZeroLocus.mvPEqZero]
  omega
/-- X.e E属于subalgSubalgEnd -/
private theorem smMatMem6 (X:MatZeroLocus p Ω j κ) (P:BindD) {E:Set (srA B)}
    (hE:MeasurableSet E) :
    X.e E ∈ subalgSubalgEnd (X.smMat5 P) (X.M P) :=
  ⟨(X.subLeS.2.2.2.2 _).1 (X.C.cellA2 P.msSetSr) E hE,
    (X.subLeS.2.2.2.2 _).1 (X.C.cellA2 (P.msSetSr.diff P.msSetSr2)) E hE⟩
/-- 通过arActA构造saEnd12 -/
private def saEnd12 (X:MatZeroLocus p Ω j κ) (P:BindD) (E:Set (srA B)):(X.FlipH P).toSMS.saEnd :=
  SumPoly.arActA (X.diffSubsetLe P) (X.e E)
/-- 改写证计算sub3在顶元处的值 -/
private theorem subEqCell3 (X:MatZeroLocus p Ω j κ) (P:BindD) {E:Set (srA B)}
    (hE:MeasurableSet E) :
    Sub.sub3 (saEnd12 X P E) ⊤ = X.algIndepEqZero P (X.C.cell (E ∩ P.sr28)) := by
  have hM:MeasurableSet (P.sr28:Set (srA B)) := P.msSetSr
  have cut:(X.M P).sub3 (X.e E) = X.C.cell (E ∩ P.sr28) := by
    rw [MatZeroLocus.M, ← X.subLeS.2.2.2.1 P.sr28 hM, ← Sub.mul15, ← X.subLeS.2.1 E P.sr28 hE hM,
      X.subLeS.2.2.2.1 _ (hE.inter hM)]
  rw [← SumPoly.rkEqTop (X.diffSubsetLe P), saEnd12,
    SumPoly.arAct49 (smMatMem6 X P hE) le_rfl, cut]
/-- 用X.algIndepEqZero控制sub3 -/
private theorem saEndBd (X:MatZeroLocus p Ω j κ) (P:BindD) {S:Ω.Sub Unit}
    (hS:X.C.MsSetCell S) {E:Set (srA B)} (hE:MeasurableSet E) :
    (X.algIndepEqZero P S).sub3 (saEnd12 X P E) ≤ X.algIndepEqZero P S := by
  have hM:MeasurableSet (P.sr28:Set (srA B)) := P.msSetSr
  have key: ∀ T:Ω.Sub Unit, X.C.MsSetCell T → T.sub3 (X.e E) ≤ T := fun T hT =>
    (X.subLeS.2.2.2.2 T).1 hT E hE
  have hMk:(X.M P).sub3 (X.e E) ≤ X.M P := key _ (X.C.cellA2 hM)
  have hKBd3:(X.smMat5 P).sub3 (X.e E) ≤ X.smMat5 P :=
    key _ (X.C.cellA2 (hM.diff P.msSetSr2))
  have hSM:(S ⊓ X.M P).sub3 (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((ComplUnion.monotoneLLe _ inf_le_left).trans (key S hS))
      ((ComplUnion.monotoneLLe _ inf_le_right).trans hMk)
  rw [MatZeroLocus.algIndepEqZero, ← SumPoly.leInfLeLeftEq (X.diffSubsetLe P) S, saEnd12,
    SumPoly.arAct49 (smMatMem6 X P hE) (sup_le inf_le_right (X.diffSubsetLe P))]
  exact (sub31 (X.diffSubsetLe P) Unit).mono
    ((Sub.galConnectionSub (X.e E)).l_sup.trans_le (sup_le_sup hSM hKBd3))
/-- 用inr推出G.IsLocalIdeal -/
theorem msSetSr7:PrCell := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM:MeasurableSet (P.sr28:Set (srA B)) := P.msSetSr
  have hK:MeasurableSet (P.sr28 \ P.srCl:Set (srA B)) := hM.diff P.msSetSr2
  have hDepPos_3:Measurable (MatZeroLocus.mvPEqZero (p := p) P D:srA B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have hSLeUniv: ∀ H:Set (B → ℕ), MeasurableSet (sr292 (p := p) P D H) := fun H =>
    hDepPos_3 (MeasurableSet.of_discrete (s := {k:B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β:ℤ)}))
  set E := sr292 (p := p) P D {i}
  set F := sr292 (p := p) P D {i}ᶜ
  have hE:MeasurableSet E := hSLeUniv _
  have hF:MeasurableSet F := hSLeUniv _
  have one:saEnd12 X P E+saEnd12 X P Eᶜ = 1 := by
    rw [saEnd12, saEnd12,
      ← SumPoly.arAct5 (smMatMem6 X P hE) (smMatMem6 X P hE.compl),
      ← X.subLeS.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.subLeS.1,
      SumPoly.arEqEval]
  have hSubEqBy_6:Sub.sub3 (saEnd12 X P E) ⊤ ≤ G.midFldGt {i} := by
    rw [subEqCell3 X P hE, hG]
    exact (sub31 (X.diffSubsetLe P) Unit).mono
      (X.C.cellBd (hE.inter hM) hE Set.inter_subset_left.eventuallySubset)
  have sub:Eᶜ ∩ P.sr28 ⊆ F ∩ P.sr28 ∪ P.sr28 \ P.srCl := by
    rintro ω ⟨hω, hMulEqMulNonneg_22⟩
    by_cases hR:ω ∈ P.srCl
    · obtain ⟨h, submoduleGt_4⟩ := existsToNatMorGtP152 (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, submoduleGt_4⟩, hMulEqMulNonneg_22⟩
      rw [submoduleGt_4 β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨hMulEqMulNonneg_22, hR⟩
  have cells:X.C.cell (Eᶜ ∩ P.sr28) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.smMat5 P := by
    rw [MatZeroLocus.M, MatZeroLocus.smMat5, ← X.C.hCellE _ _ hF hM, ← X.C.hCell2 _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.cellBd (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallySubset)
  have submoduleGt_45:Sub.sub3 (saEnd12 X P Eᶜ) ⊤ ≤ G.midFldGt {i}ᶜ := by
    rw [subEqCell3 X P hE.compl, hG, SumPoly.rkBdIff]
    exact cells
  have emptyEqZero:G.degMinpoly ∅ = 0 := by simp [SASupp.degMinpoly]
  have valueEqZero_320:G.π i*saEnd12 X P Eᶜ = 0 := by
    rw [← ComplUnion.subIff8, ← le_bot_iff, Sub.mul15]
    refine (ComplUnion.monotoneLLe _ submoduleGt_45).trans (le_of_eq ?_)
    rw [SASupp.midFldGt, ← Sub.mul15, ← G.inlEqSingleEq, G.mulEqInter, Set.inter_compl_self, emptyEqZero,
      ComplUnion.subIff8]
  have hSubalgEndId:G.degMinpoly {i}ᶜ*saEnd12 X P E = 0 := by
    rw [← ComplUnion.subIff8, ← le_bot_iff, Sub.mul15]
    refine (ComplUnion.monotoneLLe _ hSubEqBy_6).trans (le_of_eq ?_)
    rw [SASupp.midFldGt, ← Sub.mul15, G.mulEqInter, Set.compl_inter_self, emptyEqZero,
      ComplUnion.subIff8]
  have split:G.π i+G.degMinpoly {i}ᶜ = 1 := by
    rw [← G.inlEqSingleEq, ← G.unionEqAdd disjoint_compl_right, Set.union_compl_self, G.univEqOne2]
  have eq:G.π i = saEnd12 X P E :=
    calc G.π i = G.π i*(saEnd12 X P E+saEnd12 X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i*saEnd12 X P E := by rw [mul_add, valueEqZero_320, add_zero]
      _ = (G.π i+G.degMinpoly {i}ᶜ)*saEnd12 X P E := by rw [add_mul, hSubalgEndId, add_zero]
      _ = saEnd12 X P E := by rw [split, one_mul]
  rw [eq]
  exact saEndBd X P hS hE
end Arithmetic.AbcPoly
end
end

/- P.M83716 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
open APF.PPM.WCP (inrE)
section HtOneIsDom
variable {L:Type} [CRL L]
/-- 改写证证rkDist对并次可加 -/
private theorem addBd200 (a a' b b':L) :
    RLat.rkDist (a ⊔ b) (a' ⊔ b') ≤ RLat.rkDist a a'+RLat.rkDist b b' := by
  have h := RLat.relLeAddLe2 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [RLat.relBd4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), RLat.relLeAddLe2 a a' b]
/-- 改写证证rkDist对交次可加 -/
private theorem addBd156 (a a' b b':L) :
    RLat.rkDist (a ⊓ b) (a' ⊓ b') ≤ RLat.rkDist a a'+RLat.rkDist b b' := by
  have h := RLat.relLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [RLat.relBd4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), RLat.relLeAddLe a a' b]
/-- 改写得RLat.rkDist a b=RLat.rel a b -/
private theorem rel102 {a b:L} (h:b ≤ a):RLat.rkDist a b = RLat.rel a b := by
  rw [RLat.rel2, RLat.relEqZero h, add_zero]
end HtOneIsDom
/-- 用inf_le_inf推出SmAll3 -/
theorem lenSign:Lift29 := by
  intro _ len signE opTgt p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, fix3, -⟩ := signE p ι dep n a e σ S
  have hb:(1:ℝ) ≤ Fintype.card (inrE dep) := by exact_mod_cast S.sizes.blocks
  have hσ:0 < σ := by
    have hn:(1:ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha:(3:ℝ) ≤ a := S.sizes.tail.1
    have he:0 < e := S.sizes.completionE.1
    refine lt_of_lt_of_le ?_ S.sizes.largeAux
    have:(0:ℝ) < Fintype.card (inrE dep) := by linarith
    have:(0:ℝ) < n := by linarith
    have:(0:ℝ) < a := by linarith
    positivity
  set P := distBd6 (Fintype.card (inrE dep)) n a e σ
  set b:ℝ := (Fintype.card (inrE dep):ℝ)
  set η:ℝ := 1/(4*σ)
  set e₀:ℝ := (18/5*b+3/4)/σ
  have hη:0 ≤ η := by positivity
  have he₀:0 ≤ e₀ := by positivity
  have hIsAppend: ∀ toRHAux IsSymmSubCondition, S.X.psIdl P ≤ toRHAux → S.X.psIdl P ≤ IsSymmSubCondition → toRHAux ≤ S.X.M P → IsSymmSubCondition ≤ S.X.M P →
      RLat.rel (S.Z.L.lift (toRHAux ⊔ IsSymmSubCondition)) (S.Z.L.lift toRHAux ⊔ S.Z.L.lift IsSymmSubCondition) ≤ 2*η :=
    fun toRHAux IsSymmSubCondition hx hy hAevalEqRange toExt19 =>
    ((len p (inrE dep) _ S.Ω S.Z.N _ η _ S.X.toMatZeroLocus P S.Z.G (elimInrDep5 p) S.Z.L toRHAux IsSymmSubCondition hAevalEqRange).1
      (hK0.trans hx) (hK0.trans hy) toExt19).2
  have key: ∀ x:sm6 (IhCases ι (ι → ℤ)), x.ForAllA NatAbsMin →
      (S.X.psIdl P ≤ x.eval (szZMod S.X.toMatZeroLocus P) ∧ x.eval (szZMod S.X.toMatZeroLocus P) ≤ S.X.M P) ∧
      x.eval S.Z.cardE ≤ S.Z.L.lift (x.eval (szZMod S.X.toMatZeroLocus P)) ∧
      RLat.rkDist (S.Z.L.lift (x.eval (szZMod S.X.toMatZeroLocus P))) (x.eval S.Z.cardE)+2*η ≤
        (e₀+2*η)*saMvP2 x := by
    intro x hx
    induction x with
    | atom l =>
      have hl:S.X.psIdl P ≤ szZMod S.X.toMatZeroLocus P l ∧ szZMod S.X.toMatZeroLocus P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left fix3⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := opTgt p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [sm6.eval, saMvP2, Nat.cast_one, mul_one]
        rw [rel102 hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [sm6.eval, saMvP2, Nat.cast_one, mul_one]
        rw [show S.Z.cardE (.c ω γ) = S.Z.L.lift (szZMod S.X.toMatZeroLocus P (.c ω γ)) from rfl,
          rel102 le_rfl, RLat.relEqZero le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨hOx, hAevalEqRange⟩, hmxAux, derivationRatFunc_2⟩ := ihx hx.1
      obtain ⟨⟨hMonoEqAct, toExt19⟩, srId57, valueEqZero_14⟩ := ihy hx.2
      have hmono:S.Z.L.lift (x.eval (szZMod S.X.toMatZeroLocus P)) ⊔
          S.Z.L.lift (y.eval (szZMod S.X.toMatZeroLocus P)) ≤
          S.Z.L.lift (x.eval (szZMod S.X.toMatZeroLocus P) ⊔ y.eval (szZMod S.X.toMatZeroLocus P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨hOx.trans le_sup_left, sup_le hAevalEqRange toExt19⟩, (sup_le_sup hmxAux srId57).trans hmono, ?_⟩
      have h₁ := hIsAppend _ _ hOx hMonoEqAct hAevalEqRange toExt19
      rw [← rel102 hmono] at h₁
      have h₂ := addBd200 (S.Z.L.lift (x.eval (szZMod S.X.toMatZeroLocus P))) (x.eval S.Z.cardE)
        (S.Z.L.lift (y.eval (szZMod S.X.toMatZeroLocus P))) (y.eval S.Z.cardE)
      have h₃ := RLat.relBd4
        (S.Z.L.lift (x.eval (szZMod S.X.toMatZeroLocus P) ⊔ y.eval (szZMod S.X.toMatZeroLocus P)))
        (S.Z.L.lift (x.eval (szZMod S.X.toMatZeroLocus P)) ⊔ S.Z.L.lift (y.eval (szZMod S.X.toMatZeroLocus P)))
        (x.eval S.Z.cardE ⊔ y.eval S.Z.cardE)
      simp only [sm6.eval, saMvP2, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨hOx, hAevalEqRange⟩, hmxAux, derivationRatFunc_2⟩ := ihx hx.1
      obtain ⟨⟨hMonoEqAct, toExt19⟩, srId57, valueEqZero_14⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (szZMod S.X.toMatZeroLocus P)) (y.eval (szZMod S.X.toMatZeroLocus P))
        (hK0.trans hMonoEqAct)
      refine ⟨⟨le_inf hOx hMonoEqAct, inf_le_left.trans hAevalEqRange⟩, ?_, ?_⟩
      · simp only [sm6.eval]
        rw [hinf]
        exact inf_le_inf hmxAux srId57
      · have h₂ := addBd156 (S.Z.L.lift (x.eval (szZMod S.X.toMatZeroLocus P))) (x.eval S.Z.cardE)
          (S.Z.L.lift (y.eval (szZMod S.X.toMatZeroLocus P))) (y.eval S.Z.cardE)
        simp only [sm6.eval, saMvP2, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  have hw:(e₀+2*η)*saMvP2 K ≤ saMvP2 K*(5*b/σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h:(18/5*b+3/4)/σ+2*(1/(4*σ)) = (18/5*b+5/4)/σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← rel102 hle]
  linarith
end Arithmetic.AbcPoly
end
end

/- P.M68730 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS
open APF.PPM.WCP (ProjH inrE finsuppWt)
open APF.PPM.WittGeo (saMvP2 evalEqZero3)
section Images
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 用sub3控制交 -/
private theorem subBd62 (f:M.toSMS.saEnd) (B C:M.Sub Unit) :
    B.sub3 f ⊓ C ≤ (B ⊓ Sub.sub18 f C).sub3 f := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩
/-- 用RLat.rel控制差 -/
private theorem subLeRel5 (f:M.toSMS.saEnd) (B C:M.Sub Unit) :
    rank B-rank (B ⊓ Sub.sub18 f C) ≤ RLat.rel (B.sub3 f) C := by
  have hkerAux:B ⊓ Sub.sub18 f C ⊓ Sub.sub18 f ⊥ = B ⊓ Sub.sub18 f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((Sub.galConnectionSub f).monotone_u bot_le)]
  have hB := sub6 f B
  have hU := sub6 f (B ⊓ Sub.sub18 f C)
  have himgAux := strictrank.monotone (subBd62 f B C)
  rw [hkerAux] at hU
  rw [RLat.rel, subCardEq, subCardEq]
  linarith
end Images
/-- 构造SpaceNhd所需见证 -/
theorem scaleLen2:Ar35 := by
  intro scale _ len signE res opTgt word kernel hValueEqZero_4 p _ ι _ _ dep n a e σ S z T x K hT hx hK hLamEqZero
  set P := distBd6 (Fintype.card (inrE dep)) n a e σ
  obtain ⟨hΔ, hN, heN, hSpectralNorm, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb:(1:ℝ) ≤ Fintype.card (inrE dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.completionE
  have inlInr:0 < P.N := by linarith
  have hσ:0 < σ := by linarith
  have h3bAux:3*(Fintype.card (inrE dep):ℝ) ≤ 2*Fintype.card (inrE dep)*P.Δ := by nlinarith
  have hMul307:e*P.N ≤ P.N/4 := by nlinarith
  set Z := S.Z
  set H:Set (inrE dep → ℕ) :=
    {t | ∀ β, P.Δ+3 ≤ elimInrDep5 p t β ∧ elimInrDep5 p t β < 2*P.Δ+3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.cardE
  set U := Z.G.midFldGt H ⊓ Sub.sub18 f C
  have hsum: ∀ t ∈ H, ∑ β, elimInrDep5 p t β ≤ Fintype.card (inrE dep)*(2*P.Δ+3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (elimInrDep5 p t) (2*P.Δ+3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.toPrInrDep ⌈P.N⌉₊
  have hlowAux:U ≤ Z.G.midFldGt {t | dep31 p 1 t ≤ 2*e*P.N} :=
    inf_le_left.trans (Z.G.sSubLe fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, dep31, Pi.one_apply, one_mul]
      linarith)
  have hkill := hValueEqZero_4 p ι dep n a e σ S ρ z K U hK hLamEqZero hlowAux ((Sub.galConnectionSub f _ _).2 inf_le_right)
  have hEq42 := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => hkill _ (by
      rw [PPM.WittGeo.ProbabilityMin.sum100]
      have := hsum t ht
      change ∑ β, elimInrDep5 p t β < _
      linarith)
  have prodMulDistribHprod:elimInrDep9 dep n a e-3/2*(Fintype.card (inrE dep):ℝ)/σ ≤
      rank (Z.G.midFldGt H)-rank (Z.G.midFldGt H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have himgAux:(Z.G.midFldGt H).sub3 f ≤ Z.L.lift (szZMod S.X.toMatZeroLocus P (.t z T x)) := by
    refine le_trans ?_ (opTgt p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (ComplUnion.monotoneLLe f (Z.G.sSubLe fun t ht _ => ?_))
    have hcard:((evalEqZero3 dep T).card:ℝ) ≤ Fintype.card (inrE dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (evalEqZero3 dep T)
      (fun β => elimInrDep5 p t β-P.Δ+6) (P.Δ+9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have hxNAux:e*P.N ≤ x*P.N := mul_le_mul_of_nonneg_right hx inlInr.le
    have:((evalEqZero3 dep T).card:ℝ)*(P.Δ+9) ≤
        Fintype.card (inrE dep)*(P.Δ+9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ evalEqZero3 dep T, (elimInrDep5 p t β-P.Δ+6) ≤ x*P.N
    nlinarith
  obtain ⟨hK0, fix3, -⟩ := signE p ι dep n a e σ S
  obtain ⟨⟨hOSubsetK, hKM⟩, -, injectiveWord⟩ := word p ι dep n a e σ S K hK
  have hSizeZModEqSupLe:szZMod S.X.toMatZeroLocus P (.t z T x) ≤ S.X.M P := sup_le inf_le_left fix3
  have hlift := (len p (inrE dep) _ S.Ω Z.N _ _ _ S.X.toMatZeroLocus P Z.G _ Z.L _ _ hSizeZModEqSupLe).1
    (hK0.trans le_sup_right) (hK0.trans hOSubsetK) hKM
  have hrel:rank (Z.G.midFldGt H)-rank U ≤ RLat.rel ((Z.G.midFldGt H).sub3 f) C :=
    subLeRel5 f (Z.G.midFldGt H) C
  have hRelBd:RLat.rel (Z.L.lift (K.eval (szZMod S.X.toMatZeroLocus P))) C ≤
      (saMvP2 K:ℝ)*(5*(Fintype.card (inrE dep):ℝ)/σ) := injectiveWord
  have hmono := RLat.relBd3 himgAux C
  have htriAux := RLat.relBd2 (Z.L.lift (szZMod S.X.toMatZeroLocus P (.t z T x)))
    (Z.L.lift (K.eval (szZMod S.X.toMatZeroLocus P))) C
  have habs: -(1/(4*σ)) ≤
      RLat.rel (szZMod S.X.toMatZeroLocus P (.t z T x)) (K.eval (szZMod S.X.toMatZeroLocus P)) -
      RLat.rel (Z.L.lift (szZMod S.X.toMatZeroLocus P (.t z T x)))
        (Z.L.lift (K.eval (szZMod S.X.toMatZeroLocus P))) :=
    (abs_le.1 hlift.1).1
  have hErrBd:3/2*(Fintype.card (inrE dep):ℝ)/σ+1/(4*σ) ≤
      5*Fintype.card (inrE dep)/σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit:((saMvP2 K:ℝ)+1)*(5*(Fintype.card (inrE dep):ℝ)/σ) =
      (saMvP2 K:ℝ)*(5*Fintype.card (inrE dep)/σ)+5*Fintype.card (inrE dep)/σ := by ring
  linarith
end Arithmetic.AbcPoly
end
end

/- P.M13835 -/
section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.AbcPoly
open APF.PPM.WittGeo (exCastSubmat)
variable {B:Type} [Fintype B]
/-- 构造HasLaw所需见证 -/
private theorem hasGtReal (j:B → ℕ) (κ:ℝ) (β:B) :
    HasLaw (fun ω:APF.PPM.WittGeo.srA B => (ω β).1)
      (gaussianReal 0 ((j β+1)*κ).toNNReal) (exCastSubmat j κ) := by
  refine ⟨(measurable_pi_apply β).fst.aemeasurable, ?_⟩
  have hmp := measurePreserving_eval
    (fun β:B => (gaussianReal 0 ((j β+1)*κ).toNNReal).prod
      (gaussianReal 0 ((j β+1)*κ).toNNReal)) β
  have hcomp:(fun ω:APF.PPM.WittGeo.srA B => (ω β).1) =
      Prod.fst ∘ fun ω:APF.PPM.WittGeo.srA B => ω β := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply β)]
  unfold exCastSubmat
  rw [hmp.map_eq, Measure.map_fst_prod]
  simp
/-- 归纳证求和保持HasLaw -/
private theorem hasGtReal2 (j:B → ℕ) (κ:ℝ) (T:Finset B) :
    HasLaw (fun ω:APF.PPM.WittGeo.srA B => ∑ β ∈ T, (ω β).1)
      (gaussianReal 0 (∑ β ∈ T, ((j β+1)*κ).toNNReal)) (exCastSubmat j κ) := by
  classical
  have hIsEqUnfold:IsProbabilityMeasure (exCastSubmat j κ) := by unfold exCastSubmat; infer_instance
  have hind:iIndepFun (fun β (ω:APF.PPM.WittGeo.srA B) => (ω β).1) (exCastSubmat j κ) := by
    unfold exCastSubmat
    exact iIndepFun_pi (X := fun _ (u:ℝ × ℝ) => u.1) fun _ => measurable_fst.aemeasurable
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (.of_forall fun _ => rfl)
  | insert β T hβ ih =>
    have hsum:(fun ω:APF.PPM.WittGeo.srA B => ∑ γ ∈ insert β T, (ω γ).1) =
        (fun ω:APF.PPM.WittGeo.srA B => (ω β).1) +
          fun ω:APF.PPM.WittGeo.srA B => ∑ γ ∈ T, (ω γ).1 := by
      funext ω
      simp [Finset.sum_insert hβ]
    have hindep:IndepFun (fun ω:APF.PPM.WittGeo.srA B => (ω β).1)
        (fun ω:APF.PPM.WittGeo.srA B => ∑ γ ∈ T, (ω γ).1) (exCastSubmat j κ) := by
      have h := (hind.indepFun_finsetSum_of_notMem
        (fun γ => (measurable_pi_apply γ).fst) hβ).symm
      convert h using 1
      funext ω
      simp [Finset.sum_apply]
    have hmapAux := gaussianReal_add_gaussianReal_of_indepFun hindep (hasGtReal j κ β) ih
    rw [hsum, Finset.sum_insert hβ]
    refine ⟨by fun_prop, ?_⟩
    simpa using hmapAux
/-- 用积控制real -/
private theorem gsLeMul {v:ℝ≥0} (hvAux:v ≠ 0) (c w:ℝ) (hw:0 ≤ w) :
    (gaussianReal 0 v).real (Set.Icc c (c+w)) ≤ (√(2*Real.pi*v))⁻¹*w := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ hvAux,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ => gaussianPDFReal_nonneg _ _ x)]
  have hbound: ∀ x ∈ Set.Icc c (c+w), ‖gaussianPDFReal 0 v x‖ ≤ (√(2*Real.pi*v))⁻¹ := by
    intro x _
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ x), gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top hbound
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  simpa using (le_abs_self _).trans h
/-- 清分母时用2/5*w/σ控制和式 -/
theorem toNNRealHVdef:RealDepH := by
  intro B _ j σ c w T hσ hw hT
  obtain ⟨β₀, hβ₀⟩ := hT
  set V:ℝ≥0 := ∑ β ∈ T, ((j β+1)*σ^2).toNNReal with hVdef
  have hTId:σ^2 ≤ (V:ℝ) := by
    have h₁:((j β₀+1)*σ^2).toNNReal ≤ V :=
      Finset.single_le_sum (f := fun β => ((j β+1)*σ^2).toNNReal)
        (fun _ _ => zero_le) hβ₀
    have h₂:σ^2 ≤ (((j β₀+1)*σ^2).toNNReal:ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      nlinarith [sq_nonneg σ, (Nat.cast_nonneg (j β₀):(0:ℝ) ≤ j β₀)]
    exact h₂.trans (by exact_mod_cast h₁)
  have hV:V ≠ 0 := by
    intro h0
    have:σ^2 ≤ 0 := by simpa [h0] using hTId
    nlinarith [sq_pos_of_pos hσ]
  have hPowEqMat := (hasGtReal2 j (σ^2) T).measureReal_eq
    (p := fun x => c ≤ x ∧ x ≤ c+w) measurableSet_Icc
  rw [hPowEqMat]
  refine (gsLeMul hV c w hw).trans ?_
  have hsq:5/2*σ ≤ √(2*Real.pi*V) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.pi_gt_d2, sq_nonneg σ]
  have hpos:0 < 5/2*σ := by positivity
  have hinv:(√(2*Real.pi*V))⁻¹ ≤ 2/5/σ := by
    rw [show 2/5/σ = (5/2*σ)⁻¹ by field_simp]
    exact inv_anti₀ hpos hsq
  calc (√(2*Real.pi*V))⁻¹*w ≤ 2/5/σ*w := mul_le_mul_of_nonneg_right hinv hw
    _ = 2/5*w/σ := by ring
end Arithmetic.AbcPoly
end
end

/- P.M50915 -/
section
namespace Arithmetic.AbcPoly
/-- 由hNBd11推得mulEqPow53 -/
private theorem mulEqPow53 (b n:ℕ) (a e σ:ℝ) (hb':(1:ℝ) ≤ b) (hn':(1:ℝ) ≤ n)
    (he0:0 < e) (he:e ≤ 1/4) (ha:3 ≤ a) (hσ:320*(b:ℝ)^3*n*a/e^2 ≤ σ) :
    80*b ≤ e/(2*b)*(e/(2*b)/(n*a)*σ) ∧
    8*(e/(2*b)*(e/(2*b)/(n*a)*σ)) ≤ e/(2*b)/(n*a)*σ ∧
    2*b*(e/(2*b)*(e/(2*b)/(n*a)*σ)) = e*(e/(2*b)/(n*a)*σ) ∧
    24*(e/(2*b)/(n*a)*σ) ≤ σ ∧ 3*σ ≤ n*a*σ ∧
    8*b*(n*a*σ*(e/(2*b)/(n*a)*σ)) ≤ σ^2 ∧ 1000*b*n ≤ σ ∧
    b*(σ^2+e/(2*b)*(e/(2*b)/(n*a)*σ)+2) < σ^3 := by
  set N := e/(2*b)/(n*a)*σ with hXE2
  set Δ := e/(2*b)*N with hNBd11
  have hb0Aux:(0:ℝ) < b := by linarith
  have ha0:0 < a := by linarith
  have hna:(3:ℝ) ≤ n*a := by nlinarith
  have hK:320*(b:ℝ)^3*n*a ≤ e^2*σ := by
    rwa [div_le_iff₀ (by positivity), mul_comm σ] at hσ
  have algMap146:0 < σ := by
    have:0 < e^2*σ := lt_of_lt_of_le (by positivity) hK
    exact pos_of_mul_pos_right this (by positivity)
  have hN:N = e*σ/(2*b*(n*a)) := by rw [hXE2]; field_simp
  have hΔ:Δ = e^2*σ/(4*b^2*(n*a)) := by rw [hNBd11, hXE2]; field_simp; ring
  have inlInr:0 ≤ N := by positivity
  have hu:e/(2*b) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hMulEqMulNonneg_5:24*N ≤ σ := by
    rw [hN, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb' algMap146.le]
  have coeff53:(b:ℝ) ≤ b^3 := by nlinarith
  have hTE2:15360*(b:ℝ)*n ≤ σ := by
    have he2Aux:e^2 ≤ 1/16 := by nlinarith
    have:16*(320*(b:ℝ)^3*n*a) ≤ σ := by
      nlinarith [mul_le_mul_of_nonneg_right he2Aux algMap146.le]
    nlinarith [mul_le_mul_of_nonneg_right coeff53 (by positivity:(0:ℝ) ≤ n)]
  have hMul369:8*Δ ≤ N := by rw [hNBd11]; nlinarith
  refine ⟨?_, hMul369, ?_, hMulEqMulNonneg_5, by nlinarith, ?_, by nlinarith, ?_⟩
  · rw [hΔ, le_div_iff₀ (by positivity)]; nlinarith
  · rw [hNBd11]; field_simp
  · rw [hN]
    have:n*a*σ*(e*σ/(2*b*(n*a))) = e*σ^2/(2*b) := by field_simp
    rw [this, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity:(0:ℝ) ≤ b*σ^2)]
  · have hσ1:15360*(b:ℝ) ≤ σ := by nlinarith
    have hMulDivAssoc:Δ ≤ σ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hσ1 (sq_nonneg σ), mul_le_mul_of_nonneg_left hσ1 algMap146.le]
/-- 由mulEqPow53推得ar251 -/
theorem ar251:DistBd := by
  intro b n a e σ P hS hP
  subst hP
  obtain ⟨hb, hn, ⟨he0, he⟩, ⟨ha, -⟩, hσ⟩ := hS
  exact mulEqPow53 b n a e σ (by exact_mod_cast hb) (by exact_mod_cast hn) he0 he ha hσ
end Arithmetic.AbcPoly
end

/- P.M13441 -/
section
namespace Arithmetic.AbcPoly
open APF.PPM.WittGeo (midCl)
open APF.PPM.WCP (smDep5 smDep4 wittVec2 valLtOne2 smDep6)
/-- 对K归纳证F.1属于smSm4 -/
theorem depTuple:PrDep23 := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h:ConstTuple.smSm3 p dep ((1-e)*N) y K ≤
      (smSm4 p dep N ((1-e)*N)
        (((K.map (maxSm e)).map (G.ptA y')).map (negLeNegTransLt e))).comap
        (smDep5 p dep (APF.ResGeo.PFC p) ((1-e)*N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := ExpBd.DepZM.depDep3 p dep (y z) (y' z) T T (θ*((1-e)*N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ smDep4 dep (midCl p) (wittVec2 p (midCl p) (y' z)) (valLtOne2 T) (((1-e)*θ-e+e)*N)
      rw [show ((1-e)*θ-e+e)*N = θ*((1-e)*N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ smDep6 p dep (midCl p) (fun l => (ω l:ℝ)) (((1-e)*γ+e-e)*N)
      rw [show ((1-e)*γ+e-e)*N = γ*((1-e)*N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))
end Arithmetic.AbcPoly
end

/- P.M75652 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS
open APF.PPM.WittGeo
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime]
/-- 将Fintype.card化为条件集 -/
private theorem boxEqCard (j s:B → ℕ):Fintype.card (sm39 p j s) =
    {I:PPM.WCP.ProjH (elimInrDep j) |
      ∀ β, PPM.WCP.domDeg p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq {I:PPM.WCP.ProjH (elimInrDep j) | ∀ β, PPM.WCP.domDeg p I β ≤ s β})
/-- 化简得0<Fintype.card (sm39 p j s) -/
private theorem cardPos14 (j s:B → ℕ):0 < Fintype.card (sm39 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [PPM.WCP.domDeg]⟩⟩
/-- 分类得S.sub3 (G.degMinpoly H)≤S -/
private theorem sBound_13P322 {K:Type} [Field K] {M:FMS.{0} K} {ι:Type}
    (G:SASupp M ι) {S:M.Sub Unit} (hS:G.IsLocalIdeal S) (H:Set ι):S.sub3 (G.degMinpoly H) ≤ S := by
  classical
  unfold SASupp.degMinpoly Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.sub3 f ≤ S)
    (fun f g hf hg => (Sub.addBd11 f g S).trans (sup_le hf hg))
    ((Sub.botE S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.botE S).trans_le bot_le
/-- 选取s满足Nonempty -/
theorem pr11:Pr35 := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, castNonnegDivNonneg⟩ := ncardBd4 p (Fact.out:p.Prime).pos j (fun β => c*p^j β) hη
  rw [← boxEqCard j s, ← boxEqCard j fun β => s β+c*p^j β] at castNonnegDivNonneg
  refine ⟨Finset.univ.sup fun β => s β+c*p^j β, fun M w => ?_⟩
  have bound: ∀ β, s β+c*p^j β ≤ Finset.univ.sup fun β => s β+c*p^j β := fun β =>
    Finset.le_sup (f := fun β => s β+c*p^j β) (Finset.mem_univ β)
  have pos:(0:ℝ) < Fintype.card (sm39 p j s) := Nat.cast_pos.2 (cardPos14 j s)
  obtain ⟨C⟩ := algNumsEqConj w s
  obtain ⟨Z⟩:Nonempty (ProbabilityRepMem.FldZeroZero C.𝕄 (Fintype.card (sm39 p j s):ℝ)⁻¹) :=
    ProbabilityRepMem.tendstoNeRep C.𝕄 (Fintype.card (sm39 p j s):ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (cardPos14 j s).ne'))
  obtain ⟨a, ha⟩ := ProbabilityRepMem.exRepSm C Z
  have mono:Monotone Z.lift := fun S S' h => by
    have meet := Z.infEqRk S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.infEqRk
            lift_top := Z.liftEqCastSucc
            length := fun S => ⟨?_, ?_⟩
            smE := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl:sm39 p j s → sm39 p j fun β => s β+c*p^j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj:Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.depLeLift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg:0 ≤ rank S := ENNReal.toReal_nonneg
    refine (Z.liftLeDep (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 castNonnegDivNonneg) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _:Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.matMem, ProbabilityRepMem.stmtEqEqEq]
    exact sBound_13P322 w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.liftBd bound d).trans
      (mono (w.G.sSubLe fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.liftLePow bound H).trans (a.G.sSubLe fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.galConnectionSub _).monotone_l (w.G.sSubLe fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega
end Arithmetic.AbcPoly
end
end

/- P.M02305 -/
section
namespace Arithmetic.AbcPoly
/-- 分次算子中有DepCard logLog -/
theorem prCoeff:DepCard logLog :=
  @signScale prodStep2 pr11 msSetSr7 traceUpwards depLift depMvP4
    depCoeff3 subRel2 ar251 toNNRealHVdef scaleDep2 scaleDep shiftLen lenSign scaleLen
    boxBlock scaleSign depMap2 hdistLog scaleLen2 depUniv5 depTuple depLog hzeroHcont
end Arithmetic.AbcPoly
end

/- P.M00169 -/
section
noncomputable section
namespace ExpBd.IntegerRed
open APF Arithmetic Arithmetic.E MvPolynomial
/-- Fintype.card对积的封闭性 -/
private theorem cardBd51 {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k:ℕ}
    (hι:Fintype.card ι ≤ a) (hκ:Fintype.card κ ≤ a) (hφ:Fintype.card φ ≤ a) (ha:0 < a)
    (hak:a ≤ k) (hs:s ≤ k) :
    Fintype.card (ExpCarrier3 ι φ s) ≤ (4*s+2)*a ∧
      Fintype.card (ExpCarrier4 κ φ s) ≤ (4*s+2)*a ∧
      Fintype.card φ ≤ (4*s+2)*a ∧ (4*s+2)*a ≤ explBds17 k := by
  have hk:1 ≤ k := ha.trans_le hak
  have ptsAux14:k*k ≤ k^8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have hkkAux:k ≤ k*k := Nat.le_mul_self k
  have hCardEqMulLeMulLeft:s*Fintype.card φ ≤ s*a := Nat.mul_le_mul_left s hφ
  have hsa:s*a ≤ k*k := Nat.mul_le_mul hs hak
  have e:(4*s+2)*a = 4*(s*a)+2*a := by ring
  simp only [explBds17, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
/-- 由constTuple2推得max61 -/
theorem max61 (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q:ℕ)
    (hι:Fintype.card ι ≤ k) (hκ:Fintype.card κ ≤ k) (hφ:Fintype.card φ ≤ k) (hn:0 < n)
    (hnk:n ≤ k) (hs:s ≤ k)
    (hF:PairwiseIsCoprime (ExpCarrier3 ι φ s) (ExpCarrier4 κ φ s) φ n s (explBds17 k) J₀ Q) :
    IntegerPrimeVanishingCriterion ι κ φ n s k (max J₀ ((10^4*k^8*(Q+1))^2)) (Q+1) := by
  intro J z ρ u g τ γ M hJA hz hρ hu hM hMJ
  obtain ⟨-, -, -, -, -, hkkAux, hk⟩ := cardBd222 hι hκ hφ hn hnk hs
  have hC:ConstTuple.EvalPairwise s k (Q+1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ':(((10^4*k^8*(Q+1))^2:ℕ):ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans hJA
  have hIdealEqBy:0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have hJ0Aux:(J₀:ℝ) ≤ expBd33 k*J := by
    have h:(1:ℝ) ≤ expBd33 k := by unfold expBd33; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans hJA).trans (le_mul_of_one_le_left hIdealEqBy.le h)
  obtain ⟨hτ', hplAux, hM0Aux, lam80⟩ := evalArLe hι hκ hφ hn hnk hs hIdealEqBy hC hM hMJ
  obtain ⟨q, hq, hMBd, hq2Aux, hallAux⟩ := hF (expBd33 k*J) (inrInl13 s)
    (fun j f => eval z (u j f)) g (inlInr40 n k τ u) (explBds37 k γ) (evalA19 s z u M)
    hJ0Aux hτ' hplAux hM0Aux lam80
  obtain ⟨p, hp, hHkillMvP, hkp, hkill⟩ := hallAux (inlInr43 n k q J z u)
    (inlLog n k q J τ z u) (mvP147 n k τ ρ u)
    (fun l => inlLeInlInr hι hκ hφ hn hnk hs hJ' le_rfl hC hq hq2Aux l)
    (fun i => arithEqZero hι hκ hφ hn hnk hs hJ' le_rfl hC hq hq2Aux i)
    (fun j hj f => eval192 z u hj f)
  refine ⟨p, hp, fun hd => hHkillMvP (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    hkkAux.trans hkp, ?_⟩
  exact constTuple2 hι hκ hφ hn hnk hs hIdealEqBy hC p (fun h => hHkillMvP (dvd_mul_of_dvd_left h _))
    hkill
/-- 构造RationalAbc.Card2所需见证 -/
theorem constHA:RationalAbc.Card2 := by
  intro B hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', hRels⟩ := cardBd51 (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    cardBd222 (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  have h:B ((4*s+2)*a) s n (explBds17 k)+1 ≤
      (10^4*k^8*(B ((4*s+2)*a) s n (explBds17 k)+1))^2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  exact (max61 ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
    (hF _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) hRels hn hn' hs')).mono
    (max_le ((Nat.le_succ _).trans h) le_rfl) h
end ExpBd.IntegerRed
end
end

/- P.M86123 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple DepZM
open APF APF.PPM.WCP MvPolynomial AbcPoly Arithmetic.E
open APF.PPM (sm6)
open APF.ResGeo (PFC)
section
variable [CardAbs] {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ} {e:ℝ}
/-- 由two推得sgElimInl -/
theorem sgElimInl (hk:1 ≤ k) {a:ℝ} (ha:a ≤ explBds12 k s) (x:ExpCarrier5 ι φ s k)
    (i:Fin s)
    (P:sm6 (IhCases (PrSet ι κ φ s) (PtsAux ι s (DepZM.constFam ι n s k))))
    (hP:P.ForAllA (maxSm2 a)):((ptsAux3 κ n x i P).K (.inl ())).ForAllA (maxSm2 a) := by
  have h0 := LengthLeEqMap2.valNonneg66 (s := s) hk
  have two:a ≤ 2*explBds12 k s := by linarith
  refine (sm6.forAllD ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold smAr
  refine (sm6.forAllD ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two
/-- 由smPoints推得smAll -/
theorem smAll (hk:1 ≤ k) {a:ℝ} (ha:a ≤ explBds12 k s)
    (x:ExpCarrier5 ι φ s k) :
    ∀ j:ℕ, (submPts2 κ n x j).ForAllA (maxSm2 a)
  | 0 => ha
  | j+1 => by
    rw [LengthLeEqMap2.smPoints]
    split_ifs with h
    · exact ⟨smAll hk ha x j, sgElimInl hk ha x ⟨j, h⟩ _
          (smAll hk ha x j)⟩
    · exact smAll hk ha x j
/-- 构造RulesMax所需见证 -/
theorem ptsFinElim (hk:1 ≤ k) (he:0 ≤ e) (completionE:(2*s+8)*e ≤ explBds12 k s)
    (x:ExpCarrier5 ι φ s k) :
    RulesMax (ptsFin ι κ φ n s k x) (elim55 e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two:2*e ≤ explBds12 k s := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) completionE
  obtain ⟨h₁, h₂⟩ := mulLeElim (ι := ι) (B := DepZM.constFam ι n s k) he i
  have one:(1:ℝ) ≤ CardAbs.sz k := by
    exact_mod_cast (show 1 ≤ CardAbs.sz k by have := CardAbs.facBd k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans
      (by linarith [LengthLeEqMap2.oneBd35 (s := s) hk]) one), two,
    sgElimInl hk two x i _ (smAll hk two x i)⟩
/-- 推出NullSF n s k p z ρ u g τ γ -/
theorem completionBGt (span:ArFm) (hι:Fintype.card ι ≤ k) (hκ:Fintype.card κ ≤ k)
    (hφ:Fintype.card φ ≤ k)
    (hn:0 < n) (hnk:n ≤ k) (hL:ExpVec ι κ φ n s k) {p:ℕ} [Fact p.Prime] {z:ι → ℤ}
    {ρ:κ → MvPolynomial ι ℤ}
    {u:ℕ → φ → MvPolynomial ι ℤ} {N:ℝ} {y':PtsAux ι s (DepZM.constFam ι n s k) →
        PrSet ι κ φ s → ℤ}
    {len:sm6 (IhCases (PrSet ι κ φ s) (PtsAux ι s (DepZM.constFam ι n s k))) →
        sm6 (IhCases (PrSet ι κ φ s) (PtsAux ι s (DepZM.constFam ι n s k))) → ℝ}
    (hρ: ∀ c, (ρ c).totalDegree ≤ k ∧ (p:ℤ)^n ∣ eval z (ρ c))
    (hu: ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp:CardAbs.sz k < p) (hN:(CardAbs.sz k:ℝ) ≤ N) (hPowBd4:N^3 ≤ p)
    (hy:ZMOD5 p n y' (evalDep (s := s) (k := k) n z ρ u))
    (he:0 ≤ e) (completionE:(2*s+8)*e ≤ explBds12 k s)
    (rbA:(8*(k:ℝ)^4+2)^s*(32*k^4+1+1/explBds12 k s) ≤ CardAbs.sz k)
    (bGt:PrimesRk p (depth3 ι κ φ n s) N e (CardAbs.sz k) y' len) {x:ExpCarrier5 ι φ s k}
    {dp:PtsAux ι s (DepZM.constFam ι n s k) → PrSet ι κ φ s → ℝ} {dq:Fin s → φ → ℝ}
    (hdpAux: ∀ (i:Fin s) (f:φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (hMatBd:UnivFilter6 x dq)
    (hR:RulesSum3 (ptsFin ι κ φ n s k x) (elim55 e) len dp (2*e) (1/(CardAbs.sz k:ℕ)))
    {g:ℕ → φ → ℕ} {τ:ι → ℝ} {γ:ℕ → ℝ} (elimSym_2:ExpMaxLex x g τ γ) :
        NullSF n s k p z ρ u g τ γ := by
  intro F hF
  by_contra hNeA
  obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSF p _ τ γ _ _ s F hF hNeA
  have hk:1 ≤ k := hn.trans_le hnk
  have inlInr:0 < N :=
      lt_of_lt_of_le (by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)) hN
  have three:3*e ≤ explBds12 k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) completionE
  let i':Fin s := ⟨i, hi⟩
  have binLam := hkOneLeCast2 depDep3 ltLtLeUnfold4 sfSupMono
      supLeSupRight2
      supLeSupRight explBds66 ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' elimSym_2
    (fun c => (hρ c).1) hu hp hN hPowBd4 hy i' (fun _ => G) (fun _ => hG)
  have htRank:ev (PFC p) (depth3 ι κ φ n s) (wittVec2 p (PFC p) (y' (.inr (.inl i'))))
      (∏ _a:Fin (expBd51 k s (i'+1) N), sf20 (κ := κ) (φ := φ) (s := s) p n G)
          ≠ 0 := by
    rw [map_prod]
    simp only [sfVec p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Aux
  obtain ⟨-, ok, short, -⟩ := DepSmall.ruleHsize _
      ((cardH38 ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := bGt.lower (.inr (.inl i')) (univFilter5 κ i') _ (submPts κ n x i') _
      ⟨_, LengthLeEqMap2.inrMem2 i'⟩
    (mulLeElim (ι := ι) (B := DepZM.constFam ι n s k) he i').1 ok short htRank fun R
        hR => binLam R
      (rDep p _ (univFilter5 (ι := ι) (φ := φ) κ i') inlInr.le
          (three.trans (midFldBd3 hL.pos _)) hR).1
      (rDep p _ (univFilter5 (ι := ι) (φ := φ) κ i') inlInr.le
          (three.trans (midFldBd2 k s _)) hR).2
  exact low.not_gt (completionMid span hL hk hn hρ hu hp inlInr hy he completionE rbA bGt hdpAux hMatBd hR i')
/-- 构造PairwiseIsCoprime所需见证 -/
theorem leLtLtLe3 (span:ArFm) {J₀ J₁ Q:ℕ} (h₀:J₀ ≤ J₁)
    (h₁:(Q+1)*CardAbs.sz k ≤ J₁) (hι:Fintype.card ι ≤ k)
    (hκ:Fintype.card κ ≤ k)
    (hφ:Fintype.card φ ≤ k) (hn:0 < n) (hnk:n ≤ k) (hL:ExpVec ι κ φ n s k) (he:0 ≤ e)
    (completionE:(2*s+8)*e ≤ explBds12 k s) (rbA :
        (8*(k:ℝ)^4+2)^s*(32*k^4+1+1/explBds12 k s) ≤ CardAbs.sz k)
    (hF: ∀ x:ExpCarrier5 ι φ s k, (ptsFin ι κ φ n s k x).ArBd →
        (∀ l, (ptsFin ι κ φ n s k x).τ l ≤ 1) →
      RulesMax (ptsFin ι κ φ n s k x) (elim55 e) e →
          PrimeZMODCond2 (ptsFin ι κ φ n s k x) (elim55 e) e J₀ Q) :
    PairwiseIsCoprime ι κ φ n s k J₁ ((Q+1)*CardAbs.sz k) := by
  intro J pl w g τ γ M hJ₁ hτ hplAux hM hMJ
  have hJ0Aux:(J₀:ℝ) ≤ J := (Nat.cast_le.2 h₀).trans hJ₁
  have hJA:(((Q+1)*CardAbs.sz k:ℕ):ℝ) ≤ J := (Nat.cast_le.2 h₁).trans hJ₁
  have hs := hL.le
  have hk1Aux:1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := cardH38 ι κ φ n s k hι hκ hφ hn hnk hL
  have hLeTrans20:1 ≤ CardAbs.sz k := le_trans hk1Aux hk.le
  have hIdealEqBy:(0:ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hLeTrans20) hJA
  obtain ⟨x, hA, hG, -⟩ := oneLePow18 ι φ s k hι hφ hk1Aux hs g τ γ
      (fun j f => intHt (w j f)/J) hτ
    (fun j hj => ⟨fun f => ⟨((hplAux j hj).1 f).1,
        div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hplAux j hj).1 f).2.2.2]⟩, (hplAux j hj).2.2.1,
          (hplAux j hj).2.2.2⟩)
  have hM':intHt M ≤ ((ptsFin ι κ φ n s k x).k:ℝ)*J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  obtain ⟨q, hq, hMBd, hq2Aux, hallAux⟩ := hF x (hwf x) (facUnfold ι κ φ n s k x hk1Aux)
      (ptsFinElim hk1Aux he completionE x) J hJ0Aux M hM hM'
  refine ⟨q, hq, hMBd, hq2Aux, ?_⟩
  intro y ex ρ hyeAux hρ hQQ_2
  obtain ⟨p, hp, N, hHkillMvP, hkp, hkN, hPowBd4, hThree⟩ := hallAux _ _
    (hJA2 mulNonnegNonneg2 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex
        ρ x hJA hτ
      (fun j hj => ⟨(hplAux j hj).1, (hplAux j hj).2.1⟩) hMBd hyeAux (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, hHkillMvP, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq: ¬ (p:ℤ) ∣ q := fun h => hHkillMvP (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdivAux⟩ := GcdEqZeroIffDvd.aevalDvd ι κ φ n s k pl w y ex ρ q p z
    hp.out hpq (fun i => (hρ i).2) hQQ_2 hz
  obtain ⟨len, bGt, rules⟩ := hThree _ hrep
  exact completionBGt span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, hdivAux c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact hk1Aux) hkp hkN hPowBd4
        (fun _ _ => Int.ModEq.refl _) he completionE rbA bGt
    (dq := fun i f => intHt (w i f)/J) (fun _ _ => rfl) hG rules hA
end
/-- 以explBds12约束乘(2*s+8)的积 -/
theorem completionLeSz {k s:ℕ} (hk:1 ≤ k) (hs:s ≤ k):(2*s+8)*(1/(ar27 s k:ℝ)) ≤
    explBds12 k s := by
  have q := powLeMax k
  have h₁:(2*s+8)*15 ≤ (2*k+2)^2*(2*k+2)^4 :=
      Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂:4*(k^2+k) ≤ (2*k+2)^2 := by nlinarith
  have h₃:(12*k^4)^(s-1) ≤ ((2*k+2)^4)^s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h:(2*s+8)*(960*k^4*(k^2+k)*(12*k^4)^(s-1)) ≤ ar27 s k :=
    calc _ = (2*s+8)*15*(16*k^4)*(4*(k^2+k))*(12*k^4)^(s-1) := by
          generalize (12*k^4)^(s-1) = w
          ring
      _ ≤ (2*k+2)^2*(2*k+2)^4*(2*k+2)^4*(2*k +
          2)^2*((2*k+2)^4)^s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by
        rw [ar27, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4*s)]
  have pos:0 < 960*k^4*(k^2+k)*(12*k^4)^(s-1) := by positivity
  rw [pow95 k s hk, mul_one_div, div_le_div_iff₀
      (Nat.cast_pos.2 (by unfold ar27; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960*k^4*(k^2+k)*(12*k^4)^(s-1) = w at h
  exact_mod_cast h
set_option maxHeartbeats 600000 in
/-- 用towerSz2控制积 -/
theorem numNonneg {k:ℕ} (hk:1 ≤ k) (a s n:ℕ) :
    (8*(k:ℝ)^4+2)^s*(32*k^4+1+1/explBds12 k s) ≤
        RationalAbc.towerSz2 a s n k := by
  have q := powLeMax k
  have hX := powBd94 (s := s) hk le_rfl
  rw [pow95 k s hk, one_div_one_div]
  generalize 960*k^4*(k^2+k)*(12*k^4)^(s-1) = w at hX
  have h₁:(2*k+2)^4 ≤ (2*k+2)^(4*s+11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  have h₂:4*(2*k+2)^(4*s+11) ≤ (2*k+2)^(4*s+11+1) := by
    rw [pow_succ' _ (4*s+11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃:8*k^4+2 ≤ (2*k+2)^4 := by omega
  have h₄:32*k^4+1+w ≤ (2*k+2)^(4*s+11+1) := by
    generalize (2*k+2)^(4*s+11+1) = y at h₂
    generalize (2*k+2)^(4*s+11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h:(8*k^4+2)^s*(32*k^4+1+w) ≤
      RationalAbc.towerSz2 a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega)
        (le_trans (by omega) (Nat.le_add_left (10*(s+2)) _)))
  generalize RationalAbc.towerSz2 a s n k = R at h
  exact_mod_cast h
/-- 用cardLeAdd5推出PairwiseIsCoprime -/
theorem letTransLe2 (hS:WittVan.PrIsCl WittVan.arIneq) (ι κ φ:Type)
    [Fintype ι] [Fintype κ] [Fintype φ] {n s a k J₀ J₁ Q:ℕ} (hι:Fintype.card ι ≤ a)
    (hκ:Fintype.card κ ≤ a) (hφ:Fintype.card φ ≤ a) (ha:0 < a) (hak:a ≤ k) (hn:0 < n)
    (hnk:n ≤ k) (hs:s ≤ k) (h₀:J₀ ≤ J₁)
    (h₁:(Q+1)*RationalAbc.towerSz2 a s n k ≤ J₁)
    (hF: ∀ (T:FinRules) (maxE:T.V → ℝ), T.n = n → T.k =
        RationalAbc.towerSz2 a s n k → T.ArBd →
      (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ (2*s+3)*a → 4 ≤ ar27 s k →
      RulesMax T maxE (1/ar27 s k) → PrimeZMODCond2 T maxE (1/ar27 s k) J₀ Q) :
    PairwiseIsCoprime ι κ φ n s k J₁ ((Q+1)*RationalAbc.towerSz2 a s n
        k) := by
  let := facLeRight3.{0} a s n
  have hk:1 ≤ k := hn.trans_le hnk
  have largeAux:ExpVec ι κ φ n s k :=
    powLeRfl2 hι hκ hφ ha hak hn hnk hs
        (E := (4*s+14)*((2*s+3)*a*n)+10*(s+2)) rfl
      le_rfl (min_le_left (WittVan.arIneq (Fintype.card ι) n (expBd40 k s))
          (arTuple2 (Fintype.card ι) n (expBd40 k s)))
  have four:4 ≤ ar27 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2*k+2))
  refine leLtLtLe3 (prMin3 a s n hS) h₀ h₁ (hι.trans hak) (hκ.trans hak)
      (hφ.trans hak) hn hnk largeAux
    (by positivity) (completionLeSz hk hs) (numNonneg hk a s n)
    fun x wf hτ sp => hF _ _ rfl rfl wf hτ ?_ four sp
  show Fintype.card (PrSet ι κ φ s) ≤ _
  exact cardLeAdd5 hι hκ hφ ha
/-- 由hTn推得letLarge -/
theorem letLarge:AbcAt := fun hS _ hF ι κ φ _ _ _ _ _ _ _ hι hκ hφ ha hak hn hnk hs =>
  letTransLe2 hS ι κ φ hι hκ hφ ha hak hn hnk hs
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))) le_rfl
    fun T maxE hTn ncard5 wf hτ hc hE sp => by simpa only [hTn, ncard5] using hF T maxE _ _ wf hτ hc hE sp
end ExpBd.AtomDep2
end
end

/- P.M18100 -/
section
namespace ExpBd.DependsRenaming
/-- 构造SmEquiv12所需见证 -/
theorem lawMass (hV:SmDisjoint) (hW:MaxCard2) (hR :
    SADifferentiable.DistM):Sm44 :=
  ⟨disjointRight2, lawLoc, subMass2, sgEquiv16 hR, logLtLtLe hR, expBd75,
    exDisjointRenaming hV, leRflMod hW, hBCard3 hV, hyHB3 hR, sm35, huBd,
    sm9 hW, resAct2⟩
end ExpBd.DependsRenaming
end

/- P.M40161 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
namespace LevelLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n}
  {σ:Type} [Fintype σ] [DecidableEq σ]
/-- 推出SADifferentiable.SmSm2 -/
private theorem level18:SADifferentiable.SmSm2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := SADifferentiable.leRflPrimes; exact h
/-- 推出SADifferentiable.SgLoc3 -/
private theorem level14:SADifferentiable.SgLoc3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      SADifferentiable.leRflPrimes; exact h
/-- 推出SADifferentiable.SmPrimesSm -/
private theorem level13:SADifferentiable.SmPrimesSm := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      SADifferentiable.leRflPrimes; exact h
/-- 推出SADifferentiable.ExpBd10 -/
private theorem level17:SADifferentiable.ExpBd10 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := SADifferentiable.leRflPrimes; exact h
/-- 推出SADifferentiable.SmRange2 -/
private theorem level19:SADifferentiable.SmRange2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      SADifferentiable.leRflPrimes
  exact h
/-- 推出SADifferentiable.Sm64 -/
private theorem sm59:SADifferentiable.Sm64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    SADifferentiable.leRflPrimes
  exact h
/-- 推出SADifferentiable.Sm63 -/
private theorem sm44:SADifferentiable.Sm63 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    SADifferentiable.leRflPrimes
  exact h
/-- 推出SADifferentiable.SmM5 -/
private theorem smM6:SADifferentiable.SmM5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    SADifferentiable.leRflPrimes
  exact h
/-- 推出SADifferentiable.SmM6 -/
private theorem smM4:SADifferentiable.SmM6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    SADifferentiable.leRflPrimes
  exact h
/-- 推出SADifferentiable.SmM7 -/
private theorem smM5:SADifferentiable.SmM7 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h, -⟩ := SADifferentiable.leRflPrimes
  exact h
/-- 推出SADifferentiable.SmExp6 -/
private theorem level15:SADifferentiable.SmExp6 :=
    SADifferentiable.leRflPrimes.1
/-- 推出DependsRenaming.PrimesPrimes -/
private theorem level16:DependsRenaming.PrimesPrimes := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := DependsRenaming.lawMass smMes maxCard
      SADifferentiable.leRflPrimes; exact h
/-- 构造fam5的见证 -/
private theorem fam5 {S:PrLog d n} {Z:σ → sm63} {p p' m:ℝ} (hZImpl :
    SADifferentiable.AddIsOpenIsOpenAnalytic S Z p m)
    (hp:p ≤ p'):SADifferentiable.AddIsOpenIsOpenAnalytic S Z p' m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, primesH5, -⟩ :=
    smMes
  obtain ⟨B, hB, hW⟩ := hZImpl
  exact ⟨B, hB, fun P hP logHt8 => (hW P hP logHt8).imp fun E hE => primesH5 _ Z E p p' hE hp⟩
/-- 构造elim147的见证 -/
private theorem elim147 {S:PrLog d n} {Z:σ → sm63} {p m:ℝ} (hZImpl :
    SADifferentiable.AddIsOpenIsOpenAnalytic S Z p m)
    (hL: ∀ α, Loc (Z α)) (g:sgEquiv):SADifferentiable.AddIsOpenIsOpenAnalytic S (sm91 g Z) p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hZAux, -⟩ := smMes
  obtain ⟨B, hB, hW⟩ := hZImpl
  exact ⟨B, hB, fun P hP logHt8 => (hW P hP logHt8).elim fun E hE => ⟨_, hZAux _ Z E p hE hL g⟩⟩
/-- 构造impHZ的见证 -/
private theorem impHZ {S:PrLog d n} {Z Z':σ → sm63} {p m π:ℝ} (hZImpl :
    SADifferentiable.AddIsOpenIsOpenAnalytic S Z p m)
    (hZ':ExpBdH Z Z' π):SADifferentiable.AddIsOpenIsOpenAnalytic S Z' (p+π) m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, oneInfty2, -⟩ := smMes
  obtain ⟨B, hB, hW⟩ := hZImpl
  exact ⟨B, hB, fun P hP logHt8 => (hW P hP logHt8).imp fun E hE => oneInfty2 _ Z Z' E p π hE hZ'⟩
/-- 由smul_zero推得lamSmul -/
private theorem lamSmul (S:PrLog d n) (Z:σ → sm63) (p m:ℝ) (hm:0 ≤ m) :
    SADifferentiable.ExpBd2 S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.lam16 P hP).smul E 0 0 hE.1
  simp only [smul_zero, RMA.zero_smul'] at hζ
  have hr := AGG.resE P (0:ℝ≥0) (0:A.M.F)
  simp only [RMA.zero_smul'] at hr
  simp [hζ, hr]
/-- 推出K.LevelH Z a y e' i' c' -/
theorem LevelH.mono (h:K.AddLevel) {Z:σ → sm63} {a:σ × Fin n → ℝ≥0} {y:A.M.F}
    {e e':ℝ} {i i' c c':ℕ} (hy:K.LevelH Z a y e i c) (he:e ≤ e') (hi:i' ≤ i)
    (hc:c ≤ c'):K.LevelH Z a y e' i' c' :=
  ⟨hy.1.mono h hc, level18 _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.arithmeticOrder.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.valNonneg10)⟩
/-- 构造K.LevelH所需见证 -/
theorem LevelH.smul (h:K.AddLevel) {Z:σ → sm63} {a:σ × Fin n → ℝ≥0} {y:A.M.F}
    {e:ℝ} {i c:ℕ} (g:sgEquiv) (hZImpl: ∀ α, Loc (Z α)) (hy:K.LevelH Z a y e i c) :
    K.LevelH (sm91 g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, level14 _ _ _ _ _ _ _ g hy.2 (level17 K.level a).1 hZImpl⟩
/-- 改写得K.LevelH Z' a y e i c -/
theorem LevelH.valEMem (_h:K.AddLevel) {Z Z':σ → sm63} {a:σ × Fin n → ℝ≥0}
    {y:A.M.F} {e:ℝ} {i c:ℕ} (hZImpl:ExpBdH Z Z' K.π) (hy:K.LevelH Z a y e (i+1) c) :
    K.LevelH Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := level13 _ _ _ _ _ _ _ Z' K.π hy.2 hZImpl
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'
/-- 线性组合传递K.LevelH条件 -/
theorem LevelH.succBoxMem (h:K.AddLevel) {Z:σ → sm63} {a b:σ × Fin n → ℝ≥0}
    {y y':A.M.F} {e e':ℝ} {i c c':ℕ} (hy:K.LevelH Z a y e i c)
    (hy':K.LevelH Z b y' e' i c') (hc:c+c' ≤ K.Q^60) :
    K.LevelH Z (a+b) (APF.RMA.box y y') (e+e'+1) i (c+c'+1) := by
  have hlowAux := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have hLow3 := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.succBoxMem h hy'.1 hc, level18 _ _ _ _ _ _ _ _ _ _
    (sm59 _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 hlowAux hLow3) ?_ le_rfl ?_⟩
  · linarith [h.levelLeOne2]
  · push_cast
    linarith [h.lamBinEnt2.2.1]
/-- 由单调性传递K.LevelH条件 -/
theorem LevelH.valLeSz (h:K.AddLevel) {Z:σ → sm63} {a:σ × Fin n → ℝ≥0} {y:A.M.F}
    {e:ℝ} {i c:ℕ} (N:ℕ) (hy:K.LevelH Z a y e i c) :
    K.LevelH Z ((N:ℝ≥0) • a) ((N:ℝ≥0) • y) (N*e) i ((N+1)*c) := by
  have hrep := sm44 _ _ _ _ _ _ _ (N:ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.valLeSz h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    level18 _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.valNonneg10
  push_cast
  linarith
/-- 改写传递K.LevelH条件 -/
theorem LevelH.levelGeMul (h:K.AddLevel) {Z:σ → sm63} {a:σ × Fin n → ℝ≥0}
    {y:A.M.F} {e:ℝ} {i:ℕ} (hs:K.SuppMonomial5 y) (hy:K.LevelH Z a y e i 1) :
    K.LevelH Z ((K.k:ℝ≥0) • a) ((K.k:ℝ≥0) • y) (K.k*e) i 1 := by
  have hrep := sm44 _ _ _ _ _ _ _ (K.k:ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.smulMonoGe h hy.1.1, hrep⟩
/-- 化简得K.LevelH Z 0 0 0 i 0 -/
theorem levelH (h:K.AddLevel) (Z:σ → sm63) (i:ℕ):K.LevelH Z 0 0 0 i 0 :=
  ⟨evalIffZeroMul h, lamSmul _ _ _ _ (by simp)⟩
/-- 逐点得K.LevelH Z a y e i c -/
theorem LevelH.renameHom (_h:K.AddLevel) {τ:Type} [Fintype τ] [DecidableEq τ] {f:τ → σ}
    {Z:σ → sm63} {a:σ × Fin n → ℝ≥0} {b:τ × Fin n → ℝ≥0} {y:A.M.F} {e:ℝ} {i c:ℕ}
    (hf:Function.Injective f) (hab: ∀ β j, a (f β, j) = b (β, j))
    (ha: ∀ x, x.1 ∉ Set.range f → a x = 0) (hy:K.LevelH (Z ∘ f) b y e i c) :
    K.LevelH Z a y e i c := by
  have hb:(fun x:τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, level19 _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change SADifferentiable.ExpBd2 K.level (Z ∘ f)
      (fun x:τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2
/-- 按定义证明levelA -/
theorem LevelH.levelA (_h:K.AddLevel) {Z:σ → sm63} {a:σ × Fin n → ℝ≥0} {y:A.M.F}
    {e:ℝ} {i c:ℕ} (hy:K.LevelH Z a y e i c) :
    DependsRenaming.NatDeg2 K.level Z y e (i*K.π) (c*K.μ) := by
  have hs := level16 K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (level17 K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs
/-- 由powBd37推得level3 -/
theorem level3 (h:K.AddLevel) {Z Z':σ → sm63} {z:σ → ℝ} (g:sgEquiv)
    (hZImpl:LocMes4 Z z 0) (hz: ∀ α, K.real15 ≤ z α) (hcard:Fintype.card σ ≤ K.Q^15) :
    SADifferentiable.AddIsOpenIsOpenAnalytic K.level Z K.π 0 ∧ SADifferentiable.AddIsOpenIsOpenAnalytic K.level Z (10*K.π) 0 ∧
      (ExpBdH (sm91 g Z) Z' K.π → SADifferentiable.AddIsOpenIsOpenAnalytic K.level Z' (10*K.π) 0) := by
  have hsum: ∑ α, 2*Real.exp (n*K.level.real18-z α) ≤ K.π := calc
    _ ≤ ∑ _α:σ, 2*Real.exp (n*K.level.real18-K.real15) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ*(2*Real.exp (n*K.level.real18-K.real15)) := by simp
    _ ≤ 100*(K.Q:ℝ)^15*Real.exp (n*K.level.real18-K.real15) := by
        have hc:(Fintype.card σ:ℝ) ≤ (K.Q:ℝ)^15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n*K.level.real18-K.real15), h.powBd3 15]
    _ ≤ (K.Q:ℝ)^60*Real.exp (n*K.level.real18-K.real15) := by
        gcongr; exact h.powBd37 (by norm_num)
    _ ≤ K.π := h.arithmeticOrder.2.2
  have hπ := h.arithmeticOrder.1
  have h₁:SADifferentiable.AddIsOpenIsOpenAnalytic K.level Z K.π 0 := fam5 (level15 K.level Z z 0
      hZImpl) (by linarith)
  exact ⟨h₁, fam5 h₁ (by linarith),
    fun hZ' => fam5 (impHZ (elim147 h₁ hZImpl.1 g) hZ') (by linarith)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- 由xLtLevel推得distLevel -/
theorem LevelH.distLevel (h:K.AddLevel) {Z:σ → sm63} {a b:σ × Fin n → ℝ≥0}
    {y y':A.M.F} {e e':ℝ} {i i' c c':ℕ} (hZImpl:SADifferentiable.AddIsOpenIsOpenAnalytic K.level Z (10*K.π) 0)
    (hy:K.LevelH Z a y e i c) (hy':K.LevelH Z b y' e' i' c') (hi:10 ≤ i)
    (hi':10 ≤ i') (hc:c+c' ≤ K.Q^59) :
    |dist y y'-SADifferentiable.extIffA K.level a b| ≤ e+e'+1 ∧
      |cPair y.negShift y'.negShift-SADifferentiable.extIff2 K.level (fun x => (a x:ℝ)) fun x => (b x:ℝ)| ≤
        e*SADifferentiable.extIffA K.level b 0+e'*(SADifferentiable.extIffA K.level a 0+2 *
            e)+1 ∧
      |radius y.negShift-SADifferentiable.extIffA K.level a 0| ≤ e ∧ |y.mom1| ≤ e ∧
          SADifferentiable.extIffA K.level a a = 0 := by
  have hμ := h.valNonneg10
  have hPowEqLeTrans_18:c+c' ≤ K.Q^60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.hLe_4]) (by norm_num))
  have hAddLeFoldl:(c:ℝ)*K.μ+c'*K.μ+0+K.level.rootAck2 < K.level.idealNeZero.card := by
    refine h.xLtLevel ?_
    have hcrAux:((c+c':ℕ):ℝ) ≤ (K.Q:ℝ)^59 := by exact_mod_cast hc
    have hQ := h.powBd37 (i := 59) (j := 60) (by norm_num)
    push_cast at hcrAux
    nlinarith [h.lamBinEnt2.2.1, h.powBd51 59]
  have hLevelEqBy_4:(c:ℝ)*K.μ+0 < K.level.idealNeZero.card := by
    nlinarith [h.lamBinEnt2.1, c'.cast_nonneg (α := ℝ)]
  have hLevelEqBy_3:(c':ℝ)*K.μ+0 < K.level.idealNeZero.card := by
    nlinarith [h.lamBinEnt2.1, c.cast_nonneg (α := ℝ)]
  have hlowAux := hy.1.low h ((Nat.le_add_right c c').trans hPowEqLeTrans_18)
  have hLow3 := hy'.1.low h ((Nat.le_add_left c' c).trans hPowEqLeTrans_18)
  have hp: ∀ j:ℕ, 10 ≤ j → 10*K.π ≤ j*K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.arithmeticOrder.1.le
  have r:SADifferentiable.ExpBd2 K.level Z a y e (10*K.π) (c*K.μ) :=
    level18 _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r':SADifferentiable.ExpBd2 K.level Z b y' e' (10*K.π) (c'*K.μ) :=
    level18 _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := smM6 _ _ _ _ _ _ _ _ _ _ _ _ r r' hlowAux hLow3 hZImpl hAddLeFoldl
  have hI := smM5 _ _ _ _ _ _ _ _ _ _ _ _ r r' hlowAux hLow3 hZImpl hAddLeFoldl
  have hN := smM4 _ _ _ _ _ _ _ _ r hZImpl hLevelEqBy_4
  have hN' := smM4 _ _ _ _ _ _ _ _ r' hZImpl hLevelEqBy_3
  have htrAux := h.levelLeOne2
  have hLevelEqSqrtNonneg:0 ≤ K.level.dim2 := Real.sqrt_nonneg _
  have heAux:0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny:radius y ≤ SADifferentiable.extIffA K.level a 0+e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans
      (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [SADifferentiable.extIffA, SADifferentiable.extIff2]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny heAux]
end LevelLevel
end ExpBd.PrLevels
end
end
