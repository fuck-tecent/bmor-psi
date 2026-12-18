import Conjectures.Goldbach.AlreadRationalRadical.OrderedCoordinateCounts
import Conjectures.Goldbach.AlreadRationalRadical.LabelledElimination
import Conjectures.Goldbach.AlreadRationalRadical.SymmetricTensorReindexing

/-! 研究带标记矩阵测试在分组变换下的保持性，比较有限近似中的取值。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M44056 -/
section
namespace APF.DCB.PrP11
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛:MatSrc}
/-- 用幂律，把card值写成二的幂 -/
lemma card56:card 𝓛.srMvP = 2^(card 𝓛.matSm*2^𝓛.l*2^𝓛.T) := by
  simp [pow_mul]
/-- 用幂律，把card值写成二的幂 -/
lemma card55:card 𝓛.sa8 = 2^((𝓛.k₀+card 𝓛.matSm4*2^(𝓛.l+1))*2^𝓛.T) := by
  simp [pow_mul]
/-- 用2的幂控制idealEqLog -/
lemma smLeCard2 {D toSm3:ℕ} {E:(𝓛.sm38 → F) → sm3} (hE: ∀ z, idealEqLog D (E z) ≤ 2^toSm3) (x:zMod 𝓛.T → 𝓛.monEnd2 → F) :
    idealEqLog D (𝓛.oneLeVal (sm98 E) x) ≤ 2^(card 𝓛.TwoNeg*(card 𝓛.sm25*2^(𝓛.l+1)+toSm3)*2^𝓛.T) := by
  have hc:card (zMod 𝓛.T → (𝓛.TwoNeg × 𝓛.sm25) × zMod (𝓛.l+1) → F) ≤
      2^(card 𝓛.TwoNeg*card 𝓛.sm25*2^(𝓛.l+1)*2^𝓛.T) := by simp [pow_mul]
  refine powBd145 (sumLePow5 hc fun sl => mulLePow9 (a := 0) (powBd213 (SignExacts.adjTop _))
    (mulLePow9 (a := 0) (powBd213 (SignExacts.adjTop _))
      (prodLeCard3 fun g => prodLeCard3 fun j => hE _))) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  ring
/-- 验证sm98满足CoeffSupp -/
lemma smAux273 {i:ℕ} {E:(𝓛.sm38 → F) → sm3} (hE: ∀ z, CoeffSupp 0 i (E z)) (x:zMod 𝓛.T → 𝓛.monEnd2 → F) :
    CoeffSupp 0 i (𝓛.oneLeVal (sm98 E) x) :=
  CoeffSupp.mprA fun _ _ => (SignExacts.adjTop _).epA.mul ((SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun _ _ => CoeffSupp.inlMemInr fun _ _ => hE _))
/-- 定义TSmul -/
abbrev TSmul (𝓛:MatSrc) :=
  Fin (𝓛.H+1) → (zMod 𝓛.T → 𝓛.monEnd2 → F) → (zMod 𝓛.T → 𝓛.saValSr → F) → (zMod 𝓛.T → 𝓛.saValSr → F) → sm3
variable {x:ℕ} (P:GoodSrc 𝓛 x) (w:zMod 𝓛.T × Fin 𝓛.mat10 → sm6 (𝓛.l+1)) (h:ℕ)
/-- 用积定义sm387 -/
def sm387 (γ:𝓛.sa8) (x s:𝓛.srMvP):sm3 := range5 h*(adjTop (P.good fun g k => γ g (.inl k)) *
  ((P.cardBd3 fun g k => γ g (.inl k)).sm168 γ w*(P.cardBd3 fun g k => γ g (.inl k)).sm164 0 γ x s))
/-- 用sm164定义sm467 -/
def sm467 (γ:𝓛.sa8) (x s:𝓛.srMvP):sm3 := (P.cardBd3 fun g k => γ g (.inl k)).sm164 1 γ x s
/-- 将积写作evNIdl值 -/
lemma rangeEqSm (saMat:TSmul 𝓛) (xl ofRealMulVec:𝓛.srMvP):range5 h*P.natDeg w saMat xl ofRealMulVec =
    evNIdl 𝓛.toFunAbove (sm387 P w h) (sm467 P) (fun c z => saMat c ((P.cardBd3 fun g k => z.1 g (.inl k)).comapIffVal c z)) xl ofRealMulVec :=
  saMatE ..
/-- 推出SignExacts (sm467 P γ x s) -/
lemma sm423 (γ:𝓛.sa8) (x s:𝓛.srMvP):SignExacts (sm467 P γ x s) := SignExacts.adjTop _
/-- 由单调性验证CoeffSupp -/
lemma sm382 {i:ℕ} (hi:1 ≤ i) (γ:𝓛.sa8) (x s:𝓛.srMvP):CoeffSupp 0 i (sm387 P w h γ x s) :=
  ((range29 h).mono le_rfl hi).mul ((SignExacts.adjTop _).mul ((SignExacts.adjTop _).mul (SignExacts.adjTop _))).epA
/-- 用2^m控制idealEqLog -/
lemma smLePow13 {D m:ℕ} (hD:0 < D) (hm:h/D+1 ≤ m) (γ:𝓛.sa8) (x s:𝓛.srMvP) :
    idealEqLog D (sm387 P w h γ x s) ≤ 2^m :=
  mulLePow22 (powBd145 (rangeLePow hD h) hm) ((SignExacts.adjTop _).mul ((SignExacts.adjTop _).mul (SignExacts.adjTop _)))
variable {frameA:Frame} {i k c m g r:ℕ} {saMat submoduleSubalgebraMatrix_2:TSmul 𝓛}
/-- 用matZBd推出SuccH -/
lemma frameGt3 (H: ∀ j, SmSpan3 frameA h (i+j.1*k) k c (saMat j) (submoduleSubalgebraMatrix_2 j)) (hi:1 ≤ i) (hr:i+(𝓛.H+1)*k ≤ r)
    (e: ∀ j z a b, CoeffSupp 0 i (saMat j z a b)) (e': ∀ j z a b, CoeffSupp 0 (i+j.1*k+k) (submoduleSubalgebraMatrix_2 j z a b))
    (n: ∀ j z a b, idealEqLog frameA.D (saMat j z a b) ≤ 2^m) (n': ∀ j z a b, idealEqLog frameA.D (submoduleSubalgebraMatrix_2 j z a b) ≤ 2^m)
    (hm:h/frameA.D+1 ≤ m) (hΓ:card 𝓛.sa8 ≤ 2^g) (hS:card 𝓛.srMvP ≤ 2^g) (hc:(𝓛.H+3)*(g+m) ≤ c) :
    SuccH frameA.s h ((𝓛.H+1)*k) (((𝓛.H+1)*k:ℕ)*(frameA.ρ h r*card 𝓛.sa8*card 𝓛.srMvP/2^frameA.Δ))
      (fun xl ofRealMulVec => comapBd frameA.H i (range5 h*P.natDeg w saMat xl ofRealMulVec))
      fun xl ofRealMulVec => comapBd frameA.H (i+(𝓛.H+1)*k) (range5 h*P.natDeg w submoduleSubalgebraMatrix_2 xl ofRealMulVec) := by
  simp only [rangeEqSm]
  obtain ⟨TrdegOverCondition, d1, d2⟩ := frameGt6 𝓛.toFunAbove (sm387 P w h) (sm467 P) _ _
    (fun j => frameGt5 (H j) fun z:𝓛.sa8 × 𝓛.saMatSm × 𝓛.saMatSm => (P.cardBd3 fun g k => z.1 g (.inl k)).comapIffVal j z)
    (sm382 P w h hi) (fun _ _ _ => (sm423 ..).epA) (fun _ _ _ _ => e _ _ _ _)
    (fun _ _ _ _ => (e' _ _ _ _).mono le_rfl (le_of_eq (by ring))) (smLePow13 P w h frameA.valuePos_26 hm)
    (fun _ _ _ => powBd213 (sm423 ..)) (fun _ _ _ _ => n _ _ _ _) (fun _ _ _ _ => n' _ _ _ _) hΓ hS hc
  refine ⟨TrdegOverCondition, d1.trans ?_, d2⟩
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, Nat.cast_mul]
  gcongr
  exact matZBd frameA h hr
/-- 用trunc推出CoreH -/
lemma coreFrame (hi:1 ≤ i) (e: ∀ j z a b, CoeffSupp 0 i (saMat j z a b)) (n: ∀ j z a b, idealEqLog frameA.D (saMat j z a b) ≤ 2^m)
    (hm:h/frameA.D+1 ≤ m) (hΓ:card 𝓛.sa8 ≤ 2^g) (hS:card 𝓛.srMvP ≤ 2^g)
    (hc:(𝓛.H+3)*(g+m)+frameA.s ≤ frameA.H i) (xl ofRealMulVec:𝓛.srMvP) :
    CoreH (1/2^frameA.s) (comapBd frameA.H i (range5 h*P.natDeg w saMat xl ofRealMulVec))
      (comapBd frameA.H (i+1) (range5 h*P.natDeg w saMat xl ofRealMulVec)) := by
  rw [rangeEqSm]
  exact trunc ((saMat4 _ (sm382 P w h hi) (fun _ _ _ => (sm423 ..).epA) (fun _ _ _ _ => e _ _ _ _)
    xl ofRealMulVec).mono le_rfl i.le_succ) (saLePow _ (smLePow13 P w h frameA.valuePos_26 hm)
    (fun _ _ _ => powBd213 (sm423 ..)) (fun _ _ _ _ => n _ _ _ _) hΓ hS xl ofRealMulVec) hc
end
end APF.DCB.PrP11
end

/- P.M36728 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.FlatRec
variable {I I':Finset BinIdx} {x x':PathP BinIdx} {j m n:ℕ} {E:Finset ℝ} {R δ:ℝ}
/-- 用数乘定义cProps8 -/
def cProps8 (g:Fin m → Equiv.Perm (Fin (2^j)) × Equiv.Perm (Fin (2^j))) (c:Fin m) (ω:DyadSample (I ∪ I') j) :
    DyadSample I j × DyadSample I' j :=
  ((g c).1 • ω.restrict subset_union_left, (g c).2 • ω.restrict subset_union_right)
variable {g:Fin m → Equiv.Perm (Fin (2^j)) × Equiv.Perm (Fin (2^j))}
/-- 用外延性证cProps8为单射 -/
theorem injProps2 (c:Fin m):Function.Injective (cProps8 g c:DyadSample (I ∪ I') j → _) := fun _ _ h =>
  DyadSample.inj25 subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))
/-- 用ω.lab Y=ω'.lab Y刻画lab -/
private theorem labIff2 (σ:Equiv.Perm (Fin (2^j))) (Y:SampPart BinIdx) (ω ω':DyadSample I j) :
    (σ • ω).lab Y = (σ • ω').lab Y ↔ ω.lab Y = ω'.lab Y := by
  rw [DyadSample.lab9, DyadSample.lab9]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩
/-- 改写证ω.lab的等价判据 -/
theorem labIff4 (hx:TagH I x) (hx':TagH I' x') {e:ℝ} (he:0 < e) (c:Fin m) (ω ω':DyadSample (I ∪ I') j) :
    ω.lab (x.add x' e) = ω'.lab (x.add x' e) ↔ (cProps8 g c ω).1.lab (x e) = (cProps8 g c ω').1.lab (x e) ∧
      (cProps8 g c ω).2.lab (x' e) = (cProps8 g c ω').2.lab (x' e) := by
  rw [iteEqRightNotGeEq2 he, DyadSample.labIffBd subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (labIff2 _ _ _ _).symm (labIff2 _ _ _ _).symm
/-- 定义weierstrassPE -/
def weierstrassPE (E:Finset ℝ) (j:ℕ) (e:E):EuPl := !₂[e*derivW j, 0]
/-- 要求SignVec含on及hcovA -/
structure SignVec (I I':Finset BinIdx) (E:Finset ℝ) (x x':PathP BinIdx):Prop where
  on:TagH I x
  hcovA:TagH I' x'
  sub:single5 x ⊆ E
  sub':single5 x' ⊆ E
  sub_add:single5 (x.add x') ⊆ E
/-- 验证高斯模型的SuccH -/
private theorem mulLeNonnegRightPos (hx:x.FSF) (hE: ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    SuccH (R*derivW j) (cProps3 I j x E) (cmFld2 I j x) :=
  exLabProps hx (single16 hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (valPos10 j).le
/-- 用R*derivW j控制idealMem -/
private theorem idealLeMul2 (hR:0 ≤ R) (hE: ∀ e ∈ E, e ∈ Set.Ioc 0 R):(cProps3 I j x E).idealMem ≤ R*derivW j :=
  mulBd110 hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2
/-- 用R*derivW j控制idealMem -/
private theorem idealLeMul (hR:0 ≤ R) (hE: ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((cProps3 I j x E).mul (cProps3 I' j x' E)).idealMem ≤ R*derivW j :=
  (mvMat.max4 _ _).trans_le (max_le (idealLeMul2 hR hE) (idealLeMul2 hR hE))
/-- 构造ElimIdealMem所需见证 -/
private theorem subLeRfl (h:SignVec I I' E x x') (hR:0 ≤ R) (hE: ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ:(DyadSample I j × DyadSample I' j) × Fin n → DyadSample (I ∪ I') j × Fin m} (hφ:Function.Injective φ)
    (hg: ∀ β, cProps8 g (φ β).2 (φ β).1 = β.1)
    (hδ: |ioiUniv (x.add x') (I ∪ I') j-(ioiUniv x I j+ioiUniv x' I' j)| ≤ δ) (c:ℝ) :
    ElimIdealMem φ (Fin m) (weierstrassPE E j) δ (R*derivW j) (((cmFld2 I j x).mul (cmFld2 I' j x')).up c)
      ((cmFld2 (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((detEvalNe h.sub).mul (detEvalNe h.sub')).up le_rfl, ?_,
    (mulLeNonnegRightPos (h.on.add h.hcovA).1.1 hE).up c, idealLeMul hR hE, idealLeMul2 (x := x.add x') (I := I ∪ I') hR hE⟩
  refine elimH7 hφ (fun β => (φ β).2) _ (((recGt2 _ _ _ _).mul (recGt2 _ _ _ _)).up c)
    ((recGt2 _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key: ∀ (e:E) β β', (φ β).2 = (φ β').2 → (φ β).1.lab (x.add x' e) = (φ β').1.lab (x.add x' e) →
        β.1.1.lab (x e) = β'.1.1.lab (x e) ∧ β.1.2.lab (x' e) = β'.1.2.lab (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (labIff4 h.on h.hcovA (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -ioiUniv x I j + -ioiUniv x' I' j+c ≤ -ioiUniv (x.add x') (I ∪ I') j+c+δ
    linarith [(abs_le.1 hδ).2]
/-- 用inl推出ElimIdealMem -/
private theorem subAddLeRfl (h:SignVec I I' E x x') (hR:0 ≤ R) (hE: ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ:DyadSample (I ∪ I') j × Fin m → (DyadSample I j × DyadSample I' j) × Fin n} (hφ:Function.Injective φ)
    (hg: ∀ β, (φ β).1 = cProps8 g β.2 β.1)
    (hδ: |ioiUniv (x.add x') (I ∪ I') j-(ioiUniv x I j+ioiUniv x' I' j)| ≤ δ) (c:ℝ) :
    ElimIdealMem φ (Fin m) (weierstrassPE E j) δ (R*derivW j) ((cmFld2 (I ∪ I') j (x.add x')).up c)
      (((cmFld2 I j x).mul (cmFld2 I' j x')).up c) := by
  refine ⟨_, _, (detEvalNe h.sub_add).up le_rfl, ?_,
    ((mulLeNonnegRightPos h.on.1.1 hE).mul (mulLeNonnegRightPos h.hcovA.1.1 hE)).up c, idealLeMul2 (x := x.add x') (I := I ∪ I') hR hE,
    idealLeMul hR hE⟩
  refine elimH7 hφ (fun β => β.2) _ ((recGt2 _ _ _ _).up c)
    (((recGt2 _ _ _ _).mul (recGt2 _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (labIff4 (g := g) h.on h.hcovA (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -ioiUniv (x.add x') (I ∪ I') j+c ≤ -ioiUniv x I j + -ioiUniv x' I' j+c+δ
    linarith [(abs_le.1 hδ).1]
/-- 选取有限集控制两项之差 -/
private theorem addBd368 (hd:Disjoint I I') {ι:Type} [Fintype ι] (z:ι → PathP BinIdx × PathP BinIdx)
    (hz: ∀ i, TagH I (z i).1 ∧ TagH I' (z i).2): ∃ (E:Finset ℝ) (R C:ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, SignVec I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |ioiUniv ((z i).1.add (z i).2) (I ∪ I') j -
        (ioiUniv (z i).1 I j+ioiUniv (z i).2 I' j)| ≤ C*(derivW j*(j+1)) := by
  choose C hC using fun i => unionBd hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => single5 (z i).1 ∪ single5 (z i).2 ∪ single5 ((z i).1.add (z i).2)
  have sub: ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => single5 (z i).1 ∪ single5 (z i).2 ∪ single5 ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact ePosA hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e:ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := valPos10 j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)
/-- 用Real.log c控制对数 -/
private theorem logBd45 {a b c:ℝ} (ha:0 < a) (hb:0 < b) (h:a ≤ c*b) :
    Real.log a-Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)
/-- 线性组合得Real.log m≤C*(j+1) -/
private theorem logLeAdd7 {m C j:ℕ} (hm:0 < m) (h:m ≤ (2^j)^C) :
    Real.log m ≤ C*(j+1) := by
  have h₁:Real.log m ≤ Real.log ((2^j)^C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂:Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]
/-- 环化简证最终满足指数条件 -/
private theorem suppBd4 {η:ℝ} (hη:1 < η) {f:ℕ → ℝ} (hf:Tendsto f atTop (𝓝 1)) (C R C' L:ℝ) :
    ∀ᶠ j:ℕ in atTop, Real.exp (Real.log (f j)+2*(C*(derivW j*(j+1))) +
      2*Real.pi*(R*derivW j)*(C'*(j+1))+14*(R*derivW j)*L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (tendstoGtTop48.const_mul (2*C))).add
    (tendstoGtTop48.const_mul (2*Real.pi*R*C'))).add (tendstoTop2.const_mul (14*R*L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj
/-- 化简得∀ᶠ j in atTop,let P -/
theorem atTopA2 (F:Flat) (hd:Disjoint I I') {ι κ:Type} [Fintype ι] [Fintype κ]
    (b:κ → Tag (PathP BinIdx × PathP BinIdx)) (a:ι → Tag (PathP BinIdx × PathP BinIdx)) (m:Matrix κ ι ℚ)
    (hb: ∀ k, TagH I (b k).c.1 ∧ TagH I' (b k).c.2) (ha: ∀ i, TagH I (a i).c.1 ∧ TagH I' (a i).c.2) {η:ℝ}
    (hη:1 < η): ∀ᶠ j in atTop,
    let P := (adjE 1 (fun k => (cmFld2 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (cmFld2 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (adjE 1 (fun k => ((cmFld2 I j (b k).c.1).mul (cmFld2 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((cmFld2 I j (a i).c.1).mul (cmFld2 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η*Q ∧ Q ≤ η*P := by
  classical
  obtain ⟨E, R, C, hR, hE, elimSym_2⟩ := addBd368 hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := equivLtCard (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have mulReal:Tendsto (fun j:ℕ => (1/2^j:ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have f₁:Tendsto (fun j:ℕ => (1+1/2^j:ℝ)) atTop (𝓝 1) := by simpa using mulReal.const_add 1
  have f₂:Tendsto (fun j:ℕ => (1-1/2^j:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (mulReal.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι)+Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I')+1), suppBd4 hη f₁ C R C' L,
    suppBd4 hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj': #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := DyadSample.nonempPushforward hj'
  have := DyadSample.nonempPushforward ((card_le_card subset_union_left).trans hj')
  have := DyadSample.nonempPushforward ((card_le_card subset_union_right).trans hj')
  let S:DyadSample I j × DyadSample I' j → Finset (Fin n) := fun y => {c | ∃ ω, cProps8 g c ω = y}
  have hS: ∀ y c, c ∈ S y ↔ ∃ ω, cProps8 g c ω = y := fun y c => by simp [S]
  have hcov': ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀:DyadSample I j × DyadSample I' j := Classical.arbitrary _
  have hi0Aux:0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have hn0Aux:0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 hi0Aux
  have := Fin.pos_iff_nonempty.1 hn0Aux
  have hIsGtOne:0 ≤ R*derivW j := mul_nonneg hR (valPos10 j).le
  have hq: ∀ e, ‖weierstrassPE E j e‖ ≤ R*derivW j := fun e => (norm14 _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (valPos10 j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (valPos10 j).le)
  have hμ:Real.log (Fintype.card (Fin n)) ≤ C'*(j+1) := by
    rw [Fintype.card_fin]
    exact logLeAdd7 hn0Aux hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := inj5 (cProps8 g) injProps2 S hS fun y => (hcov' y).2
    refine (adjLeExp F hφ hIsGtOne hq
      (fun k => subAddLeRfl (elimSym_2 (.inl k)).1 hR hE hφ hg ((elimSym_2 (.inl k)).2 j hj') _)
      (fun i => subAddLeRfl (elimSym_2 (.inr i)).1 hR hE hφ hg ((elimSym_2 (.inr i)).2 j hj') _) m
      (logBd45 (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (kronT.valNonneg16 _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := inj6 (cProps8 g) S hS fun y => (hcov' y).1
    refine (adjLeExp F hφ hIsGtOne hq
      (fun k => subLeRfl (elimSym_2 (.inl k)).1 hR hE hφ hg ((elimSym_2 (.inl k)).2 j hj') _)
      (fun i => subLeRfl (elimSym_2 (.inr i)).1 hR hE hφ hg ((elimSym_2 (.inr i)).2 j hj') _) m
      (logBd45 (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (kronT.valNonneg16 _ _ _))
    have hpos:(0:ℝ) < 1-1/2^j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith
end APF.FlatR.FlatRec
end
end

/- P.M84759 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.FlatRec
variable {I:Finset BinIdx} {x:PathP BinIdx} {j:ℕ}
/-- 推出0≤logUniv2 Y I j -/
theorem valNonneg286 (Y:SampPart BinIdx):0 ≤ logUniv2 Y I j := Real.log_natCast_nonneg _
/-- 用基数控制logUniv2 -/
theorem logUnivLeLog (Y:SampPart BinIdx):logUniv2 Y I j ≤ 2^j*Real.log (Fintype.card (MatAckD I)) := by
  classical
  have h: #(univ.image (DyadSample.lab Y:DyadSample I j → OneMod I j)) ≤ Fintype.card (MatAckD I)^2^j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h':Real.log ((Fintype.card (MatAckD I)^2^j:ℕ)) = 2^j*Real.log (Fintype.card (MatAckD I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', logUniv2]
  rcases Nat.eq_zero_or_pos #(univ.image (DyadSample.lab Y:DyadSample I j → OneMod I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)
/-- 把求和化为有限和 -/
private theorem castEqSucc {n:ℕ} (e:Fin (n+1) → ℝ) (h0:e 0 = 0) (L:Fin (n+2) → ℝ)
    (hL:L (Fin.last _) = 0): ∑ i, e i*(L i.castSucc-L i.succ) =
      ∑ α:Fin n, (e α.succ-e α.castSucc)*L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl
/-- 由elimPos构造idealAdj -/
def idealAdj {n:ℕ} (e:Fin n → ℝ) (N:Fin n → ℕ) (j:ℕ) (i:Fin n):mvMat (Fin (N i)) :=
  elimPos (Fin (N i)) (fun α => if α ≤ i then e α*derivW j else 0)
    (-(e i*derivW j/2*Real.log (Fintype.card (Fin (N i)))))
/-- 选取n满足Monotone -/
theorem cLeLog (hx:TagH I x): ∃ (n:ℕ) (e:Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N:Fin n → ℕ) (f:DyadSample I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2^j*Real.log (Fintype.card (MatAckD I))) ∧
      (cmFld2 I j x).ZXH ((mvMat.prodSubms (idealAdj e N j)).comapSm f) ∧ (mvMat.sub9 _).ZXH ((mvMat.prodSubms (idealAdj 0 N j)).comapSm f) := by
  obtain ⟨n, e, he, h0, hE⟩ := strictEqUniv fun e (he:e ∈ single5 x) => ePosA he
  refine ⟨n+1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y:Fin (n+2) → SampPart BinIdx := Fin.snoc (fun α => x (e α)) ⊤
  have hLocGt: ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have log161:Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have hY0Aux:Y 0 = ⊥ := (hLocGt 0).trans (hx.1.2 _ h0.le)
  have hY:Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact log161 ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [hLocGt, hLocGt]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := derE hj Y hY (hY0Aux ▸ bot_le) log161
  have det: ∀ e', ImpRight ((mvMat.prodSubms (idealAdj e' N j)).comapSm f) fun ω l => f ω l.1 := fun e' =>
    (ImpRight.prodSubms fun i => elimPosGt _ _ _).comapSm f
  have word: ∀ {e' ω ω'}, (∀ l, ((mvMat.prodSubms (idealAdj e' N j)).comapSm f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level: ∀ u:single5 x, ∃ α:Fin (n+1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2:(u:ℝ) ∈ univ.image fun α:Fin n => e α.succ)
    ⟨_, hα⟩
  have place: ∀ (u:single5 x) (α i:Fin (n+1)), e α = u → α ≤ i →
      ((mvMat.prodSubms (idealAdj e N j)).comapSm f).d ⟨i, some α⟩ = (cmFld2 I j x).d (some u) := fun u α i hα hi => by
    simp only [mvMat.comapSm, mvMat.prodSubms, idealAdj, elimPos, cmFld2, cProps3, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, zX3 (recGt2 _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    zX3 (ImpRight.sub9 _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, logUnivLeLog (I := I) (j := j) (Y i.castSucc), valNonneg286 (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.lab (x u) = ω'.lab (x u)
      rw [← hα, ← hLocGt]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -ioiUniv x I j = ∑ i, -(e i*derivW j/2*Real.log (Fintype.card (Fin (N i))))
    rw [succE hx.1.1 e he h0 (hE.symm ▸ single16 hx.1.1)]
    simp only [← hLocGt, Fintype.card_fin, hN]
    rw [← castEqSucc e h0 (fun i => logUniv2 (Y i) I j) (by rw [log161, logUnivEqZero]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [mvMat.sub9, mvMat.comapSm, mvMat.prodSubms, idealAdj, elimPos]
/-- 分段式属于Set.Icc -/
private theorem mulIcc2 {n:ℕ} {e:Fin n → ℝ} (he:Monotone e) (h0: ∀ i, 0 ≤ e i) (j:ℕ) (i α:Fin n) :
    (if α ≤ i then e α*derivW j else 0) ∈ Set.Icc 0 (e i*derivW j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (valPos10 j).le, mul_le_mul_of_nonneg_right (he h) (valPos10 j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (valPos10 j).le⟩
/-- 清分母时用幂乘积控制ex -/
private theorem prodLeExp (F:Flat) {s G:ℝ} (hs:0 < s) (hG:0 < G) {n:ℕ} {e e':Fin n → ℝ}
    (he:Monotone e) (h0: ∀ i, 0 ≤ e i) (heAux:Monotone e') (h0Aux: ∀ i, 0 ≤ e' i) {N:Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C:ℝ} (hN: ∀ i, Real.log (N i) ≤ 2^j*C) :
    (evalEqZero s (mvMat.prodSubms (idealAdj e N j)) (mvMat.prodSubms (idealAdj e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i-e i)^2/(2*s)*C/G) := by
  refine (prodLeProd F hs.le hG (fun i => elimPosGt _ _ _) fun i => elimPosGt _ _ _).trans
    (prod_le_prod₀ (fun i _ => kronT.valNonneg16 _ _ _) fun i _ => ?_)
  have:Nonempty (Fin (N i)) := Nonempty.map (fun f: ∀ i, Fin (N i) => f i) inferInstance
  refine (elimPosLeExp F (mul_nonneg (h0 i) (valPos10 j).le) (mul_nonneg (h0Aux i) (valPos10 j).le)
    (mulIcc2 he h0 j i) (mulIcc2 heAux h0Aux j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, pow43]
  field_simp
  ring
/-- 选取B控制ex -/
private theorem exExpLog (F:Flat) (hx:TagH I x) {s G:ℝ} (hs:0 < s) (hG:0 < G): ∃ B, ∀ j, #I ≤ j →
    (evalEqZero s (mvMat.sub9 _) (cmFld2 I j x)).ex F G ≤ B ∧ (evalEqZero s (cmFld2 I j x) (mvMat.sub9 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := cLeLog hx
  refine ⟨∏ i, Real.exp (e i^2/(2*s)*Real.log (Fintype.card (MatAckD I))/G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have:Nonempty (∀ i, Fin (N i)) := (DyadSample.nonempPushforward hj).map f
  constructor
  · refine (kronT.ZXH.sumLeCard F (mat132 h₂ h₁) hG).trans ?_
    rw [comapSm34]
    simpa using prodLeExp F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (kronT.ZXH.sumLeCard F (mat132 h₁ h₂) hG).trans ?_
    rw [comapSm34]
    simpa using prodLeExp F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN
/-- 选取B控制ex -/
theorem atTopLeB (F:Flat) {x y:PathP BinIdx} (hx:TagH I x) (hy:TagH I y) {s:ℝ} (hs:0 < s) :
    ∃ B, ∀ᶠ j in atTop, (evalEqZero s (cmFld2 I j y) (cmFld2 I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := exExpLog F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := exExpLog F hy (half_pos hs) hs
  refine ⟨B*B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := kronT.ZXH.sumLeCard F (zShift (s/2) (s/2) (cmFld2 I j y) (cmFld2 I j x)) hs
  rw [add_halves, kronT.mul46, shiftE6] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (kronT.valNonneg16 _ _ _) ((kronT.valNonneg16 _ _ _).trans (hB j hj).1))
end APF.FlatR.FlatRec
end
end

/- P.M12280 -/
section
open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace APF.FlatR.FlatRec
variable {I I' J:Finset BinIdx} {ι κ:Type} [Fintype ι] [Fintype κ] {F:Flat}
/-- 用ex定义val -/
def val (F:Flat) (I:Finset BinIdx) (b:κ → Tag (PathP BinIdx)) (a:ι → Tag (PathP BinIdx)) (m:Matrix κ ι ℚ)
    (j:ℕ):ℝ :=
  (adjE 1 (fun k => (cmFld2 I j (b k).c).up (-(b k).h)) (fun i => (cmFld2 I j (a i).c).up (a i).h) m).ex F 1
/-- 用atTop控制elimNe -/
theorem elimNeLeTop:(elimNe:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
/-- 推出(e.mul f).up c=(e.up c).mul f -/
private theorem tagEq {A B:Type} (e:mvMat A) (f:mvMat B) (c:ℝ):(e.mul f).up c = (e.up c).mul f := by
  simp only [mvMat.mul, mvMat.up]
  congr 1
  ring
/-- 改写得u≤v -/
private theorem uLeV3 {u v:ℝ} (h: ∀ η > (1:ℝ), u ≤ η*v):u ≤ v := by
  have:Tendsto (fun η:ℝ => η*v) (𝓝[>] 1) (𝓝 (1*v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)
/-- 由单调性核对Tendsto条件 -/
private theorem tendstoGtAevalIff (I':Finset BinIdx) {b:κ → Tag (PathP BinIdx)} {a:ι → Tag (PathP BinIdx)}
    {m:Matrix κ ι ℚ} {v:ℝ} (h:Tendsto (val F I b a m) elimNe (𝓝 v)) :
    Tendsto (fun j => (adjE 1 (fun k:κ × Unit => ((cmFld2 I j (b k.1).c).mul (cmFld2 I' j .zero)).up (-(b k.1).h))
      (fun i:ι × Unit => ((cmFld2 I j (a i.1).c).mul (cmFld2 I' j .zero)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1:Matrix Unit Unit ℚ))).ex F 1) elimNe (𝓝 v) := by
  let R:ℕ → ℝ := fun j => ∑ k, (cmFld2 I j (b k).c).idealMem + ∑ i, (cmFld2 I j (a i).c).idealMem
  have hR:Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => tendstoGtTop12 I (b k).c).add
      (tendsto_finsetSum univ fun i _ => tendstoGtTop12 I (a i).c)
  have hupAux := h.mul ((((hR.mono_left elimNeLeTop).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit))+Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at hupAux
  have key: ∀ᶠ j in (elimNe:Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono elimNeLeTop
  have both: ∀ᶠ j in (elimNe:Filter ℕ), _ := key.mono fun j hj => by
    have := DyadSample.nonempPushforward (max_le_iff.1 hj).1
    have := DyadSample.nonempPushforward (max_le_iff.1 hj).2
    have hb:0 ≤ ∑ k, (cmFld2 I j (b k).c).idealMem := sum_nonneg fun _ _ => mvMat.valNonneg30 _
    have ha:0 ≤ ∑ i, (cmFld2 I j (a i).c).idealMem := sum_nonneg fun _ _ => mvMat.valNonneg30 _
    have hp:(mvMat.sub9 (DyadSample I' j)).idealMem ≤ R j := (idealEqZero _).trans_le (add_nonneg hb ha)
    have H := adjMat F (s := 1) (R := R j) one_pos (fun k => (cmFld2 I j (b k).c).up (-(b k).h))
      (fun i => (cmFld2 I j (a i).c).up (a i).h) m (fun _:Unit => mvMat.sub9 (DyadSample I' j))
      (fun _:Unit => mvMat.sub9 _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (cmFld2 I j (b k).c).idealMem) (fun _ _ => mvMat.valNonneg30 _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (cmFld2 I j (a i).c).idealMem) (fun _ _ => mvMat.valNonneg30 _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [adjIdId, one13 F zero_le_one, mul_one] at H
    exact H
  simp only [tagEq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hupAux (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact kronT.ZXH.sumLeCard F (matComapSm (fun _ => (mvMat.ZXH.reflA _).mul evalIff13.2)
      (fun _ => (mvMat.ZXH.reflA _).mul evalIff13.2) _) one_pos
  · exact kronT.ZXH.sumLeCard F (matComapSm (fun _ => (mvMat.ZXH.reflA _).mul evalIff13.1)
      (fun _ => (mvMat.ZXH.reflA _).mul evalIff13.1) _) one_pos
/-- 由单调性证双向比较得v'=v -/
private theorem vE42 (hd:Disjoint I I') {b:κ → Tag (PathP BinIdx)} {a:ι → Tag (PathP BinIdx)}
    {m:Matrix κ ι ℚ} (hb: ∀ k, TagH I (b k).c) (ha: ∀ i, TagH I (a i).c) {v v':ℝ}
    (h:Tendsto (val F I b a m) elimNe (𝓝 v))
    (h':Tendsto (val F (I ∪ I') (fun k:κ × Unit => b k.1) (fun i:ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1:Matrix Unit Unit ℚ))) elimNe (𝓝 v')):v' = v := by
  have hQ := tendstoGtAevalIff I' h
  have cover := fun η (hη:1 < η) => (atTopA2 F hd (fun k:κ × Unit => ⟨((b k.1).c, .zero), (b k.1).h⟩)
    (fun i:ι × Unit => ⟨((a i.1).c, .zero), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1:Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, evalIff10 I'⟩) (fun i => ⟨ha i.1, evalIff10 I'⟩) hη).filter_mono elimNeLeTop
  simp only [(aevalIffEqX _).1] at cover
  exact le_antisymm
    (uLeV3 fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (uLeV3 fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))
open Classical in
/-- 按条件分段定义evalIff42 -/
abbrev evalIff42 (I:Finset BinIdx) (x:PathP BinIdx):PathP BinIdx := if TagH I x then x else .zero
/-- 分类得TagH I (evalIff42 I x) -/
theorem evalIff41 (I:Finset BinIdx) (x:PathP BinIdx):TagH I (evalIff42 I x) := by
  unfold evalIff42
  split_ifs with h
  exacts [h, evalIff10 I]
/-- 高斯模型中有evalIff42 I x=x -/
theorem evalIffEqX3 {x:PathP BinIdx} (h:TagH I x):evalIff42 I x = x := by classical exact ite_eq_left h
/-- 要求FlatTag含lim等字段 -/
structure FlatTag (F:Flat) (I:Finset BinIdx) (r:CardMono (PathP BinIdx) (PathP BinIdx)):Prop where
  lim: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (PathP BinIdx)) (a:ι → Tag (PathP BinIdx))
    (m:Matrix κ ι ℚ), Tendsto (val F I (Tag.map (evalIff42 I) ∘ b) (Tag.map (evalIff42 I) ∘ a) m) elimNe (𝓝 (r.N b a m))
/-- 推出∃r,FlatTag F I r∧r.LocSm2 -/
theorem exElimNeFilter2 (F:Flat) (I:Finset BinIdx): ∃ r, FlatTag F I r ∧ r.LocSm2 := by
  have hs:TendstoIdealMemH (elimNe:Filter ℕ) fun c j => cmFld2 I j (evalIff42 I c) := fun c =>
    (tendstoGtTop12 I _).mono_left elimNeLeTop
  obtain ⟨r, hr, hr'⟩ := exDataAtToNNReal F elimNe one_pos _ _ hs hs fun c k =>
    (atTopLeB F (evalIff41 I c) (evalIff41 I k) one_pos).imp fun _ h => h.filter_mono elimNeLeTop
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this
omit [Fintype ι] in
/-- 逐点得Tag.map (evalIff42 I)∘a=a -/
private theorem tagEqA {a:ι → Tag (PathP BinIdx)} (ha: ∀ i, TagH I (a i).c):Tag.map (evalIff42 I) ∘ a = a :=
  funext fun i => Tag.ext (evalIffEqX3 (ha i)) rfl
/-- 改写证(val的收敛性 -/
theorem FlatTag.tendstoGtTop5 {r} (h:FlatTag F I r) {b:κ → Tag (PathP BinIdx)} {a:ι → Tag (PathP BinIdx)}
    (hb: ∀ k, TagH I (b k).c) (ha: ∀ i, TagH I (a i).c) (m:Matrix κ ι ℚ) :
    Tendsto (val F I b a m) elimNe (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [tagEqA hb, tagEqA ha] at this
/-- 用外延性证(val的收敛性 -/
theorem FlatTag.tendstoElimNe {r} (h:FlatTag F J r) (hJA:I ⊆ J) {b:κ → Tag (PathP BinIdx)}
    {a:ι → Tag (PathP BinIdx)} (hb: ∀ k, TagH I (b k).c) (ha: ∀ i, TagH I (a i).c) (m:Matrix κ ι ℚ) :
    Tendsto (val F I b a m) elimNe (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := exElimNeFilter2 F I
  obtain ⟨I', hd, rfl⟩: ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset hJA⟩
  have hm:Matrix.kroneckerMap (· * ·) m (1:Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.tendstoGtTop5 (b := fun k:κ × Unit => b k.1) (a := fun i:ι × Unit => a i.1)
    (fun k => (hb k.1).mono hJA) (fun i => (ha i.1).mono hJA) (Matrix.kroneckerMap (· * ·) m (1:Matrix Unit Unit ℚ))
  have H':r.N (fun k:κ × Unit => b k.1) (fun i:ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1:Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.reindexA b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', vE42 hd hb ha (hr'.tendstoGtTop5 hb ha m) H]
  exact hr'.tendstoGtTop5 hb ha m
/-- 选取I满足TagH -/
private theorem evalIff15 (x:PathP BinIdx): ∃ I x', TagH I x' ∧ ∀ J, I ⊆ J → evalIff42 J x = x' := by
  by_cases h: ∃ I, TagH I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J hJA => evalIffEqX3 (h.mono hJA)⟩
  · classical
    exact ⟨∅, .zero, evalIff10 _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩
/-- 选取v使(r J).N b a m=v -/
private theorem atTopEqV {r:Finset BinIdx → CardMono (PathP BinIdx) (PathP BinIdx)} (h: ∀ J, FlatTag F J (r J))
    (b:κ → Tag (PathP BinIdx)) (a:ι → Tag (PathP BinIdx)) (m:Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose submoduleHb sm41 hb hb' using fun k => evalIff15 (b k).c
  choose Ia xa ha ha' using fun i => evalIff15 (a i).c
  let I := univ.biUnion submoduleHb ∪ univ.biUnion Ia
  have constantCoeffEqAdd: ∀ k, submoduleHb k ⊆ I := fun k => (subset_biUnion_of_mem submoduleHb (mem_univ k)).trans subset_union_left
  have mulBd: ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b':κ → Tag (PathP BinIdx) := fun k => ⟨sm41 k, (b k).h⟩
  let a':ι → Tag (PathP BinIdx) := fun i => ⟨xa i, (a i).h⟩
  have pb: ∀ k, TagH I (b' k).c := fun k => (hb k).mono (constantCoeffEqAdd k)
  have pa: ∀ i, TagH I (a' i).c := fun i => (ha i).mono (mulBd i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J hJA => NNReal.coe_injective ?_⟩
  have evalIdentity:Tag.map (evalIff42 J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((constantCoeffEqAdd k).trans hJA)) rfl
  have singleIdentity:Tag.map (evalIff42 J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((mulBd i).trans hJA)) rfl
  have h₁ := (h J).lim b a m
  rw [evalIdentity, singleIdentity] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).tendstoGtTop5 (fun k => (pb k).mono hJA) (fun i => (pa i).mono hJA) m)).trans
    (tendsto_nhds_unique ((h J).tendstoElimNe hJA pb pa m) ((h I).tendstoGtTop5 pb pa m))
/-- 改写得∃r,TagMat4 F r∧r.LocSm2 -/
theorem exUltrafilterOfLe (F:Flat): ∃ r, TagMat4 F r ∧ r.LocSm2 := by
  choose r hr hs using exElimNeFilter2 F
  have h𝒰 := Ultrafilter.of_le (atTop:Filter (Finset BinIdx))
  obtain ⟨r', hr'⟩ := PreTag.exTendstoFilter (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, hvAux⟩ := atTopEqV hr (fun _:Unit => b) (fun _:Unit => a) 1
    exact ⟨v, (hvAux.filter_mono h𝒰).mono fun J hJA => (congrArg NNReal.toReal hJA).le⟩
  have key: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (PathP BinIdx)) (a:ι → Tag (PathP BinIdx))
      (m:Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, hvAux⟩ := atTopEqV hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((hvAux.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact hvAux.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).tendstoElimNe h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]
/-- 双向比较得TagMat4 F' r.matGroup -/
theorem tagTranspose3 {F F':Flat} (hm:ExpMul F F') {r} (h:TagMat4 F r):TagMat4 F' r.matGroup := by
  intro I ι κ _ _ b a m hb ha
  rw [PreTag.tagE]
  refine (h I (Tag.exAlgClos ∘ a) (Tag.exAlgClos ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [transposeE hm]
  simp only [Function.comp, Tag.exAlgClos, neg_neg]
  exact le_antisymm
    (kronT.ZXH.sumLeCard F (matComapSm (fun _ => eqv12.2.up le_rfl) (fun _ => eqv12.2.up le_rfl) _) one_pos)
    (kronT.ZXH.sumLeCard F (matComapSm (fun _ => eqv12.1.up le_rfl) (fun _ => eqv12.1.up le_rfl) _) one_pos)
end APF.FlatR.FlatRec
end
end

/- P.M42797 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
variable {I I':Finset BinIdx} {x:PathP BinIdx} {j:ℕ}
/-- 推出Renaming2 x (single5 x) -/
theorem single16 (hx:x.FSF):Renaming2 x (single5 x) := FlatRec.single16 hx
/-- 高斯模型中有single5 x⊆E -/
theorem eInc {E:Finset ℝ} (h:Renaming2 x E):single5 x ⊆ E := FlatRec.eInc h
/-- 推出(cmFld2 I j PathP.zero).MvPLenD -/
theorem evalIff13:(cmFld2 I j PathP.zero).MvPLenD := FlatRec.evalIff13
/-- 验证eqvEvalIff -/
theorem eqvEvalIff (hx:x.FSF) {y:ℝ} (hy:0 ≤ y):(cmFld2 I j (evalIffEvalIff x y)).Eqv ((cmFld2 I j x).evalIff y) :=
  FlatRec.eqvEvalIff hx hy
/-- 核验高斯模型中的cmFld2 -/
theorem eqv12:(cmFld2 I j x).matGroup.Eqv (cmFld2 I j x) := FlatRec.eqv12
/-- 高斯模型中极限为零 -/
theorem tendstoGtTop12 (I:Finset BinIdx) (x:PathP BinIdx):Tendsto (fun j => (cmFld2 I j x).idealMem) atTop (𝓝 0) :=
  FlatRec.tendstoGtTop12 I x
/-- 选取B控制ex -/
theorem atTopLeB (F:Flat) {x y:PathP BinIdx} (hx:TagH I x) (hy:TagH I y) {s:ℝ} (hs:0 < s) :
    ∃ B, ∀ᶠ j in atTop, (evalEqZero s (cmFld2 I j y) (cmFld2 I j x)).ex F s ≤ B := FlatRec.atTopLeB F hx hy hs
/-- 推出∀ᶠ j in atTop,let P -/
theorem atTopA2 (F:Flat) (hd:Disjoint I I') {ι κ:Type} [Fintype ι] [Fintype κ]
    (b:κ → Tag (PathP BinIdx × PathP BinIdx)) (a:ι → Tag (PathP BinIdx × PathP BinIdx)) (m:Matrix κ ι ℚ)
    (hb: ∀ k, TagH I (b k).c.1 ∧ TagH I' (b k).c.2) (ha: ∀ i, TagH I (a i).c.1 ∧ TagH I' (a i).c.2) {η:ℝ}
    (hη:1 < η): ∀ᶠ j in atTop,
    let P := (adjE 1 (fun k => (cmFld2 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (cmFld2 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (adjE 1 (fun k => ((cmFld2 I j (b k).c.1).mul (cmFld2 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((cmFld2 I j (a i).c.1).mul (cmFld2 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η*Q ∧ Q ≤ η*P := FlatRec.atTopA2 F hd b a m hb ha hη
/-- 推出∃r,TagMat4 F r∧r.LocSm2 -/
theorem exUltrafilterOfLe (F:Flat): ∃ r, TagMat4 F r ∧ r.LocSm2 := FlatRec.exUltrafilterOfLe F
/-- 推出TagMat4 F' r.matGroup -/
theorem TagMat4.matGroup {F F':Flat} (hm:ExpMul F F') {r} (h:TagMat4 F r):TagMat4 F' r.matGroup :=
  FlatRec.tagTranspose3 hm h
end APF.FlatR
end
end

/- P.M44101 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ImThrough
variable {I:Finset BinIdx} {j:ℕ} {g:Equiv.Perm (SampSpace BinIdx)}
/-- 逐点得single5 (x.move g)=single5 x -/
theorem singleE10 (x:PathP BinIdx):single5 (x.move g) = single5 x := by
  have h:Renaming2 (x.move g) = Renaming2 x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (ElimH.elimInr8 g).injective.eq_iff)
  rw [single5, single5, h]
/-- 由le_antisymm推得univ22 -/
private theorem univ22 {A B:Type} [Fintype A] [DecidableEq B] {f f':A → B}
    (h: ∀ a a', f a = f a' ↔ f' a = f' a'): #(univ.image f) = #(univ.image f') := by
  have le {f f':A → B} (h: ∀ a a', f a = f a' → f' a = f' a'): #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)
variable {e:DyadSample I j ≃ DyadSample I j}
  (he: ∀ (Y:SampPart BinIdx) ω ω', (e ω).lab (Y.move g) = (e ω').lab (Y.move g) ↔ ω.lab Y = ω'.lab Y)
include he
/-- Y.move g换成Y不改变logUniv2 -/
theorem move34 (Y:SampPart BinIdx):logUniv2 (Y.move g) I j = logUniv2 Y I j := by
  rw [logUniv2, logUniv2, ← univ22 (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl
/-- x.move g换成x不改变ioiUniv -/
theorem move24 (x:PathP BinIdx):ioiUniv (x.move g) I j = ioiUniv x I j := by
  simp only [ioiUniv, PathP.move, move34 he]
/-- 由cmFld2推得moveSm -/
theorem moveSm (x:PathP BinIdx):((cmFld2 I j (x.move g)).comapSm e).Eqv (cmFld2 I j x) := by
  have hw:((cProps3 I j (x.move g) (single5 x)).comapSm e).finsuppStrictBd = (cProps3 I j x (single5 x)).finsuppStrictBd :=
    congrArg Neg.neg (move24 he x)
  rw [cmFld2, cmFld2, singleE10]
  refine ⟨FlatRec.zX3 ((FlatRec.recGt2 ..).comapSm e) (FlatRec.recGt2 ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    FlatRec.zX3 (FlatRec.recGt2 ..) ((FlatRec.recGt2 ..).comapSm e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]
end APF.FlatR.ImThrough
end
end

/- P.M15442 -/
section
open Finset Filter Topology MeasureTheory
noncomputable section
namespace APF.FlatR.CastLtConst
variable {I:Finset BinIdx} {j:ℕ}
/-- CMSum含e及对数 -/
structure CMSum (c:MatInrAntitone I) (j:ℕ) (n:Fin c.q → ℕ) where
  e:DyadSample I j ≃ ∀ i, Fin (n i)
  log: ∀ i, Real.log (n i) = logUniv2 (c.Y i.castSucc) I j-logUniv2 (c.Y i.succ) I j
  lab: ∀ m ω ω', ω.lab (c.Y m) = ω'.lab (c.Y m) ↔ ∀ i:Fin c.q, m ≤ i.castSucc → e ω i = e ω' i
/-- 由add_div推得tendstoGtTop86 -/
theorem tendstoGtTop86 (I:Finset BinIdx) (Y:SampPart BinIdx) :
    Tendsto (fun j => logUniv2 Y I j/2^j) atTop (𝓝 (partEnt I Y)) := by
  obtain ⟨C, hC⟩ := elimInrBd I
  have hlim:Tendsto (fun j:ℕ => C*((j+1)/2^j:ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos:(0:ℝ) < 2^j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (partEnt I Y)]
  exact hC Y j hj
/-- 选取函数n满足Nonempty -/
theorem tendstoGtLog7 (c:MatInrAntitone I): ∃ n:ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (CMSum c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i)/2^j) atTop (𝓝 (c.e i)) := by
  have key: ∀ j, ∃ n:Fin c.q → ℕ, #I ≤ j → Nonempty (CMSum c j n) := fun j => by
    by_cases hj: #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := derE hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((tendstoGtTop86 I _).sub (tendstoGtTop86 I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]
/-- 推出!₂[a*w,0]∈convexHull ℝ S -/
private theorem mulHull {S:Set EuPl} {a b w:ℝ} (h0:0 ∈ S) (hb: !₂[b*w, 0] ∈ S) (ha:0 ≤ a)
    (hab:a ≤ b): !₂[a*w, 0] ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0) (subset_convexHull ℝ S hb)
    (t := a/b) ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩
  have hmul:a/b*b = a := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero, le_antisymm hab ha]
    · exact div_mul_cancel₀ a hb
  convert h using 1
  ext i
  fin_cases i <;> simp [← mul_assoc, hmul]
/-- 用外延性证EuPl为零 -/
private theorem mulEqZero9 {a w:ℝ} (h:a = 0):(!₂[a*w, 0]:EuPl) = 0 := by
  ext i
  fin_cases i <;> simp [h]
namespace CMSum
variable {c:MatInrAntitone I} {n:Fin c.q → ℕ} (R:CMSum c j n) {x:PathP BinIdx} {ξ:Fin c.q → ℝ}
include R
/-- 将logUniv2展开为对数和 -/
theorem castSucc6 (m:Fin (c.q+1)) :
    logUniv2 (c.Y m) I j = ∑ i:Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, logUnivEqZero]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split: ∀ i:Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0)+if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]
/-- 逐项，将ioiUniv化为积 -/
theorem log46 (h:c.PrimesPmin x ξ):ioiUniv x I j = derivW j/2 * ∑ i, ξ i*Real.log (n i) := by
  have key: ∀ t ∈ Set.Ioi (0:ℝ), logUniv2 (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.castSucc6]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint: ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0:ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [ioiUniv, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]
/-- 由hm推得comapSubm15 -/
theorem comapSubm15 (h:c.PrimesPmin x ξ) (hx:x.FSF):((hend n j ξ).comapSm R.e).ZXH (cmFld2 I j x) := by
  have hmem: ∀ i, ξ i ≠ 0 → ξ i ∈ single5 x := fun i hi =>
    h.eMem2 (single16 hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((recGt5 n j ξ).comapSm R.e).evalNe (recGt2 I j x (single5 x)) ?_ (neg_le_neg (R.log46 h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi:ξ i = 0
      · exact .inl (mulEqZero9 hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi:ξ i = 0
      · exact congrArg (R.e · i) (hω none (mulEqZero9 hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have hlab:ω.lab (x (ξ i)) = ω'.lab (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at hlab
        exact (R.lab m ω ω').1 hlab i ((hle i).2 le_rfl)
/-- 由injective推得comapSubm11 -/
theorem comapSubm11 (h:c.PrimesPmin x ξ):(cmFld2 I j x).LabHull ((hend n j ξ).comapSm R.e) := by
  classical
  have hMinBd: ∀ t ∈ single5 x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (eInc h.univStrictBd ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨single5 x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1:ℝ) (ξ p.2)*derivW j, 0], ?_, ?_⟩
  · refine (recGt2 I j x (single5 x)).evalNe (((recGt5 n j ξ).comapSm R.e).labGtRec _ _ _) ?_
      (neg_le_neg (R.log46 h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (hMinBd t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s*derivW j, 0]:EuPl)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (hMinBd t t.2).1
        change ω.lab (x t) = ω'.lab (x t)
        rw [hm, R.lab]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s*derivW j, 0]:EuPl)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e:i' = i then some (e ▸ a) else none,
      mulHull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (hMinBd t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((recGt5 n j ξ).comapSm R.e).xE48 hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl
/-- 构造ReadH所需见证 -/
theorem statement_eq_proof_type (h:c.PrimesPmin x ξ) (hx:x.FSF):ReadH (cmFld2 I j x) ((hend n j ξ).comapSm R.e) :=
  ⟨R.comapSubm11 h, (R.comapSubm15 h hx).emptyElim⟩
end CMSum
section glue
variable {q q':ℕ}
/-- 分支取f和g -/
def liE {α:Type} (f:Fin q → α) (g:Fin q' → α) (i:Fin (q+q')):α := Sum.elim f g (finSumFinEquiv.symm i)
/-- 将liE值化为Sum.elim f g p -/
theorem finEqElim {α:Type} (f:Fin q → α) (g:Fin q' → α) (p:Fin q ⊕ Fin q') :
    liE f g (finSumFinEquiv p) = Sum.elim f g p := by rw [liE, Equiv.symm_apply_apply]
/-- 推出y•liE f g=liE (y•f) (y•g) -/
theorem finSurjEq (y:ℝ) (f:Fin q → ℝ) (g:Fin q' → ℝ):y • liE f g = liE (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, finEqElim] <;> rfl
/-- 换指标，把求和化为二重和 -/
theorem sumEqEquiv (φ:Fin (q+q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
variable (n:Fin q → ℕ) (n':Fin q' → ℕ)
/-- 定义equivSumPi -/
def equivSumPi:((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (liE n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)
/-- 用Sum.elim刻画equivSumPi -/
theorem elimIff7 (ω ω':(∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i:Fin (q+q')) :
    equivSumPi n n' ω i = equivSumPi n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl
/-- 由finEqElim推得eqvComapSm -/
theorem eqvComapSm (j:ℕ) (ξ:Fin q → ℝ) (finIdx:Fin q' → ℝ) :
    ((hend n j ξ).mul (hend n' j finIdx)).Eqv ((hend (liE n n') j (liE ξ finIdx)).comapSm (equivSumPi n n')) := by
  have h₁ := (recGt5 n j ξ).mul (recGt5 n' j finIdx)
  have h₂ := (recGt5 (liE n n') j (liE ξ finIdx)).comapSm (equivSumPi n n')
  have hw:((hend n j ξ).mul (hend n' j finIdx)).finsuppStrictBd = (hend (liE n n') j (liE ξ finIdx)).finsuppStrictBd := by
    simp only [mvMat.mul, hend, sumEqEquiv (q := q) (q' := q'), finEqElim, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd: ∀ p, ((hend (liE n n') j (liE ξ finIdx)).comapSm (equivSumPi n n')).d (some (finSumFinEquiv p)) =
      ((hend n j ξ).mul (hend n' j finIdx)).d (p.map some some) := fun p => by
    change (!₂[liE ξ finIdx (finSumFinEquiv p)*derivW j, 0]:EuPl) = _
    rw [finEqElim]
    cases p <;> rfl
  refine ⟨h₁.evalNe h₂ ?_ hw.le ?_, h₂.evalNe h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((equivSumPi n n').injective (hω none rfl))
    · have := (elimIff7 n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((equivSumPi n n').injective (hω none rfl))
    · have := (elimIff7 n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (equivSumPi n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (elimIff7 n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this
end glue
/-- 选取e满足ReadH -/
theorem CMSum.exComapCongr {I':Finset BinIdx} {c:MatInrAntitone I} {c':MatInrAntitone I'} {n:Fin c.q → ℕ} {n':Fin c'.q → ℕ}
    (R:CMSum c j n) (R':CMSum c' j n') {x x':PathP BinIdx} {ξ:Fin c.q → ℝ} {finIdx:Fin c'.q → ℝ}
    (h:c.PrimesPmin x ξ) (h':c'.PrimesPmin x' finIdx) (hx:x.FSF) (hx':x'.FSF) :
    ∃ e, ReadH ((cmFld2 I j x).mul (cmFld2 I' j x')) e ∧
      ReadH e ((hend (liE n n') j (liE ξ finIdx)).comapSm ((R.e.prodCongr R'.e).trans (equivSumPi n n'))) :=
  ⟨_, (R.statement_eq_proof_type h hx).mul (R'.statement_eq_proof_type h' hx'), ((eqvComapSm n n' j ξ finIdx).1.comapSm (R.e.prodCongr R'.e)).emptyElim,
    ((eqvComapSm n n' j ξ finIdx).2.comapSm (R.e.prodCongr R'.e)).emptyElim⟩
end APF.FlatR.CastLtConst
end
end

/- P.M81527 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open CastLtConst
variable {F:Flat} {r:CardMono (PathP BinIdx) (PathP BinIdx)} (h:TagMat4 F r)
include h
/-- 构造EuclideanInner所需见证 -/
theorem TagMat4.differentialEqEval (I:Finset BinIdx) (x:Bool → PathP BinIdx) (hx: ∀ j, (x j).IsNonnegativeFil)
    (hc:PathP.OnChain I (x false) (x true)) :
    EuclideanInner r (fun j => evalIffEvalIff (x j)) (fun j => evalIffEvalIff (x j)) fun j j' => PathP.entProfilePair I (x j) (x j') := by
  have hon: ∀ o, TagH I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩: ∃ (c:MatInrAntitone I) (ξ:Bool → Fin c.q → ℝ), ∀ o, c.PrimesPmin (x o) (ξ o) := by
    obtain ⟨c, ξ, finIdx, h₀, h₁⟩ := exMatRange (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ finIdx, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := tendstoGtLog7 c
  refine hrLp F n c.e c.valPos hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).valBd16 (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨evalIffEvalIff (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨evalIffEvalIff (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).evalIffEvalIff _) fun i => (hon _).evalIffEvalIff _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have statement_eq_proof_type: ∀ o (y:ℝ≥0), ReadH (cmFld2 I j (evalIffEvalIff (x o) y)) ((hend (n j) j ((y:ℝ) • ξ o)).comapSm R.e) :=
    fun o y => R.statement_eq_proof_type ((hξ o).evalIffEvalIff y.2) ((hon o).evalIffEvalIff y).1.1
  exact (adj4 F one_pos (fun k => (statement_eq_proof_type _ _).up _) (fun i => (statement_eq_proof_type _ _).up _) m).trans
    (comapSm15 F R.e 1 1 (fun k => (hend (n j) j _).up _) (fun i => (hend (n j) j _).up _) m)
/-- 用exComapCongr推出EuclideanInner -/
theorem TagMat4.add (I I':Finset BinIdx) (x x':PathP BinIdx) (hx:TagH I x) (hx':TagH I' x') (hd:Disjoint I I') :
    EuclideanInner r (fun j => evalIffEvalIff (![x, x', x.add x'] j)) (fun j => evalIffEvalIff (![x, x', x.add x'] j))
      !![PathP.entProfilePair I x x, 0, PathP.entProfilePair I x x;
        0, PathP.entProfilePair I' x' x', PathP.entProfilePair I' x' x';
        PathP.entProfilePair I x x, PathP.entProfilePair I' x' x', PathP.entProfilePair I x x+PathP.entProfilePair I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := exMatRange hx hx hx.valNonnegMat
  obtain ⟨c', finIdx, -, hAevalIffEval, -⟩ := exMatRange hx' hx' hx'.valNonnegMat
  obtain ⟨n, hR, hn⟩ := tendstoGtLog7 c
  obtain ⟨n', hR', hn'⟩ := tendstoGtLog7 c'
  let α:Fin 3 → ℝ := ![1, 0, 1]
  let α':Fin 3 → ℝ := ![0, 1, 1]
  have hα: ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z:Fin 3 → ℝ → PathP BinIdx × PathP BinIdx := fun o y => (evalIffEvalIff x (y*α o), evalIffEvalIff x' (y*α' o))
  have hz: ∀ o y, TagH I (z o y).1 ∧ TagH I' (z o y).2 := fun o y => ⟨hx.evalIffEvalIff _, hx'.evalIffEvalIff _⟩
  have haddAux: ∀ o y, (z o y).1.add (z o y).2 = evalIffEvalIff (![x, x', x.add x'] o) y := fun o y => by
    have h0: ∀ w:PathP BinIdx, evalIffEvalIff w 0 = PathP.zero := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, aevalIffEqX, unfoldIffEq]
  refine hrLp F (fun j => CastLtConst.liE (n j) (n' j)) (CastLtConst.liE c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => CastLtConst.liE (α o • ξ) (α' o • finIdx)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [finEqElim]
    exacts [c.valPos p, c'.valPos p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [finEqElim]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [finEqElim]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (hAevalIffEval.nonneg p)]
  · rw [sumEqEquiv, hξ.valBd16 hξ hx hx, hAevalIffEval.valBd16 hAevalIffEval hx' hx']
    simp only [finEqElim, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨evalIffEvalIff (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨evalIffEvalIff (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => haddAux _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => haddAux _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendsto4 (by simpa only [haddAux] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (atTopA2 F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have statement_eq_proof_type: ∀ o (y:ℝ≥0), ∃ e, ReadH ((cmFld2 I j (z o y).1).mul (cmFld2 I' j (z o y).2)) e ∧
      ReadH e ((hend (CastLtConst.liE (n j) (n' j)) j ((y:ℝ) • CastLtConst.liE (α o • ξ) (α' o • finIdx))).comapSm
        ((R.e.prodCongr R'.e).trans (equivSumPi (n j) (n' j)))) := fun o y => by
    rw [finSurjEq, smul_smul, smul_smul]
    exact R.exComapCongr R' (hξ.evalIffEvalIff (mul_nonneg y.2 (hα o).1)) (hAevalIffEval.evalIffEvalIff (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using statement_eq_proof_type
  exact ((adj4 F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (adj4 F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (comapSm15 F _ 1 1 (fun k => (hend _ j _).up _) (fun i => (hend _ j _).up _) m)
end APF.FlatR
end
end

/- P.M84527 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ImThrough
variable {ρ κ:Type} [Fintype ρ] [Fintype κ] (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ) (j:ℕ) (L:ℝ)
/-- 用差定义inlInrInl -/
def inlInrInl:kronT where
  V := MoveCarrier E
  X _ := MoveCarrier2 ρ κ I j
  T := limNe s I E j
  y := inlInr8 E j L
  wt := inl12 s I E j
  finsuppStrictBd := -(L*smFunc I j)
/-- 由adjE构造adjProps -/
def adjProps (E:κ → Finset ℝ):kronT :=
  adjE L (fun _:ρ => mvMat.sub9 (DyadSample I j)) (fun i => (cProps3 I j (s.x i) (E i)).up (s.β i)) (s.v.map (↑))
/-- 化简验证Eval2 -/
private theorem cPropsGt:Eval2 (inlInrInl s I E j L) (fun p:ρ × κ × DyadSample I j =>
    inlLab s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1:ℚ) := fun z => by
  simp only [inlInrInl, limNe, Fintype.sum_prod_type, eval5]
/-- 反证，把suppLeUniv化为差 -/
private theorem inlEqMul (r i ω) :
    (inlInrInl s I E j L).suppLeUniv (inlLab s I E j r i ω) = s.β i-ioiUniv (s.x i) I j-L*smFunc I j := by
  refine congrArg (· + -(L*smFunc I j)) (Fintype.sum_eq_single (α := MoveCarrier E) (.inl false) ?_)
  rintro ((_ | _) | e) h
  exacts [absurd rfl h, rfl, rfl]
/-- 由Sum.rec构造recSup -/
private def recSup (p:ρ × κ × DyadSample I j): ∀ v, (adjProps s I j L fun _ => E).X v :=
  Sum.rec (mvMat.supId (fun _:ρ => mvMat.sub9 (DyadSample I j)) p.1 fun _ => p.2.2)
    (mvMat.supId (fun i => (cProps3 I j (s.x i) E).up (s.β i)) p.2.1 (Option.rec p.2.2 fun e => p.2.2.lab (s.x p.2.1 e)))
variable {s I E j L} in
/-- 将recSup值化为some ω -/
private theorem inl75 (r i ω):recSup s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω :=
  mvMat.sup4 (a := fun _:ρ => mvMat.sub9 (DyadSample I j)) (fun _ => ω) ()
variable {s I E j L} in
/-- 将recSup值化为some ω -/
private theorem inr28 (r i ω):recSup s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω :=
  mvMat.sup4 (a := fun i => (cProps3 I j (s.x i) E).up (s.β i)) _ none
variable {s I E j L} in
/-- 把recSup化为some -/
private theorem inrEqLab (r i ω) (e:E) :
    recSup s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.lab (s.x i e)) :=
  mvMat.sup4 (a := fun i => (cProps3 I j (s.x i) E).up (s.β i)) _ (some e)
variable {s I E j L} in
/-- 将recSup值化为none -/
private theorem inrEqNone (r ω) {i c} (h:c ≠ i) (l) :
    recSup s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none :=
  mvMat.supEqNone (a := fun i => (cProps3 I j (s.x i) E).up (s.β i)) _ h l
/-- 分类得e.T ω x=eval3 (x=ψ ω) -/
private theorem eval87 {A:Type} {e:mvMat A} {ψ} (h:FlatRec.ImpRight e ψ) (ω x):e.T ω x = eval3 (x = ψ ω) := by
  by_cases hx:x = ψ ω
  · rw [evalIdEqOne hx, hx, h.one]
  · rw [evalIdEqZero3 hx, h.zero ω x hx]
/-- 验证高斯模型的Eval2 -/
private theorem recGtGt :
    Eval2 (adjProps s I j L fun _ => E) (recSup s I E j L) fun p => (s.v p.1 p.2.1:ℚ) :=
  adjGt2 L (fun _ => eval87 (FlatRec.ImpRight.sub9 _))
    (fun i => eval87 ((FlatRec.recGt2 I j (s.x i) E).up (s.β i))) _
/-- 把suppLeUniv化为差 -/
private theorem mul728 (p):(adjProps s I j L fun _ => E).suppLeUniv (recSup s I E j L p) =
    s.β p.2.1-ioiUniv (s.x p.2.1) I j-L*smFunc I j := by
  refine (adjEqInl ..).trans (congrArg (· - L*smFunc I j) ?_)
  refine (congrArg₂ (· + ·) (mvMat.supE3 _) (mvMat.supE3 _)).trans ?_
  simp [mvMat.suppLeUniv, mvMat.sub9, mvMat.up, cProps3, sub_eq_neg_add]
/-- 由source推得zXGt2 -/
private theorem zXGt2:(adjProps s I j L fun _ => E).ZXH (inlInrInl s I E j L) := by
  refine (recGtGt s I E j L).evalNe (cPropsGt s I E j L) ?_ fun p =>
    ((mul728 ..).trans (inlEqMul ..).symm).le
  rintro v ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  rcases v with l | l
  · have ht := Prod.mk.inj (h (.inl true) (by rcases l with _ | l <;> exact (zero_add _).symm))
    obtain rfl := Sum.inr.inj ht.1
    obtain rfl := DyadSample.injProps ht.2
    rfl
  have source (hl:(adjProps s I j L fun _ => E).y (.inr l) = 0) :
      recSup s I E j L (r, i, ω) (.inr l) = recSup s I E j L (r', i', ω') (.inr l) := by
    have ho := Prod.mk.inj (h (.inl false) hl.symm)
    obtain rfl := Sum.inl.inj ho.1
    obtain rfl := DyadSample.injProps ho.2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact source rfl
  · exact source rfl
  · have he := Prod.mk.inj (h (.inr e) rfl)
    obtain rfl:i = i' := Sum.inl.inj he.1
    by_cases hc:c = i
    · subst hc
      exact (inrEqLab ..).trans ((congrArg some he.2).trans (inrEqLab ..).symm)
    · exact (inrEqNone _ _ hc _).trans (inrEqNone _ _ hc _).symm
/-- 由同余性证明zGtRecGt -/
private theorem zGtRecGt:(inlInrInl s I E j L).ZXH ((adjProps s I j L fun _ => E).recGt (M := κ) (.inr none) id
    fun e:E => !₂[e*derivW j, 0]) := by
  refine (cPropsGt s I E j L).evalNe ((recGtGt s I E j L).recGt _ _ _) ?_ fun p =>
    ((inlEqMul ..).trans ((kronT.inl6 ..).trans (mul728 ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain rfl:i = i' := h (.inl (.inr none)) rfl
    obtain rfl:ω = ω' := Option.some.inj
      ((inr28 ..).symm.trans ((h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (inr28 ..)))
    rfl
  · obtain rfl:r = r' := h (.inl (.inl none)) (zero_add _)
    obtain rfl:ω = ω' := Option.some.inj
      ((inl75 ..).symm.trans ((h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (inl75 ..)))
    rfl
  · obtain rfl:i = i' := h (.inr e) rfl
    exact congrArg (Prod.mk (Sum.inl i)) (Option.some.inj
      ((inrEqLab ..).symm.trans ((h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (inrEqLab ..))))
variable {s E L} (F:Flat) (hL:0 < L)
include hL
/-- 高斯模型中ex的上界 -/
theorem singleBd2 (hE: ∀ i, Renaming2 (s.x i) E) :
    (adjProps s I j L fun i => single5 (s.x i)).ex F L ≤ (inlInrInl s I E j L).ex F L :=
  ((matComapSm (fun _ => mvMat.ZXH.reflA _) (fun i => (detEvalNe (eInc (hE i))).up le_rfl) _).trans
    (zXGt2 s I E j L)).sumLeCard F hL
/-- 用基数控制ex -/
theorem singleBd (hx: ∀ i, (s.x i).FSF) (hE: ∀ e ∈ E, 0 < e) {R:ℝ} (h0:0 ≤ R) (hR: ∀ e ∈ E, e*derivW j ≤ R) :
    (inlInrInl s I E j L).ex F L ≤ (adjProps s I j L fun i => single5 (s.x i)).ex F L *
      Real.exp (R*(7*(Real.log (Fintype.card κ)+Real.log (Fintype.card ρ)) +
        Real.pi*Real.log (Fintype.card κ))/L) := by
  choose e hInr5 single180 using fun i => exLabProps (I := I) (hx i) (single16 (hx i)) hE hR
  have h₁ := kronT.recGtLeExp F (M := κ) (adjProps s I j L fun _ => E) (.inr none) id (fun e:E => !₂[e*derivW j, 0])
    h0 (fun e => (dist_zero_right _).trans_le ((FlatRec.norm14 _).trans_le
      ((abs_of_pos (mul_pos (hE e e.2) (FlatRec.valPos10 j))).trans_le (hR e e.2)))) hL
  have h₂ := expBd35 F (s := L) hL h0 (fun _:ρ => (mvMat.ZXH.reflA (mvMat.sub9 (DyadSample I j))).emptyElim4 R)
    (fun i => (hInr5 i).up (s.β i)) (s.v.map (↑))
  have h₃ := expLeNonnegLeftLe F (s := L) hL (fun _:ρ => (mvMat.ZXH.reflA (mvMat.sub9 (DyadSample I j))).emptyElim)
    (fun i => (single180 i).up (s.β i)) (s.v.map (↑))
  refine ((zGtRecGt s I E j L).sumLeCard F hL).trans (h₁.trans ((mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_))
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring
/-- 由adjProps推得singleEqAdj -/
theorem singleEqAdj (hF:F.IsPoslyHomog) (hx: ∀ i, (s.x i).FSF) :
    (adjProps s I j L fun i => single5 (s.x i)).ex F L =
      (adjE 1 (fun _:ρ => (cmFld2 I j PathP.zero).up (-0))
        (fun i => (cmFld2 I j (evalIffEvalIff (s.x i) (1/L))).up (1/L*s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht:0 < 1/L := one_div_pos.2 hL
  rw [adjProps, ← evalIffId3 F hF ht, one_div_mul_cancel hL.ne']
  simp only [TagTranspose.evalIffE5]
  have cardLeMinpoly (e:mvMat (DyadSample I j)):e.up (-0) = e := by simp [mvMat.up]
  rw [cardLeMinpoly]
  exact kronT.notNotTrueEq F 1
    (matComapSm (fun _ => (mvMat.evalIff14 _).1.trans evalIff13.2) (fun i => (eqvEvalIff (hx i) ht.le).2.up le_rfl) _)
    (matComapSm (fun _ => evalIff13.1.trans (mvMat.evalIff14 _).2) (fun i => (eqvEvalIff (hx i) ht.le).1.up le_rfl) _)
end APF.FlatR.ImThrough
end
end

/- P.M69998 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
/-- 由单调性证最终有TagH I (x i) -/
private theorem atTop28 {ι:Type} [Finite ι] {x:ι → PathP BinIdx} (hx: ∀ i, (x i).IsNonnegativeFil) :
    ∀ᶠ I in atTop, ∀ i, TagH I (x i) :=
  eventually_all.2 fun i => let ⟨J, hJA⟩ := (hx i).1
    (eventually_ge_atTop J).mono fun _ hI => TagH.mono ⟨hx i, hJA⟩ hI
variable {F:Flat} {r:CardMono (PathP BinIdx) (PathP BinIdx)} (h:TagMat4 F r)
include h
/-- 双向比较证映射保持r.N -/
theorem TagMat4.move {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (PathP BinIdx)) (a:ι → Tag (PathP BinIdx))
    (m:Matrix κ ι ℚ) (g:Equiv.Perm (SampSpace BinIdx)) (hb: ∀ k, (b k).c.IsNonnegativeFil) (ha: ∀ i, (a i).c.IsNonnegativeFil)
    (hg:IsRenaming g) :
    r.N (Tag.map (PathP.move g) ∘ b) (Tag.map (PathP.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, hJA⟩ := hg
  obtain ⟨I, hI, hb, ha⟩ := ((eventually_ge_atTop J).and ((atTop28 hb).and (atTop28 ha))).exists
  have hg := renamingA hJA hI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hb k).move hg) fun i => (ha i).move hg)
    ((h I b a m hb ha).congr fun j => ?_))
  obtain ⟨e, he⟩ := elimInrIffLab hg j
  refine Eq.trans ?_ (comapSm15 F e ..)
  exact le_antisymm
    ((matComapSm (fun _ => (ImThrough.moveSm he _).2.up le_rfl) (fun _ => (ImThrough.moveSm he _).2.up le_rfl) m).sumLeCard F
      one_pos)
    ((matComapSm (fun _ => (ImThrough.moveSm he _).1.up le_rfl) (fun _ => (ImThrough.moveSm he _).1.up le_rfl) m).sumLeCard F
      one_pos)
/-- 化简证r.ackMem为正 -/
private theorem TagMat4.ackPos {I:Finset BinIdx} {x:PathP BinIdx} (hx:TagH I x) (y:ℝ≥0) (β:ℝ) :
    0 < r.ackMem ⟨PathP.zero, 0⟩ ⟨evalIffEvalIff x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.differentialEqEval I (fun _ => x) (fun _ => hx.1) hx.valNonnegMat
  have h₁ := hN (fun _:Unit => (true, 0, 0)) (fun _:Unit => (true, y, β)) 1
  have h₂ := hr'.mat95.col (fun _:Unit => ⟨((0:ℝ≥0):ℝ) • ξ true, 0⟩) (fun _:Unit => ⟨(y:ℝ) • ξ true, 0⟩) 1 β
  have h₃ := hr'.pair ((y:ℝ) • ξ true) (((0:ℝ≥0):ℝ) • ξ true)
  have h₀:evalIffEvalIff x ((0:ℝ≥0):ℝ) = PathP.zero := ite_eq_left le_rfl
  simp only [Function.comp_def, Tag.up, zero_add] at h₂
  rw [PreTag.ackMem, ← h₀, h₁, h₂]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_eq h₃.symm)
/-- 用外延性得0<evalIff22 r s a -/
private theorem TagMat4.evalIffPos {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    {s:FCS BinIdx ρ κ} {I:Finset BinIdx} (hs:s.IsAdmissible (TagH I)) {a:ℝ} (ha:0 ≤ a):0 < evalIff22 r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p:Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q:Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  let v:Matrix ρ κ ℚ := s.v.map (↑)
  have e:(1:Matrix Unit Unit ℚ) = (p*v:Matrix Unit κ ℚ)*q := by
    ext
    simp [p, q, v, Matrix.mul_apply, hi]
  refine (h.ackPos (hs.1 i) ⟨a, ha⟩ (a*s.β i)).trans_le ?_
  rw [PreTag.ackMem, e]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨evalIffEvalIff (s.x i) a, a*s.β i⟩) _ _ q fun i' _ hq => ?_).trans
    (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  obtain rfl:i' = i := (ite_ne_right_iff.1 hq).1
  exact le_rfl
/-- 由zero_mul推得limNe -/
theorem TagMat4.limNe (hF:F.IsPoslyHomog) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ) (hs:s.IsAdmissible (LocAux I E)) {L:ℝ} (hL:0 < L) :
    Tendsto (fun j => (polyNonneg F.toTensVal (inlInr8 E j L)).sSup2 (limNe s I E j) (inl12 s I E j)-L*smFunc I j) elimNe
      (𝓝 (L*Real.log (evalIff22 r s (1/L)))) := by
  have hon (i):TagH I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.evalIffPos ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE: ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP:Tendsto (fun j => (ImThrough.adjProps s I j L fun i => single5 (s.x i)).ex F L) elimNe (𝓝 (evalIff22 r s (1/L))) :=
    (h I (fun _:ρ => ⟨PathP.zero, 0⟩) (fun i => ⟨evalIffEvalIff (s.x i) (1/L), 1/L*s.β i⟩) _ (fun _ => evalIff10 I)
      fun i => (hon i).evalIffEvalIff _).congr fun j => (ImThrough.singleEqAdj I j F hL hF fun i => (hon i).1.1).symm
  have hR:Tendsto (fun j => (∑ e ∈ E, e)*derivW j) elimNe (𝓝 0) := by
    simpa using (FlatRec.tendstoTop2.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have hupAux := hP.mul ((hR.mul_const (7*(Real.log (Fintype.card κ)+Real.log (Fintype.card ρ)) +
    Real.pi*Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at hupAux
  have hW:Tendsto (fun j => (ImThrough.inlInrInl s I E j L).ex F L) elimNe (𝓝 (evalIff22 r s (1/L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP hupAux (fun j => ImThrough.singleBd2 I j F hL fun i => (hs.1 i).2.2)
      fun j => ImThrough.singleBd I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (FlatRec.valPos10 j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he) (FlatRec.valPos10 j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [kronT.exp20 F L fun h0 => hj.ne' (kronT.valEqZero147 F L h0), Real.log_exp, mul_div_cancel₀ _ hL.ne']
  rfl
end APF.FlatR
end
end

/- P.M97037 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.FlatLeTop
variable {F:Flat} {I:Finset BinIdx} {x:PathP BinIdx} {j:ℕ}
/-- 由单调性证明valFilter -/
theorem valFilter (I:Finset BinIdx): ∀ᶠ j in (elimNe:Filter ℕ), Nonempty (DyadSample I j) :=
  ((eventually_ge_atTop #I).mono fun _ => DyadSample.nonempPushforward).filter_mono Nat.hyperfilter_le_atTop
/-- 推出∃ω,(cmFld2 I j x).T ω≠0 -/
theorem valNeZero76 [Nonempty (DyadSample I j)] (x:PathP BinIdx): ∃ ω, (cmFld2 I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (DyadSample I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1:(cmFld2 I j x).T ω (Option.rec ω fun e => ω.lab (x e)) = 0 := congrFun h _
  simp [cmFld2, cProps3] at h1
/-- 化简证极限为零 -/
theorem tendstoGtEvalIff (I:Finset BinIdx) (x:PathP BinIdx) {a:ℝ} (ha:0 ≤ a) :
    Tendsto (fun j => ((cmFld2 I j x).evalIff a).idealMem) atTop (𝓝 0) := by
  simpa only [mvMat.evalIffEqMul3 _ ha, mul_zero] using (tendstoGtTop12 I x).const_mul a
/-- 双向比较核对Tendsto条件 -/
theorem tendstoGtEvalIff3 (hF:F.IsPoslyHomog) (hx:x.FSF) (hvAux:FlatNeUF F I x) {s a:ℝ} (hs:0 < s) (ha:0 ≤ a) :
    Tendsto (fun j => (evalEqZero s (mvMat.sub9 _) ((cmFld2 I j x).evalIff (s*a))).ex F s) elimNe
      (𝓝 (Real.exp (a^2*valBd22 I x^2/2))) := by
  refine (hvAux.one a ha).congr fun j => ?_
  have h := kronT.evalIffE4 F (G := 1) hF (evalEqZero 1 (mvMat.sub9 _) ((cmFld2 I j x).evalIff a)) hs
  rw [← evalIff11, evalIffId6, evalIffE, mul_one] at h
  rw [h]
  exact le_antisymm (kronT.ZXH.sumLeCard F (mat132 (mvMat.ZXH.reflA _) (eqvEvalIff hx ha).1) one_pos)
    (kronT.ZXH.sumLeCard F (mat132 (mvMat.ZXH.reflA _) (eqvEvalIff hx ha).2) one_pos)
/-- 由单调性核对Tendsto条件 -/
theorem tendstoGtEvalIff2 (hF:F.IsPoslyHomog) (hx:x.FSF) (hvAux:FlatNeUF F I x) {s a:ℝ} (hs:0 < s) (ha:0 ≤ a) :
    Tendsto (fun j => (evalEqZero s (mvMat.sub9 _) ((cmFld2 I j x).evalIff (s*a))).zMod7 F) elimNe
      (𝓝 (s*(a^2*valBd22 I x^2/2))) := by
  have h := ((tendstoGtEvalIff3 hF hx hvAux hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((valFilter I).mono fun j hj => ?_)
  beta_reduce
  rw [exp7 F (valNeZero156 s (by exact valNeZero76 x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']
/-- 由apply_ite推得tendstoGtAdj -/
theorem tendstoGtAdj (hF:F.IsPoslyHomog) (hx:x.FSF) (hvAux:FlatNeUF F I x) {s a:ℝ} (hs:0 < s) (ha:0 ≤ a)
    (β:ℝ):Tendsto (fun j => (adj5 s ((cmFld2 I j x).evalIff (s*a)) (s*β)).ex F s) elimNe
      (𝓝 (expMax (a*valBd22 I x) β 0)) := by
  refine (hvAux.two a ha β).congr fun j => ?_
  have h := evalIffId3 F hF hs 1 1 (fun _:Unit => mvMat.sub9 _)
    (fun o:Bool => if o then ((cmFld2 I j x).evalIff a).up β else mvMat.sub9 _) fun _ _ => 1
  simp only [apply_ite (mvMat.evalIff · s), evalIffId6, evalIffId14, evalIffE, mul_one] at h
  rw [adj5, h]
  refine le_antisymm (kronT.ZXH.sumLeCard F (matComapSm (fun _ => mvMat.ZXH.reflA _) (fun o => ?_) _) one_pos)
    (kronT.ZXH.sumLeCard F (matComapSm (fun _ => mvMat.ZXH.reflA _) (fun o => ?_) _) one_pos)
  · cases o
    · exact mvMat.ZXH.reflA _
    · exact (eqvEvalIff hx ha).1.up le_rfl
  · cases o
    · exact mvMat.ZXH.reflA _
    · exact (eqvEvalIff hx ha).2.up le_rfl
end APF.FlatR.FlatLeTop
end
end

/- P.M34604 -/
section
open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace APF.FlatR.SizedPr
variable {F F':Flat} {I:Finset BinIdx} {x:PathP BinIdx} {r:CardMono (PathP BinIdx) (PathP BinIdx)}
/-- 推出evalIffEvalIff x 0=PathP.zero -/
theorem evalIffE3 (x:PathP BinIdx):evalIffEvalIff x 0 = PathP.zero := ite_eq_left le_rfl
/-- 核对幂与entProfilePair相等 -/
theorem pow319 (I:Finset BinIdx) (x:PathP BinIdx):valBd22 I x^2 = PathP.entProfilePair I x x :=
  Real.sq_sqrt (valNonneg53 I x)
/-- 由同余性得FlatNeUF F I x -/
theorem evalIffNegZero (h:TagMat4 F r) (hx:TagH I x)
    (one: ∀ y ≥ (0:ℝ), r.ackMem ⟨PathP.zero, 0⟩ ⟨evalIffEvalIff x y, 0⟩ = Real.exp (y^2*valBd22 I x^2/2))
    (two: ∀ y ≥ (0:ℝ), ∀ β, r.mat112 (fun _:Unit => ⟨PathP.zero, 0⟩)
      (fun o:Bool => if o then ⟨evalIffEvalIff x y, β⟩ else ⟨PathP.zero, 0⟩) = expMax (y*valBd22 I x) β 0) :
    FlatNeUF F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _:Unit => ⟨PathP.zero, 0⟩) (fun _:Unit => ⟨evalIffEvalIff x y, 0⟩) 1 (fun _ => evalIff10 I)
      fun _ => hx.evalIffEvalIff y).congr fun j => ?_
    simp only [neg_zero, onePtE2]
    rw [adjIdId]
    exact leMatEq one_pos evalIff13 (eqvA2 _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _:Unit => ⟨PathP.zero, 0⟩) (fun o:Bool => if o then ⟨evalIffEvalIff x y, β⟩ else ⟨PathP.zero, 0⟩)
      (fun _ _ => 1) (fun _ => evalIff10 I) fun o => ?_).congr fun j => leAntisymmEq one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [evalIff10 I, hx.evalIffEvalIff y]
    · rw [neg_zero, onePtE2]
      exact evalIff13
    · cases o
      · change ((cmFld2 I j PathP.zero).up 0).MvPLenD
        rw [onePtE2]
        exact evalIff13
      · exact eqvA2 _
/-- 验证高斯模型的EuclideanInner -/
theorem chainGt (h0:MatTag r) (hx:TagH I x) :
    EuclideanInner r (fun _:Bool => evalIffEvalIff x) (fun _:Bool => evalIffEvalIff x) fun _ _ => PathP.entProfilePair I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.valNonnegMat
/-- 改写得FlatNeUF F I x -/
theorem chainGtPow2 (h:TagMat4 F r) (h0:MatTag r) (hx:TagH I x):FlatNeUF F I x := by
  have hf := chainGt h0 hx
  refine evalIffNegZero h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.ackEqExp (fun _ => evalIffE3 x) (fun _ => evalIffE3 x) true hy, pow319, sub_zero, zero_add]
  · exact hf.matEqMul13 (fun _ => evalIffE3 x) (fun _ => evalIffE3 x) true hy β 0
/-- 逐点得FlatNeUF F' I x -/
theorem chainGtPow (hm:ExpMul F F') (h:TagMat4 F r) (h0:MatTag r) (hx:TagH I x):FlatNeUF F' I x := by
  have hf := chainGt h0 hx
  refine evalIffNegZero (h.matGroup hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [ackMemE, hf.ackEqExp3 (fun _ => evalIffE3 x) (fun _ => evalIffE3 x) true hy, pow319, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.matEqMul16 (fun _ => evalIffE3 x) (fun _ => evalIffE3 x) true hy β 0)
    refine congrArg NNReal.toReal ((r.tagE _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
/-- 分类时用差控制gsReal2 -/
theorem subBd20 {σ:ℝ} (hσ:0 < σ) (b:ℝ):gsReal2 σ b ≤ 1-gsReal2 σ (-b) := by
  have hmeas:MeasurableSet {z:ℝ | -b ≤ σ*z} := measurableSet_le measurable_const (by fun_prop)
  have hneg:(gaussianReal 0 1).map (fun z:ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym:gsReal2 σ b = (gaussianReal 0 1).real {z | σ*z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), gsReal2]
    congr 1
    ext z
    simp
  have hsub:{z | σ*z ≤ -b} ⊆ {z | -b ≤ σ*z}ᶜ ∪ {-b/σ} := fun z hz => by
    by_cases h: -b ≤ σ*z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom:(gaussianReal 0 1).real {-b/σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc gsReal2 σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ*z}ᶜ ∪ {-b/σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ*z}ᶜ+(gaussianReal 0 1).real {-b/σ} := measureReal_union_le _ _
    _ = 1-gsReal2 σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, gsReal2]
end APF.FlatR.SizedPr
end
end

/- P.M97905 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.FlatLeTop
section dAt
variable (F:Flat) {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] {c:mvMat A} (n:ℕ) {h:ℝ}
omit [DecidableEq A] in
/-- 用zMod7控制对数 -/
theorem zLeInl (hh:0 ≤ h) (hc: ∃ ω, c.T ω ≠ 0) :
    (adjSubmodules (1+h) c n).zMod7 F-(1+h+7*c.idealMem)*Real.log (n+1) -
      n*(evalEqZero (1+h) (mvMat.sub9 A) c).zMod7 F ≤
    (evalEqZero 1 ((recInl3 c n 1 h).up (-(recInl3 c n 1 h).mvP4 F)) (mvMat.sub9 A)).zMod7 F := by
  have h2 := mvPLeLog F c n zero_le_one hh hc
  have h3 := adjLeMod F c n zero_le_one hh hc le_rfl
  rw [zMod86, adjSubmodules]
  linarith
omit [DecidableEq A] in
/-- 清分母时用对数控制zMod7 -/
theorem recInlLeMod (hh:0 ≤ h) (hc: ∃ ω, c.T ω ≠ 0) :
    (evalEqZero 1 ((recInl3 c n 1 h).up (-(recInl3 c n 1 h).mvP4 F)) (c.evalIff (h/(1+h)))).zMod7 F ≤
      (n+h/(1+h))*(evalEqZero (1+h) (mvMat.sub9 A) c).zMod7 F +
      (evalEqZero (1+h) (mvMat.sub9 A) (c.evalIff 0)).zMod7 F/(1+h)-(adjSubmodules (1+h) c n).zMod7 F +
      (1+7*(1+h/(1+h))*c.idealMem)*Real.log (n+1) := by
  have h1 := zModBd11 F 1 (recInlNeZero c n hc valNeZero43 1 (δ := 1) (h := h)) valNeZero43
    (recInlNeZero c n hc valNeZero43 0)
  have h3 := adjLeMod F c n zero_le_one hh hc le_rfl
  have h4 := evalIffLeMod F c n one_pos hh hc le_rfl
  rw [zEqZero6 F zero_le_one] at h1
  rw [zMod86, adjSubmodules]
  have hl:1+h ≠ 0 := by positivity
  set P := (evalEqZero (1+h) (mvMat.sub9 A) c).zMod7 F
  set P₀ := (evalEqZero (1+h) (mvMat.sub9 A) (c.evalIff 0)).zMod7 F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n+1)
  have collect:h/(1+h)*((n+1)*(P+(1+h)*Λ)+7*c.idealMem*ν) +
      1/(1+h)*(n*(P+(1+h)*Λ)+(P₀+(1+h)*Λ)) =
      (n+h/(1+h))*P+P₀/(1+h)+(1+h)*(n+1)*Λ+7*(h/(1+h))*c.idealMem*ν := by
    field_simp
    ring
  linarith
end dAt
/-- 取evConstLt为Ξ^2*σ^2/2-Ξ*b -/
def evConstLt (σ b:ℝ) (Ξ:ℕ):ℝ := Ξ^2*σ^2/2-Ξ*b
/-- 用下取整定义ackBd -/
def ackBd (σ b:ℝ) (Ξ:ℕ):ℕ := ⌊Real.exp (evConstLt σ b Ξ)/Ξ⌋₊
/-- 环化简证(evConstLt的收敛性 -/
theorem tendstoTop17 {σ:ℝ} (hσ:0 < σ) (b:ℝ):Tendsto (evConstLt σ b) atTop atTop := by
  have h1:Tendsto (fun Ξ:ℕ => (Ξ:ℝ)*(σ^2/2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [evConstLt]
  ring
/-- 化简证线性组合证极限为零 -/
theorem tendstoGtAckBd2 {σ:ℝ} (hσ:0 < σ) (b:ℝ) :
    Tendsto (fun Ξ => ((ackBd σ b Ξ:ℝ)+1)/Real.exp (evConstLt σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (tendstoTop17 hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3:(ackBd σ b Ξ:ℝ) ≤ Real.exp (evConstLt σ b Ξ)/Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith
/-- 用对数控制差 -/
theorem logBd452 (σ b:ℝ) {Ξ:ℕ} (powerSeriesCoeff_13:0 < Ξ):evConstLt σ b Ξ-Real.log Ξ ≤ Real.log (ackBd σ b Ξ+1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (evConstLt σ b Ξ)/Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h
variable {F:Flat} {I:Finset BinIdx} {x:PathP BinIdx} {b ε:ℝ}
/-- 用evalIff定义cProps10 -/
abbrev cProps10 (I:Finset BinIdx) (x:PathP BinIdx) (ε:ℝ) (Ξ j:ℕ):mvMat (DyadSample I j) :=
  (cmFld2 I j x).evalIff ((1+ε)*Ξ)
/-- 按定义，把cProps化为up -/
theorem recInlE (Ξ j:ℕ):cProps F I x b ε Ξ j = (recInl3 (cProps10 I x ε Ξ j) (ackBd (valBd22 I x) b Ξ) 1 ε).up
    (-(recInl3 (cProps10 I x ε Ξ j) (ackBd (valBd22 I x) b Ξ) 1 ε).mvP4 F) := by
  rw [cProps10, mul_comm]
  rfl
/-- 高斯模型中极限为零 -/
theorem tendstoGtIdealMem (hε:0 ≤ ε) (Ξ:ℕ):Tendsto (fun j => (cProps10 I x ε Ξ j).idealMem) elimNe (𝓝 0) :=
  (tendstoGtEvalIff I x (by positivity)).mono_left Nat.hyperfilter_le_atTop
variable (hF:F.IsPoslyHomog) (hx:x.FSF) (hσ:0 < valBd22 I x) (hvAux:FlatNeUF F I x) (hε:0 < ε)
include hF hx hσ hvAux hε
/-- 化简证最终满足积条件 -/
theorem elimNeLeBd {ϑ:ℝ} (h0:0 < ϑ) (hValuePos_4:ϑ < 1-gsReal2 (valBd22 I x) b) :
    ∀ᶠ Ξ:ℕ in atTop, ∀ᶠ j in (elimNe:Filter ℕ),
      (1+ε)*(Real.log (ackBd (valBd22 I x) b Ξ+1)+ackBd (valBd22 I x) b Ξ*(Ξ^2*valBd22 I x^2/2)+Real.log ϑ) ≤
        (adjSubmodules (1+ε) (cProps10 I x ε Ξ j) (ackBd (valBd22 I x) b Ξ)).zMod7 F := by
  have hl:0 < 1+ε := by positivity
  have hdivAux := tendstoGtAckBd2 hσ b
  have hlim := (tendstoGtExpMax (valBd22 I x) b).sub hdivAux
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt hValuePos_4, hdivAux.eventually_le_const one_pos] with Ξ h1 h2
  have hT := tendstoGtAdj hF hx hvAux hl Ξ.cast_nonneg (-(Ξ*b))
  obtain ⟨N, hN, hexpAux⟩ := tendstoLeExp F elimNe (valFilter I) hl (tendstoGtIdealMem hε.le Ξ)
    (tendstoGtEvalIff3 hF hx hvAux hl Ξ.cast_nonneg) hT (ackBd (valBd22 I x) b Ξ)
  have hQ:Real.exp (-(Ξ*b))*Real.exp (Ξ^2*valBd22 I x^2/2) = Real.exp (evConstLt (valBd22 I x) b Ξ) := by
    rw [← Real.exp_add, evConstLt, neg_add_eq_sub]
  have hlowAux := powLeN (ge_of_tendsto' hT fun _ => kronT.valNonneg16 F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) hexpAux
  rw [hQ] at hlowAux
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le hlowAux
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have hNeA:(adjSubmodules (1+ε) (cProps10 I x ε Ξ j) (ackBd (valBd22 I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [kronT.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [exp7 F hNeA] at hj
  have diffExp := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at diffExp
/-- 线性组合证明elimNeLeMod -/
theorem elimNeLeMod {ϑ m:ℝ} (h0:0 < ϑ) (hValuePos_4:ϑ < 1-gsReal2 (valBd22 I x) b) (hm:m < (1+ε)*Real.log ϑ) :
    ∀ᶠ Ξ:ℕ in atTop, ∀ᶠ j in (elimNe:Filter ℕ), m ≤ (evalEqZero 1 (cProps F I x b ε Ξ j) (mvMat.sub9 _)).zMod7 F := by
  filter_upwards [elimNeLeBd hF hx hσ hvAux hε h0 hValuePos_4] with Ξ powerSeriesCoeff_13
  set n := ackBd (valBd22 I x) b Ξ
  have hP := tendstoGtEvalIff2 hF hx hvAux (s := 1+ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ^2*valBd22 I x^2/2
  have hlim := (((((tendstoGtIdealMem (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1+ε)).mul_const
    (Real.log (n+1))).const_sub ((1+ε)*(Real.log (n+1)+n*K+Real.log ϑ))).sub (hP.const_mul (n:ℝ))
  filter_upwards [powerSeriesCoeff_13, valFilter I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := zLeInl F n hε.le (c := cProps10 I x ε Ξ j) (valNeZero76 x)
  rw [recInlE]
  linarith
/-- 选取C控制zMod7 -/
theorem atTopLeLog: ∃ C:ℝ, ∀ᶠ Ξ:ℕ in atTop, ∀ᶠ j in (elimNe:Filter ℕ),
    (evalEqZero 1 (cProps F I x b ε Ξ j) ((cmFld2 I j x).evalIff (ε*Ξ))).zMod7 F ≤ ε*Ξ*b+ε*Real.log Ξ+C := by
  have hl:0 < 1+ε := by positivity
  obtain ⟨ϑ, h0, hValuePos_4⟩ := exists_between (sub_pos.2 (oneBd10 hσ b))
  refine ⟨1-(1+ε)*Real.log ϑ, ?_⟩
  filter_upwards [elimNeLeBd hF hx hσ hvAux hε h0 hValuePos_4, eventually_gt_atTop 0] with Ξ powerSeriesCoeff_13 hpos
  have hν := mul_le_mul_of_nonneg_left (logBd452 (valBd22 I x) b hpos) hε.le
  rw [evConstLt] at hν
  set n := ackBd (valBd22 I x) b Ξ
  have hP := tendstoGtEvalIff2 hF hx hvAux hl Ξ.cast_nonneg
  set K := Ξ^2*valBd22 I x^2/2
  have hP₀ := tendstoGtEvalIff2 hF hx hvAux hl le_rfl
  have hlim := (((hP.const_mul (n+ε/(1+ε))).add (hP₀.div_const (1+ε))).sub_const
    ((1+ε)*(Real.log (n+1)+n*K+Real.log ϑ))).add
    ((((tendstoGtIdealMem (I := I) (x := x) hε.le Ξ).const_mul (7*(1+ε/(1+ε)))).const_add 1).mul_const
      (Real.log (n+1)))
  have hK:(n+ε/(1+ε))*((1+ε)*K) = (1+ε)*(n*K)+ε*K := by field_simp
  filter_upwards [powerSeriesCoeff_13, valFilter I, hlim.eventually_lt_const
    (u := ε*Ξ*b+ε*Real.log Ξ+(1-(1+ε)*Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := recInlLeMod F n hε.le (c := cProps10 I x ε Ξ j) (valNeZero76 x)
  have hbEq:ε/(1+ε)*((1+ε)*Ξ) = ε*Ξ := by field_simp
  rw [evalIffE, evalIffE, hbEq, zero_mul] at h4
  rw [mul_zero] at h3
  rw [recInlE]
  linarith
end APF.FlatR.FlatLeTop
end
end

/- P.M98607 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open FlatLeTop
variable {F:Flat} {I:Finset BinIdx} {x:PathP BinIdx} {b ε δ:ℝ}
/-- 改写证mvP4为零 -/
private theorem evalIffEqZero_2 (hF:F.IsPoslyHomog) (hδ:0 ≤ δ) (Ξ j:ℕ):((cProps F I x b ε Ξ j).evalIff δ).mvP4 F = 0 := by
  rw [evalIffEqMvP F hF hδ, recInlE, mvP114, add_neg_cancel, mul_zero]
/-- 改写证T非零 -/
private theorem evalIffNeZero {Ξ j:ℕ} [Nonempty (DyadSample I j)] {u:mvMat (DyadSample I j)} (hu: ∃ ω, u.T ω ≠ 0) (s:ℝ) :
    (evalEqZero s ((cProps F I x b ε Ξ j).evalIff δ) u).T ≠ 0 := by
  have h := recInlNeZero (cProps10 I x ε Ξ j) (ackBd (valBd22 I x) b Ξ) (δ := 1) (h := ε) (valNeZero76 x) hu s
  rw [recInlE]
  exact h
/-- 改写估计zMod7的上界 -/
private theorem evalIffBd4 (hF:F.IsPoslyHomog) (hδ:0 ≤ δ) {Ξ j:ℕ} [Nonempty (DyadSample I j)] (s a:ℝ) :
    (evalEqZero s ((cProps F I x b ε Ξ j).evalIff δ) ((cmFld2 I j x).evalIff a)).zMod7 F ≤
      (evalEqZero s (mvMat.sub9 _) ((cmFld2 I j x).evalIff a)).zMod7 F := by
  have h := zModBd11 F s (τ := (cProps F I x b ε Ξ j).evalIff δ) (u := (cmFld2 I j x).evalIff a)
    (evalIffNeZero (valNeZero76 x) s) (valNeZero76 x) (evalIffNeZero valNeZero43 0)
  rwa [evalIffEqZero_2 hF hδ, add_zero] at h
/-- 高斯模型中mvP4为零 -/
theorem evalIffEqZero (hF:F.IsPoslyHomog) (hδ:0 ≤ δ) (Ξ:ℕ) {j:ℕ} (_hj: #I ≤ j) :
    ((cProps F I x b ε Ξ j).evalIff δ).mvP4 F = 0 := evalIffEqZero_2 hF hδ Ξ j
/-- 改写证最终满足和条件 -/
theorem idealLeAdd (hε:0 ≤ ε) (Ξ:ℕ): ∀ᶠ j in atTop, (cProps F I x b ε Ξ j).idealMem ≤ 2+ε := by
  filter_upwards [(tendstoGtEvalIff I x (a := (1+ε)*Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := DyadSample.nonempPushforward h2
  have h3 := idealMemBd2 (cProps10 I x ε Ξ j) (ackBd (valBd22 I x) b Ξ) zero_le_one hε
  rw [recInlE]
  exact h3.trans (by linarith)
/-- 化简估计zMod7的上界 -/
private theorem zLeEvalIff (hF:F.IsPoslyHomog) (hδ:δ ∈ Set.Ioc (0:ℝ) 1) {Ξ j:ℕ} [Nonempty (DyadSample I j)] :
    (evalEqZero 1 (cProps F I x b ε Ξ j) (mvMat.sub9 _)).zMod7 F ≤
      (evalEqZero 1 ((cProps F I x b ε Ξ j).evalIff δ) (mvMat.sub9 _)).zMod7 F := by
  have conv := evalIffBd3 F (evalIffNeZero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (valNeZero43 (A := DyadSample I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := evalIffEqMod F hF 1 hδ.1.le (cProps F I x b ε Ξ j) (mvMat.sub9 _)
  have h0:(evalEqZero 0 ((cProps F I x b ε Ξ j).evalIff δ) (mvMat.sub9 _)).zMod7 F = 0 := evalIffEqZero_2 hF hδ.1.le Ξ j
  simp only [evalIffId6, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1
/-- 分情形核对evalEqZero条件 -/
theorem elimNeLeEvalIff (hF:F.IsPoslyHomog) (hx:TagH I x) (hσ:0 < valBd22 I x) (hvAux:FlatNeUF F I x) (hε:0 < ε)
    (hδ:δ ∈ Set.Ioc (0:ℝ) 1) {p:ℝ} (hp:p < (1-gsReal2 (valBd22 I x) b)^(1+ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimNe:Filter ℕ), p ≤ (evalEqZero 1 ((cProps F I x b ε Ξ j).evalIff δ) (mvMat.sub9 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (kronT.valNonneg16 F _ _)
  have hl:0 < 1+ε := by positivity
  have hΦ := sub_pos.2 (oneBd10 hσ b)
  have diffExp:Real.log p/(1+ε) < Real.log (1-gsReal2 (valBd22 I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, ht1Aux, ht2Aux⟩ := exists_between diffExp
  have hm:Real.log p < (1+ε)*Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [elimNeLeMod hF hx.1.1 hσ hvAux hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 ht2Aux) hm] with Ξ powerSeriesCoeff_13
  filter_upwards [powerSeriesCoeff_13, valFilter I] with j h1 h2
  rw [exp7 F (evalIffNeZero valNeZero43 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (zLeEvalIff hF hδ)
/-- 清分母证最终满足zMod7条件 -/
private theorem elimNeLeM (hF:F.IsPoslyHomog) (hx:x.FSF) (hσ:0 < valBd22 I x) (hvAux:FlatNeUF F I x) (hε:0 < ε)
    (hδ:0 < δ) {y m:ℝ} (hy0:0 ≤ y) (hm:y*b < m): ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimNe:Filter ℕ),
      (evalEqZero δ ((cProps F I x b ε Ξ j).evalIff δ) ((cmFld2 I j x).evalIff y)).zMod7 F ≤ m := by
  obtain ⟨C, hC⟩ := atTopLeLog (b := b) hF hx hσ hvAux hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have diffExp := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have equationA := (((diffExp.add (hinv.const_mul (C/ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have hbig := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, equationA, hbig, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos:0 < δ*ε*Ξ := by positivity
  set θ := y/(δ*ε*Ξ) with hθ
  have hOneLeExp:θ ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((tendstoGtEvalIff2 hF hx hvAux hδ le_rfl).const_mul (1-θ)).add_const
    (θ*(δ*(ε*Ξ*b+ε*Real.log Ξ+C)))
  have hvalAux:θ*(δ*(ε*Ξ*b+ε*Real.log Ξ+C)) = y*(b+(Real.log Ξ/Ξ+C/ε*(Ξ:ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, valFilter I, hlim.eventually_lt_const (u := m) (by simpa [hvalAux] using h2)]
    with j h5 h6Aux h7
  have conv := evalIffBd3 F (evalIffNeZero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (valNeZero76 (I := I) (j := j) x) 0) δ δ (δ*0) (δ*(ε*Ξ)) hOneLeExp
  have hs:(1-θ)*δ+θ*δ = δ := by ring
  have ha:(1-θ)*(δ*0)+θ*(δ*(ε*Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := evalIffEqMod F hF 1 hδ.le (cProps F I x b ε Ξ j) ((cmFld2 I j x).evalIff (ε*Ξ))
  rw [mul_one, evalIffE] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (evalIffBd4 (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ*0)) (sub_nonneg.2 hOneLeExp.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) hOneLeExp.1
  linarith
/-- 清分母证最终满足ex条件 -/
theorem elimNeLeP (hF:F.IsPoslyHomog) (hx:TagH I x) (hσ:0 < valBd22 I x) (hvAux:FlatNeUF F I x) (hε:0 < ε)
    (hδ:δ ∈ Set.Ioc (0:ℝ) 1) {y:ℝ} (hy0:0 ≤ y) {p:ℝ} (hp:Real.exp (y*b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimNe:Filter ℕ),
      (evalEqZero 1 ((cProps F I x b ε Ξ j).evalIff δ) (cmFld2 I j (evalIffEvalIff x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, hm2Aux⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y^2*valBd22 I x^2/2/δ+1 with hK
  have hcont:Tendsto (fun θ:ℝ => (1-θ)*m+θ*K) (𝓝[>] 0) (𝓝 ((1-0)*m+0*K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, hMatE14, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using hm2Aux)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ+(1-δ)/θ with hS
  have hSBd5:δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le hSBd5
  have hfarAux := tendstoGtEvalIff2 hF hx.1.1 hvAux hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at hfarAux
  have hlt:S*((y/S)^2*valBd22 I x^2/2) < K := by
    have h1:S*((y/S)^2*valBd22 I x^2/2) = y^2*valBd22 I x^2/2/S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y^2*valBd22 I x^2/2) (by positivity) hδ.1 hSBd5
    linarith
  filter_upwards [elimNeLeM hF hx.1.1 hσ hvAux hε hδ.1 hy0 hm1] with Ξ powerSeriesCoeff_13
  filter_upwards [powerSeriesCoeff_13, valFilter I, hfarAux.eventually_lt_const hlt] with j h1 h2 h3
  have conv := evalIffBd3 F (evalIffNeZero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (valNeZero76 (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs:(1-θ)*δ+θ*S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha:(1-θ)*y+θ*y = y := by ring
  rw [hs, ha] at conv
  have opTgt := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have signE := mul_le_mul_of_nonneg_left ((evalIffBd4 (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (kronT.ZXH.sumLeCard F (mat132 (mvMat.ZXH.reflA _) (eqvEvalIff hx.1.1 hy0).1) one_pos).trans ?_
  rw [exp7 F (evalIffNeZero (by exact valNeZero76 x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith
end APF.FlatR
end
end

/- P.M63593 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.SizedPr
/-- 取满足TagH I x的子型 -/
abbrev MatCarrier4 (I:Finset BinIdx):Type := {x:PathP BinIdx // TagH I x}
/-- 按条件筛出MatCarrier -/
abbrev MatCarrier (I:Finset BinIdx):Type := {p:PathP BinIdx × ℝ // TagH I p.1 ∧ 0 < valBd22 I p.1}
/-- 由MatCarrier4构造SmBd2 -/
abbrev SmBd2 (I:Finset BinIdx):Type := MatCarrier4 I ⊕ MatCarrier I
open Classical in
/-- 定义extendH -/
def extendH (I:Finset BinIdx) (x:PathP BinIdx):SmBd2 I := .inl (if h:TagH I x then ⟨x, h⟩ else ⟨PathP.zero, evalIff10 I⟩)
open Classical in
/-- 按条件分段定义inrExtend2 -/
def inrExtend2 (I:Finset BinIdx) (x:PathP BinIdx) (b:ℝ):SmBd2 I :=
  if h:TagH I x ∧ 0 < valBd22 I x then .inr ⟨(x, b), h⟩ else extendH I PathP.zero
variable {F F':Flat} {I:Finset BinIdx} {x:PathP BinIdx}
/-- 改写得extendH I x=.inl ⟨x,hx⟩ -/
theorem extendEqExtend (hx:TagH I x):extendH I x = .inl ⟨x, hx⟩ := by rw [extendH, dite_eq_left hx]
/-- 核对inrExtend2与inr相等 -/
theorem inr7 (hx:TagH I x) (hσ:0 < valBd22 I x) (b:ℝ):inrExtend2 I x b = .inr ⟨(x, b), hx, hσ⟩ :=
  dite_eq_left (And.intro hx hσ)
/-- 取ValCarrier为ℕ×ℕ×ℕ -/
abbrev ValCarrier:Type := ℕ × ℕ × ℕ
/-- 由isHomEqMat构造valBd6 -/
abbrev valBd6:Ultrafilter ValCarrier := isHomEqMat elimNe (isHomEqMat elimNe elimNe)
/-- 由isHomEqMat构造dualNum2 -/
abbrev dualNum2:Ultrafilter (ℕ × ValCarrier) := isHomEqMat elimNe valBd6
/-- 由单调性证最终有p σ -/
theorem valFilter3 {p:ValCarrier → Prop}
    (h: ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimNe:Filter ℕ), p (n, Ξ, j)): ∀ᶠ σ in (valBd6:Filter ValCarrier), p σ :=
  filterIff3.2 ((h.filter_mono elimNeLeTop2).mono fun _ hn => filterIff3.2 (hn.filter_mono elimNeLeTop2))
/-- 最终有p z -/
theorem dualFilter3 {p:ℕ × ValCarrier → Prop}
    (h: ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimNe:Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (dualNum2:Filter (ℕ × ValCarrier)), p z :=
  filterIff3.2 (Eventually.of_forall fun m => valFilter3 (h m))
/-- 验证tendstoGtBd3 -/
theorem tendstoGtBd3:Tendsto (fun σ:ValCarrier => σ.2.2) valBd6 elimNe :=
  (tendstoFilter5 elimNe elimNe).comp (tendstoFilter5 elimNe (isHomEqMat elimNe elimNe))
/-- 验证tendstoGtNum -/
theorem tendstoGtNum:Tendsto (fun z:ℕ × ValCarrier => z.2.2.2) dualNum2 elimNe :=
  tendstoGtBd3.comp (tendstoFilter5 elimNe valBd6)
/-- 验证tendstoGtBd2 -/
theorem tendstoGtBd2:Tendsto (fun σ:ValCarrier => σ.2.2) valBd6 atTop := tendstoGtBd3.mono_right elimNeLeTop2
/-- 验证tendstoGtNum2 -/
theorem tendstoGtNum2:Tendsto (fun z:ℕ × ValCarrier => z.2.2.2) dualNum2 atTop :=
  tendstoGtNum.mono_right elimNeLeTop2
/-- 最终满足基数条件 -/
theorem dualFilter2 (I:Finset BinIdx): ∀ᶠ z in (dualNum2:Filter (ℕ × ValCarrier)), #I ≤ z.2.2.2 :=
  tendstoGtNum2.eventually (eventually_ge_atTop #I)
/-- 1/(m+1):ℝ属于Set.Ioc -/
theorem addIoc (m:ℕ):(1/(m+1):ℝ) ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (le_add_of_nonneg_left m.cast_nonneg) (by positivity)⟩
/-- 由cProps构造cProps6 -/
def cProps6 (F:Flat) (I:Finset BinIdx) (p:MatCarrier I) (σ:ValCarrier):mvMat (DyadSample I σ.2.2) :=
  cProps F I p.1.1 p.1.2 (1/(σ.1+1)) σ.2.1 σ.2.2
/-- 逐分支定义evalEqZero_3 -/
def evalEqZero_3 (F:Flat) (I:Finset BinIdx):SmBd2 I → ∀ z:ℕ × ValCarrier, mvMat (DyadSample I z.2.2.2)
  | .inl y, z => cmFld2 I z.2.2.2 y
  | .inr p, z => injEqMap (cProps6 F I) p z
/-- 用matGroup定义cProps4 -/
def cProps4 (F:Flat) (I:Finset BinIdx) (c:SmBd2 I) (z:ℕ × ValCarrier):mvMat (DyadSample I z.2.2.2) := (evalEqZero_3 F I c z).matGroup
/-- 把evalEqZero_3化为cmFld2 -/
theorem extendE (hx:TagH I x) (z:ℕ × ValCarrier):evalEqZero_3 F I (extendH I x) z = cmFld2 I z.2.2.2 x := by
  rw [extendEqExtend hx, evalEqZero_3]
/-- 由cProps4推得extendEqv -/
theorem extendEqv (hx:TagH I x) (z:ℕ × ValCarrier):(cProps4 F I (extendH I x) z).Eqv (cmFld2 I z.2.2.2 x) := by
  rw [cProps4, extendE hx]
  exact eqv12
/-- 由extendE推得extendEvalIff -/
theorem extendEvalIff (z:ℕ × ValCarrier):(evalEqZero_3 F I (extendH I PathP.zero) z).MvPLenD := by
  rw [extendE (evalIff10 I)]
  exact evalIff13
/-- 验证extendEvalIff4 -/
theorem extendEvalIff4 (z:ℕ × ValCarrier):(cProps4 F I (extendH I PathP.zero) z).MvPLenD := eqvEEqv (extendEvalIff z)
/-- 把matGroup化为evalEqZero_3 -/
theorem eIdEq (c:SmBd2 I) (z:ℕ × ValCarrier):(cProps4 F I c z).matGroup = evalEqZero_3 F I c z := eId4 _
/-- 构造IdealMem所需见证 -/
theorem valFilter2:IdealMem (valBd6:Filter ValCarrier) (cProps6 F I) := fun p =>
  ⟨3, valFilter3 (Eventually.of_forall fun n => Eventually.of_forall fun Ξ =>
    ((idealLeAdd (addIoc n).1.le Ξ).filter_mono elimNeLeTop2).mono fun _ hj =>
      hj.trans (by linarith [(addIoc n).2]))⟩
/-- 验证高斯模型的TendstoIdealMemH -/
theorem dualFilter:TendstoIdealMemH (dualNum2:Filter (ℕ × ValCarrier)) (evalEqZero_3 F I)
  | .inl y => (tendstoGtTop12 I y).comp tendstoGtNum2
  | .inr p => valFilter2.arFm3 p
/-- 化简验证TendstoIdealMemH -/
theorem dualFilter4:TendstoIdealMemH (dualNum2:Filter (ℕ × ValCarrier)) (cProps4 F I) := fun c => by
  simpa only [cProps4, mvMat.iSupSpaceEq] using dualFilter c
/-- 由单调性证最终满足mvP4条件 -/
theorem inrNonpos (hF:F.IsPoslyHomog) (p:MatCarrier I) :
    ∀ᶠ z in (dualNum2:Filter (ℕ × ValCarrier)), (evalEqZero_3 F I (.inr p) z).mvP4 F ≤ 0 :=
  (dualFilter2 I).mono fun z hz => (evalIffEqZero hF (addIoc z.1).1.le _ hz).le
/-- 选取y控制ex -/
theorem dualBd (hF:F.IsPoslyHomog) (k:SmBd2 I): ∃ y, TagH I y ∧ ∀ᶠ z in (dualNum2:Filter (ℕ × ValCarrier)),
    ∀ u, (evalEqZero 1 (evalEqZero_3 F I k z) u).ex F 1 ≤ (evalEqZero 1 (cmFld2 I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, Eventually.of_forall fun _ _ => le_rfl⟩
  · refine ⟨PathP.zero, evalIff10 I, (inrNonpos hF p).mono fun z hz u => (shiftUnfoldLe one_pos hz u).trans ?_⟩
    exact (leMatEq one_pos evalIff13 (eqvA2 u)).ge
/-- 选取B控制ex -/
theorem dualLeB (hm:ExpMul F F') (hF:F.IsPoslyHomog) (hF':F'.IsPoslyHomog) (c k:SmBd2 I) :
    ∃ B:ℝ, ∀ᶠ z in (dualNum2:Filter (ℕ × ValCarrier)), (evalEqZero 1 (evalEqZero_3 F I k z) (cProps4 F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := dualBd hF k
  obtain ⟨x, hx, hc⟩ := dualBd hF' c
  obtain ⟨B, hB⟩ := atTopLeB F' hy hx one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendstoGtNum2.eventually hB] with z hk hc hB
  calc (evalEqZero 1 (evalEqZero_3 F I k z) (cProps4 F' I c z)).ex F 1
      ≤ (evalEqZero 1 (cmFld2 I z.2.2.2 y) (evalEqZero_3 F' I c z).matGroup).ex F 1 := hk _
    _ = (evalEqZero 1 (evalEqZero_3 F' I c z) (cmFld2 I z.2.2.2 y).matGroup).ex F' 1 := transposeMatEq hm _ _
    _ ≤ (evalEqZero 1 (cmFld2 I z.2.2.2 x) (cmFld2 I z.2.2.2 y).matGroup).ex F' 1 := hc _
    _ = (evalEqZero 1 (cmFld2 I z.2.2.2 x) (cmFld2 I z.2.2.2 y)).ex F' 1 := leMatEq one_pos (eqvA2 _) eqv12
    _ ≤ B := hB
/-- 验证高斯模型的TagMat3 -/
abbrev DualFilter (F F':Flat) (I:Finset BinIdx) (r:CardMono (SmBd2 I) (SmBd2 I)):Prop :=
  TagMat3 F (dualNum2:Filter (ℕ × ValCarrier)) 1 (cProps4 F' I) (evalEqZero_3 F I) r
/-- 选取r满足DualFilter -/
theorem exDualOnePos (hm:ExpMul F F') (hF:F.IsPoslyHomog) (hF':F'.IsPoslyHomog) (I:Finset BinIdx) :
    ∃ r, DualFilter F F' I r ∧ r.LocSm2 :=
  exDataAtToNNReal F dualNum2 one_pos _ _ dualFilter4 dualFilter (dualLeB hm hF hF')
/-- 改写得DualFilter F' F I r.matGroup -/
theorem DualFilter.matGroup (hm:ExpMul F F') {r:CardMono (SmBd2 I) (SmBd2 I)} (h:DualFilter F F' I r) :
    DualFilter F' F I r.matGroup := by
  have h':TagMat3 F' (dualNum2:Filter (ℕ × ValCarrier)) 1 (cProps4 F I) (fun c z => (cProps4 F' I c z).matGroup) r.matGroup :=
    TagMat3.matGroup hm @h
  rwa [funext₂ eIdEq] at h'
end APF.FlatR.SizedPr
end
end

/- P.M85926 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.SizedPr
variable {F F':Flat} {I:Finset BinIdx} {x:PathP BinIdx} {r:CardMono (SmBd2 I) (SmBd2 I)}
/-- 将N值化为r₀.N b a m -/
theorem DualFilter.tagE2 {r₀:CardMono (PathP BinIdx) (PathP BinIdx)} (h:DualFilter F F' I r) (h₀:TagMat4 F r₀)
    {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (PathP BinIdx)) (a:ι → Tag (PathP BinIdx)) (m:Matrix κ ι ℚ)
    (hb: ∀ k, TagH I (b k).c) (ha: ∀ i, TagH I (a i).c) :
    r.N (Tag.map (extendH I) ∘ b) (Tag.map (extendH I) ∘ a) m = r₀.N b a m := by
  refine NNReal.coe_injective (tendsto_nhds_unique (h _ _ m) (((h₀ I b a m hb ha).comp tendstoGtNum).congr
    fun z => leAntisymmEq one_pos (fun k => ?_) (fun i => ?_) m))
  · simp only [Function.comp, Tag.map, extendE (hb k), one_mul]
    exact eqvA2 _
  · simp only [Function.comp, Tag.map, one_mul]
    exact eqv11 (eqvA (extendEqv (ha i) z)) _
/-- 验证高斯模型的r.TagMat2 -/
theorem DualFilter.inrExtend (hF:F.IsPoslyHomog) (h:DualFilter F F' I r) (p:MatCarrier I) :
    r.TagMat2 (.inr p) (extendH I PathP.zero) :=
  TagMat3.inrExtend F one_pos @h dualFilter (Eventually.of_forall fun z => (extendEvalIff z).2) (inrNonpos hF p)
/-- 验证高斯模型的r.TagMat -/
theorem DualFilter.inrExtend3 (hm:ExpMul F F') (hF':F'.IsPoslyHomog) (h:DualFilter F F' I r) (p:MatCarrier I) :
    r.TagMat (.inr p) (extendH I PathP.zero) :=
  PreTag.TagMat2.tagTranspose (DualFilter.inrExtend hF' (DualFilter.matGroup hm @h) p)
/-- 由同余性证明tendstoGtLog2 -/
theorem DualFilter.tendstoGtLog2 (h:DualFilter F F' I r) (p:MatCarrier I) (hx:TagH I x) :
    Tendsto (fun z:ℕ × ValCarrier => (evalEqZero 1 (evalEqZero_3 F I (.inr p) z) (cmFld2 I z.2.2.2 x)).ex F 1) dualNum2
      (𝓝 (r.ackMem ⟨.inr p, 0⟩ ⟨extendH I x, 0⟩)) :=
  (TagMat3.ackMem F @h _ _).congr fun z => leMatEq one_pos (eqvA2 _) (extendEqv hx z)
/-- 化简证最终满足幂条件 -/
theorem pLtPow {ϑ p:ℝ} (hp:p < ϑ): ∀ᶠ n:ℕ in atTop, p < ϑ^(1+(1/(n+1):ℝ)) := by
  have hexpAux:Tendsto (fun n:ℕ => 1+(1/(n+1):ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
  have hlim := (tendsto_const_nhds (x := ϑ)).rpow hexpAux (Or.inr one_pos)
  rw [Real.rpow_one] at hlim
  exact hlim.eventually_const_lt hp
/-- 用le_of_tendsto推出BelowKill2 -/
theorem DualFilter.target (hF:F.IsPoslyHomog) (h:DualFilter F F' I r) (hx:TagH I x) (hσ:0 < valBd22 I x)
    (hvAux:FlatNeUF F I x) (b:ℝ) :
    BelowKill2 r (extendH I PathP.zero) (fun y => extendH I (evalIffEvalIff x y)) (valBd22 I x) b (inrExtend2 I x b) := by
  rw [inr7 hx hσ]
  refine ⟨DualFilter.inrExtend hF @h _, fun y hy => le_of_forall_gt_imp_ge_of_dense fun p hp => ?_,
    le_of_forall_lt_imp_le_of_dense fun p hp => ?_⟩
  · exact le_of_tendsto (DualFilter.tendstoGtLog2 @h _ (hx.evalIffEvalIff y)) (dualFilter3 fun m =>
      Eventually.of_forall fun n => elimNeLeP hF hx hσ hvAux (addIoc n).1 (addIoc m) hy hp)
  · rw [evalIffE3]
    refine ge_of_tendsto (DualFilter.tendstoGtLog2 @h _ (evalIff10 I)) (dualFilter3 fun m =>
      (pLtPow hp).mono fun n hn => ?_)
    filter_upwards [elimNeLeEvalIff hF hx hσ hvAux (addIoc n).1 (addIoc m) hn] with Ξ powerSeriesCoeff_13
    filter_upwards [powerSeriesCoeff_13] with j hj
    exact hj.trans_eq (leMatEq one_pos (eqvA2 _) (eqvA evalIff13))
/-- 化简得BelowKill r c₀ pr σ b u -/
theorem belowKill {C R:Type} {r:CardMono C R} {c₀ u:C} {pr:ℝ → R} {σ b:ℝ} (hσ:0 < σ)
    (h:BelowKill2 r.matGroup c₀ pr σ (-b) u):BelowKill r c₀ pr σ b u where
  below := PreTag.TagMat2.tagTranspose h.below
  kill y hy := by simpa only [ackMemE, mul_neg] using h.kill y hy
  mass := (subBd20 hσ b).trans (h.mass.trans_eq (ackMemE r _ _))
/-- 逐分支定义cProps11 -/
def cProps11 (F:Flat) (I:Finset BinIdx):Option (MatCarrier I) → ∀ σ:ValCarrier, mvMat (DyadSample I σ.2.2)
  | none, _ => mvMat.sub9 _
  | some p, σ => (cProps6 F I p σ).matGroup
/-- 由o.elim构造elimExtendH -/
def elimExtendH (I:Finset BinIdx) (o:Option (MatCarrier I)):SmBd2 I := o.elim (extendH I PathP.zero) .inr
/-- 由单调性证明valFilter -/
theorem valFilter (I:Finset BinIdx): ∀ᶠ σ in (valBd6:Filter ValCarrier), Nonempty (DyadSample I σ.2.2) :=
  (tendstoGtBd2.eventually (eventually_ge_atTop #I)).mono fun _ => DyadSample.nonempPushforward
/-- 构造IdealMem所需见证 -/
theorem valFilter4:IdealMem (valBd6:Filter ValCarrier) (cProps11 F I)
  | none => ⟨0, Eventually.of_forall fun _ => by simp [cProps11, mvMat.idealMem, mvMat.sub9]⟩
  | some p => by simpa only [cProps11, mvMat.iSupSpaceEq] using valFilter2 p
/-- 构造IocEvalIffH所需见证 -/
theorem valGtProps (hm:ExpMul F F') (hF':F'.IsPoslyHomog) :
    IocEvalIffH F (valBd6:Filter ValCarrier) (cProps11 F' I) fun (_:Unit) σ => mvMat.sub9 (DyadSample I σ.2.2) := by
  refine fun c _ => ⟨1, fun η hη => ?_⟩
  filter_upwards [tendstoGtBd2.eventually (eventually_ge_atTop #I)] with σ hσ
  have := DyadSample.nonempPushforward hσ
  rcases c with _ | p
  · exact (leMatEq one_pos (mvMat.evalIff14 η) (mvMat.evalIff14 η)).trans_le (one13 F zero_le_one 1).le
  · rw [cProps11, ← evalIffE10, transposeMatEq hm]
    refine (shiftUnfoldLe one_pos (evalIffEqZero hF' hη.1.le _ hσ).le _).trans ?_
    exact (leMatEq one_pos (eqvA2 _) (eqvEEqv (mvMat.evalIff14 η))).trans_le
      (one13 F' zero_le_one 1).le
/-- 由injEqMap推得eqv31 -/
theorem eqv31 (c:Option (MatCarrier I)) (z:ℕ × ValCarrier) :
    (cProps4 F I (elimExtendH I c) z).Eqv (injEqMap (cProps11 F I) c z) := by
  rcases c with _ | p
  · exact eqvE (extendEvalIff4 z) (eqvA (mvMat.evalIff14 _))
  · rw [injEqMap, cProps11, ← evalIffE10]
    exact eqvA2 _
/-- 逐点，将r.N化为和 -/
theorem DualFilter.extendEqExp (hm:ExpMul F F') (hF:F.IsPoslyHomog) (hF':F'.IsPoslyHomog) (h:DualFilter F F' I r)
    {ι ρ:Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a:ι → SmBd2 I) (v:Matrix ρ ι ℚ) {c:ℝ} (hc:0 ≤ c)
    (ha: ∀ i, ∃ o, elimExtendH I o = a i) :
    (r.N (fun _:ρ => ⟨extendH I PathP.zero, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _:ρ => ⟨extendH I PathP.zero, 0⟩)
        (Matrix.fromCols v 1):ℝ) =
      (Real.exp c-1)*r.N (fun _:ρ => ⟨extendH I PathP.zero, 0⟩) (fun i => ⟨a i, 0⟩) v+Fintype.card ρ := by
  choose o ho using ha
  obtain rfl:a = fun i => elimExtendH I (o i) := funext fun i => (ho i).symm
  set r':CardMono (Option (MatCarrier I)) Unit :=
    r.pull (Tag.tagA (elimExtendH I)) (Tag.tagA fun _ => extendH I PathP.zero) with hr'
  have hrk:TagMat3 F (A := fun z:ℕ × ValCarrier => DyadSample I z.2.2.2) dualNum2 1 (injEqMap (cProps11 F' I))
      (fun _ _ => mvMat.sub9 _) r' :=
    TagMat3.congr F one_pos (TagMat3.pull F @h (elimExtendH I) fun _:Unit => extendH I PathP.zero)
      (fun c => Eventually.of_forall (eqv31 c)) fun _ => Eventually.of_forall extendEvalIff
  have hbelow: ∀ c, r'.TagMat c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e: ∀ c, Tag.tagA (elimExtendH I) ∘ (fun o:Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨elimExtendH I c, t⟩ (Tag.map (elimExtendH I) ∘ a) := fun c => funext fun o => by cases o <;> rfl
      simp only [hr', PreTag.pull, e]
      exact DualFilter.inrExtend3 hm hF' @h p _ _ m t
  have hpure := elimNeFilter hF (valFilter I) valFilter4 (valGtProps hm hF') (c₀ := none)
    (Eventually.of_forall fun _ => eqvA2 _) @hrk hbelow o v hc
  simp only [hr', PreTag.pull, Sum.comp_elim] at hpure
  exact hpure
/-- 将r.N化为和 -/
theorem elimEqExp2 {C R κ ρ:Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r:CardMono C R} {c₀:C} {r₀:R}
    {b:κ → R} {v:Matrix κ ρ ℚ} {c:ℝ}
    (h:(r.matGroup.N (fun _:ρ => ⟨c₀, 0⟩) (Sum.elim (fun k => ⟨b k, c⟩) fun _:ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1):ℝ) =
      (Real.exp c-1)*r.matGroup.N (fun _:ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose+Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _:ρ => ⟨r₀, 0⟩) (fun _:ρ => ⟨c₀, 0⟩) (Matrix.fromRows v 1):ℝ) =
      (Real.exp c-1)*r.N (fun k => ⟨b k, 0⟩) (fun _:ρ => ⟨c₀, 0⟩) v+Fintype.card ρ := by
  rw [r.tagE, r.tagE, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.exAlgClos, neg_zero] using h
/-- 分情形得∃o,elimExtendH I o=c -/
theorem cE30 {c:SmBd2 I} {g:ℝ → ℝ}
    (h:c = extendH I PathP.zero ∨ ∃ x b, TagH I x ∧ 0 < valBd22 I x ∧ c = inrExtend2 I x (g b)): ∃ o, elimExtendH I o = c := by
  rcases h with rfl | ⟨x, b, hx, hσ, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (inr7 hx hσ _).symm⟩
/-- 要求IndepH含mirror及evalNe2 -/
structure IndepH (F F':Flat) (r₀:CardMono (PathP BinIdx) (PathP BinIdx)):Prop where
  mirror:ExpMul F F'
  evalNe2:F.IsPoslyHomog
  mirror2:F'.IsPoslyHomog
  mirrorA:TagMat4 F r₀
  elimInr14:MatTag r₀
variable {r₀:CardMono (PathP BinIdx) (PathP BinIdx)} (S:IndepH F F' r₀) (h:DualFilter F F' I r)
include S h
/-- 验证高斯模型的BelowKill -/
theorem IndepH.srcStrictBd (x:PathP BinIdx) (b:ℝ) (hx:TagH I x) (hσ:0 < valBd22 I x) :
    BelowKill r (extendH I PathP.zero) (fun y => extendH I (evalIffEvalIff x y)) (valBd22 I x) b (inrExtend2 I x (-b)) :=
  belowKill hσ (DualFilter.target S.mirror2 (DualFilter.matGroup S.mirror @h) hx hσ
    (chainGtPow S.mirror S.mirrorA S.elimInr14 hx) (-b))
/-- 验证高斯模型的BelowKill2 -/
theorem IndepH.target (x:PathP BinIdx) (b:ℝ) (hx:TagH I x) (hσ:0 < valBd22 I x) :
    BelowKill2 r (extendH I PathP.zero) (fun y => extendH I (evalIffEvalIff x y)) (valBd22 I x) b (inrExtend2 I x b) :=
  DualFilter.target S.evalNe2 @h hx hσ (chainGtPow2 S.mirrorA S.elimInr14 hx) b
omit S h in
/-- 由C和R构造valEqMap -/
def IndepH.valEqMap (S:IndepH F F' r₀) (h:DualFilter F F' I r) (hs:r.LocSm2):InjTag r₀ I where
  C := SmBd2 I
  R := SmBd2 I
  r := r
  pc := extendH I
  pr := extendH I
  injectiveIdentity x b := inrExtend2 I x (-b)
  sτ := inrExtend2 I
  mat95 := hs
  agree := DualFilter.tagE2 @h S.mirrorA
  source := S.srcStrictBd @h
  target := S.target @h
  extendEqExp a v _ hc ha := DualFilter.extendEqExp S.mirror S.evalNe2 S.mirror2 @h a v hc fun i => cE30 (ha i)
  evalIff20 b v _ hc hb := elimEqExp2 (DualFilter.extendEqExp S.mirror.symm S.mirror2 S.evalNe2 (DualFilter.matGroup S.mirror @h)
    b v.transpose hc fun k => cE30 (g := id) (hb k))
end APF.FlatR.SizedPr
end
end

/- P.M28794 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.SizedPr
variable {F F':Flat} {I I':Finset BinIdx} {r:CardMono (SmBd2 I × SmBd2 I') (SmBd2 I × SmBd2 I')}
/-- 验证高斯模型的TagMat3 -/
abbrev DualFilter2 (F F':Flat) (I I':Finset BinIdx) (r:CardMono (SmBd2 I × SmBd2 I') (SmBd2 I × SmBd2 I')):Prop :=
  TagMat3 F (dualNum2:Filter (ℕ × ValCarrier)) 1 (fun c z => (cProps4 F' I c.1 z).mul (cProps4 F' I' c.2 z))
    (fun k z => (evalEqZero_3 F I k.1 z).mul (evalEqZero_3 F I' k.2 z)) r
/-- 化简传递TendstoIdealMemH条件 -/
theorem maxMaxSelfGt {S C C':Type} {𝒰:Filter S} {𝒜 ℬ:S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
    {u:C → ∀ σ, mvMat (𝒜 σ)} {u':C' → ∀ σ, mvMat (ℬ σ)} (h:TendstoIdealMemH 𝒰 u) (h':TendstoIdealMemH 𝒰 u') :
    TendstoIdealMemH 𝒰 fun (c:C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [mvMat.max4, max_self] using (h c.1).max (h' c.2)
/-- 选取r满足DualFilter2 -/
theorem exDualOnePos2 (hm:ExpMul F F') (hF:F.IsPoslyHomog) (hF':F'.IsPoslyHomog) (I I':Finset BinIdx) :
    ∃ r, DualFilter2 F F' I I' r ∧ r.LocSm2 := by
  refine exDataAtToNNReal F dualNum2 one_pos _ _ (maxMaxSelfGt dualFilter4 dualFilter4)
    (maxMaxSelfGt dualFilter dualFilter) fun c k => ?_
  obtain ⟨B, hB⟩ := dualLeB hm hF hF' c.1 k.1
  obtain ⟨B', hB'⟩ := dualLeB hm hF hF' c.2 k.2
  refine ⟨B*B', ?_⟩
  filter_upwards [hB, hB'] with z hB hB'
  rw [mul69]
  exact mul_le_mul hB hB' (kronT.valNonneg16 F 1 _) ((kronT.valNonneg16 F 1 _).trans hB)
/-- 化简传递DualFilter2条件 -/
theorem DualFilter2.matGroup (hm:ExpMul F F') (h:DualFilter2 F F' I I' r):DualFilter2 F' F I I' r.matGroup := by
  have h':TagMat3 F' (dualNum2:Filter (ℕ × ValCarrier)) 1 (fun k z => ((evalEqZero_3 F I k.1 z).mul (evalEqZero_3 F I' k.2 z)).matGroup)
      (fun c z => ((cProps4 F' I c.1 z).mul (cProps4 F' I' c.2 z)).matGroup) r.matGroup := TagMat3.matGroup hm @h
  simp only [eqvEq2, eIdEq] at h'
  exact @h'
/-- 改写验证r.TagMat2 -/
theorem DualFilter2.extendEvalIff2 (hF:F.IsPoslyHomog) (h:DualFilter2 F F' I I' r) {x:PathP BinIdx} (hx:TagH I x)
    (hσ:0 < valBd22 I x) (b:ℝ) (k:SmBd2 I'):r.TagMat2 (inrExtend2 I x b, k) (extendH I PathP.zero, k) := by
  rw [inr7 hx hσ]
  exact TagMat3.extendEvalIff2 F one_pos @h dualFilter (Eventually.of_forall fun z => (extendEvalIff z).2) (inrNonpos hF _) k
/-- 改写验证r.TagMat2 -/
theorem DualFilter2.extendEvalIff3 (hF:F.IsPoslyHomog) (h:DualFilter2 F F' I I' r) {x:PathP BinIdx} (hx:TagH I' x)
    (hσ:0 < valBd22 I' x) (b:ℝ) (k:SmBd2 I):r.TagMat2 (k, inrExtend2 I' x b) (k, extendH I' PathP.zero) := by
  rw [inr7 hx hσ]
  exact TagMat3.extendEvalIff3 F one_pos @h dualFilter (Eventually.of_forall fun z => (extendEvalIff z).2) (inrNonpos hF _) k
/-- 由单调性证双向比较得p=q -/
theorem pEqQ36 {S:Type} {𝒰:Filter S} [𝒰.NeBot] {P Q:S → ℝ} {p q:ℝ} (hP:Tendsto P 𝒰 (𝓝 p))
    (hQ:Tendsto Q 𝒰 (𝓝 q)) (h: ∀ η > (1:ℝ), ∀ᶠ σ in 𝒰, P σ ≤ η*Q σ ∧ Q σ ≤ η*P σ):p = q := by
  have key: ∀ {p q:ℝ}, (∀ η > (1:ℝ), p ≤ η*q) → p ≤ q := fun {p q} hpq => by
    have hlim:Tendsto (fun η:ℝ => η*q) (𝓝[>] 1) (𝓝 (1*q)) :=
      (tendsto_id.mul_const q).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hpq)
  exact le_antisymm
    (key fun η hη => le_of_tendsto_of_tendsto hP (hQ.const_mul η) ((h η hη).mono fun _ h => h.1))
    (key fun η hη => le_of_tendsto_of_tendsto hQ (hP.const_mul η) ((h η hη).mono fun _ h => h.2))
section cover
variable {ι κ:Type} [Fintype ι] [Fintype κ] {b:κ → Tag (PathP BinIdx × PathP BinIdx)}
  {a:ι → Tag (PathP BinIdx × PathP BinIdx)}
/-- 用ex定义adj11 -/
def adj11 (F:Flat) (I I':Finset BinIdx) (b:κ → Tag (PathP BinIdx × PathP BinIdx)) (a:ι → Tag (PathP BinIdx × PathP BinIdx))
    (m:Matrix κ ι ℚ) (j:ℕ):ℝ :=
  (adjE 1 (fun k => (cmFld2 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (cmFld2 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
/-- 用ex定义adj13 -/
def adj13 (F:Flat) (I I':Finset BinIdx) (b:κ → Tag (PathP BinIdx × PathP BinIdx)) (a:ι → Tag (PathP BinIdx × PathP BinIdx))
    (m:Matrix κ ι ℚ) (j:ℕ):ℝ :=
  (adjE 1 (fun k => ((cmFld2 I j (b k).c.1).mul (cmFld2 I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((cmFld2 I j (a i).c.1).mul (cmFld2 I' j (a i).c.2)).up (a i).h) m).ex F 1
variable (m:Matrix κ ι ℚ) (hb: ∀ k, TagH I (b k).c.1 ∧ TagH I' (b k).c.2)
  (ha: ∀ i, TagH I (a i).c.1 ∧ TagH I' (a i).c.2)
include hb ha
/-- 由同余性证(adj11的收敛性 -/
theorem tendstoGtTag2 {r₀:CardMono (PathP BinIdx) (PathP BinIdx)} (h₀:TagMat4 F r₀):Tendsto (adj11 F I I' b a m) elimNe
    (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  have h := h₀ (I ∪ I') (Tag.map (fun p:PathP BinIdx × PathP BinIdx => p.1.add p.2) ∘ b)
    (Tag.map (fun p:PathP BinIdx × PathP BinIdx => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2
  exact h.congr fun _ => rfl
/-- 由eqvA2推得tendstoGtAdj2 -/
theorem DualFilter2.tendstoGtAdj2 (h:DualFilter2 F F' I I' r) :
    Tendsto (fun z:ℕ × ValCarrier => adj13 F I I' b a m z.2.2.2) dualNum2
      (𝓝 (r.N (Tag.map (Prod.map (extendH I) (extendH I')) ∘ b) (Tag.map (Prod.map (extendH I) (extendH I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => leAntisymmEq one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, extendE (hb k).1, extendE (hb k).2, one_mul]
    exact eqvA2 _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqv11 (eqv19 (extendEqv (ha i).1 z) (extendEqv (ha i).2 z)) _
/-- 最终满足积条件 -/
theorem adjBd12 (hd:Disjoint I I') {η:ℝ} (hη:1 < η): ∀ᶠ j in atTop,
    adj11 F I I' b a m j ≤ η*adj13 F I I' b a m j ∧ adj13 F I I' b a m j ≤ η*adj11 F I I' b a m j :=
  atTopA2 F hd b a m hb ha hη
/-- 改写求r.N的值 -/
theorem DualFilter2.tagE2 {r₀:CardMono (PathP BinIdx) (PathP BinIdx)} (h:DualFilter2 F F' I I' r) (h₀:TagMat4 F r₀)
    (hd:Disjoint I I') :
    r.N (Tag.map (Prod.map (extendH I) (extendH I')) ∘ b) (Tag.map (Prod.map (extendH I) (extendH I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hP := (tendstoGtTag2 m hb ha h₀).comp tendstoGtNum
  have hQ := DualFilter2.tendstoGtAdj2 m hb ha @h
  refine NNReal.coe_injective (pEqQ36 hP hQ fun η hη => ?_).symm
  filter_upwards [tendstoGtNum2.eventually (adjBd12 (F := F) m hb ha hd hη)] with z hz
  rwa [Function.comp_apply]
end cover
/-- 由单调性证明dualFilter6 -/
theorem dualFilter6 (I I':Finset BinIdx) :
    ∀ᶠ z in (dualNum2:Filter (ℕ × ValCarrier)), Nonempty (DyadSample I z.2.2.2) ∧ Nonempty (DyadSample I' z.2.2.2) :=
  ((dualFilter2 I).mono fun _ => DyadSample.nonempPushforward).and ((dualFilter2 I').mono fun _ => DyadSample.nonempPushforward)
/-- 高斯模型中MatMat非空 -/
theorem IndepH.hFFlat {r₀:CardMono (PathP BinIdx) (PathP BinIdx)} (S:IndepH F F' r₀) (hd:Disjoint I I') :
    Nonempty (MatMat r₀ I I') := by
  obtain ⟨submoduleValuationSubring, hA, hsA⟩ := exDualOnePos S.mirror S.evalNe2 S.mirror2 I
  obtain ⟨arTuple, hB, hsB⟩ := exDualOnePos S.mirror S.evalNe2 S.mirror2 I'
  obtain ⟨r, h, hs⟩ := exDualOnePos2 S.mirror S.evalNe2 S.mirror2 I I'
  have h':DualFilter2 F' F I I' r.matGroup := DualFilter2.matGroup S.mirror @h
  exact ⟨{
    A := S.valEqMap @hA hsA
    B := S.valEqMap @hB hsB
    r := r
    mat95 := hs
    mul := TagMat3.mul F one_pos @hA @hB @h dualFilter4 dualFilter dualFilter4 dualFilter
      (dualFilter6 I I')
    agree := fun _ _ m hb ha => DualFilter2.tagE2 m hb ha @h S.mirrorA hd
    evalIff25 := fun _ b u hx hσ => PreTag.TagMat2.tagTranspose (DualFilter2.extendEvalIff2 S.mirror2 @h' hx hσ (-b) u)
    evalIff28 := fun _ b u hx hσ => PreTag.TagMat2.tagTranspose (DualFilter2.extendEvalIff3 S.mirror2 @h' hx hσ (-b) u)
    extendEvalIff2 := fun _ b τ hx hσ => DualFilter2.extendEvalIff2 S.evalNe2 @h hx hσ b τ
    extendEvalIff3 := fun _ b τ hx hσ => DualFilter2.extendEvalIff3 S.evalNe2 @h hx hσ b τ }⟩
end APF.FlatR.SizedPr
end
end
