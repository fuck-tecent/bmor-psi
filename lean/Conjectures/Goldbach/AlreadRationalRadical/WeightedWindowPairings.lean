import Conjectures.Goldbach.AlreadRationalRadical.ResidueStabilizerModels
import Conjectures.Goldbach.AlreadRationalRadical.PairedResidueBounds

/-! 以区间指示函数构成权重，将不同层滤过的配对化为权函数的内积。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M26719 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p}
/-- 通过box构造normLeFn -/
def normLeFn {n:ℕ} (x y:PPF W n) (α:ℝ≥0):PPF W n:= fun E => (APF.RMA.box ((1-α) • x E) (α • y E))
/-- 取mul为c•x E -/
abbrev PPF.mul {n:ℕ} (c:ℝ≥0) (x:PPF W n):PPF W n:= fun E => c • x E
/-- SubRead含G及f -/
structure SubRead (D:DigMod W) (n:ℕ) (η l:ℝ) where
  G:ℕ → PPF W n
  f:ℕ → PPF W n
  q:ℕ → PPF W n
  valEqZero21: ∀ E,G 0 E = 0
  eqvReflMat: ∀ j ≤ n,CtrEqv (G j)
  zMod_24: ∀ j ≤ n, ∀ E E',(∀ ω,(p:ZMod (p^n))^j ∣ E ω-E' ω) → G j E = G j E'
  mul30: ∀ j ≤ n, ∀ (β:(ZMod (p^n))ˣ) E,LocU E → G j (fun ω => β*E ω) = G j E
  diffHj: ∀ j j',j ≤ j' → j' ≤ n → Le (G j) (G j')
  lamGt2: ∀ j ≤ n,Le (G j) (entF W)
  matEqMul2: ∀ j ≤ n, ∀ E,LocU E → cPair (entF W E) (G j E) = j*winMass η ∧ radius (G j E)^2 = j*winMass η
  matGt6: ∀ j ≤ n, ∀ E,LocU E →
    IsAsymptotic (truncSum W n E) (G j E) (digitFil D n (fun i => if i < j then winInd η l else 0) E)
  hLt4: ∀ j < n, ∀ L L',LocU (pairV L L') →
    (APF.RMA.box (G (j+1) (fun ω => L ω+p*L' ω)) (G j L')) = (APF.RMA.box (G (j+1) L) (G j L'))
  eqvInd: ∀ j < n,CtrEqv (f j)
  eqvEqv: ∀ j < n,Le (f j) (entF W)
  hPowEqLog: ∀ j < n, ∀ E,LocU E → radius (f j E)^2 = Real.log p+j*winMass η
  zMod_85: ∀ j < n, ∀ E E',(∀ ω,(p:ZMod (p^n))^(j+1) ∣ E ω-E' ω) → f j E = f j E'
  eqvEqv2: ∀ j < n,Le (f j) (f j)
  add44: ∀ j < n, ∀ L L',LocU (pairV L L') → (APF.RMA.box (f j (fun ω => L ω+p*L' ω)) (G j L')) = (APF.RMA.box (f j L) (G j L'))
  hLt7: ∀ j < n,Le (G (j+1)) (f j)
  hLt2: ∀ j < n,CtrEqv (q j)
  zMod_116: ∀ j < n, ∀ E E',(∀ ω,(p:ZMod (p^n))^(j+1) ∣ E ω-E' ω) → q j E = q j E'
  isUnitIdeal_2: ∀ j < n, ∀ (β:(ZMod (p^n))ˣ) E,LocU E → q j (fun ω => β*E ω) = q j E
  hLt6: ∀ j < n,Le (q j) (q j)
  diagonalLePow: ∀ j < n,Le (q j) fun E => hiEndNNReal η l • entF W E
  hLamBd: ∀ j < n, ∀ E,LocU E → radius (q j E) ≤ 2*l * √(n+1)
  hLt3: ∀ j < n, ∀ L L',LocU (pairV L L') →
    (APF.RMA.box (q j (fun ω => L ω+p*L' ω)) (hiEndNNReal η l • G j L')) = (APF.RMA.box (q j L) (hiEndNNReal η l • G j L'))
  zModGt2: ∀ j < n, ∀ α ≤ 1,CtrEqv (normLeFn (G j) (G (j+1)) α) ∧ Le (normLeFn (G j) (G (j+1)) α) (entF W) ∧
    Le (G j) (normLeFn (G j) (G (j+1)) α)
  matEqAdd6: ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E,LocU E →
    cPair (normLeFn (G j) (G (j+1)) α E) (normLeFn (G j) (G (j+1)) α' E) = (j+α*α')*winMass η
  add101: ∀ j < n, ∀ α ≤ 1, ∀ L L',LocU (pairV L L') →
    (APF.RMA.box (normLeFn (G j) (G (j+1)) α (fun ω => L ω+p*L' ω)) (G j L')) = (APF.RMA.box (normLeFn (G j) (G (j+1)) α L) (G j L'))
  spanGtIndicator: ∀ j < n, ∀ α ≤ 1, ∀ E E',LocU (pairV E E') → IntgFac (normLeFn (G j) (G (j+1)) α E) ∧ IntgFac (q j E) ∧
    IntgFac (APF.RMA.box (normLeFn (G j) (G (j+1)) α E) (G j E')) ∧ IntgFac (APF.RMA.box (q j E) (hiEndNNReal η l • G j E'))
  labToNNReal: ∀ j < n, ∀ x,x = f j ∨ x = G (j+1) → ∀ E₁ E₂,LocU (pairV E₁ E₂) →
    let X:= lab (PPF.mul l.toNNReal x) (PPF.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ:Type} (Z:MSS → Δ) (y:OnePoint (ZMod p) → W.M.F) (C:Finset (OnePoint (ZMod p))) s,
      Indep (pairV E₁ E₂) Z → (∀ v ∈ C,StabFix Z (y v)) →
      fibZMod p C (fun v => (APF.RMA.box (X v) (y v))) s = (APF.RMA.box (fibZMod p C X s) (fibZMod p C y s))) ∧
    IsPolar (fibZMod p (oneMod5 p) X (6:ZMod p)) ∧
    evRange W (eval4 η l) (fibZMod p (oneMod5 p) X (6:ZMod p)) = lab (q j) (PPF.mul (hiEndNNReal η l) (G j)) E₁ E₂ (6:ZMod p)
  toNNRealLePow: ∀ j < n, ∀ ρ:ℝ≥0,1 ≤ ρ → CtrEqv (shiftProj W l.toNNReal (PPF.mul ρ (q j))) ∧ ∀ E,LocU E →
    dist (shiftProj W l.toNNReal (PPF.mul ρ (q j)) E) (l.toNNReal • G (j+1) E)^2 ≤ l^2/ρ
  submoduleZMod_38: ∀ j < n, ∀ c ϱ:ℝ≥0,c ≤ ϱ → ∀ E E':MSS → ZMod (p^n),LocU (pairV E E') →
    stabProj E (APF.RMA.box (c • entF W (fun ω => E ω+p*E' ω)) (ϱ • G j E')) = c • f j E
  zeroGe: ∀ j < n, ∀ α:ℝ≥0,α ≤ 1 → ∀ (C:Finset (OnePoint (ZMod p))) E₁ E₂ s,LocU (pairV E₁ E₂) →
    2*Real.exp (winMass η) ≤ C.card*(α:ℝ) →
    let c:ℝ≥0:= (lo η l).toNNReal
    let x:= fun v => c • lab (normLeFn (G j) (G (j+1)) α) (G j) E₁ E₂ v
    radius (fibZMod p C x s)^2 = C.card^2*radius (x s)^2-2*C.card*α*lo η l*(hiEnd η l-lo η l) +
      (hiEnd η l^2-lo η l^2) ∧
    dist (fibZMod p C x s) ((C.card:ℝ≥0) • x s)^2 = hiEnd η l^2-lo η l^2 ∧
    dist (((C.card:ℝ≥0)*c)⁻¹ • fibZMod p C x s)
      (lab (normLeFn (G j) (G (j+1)) (α-(C.card:ℝ≥0)⁻¹)) (normLeFn (G j) (G (j+1)) (C.card:ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2*winMass η)/C.card
  labDist: ∀ j < n, ∀ (C:Finset (OnePoint (ZMod p))) E₁ E₂ s,LocU (pairV E₁ E₂) → 3 ≤ C.card →
    let Φ:= lab (q j) (PPF.mul (hiEndNNReal η l) (G j)) E₁ E₂
    dist (fibZMod p C Φ s) ((C.card:ℝ≥0) • Φ s) ≤ 7*l * √(winMass η)
open PrP3 in
/-- 用xLePow3推出Le -/
theorem GoodTower.xLePow3 [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) (T:GoodTower D η l) {n j j':ℕ}
    (hj:j ≤ j') (hn:j' ≤ n):Le ((T.G j).up n) ((T.G j').up n):= by
  induction j',hj using Nat.le_induction with
  | base => exact PrP3.xLePow3 hn (T.good j).flat
  | succ i hi ih =>
    obtain ⟨O,hG', -⟩:= T.step i
    have hi':= i.le_succ.trans hn
    have step:= PrP3.xLePow3 hn ((O.lift2 h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [add22 i.le_succ hn] at step
    exact Le.trans (eqvTop (hi.trans hi') (T.good j).ctrEqv).eqv (eqvTop hi' (T.good i).ctrEqv)
      (eqvTop hn (T.good (i+1)).ctrEqv).eqv (ih hi') step
namespace PrP3
variable {j n:ℕ}
/-- 把normLeFn化为up -/
private theorem tagEqEq (x y:PPF W j) (α:ℝ≥0):normLeFn (x.up n) (y.up n) α = (normLeFn x y α).up n:= rfl
/-- 把乘积化为up -/
private theorem tagEq (c:ℝ≥0) (x:PPF W j):PPF.mul c (x.up n) = (PPF.mul c x).up n:= rfl
variable [W.IsDense] {D:DigMod W} {η l:ℝ} {G:PPF W j} {O:LiftingModel D η l G} (h:WinOK p η l) (hG:IsGoodRule D η l j G)
  (hj:j+1 ≤ n) {G' q x:PPF W (j+1)} {E₁ E₂:MSS → ZMod (p^n)}
include h hG hj
/-- 核对up对box的影响 -/
theorem valEqExp {ϱ:ℝ≥0} {γ} (hx:O.Lift ϱ γ x) (hE:LocU (pairV E₁ E₂)) :
    (APF.RMA.box (x.up n (fun ω => E₁ ω+p*E₂ ω)) (ϱ • G.up n E₂)) = (APF.RMA.box (x.up n E₁) (ϱ • G.up n E₂)):= by
  rw [← add22 j.le_succ hj G]
  exact add77 (y:= PPF.mul ϱ (G.up (j+1))) hj (fun _ _ => hx.shift h hG le_rfl) hE
/-- 改写验证IntgFac -/
private theorem leHG {ϱ:ℝ≥0} {γ} (hx:O.Lift ϱ γ x) (hE:LocU (pairV E₁ E₂)) :
    IntgFac (x.up n E₁) ∧ IntgFac (APF.RMA.box (x.up n E₁) (ϱ • G.up n E₂)):= by
  rw [← add22 j.le_succ hj G]
  exact hx.spanGtIndicator h (O.liftGtAdd h hG ϱ) (polyE8 hj hj hE)
/-- 选取x满足O.Lift -/
private theorem lift15 (hG':O.Lift 1 (winInd η l) G') {α:ℝ≥0} (hα:α ≤ 1) :
    ∃ x,O.Lift 1 (α • winInd η l) x ∧ normLeFn (G.up n) (G'.up n) α = x.up n :=
  ⟨_,liftGtAdd2 h hG hG' hα,by rw [← add22 j.le_succ hj G,tagEqEq]; rfl⟩
variable (hG':O.Lift 1 (winInd η l) G') (hq:O.Lift (hiEndNNReal η l) (windowTent η l) q)
section hG12
variable {α α':ℝ≥0} (hα:α ≤ 1)
include hG' hα
/-- 构造CtrEqv所需见证 -/
theorem zModGt2:CtrEqv (normLeFn (G.up n) (G'.up n) α) ∧ Le (normLeFn (G.up n) (G'.up n) α) (entF W) ∧
    Le (G.up n) (normLeFn (G.up n) (G'.up n) α):= by
  obtain ⟨x,hx,e⟩:= lift15 h hG hj hG' hα
  rw [e, ← add22 j.le_succ hj G]
  exact ⟨eqvTop hj hx.ctrEqv,oneEqv hj hx.ctrEqv.eqv (by simpa only [one_smul] using hx.le),
    xLePow3 hj ((O.lift2 h hG).mono h hG hx le_rfl fun _ _ => zero_le)⟩
/-- 将cPair化为积 -/
theorem matEqAdd6 (hα':α' ≤ 1) (hE:LocU E₁) :
    cPair (normLeFn (G.up n) (G'.up n) α E₁) (normLeFn (G.up n) (G'.up n) α' E₁) = (j+α*α')*winMass η:= by
  rw [← add22 j.le_succ hj G]
  exact matEqAdd h hG hG' hα hα' (poly4 hj hE)
/-- 比较box第1个输入 -/
theorem add101 (hE:LocU (pairV E₁ E₂)) :
    (APF.RMA.box (normLeFn (G.up n) (G'.up n) α (fun ω => E₁ ω+p*E₂ ω)) (G.up n E₂)) = (APF.RMA.box (normLeFn (G.up n) (G'.up n) α E₁) (G.up n E₂)):= by
  obtain ⟨x,hx,e⟩:= lift15 h hG hj hG' hα
  simpa only [one_smul,e] using valEqExp h hG hj hx hE
include hq in
/-- 改写验证IntgFac -/
theorem spanGtIndicator (hE:LocU (pairV E₁ E₂)):IntgFac (normLeFn (G.up n) (G'.up n) α E₁) ∧ IntgFac (q.up n E₁) ∧
    IntgFac (APF.RMA.box (normLeFn (G.up n) (G'.up n) α E₁) (G.up n E₂)) ∧ IntgFac (APF.RMA.box (q.up n E₁) (hiEndNNReal η l • G.up n E₂)):= by
  obtain ⟨x,hx,e⟩:= lift15 h hG hj hG' hα
  have sub:= leHG h hG hj hx hE
  rw [one_smul, ← e] at sub
  exact ⟨sub.1,(leHG h hG hj hq hE).1,sub.2,(leHG h hG hj hq hE).2⟩
/-- 由add22推得zeroGe -/
theorem zeroGe (C:Finset (OnePoint (ZMod p))) (s) (hE:LocU (pairV E₁ E₂))
    (hC:2*Real.exp (winMass η) ≤ C.card*(α:ℝ)) :
    let c:ℝ≥0:= (lo η l).toNNReal
    let x:= fun v => c • lab (normLeFn (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    radius (fibZMod p C x s)^2 = C.card^2*radius (x s)^2-2*C.card*α*lo η l*(hiEnd η l-lo η l) +
      (hiEnd η l^2-lo η l^2) ∧
    dist (fibZMod p C x s) ((C.card:ℝ≥0) • x s)^2 = hiEnd η l^2-lo η l^2 ∧
    dist (((C.card:ℝ≥0)*c)⁻¹ • fibZMod p C x s) (lab (normLeFn (G.up n) (G'.up n) (α-(C.card:ℝ≥0)⁻¹))
      (normLeFn (G.up n) (G'.up n) (C.card:ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2*winMass η)/C.card:= by
  rw [← add22 j.le_succ hj G,tagEqEq,tagEqEq,tagEqEq,lab4 hj,lab4 hj]
  exact hG'.toNNRealLabGe h hG (polyE8 hj hj hE) C hα hC s
end hG12
include hq
include hG' in
/-- 改写证明labToNNReal -/
theorem labToNNReal {x:PPF W n} (hx:x = (lowExt G).up n ∨ x = G'.up n) (hE:LocU (pairV E₁ E₂)) :
    let X:= lab (PPF.mul l.toNNReal x) (PPF.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ:Type} (Z:MSS → Δ) (y:OnePoint (ZMod p) → W.M.F) (C:Finset (OnePoint (ZMod p))) s,
      Indep (pairV E₁ E₂) Z → (∀ v ∈ C,StabFix Z (y v)) →
      fibZMod p C (fun v => (APF.RMA.box (X v) (y v))) s = (APF.RMA.box (fibZMod p C X s) (fibZMod p C y s))) ∧
    IsPolar (fibZMod p (oneMod5 p) X (6:ZMod p)) ∧ evRange W (eval4 η l) (fibZMod p (oneMod5 p) X (6:ZMod p)) =
      lab (q.up n) (PPF.mul (hiEndNNReal η l) (G.up n)) E₁ E₂ (6:ZMod p):= by
  obtain ⟨x',rfl,hx'⟩: ∃ x':PPF W (j+1),x = x'.up n ∧ (x' = lowExt G ∨ x' = G') :=
    hx.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨S,hS,hA,lift⟩:= measSetGtToNNReal h hG hG' hx'
  have u:= polyE8 hj hj hE
  have low:DetBy (pairV (lowDigits p (j+1) ∘ E₁) (lowDigits p (j+1) ∘ E₂)) (pairV E₁ E₂):= fun _ _ e =>
    congrArg (fun a:ZMod (p^n) × ZMod (p^n) => (lowDigits p (j+1) a.1,lowDigits p (j+1) a.2)) e
  rw [← add22 j.le_succ hj G,tagEq _ x',tagEq l.toNNReal (G.up _),tagEq (hiEndNNReal η l),lab4 hj,lab4 hj]
  exact ⟨fun Z y C s hZImpl hy => lift.labE h hG u C (hZImpl.mono low fun _ _ e => e) y hy s,matEqLab h hG hq hS hA lift u⟩
/-- 用l^2/ρ控制幂 -/
theorem toNNRealLePow {ρ:ℝ≥0} (hρ:1 ≤ ρ) (opTgt: ∀ L,LocU L →
      dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L)^2 ≤ l^2/ρ) :
    CtrEqv (shiftProj W l.toNNReal (PPF.mul ρ (q.up n))) ∧ ∀ E,LocU E →
      dist (shiftProj W l.toNNReal (PPF.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E)^2 ≤ l^2/ρ:= by
  have eqv:Eqv (PPF.mul ρ q):= hq.ctrEqv.eqv.smul ρ
  rw [tagEq]
  refine ⟨⟨eqv6 (eqv.comp (polyMod hj)) _,fun E hE => ?_⟩,fun E hE => ?_⟩ <;> rw [poly10 hj eqv _ hE]
  exacts [(O.liftGt h hG hq hρ).ctrEqv.isCentered _ (poly4 hj hE),opTgt _ (poly4 hj hE)]
/-- 由labDist2推得labDist -/
theorem labDist (C:Finset (OnePoint (ZMod p))) (s) (hE:LocU (pairV E₁ E₂)) (hC:3 ≤ C.card) :
    let Φ:= lab (q.up n) (PPF.mul (hiEndNNReal η l) (G.up n)) E₁ E₂
    dist (fibZMod p C Φ s) ((C.card:ℝ≥0) • Φ s) ≤ 7*l * √(winMass η):= by
  rw [← add22 j.le_succ hj G,tagEq,lab4 hj]
  exact hq.labDist2 h hG (polyE8 hj hj hE) C hC s
end PrP3
end APF.ResGeo
end
end

/- P.M73510 -/
section
namespace APF.ResGeo
open RMA CAT0 IndepIsDns
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense]
variable {j:ℕ} {A A':PPF W j}
/-- 改写证明zMod115 -/
private theorem zMod115 {L L':MSS → ZMod (p^(j+1))} (hL:LocU (pairV L L')) {x y:W.M.F}
    (hx:StabFix (down p j ∘ L) x) (hy:StabFix (down p j ∘ L') y) :
    (APF.RMA.box (APF.RMA.box (entF W (digitAt p 0 ∘ L)) x) (APF.RMA.box (entF W (digitAt p 0 ∘ L')) y)) = (APF.RMA.box (entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))) (APF.RMA.box x y)) ∧
    (APF.RMA.box (entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))) (APF.RMA.box x y)) = (APF.RMA.box (APF.RMA.box (entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))) x) y) ∧
    LocU (pairV (down p j ∘ L) (down p j ∘ L')) ∧
    Indep (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) (pairV (down p j ∘ L) (down p j ∘ L')):= by
  have all:LocU (pairV (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) (pairV (down p j ∘ L) (down p j ∘ L'))) :=
    (equivOfBijective hL ((bijGtMod2 j).prodMap (bijGtMod2 j))).comp
      (uniqueSymmApply (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low,high,ind⟩:= indepIff.1 all
  obtain ⟨e,e',algebraicIndependentNeZero⟩:= indepIff.1 low
  have hx:= hx.mono (smInj _ (down p j ∘ L'))
  have hy:= hy.mono (smInj2 (down p j ∘ L) _)
  refine ⟨?_,(dist3 ind (matH low.1) (smMat3 low.1) hx hy).2,high,ind⟩
  rw [(entropyindep algebraicIndependentNeZero).1]
  exact (dist2 ind (matH e.1) (matH e'.1) ((entropyindep (W:= W) algebraicIndependentNeZero).1 ▸ matH low.1)
    ((smMat3 e.1).mono (smInj _ _)) ((smMat3 e'.1).mono (smInj2 _ _)) hx hy).2.2
/-- 化简传递Le条件 -/
private theorem addGtSm (hA:Eqv A) (hF:Le A (entF W)) (hA':Eqv A') (h:Le A A'):Le (lowExt A) (lowExt A'):= by
  intro L L' hL
  obtain ⟨κ,hκ⟩:= zMod20 (p:= p) j
  have hS:= addGt2 hL
  have high:= fun {M:MSS → ZMod (p^(j+1))} (hM:LocU (pairV M L')) =>
    indepIff.1 (indHf hM (amMod j) (amMod j))
  have fix':= hA'.evalEqU (high hL).2.1
  obtain ⟨s₁,s₂, -, -⟩:= zMod115 hS (hA.evalEqU (high hS).1) fix'
  obtain ⟨t₁, -, u,ind⟩:= zMod115 hL (hA.evalEqU (high hL).1) fix'
  have sum:= (indepIff.1 (addGt2 u)).1
  have fn:DetBy (fun ω => (down p j ∘ L) ω+(down p j ∘ L') ω) (pairV (down p j ∘ L) (down p j ∘ L')) :=
    dependsGt (fun c:_ × _ => c.1+c.2) _
  have low:entF W (pairV (digitAt p 0 ∘ fun ω => L ω+L' ω) (digitAt p 0 ∘ L')) = entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')):= by
    refine leBdEq (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq,Function.comp,zMod5] at e ⊢
    exacts [⟨by rw [e.1,e.2],e.2⟩,⟨add_right_cancel (e.2 ▸ e.1),e.2⟩]
  have carry:= add163 hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc:= ind.1
  rw [lowExt,lowExt,lowExt,s₁,s₂,t₁,low, ← h _ _ u,(dist3 ind (matH loc) (smMat3 loc)
    ((hA.evalEqU sum).mono fn) (fix'.mono (smInj2 _ _))).2, ← carry]
  simp only [Function.comp_def,hκ]
end APF.ResGeo
end
/- P.M01696 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF.PPM.AddEquivEquiv
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {η l η' l':ℝ} {j:ℕ} [W.IsDense]
  {G G':PPF W j} {O:LiftingModel D η l G} {O':LiftingModel D η' l' G'}
/-- 验证数乘满足O.Lift -/
private theorem liftGt4 (O:LiftingModel D η l G) (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G) (c:ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • lowExt G E:= by
  convert (O.lift5 h hG).smul c using 1
  · simp
  · funext μ
    simp
omit [Fact p.Prime] in
/-- windowTent的上界 -/
private theorem memLowLe (h':ResGeo.WinOK p η' l') (sub:window η' l' ⊆ window η l) {μ:ℝ} (hμ:1 ≤ μ) :
    windowTent η' l' μ ≤ (hiEndNNReal η' l' • winInd η l) μ:= by
  by_cases mem:μ ∈ window η l
  · have low:windowTent η' l' μ ≤ hiEndNNReal η' l':= Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [winInd,mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.memLowLe μ).2.1 pos))).trans zero_le
omit [Fact p.Prime] in
/-- l.toNNReal的上界 -/
private theorem toNNRealBd6 (h:ResGeo.WinOK p η l):l.toNNReal ≤ hiEndNNReal η l :=
  Real.toNNReal_le_toNNReal (by rw [hiEnd]; nlinarith [h.eta_pos,h.two_le_l])
variable (h:ResGeo.WinOK p η l) (h':ResGeo.WinOK p η' l') (hG:IsGoodRule D η l j G) (hG':IsGoodRule D η' l' j G') (le:Le G' G)
include h h' hG hG' le
set_option maxHeartbeats 650000 in
/-- 选取q满足O.Lift -/
private theorem exliftA (O:LiftingModel D η l G) {q':PPF W (j+1)} (hq':O'.Lift (hiEndNNReal η' l') (windowTent η' l') q') :
    ∃ q,O.Lift (hiEndNNReal η' l') (windowTent η' l') q ∧ Le q' q:= by
  have hf:= liftGt4 O h hG l'.toNNReal
  have hf':= liftGt4 O' h' hG' l'.toNNReal
  have hy:= fun c => (O.liftGtAdd h hG c).ctrEqv
  have hy':= fun c => (O'.liftGtAdd h' hG' c).ctrEqv
  obtain ⟨q,hq,powEqDet⟩:= liftEqLab2 O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have valuationLeOne_2:Le (lowExt G') (lowExt G):= addGtSm hG'.ctrEqv.eqv (hG'.succHG h') hG.ctrEqv.eqv le
  have diffHj:Le (G'.up (j+1)) (G.up (j+1)):= PrP3.xLePow3 j.le_succ le
  have eqv:= eqv14 hf.ctrEqv.eqv (hy l'.toNNReal).eqv
  refine ⟨q,hq,indHx (s:= (6:ZMod p)) hq'.ctrEqv (hy' (hiEndNNReal η' l')) hq.ctrEqv.eqv (hy (hiEndNNReal η' l')) ?_⟩
  exact trEqZero2 (θ:= ResGeo.eval4 η' l') (C:= oneMod5 p) (s:= (6:ZMod p)) (eqv14 hf'.ctrEqv.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.labE h' hG' hE.computableGt _ hE.pEqZero _ (fun v _ => (eqv v).evalEqU hE.snd) _)
    (fun E => mat17 hq'.ctrEqv (hy' _) _) (fun E => mat17 hq.ctrEqv (hy _) _)
    (fun E hE => PrP3.matEqLab h' hG' hq' MeasurableSet.univ (Set.subset_univ _) hf' hE) (fun E hE => powEqDet _ _ hE)
    (starHx hf'.ctrEqv (hy' _) hf.ctrEqv.eqv (hy _).eqv (valuationLeOne_2.smul _) (diffHj.smul _))
/-- 化简得Le hScE G₁ -/
theorem sLeStep (sub:window η' l' ⊆ window η l) {G₁ hScE q q':PPF W (j+1)} (hG₁:IsGoodRule D η l (j+1) G₁)
    (step:IsGoodStep D η l G G₁ q) (step8:IsGoodStep D η' l' G' hScE q'):Le hScE G₁:= by
  obtain ⟨O,lift, -⟩:= step
  obtain ⟨O', -, hq',opTgt⟩:= step8
  obtain ⟨q'',hq'',le₁⟩:= exliftA h h' hG hG' le O hq'
  have facBd:= lift.smul (hiEndNNReal η' l')
  have le₂:Le q' fun E => hiEndNNReal η' l' • G₁ E:= le₁.trans hq'.ctrEqv.eqv hq''.ctrEqv facBd.ctrEqv.eqv
    (hq''.mono h hG facBd (mul_one _).ge fun μ hμ => memLowLe h' sub hμ.1)
  have hToNNRealId: ∀ ρ:ℝ≥0,1 ≤ ρ → Le (shiftProj W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top: ∀ E,LocU E → shiftProj W l'.toNNReal (fun E => (ρ*hiEndNNReal η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.indModGt h ((toNNRealBd6 h').trans (le_mul_of_one_le_left' hρ)) hE
      have eqvRefl:= eqvSmulGt hG₁.ctrEqv (ρ*hiEndNNReal η' l')
      refine xAux (indAll2 (eqvSmulGt hq'.ctrEqv ρ) eqvRefl _ (O'.liftGt h' hG' hq' hρ).ctrEqv
        ⟨eqv6 eqvRefl.eqv _,fun E hE => top E hE ▸ (hG₁.ctrEqv.isCentered E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le: ∀ n:ℕ,(1:ℝ≥0) ≤ n+1:= fun n => le_add_self
  refine invSmul (Real.toNNReal_pos.2 (by linarith [h'.two_le_l]:0 < l')).ne'
    (limBd (fun n => hToNNRealId _ (one_le n)) fun E hE => ?_)
  have lim:Tendsto (fun n:ℕ => l'^2/((n+1:ℝ≥0):ℝ)) atTop (𝓝 0):= by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l'^2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (opTgt _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt
end APF.PPM.AddEquivEquiv
end
end

/- P.M16751 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {η l η' l':ℝ} [W.IsDense]
/-- 对j归纳验证Le -/
theorem addmem (h:ResGeo.WinOK p η l) (h':ResGeo.WinOK p η' l') (sub:window η' l' ⊆ window η l) (L:GoodTower D η l)
    (L':GoodTower D η' l') (j:ℕ):Le (L'.G j) (L.G j):= by
  induction j with
  | zero =>
    rw [L.zero,L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact AddEquivEquiv.sLeStep h h' (L.good j) (L'.good j) ih sub (L.good (j+1)) (L.step j) (L'.step j)
end APF.PPM
end
end

/- P.M48617 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.SrcSrc
open RMA DependsA
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {n:ℕ}
/-- 定义OnePt -/
def OnePt (x y:PPF W n):Prop :=
  ∀ L L',LocU (pairV L L') → (APF.RMA.box (x (fun ω => L ω+p*L' ω)) (y L')) = (APF.RMA.box (x L) (y L'))
/-- 构造LocU所需见证 -/
theorem shiftMod {E₁ E₂:MSS → ZMod (p^n)} (hE:LocU (pairV E₁ E₂)) (s:ℤ):LocU (pairV (isHomMap E₁ E₂ s) E₂):= by
  obtain ⟨u₁,lamSm,ind⟩:= indepIff.1 hE
  obtain ⟨v,algebraicIndependentNeZero⟩:= shift u₁ ind fun c => (s:ZMod (p^n))*c
  exact indepIff.2 ⟨v,lamSm,algebraicIndependentNeZero⟩
variable {x y z:PPF W n}
/-- 改写传递OnePt条件 -/
theorem OnePt.smul (h:OnePt x y) (c:ℝ≥0):OnePt (PPF.mul c x) (PPF.mul c y):= fun L L' hL => by
  rw [← boxE, ← boxE,h L L' hL]
/-- 调整box第1项的x -/
theorem OnePt.stepModEq (h:OnePt x y) {E₁ E₂:MSS → ZMod (p^n)} (hE:LocU (pairV E₁ E₂)) {s s':ℤ}
    (hs:(p:ℤ) ∣ s-s'):(APF.RMA.box (x (isHomMap E₁ E₂ s)) (y E₂)) = (APF.RMA.box (x (isHomMap E₁ E₂ s')) (y E₂)):= by
  have step: ∀ t:ℤ,(APF.RMA.box (x (isHomMap E₁ E₂ (t+p))) (y E₂)) = (APF.RMA.box (x (isHomMap E₁ E₂ t)) (y E₂)):= fun t => by
    rw [← h _ _ (shiftMod hE t)]
    refine congrArg (fun t => APF.RMA.box (x t) (y E₂)) (funext fun ω => ?_)
    simp only [isHomMap]
    push_cast
    ring
  obtain ⟨m,hm⟩:= hs
  obtain rfl:s = s'+p*m:= by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add,mul_one, ← add_assoc,step,ih]
  | pred m ih => rw [← ih, ← step,mul_sub,mul_one, ← add_sub_assoc,sub_add_cancel]
/-- 定义exMvIdeal -/
abbrev exMvIdeal (p:ℕ) (s:ℤ):OnePoint (ZMod p):= ((s:ZMod p):OnePoint (ZMod p))
/-- 把lab化为APF.RMA.box -/
theorem OnePt.lab2 (h:OnePt x y) {E₁ E₂:MSS → ZMod (p^n)} (hE:LocU (pairV E₁ E₂)) (s:ℤ) :
    lab x y E₁ E₂ (exMvIdeal p s) = (APF.RMA.box (x (isHomMap E₁ E₂ s)) (y E₂)):= by
  have line:oneMod E₁ E₂ (exMvIdeal p s) = isHomMap E₁ E₂ ((s:ZMod p).val:ℤ):= funext fun ω => by
    simp only [isHomMap,oneMod,Int.cast_natCast]
  refine (congrArg (fun t => APF.RMA.box (x t) (y E₂)) line).trans (h.stepModEq hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp
/-- 逐点得OnePt x z -/
theorem OnePt.trans [W.IsDense] (h:OnePt x y) (hx:Eqv x) (hy:CtrEqv y) (hz:Eqv z) (h':Le y z) :
    OnePt x z:= by
  intro L L' hL
  obtain ⟨u,u',ind⟩:= indepIff.1 hL
  have sr8:= fun A:MSS → ZMod (p^n) => (hz.evalEqU u').mono (smInj2 A L')
  have hIndep93: ∀ {A D},LeadInlCarrier A D L' →
      (APF.RMA.box (y D) (APF.RMA.box (x (fun ω => A ω+p*D ω)) (z L'))) = (APF.RMA.box (y D) (APF.RMA.box (x A) (z L'))):= fun {A D} t => by
    have t':= t.left fun c => p*c.1
    have n:= hy.isCentered D t.indA2
    have xEqZero:= hy.eqv.evalEqU t.indA2
    rw [(dist3 t.indep8 n xEqZero ((hx.evalEqU t.indAA).mono (smInj A L')) (sr8 A)).2,
      (dist3 t'.indep8 n xEqZero ((hx.evalEqU t'.indAA).mono (smInj _ L')) (sr8 _)).2,boxMidEqL (y D),
      boxMidEqL (y D),h A D t.valE2]
  have move₂: ∀ {A D},LeadInlCarrier A D L' →
      (APF.RMA.box (y (fun ω => D ω+L' ω)) (APF.RMA.box (x A) (z L'))) = (APF.RMA.box (y D) (APF.RMA.box (x A) (z L'))):= fun {A D} t => by
    have t':= t.right fun c => c
    have fx:= (hx.evalEqU t.indAA).mono (smInj A L')
    rw [boxMidEqL (x A),(dist3 t.indep8 (hy.isCentered D t.indA2) (hy.eqv.evalEqU t.indA2) (sr8 A) fx).2,
      (dist3 t'.indep8 (hy.isCentered _ t'.indA2) (hy.eqv.evalEqU t'.indA2) (sr8 A) fx).2,
      h' D L' (indepIff.2 ⟨t.indA2,u',t.valueEqZero_69⟩)]
  obtain ⟨D,t⟩:= qEqZero u ind
  have t₁:= t.left fun c => p*c.2
  have sum:(fun ω => L ω+p*L' ω+p*D ω) = fun ω => L ω+p*(D ω+L' ω):= funext fun _ => by ring
  have comm:(APF.RMA.box (y D) (APF.RMA.box (x (fun ω => L ω+p*L' ω)) (z L'))) = (APF.RMA.box (y D) (APF.RMA.box (x L) (z L'))):= by
    rw [← hIndep93 t₁, ← move₂ (t₁.left fun c => p*c.1),sum,hIndep93 (t.right fun c => c),move₂ t]
  have f₁:StabFix (pairV L L') (x fun ω => L ω+p*L' ω) :=
    (hx.evalEqU t₁.indAA).mono (dependsGt (fun c:ZMod (p^n) × ZMod (p^n) => c.1+p*c.2) (pairV L L'))
  rw [← dist_eq_zero, ← (dist3 t.indep8 (hy.isCentered D t.indA2) (hy.eqv.evalEqU t.indA2)
    ((smMatCl _).1.box _ f₁ _ (sr8 L)) ((smMatCl _).1.box _ ((hx.evalEqU u).mono (smInj L L')) _ (sr8 L))).1,
    comm,dist_self]
variable {k:ℕ} {c:Fin k → ℤ}
open Classical in
/-- 用像定义rangeBd -/
def rangeBd (p:ℕ) (c:Fin k → ℤ):Finset (OnePoint (ZMod p)):= Finset.univ.image fun i => exMvIdeal p (c i)
/-- 函数为单射 -/
theorem injGtOnePt (hc:Function.Injective fun i => (c i:ZMod p)) :
    Function.Injective fun i => exMvIdeal p (c i):= fun _ _ e => hc (OnePoint.coe_injective e)
/-- 把基数化为k -/
theorem onePtE (hc:Function.Injective fun i => (c i:ZMod p)):(rangeBd p c).card = k:= by
  classical
  rw [rangeBd,Finset.card_image_of_injective _ (injGtOnePt hc),Finset.card_univ,Fintype.card_fin]
/-- 核对ptEmb与PFC相等 -/
theorem sfOnePt (s:ℤ):ptEmb (K:= PFC p) p (exMvIdeal p s) = ((s:PFC p):OnePoint (PFC p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (PFC p)) s)
/-- 把hZImpl化为fibZMod -/
theorem univ3 {M:FMS.{0} (PFC p)} {z:Fin k → M.F} {w:OnePoint (ZMod p) → M.F}
    (h: ∀ i,w (exMvIdeal p (c i)) = z i) (s:ℤ):hZImpl p c z s = fibZMod p (rangeBd p c) w (exMvIdeal p s):= by
  classical
  have image:(rangeBd p c).map (ptEmb (K:= PFC p) p) =
      Finset.univ.image fun i => ((c i:PFC p):OnePoint (PFC p)):= by
    ext v
    simp [rangeBd,sfOnePt]
  rw [hZImpl,fibZMod,sfOnePt]
  refine (rangeOnePtEq p _ _ _ _ fun v hvAux => ?_).trans (congrArg (frobLim p · _ _) (by convert image.symm))
  have ex: ∃ i,((c i:PFC p):OnePoint (PFC p)) = v:= by simpa using hvAux
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← sfOnePt,Function.leftInverse_invFun (ptEmb p).injective]
/-- 分类证函数为单射 -/
theorem injGtMod3 (hp:7 ≤ p):Function.Injective fun v => (((toNNRealSubm v:ℕ):ℤ):ZMod p):= fun v v' e => by
  have lt: ∀ v,toNNRealSubm v < p:= fun v => by fin_cases v <;> simp [toNNRealSubm] <;> omega
  have val:= congrArg ZMod.val e
  simp only [Int.cast_natCast,ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [toNNRealSubm]
/-- 化简求rangeBd的值 -/
theorem rangeBdE:rangeBd p (fun v => (toNNRealSubm v:ℤ)) = oneMod5 p:= by
  ext v
  simp [rangeBd,oneMod5,toNNRealSubm,Fin.exists_fin_succ,exMvIdeal]
end APF.ResGeo.SrcSrc
end
end

/- P.M89986 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
/-- 取滤过系中的数乘 -/
def spanUniv10 (T: ∀ l:Λ,SubRead D n η l) (a:Λ × Fin n → ℝ≥0):PPF W n:= fun E =>
  boxSum Finset.univ fun q:Λ × Fin n => a q • (T q.1).G (q.2+1) E
/-- 用差定义spanBase2 -/
def spanBase2 (D:DigMod W) (n:ℕ) (η:ℝ) (Λ:Finset ℝ):PPF W n:= digitFil D n fun _ => 1 - ∑ l ∈ Λ,winInd η l
end APF.ResGeo
end
end

/- P.M83477 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsDnsHj
open RMA
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
/-- 定义indicatorLow -/
def indicatorLow (η l:ℝ) (j:ℕ):ℕ → ℝ → ℝ≥0:= fun i => if i < j then winInd η l else 0
/-- 取素幂滤过中的差 -/
def indicatorBase4 (η:ℝ) (Λ:Finset ℝ):ℝ → ℝ≥0:= 1 - ∑ l ∈ Λ,winInd η l
omit [Fact p.Prime] in
/-- 推出IsBddWt p 0 -/
theorem constMes:IsBddWt p 0:= IsBddWt.const 0
omit [Fact p.Prime] in
/-- 推出IsBddWt p 1 -/
theorem constBase:IsBddWt p 1:= IsBddWt.const 1
omit [Fact (Nat.Prime p)] in
/-- 求和保持IsBddWt -/
theorem sumMem2 {ι:Type} {s:Finset ι} {γ:ι → ℝ → ℝ≥0} (h: ∀ i ∈ s,IsBddWt p (γ i)) :
    IsBddWt p (∑ i ∈ s,γ i):= Finset.sum_induction γ _ (fun _ _ => IsBddWt.add) constMes h
omit [Fact (Nat.Prime p)] in
/-- 分类验证IsBddWt -/
theorem low2 (l:ℝ) (j i:ℕ):IsBddWt p (indicatorLow η l j i):= by
  unfold indicatorLow
  split_ifs
  exacts [indicatorBase2 η l,constMes]
omit [Fact (Nat.Prime p)] in
/-- 推导素幂滤过条件 -/
theorem indicatorBase_3:IsBddWt p (indicatorBase4 η Λ) :=
  constBase.midFldGt (sumMem2 (p:= p) fun l _ => indicatorBase2 η l).1
/-- 将积写作winInd值 -/
theorem mul298 (l μ:ℝ):winInd η l μ*winInd η l μ = winInd η l μ:= by
  by_cases hμ:μ ∈ window η l <;> simp [winInd,hμ]
/-- 分类证积为零 -/
theorem indicatorEqZero2 {l:ℝ} (hl:l ∈ Λ) (μ:ℝ):winInd η l μ*indicatorBase4 η Λ μ = 0:= by
  by_cases hμ:μ ∈ window η l
  · have:winInd η l μ ≤ ∑ l ∈ Λ,winInd η l μ :=
      Finset.single_le_sum (f:= (winInd η · μ)) (fun _ _ => zero_le) hl
    rw [winInd,Set.indicator_of_mem hμ,Pi.one_apply] at this
    rw [indicatorBase4,Pi.sub_apply,Finset.sum_apply,Pi.one_apply,tsub_eq_zero_of_le this,mul_zero]
  · rw [winInd,Set.indicator_of_notMem hμ,zero_mul]
section Disjoint
variable (hd: ∀ l ∈ Λ, ∀ l' ∈ Λ,l < l' → hiEnd η l ≤ lo η l')
include hd
/-- 反证得l=l' -/
theorem lId2 {l l' μ:ℝ} (hl:l ∈ Λ) (hl':l' ∈ Λ) (hμ:μ ∈ window η l) (hμ':μ ∈ window η l'):l = l':= by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ),h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
/-- 分类证积为零 -/
theorem indicatorEqZero3 {l l':ℝ} (hl:l ∈ Λ) (hl':l' ∈ Λ) (e:l ≠ l') (μ:ℝ):winInd η l μ*winInd η l' μ = 0:= by
  by_cases hμ:μ ∈ window η l
  · rw [winInd,winInd,Set.indicator_of_notMem fun hμ' => e (lId2 hd hl hl' hμ hμ'),mul_zero]
  · rw [winInd,Set.indicator_of_notMem hμ,zero_mul]
/-- 逐点证有限和为一 -/
theorem indicatorEqOne2: ∑ l ∈ Λ,winInd η l+indicatorBase4 η Λ = 1:= by
  funext μ
  rw [indicatorBase4,Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ: ∃ l ∈ Λ,μ ∈ window η l
  · obtain ⟨l,hl,hμ⟩:= hμ
    rw [Finset.sum_eq_single_of_mem (f:= (winInd η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (lId2 hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f:= (winInd η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l,hl,hμ'⟩) _]
    exact zero_le
end Disjoint
/-- 验证q满足LocU -/
theorem zModGt {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → ZMod (p^n)}
    (hE:LocU fun ω α => E α ω):LocU fun ω (q:σ × Fin n) => digitAt p q.2 (E q.1 ω) :=
  hE.comp (uniqueSymmApply ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (bijGtMod (p:= p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
variable (D) in
/-- 由条件集构造集合 -/
def spanRange7 (E:MSS → ZMod (p^n)):Set W.M.F:= {y | ∃ γ,(∀ i,IsBddWt p (γ i)) ∧ y = digitFil D n γ E}
/-- 展开求spanBase2的值 -/
theorem spanRange23:spanBase2 D n η Λ = digitFil D n fun _ => indicatorBase4 η Λ:= rfl
/-- 改写求digitFil的值 -/
theorem spanRangeEq {γ γ':ℕ → ℝ → ℝ≥0} (h: ∀ i < n,γ i = γ' i) (E:MSS → ZMod (p^n)) :
    digitFil D n γ E = digitFil D n γ' E:= spanE fun i hi => by rw [h i (Finset.mem_range.1 hi)]
variable [W.IsDense] {E:MSS → ZMod (p^n)} (hE:LocU E)
include hE
/-- 将digitFil化为数乘 -/
theorem spanRange10 {γ:ℕ → ℝ → ℝ≥0} (h: ∀ i,IsBddWt p (γ i)) (c:ℝ≥0) :
    digitFil D n (c • γ) E = c • digitFil D n γ E:= (spanRange h h c hE).2.1
/-- 化简证digitFil为零 -/
theorem valEqZero78:digitFil D n 0 E = 0:= by
  simpa using spanRange10 (D:= D) hE (γ:= 0) (fun _ => constMes) 0
/-- 按定义核对D条件 -/
theorem spanRange9:SmulInfixl (spanRange7 D E):= by
  obtain ⟨𝒦,flat,mem, -⟩:= D.flat (E:= fun i:Fin n => digitAt p i ∘ E)
    (hE.comp (uniqueSymmApply (Equiv.ofBijective _ (bijGtMod (p:= p) n))))
  refine flat.elimCone ⟨⟨0,fun _ => constMes,(valEqZero78 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ,hγ,rfl⟩
    exact ⟨c • γ,fun i => (hγ i).smul c,(spanRange10 hE hγ c).symm⟩
  · rintro _ ⟨γ,hγ,rfl⟩ _ ⟨γ',hγ',rfl⟩
    exact ⟨γ+γ',fun i => (hγ i).add (hγ' i),(spanRange hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ,hγ,rfl⟩
    exact flat.spanMemL fun i hi => mem _ ⟨i,Finset.mem_range.1 hi⟩ (hγ i)
/-- 把boxSum化为和式 -/
theorem spanEqRange {ι:Type} (s:Finset ι) {γ:ι → ℕ → ℝ → ℝ≥0} (h: ∀ q i,IsBddWt p (γ q i)) :
    boxSum s (fun q => digitFil D n (γ q) E) = digitFil D n (∑ q ∈ s,γ q) E:= by
  classical
  induction s using Finset.induction_on with
  | empty => rw [spanEqZero,Finset.sum_empty,valEqZero78 hE]
  | insert a s ha ih =>
    rw [span4 (spanRange9 hE) ha fun q _ => ⟨γ q,h q,rfl⟩,ih,Finset.sum_insert ha,
      (spanRange (h a) (fun i => Finset.sum_apply i s γ ▸ sumMem2 fun q _ => h q i) 1 hE).1]
/-- 把配对展开为求和 -/
theorem matEqMin2 {l:ℝ} {j:ℕ} (hj:j ≤ n) {γ:ℕ → ℝ → ℝ≥0} (hγ: ∀ i,IsBddWt p (γ i)) :
    cPair (digitFil D n (indicatorLow η l j) E) (digitFil D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ,((winInd η l μ*γ i μ:ℝ≥0):ℝ) ∂D.m:= by
  rw [(spanRange (low2 l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [indicatorLow,Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [indicatorLow,Finset.mem_range.1 hi]
omit hE in
/-- 改写核对winInd条件 -/
theorem indicatorBase {l:ℝ} (h:WinOK p η l): ∫ μ,(winInd η l μ:ℝ) ∂D.m = winMass η:= by
  rw [D.mes2 (le_trans (by norm_num) h.seven_le),h.indicatorBase.1]
/-- 将cPair化为积 -/
theorem matEqMul9 {l:ℝ} (h:WinOK p η l) {j:ℕ} (hj:j ≤ n) :
    cPair (digitFil D n (indicatorLow η l j) E) (entF W E) = j*winMass η:= by
  rw [← spanRange2 (D:= D) hE,matEqMin2 hE hj fun _ => constBase]
  simp [indicatorBase h]
/-- 将cPair化为积 -/
theorem matEqMul23 {l:ℝ} (h:WinOK p η l) {j j':ℕ} (hj:j ≤ j') (hj':j' ≤ n) :
    cPair (digitFil D n (indicatorLow η l j) E) (digitFil D n (indicatorLow η l j') E) = j*winMass η:= by
  rw [matEqMin2 hE (hj.trans hj') (low2 l j'),Finset.sum_congr rfl fun i hi => by
    rw [indicatorLow,ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [mul298,indicatorBase h,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
/-- 化简证cPair为零 -/
theorem matEqZero25 {l:ℝ} (hl:l ∈ Λ) {j:ℕ} (hj:j ≤ n) :
    cPair (digitFil D n (indicatorLow η l j) E) (spanBase2 D n η Λ E) = 0:= by
  rw [spanRange23,matEqMin2 hE hj fun _ => indicatorBase_3]
  simp [indicatorEqZero2 hl]
/-- 分类证cPair为零 -/
theorem matEqMin3 (hd: ∀ l ∈ Λ, ∀ l' ∈ Λ,l < l' → hiEnd η l ≤ lo η l') {l l':ℝ} (hl:l ∈ Λ) (hl':l' ∈ Λ)
    (e:l ≠ l') {j:ℕ} (hj:j ≤ n) (j':ℕ) :
    cPair (digitFil D n (indicatorLow η l j) E) (digitFil D n (indicatorLow η l' j') E) = 0:= by
  rw [matEqMin2 hE hj (low2 l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold indicatorLow
  split_ifs <;> simp [indicatorEqZero3 hd hl hl' e]
/-- 将box值化为entF W E -/
theorem span53 (hd: ∀ l ∈ Λ, ∀ l' ∈ Λ,l < l' → hiEnd η l ≤ lo η l') :
    (APF.RMA.box (boxSum Finset.univ (fun l:Λ => digitFil D n (indicatorLow η l n) E)) (spanBase2 D n η Λ E)) = entF W E:= by
  rw [spanEqRange hE _ fun (l:Λ) => low2 l n,spanRange23, ← (spanRange (fun i => Finset.sum_apply i _
    (fun l:Λ => indicatorLow η l n) ▸ sumMem2 fun l _ => low2 l n i) (fun _ => indicatorBase_3) 1 hE).1,
    ← spanRange2 (D:= D) hE]
  refine spanRangeEq (fun i hi => ?_) E
  rw [Pi.add_apply,Finset.sum_apply, ← indicatorEqOne2 hd, ← Finset.sum_coe_sort Λ]
  simp only [indicatorLow,ite_eq_left hi]
end APF.ResGeo.IsDnsHj
end
end

/- P.M68587 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsDnsHj
open RMA
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
/-- 给出素幂滤过条件 -/
inductive GeneralPositionA (T: ∀ l:Λ,SubRead D n η l) (E:MSS → ZMod (p^n)):W.M.F → W.M.F → Prop
  | suppIdeal (l:Λ) {j:ℕ} (hj:j ≤ n):GeneralPositionA T E ((T l).G j E) (digitFil D n (indicatorLow η l j) E)
  | sumSm2:GeneralPositionA T E (spanBase2 D n η Λ E) (spanBase2 D n η Λ E)
  | top:GeneralPositionA T E (entF W E) (entF W E)
/-- 用条件集定义coneA -/
def coneA (T: ∀ l:Λ,SubRead D n η l) (E:MSS → ZMod (p^n)):Set W.M.F:= {x | ∃ y,Span (GeneralPositionA T E) x y}
/-- ParSpan含par等字段 -/
structure ParSpan (p:ℕ) (η:ℝ) (Λ:Finset ℝ):Prop where
  par: ∀ l ∈ Λ,WinOK p η l
  disjointSpan: ∀ l ∈ Λ, ∀ l' ∈ Λ,l < l' → hiEnd η l ≤ lo η l'
variable (T: ∀ l:Λ,SubRead D n η l) (E:MSS → ZMod (p^n))
/-- (T l).G j E属于coneA -/
theorem smMat51 (l:Λ) {j:ℕ} (hj:j ≤ n):(T l).G j E ∈ coneA T E:= ⟨_, .gen (.suppIdeal l hj)⟩
/-- entF W E属于coneA T E -/
theorem cone10:entF W E ∈ coneA T E:= ⟨_, .gen .top⟩
/-- 验证spanGtAdd -/
theorem spanGtAdd (a:Λ × Fin n → ℝ≥0):Span (GeneralPositionA T E) (spanUniv10 T a E)
    (boxSum Finset.univ fun q => a q • digitFil D n (indicatorLow η q.1 (q.2+1)) E) :=
  Span.spanA fun q _ => .smul _ (.gen (.suppIdeal q.1 q.2.2))
/-- spanUniv10属于coneA -/
theorem addIcc (a:Λ × Fin n → ℝ≥0):spanUniv10 T a E ∈ coneA T E:= ⟨_,spanGtAdd T E a⟩
variable [W.IsDense] {E} (hE:LocU E)
include hE
omit T in
/-- 验证smMatGt2 -/
theorem smMatGt2:StabFix E (spanBase2 D n η Λ E):= (spanRange5 fun _ => indicatorBase_3).eqv.evalEqU hE
/-- 分情形得StabFix E x -/
theorem GeneralPositionA.evalEqU {T: ∀ l:Λ,SubRead D n η l} {x y:W.M.F} (h:GeneralPositionA T E x y):StabFix E x:= by
  cases h with
  | suppIdeal l hj => exact ((T l).eqvReflMat _ hj).eqv.evalEqU hE
  | sumSm2 => exact smMatGt2 hE
  | top => exact smMat3 hE.1
/-- cPair非负 -/
theorem matNonneg4 (l:Λ) {j:ℕ} (hj:j ≤ n) {u:W.M.F} (hu:StabFix E u):0 ≤ cPair ((T l).G j E) u :=
  matNonneg ((T l).eqvReflMat j hj) ((T l).diffHj j j le_rfl hj) hE (hu.impMono hE.1)
/-- 用cPair控制乘j的积 -/
theorem mulLeMat12 (l:Λ) {j j':ℕ} (hj:j ≤ j') (hj':j' ≤ n) :
    j*winMass η ≤ cPair ((T l).G j E) ((T l).G j' E):= by
  have hn:= hj.trans hj'
  have:= powLeMat (ϱ:= 1) ((T l).eqvReflMat j hn) (by simpa using (T l).lamGt2 j hn) hE.1 (f:= id) hE
    (((T l).eqvReflMat j' hj').eqv.evalEqU hE) (iffIndepIff.1 (valIffComap.1 ((T l).diffHj j j' hj hj')) E hE)
  rwa [zero_mul,sub_zero,Function.id_comp,((T l).matEqMul2 j hn E hE).2] at this
variable {T} (h:ParSpan p η Λ)
include h
/-- 比较cPair的取值 -/
private theorem matBd37 (l:Λ) {j:ℕ} (hj:j ≤ n) {x y:W.M.F} (hx:GeneralPositionA T E x y) :
    cPair (digitFil D n (indicatorLow η l j) E) y ≤ cPair ((T l).G j E) x:= by
  have fix:= hx.evalEqU hE
  cases hx with
  | sumSm2 => exact (matEqZero25 hE l.2 hj).trans_le (matNonneg4 T hE l hj fix)
  | top => rw [matEqMul9 hE (h.par l l.2) hj,matE,((T l).matEqMul2 j hj E hE).1]
  | @suppIdeal l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with hjj | hjj
      · exact (matEqMul23 hE (h.par l l.2) hjj hj').trans_le (mulLeMat12 T hE l hjj hj')
      · rw [matE,matE ((T l).G j E)]
        exact (matEqMul23 hE (h.par l l.2) hjj hj).trans_le (mulLeMat12 T hE l hjj hj)
    · exact (matEqMin3 hE h.disjointSpan l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (matNonneg4 T hE l hj fix)
/-- 用cPair控制cPair y y' -/
private theorem matBd42 {x y x' y':W.M.F} (hx:GeneralPositionA T E x y) (hx':GeneralPositionA T E x' y'):cPair y y' ≤ cPair x x':= by
  cases hx with
  | suppIdeal l hj => exact matBd37 hE h l hj hx'
  | sumSm2 =>
    cases hx' with
    | suppIdeal l hj => rw [matE,matE (spanBase2 D n η Λ E)]; exact matBd37 hE h l hj .sumSm2
    | sumSm2 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | suppIdeal l hj => rw [matE,matE (entF W E)]; exact matBd37 hE h l hj .top
    | sumSm2 => exact le_rfl
    | top => exact le_rfl
variable (T) in
/-- 选取hyA2满足FlatSpan -/
theorem exspanDim: ∃ hyA2,FlatSpan (truncSum W n E) hyA2 (spanRange7 D E) (GeneralPositionA T E) ∧
    ∀ u:W.M.F,IsRenamingInv u → L2F.stepCan (truncSum W n E) hyA2 u ∧ cPair (truncSum W n E) u = 0:= by
  obtain ⟨E', -, ind⟩:= isRatLeSqrt Unit hE.1
  obtain ⟨B,hB, -⟩:= hE.rangeE ind.symm
  obtain ⟨topA,xiA,hIsEqIsHomIff2,comapBdL, -⟩:= matRange (D:= D) hE hB
  refine ⟨spanRange15 W n B E,⟨topA,spanRange9 hE, ?_,fun x y hx => ?_,fun x y hx => ?_,
    fun _ _ _ _ => matBd42 hE h⟩,fun u hu => ?_⟩
  · rintro _ ⟨γ,hγ,rfl⟩
    exact comapBdL γ hγ
  · cases hx with
    | suppIdeal l hj => exact ⟨_,low2 l _,rfl⟩
    | sumSm2 => exact ⟨_,fun _ => indicatorBase_3,rfl⟩
    | top => exact ⟨_,fun _ => constBase,(spanRange2 hE).symm⟩
  · cases hx with
    | suppIdeal l hj => exact (T l).matGt6 _ hj E hE
    | sumSm2 => exact IsAsymptotic.reflA _ _
    | top => exact IsAsymptotic.reflA _ _
  · have:= mat97 topA ⟨xiA.1,xiA.2.monoLeft hE.1⟩ ⟨hIsEqIsHomIff2.1,hIsEqIsHomIff2.2.monoLeft⟩ hu
    exact ⟨this.1,this.2.1⟩
variable (T) in
/-- 构造cone14的见证 -/
theorem cone14:SmulInfixl (coneA T E) :=
  let ⟨_,G,_⟩:= exspanDim T hE h
  G.spanA5
/-- 按定义验证IsPolar -/
theorem matMat {x:W.M.F} (hx:x ∈ coneA T E):IsPolar x ∧ StabFix E x:= by
  obtain ⟨y,hx⟩:= hx
  obtain ⟨_,G,inv⟩:= exspanDim T hE h
  refine ⟨?_,hx.isIntGtPow2 (smMatCl E).1 fun _ _ hS => hS.evalEqU hE⟩
  obtain ⟨γ,hγ,rfl⟩:= G.smsMem hx
  simpa using (G.genRefl hx).top2 G.topA (G.comapBdL _ (G.smsMem hx)) ((spanRange5 hγ).isCentered E hE) inv 0
variable (T)
/-- 分情形求cPair的值 -/
theorem matEqMin4 (l l':Λ) {j j':ℕ} (hj:j ≤ n) (hj':j' ≤ n) :
    cPair ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j':ℕ)*winMass η else 0:= by
  obtain ⟨_,G, -⟩:= exspanDim T hE h
  rw [G.leAntisymmBdEq (.gen (.suppIdeal l hj)) (.gen (.suppIdeal l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with hjj | hjj
    · rw [matEqMul23 hE (h.par l l.2) hjj hj',min_eq_left hjj]
    · rw [matE,matEqMul23 hE (h.par l l.2) hjj hj,min_eq_right hjj]
  · exact matEqMin3 hE h.disjointSpan l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
/-- 将box值化为entF W E -/
theorem span56:(APF.RMA.box (boxSum Finset.univ (fun l => (T l).G n E)) (spanBase2 D n η Λ E)) = entF W E:= by
  obtain ⟨_,G, -⟩:= exspanDim T hE h
  refine G.xE23 ?_ (.gen .top)
  rw [← span53 (D:= D) hE h.disjointSpan]
  exact .box (Span.spanA fun l _ => .gen (.suppIdeal l le_rfl)) (.gen .sumSm2)
/-- 逐项验证IsAsymptotic -/
theorem matGtBase2 (a:Λ × Fin n → ℝ≥0):IsAsymptotic (truncSum W n E) (spanUniv10 T a E)
    (digitFil D n (fun i => ∑ q:Λ × Fin n,if i ≤ (q.2:ℕ) then a q • winInd η q.1 else 0) E):= by
  obtain ⟨_,G, -⟩:= exspanDim T hE h
  have:= G.genRefl (spanGtAdd T E a)
  simp only [← spanRange10 hE (low2 _ _)] at this
  rw [spanEqRange hE _ (γ:= fun q:Λ × Fin n => a q • indicatorLow η q.1 (q.2+1)) fun q i =>
    (low2 _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply,indicatorLow,Nat.lt_succ_iff,smul_ite,smul_zero]
/-- 数乘属于coneA T E -/
private theorem wittMemAdd (a:Λ × Fin n → ℝ≥0) (q:Λ × Fin n):a q • (T q.1).G (q.2+1) E ∈ coneA T E :=
  (cone14 T hE h).smul _ _ (smMat51 T E q.1 q.2.2)
/-- 由spanUniv10推得add7 -/
theorem add7 (a b:Λ × Fin n → ℝ≥0):spanUniv10 T (a+b) E = (APF.RMA.box (spanUniv10 T a E) (spanUniv10 T b E)):= by
  rw [spanUniv10,spanUniv10,spanUniv10,
    ← (cone14 T hE h).span5 (fun q _ => wittMemAdd T hE h a q) fun q _ => wittMemAdd T hE h b q]
  exact spanE fun q _ => (add5 _ _ _).symm
/-- 由ha推得finsupp3 -/
theorem finsupp3 {a:Λ × Fin n → ℝ≥0} (q:Λ × Fin n) (ha: ∀ q' ≠ q,a q' = 0) :
    spanUniv10 T a E = a q • (T q.1).G (q.2+1) E :=
  (cone14 T hE h).span9 (Finset.mem_univ q) (wittMemAdd T hE h a q) fun q' _ e => by
    rw [ha q' e,RMA.valEqZero3]
/-- 把配对展开为求和 -/
theorem matE95 {z:W.M.F} (hz:z ∈ coneA T E) (a:Λ × Fin n → ℝ≥0) :
    cPair z (spanUniv10 T a E) = ∑ l, ∑ j,a (l,j)*cPair z ((T l).G (j+1) E):= by
  rw [spanUniv10,(cone14 T hE h).matBd2 hz fun q _ => wittMemAdd T hE h a q,Fintype.sum_prod_type]
  simp only [matE2]
/-- 把配对展开为求和 -/
theorem matEqMin6 (a b:Λ × Fin n → ℝ≥0):cPair (spanUniv10 T a E) (spanUniv10 T b E) =
    ∑ l, ∑ j, ∑ j',(a (l,j)*b (l,j'):ℝ)*(min (j:ℕ) j'+1)*winMass η:= by
  rw [matE,matE95 T hE h (addIcc T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [matE,matE95 T hE h (smMat51 T E l j.2),Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [matEqMin4 T hE h l l' j.2 j'.2,ite_eq_right e.symm,mul_zero]) (by simp),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [matEqMin4 T hE h l l j.2 j'.2,ite_eq_left rfl,Nat.succ_min_succ]
  push_cast
  ring
/-- 把配对展开为求和 -/
theorem matEqSum4 (a:Λ × Fin n → ℝ≥0) :
    cPair (spanUniv10 T a E) (entF W E) = ∑ l, ∑ j,(a (l,j):ℝ)*(j+1)*winMass η:= by
  rw [matE,matE95 T hE h (cone10 T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).matEqMul2 _ j.2 E hE).1]
  push_cast
  ring
omit hE in
/-- 用spanE推出CtrEqv -/
theorem eqvSpan (a:Λ × Fin n → ℝ≥0):CtrEqv (spanUniv10 T a) where
  eqv g E hE:= by
    rw [spanUniv10,span2]
    exact spanE fun q _ => by rw [smul_comm,((T q.1).eqvReflMat _ q.2.2).eqv g E hE]
  isCentered E hE:= (matMat hE h (addIcc T E a)).1
omit [W.IsDense] hE h
/-- 推出spanUniv10 T 0 E=0 -/
theorem combEqZero (E:MSS → ZMod (p^n)):spanUniv10 T 0 E = 0:= spanEqZero3 fun _ _ => RMA.valEqZero3 _
/-- 由spanE推得spanEq -/
theorem spanEq (t:ℝ≥0) (a:Λ × Fin n → ℝ≥0) (E:MSS → ZMod (p^n)):spanUniv10 T (t • a) E = t • spanUniv10 T a E:= by
  rw [spanUniv10,spanUniv10,span3]
  exact spanE fun q _ => mul_smul _ _ _
/-- 改写证明mul97 -/
theorem mul97 (a:Λ × Fin n → ℝ≥0) (β:(ZMod (p^n))ˣ) (hE:LocU E) :
    spanUniv10 T a (fun ω => β*E ω) = spanUniv10 T a E :=
  spanE fun q _ => by rw [(T q.1).mul30 _ q.2.2 β E hE]
/-- 由h0推得spanEqNeEq -/
theorem spanEqNeEq (a:Λ × Fin n → ℝ≥0) {E E':MSS → ZMod (p^n)}
    (e: ∀ l (j:Fin n),a (l,j) ≠ 0 → ∀ ω,(p:ZMod (p^n))^((j:ℕ)+1) ∣ E ω-E' ω) :
    spanUniv10 T a E = spanUniv10 T a E' :=
  spanE fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0,RMA.valEqZero3,RMA.valEqZero3]
    · rw [(T q.1).zMod_24 _ q.2.2 E E' (e q.1 q.2 h0)]
end APF.ResGeo.IsDnsHj
end
end

/- P.M94873 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsDnsHj
open RMA
section IsCMCond
variable {ι:Type} {n:ℕ}
/-- 给出素幂滤过条件 -/
def computableGtTail (A:ι × Fin n → ℝ≥0) (l:ι) (m:ℕ):ℝ≥0:= ∑ j:Fin n,if m ≤ (j:ℕ) then A (l,j) else 0
/-- 逐项证明addEqRel -/
theorem addEqRel (A B:ι × Fin n → ℝ≥0) (l:ι) (m:ℕ):computableGtTail (A+B) l m = computableGtTail A l m+computableGtTail B l m:= by
  simp only [computableGtTail, ← Finset.sum_add_distrib,Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
/-- A的上界 -/
theorem iteEqLeftLeSumLe (A:ι × Fin n → ℝ≥0) (l:ι) {m:ℕ} {j:Fin n} (h:m ≤ j):A (l,j) ≤ computableGtTail A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f:= fun j:Fin n => if m ≤ (j:ℕ) then A (l,j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
/-- computableGtTail为零 -/
theorem valEqZero370 {A:ι × Fin n → ℝ≥0} {l:ι} {m:ℕ} (h: ∀ j:Fin n,m ≤ j → A (l,j) = 0) :
    computableGtTail A l m = 0:= Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)
variable [DecidableEq ι]
/-- 分类证明single58 -/
theorem single58 (l₀:ι) (j₀:Fin n) (t:ℝ≥0) (l:ι) (m:ℕ) :
    computableGtTail (Pi.single (l₀,j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0:= by
  rw [computableGtTail,Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e:l = l₀ <;> simp [e]
/-- 选取A满足A' -/
private theorem single175 {κ:Type} [DecidableEq κ] (A:κ → ℝ≥0) (q:κ) {t:ℝ≥0} (h:t ≤ A q) :
    ∃ A':κ → ℝ≥0,A = A'+Pi.single q t ∧ A' q = A q-t ∧ ∀ q' ≠ q,A' q' = A q':= by
  refine ⟨Function.update A q (A q-t),funext fun q' => ?_,by simp,fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]
variable [Fintype ι]
/-- 用基数定义size -/
private def size (A:ι × Fin n → ℝ≥0):ℕ:= (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
/-- 构造size所需见证 -/
private theorem cardLePow {A A':ι × Fin n → ℝ≥0} {q t} (h:A' q = A q-t) (h': ∀ q' ≠ q,A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A):= by
  have sub:(Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h,e,zero_tsub]
      · rw [h' q' ne,e])
  exact ⟨Finset.card_le_card sub,fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q,by simpa using h0,by simp [h,e]⟩)⟩
/-- 对hs归纳得P A B -/
theorem szInd (i:ℕ) {P:(ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add: ∀ A B A' B',P A B → P A' B' → P (A+A') (B+B')) (zero: ∀ B,P 0 B)
    (low: ∀ l (j:Fin n) t,(j:ℕ) < i → P (Pi.single (l,j) t) 0)
    (pair: ∀ l (j j':Fin n) t,(j:ℕ) ≤ j'+i → P (Pi.single (l,j) t) (Pi.single (l,j') t))
    {A B:ι × Fin n → ℝ≥0} (h: ∀ l m,computableGtTail A l (m+i) ≤ computableGtTail B l m):P A B:= by
  induction hs:size A+size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l,j⟩,hq,max⟩:= Finset.exists_max_image _ (fun q:ι × Fin n => q.2) ne
  replace hq:A (l,j) ≠ 0:= by simpa using hq
  rcases lt_or_ge (j:ℕ) i with hj | hj
  · obtain ⟨A',e,h₁,h₂⟩:= single175 A (l,j) le_rfl
    have lt:= (cardLePow h₁ h₂).2 hq rfl
    have:= add _ _ _ _ (ih _ (by omega) (A:= A') (B:= B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l,j)) hj)
    · rwa [← e,add_zero] at this
    · rw [e,addEqRel]; exact le_self_add
  obtain ⟨j',hj',hB⟩: ∃ j':Fin n,(j:ℕ)-i ≤ j' ∧ B (l,j') ≠ 0:= by
    by_contra! none
    have:= (iteEqLeftLeSumLe A l (Nat.sub_add_cancel hj).le).trans (h l (j-i))
    exact hq (le_zero_iff.1 (this.trans_eq (valEqZero370 none)))
  obtain ⟨A',eA,a₁,a₂⟩:= single175 A (l,j) (min_le_left _ (B (l,j')))
  obtain ⟨B',eB,b₁,b₂⟩:= single175 B (l,j') (min_le_right (A (l,j)) _)
  have lt:size A'+size B' < size A+size B:= by
    rcases le_total (A (l,j)) (B (l,j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((cardLePow a₁ a₂).2 hq (min_eq_left hle)) (cardLePow b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (cardLePow a₁ a₂).1 ((cardLePow b₁ b₂).2 hB (min_eq_right hle))
  have:= add _ _ _ _ (ih _ (hs ▸ lt) (A:= A') (B:= B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l,j)) (B (l,j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m+i) j with hm | hm
  · have:= h l' m
    generalize min (A (l,j)) (B (l,j')) = t at eA eB
    rw [eA,eB,addEqRel,addEqRel,single58,single58] at this
    simpa only [hm,show m ≤ j' by omega,add_le_add_iff_right] using this
  · refine (valEqZero370 fun k hk => ?_).trans_le zero_le
    have hk':j < k:= hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l',k) (by simpa using hA)).not_gt hk'
end IsCMCond
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
/-- 定义LeShift -/
def LeShift (κ:ZMod (p^n)) (x y:PPF W n):Prop :=
  ∀ E E',LocU (pairV E E') → (APF.RMA.box (x (fun ω => E ω+κ*E' ω)) (y E')) = (APF.RMA.box (x E) (y E'))
/-- 构造LocU所需见证 -/
theorem updateGt {E E':MSS → ZMod (p^n)} (hE:LocU (pairV E E')) (β:(ZMod (p^n))ˣ) (κ:ZMod (p^n)) :
    LocU (pairV (fun ω => β*E ω+κ*E' ω) E'):= by
  obtain ⟨h,h',ind⟩:= indepIff.1 hE
  have:= ind.mvPDvdEval h fun y => β.mulLeft.trans (Equiv.addRight (κ*y))
  exact indepIff.2 ⟨this.1,h',this.2⟩
/-- 化简传递LocU条件 -/
theorem addGt4 {E E':MSS → ZMod (p^n)} (hE:LocU (pairV E E')) (κ:ZMod (p^n)) :
    LocU (pairV (fun ω => E ω+κ*E' ω) E'):= by simpa using updateGt hE 1 κ
/-- 验证E满足LeShift -/
theorem LeShift.smul {κ:ZMod (p^n)} {x y:PPF W n} (h:LeShift κ x y) (t:ℝ≥0) :
    LeShift κ (fun E => t • x E) fun E => t • y E:= fun E E' hE => by rw [← boxE,h E E' hE,boxE]
/-- (κ*χ) x y满足LeShift -/
theorem LeShift.mul {κ:ZMod (p^n)} {x y:PPF W n} (h:LeShift κ x y) (χ:ZMod (p^n)):LeShift (κ*χ) x y:= by
  have nat: ∀ m:ℕ,LeShift (κ*(m:ZMod (p^n))) x y:= fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (addGt4 hE (κ*m))]
      simp only [Nat.cast_succ,mul_add,mul_one,add_mul,add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
/-- 推出LeShift κ x' y' -/
theorem LeShift.congr {κ:ZMod (p^n)} {x y x' y':PPF W n} (h:LeShift κ x y) (hx: ∀ E,LocU E → x' E = x E)
    (hy: ∀ E,LocU E → y' E = y E):LeShift κ x' y':= fun E E' hE => by
  rw [hx _ (indepIff.1 (addGt4 hE κ)).1,hx _ (indepIff.1 hE).1,hy _ (indepIff.1 hE).2.1,
    h E E' hE]
/-- 用Le刻画LeShift 1 x y -/
theorem smIff11 {x y:PPF W n}:LeShift 1 x y ↔ Le x y:= by simp only [LeShift,Le,one_mul]
/-- 分情形验证LeShift -/
theorem smZMod90 {l:ℝ} (T:SubRead D n η l) (i:Fin 2) (χ:ZMod (p^n)) {j j':ℕ} (hj:j ≤ n) (hj':j' ≤ n)
    (h:j ≤ j'+i):LeShift ((p:ZMod (p^n))^(i:ℕ)*χ) (T.G j) (T.G j'):= by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (smIff11.2 (T.diffHj j j' hle hj')).mul ((p:ZMod (p^n))^(i:ℕ)*χ)
  · obtain rfl:i = 1:= by omega
    obtain rfl:j = j'+1:= by omega
    simpa using LeShift.mul (κ:= p) (T.hLt4 j' hj) χ
variable [W.IsDense] (T: ∀ l:Λ,SubRead D n η l) (h:ParSpan p η Λ)
include h
omit T in
/-- 验证shiftElimEq -/
theorem shiftElimEq {T: ∀ l:Λ,SubRead D n η l} {E E':MSS → ZMod (p^n)} (hE:LocU (pairV E E')) {x x' y y':W.M.F}
    (hx:x ∈ coneA T E) (hx':x' ∈ coneA T E) (hy:y ∈ coneA T E') (hy':y' ∈ coneA T E') :
    (APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y')) = (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y')):= by
  obtain ⟨h₁,h₂,ind⟩:= indepIff.1 hE
  exact (dist2 ind (matMat h₁ h hx).1 (matMat h₁ h hx').1
    (matMat h₁ h ((cone14 T h₁ h).box _ hx _ hx')).1 (matMat h₁ h hx).2 (matMat h₁ h hx').2
    (matMat h₂ h hy).2 (matMat h₂ h hy').2).2.2.symm
open Classical in
/-- 化简验证LeShift -/
theorem smZMod70 (i:Fin 2) (χ:ZMod (p^n)) {A B:Λ × Fin n → ℝ≥0} (hAB: ∀ l m,computableGtTail A l (m+i) ≤ computableGtTail B l m) :
    LeShift ((p:ZMod (p^n))^(i:ℕ)*χ) (spanUniv10 T A) (spanUniv10 T B):= by
  have single: ∀ l j t E,LocU E → spanUniv10 T (Pi.single (l,j) t) E = t • (T l).G (j+1) E:= fun l j t E hE => by
    rw [finsupp3 T hE h (l,j) fun _ e => by simp [e],Pi.single_eq_same]
  refine szInd (P:= fun A B => LeShift ((p:ZMod (p^n))^(i:ℕ)*χ) (spanUniv10 T A) (spanUniv10 T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [combEqZero,combEqZero]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have hEImpl:= addGt4 hE ((p:ZMod (p^n))^(i:ℕ)*χ)
    have m:= addIcc T
    rw [add7 T (indepIff.1 hEImpl).1 h,add7 T (indepIff.1 hE).1 h,
      add7 T (indepIff.1 hE).2.1 h,shiftElimEq h hEImpl (m _ _) (m _ _) (m _ _) (m _ _),
      shiftElimEq h hE (m _ _) (m _ _) (m _ _) (m _ _),s E E' hE,s' E E' hE]
  · exact ((smZMod90 (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [combEqZero,(T l).valEqZero21,RMA.valEqZero10]
  · exact ((smZMod90 (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)
/-- 化简验证Le -/
theorem spanUniv22 (a:Λ × Fin n → ℝ≥0):Le (spanUniv10 T a) (spanUniv10 T a):= by
  simpa [smIff11] using smZMod70 T h 0 1 (A:= a) fun _ _ => le_rfl
/-- 定义flat6 -/
private def flat6 (Λ:Finset ℝ) (n:ℕ) (ϱ:ℝ≥0):Λ × Fin n → ℝ≥0:= fun q => if (q.2:ℕ)+1 = n then ϱ else 0
/-- 化简证明spanEqSpan3 -/
private theorem spanEqSpan3 (ϱ:ℝ≥0) {E:MSS → ZMod (p^n)} (hE:LocU E) :
    spanUniv10 T (flat6 Λ n ϱ) E = ϱ • boxSum Finset.univ fun l => (T l).G n E:= by
  have flat:= cone14 T hE h
  rw [spanUniv10,flat.span15 fun q => flat.smul _ _ (smMat51 T E q.1 q.2.2),span3]
  refine spanE fun l _ => ?_
  cases n with
  | zero => rw [(T l).valEqZero21,RMA.valEqZero10,Finset.univ_eq_empty,spanEqZero]
  | succ m =>
    rw [flat.span9 (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (smMat51 T E l (Fin.last m).2))
      fun j _ e => by rw [flat6,ite_eq_right fun e' => e (Fin.ext (by simpa using e')),RMA.valEqZero3]]
    simp [flat6]
/-- 验证数乘满足Le -/
theorem spanUnivGt (a:Λ × Fin n → ℝ≥0) {ϱ:ℝ≥0} (ha: ∀ l, ∑ j,a (l,j) ≤ ϱ) :
    Le (spanUniv10 T a) fun E => ϱ • entF W E:= fun E E' hE => by
  have h₂:= (indepIff.1 hE).2.1
  have top:(APF.RMA.box (spanUniv10 T a (fun ω => E ω+E' ω)) (spanUniv10 T (flat6 Λ n ϱ) E')) =
      (APF.RMA.box (spanUniv10 T a E) (spanUniv10 T (flat6 Λ n ϱ) E')):= by
    refine smIff11.1 ?_ E E' hE
    simpa using smZMod70 T h 0 1 (A:= a) (B:= flat6 Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (valEqZero370 fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last:= iteEqLeftLeSumLe (flat6 Λ n ϱ) l (j:= ⟨n-1,Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [flat6,ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc: ∀ L,LocU (pairV L E') → (APF.RMA.box (spanUniv10 T a L) (ϱ • entF W E')) =
      (APF.RMA.box (APF.RMA.box (spanUniv10 T a L) (spanUniv10 T (flat6 Λ n ϱ) E')) (ϱ • spanBase2 D n η Λ E')):= fun L hL => by
    obtain ⟨h₁, -, ind⟩:= indepIff.1 hL
    have mem:= matMat h₁ h (addIcc T L a)
    rw [← span56 T h₂ h,boxE, ← spanEqSpan3 T h ϱ h₂]
    exact (dist3 ind mem.1 mem.2 (matMat h₂ h (addIcc T E' _)).2
      ((smMatCl E').1.smul ϱ _ (smMatGt2 h₂))).2
  beta_reduce
  rw [assoc E hE,assoc _ (by simpa using addGt4 hE 1),top]
end APF.ResGeo.IsDnsHj
end
end

/- P.M95214 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
/-- 使cPair与和式相等 -/
theorem mat183 {K:Type} [Field K] {W:GsGeo K} [W.IsDense] {σ:Type} [Fintype σ] {Γ:σ → Type}
    {Z: ∀ α,MSS → Γ α} (h:MutuallyIndep Z) {𝒦:σ → Set W.M.F} (flat: ∀ α,SmulInfixl (𝒦 α))
    (hN: ∀ α, ∀ x ∈ 𝒦 α,IsPolar x ∧ StabFix (Z α) x): ∃ ℒ:Set W.M.F,SmulInfixl ℒ ∧ (∀ α,𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ,IsPolar x ∧ StabFix (fun ω α => Z α ω) x) ∧ ∀ x x':σ → W.M.F,(∀ α,x α ∈ 𝒦 α) → (∀ α,x' α ∈ 𝒦 α) →
        cPair (boxSum Finset.univ x) (boxSum Finset.univ x') = ∑ α,cPair (x α) (x' α):= by
  classical
  obtain ⟨Z', -, ind⟩:= isRatLeSqrt Unit (Loc.prodSubms h.1)
  have prod:= fun {x x':σ → W.M.F} (hx: ∀ α,x α ∈ 𝒦 α) (hx': ∀ α,x' α ∈ 𝒦 α) =>
    matCondEqDist h ind.symm (fun α => (flat α).coneGen) hN hx hx' (smMatCl Z').1.zero (smMatCl Z').1.zero
  simp only [boxEqTop,matEqZero2,add_zero] at prod
  refine ⟨{y | ∃ x:σ → W.M.F,(∀ α,x α ∈ 𝒦 α) ∧ y = boxSum Finset.univ x},⟨?_, ?_, ?_, ?_⟩,fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0,fun α => (flat α).zero,(spanEqZero3 fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x,hx,rfl⟩
    exact ⟨_,fun α => (flat α).smul c _ (hx α),span3 c _ x⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨x',hx',rfl⟩
    exact ⟨_,fun α => (flat α).box _ (hx α) _ (hx' α),(prod hx hx').2.2.2⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨x',hx',rfl⟩ _ ⟨z,hz,rfl⟩
    rw [(prod hx hx').2.2.2,(prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1,(prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0,fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx,(flat β).zero]
    · rw [(flat α).span9 (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e,ite_eq_left rfl]
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨(prod hx hx).1,(smMatCl _).1.spanA fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩
namespace IsDnsHj
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
  (T: ∀ l:Λ,SubRead D n η l) {σ:Type} [Fintype σ]
/-- 由boxSum构造gramEqDet -/
def gramEqDet (E:σ → MSS → ZMod (p^n)) (a:σ × Λ × Fin n → ℝ≥0):W.M.F :=
  boxSum Finset.univ fun α => spanUniv10 T (fun q => a (α,q)) (E α)
/-- 改写求gramEqDet的值 -/
theorem smUniqueGt (E:MSS → ZMod (p^n)) (a:Unit × Λ × Fin n → ℝ≥0) :
    gramEqDet T (fun _:Unit => E) a = spanUniv10 T (fun q => a ((),q)) E:= by
  rw [gramEqDet,Finset.univ_unique,span8]
variable [DecidableEq σ] [W.IsDense] (h:ParSpan p η Λ) {E:σ → MSS → ZMod (p^n)} (hE:LocU fun ω α => E α ω)
include h hE
/-- 验证spanUnivEqMat -/
theorem spanUnivEqMat: ∃ ℒ:Set W.M.F,SmulInfixl ℒ ∧ (∀ α a,spanUniv10 T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ,IsPolar x ∧ StabFix (fun ω α => E α ω) x) ∧
    ∀ a b,cPair (gramEqDet T E a) (gramEqDet T E b) = ∑ α,cPair (spanUniv10 T (fun q => a (α,q)) (E α))
      (spanUniv10 T (fun q => b (α,q)) (E α)):= by
  obtain ⟨valE2,ind⟩:= iffIndep.1 hE
  obtain ⟨ℒ,flat,sub,hN,prod⟩ :=
    mat183 ind (fun α => cone14 T (valE2 α) h) fun α x hx => matMat (valE2 α) h hx
  exact ⟨ℒ,flat,fun α a => sub α (addIcc T _ a),hN,fun a b =>
    prod _ _ (fun α => addIcc T _ _) fun α => addIcc T _ _⟩
/-- 改写求gramEqDet的值 -/
theorem add18 (a b:σ × Λ × Fin n → ℝ≥0):gramEqDet T E (a+b) = (APF.RMA.box (gramEqDet T E a) (gramEqDet T E b)):= by
  obtain ⟨ℒ,flat,mem, -⟩:= spanUnivEqMat T h hE
  rw [gramEqDet,gramEqDet,gramEqDet, ← flat.span5 (fun α _ => mem α _) fun α _ => mem α _]
  exact spanE fun α _ => add7 T ((iffIndep.1 hE).1 α) h _ _
/-- 把配对展开为求和 -/
theorem matEqMin5 (a b:σ × Λ × Fin n → ℝ≥0):cPair (gramEqDet T E a) (gramEqDet T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j',(a (α,l,j)*b (α,l,j'):ℝ)*(min (j:ℕ) j'+1)*winMass η:= by
  obtain ⟨ℒ, -, -, -, prod⟩:= spanUnivEqMat T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => matEqMin6 T ((iffIndep.1 hE).1 α) h _ _
/-- 逐点求gramEqDet的值 -/
theorem flatMemGt {τ:Type} [Fintype τ] (i:τ ↪ σ) {a:σ × Λ × Fin n → ℝ≥0}
    (ha: ∀ q,q.1 ∉ Set.range i → a q = 0):gramEqDet T E a = gramEqDet T (E ∘ i) fun q => a (i q.1,q.2):= by
  obtain ⟨ℒ,flat,mem, -⟩:= spanUnivEqMat T h hE
  exact flat.spanE19 i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α,q)) = 0 from funext fun q => ha (α,q) hα,combEqZero]
/-- 构造matGt的见证 -/
theorem matGt (a:σ × Λ × Fin n → ℝ≥0):IsPolar (gramEqDet T E a) ∧ StabFix (fun ω α => E α ω) (gramEqDet T E a) :=
  let ⟨_,flat,mem,hN,_⟩:= spanUnivEqMat T h hE
  hN _ (flat.spanMemL fun α _ => mem α _)
/-- 构造spanUniv2的见证 -/
theorem spanUniv2 {α γ:σ} (e:α ≠ γ) (a:σ × Λ × Fin n → ℝ≥0):gramEqDet T E a =
    (APF.RMA.box (APF.RMA.box (spanUniv10 T (fun q => a (α,q)) (E α)) (spanUniv10 T (fun q => a (γ,q)) (E γ))) (boxSum ((Finset.univ.erase α).erase γ) fun δ => spanUniv10 T (fun q => a (δ,q)) (E δ))) :=
  let ⟨_,flat,mem,_⟩:= spanUnivEqMat T h hE
  flat.span6 e fun δ => mem δ _
omit h [W.IsDense] in
/-- 构造LocU所需见证 -/
theorem coordGt2 {α γ:σ} (e:α ≠ γ):LocU (pairV (E α) (E γ)) :=
  hE.comp (cardEqSubtype ((Pi.evalAddMonoidHom (fun _ => ZMod (p^n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1+Pi.single γ y.2,by simp [e,e.symm]⟩)
omit h [W.IsDense] in
/-- 构造LocU所需见证 -/
theorem updateGt2 {α γ:σ} (e:α ≠ γ) (β:(ZMod (p^n))ˣ) (κ:ZMod (p^n)) :
    LocU fun ω δ => Function.update E α (fun ω => β*E α ω+κ*E γ ω) δ ω:= by
  let f:(σ → ZMod (p^n)) →+ σ → ZMod (p^n) :=
    { toFun:= fun x => Function.update x α (β*x α+κ*x γ)
      map_zero':= by simp
      map_add':= fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self,Pi.add_apply]; ring
        · simp [hδ] }
  have surj:Function.Surjective f:= fun y =>
    ⟨Function.update y α (β⁻¹*(y α-κ*y γ)),by simp [f,e.symm]⟩
  convert hE.comp (cardEqSubtype f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f,hδ]
/-- 化简求gramEqDet的值 -/
theorem updateE (a:σ × Λ × Fin n → ℝ≥0) {α γ:σ} (β:(ZMod (p^n))ˣ) (χ:ZMod (p^n)) (i:Fin 2)
    (e:α ≠ γ) (ha: ∀ l m,computableGtTail (fun q => a (α,q)) l (m+i) ≤ computableGtTail (fun q => a (γ,q)) l m) :
    gramEqDet T (Function.update E α fun ω => β*E α ω+(p:ZMod (p^n))^(i:ℕ)*χ*E γ ω) a = gramEqDet T E a:= by
  have two:= coordGt2 hE e
  rw [spanUniv2 T h (updateGt2 hE e β _) e,spanUniv2 T h hE e,Function.update_self,Function.update_of_ne e.symm,
    smZMod70 T h i χ ha _ _ (by simpa using updateGt two β 0),mul97 T _ β (indepIff.1 two).1]
  refine congrArg _ (spanE fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
/-- 把幂化为和 -/
theorem dist52 {Δ:Type} {Z:MSS → Δ} (ind:Indep (fun ω α => E α ω) Z) (a b:σ × Λ × Fin n → ℝ≥0)
    {y y':W.M.F} (hy:StabFix Z y) (hy':StabFix Z y') :
    dist (APF.RMA.box (gramEqDet T E a) y) (APF.RMA.box (gramEqDet T E b) y')^2 = dist (gramEqDet T E a) (gramEqDet T E b)^2+dist y y'^2 :=
  (dist2 ind (matGt T h hE a).1 (matGt T h hE b).1 (add18 T h hE a b ▸ (matGt T h hE _).1)
    (matGt T h hE a).2 (matGt T h hE b).2 hy hy').1
/-- 选取Ξ满足IsBddWt -/
private theorem spanGe (hp:3 ≤ p) (a:σ × Λ × Fin n → ℝ≥0): ∃ (Ξ:W.M.F) (γ:σ → ℕ → ℝ → ℝ≥0),
    (∀ α i,IsBddWt p (γ α i)) ∧ IsAsymptotic Ξ (gramEqDet T E a) (boxSum Finset.univ fun α => digitFil D n (γ α) (E α)):= by
  have valE2:= (iffIndep.1 hE).1
  cases n with
  | zero =>
    refine ⟨0,0,fun _ _ => constMes,iffHy.2 (spanE fun α _ => ?_)⟩
    rw [spanUniv10,digitFil,Finset.univ_eq_empty,spanEqZero,Finset.range_zero,spanEqZero]
  | succ m =>
    have one: ∀ α,degNeEval ((1:Matrix σ σ (ZMod (p^(m+1)))) α) E = E α:= fun α => funext fun ω => by
      simp [degNeEval,Matrix.one_apply]
    have zEqOne2: ∀ α i,smZMod14 i ((1:Matrix σ σ (ZMod (p^(m+1)))) α) E = digitAt p i ∘ E α:= fun α i => by
      have:Fact (1 < p^(m+1)):= ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀:digitAt p 0 (0:ZMod (p^(m+1))) = 0:= by simp [digitAt]
      have d₁:digitAt p 0 (1:ZMod (p^(m+1))) = 1:= by simp [digitAt,ZMod.val_one]
      funext ω
      simp [smZMod14,degNeEval,Matrix.one_apply,apply_ite (digitAt p 0),d₀,d₁]
    have coneMemNe: ∀ α i,IsBddWt p (∑ q:Λ × Fin (m+1),if i ≤ (q.2:ℕ) then a (α,q) • winInd η q.1 else 0) :=
      fun α i => sumMem2 fun q _ => by
        split_ifs
        exacts [(indicatorBase2 _ _).smul _,constMes]
    have:= chartA hE 1 isUnit_one _ coneMemNe (fun α => spanUniv10 T (fun q => a (α,q)) (E α))
      (fun α => by rw [one]; exact (eqvSpan T h _).eqv.evalEqU (valE2 α))
      (fun α => by rw [one]; exact matGtBase2 T (valE2 α) h _) hp
    simp only [zEqOne2] at this
    exact ⟨_,_,coneMemNe,this⟩
/-- 改写验证IntgFac -/
theorem intgLeFac (hp:3 ≤ p) (a:σ × Λ × Fin n → ℝ≥0):IntgFac (gramEqDet T E a):= by
  obtain ⟨Ξ,γ,hγ,opTgt⟩:= spanGe T h hE hp a
  have digits:= zModGt hE
  obtain ⟨𝒦,flat,mem, -⟩:= D.flat (E:= fun q:σ × Fin n => digitAt p q.2 ∘ E q.1) digits
  have sub:= D.spanGtIndicator hp (E:= fun q:σ × Fin n => digitAt p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.span15 fun q => mem _ q (hγ _ _)] at sub
  rw [spanE (u:= fun α => digitFil D n (γ α) (E α)) fun α _ =>
    flat.span38 fun i hi => mem _ (α,⟨i,hi⟩) (hγ α i)] at opTgt
  rwa [IntgFac,opTgt.castGtNeSec.1,opTgt.castGtNeSec.2.1]
end IsDnsHj
end APF.ResGeo
end
end

/- P.M58306 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SASupp3
open ResGeo hiding mat3
open Ultralimits.BddDeg
variable {p:ℕ} {U:Set ℝ} {η l μ:ℝ} {g:ℝ → ℝ≥0}
/-- 验证测度有限 -/
instance instIsFinMeasMeas:IsFiniteMeasure (logMes p):= by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b:= ∫⁻ _ in Set.Ico (1:ℝ) p,1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
/-- 补集为零 -/
theorem mesEqZero:logMes p (Set.Ico 1 (p:ℝ))ᶜ = 0:= DisjointLeftFact.mesEqZero
/-- 素幂滤过中有μ∉s -/
theorem sNotMem {s:Set ℝ} (hs:s.Countable): ∀ᵐ μ ∂logMes p,μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)
/-- 推出lo η l<hiEnd η l -/
theorem iooIffLt (hη:0 < η) (hl:0 < l):lo η l < hiEnd η l:= by
  rw [lo,hiEnd]
  nlinarith
/-- 验证iooIffLe -/
theorem iooIffLe (hη:0 < η) (hl:0 < l) (h:window η l ⊆ Set.Ioo 2 (p/2:ℝ)) :
    2 ≤ lo η l ∧ hiEnd η l ≤ p/2:= (Set.Ioo_subset_Ioo_iff (iooIffLt hη hl)).1 h
/-- 改写得WinOK p η l -/
theorem exCongr2 (hp:7 ≤ p) (hη:0 < η) (existsCongr:η < 1/4) (hl:0 < l) (h:2 ≤ lo η l ∧ hiEnd η l ≤ p/2) :
    WinOK p η l:= by
  rw [lo,hiEnd] at h
  exact ⟨hp,hη,existsCongr,by nlinarith [h.1],by nlinarith [h.2]⟩
/-- 把和式化为c l -/
theorem sum52 {Λ:Finset ℝ} (hd: ∀ l ∈ Λ, ∀ l' ∈ Λ,l < l' → hiEnd η l ≤ lo η l') (c:ℝ → ℝ≥0)
    (hl:l ∈ Λ) (hμ:μ ∈ window η l):(∑ l ∈ Λ,c l • winInd η l) μ = c l:= by
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [winInd,Set.indicator_of_notMem fun hμ' => e (IsDnsHj.lId2 hd hl' hl hμ' hμ)]]
  simp [winInd,hμ]
/-- 化简证winInd为零 -/
theorem sumEqZero {Λ:Finset ℝ} (c:ℝ → ℝ≥0) (hμ: ∀ l ∈ Λ,μ ∉ window η l) :
    (∑ l ∈ Λ,c l • winInd η l) μ = 0:= by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [winInd,hμ l hl]
/-- 用上取整定义ackBd -/
def ackBd (p:ℕ) (η:ℝ):ℕ:= ⌈p/(mat3 η-1)⌉₊
open Classical in
/-- 构造有限集framePre -/
def framePre (p:ℕ) (U:Set ℝ) (η:ℝ):Finset ℝ :=
  ((Finset.range (ackBd p η)).image (valLtOne4 1 η 2)).filter fun l => window η l ⊆ U
/-- 用有限和定义polyE2 -/
def polyE2 (p:ℕ) (U:Set ℝ) (η:ℝ) (g:ℝ → ℝ≥0):ℝ → ℝ≥0:= ∑ l ∈ framePre p U η,g (lo η l) • winInd η l
/-- 推出window η l⊆U -/
theorem uInc (hl:l ∈ framePre p U η):window η l ⊆ U:= by
  classical exact (Finset.mem_filter.1 hl).2
/-- 使valLtOne4与l相等 -/
theorem evalEqMvP (hl:l ∈ framePre p U η): ∃ k,valLtOne4 1 η 2 k = l:= by
  classical
  obtain ⟨k, -, e⟩:= Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k,e⟩
/-- polyE2 p U η g μ为零 -/
theorem polyIdEqZero2 (hμ:μ ∉ U):polyE2 p U η g μ = 0 :=
  sumEqZero _ fun _ hl h => hμ (uInc hl h)
section StepLog
variable (hη:0 < η) (existsCongr:η < 1/4)
include hη existsCongr
/-- 线性组合得0<l -/
theorem lPos2 (hl:l ∈ framePre p U η):0 < l:= by
  obtain ⟨k,rfl⟩:= evalEqMvP hl
  have:= one_pos.trans (oneLtMat hη existsCongr).1
  exact div_pos (by positivity) (by linarith)
/-- 用lo η l'控制hiEnd -/
theorem framePre_3: ∀ l ∈ framePre p U η, ∀ l' ∈ framePre p U η,l < l' → hiEnd η l ≤ lo η l':= by
  intro l hl l' hl' h
  obtain ⟨k,rfl⟩:= evalEqMvP hl
  obtain ⟨k',rfl⟩:= evalEqMvP hl'
  rw [matId2L,matIdL existsCongr]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (oneLtMat hη existsCongr).1.le
    ((strictMonoA (by norm_num) hη existsCongr two_pos).lt_iff_lt.1 h)) (by norm_num)
/-- 构造framePre4的见证 -/
theorem framePre4 (hp:7 ≤ p) (hU:U ⊆ Set.Ioo 2 (p/2:ℝ)):IsDnsHj.ParSpan p η (framePre p U η) :=
  ⟨fun _ hl => exCongr2 hp hη existsCongr (lPos2 hη existsCongr hl)
    (iooIffLe hη (lPos2 hη existsCongr hl) ((uInc hl).trans hU)),framePre_3 hη existsCongr⟩
/-- 用幂控制p -/
theorem matIdBd3:(p:ℝ) ≤ mat3 η^ackBd p η:= by
  have r:= (oneLtMat hη existsCongr).1
  have many:p/(mat3 η-1) ≤ ackBd p η:= Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a:= mat3 η) (by linarith) (ackBd p η)]
/-- 选取x控制dist x μ -/
theorem dist80 (hμ:μ ∈ Set.Ioo 2 (p/2:ℝ)) (off: ∀ k:ℕ,μ ≠ 2*mat3 η^k)
    (ball:Metric.closedBall μ (η*μ) ⊆ U): ∃ x,dist x μ ≤ η*μ ∧ polyE2 p U η g μ = g x:= by
  classical
  obtain ⟨r₁,r₂, -⟩:= oneLtMat hη existsCongr
  obtain ⟨k,low,high⟩:= exists_nat_pow_near (x:= μ/2) (by linarith [hμ.1]) r₁
  have pos:0 < mat3 η^k:= by positivity
  have hToNNRealEqCoeToNNReal_2:lo η (valLtOne4 1 η 2 k) = 2*mat3 η^k:= by rw [matIdL existsCongr,one_mul]
  have hToNNRealEqCoeToNNReal:hiEnd η (valLtOne4 1 η 2 k) = 2*mat3 η^(k+1):= by rw [matId2L,one_mul]
  have mem:μ ∈ window η (valLtOne4 1 η 2 k):= by
    rw [window,hToNNRealEqCoeToNNReal_2,hToNNRealEqCoeToNNReal]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm,by linarith⟩
  have short:2*mat3 η^(k+1)-2*mat3 η^k ≤ η*μ:= by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le,mul_le_mul_of_nonneg_left low hη.le]
  have lt:k < ackBd p η:= by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (matIdBd3 hη existsCongr))
    linarith [hμ.1,hμ.2]
  have sub:window η (valLtOne4 1 η 2 k) ⊆ U:= fun x hx => ball (by
    rw [window,hToNNRealEqCoeToNNReal_2,hToNNRealEqCoeToNNReal] at hx
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> linarith [hx.1,hx.2])
  refine ⟨_, ?_,sum52 (framePre_3 hη existsCongr) _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt),sub⟩) mem⟩
  rw [hToNNRealEqCoeToNNReal_2,Real.dist_eq,abs_le]
  constructor <;> nlinarith [hμ.1]
/-- 用C控制polyE2 -/
theorem coeffLeCard (hU:U ⊆ Set.Ioo 2 (p/2:ℝ)) {C:ℝ≥0} (hC: ∀ x ∈ Set.Ico (1:ℝ) p,g x ≤ C) (μ:ℝ) :
    polyE2 p U η g μ ≤ C:= by
  by_cases hμ: ∃ l ∈ framePre p U η,μ ∈ window η l
  · obtain ⟨l,hl,hμ⟩:= hμ
    obtain ⟨low,high⟩:= iooIffLe hη (lPos2 hη existsCongr hl) ((uInc hl).trans hU)
    refine (sum52 (framePre_3 hη existsCongr) _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1,hμ.2]
  · exact (sumEqZero _ fun l hl h => hμ ⟨l,hl,h⟩).trans_le zero_le
end StepLog
/-- 取cellA为1/(n+1)/5 -/
def cellA (n:ℕ):ℝ:= 1/(n+1)/5
/-- 展开得0<cellA n -/
theorem valPos69 (n:ℕ):0 < cellA n:= by unfold cellA; positivity
/-- 化简得cellA n<1/4 -/
theorem divLeOneLeTendstoLt (n:ℕ):cellA n < 1/4:= by
  have:1/(n+1:ℝ) ≤ 1:= div_le_one_of_le₀ (by simp) (by positivity)
  rw [cellA]
  linarith
/-- 改写证极限为零 -/
theorem tendstoTop9:Tendsto cellA atTop (𝓝 0):= by
  have:= (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:= ℝ)).div_const 5
  rwa [zero_div] at this
/-- 分类核对polyE2条件 -/
theorem tendstoGtLog2 (hU:IsOpen U) (hU':U ⊆ Set.Ioo 2 (p/2:ℝ)) (hg:Continuous g)
    (off: ∀ n k:ℕ,μ ≠ 2*mat3 (cellA n)^k) :
    Tendsto (fun n => polyE2 p U (cellA n) g μ) atTop (𝓝 (U.indicator g μ)):= by
  by_cases hμ:μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r,hr,sub⟩:= Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small:Tendsto (fun n => cellA n*μ) atTop (𝓝 0):= by simpa using tendstoTop9.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x,hx,e⟩:= dist80 (g:= g) (valPos69 n) (divLeOneLeTendstoLt n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage,e]
    exact (sub (hx.trans hn)).2
  · simp only [polyIdEqZero2 hμ,Set.indicator_of_notMem hμ,tendsto_const_nhds]
variable [Fact p.Prime]
omit [Fact (Nat.Prime p)] in
/-- 验证poly40 -/
theorem poly40:IsBddWt p (polyE2 p U η g):= IsDnsHj.sumMem2 fun l _ => (indicatorBase2 η l).smul _
omit [Fact (Nat.Prime p)] in
/-- 证明积分的收敛性 -/
theorem tendstoGtLam8 (hU:IsOpen U) (hU':U ⊆ Set.Ioo 2 (p/2:ℝ)) (hg:Continuous g)
    (hg':IsBddWt p g) :
    Tendsto (fun n => ∫ μ,((U.indicator g μ:ℝ≥0)-polyE2 p U (cellA n) g μ:ℝ)^2 ∂logMes p) atTop (𝓝 0):= by
  obtain ⟨C,hC⟩:= hg'.2
  have hC': ∀ x ∈ Set.Ico (1:ℝ) p,g x ≤ C:= fun x hx => hC ⟨x,hx,rfl⟩
  have lim:= tendsto_integral_of_dominated_convergence (μ:= logMes p) (f:= fun _ => (0:ℝ))
    (F:= fun n μ => ((U.indicator g μ:ℝ≥0)-polyE2 p U (cellA n) g μ:ℝ)^2) (fun _ => (C:ℝ)^2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      poly40.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (mesEqZero (p:= p))] with μ hμ
    have h₁:((U.indicator g μ:ℝ≥0):ℝ) ≤ C:= (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂:(polyE2 p U (cellA n) g μ:ℝ) ≤ C:= coeffLeCard (valPos69 n) (divLeOneLeTendstoLt n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg,(polyE2 p U (cellA n) g μ).coe_nonneg]
  · filter_upwards [sNotMem (p:= p)
      (Set.countable_range fun q:ℕ × ℕ => 2*mat3 (cellA q.1)^q.2)] with μ hμ
    have:= NNReal.tendsto_coe.2 (tendstoGtLog2 hU hU' hg fun n k e => hμ ⟨(n,k),e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ:ℝ≥0):ℝ)).pow 2
omit [Fact (Nat.Prime p)] in
/-- 选取η控制η -/
theorem cellIff (hp:7 ≤ p) (hU:IsOpen U) (hU':U ⊆ Set.Ioo 2 (p/2:ℝ)) (hg:Continuous g)
    (hg':IsBddWt p g) {ε:ℝ} (hε:0 < ε) :
    ∃ (η:ℝ) (Λ:Finset ℝ),η < ε ∧ IsDnsHj.ParSpan p η Λ ∧ (∀ l ∈ Λ,window η l ⊆ U) ∧
      ∫ μ,((U.indicator g μ:ℝ≥0)-(∑ l ∈ Λ,g (lo η l) • winInd η l) μ:ℝ)^2 ∂logMes p < ε:= by
  obtain ⟨n,valBd2,close⟩:= ((tendstoTop9.eventually_lt_const hε).and
    ((tendstoGtLam8 hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨cellA n,framePre p U (cellA n),valBd2,framePre4 (valPos69 n) (divLeOneLeTendstoLt n) hp hU',
    fun _ => uInc,close⟩
end APF.PPM.SASupp3
end
end

/- P.M91256 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open ResGeo SASupp3
/-- 取值为Set.Ioo 2 (p/2) -/
def windowRange (p:ℕ):Set ℝ:= Set.Ioo 2 (p/2)
/-- 定义WinWt -/
def WinWt (p:ℕ) [Fact p.Prime] (γ:ℝ → ℝ≥0):Prop:= IsBddWt p γ ∧ ∀ μ ∉ windowRange p,γ μ = 0
/-- 由U.indicator构造gam -/
def gam (U:Set ℝ):ℝ → ℝ≥0:= U.indicator Real.toNNReal
/-- 定义indicatorPr -/
def indicatorPr (p:ℕ):ℝ → ℝ≥0:= (windowRange p).indicator 1
/-- 用积分定义wtInner -/
def wtInner (p:ℕ) [Fact p.Prime] (γ γ':ℝ → ℝ≥0):ℝ:= ∫ μ,(γ μ*γ' μ:ℝ) ∂logMes p
/-- 用积分定义wtMass -/
def wtMass (p:ℕ) [Fact p.Prime] (γ:ℝ → ℝ≥0):ℝ:= ∫ μ,(γ μ:ℝ) ∂logMes p
/-- 用积分定义hasGtSum -/
def hasGtSum (p:ℕ) [Fact p.Prime] (γ γ':ℝ → ℝ≥0):ℝ:= ∫ μ,((γ μ:ℝ)-γ' μ)^2 ∂logMes p
variable {p:ℕ} [Fact p.Prime] {γ γ':ℝ → ℝ≥0} {U:Set ℝ} {η l:ℝ}
/-- 按定义得WinWt p 0 -/
theorem WinWt.aevalIff:WinWt p 0:= ⟨IsDnsHj.constMes,fun _ _ => rfl⟩
/-- 推出WinWt p (γ+γ') -/
theorem WinWt.add (h:WinWt p γ) (h':WinWt p γ'):WinWt p (γ+γ') :=
  ⟨h.1.add h'.1,fun μ hμ => by rw [Pi.add_apply,h.2 μ hμ,h'.2 μ hμ,add_zero]⟩
/-- 推出WinWt p (c•γ) -/
theorem WinWt.smul (h:WinWt p γ) (c:ℝ≥0):WinWt p (c • γ) :=
  ⟨h.1.smul c,fun μ hμ => by rw [Pi.smul_apply,h.2 μ hμ,smul_zero]⟩
/-- 推出WinWt p (γ-γ') -/
theorem WinWt.midFldGt (h:WinWt p γ) (h':Measurable γ'):WinWt p (γ-γ') :=
  ⟨h.1.midFldGt h',fun μ hμ => by rw [Pi.sub_apply,h.2 μ hμ,zero_tsub]⟩
/-- 求和保持WinWt -/
theorem WinWt.mprA {ι:Type} {s:Finset ι} {f:ι → ℝ → ℝ≥0} (h: ∀ i ∈ s,WinWt p (f i)):WinWt p (∑ i ∈ s,f i) :=
  Finset.sum_induction f _ (fun _ _ => WinWt.add) WinWt.aevalIff h
/-- 构造WinWt所需见证 -/
private theorem filterIndicator2 (h:IsBddWt p γ) (hU:MeasurableSet U) (hU':U ⊆ windowRange p):WinWt p (U.indicator γ) :=
  ⟨h.indicatorA hU,fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
/-- 验证filterPr -/
theorem filterPr:WinWt p (indicatorPr p):= filterIndicator2 IsDnsHj.constBase measurableSet_Ioo le_rfl
/-- 验证filterBase -/
theorem filterBase (h:window η l ⊆ windowRange p):WinWt p (winInd η l):= filterIndicator2 IsDnsHj.constBase measurableSet_Ioo h
/-- 推出WinWt p (gam U) -/
theorem filterGam (hU:MeasurableSet U) (h:U ⊆ windowRange p):WinWt p (gam U):= filterIndicator2 IsBddWt.idA hU h
/-- 将hasGtSum化为和 -/
theorem mesPr3 (h:IsBddWt p γ) (h':IsBddWt p γ'):hasGtSum p γ γ' = wtInner p γ γ+wtInner p γ' γ'-2*wtInner p γ γ' :=
  h.sSupE mesEqZero h'
/-- 将wtInner化为和 -/
theorem mesPrE (h:IsBddWt p γ) (h':IsBddWt p γ') {δ:ℝ → ℝ≥0} (hδ:IsBddWt p δ) :
    wtInner p δ (γ+γ') = wtInner p δ γ+wtInner p δ γ':= by
  refine .trans ?_ (integral_add ((hδ.mul h).intgA mesEqZero) ((hδ.mul h').intgA mesEqZero))
  simp only [wtInner,Pi.add_apply,NNReal.coe_add,mul_add]
omit [Fact p.Prime] in
/-- 素幂滤过中γ'可积 -/
private theorem intgGtMes7 (h:IsBddWt p γ) (h':IsBddWt p γ') :
    Integrable (fun μ => ((γ μ:ℝ)-γ' μ)^2) (logMes p) :=
  ((h.memLp2 mesEqZero).sub (h'.memLp2 mesEqZero)).integrable_sq
/-- 用和控制hasGtSum -/
private theorem addBd187 (h:IsBddWt p γ) (h':IsBddWt p γ') {δ:ℝ → ℝ≥0} (hδ:IsBddWt p δ) :
    hasGtSum p γ γ' ≤ 2*hasGtSum p γ δ+2*hasGtSum p δ γ':= by
  have i₁:= (intgGtMes7 h hδ).const_mul 2
  have i₂:= (intgGtMes7 hδ h').const_mul 2
  rw [hasGtSum,hasGtSum,hasGtSum, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (intgGtMes7 h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ:ℝ)-2*δ μ+γ' μ)]
omit [Fact p.Prime] in
/-- 选取η满足lo -/
theorem exPosSimp (hp:7 ≤ p) {a b:ℝ} (ha:2 ≤ a) (hab:a < b) (hb:b ≤ p/2) (short:5*b < 6*a) :
    ∃ η l,ResGeo.WinOK p η l ∧ lo η l = a ∧ hiEnd η l = b:= by
  have pos:0 < 2*a+b:= by linarith
  have hToNNRealEqCoeToNNReal_2:lo (4*(b-a)/(2*a+b)) ((2*a+b)/3) = a:= by
    rw [lo]
    field_simp
    ring
  have hToNNRealEqCoeToNNReal:hiEnd (4*(b-a)/(2*a+b)) ((2*a+b)/3) = b:= by
    rw [hiEnd]
    field_simp
    ring
  refine ⟨_,_,exCongr2 hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨hToNNRealEqCoeToNNReal_2.symm ▸ ha,hToNNRealEqCoeToNNReal.symm ▸ hb⟩,hToNNRealEqCoeToNNReal_2,hToNNRealEqCoeToNNReal⟩
  rw [div_lt_iff₀ pos]
  linarith
/-- 为contGe2选取g -/
private theorem contGe2 (h:WinWt p γ) {ε:ℝ} (hε:0 < ε) :
    ∃ g:ℝ → ℝ≥0,Continuous g ∧ IsBddWt p g ∧ hasGtSum p γ ((windowRange p).indicator g) ≤ ε:= by
  have two:ENNReal.ofReal 2 = 2:= by simp
  obtain ⟨f,close,mem⟩:= MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.memLp2 (mesEqZero (p:= p))) hε
  have cont:Continuous fun μ => (f μ).toNNReal:= continuous_real_toNNReal.comp f.continuous
  have coneMemNe:IsBddWt p fun μ => (f μ).toNNReal:= ⟨cont.measurable, ‖f‖.toNNReal,by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_,cont,coneMemNe,le_trans ?_ close⟩
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  refine integral_mono (intgGtMes7 h.1 (coneMemNe.indicatorA measurableSet_Ioo))
    ((h.1.memLp2 mesEqZero).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ:μ ∈ windowRange p
  · simp only [Set.indicator_of_mem hμ,Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ,h.2 μ hμ,sub_self]
    simpa using sq_nonneg (f μ)
/-- 选k使和式不超ε -/
theorem indicatorBaseGe (hp:7 ≤ p) (h:WinWt p γ) {ε:ℝ} (hε:0 < ε) :
    ∃ (k:ℕ) (η l:Fin k → ℝ) (c:Fin k → ℝ≥0),(∀ i,ResGeo.WinOK p (η i) (l i) ∧ window (η i) (l i) ⊆ windowRange p) ∧
      hasGtSum p γ (∑ i,c i • winInd (η i) (l i)) < ε:= by
  obtain ⟨g,cont,coneMemNe,close⟩:= contGe2 h (ε:= ε/4) (by linarith)
  obtain ⟨η,Λ, -, sm132,sub,close'⟩ :=
    cellIff (U:= windowRange p) hp isOpen_Ioo le_rfl cont coneMemNe (ε:= ε/4) (by linarith)
  refine ⟨Λ.card,fun _ => η,fun i => Λ.equivFin.symm i,fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨sm132.par _ (Λ.equivFin.symm i).2,sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l:Λ => g (lo η l) • winInd η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • winInd η l]
  have:= addBd187 h.1 (IsDnsHj.sumMem2 (s:= Λ) fun l _ => (indicatorBase2 η l).smul (g (lo η l)))
    (coneMemNe.indicatorA (I:= windowRange p) measurableSet_Ioo)
  change hasGtSum p _ _ < _ at close'
  linarith
/-- 选取η控制η -/
theorem gamStrictBd (hp:7 ≤ p) (hU:IsOpen U) (h:U ⊆ windowRange p) {ε:ℝ} (hε:0 < ε) :
    ∃ (η:ℝ) (Λ:Finset ℝ),η < ε ∧ IsDnsHj.ParSpan p η Λ ∧ (∀ l ∈ Λ,window η l ⊆ U) ∧
      hasGtSum p (gam U) (∑ l ∈ Λ,(lo η l).toNNReal • winInd η l) < ε :=
  cellIff hp hU h continuous_real_toNNReal IsBddWt.idA hε
omit [Fact p.Prime] in
/-- 将f展开为有限和 -/
private theorem indicatorBase3 {Λ:Finset ℝ} (h:IsDnsHj.ParSpan p η Λ) {f:ℝ → ℝ} {F:ℝ → ℝ → ℝ}
    (on: ∀ l ∈ Λ, ∀ μ ∈ window η l,f μ = F l μ) (off: ∀ μ,(∀ l ∈ Λ,μ ∉ window η l) → f μ = 0) (μ:ℝ) :
    f μ = ∑ l ∈ Λ,F l μ*winInd η l μ:= by
  by_cases hμ: ∃ l ∈ Λ,μ ∈ window η l
  · obtain ⟨l,hl,hμ⟩:= hμ
    rw [on l hl μ hμ,Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [winInd,Set.indicator_of_notMem fun hμ' => e (IsDnsHj.lId2 h.disjointSpan hl' hl hμ' hμ)]]
    simp [winInd,hμ]
  · rw [off μ fun l hl h => hμ ⟨l,hl,h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [winInd,Set.indicator_of_notMem fun h => hμ ⟨l,hl,h⟩]).symm
omit [Fact p.Prime] in
/-- 将gam值化为μ -/
private theorem gam18 {Λ:Finset ℝ} (h:IsDnsHj.ParSpan p η Λ) (hl:l ∈ Λ) {μ:ℝ} (hμ:μ ∈ window η l) :
    (gam (⋃ l ∈ Λ,window η l) μ:ℝ) = μ:= by
  rw [gam,Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l,hl,hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).icoInc hμ).1)]
/-- 化简证gam为零 -/
private theorem gamEqZero2 {Λ:Finset ℝ} {μ:ℝ} (hμ: ∀ l ∈ Λ,μ ∉ window η l) :
    gam (⋃ l ∈ Λ,window η l) μ = 0:= Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
/-- 逐点证winInd可积 -/
private theorem intgGtBase (n:ℕ):Integrable (fun μ => μ^n*(winInd η l μ:ℝ)) (logMes p):= by
  have:(fun μ => μ^n*(winInd η l μ:ℝ)) = (window η l).indicator fun μ => μ^n:= by
    funext μ
    by_cases hμ:μ ∈ window η l <;> simp [winInd,hμ]
  rw [this,window,integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
/-- 验证积满足wtInner -/
theorem mesPr4 {Λ:Finset ℝ} (h:IsDnsHj.ParSpan p η Λ) {lam:ℝ} (hl: ∀ l ∈ Λ,hiEnd η l ≤ lam) :
    wtInner p (gam (⋃ l ∈ Λ,window η l)) (gam (⋃ l ∈ Λ,window η l)) = ∑ l ∈ Λ,(hiEnd η l^2-lo η l^2)/2 ∧
    wtMass p (gam (⋃ l ∈ Λ,window η l)) = ∑ l ∈ Λ,(hiEnd η l-lo η l) ∧
    hasGtSum p (gam (⋃ l ∈ Λ,window η l)) (∑ l ∈ Λ,(lo η l).toNNReal • winInd η l) ≤ (η*lam)^2*(Λ.card*winMass η):= by
  refine ⟨?_, ?_, ?_⟩
  · have parts:= indicatorBase3 h (f:= fun μ => gam (⋃ l ∈ Λ,window η l) μ*gam (⋃ l ∈ Λ,window η l) μ)
      (F:= fun _ μ => μ^2) (fun l hl μ hμ => by rw [gam18 h hl hμ,sq]) fun μ hμ => by
        simp [gamEqZero2 hμ]
    rw [wtInner,funext parts,integral_finsetSum _ fun l _ => intgGtBase 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).indicatorBase.2.2
  · have parts:= indicatorBase3 h (f:= fun μ => gam (⋃ l ∈ Λ,window η l) μ) (F:= fun _ μ => μ)
      (fun l hl μ hμ => gam18 h hl hμ) fun μ hμ => by simp [gamEqZero2 hμ]
    rw [wtMass,funext parts,integral_finsetSum _ fun l _ => by simpa using intgGtBase 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).indicatorBase.2.1
  · have int: ∀ l ∈ Λ,Integrable (fun μ => (η*lam)^2*(winInd η l μ:ℝ)) (logMes p):= fun l _ =>
      ((indicatorBase2 η l).intgA mesEqZero).const_mul _
    have total: ∫ μ, ∑ l ∈ Λ,(η*lam)^2*(winInd η l μ:ℝ) ∂logMes p = (η*lam)^2*(Λ.card*winMass η):= by
      rw [integral_finsetSum _ int,Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul,(h.par l hl).indicatorBase.1],Finset.sum_const,nsmul_eq_mul,mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts:= indicatorBase3 h (F:= fun l μ => (μ-(lo η l).toNNReal)^2)
      (f:= fun μ => (gam (⋃ l ∈ Λ,window η l) μ-(∑ l ∈ Λ,(lo η l).toNNReal • winInd η l) μ)^2)
      (fun l hl μ hμ => by rw [gam18 h hl hμ,sum52 h.disjointSpan (fun l => (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [gamEqZero2 hμ,sumEqZero (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ:μ ∈ window η l
    · obtain ⟨-, hValuePos_3,hLtA,l2A, -⟩:= h.par l mem
      have top:= hl l mem
      obtain ⟨low,high⟩:= hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [hiEnd] at top high
        rw [lo] at low ⊢
        have:η*l ≤ η*lam:= mul_le_mul_of_nonneg_left (by nlinarith) hValuePos_3.le
        nlinarith
    · simp [winInd,hμ]
end APF.PPM
end
end

/- P.M65020 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.EqvHjTh
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {n j j':ℕ} {η l η' l' η'' l'':ℝ}
/-- 定义low3 -/
def low3 (γ:ℝ → ℝ≥0) (j:ℕ):ℕ → ℝ → ℝ≥0:= fun i => if i < j then γ else 0
/-- 由digitFil构造low -/
def low (D:DigMod W) (n:ℕ) (γ:ℝ → ℝ≥0) (j:ℕ):PPF W n:= digitFil D n (low3 γ j)
omit [Fact (Nat.Prime p)] in
/-- 验证low3满足IsBddWt -/
theorem lowA4 {γ:ℝ → ℝ≥0} (h:IsBddWt p γ) (j i:ℕ):IsBddWt p (low3 γ j i):= by
  unfold low3
  split_ifs
  exacts [h,IsDnsHj.constMes]
variable {D:DigMod W} [W.IsDense] {E:MSS → ZMod (p^n)}
/-- 将cPair化为积 -/
theorem matEqMin2 (hp:7 ≤ p) (hE:LocU E) {γ γ':ℝ → ℝ≥0} (h:IsBddWt p γ) (h':IsBddWt p γ') (hj:j ≤ n) :
    cPair (low D n γ j E) (low D n γ' j' E) = (min j j':ℕ)*wtInner p γ γ':= by
  rw [low,low,(spanRange (lowA4 h j) (lowA4 h' j') 1 hE).2.2,D.mes2 (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g:= fun _ => wtInner p γ γ') fun i hi => ?_,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · obtain ⟨h₁,h₂⟩:= lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [low3,h₁,h₂,ite_true,wtInner]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [low3,h₁.not_gt]
/-- 为lamEqRk选取hyA2 -/
theorem lamEqRk (D:DigMod W) (hE:LocU E) :
    ∃ hyA2,L2F.IsOpp (truncSum W n E) hyA2 ∧ ∀ y ∈ IsDnsHj.spanRange7 D E,L2F.stepCan (truncSum W n E) hyA2 y:= by
  obtain ⟨E', -, ind⟩:= isRatLeSqrt Unit hE.1
  obtain ⟨B,hB, -⟩:= hE.rangeE ind.symm
  obtain ⟨topA, -, -, comapBdL, -⟩:= matRange (D:= D) hE hB
  refine ⟨_,topA, ?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  exact comapBdL γ hγ
omit [W.IsDense] in
/-- low属于spanRange7 -/
theorem lowMem {γ:ℝ → ℝ≥0} (h:IsBddWt p γ) (j:ℕ):low D n γ j E ∈ IsDnsHj.spanRange7 D E :=
  ⟨_,lowA4 h j,rfl⟩
section One
variable (h:ResGeo.WinOK p η l) (L:GoodTower D η l)
include h
/-- 验证matLow2 -/
theorem matLow2 (hj:j ≤ n) (hE:LocU E):IsAsymptotic (truncSum W n E) ((L.G j).up n E) (low D n (winInd η l) j E) :=
  ((L.good j).matGtBase h hj).2.2.2.2.2 E hE
/-- 把幂化为积 -/
theorem powEqMul10 (hj:j ≤ n) (hE:LocU E):radius ((L.G j).up n E)^2 = j*winMass η :=
  (L.good j).powEqRk h (PrP3.poly4 hj hE)
/-- cPair非负 -/
theorem matNonneg4 (hj:j ≤ n) (hE:LocU E) {u:W.M.F} (hu:StabFix E u):0 ≤ cPair ((L.G j).up n E) u :=
  matNonneg ((L.good j).matGtBase h hj).1 ((L.good j).matGtBase h hj).2.1 hE (hu.impMono hE.1)
/-- 用cPair控制乘j的积 -/
theorem mulLeMat8 (hj:j ≤ n) (hE:LocU E) {y:PPF W n} (hy:Eqv y) (le:Le ((L.G j).up n) y) :
    j*winMass η ≤ cPair ((L.G j).up n E) (y E):= by
  obtain ⟨eqvRefl, -, rBd10, -⟩:= (L.good j).matGtBase h hj
  have:= powLeMat (ϱ:= 1) eqvRefl (by simpa only [one_smul] using rBd10) hE.1 (f:= id) hE (hy.evalEqU hE)
    (iffIndepIff.1 (valIffComap.1 le) E hE)
  rwa [zero_mul,sub_zero,Function.id_comp,powEqMul10 h L hj hE] at this
/-- 分情形证明smZMod61 -/
theorem smZMod61 (i:Fin 2) (hj:j ≤ n) (hj':j' ≤ n) (hi:j ≤ j'+i) :
    IsDnsHj.LeShift ((p:ZMod (p^n))^(i:ℕ)) ((L.G j).up n) ((L.G j').up n):= by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (IsDnsHj.smIff11.2 (L.xLePow3 h hle hj')).mul ((p:ZMod (p^n))^(i:ℕ))
  · obtain rfl:i = 1:= by omega
    obtain rfl:j = j'+1:= by omega
    obtain ⟨O,hG', -⟩:= L.step j'
    intro E E' hE
    simpa using PrP3.valEqExp h (L.good j') hj hG' hE
end One
section Two
variable (h:ResGeo.WinOK p η l) (h':ResGeo.WinOK p η' l') (L:GoodTower D η l) (L':GoodTower D η' l')
include h h'
/-- 用积控制cPair -/
theorem matLeMin (hj:j ≤ n) (hj':j' ≤ n) (hE:LocU E) :
    cPair ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j':ℕ)*wtInner p (winInd η l) (winInd η' l'):= by
  obtain ⟨hyA2,topA,comapBdL⟩:= lamEqRk D hE
  rw [← matEqMin2 (D:= D) h.seven_le hE (indicatorBase2 η l) (indicatorBase2 η' l') hj]
  exact (mat107 topA (comapBdL _ (lowMem (indicatorBase2 η l) j)) (comapBdL _ (lowMem (indicatorBase2 η' l') j'))
    (matLow2 h L hj hE) (matLow2 h' L' hj' hE)).1
/-- 用cPair控制乘j的积 -/
theorem mulLeMat9 (sub:window η' l' ⊆ window η l) (hj:j ≤ j') (hj':j' ≤ n) (hE:LocU E) :
    j*winMass η' ≤ cPair ((L'.G j).up n E) ((L.G j').up n E):= by
  have eqvRefl:= fun i (hi:i ≤ n) => PrP3.eqvTop hi (L'.good i).ctrEqv
  have top:= (PrP3.eqvTop hj' (L.good j').ctrEqv).eqv
  exact mulLeMat8 h' L' (hj.trans hj') hE top (Le.trans (eqvRefl j (hj.trans hj')).eqv (eqvRefl j' hj') top
    (L'.xLePow3 h' hj hj') (PrP3.xLePow3 hj' (addmem h h' sub L L' j')))
end Two
omit [Fact p.Prime] in
/-- 线性组合得0<lo η l -/
theorem valPos9 (h:ResGeo.WinOK p η l):0 < lo η l:= mul_pos (by linarith [h.two_le_l]) (by linarith [h.eta_lt])
omit [Fact p.Prime] in
/-- 推出lo η l<hiEnd η l -/
theorem iooIffLt (h:ResGeo.WinOK p η l):lo η l < hiEnd η l:= by rw [lo,hiEnd]; nlinarith [h.eta_pos,h.two_le_l]
omit [Fact p.Prime] in
/-- 用积控制5*hiEnd η l -/
theorem xSpan (h:ResGeo.WinOK p η l):5*hiEnd η l < 6*lo η l:= by rw [lo,hiEnd]; nlinarith [h.eta_lt,h.two_le_l]
omit [Fact p.Prime] in
/-- 将winMass化为差 -/
theorem log42 (h:ResGeo.WinOK p η l):winMass η = Real.log (hiEnd η l)-Real.log (lo η l):= by
  have analyticAtA:l ≠ 0:= ne_of_gt (by linarith [h.two_le_l])
  rw [← Real.log_div ((valPos9 h).trans (iooIffLt h)).ne' (valPos9 h).ne',lo,hiEnd,mul_div_mul_left _ _ analyticAtA,winMass]
omit [Fact p.Prime] in
/-- 把积化为indicator -/
theorem mulEqIoo (η l η' l' μ:ℝ):(winInd η l μ*winInd η' l' μ:ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (hiEnd η l) (hiEnd η' l'))).indicator 1 μ:= by
  rw [← Set.Ioo_inter_Ioo,Set.inter_indicator_one]
  by_cases a:μ ∈ window η l <;> by_cases b:μ ∈ window η' l' <;> simp [winInd,a,b, ← window.eq_1]
/-- 化简证wtInner为零 -/
theorem valEqZero249 (h:min (hiEnd η l) (hiEnd η' l') ≤ max (lo η l) (lo η' l')) :
    wtInner p (winInd η l) (winInd η' l') = 0:= by
  simp [wtInner,mulEqIoo,Set.Ioo_eq_empty h.not_gt]
/-- 把wtInner化为winMass -/
theorem intForallEq (h:ResGeo.WinOK p η'' l'') (a:lo η'' l'' = max (lo η l) (lo η' l'))
    (b:hiEnd η'' l'' = min (hiEnd η l) (hiEnd η' l')):wtInner p (winInd η l) (winInd η' l') = winMass η'':= by
  rw [← h.indicatorBase.1,wtInner]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [mulEqIoo, ← a, ← b]
  by_cases c:μ ∈ window η'' l'' <;> simp [winInd,c, ← window.eq_1]
/-- 把up化为APF.RMA.box -/
theorem symEqElim (h:ResGeo.WinOK p η l) (h':ResGeo.WinOK p η' l') (h'':ResGeo.WinOK p η'' l'') (L:GoodTower D η l)
    (L':GoodTower D η' l') (L'':GoodTower D η'' l'') (a:lo η' l' = lo η l) (b:hiEnd η' l' = lo η'' l'')
    (c:hiEnd η'' l'' = hiEnd η l) (hj:j ≤ n) (hE:LocU E) :
    (L.G j).up n E = (APF.RMA.box ((L'.G j).up n E) ((L''.G j).up n E)):= by
  have sub':window η' l' ⊆ window η l:= Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (iooIffLt h'').le)
  have hLEqIooSubsetIoo:window η'' l'' ⊆ window η l:= Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (iooIffLt h').le) c.le
  have h₁:= mulLeMat9 h h' L L' sub' le_rfl hj hE
  have h₂:= mulLeMat9 h h'' L L'' hLEqIooSubsetIoo le_rfl hj hE
  have h₃:= matLeMin h' h'' L' L'' hj hj hE
  rw [valEqZero249 ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))),mul_zero] at h₃
  have h₄:= matBd ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add:winMass η = winMass η'+winMass η'':= by rw [log42 h,log42 h',log42 h'',a,b,c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [intIoi,powEqMat,powEqMul10 h L hj hE,powEqMul10 h' L' hj hE,powEqMul10 h'' L'' hj hE,add]
  rw [matE] at h₁ h₂
  linarith
variable (D) in
/-- 选取η满足lo -/
theorem isAlgGt (h:ResGeo.WinOK p η l) (hI:window η l ⊆ windowRange p) {a b:ℝ} (ha:lo η l ≤ a) (hab:a < b)
    (hb:b ≤ hiEnd η l): ∃ η' l',ResGeo.WinOK p η' l' ∧ lo η' l' = a ∧ hiEnd η' l' = b ∧ Nonempty (GoodTower D η' l'):= by
  obtain ⟨h₁,h₂⟩:= (Set.Ioo_subset_Ioo_iff (iooIffLt h)).1 hI
  obtain ⟨η',l',h',e₁,e₂⟩:= exPosSimp h.seven_le (h₁.trans ha) hab (hb.trans h₂) (by linarith [xSpan h])
  exact ⟨η',l',h',e₁,e₂,strictEqUniv h'⟩
/-- 比较cPair的取值 -/
def BelowA (L':GoodTower D η' l') (L:GoodTower D η l):Prop :=
  ∀ ⦃n j:ℕ⦄, j ≤ n → ∀ ⦃E:MSS → ZMod (p^n)⦄, LocU E → ∀ ⦃u:W.M.F⦄, StabFix E u →
    cPair u ((L'.G j).up n E) ≤ cPair u ((L.G j).up n E)
/-- 改写验证BelowA -/
theorem belowL (h:ResGeo.WinOK p η l) (h':ResGeo.WinOK p η' l') (h'':ResGeo.WinOK p η'' l'') (L:GoodTower D η l)
    (L':GoodTower D η' l') (L'':GoodTower D η'' l'') (a:lo η' l' = lo η l) (b:hiEnd η' l' = lo η'' l'')
    (c:hiEnd η'' l'' = hiEnd η l):BelowA L' L ∧ BelowA L'' L:= by
  constructor <;> intro n j hj E hE u hu <;> rw [symEqElim h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (matBd _ _ _)
  · apply le_add_of_nonneg_right; rw [matE u]; exact matNonneg4 h'' L'' hj hE hu
  · apply le_add_of_nonneg_left; rw [matE u]; exact matNonneg4 h' L' hj hE hu
/-- 选取η满足lo -/
theorem differentiableAtE (h:ResGeo.WinOK p η l) (hI:window η l ⊆ windowRange p) (L:GoodTower D η l) {a:ℝ} (ha:lo η l ≤ a)
    (hb:a < hiEnd η l) :
    ∃ η' l',ResGeo.WinOK p η' l' ∧ lo η' l' = a ∧ hiEnd η' l' = hiEnd η l ∧ ∃ L':GoodTower D η' l',BelowA L' L:= by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η,l,h,e,rfl,L,fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁,l₁,h₁,a₁,b₁,⟨L₁⟩⟩:= isAlgGt D h hI le_rfl lt hb.le
    obtain ⟨η₂,l₂,h₂,a₂,b₂,⟨L₂⟩⟩:= isAlgGt D h hI ha hb le_rfl
    exact ⟨η₂,l₂,h₂,a₂,b₂,L₂,(belowL h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
/-- 选取η满足lo -/
theorem vE11 (h:ResGeo.WinOK p η l) (hI:window η l ⊆ windowRange p) (L:GoodTower D η l) {b:ℝ} (ha:lo η l < b)
    (hb:b ≤ hiEnd η l) :
    ∃ η' l',ResGeo.WinOK p η' l' ∧ lo η' l' = lo η l ∧ hiEnd η' l' = b ∧ ∃ L':GoodTower D η' l',BelowA L' L:= by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η,l,h,rfl,e.symm,L,fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁,l₁,h₁,a₁,b₁,⟨L₁⟩⟩:= isAlgGt D h hI le_rfl ha hb
    obtain ⟨η₂,l₂,h₂,a₂,b₂,⟨L₂⟩⟩:= isAlgGt D h hI ha.le lt le_rfl
    exact ⟨η₁,l₁,h₁,a₁,b₁,L₁,(belowL h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩
/-- 用cPair控制乘j的积 -/
theorem mulLeMat6 (h:ResGeo.WinOK p η l) (h':ResGeo.WinOK p η' l') (hI:window η l ⊆ windowRange p) (L:GoodTower D η l)
    (L':GoodTower D η' l') (hj:j ≤ j') (hj':j' ≤ n) (hE:LocU E) :
    j*wtInner p (winInd η l) (winInd η' l') ≤ cPair ((L.G j).up n E) ((L'.G j').up n E):= by
  have fix:= (PrP3.eqvTop hj' (L'.good j').ctrEqv).eqv.evalEqU hE
  rcases le_or_gt (min (hiEnd η l) (hiEnd η' l')) (max (lo η l) (lo η' l')) with finSuccEquivGtScalarColumnImage | lt
  · rw [valEqZero249 finSuccEquivGtScalarColumnImage,mul_zero]
    exact matNonneg4 h L (hj.trans hj') hE fix
  obtain ⟨η₁,l₁,h₁,a₁,b₁,L₁,hLeMaxLeft_3⟩:= differentiableAtE h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁:window η₁ l₁ ⊆ windowRange p:= (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂,l₂,h₂,a₂,b₂,L₂,hVMinLeLeft⟩:= vE11 h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub:window η₂ l₂ ⊆ window η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂,a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [intForallEq h₂ (a₂.trans a₁) b₂,matE]
  exact ((mulLeMat9 h' h₂ L' L₂ sub hj hj' hE).trans_eq (matE _ _)).trans
    ((hVMinLeLeft (hj.trans hj') hE fix).trans (hLeMaxLeft_3 (hj.trans hj') hE fix))
omit [W.IsDense] in
/-- wtInner的对称性 -/
theorem mulFilterEq (γ γ':ℝ → ℝ≥0):wtInner p γ γ' = wtInner p γ' γ:= by simp only [wtInner,mul_comm]
/-- 将cPair化为积 -/
theorem matEqMin4 (h:ResGeo.WinOK p η l) (h':ResGeo.WinOK p η' l') (hI:window η l ⊆ windowRange p) (hI':window η' l' ⊆ windowRange p)
    (L:GoodTower D η l) (L':GoodTower D η' l') (hj:j ≤ n) (hj':j' ≤ n) (hE:LocU E) :
    cPair ((L.G j).up n E) ((L'.G j').up n E) = (min j j':ℕ)*wtInner p (winInd η l) (winInd η' l'):= by
  refine le_antisymm (matLeMin h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact mulLeMat6 h h' hI L L' le hj' hE
  · rw [min_eq_right le,mulFilterEq,matE]
    exact mulLeMat6 h' h hI' L' L le hj hE
end APF.PPM.EqvHjTh
end
end

/- P.M75256 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.EqvHjTh
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {n j j':ℕ}
/-- 给出一般位置条件 -/
inductive GeneralPositionA (D:DigMod W) (E:MSS → ZMod (p^n)):W.M.F → W.M.F → Prop
  | suppIdeal {η l:ℝ} (h:ResGeo.WinOK p η l) (hI:window η l ⊆ windowRange p) (L:GoodTower D η l) {j:ℕ} (hj:j ≤ n) :
      GeneralPositionA D E ((L.G j).up n E) (low D n (winInd η l) j E)
  | top:GeneralPositionA D E (entF W E) (entF W E)
/-- 规定FamA的条件 -/
structure FamA (D:DigMod W) (γ:ℝ → ℝ≥0) (X: ∀ j,PPF W j):Prop where
  coneMemNe:IsBddWt p γ
  span: ∀ ⦃n j:ℕ⦄, j ≤ n → ∀ ⦃E:MSS → ZMod (p^n)⦄, LocU E → Span (GeneralPositionA D E) ((X j).up n E) (low D n γ j E)
  eqv: ∀ j,Eqv (X j)
  unit: ∀ j (β:(ZMod (p^j))ˣ) E,LocU E → X j (fun ω => β*E ω) = X j E
  sh: ∀ (n j j':ℕ) (i:Fin 2),j ≤ n → j' ≤ n → j ≤ j'+i →
    IsDnsHj.LeShift ((p:ZMod (p^n))^(i:ℕ)) ((X j).up n) ((X j').up n)
variable {D:DigMod W} [W.IsDense] {E:MSS → ZMod (p^n)} {γ γ':ℝ → ℝ≥0} {X X': ∀ j,PPF W j}
omit [W.IsDense] in
/-- 逐点得x.up j=x -/
theorem xE40 (x:PPF W j):x.up j = x:= funext fun _ => congrArg x (funext fun _ => polyEqX _)
/-- 将cPair化为积 -/
theorem matEqMul22 (hp:7 ≤ p) (hE:LocU E) (h:IsBddWt p γ) (hj:j ≤ n) :
    cPair (entF W E) (low D n γ j E) = j*wtMass p γ:= by
  have one:entF W E = low D n 1 n E:= by
    rw [← spanRange2 (D:= D) hE]
    exact IsDnsHj.spanRangeEq (fun i hi => by simp [low3,hi]) E
  rw [one,matEqMin2 hp hE IsDnsHj.constBase h le_rfl,min_eq_right hj]
  simp [wtInner,wtMass]
variable (D) in
/-- 选取hyA2满足FlatSpan -/
theorem exspanDim (hp:7 ≤ p) (hE:LocU E): ∃ hyA2,FlatSpan (truncSum W n E) hyA2 (IsDnsHj.spanRange7 D E) (GeneralPositionA D E):= by
  obtain ⟨hyA2,topA,comapBdL⟩:= lamEqRk D hE
  have mass: ∀ {η l:ℝ} (h:ResGeo.WinOK p η l) (L:GoodTower D η l) {j:ℕ} (hj:j ≤ n),
      cPair (entF W E) (low D n (winInd η l) j E) = cPair (entF W E) ((L.G j).up n E):= fun h L j hj => by
    rw [matEqMul22 hp hE (indicatorBase2 _ _) hj,((L.good j).matGtBase h hj).2.2.2.2.1 E hE,wtMass,h.indicatorBase.1]
  refine ⟨hyA2,topA,IsDnsHj.spanRange9 hE,comapBdL,fun x y hx => ?_,fun x y hx => ?_,fun x y x' y' hx hx' => ?_⟩
  · cases hx with
    | suppIdeal h hI L hj => exact lowMem (indicatorBase2 _ _) _
    | top => exact ⟨_,fun _ => IsDnsHj.constBase,(spanRange2 hE).symm⟩
  · cases hx with
    | suppIdeal h hI L hj => exact matLow2 h L hj hE
    | top => exact IsAsymptotic.reflA _ _
  · cases hx with
    | suppIdeal h hI L hj =>
      cases hx' with
      | suppIdeal h' hI' L' hj' =>
        rw [matEqMin4 h h' hI hI' L L' hj hj' hE,matEqMin2 hp hE (indicatorBase2 _ _) (indicatorBase2 _ _) hj]
      | top => rw [matE,mass h L hj,matE]
    | top =>
      cases hx' with
      | suppIdeal h' hI' L' hj' => exact (mass h' L' hj').le
      | top => exact le_rfl
namespace FamA
variable (hp:7 ≤ p) (F:FamA D γ X)
include hp F
/-- 构造opTgt的见证 -/
theorem opTgt (hj:j ≤ n) (hE:LocU E):IsAsymptotic (truncSum W n E) ((X j).up n E) (low D n γ j E) :=
  let ⟨_,G⟩:= exspanDim D hp hE
  G.genRefl (F.span hj hE)
/-- 核对cPair的等式 -/
theorem lowE (F':FamA D γ' X') (hj:j ≤ n) (hj':j' ≤ n) (hE:LocU E) :
    cPair ((X j).up n E) ((X' j').up n E) = cPair (low D n γ j E) (low D n γ' j' E) :=
  let ⟨_,G⟩:= exspanDim D hp hE
  G.leAntisymmBdEq (F.span hj hE) (F'.span hj' hE)
/-- 比较cPair第2个输入 -/
theorem eNNRealLeMetric (hj:j ≤ n) (hE:LocU E):cPair (entF W E) ((X j).up n E) = cPair (entF W E) (low D n γ j E) :=
  let ⟨_,G⟩:= exspanDim D hp hE
  G.leAntisymmBdEq (.gen .top) (F.span hj hE)
/-- 将dist化为距离 -/
theorem dist11 (F':FamA D γ' X') (hj:j ≤ n) (hE:LocU E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E):= by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,intIoi,intIoi, ← matEqPow, ← matEqPow, ← matEqPow, ← matEqPow,
    F.lowE hp F hj hj hE,F'.lowE hp F' hj hj hE,F.lowE hp F' hj hj hE]
end FamA
/-- 整数运算得IsPolar x -/
theorem matH20 (hp:7 ≤ p) (hE:LocU E) {δ:ℕ → ℝ → ℝ≥0} (hδ: ∀ i,IsBddWt p (δ i)) {x:W.M.F}
    (h:IsAsymptotic (truncSum W n E) x (digitFil D n δ E)):IsPolar x:= by
  simpa using (IsAsymptotic.zMod3 hE (by omega) hδ h).1 0
/-- (X j).up n满足CtrEqv -/
theorem FamA.eqvRefl (hp:7 ≤ p) (F:FamA D γ X) (hj:j ≤ n):CtrEqv ((X j).up n) :=
  ⟨(F.eqv j).comp (polyMod hj),fun _ hE => matH20 hp hE (lowA4 F.coneMemNe j) (F.opTgt hp hj hE)⟩
/-- 验证famBase -/
theorem famBase {η l:ℝ} (h:ResGeo.WinOK p η l) (hI:window η l ⊆ windowRange p) (L:GoodTower D η l):FamA D (winInd η l) L.G where
  coneMemNe:= indicatorBase2 η l
  span _ _ hj _ _:= .gen (.suppIdeal h hI L hj)
  eqv j:= (L.good j).ctrEqv.eqv
  unit j:= (L.good j).unit
  sh _ _ _ i:= smZMod61 h L i
/-- 用spanRangeEq推出FamA -/
theorem extendEvalIff:FamA D 0 fun _ _ => 0 where
  coneMemNe:= IsDnsHj.constMes
  span n j _ E hE:= by
    have:low D n 0 j E = 0:= by
      rw [← IsDnsHj.valEqZero78 (D:= D) hE]
      exact IsDnsHj.spanRangeEq (fun i _ => by simp [low3]) E
    rw [this]
    exact .zero
  eqv _ g _ _:= valEqZero4 g
  unit _ _ _ _:= rfl
  sh _ _ _ _ _ _ _ _ _ _:= rfl
/-- 验证数乘满足FamA -/
theorem FamA.smul (F:FamA D γ X) (c:ℝ≥0):FamA D (c • γ) fun j E => c • X j E where
  coneMemNe:= F.coneMemNe.smul c
  span n j hj E hE:= by
    have:low D n (c • γ) j E = c • low D n γ j E:= by
      rw [low,low, ← IsDnsHj.spanRange10 hE (lowA4 F.coneMemNe j)]
      exact IsDnsHj.spanRangeEq (fun i _ => by simp [low3]) E
    exact this ▸ (F.span hj hE).smul c
  eqv j g E hE:= by rw [smul_comm,F.eqv j g E hE]
  unit j β E hE:= by rw [F.unit j β E hE]
  sh n j j' i hj hj' hi:= (F.sh n j j' i hj hj' hi).smul c
/-- 由zMod8推得add73 -/
theorem add73 {κ:ZMod (p^n)} {x x' y y':PPF W n} (hx:CtrEqv x) (hx':CtrEqv x')
    (hxx: ∀ E,LocU E → IsPolar (APF.RMA.box (x E) (x' E))) (hy:Eqv y) (hy':Eqv y') (s:IsDnsHj.LeShift κ x y) (s':IsDnsHj.LeShift κ x' y') :
    IsDnsHj.LeShift κ (fun E => (APF.RMA.box (x E) (x' E))) fun E => (APF.RMA.box (y E) (y' E)):= fun E E' hE => by
  have zMod8: ∀ {L},LocU (pairV L E') →
      (APF.RMA.box (APF.RMA.box (x L) (x' L)) (APF.RMA.box (y E') (y' E'))) = (APF.RMA.box (APF.RMA.box (x L) (y E')) (APF.RMA.box (x' L) (y' E'))):= fun hL => by
    obtain ⟨h₁,h₂,ind⟩:= indepIff.1 hL
    exact (dist2 ind (hx.isCentered _ h₁) (hx'.isCentered _ h₁) (hxx _ h₁) (hx.eqv.evalEqU h₁) (hx'.eqv.evalEqU h₁) (hy.evalEqU h₂)
      (hy'.evalEqU h₂)).2.2.symm
  beta_reduce
  rw [zMod8 hE,zMod8 (IsDnsHj.addGt4 hE κ),s E E' hE,s' E E' hE]
/-- 用spanRangeEq推出FamA -/
theorem FamA.box (hp:7 ≤ p) (F:FamA D γ X) (F':FamA D γ' X'):FamA D (γ+γ') fun j E => (APF.RMA.box (X j E) (X' j E)):= by
  have span: ∀ ⦃n j:ℕ⦄, j ≤ n → ∀ ⦃E:MSS → ZMod (p^n)⦄, LocU E →
      Span (GeneralPositionA D E) (APF.RMA.box ((X j).up n E) ((X' j).up n E)) (low D n (γ+γ') j E):= fun n j hj E hE => by
    have:low D n (γ+γ') j E = (APF.RMA.box (low D n γ j E) (low D n γ' j E)):= by
      rw [low,low,low, ← (spanRange (lowA4 F.coneMemNe j) (lowA4 F'.coneMemNe j) 1 hE).1]
      exact IsDnsHj.spanRangeEq (fun i _ => by by_cases hi:i < j <;> simp [low3,hi]) E
    rw [this]
    exact (F.span hj hE).box (F'.span hj hE)
  exact {
    coneMemNe:= F.coneMemNe.add F'.coneMemNe
    span:= span
    eqv j g E hE:= by rw [isoWithEq,F.eqv j g E hE,F'.eqv j g E hE]
    unit j β E hE:= by rw [F.unit j β E hE,F'.unit j β E hE]
    sh n j j' i hj hj' hi:= add73 (F.eqvRefl hp hj) (F'.eqvRefl hp hj)
      (fun E hE =>
        let ⟨_,G⟩:= exspanDim D hp hE
        matH20 hp hE (lowA4 (F.coneMemNe.add F'.coneMemNe) j) (G.genRefl (span hj hE)))
      (F.eqvRefl hp hj').eqv (F'.eqvRefl hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi) }
variable (D) in
/-- 选取γ控制hasGtSum -/
theorem matPos (hp:7 ≤ p) (h:WinWt p γ) {ε:ℝ} (hε:0 < ε): ∃ γ' X,FamA D γ' X ∧ hasGtSum p γ γ' < ε:= by
  obtain ⟨k,η,l,c,par,lt⟩:= indicatorBaseGe hp h hε
  obtain ⟨X,F⟩: ∃ X,FamA D (∑ i,c i • winInd (η i) (l i)) X:= by
    refine Finset.sum_induction _ (fun γ => ∃ X,FamA D γ X) (fun _ _ ⟨_,F⟩ ⟨_,F'⟩ => ⟨_,F.box hp F'⟩)
      ⟨_,extendEvalIff⟩ fun i _ => ?_
    obtain ⟨L⟩:= strictEqUniv (D:= D) (par i).1
    exact ⟨_,(famBase (par i).1 (par i).2 L).smul (c i)⟩
  exact ⟨_,X,F,lt⟩
end APF.PPM.EqvHjTh
end
end

/- P.M37308 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF.PPM.EqvHjTh
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {n j j':ℕ}
/-- BaseHj含δ及X -/
structure BaseHj (D:DigMod W) (γ:ℝ → ℝ≥0) where
  δ:ℕ → ℝ → ℝ≥0
  X:ℕ → ∀ j,PPF W j
  baseA:7 ≤ p
  coneMemNe:IsBddWt p γ
  evalEqZero_3: ∀ k,FamA D (δ k) (X k)
  lim:Tendsto (fun k => hasGtSum p γ (δ k)) atTop (𝓝 0)
variable {D:DigMod W} {γ γ':ℝ → ℝ≥0}
/-- 由limUnder构造Z -/
def BaseHj.Z (A:BaseHj D γ) (j:ℕ):PPF W j:= fun E => limUnder atTop fun k => A.X k j E
/-- Ξ a b满足IsAsymptotic -/
theorem leGeTendsto {Ξ a b:W.M.F} {x y:ℕ → W.M.F} (hx:Tendsto x atTop (𝓝 a)) (hy:Tendsto y atTop (𝓝 b))
    (h: ∀ k,IsAsymptotic Ξ (x k) (y k)):IsAsymptotic Ξ a b:= by
  refine le_antisymm (ge_of_tendsto' (x:= atTop) (f:= fun k => dist a (x k)+dist b (y k)) ?_ fun k => ?_)
    (distMesNonneg _ _ _)
  · simpa using ((tendsto_const_nhds (x:= a)).dist hx).add ((tendsto_const_nhds (x:= b)).dist hy)
  · have h₁:= distMesBd Ξ a (x k) b
    rw [(h k).dist28] at h₁
    linarith [distLeDist Ξ a (x k),distLeDist Ξ (y k) b,dist_comm b (y k)]
section Cone
variable {Y:Type} [MetricSpace Y] [RMA Y] [CAT0 Y] {a b:Y} {x y:ℕ → Y}
omit [CAT0 Y] in
/-- 化简证明tendstoGtLim -/
theorem tendstoGtLim (hx:Tendsto x atTop (𝓝 a)) (hy:Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => cPair (x k) (y k)) atTop (𝓝 (cPair a b)):= by
  have:= ((RMA.contGtMat (X:= Y)).tendsto (a,b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
/-- 化简核对box条件 -/
theorem tendstoGeDist (hx:Tendsto x atTop (𝓝 a)) (hy:Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => (APF.RMA.box (x k) (y k))) atTop (𝓝 (APF.RMA.box a b)):= by
  have:= ((RMA.contGt (X:= Y)).tendsto (a,b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone
variable [W.IsDense]
variable (D) in
/-- BaseHj D γ非空 -/
theorem matPosOnePosNat (hp:7 ≤ p) (h:WinWt p γ):Nonempty (BaseHj D γ):= by
  choose δ X F lt using fun k:ℕ => matPos D hp h (Nat.one_div_pos_of_nat (n:= k))
  exact ⟨⟨δ,X,hp,h.1,F,squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩
/-- 把幂化为积 -/
theorem distEqMul2 (hp:7 ≤ p) {E:MSS → ZMod (p^n)} (hE:LocU E) (h:IsBddWt p γ) (h':IsBddWt p γ') (hj:j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E)^2 = j*hasGtSum p γ γ':= by
  rw [intIoi, ← matEqPow, ← matEqPow,matEqMin2 hp hE h h hj,matEqMin2 hp hE h' h' hj,matEqMin2 hp hE h h' hj,
    mesPr3 h h',min_self]
  ring
namespace BaseHj
variable (A:BaseHj D γ) {E:MSS → ZMod (p^n)}
/-- 化简证明tendstoGtLow -/
theorem tendstoGtLow (hj:j ≤ n) (hE:LocU E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)):= by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have:= (A.lim.const_mul (j:ℝ)).sqrt
  simp only [← distEqMul2 (D:= D) A.baseA hE A.coneMemNe (A.evalEqZero_3 _).coneMemNe hj,Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm,mul_zero,Real.sqrt_zero] using this
/-- 改写核对k条件 -/
theorem tendstoGtTop57 {E:MSS → ZMod (p^j)} (hE:LocU E):Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)):= by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N,hN⟩:= Metric.cauchySeq_iff.1 (A.tendstoGtLow (le_refl j) hE).cauchySeq ε hε
  refine ⟨N,fun a ha b hb => ?_⟩
  have:= (A.evalEqZero_3 a).dist11 A.baseA (A.evalEqZero_3 b) le_rfl hE
  rw [xE40,xE40] at this
  exact this.trans_lt (hN a ha b hb)
/-- 验证tendstoGtTop55 -/
theorem tendstoGtTop55 (hj:j ≤ n) (hE:LocU E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)):= A.tendstoGtTop57 (PrP3.poly4 hj hE)
/-- 验证matLow -/
theorem matLow (hj:j ≤ n) (hE:LocU E):IsAsymptotic (truncSum W n E) ((A.Z j).up n E) (low D n γ j E) :=
  leGeTendsto (A.tendstoGtTop55 hj hE) (A.tendstoGtLow hj hE) fun k => (A.evalEqZero_3 k).opTgt A.baseA hj hE
/-- 化简验证IsAsymptotic -/
theorem opTgt {E:MSS → ZMod (p^j)} (hE:LocU E):IsAsymptotic (truncSum W j E) (A.Z j E) (digitFil D j (fun _ => γ) E):= by
  have:= A.matLow le_rfl hE
  rwa [xE40,low,IsDnsHj.spanRangeEq (γ':= fun _ => γ) fun i hi => by simp [low3,hi]] at this
/-- 将cPair化为积 -/
theorem cardEqT (A':BaseHj D γ') (hj:j ≤ n) (hj':j' ≤ n) (hE:LocU E) :
    cPair ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j':ℕ)*wtInner p γ γ':= by
  rw [← matEqMin2 (D:= D) A.baseA hE A.coneMemNe A'.coneMemNe hj]
  refine tendsto_nhds_unique (tendstoGtLim (A.tendstoGtTop55 hj hE) (A'.tendstoGtTop55 hj' hE)) ?_
  simp only [fun k => (A.evalEqZero_3 k).lowE A.baseA (A'.evalEqZero_3 k) hj hj' hE]
  exact tendstoGtLim (A.tendstoGtLow hj hE) (A'.tendstoGtLow hj' hE)
/-- 将cPair化为积 -/
theorem eNNRealLeMetric {E:MSS → ZMod (p^j)} (hE:LocU E):cPair (entF W E) (A.Z j E) = j*wtMass p γ:= by
  rw [← matEqMul22 (D:= D) A.baseA hE A.coneMemNe le_rfl, ← xE40 (A.Z j)]
  refine tendsto_nhds_unique (tendstoGtLim tendsto_const_nhds (A.tendstoGtTop55 le_rfl hE)) ?_
  simp only [fun k => (A.evalEqZero_3 k).eNNRealLeMetric A.baseA le_rfl hE]
  exact tendstoGtLim tendsto_const_nhds (A.tendstoGtLow le_rfl hE)
/-- 改写得A.Z 0 E=0 -/
theorem aevalIff {E:MSS → ZMod (p^0)} (hE:LocU E):A.Z 0 E = 0:= by
  have:= A.cardEqT A le_rfl le_rfl hE
  rw [xE40,matEqPow,min_self,Nat.cast_zero,zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
/-- 化简得CtrEqv (A.Z j) -/
theorem eqvRefl (j:ℕ):CtrEqv (A.Z j) where
  eqv g E hE:= by
    refine tendsto_nhds_unique ((A.tendstoGtTop57 hE).const_smul g) ?_
    simp only [fun k => (A.evalEqZero_3 k).eqv j g E hE]
    exact A.tendstoGtTop57 (hE.locA g)
  isCentered E hE:= matH20 A.baseA hE (fun _ => A.coneMemNe) (A.opTgt hE)
omit [W.IsDense] in
/-- 将Z值化为A.Z j E -/
theorem mvPE (β:(ZMod (p^j))ˣ) {E:MSS → ZMod (p^j)} (hE:LocU E):A.Z j (fun ω => β*E ω) = A.Z j E:= by
  simp only [Z,fun k => (A.evalEqZero_3 k).unit j β E hE]
/-- 化简证明mvPPoly2 -/
theorem mvPPoly2 (i:Fin 2) (hj:j ≤ n) (hj':j' ≤ n) (hi:j ≤ j'+i) :
    IsDnsHj.LeShift ((p:ZMod (p^n))^(i:ℕ)) ((A.Z j).up n) ((A.Z j').up n):= fun E E' hE => by
  obtain ⟨h₁,h₂, -⟩:= indepIff.1 hE
  refine tendsto_nhds_unique (tendstoGeDist (A.tendstoGtTop55 hj (indepIff.1 (IsDnsHj.addGt4 hE _)).1)
    (A.tendstoGtTop55 hj' h₂)) ?_
  simp only [fun k => (A.evalEqZero_3 k).sh n j j' i hj hj' hi E E' hE]
  exact tendstoGeDist (A.tendstoGtTop55 hj h₁) (A.tendstoGtTop55 hj' h₂)
/-- 化简得A.Z j E=X j E -/
theorem tendstoLeRflEq {X: ∀ j,PPF W j} (F:FamA D γ X) {E:MSS → ZMod (p^j)} (hE:LocU E):A.Z j E = X j E:= by
  rw [← xE40 (A.Z j), ← xE40 (X j)]
  refine tendsto_nhds_unique (A.tendstoGtTop55 le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.evalEqZero_3 k).dist11 A.baseA F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.tendstoGtLow le_rfl hE)
end BaseHj
end APF.PPM.EqvHjTh
end
end

/- P.M21443 -/
section
open scoped NNReal
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p}
/-- PrSys含Z及seven_le -/
structure PrSys (D:DigMod W) where
  Z:(ℝ → ℝ≥0) → ∀ j,PPF W j
  seven_le:7 ≤ p
  zero: ∀ γ E,WinWt p γ → LocU E → Z γ 0 E = 0
  ctrEqv: ∀ γ j,WinWt p γ → CtrEqv (Z γ j)
  unit: ∀ γ j (β:(ZMod (p^j))ˣ) E,WinWt p γ → LocU E → Z γ j (fun ω => β*E ω) = Z γ j E
  sh: ∀ γ (n j j':ℕ) (i:Fin 2),WinWt p γ → j ≤ n → j' ≤ n → j ≤ j'+i →
    IsDnsHj.LeShift ((p:ZMod (p^n))^(i:ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  isAsymptoticFil: ∀ γ j E,WinWt p γ → LocU E → IsAsymptotic (truncSum W j E) (Z γ j E) (digitFil D j (fun _ => γ) E)
  gram: ∀ γ γ' (n j j':ℕ) E,WinWt p γ → WinWt p γ' → j ≤ n → j' ≤ n → LocU E →
    cPair ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j':ℕ)*wtInner p γ γ'
  mass: ∀ γ j E,WinWt p γ → LocU E → cPair (entF W E) (Z γ j E) = j*wtMass p γ
  link: ∀ η l,ResGeo.WinOK p η l → window η l ⊆ windowRange p → ∀ (L:GoodTower D η l) j E,LocU E → Z (winInd η l) j E = L.G j E
/-- 取G为(S.Z γ j).up n -/
abbrev PrSys.G {D:DigMod W} (S:PrSys D) (γ:ℝ → ℝ≥0) (n j:ℕ):PPF W n:= (S.Z γ j).up n
variable [W.IsDense] {D:DigMod W}
/-- 改写证PrSys D非空 -/
theorem nonemple (D:DigMod W) (hp:7 ≤ p):Nonempty (PrSys D):= by
  classical
  let A:= fun γ (h:WinWt p γ) => (EqvHjTh.matPosOnePosNat D hp h).some
  let Z:(ℝ → ℝ≥0) → ∀ j,PPF W j:= fun γ => if h:WinWt p γ then (A γ h).Z else fun _ _ => 0
  have eq: ∀ {γ} (h:WinWt p γ),Z γ = (A γ h).Z:= fun h => dite_eq_left h
  exact ⟨{
    Z:= Z
    seven_le:= hp
    zero γ E h hE:= eq h ▸ (A γ h).aevalIff hE
    ctrEqv γ j h:= eq h ▸ (A γ h).eqvRefl j
    unit γ j β E h hE:= eq h ▸ (A γ h).mvPE β hE
    sh γ n j j' i h:= eq h ▸ (A γ h).mvPPoly2 i
    isAsymptoticFil γ j E h hE:= eq h ▸ (A γ h).opTgt hE
    gram γ γ' n j j' E h h' hj hj' hE:= by
      rw [eq h,eq h']
      exact (A γ h).cardEqT (A γ' h') hj hj' hE
    mass γ j E h hE:= eq h ▸ (A γ h).eNNRealLeMetric hE
    link η l h hI L j E hE:= eq (filterBase hI) ▸ (A _ (filterBase hI)).tendstoLeRflEq (EqvHjTh.famBase h hI L) hE }⟩
end APF.PPM
end
end

/- P.M49516 -/
section
noncomputable section
namespace APF.PPM.TripleA
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense] {n:ℕ} {x y z:PPF W n}
/-- 由APF.RMA.box构造triA -/
private def triA (x y z:PPF W n) (A D Z:MSS → ZMod (p^n)):W.M.F:= (APF.RMA.box (x A) (APF.RMA.box (y D) (z Z)))
section Triple
variable (hx:CtrEqv x) (hy:CtrEqv y) (hz:Eqv z) {A D Z:MSS → ZMod (p^n)} (h:DependsA.LeadInlCarrier A D Z) (hZImpl:LocU Z)
include hx hy hz h hZImpl
/-- 把triA化为APF.RMA.box -/
private theorem tri8:triA x y z A D Z = (APF.RMA.box (APF.RMA.box (x A) (y D)) (z Z)) :=
  (dist3 h.indA (hx.isCentered A h.indAA) (hx.eqv.evalEqU h.indAA) ((hy.eqv.evalEqU h.indA2).mono (DependsA.smInj D Z))
    ((hz.evalEqU hZImpl).mono (DependsA.smInj2 D Z))).2
/-- 把triA化为APF.RMA.box -/
private theorem tri10:triA x y z A D Z = (APF.RMA.box (y D) (APF.RMA.box (x A) (z Z))):= by
  rw [tri8 hx hy hz h hZImpl,boxMidEqL (x A)]
  exact (dist3 h.indep8 (hy.isCentered D h.indA2) (hy.eqv.evalEqU h.indA2)
    ((hx.eqv.evalEqU h.indAA).mono (DependsA.smInj A Z)) ((hz.evalEqU hZImpl).mono (DependsA.smInj2 A Z))).2.symm
/-- 比较triA第4个输入 -/
private theorem tri5 {κ:ZMod (p^n)} (s:IsDnsHj.LeShift κ x y) :
    triA x y z (fun ω => A ω+κ*D ω) D Z = triA x y z A D Z:= by
  rw [tri8 hx hy hz h hZImpl,tri8 hx hy hz (h.left fun c => κ*c.1) hZImpl,s A D h.valE2]
omit [W.IsDense] hx hy hz in
/-- 比较triA第5个输入 -/
private theorem tri3 {κ:ZMod (p^n)} (s:IsDnsHj.LeShift κ y z) (A':MSS → ZMod (p^n)) :
    triA x y z A' (fun ω => D ω+κ*Z ω) Z = triA x y z A' D Z:= by
  rw [triA,triA,s D Z (indepIff.2 ⟨h.indA2,hZImpl,h.valueEqZero_69⟩)]
/-- 比较triA第4个输入 -/
private theorem tri9 {κ κ':ZMod (p^n)} (s:IsDnsHj.LeShift κ x y) (s':IsDnsHj.LeShift κ' y z) :
    triA x y z (fun ω => A ω+κ*κ'*Z ω) D Z = triA x y z A D Z:= by
  have back:= h.left fun c => κ * -1*c.1
  have e:(fun ω => A ω+κ*κ'*Z ω) = fun ω => (A ω+κ * -1*D ω)+κ*(D ω+κ'*Z ω) :=
    funext fun ω => by ring
  have free:DependsA.LeadInlCarrier (fun ω => A ω+κ * -1*D ω) (fun ω => D ω+κ'*Z ω) Z:= back.right fun c => κ'*c
  rw [← tri3 h hZImpl s',e,tri5 hx hy hz free hZImpl s,tri3 h hZImpl s',
    tri5 hx hy hz h hZImpl (s.mul (-1))]
end Triple
/-- 由tri10推得smAux185 -/
theorem smAux185 (hx:CtrEqv x) (hy:CtrEqv y) (hz:Eqv z) {κ κ':ZMod (p^n)} (s:IsDnsHj.LeShift κ x y)
    (s':IsDnsHj.LeShift κ' y z):IsDnsHj.LeShift (κ*κ') x z:= fun A Z hAZ => by
  obtain ⟨hA,hZImpl,ind⟩:= indepIff.1 hAZ
  obtain ⟨D,h⟩:= DependsA.qEqZero hA ind
  have h':= h.left fun c => κ*κ'*c.2
  have comm:= tri9 hx hy hz h hZImpl s s'
  rw [tri10 hx hy hz h hZImpl,tri10 hx hy hz h' hZImpl] at comm
  have cone:= (smMatCl (X:= W.M.F) (pairV A Z)).1
  have hMono7:= (hz.evalEqU hZImpl).mono (DependsA.smInj2 A Z)
  have cancel:= (dist3 h.indep8 (hy.isCentered D h.indA2) (hy.eqv.evalEqU h.indA2)
    (cone.box _ ((hx.eqv.evalEqU h'.indAA).mono (DependsA.dependsGt (fun c => c.1+κ*κ'*c.2) (pairV A Z))) _ hMono7)
    (cone.box _ ((hx.eqv.evalEqU hA).mono (DependsA.smInj A Z)) _ hMono7)).1
  rw [comm,dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm
end APF.PPM.TripleA
end
end

/- P.M27786 -/
section
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo
/-- 选取g满足Indep -/
theorem dependsOn7:SmIndep2:= by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I,hI⟩:= (h.1.evalEqZero h.2.1).evalEqZero hE
  have natLeIffEqZeroCoeffEq:DependsOn T (I:Set MAI):= fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have der3:DependsOn Z (I:Set MAI):= fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have hDependsOn7:DependsOn (pairV E T) (I:Set MAI):= fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ,I',indepFunGt,hσ⟩:= exDisjoint I ∅
  have hDependsOnEqBy_3:DependsOn (moveVar σ Z) (I':Set MAI):= by
    simpa using hσ.dependsOn4 (Finset.disjoint_empty_left _) (Z:= Z) (by simpa using der3)
  have disjointSpan:Disjoint I I':= (indepFunGt.mono_right Finset.subset_union_left).symm
  have law:SameLaw (pairV T (moveVar σ Z)) (pairV T Z) :=
    ExpDep.extIffHE (indepA natLeIffEqZeroCoeffEq hDependsOnEqBy_3 disjointSpan) h (fun _ => rfl)
      (ExpDep.locA6 h.2.1 σ)
  obtain ⟨g,hg⟩:= conj' (h.1.evalEqZero (h.2.1.locA σ)) (h.1.evalEqZero h.2.1) law
  have hT:moveVar g T = T:= congrArg (fun W ω => (W ω).1) hg
  have hZImpl:moveVar g (moveVar σ Z) = Z:= congrArg (fun W ω => (W ω).2) hg
  refine ⟨g,hT, ?_⟩
  have key:= (indepA hDependsOn7 hDependsOnEqBy_3 disjointSpan).locA g
  rwa [show moveVar g (pairV E T) = pairV (moveVar g E) (moveVar g T) from rfl,hT,hZImpl] at key
end Arithmetic.E.DnsEstimates
end
end
