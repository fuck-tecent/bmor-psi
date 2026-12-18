import Conjectures.Goldbach.AlreadRationalRadical.LabelledMatrixSize
import Conjectures.Goldbach.AlreadRationalRadical.LocalColumnRankConditions

/-! 为有限消元构造选择参数，逐项核对所需的幂次、乘积与对数界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M04558 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 要求ValCells含hr及hh -/
structure ValCells (𝓛:MatSrc) (V:Val.{0}) (frameA:Frame) (p:AddBoxD)
    (y k₀ k₁ r h h₀ x act13 c₁ c m toSm3 g m₁ m₃ b w modularFormEta:ℕ):Prop where
  hr:r = 1+k₀+(𝓛.H+1)*k₁+1+(𝓛.H+1)*p.epA
  hh:h = h₀*2^𝓛.T+1
  H0:frameA.H 0 = h
  H1:frameA.H (1+k₀+(𝓛.H+1)*k₁) = h
  H2:frameA.H (r-1) = h
  Hw: ∀ j,frameA.H j < 2^w
  ok:V.SrLam frameA.D 0 r
  b1A:card V.mat55*2^V.a ≤ 2^b
  b2A:2*frameA.D < 2^b
  cells:𝓛.H+1 ≤ 2^𝓛.b
  pSL:10^8 ≤ 𝓛.T
  trEnd:𝓛.b ≤ 𝓛.T
  x1:(𝓛.k₀+(𝓛.H+1)*(card 𝓛.Cc+1)+(act13+1)*(card 𝓛.matSm+1))*𝓛.T^5 ≤ x
  x2Aux:x ≤ 2^𝓛.T
  faces:p.S ≤ card 𝓛.saValSr
  size:20*x*𝓛.T^4+(𝓛.H+1)*(p.s+card 𝓛.saValSr) +
    10^4*2^𝓛.l*((act13+𝓛.l+𝓛.H+2)*card 𝓛.matSm+(𝓛.l+2)*card 𝓛.matSm4) ≤ modularFormEta
  w1A:(10^5*(modularFormEta+2^b)*(b+1)^3+1)*2^(b+𝓛.T)+frameA.D < 2^w
  inlGt:10^7*(10^5*(modularFormEta+2^b)*(b+1)^4+r*(𝓛.T+r+1)*(w+r+1)+h₀+card 𝓛.valSr+𝓛.T) ≤ y
  hPowLeMat:3*x*𝓛.T^2+(𝓛.H+1)*p.α+𝓛.T ≤ 2^(𝓛.l+1)*𝓛.mat10
  c1:h/frameA.D+1 ≤ c₁
  g1:(𝓛.k₀+card 𝓛.matSm4*2^(𝓛.l+1)+card 𝓛.matSm*2^𝓛.l)*2^𝓛.T ≤ g
  hCardBd3:card 𝓛.TwoNeg*(card 𝓛.sm25*2^(𝓛.l+1)+toSm3)*2^𝓛.T+m₃ ≤ m₁
  hAddLeC:(𝓛.H+3)*(g+m₁) ≤ c
  hFrameBd2:(m+p.cm)*2^𝓛.T+h/frameA.D+1 ≤ m₃
  hFrameLeH:(𝓛.H+4)*(g+m₃)+frameA.s ≤ h
  acc:64*r*2^(card 𝓛.matSm*2^𝓛.l*2^𝓛.T) ≤ 2^frameA.s
  mvP4:4*r*(2*(frameA.D*h)+1)^r*2^((𝓛.k₀+card 𝓛.matSm4*2^(𝓛.l+1))*2^𝓛.T) *
    (h+r+card 𝓛.matSm*2^𝓛.l*2^𝓛.T+9) < 2^frameA.Δ
section
open PrP11
variable {𝓛:MatSrc} {V:Val.{0}} {frameA:Frame} {p:AddBoxD} {y k₀ k₁ r h h₀ x act13 c₁ c m toSm3 g m₁ m₃ b w modularFormEta:ℕ}
  (n:ValCells 𝓛 V frameA p y k₀ k₁ r h h₀ x act13 c₁ c m toSm3 g m₁ m₃ b w modularFormEta)
include n
/-- 分类证使comapBd与和相等 -/
private lemma ValCells.valEqSm (hψ:𝓛.InjInl) (hn:𝓛.MatSm2 act13)
    {sm39:Fin (𝓛.H+1) → (zMod 𝓛.T → 𝓛.monEnd2 ⊕ Bool × 𝓛.saValSr → F) → sm3}
    (hB: ∀ j,ArgH (p.s+card 𝓛.saValSr) p.α (sm39 j)) :
    ∃ U:(zMod 𝓛.T → 𝓛.valSr → F) → sm3, @sa7 Val.aevalEqZero_2.{0} _ _ y U ∧ ∀ PrA:GoodSrc 𝓛 x, ∃ δ:mat398 𝓛, ∀ xl ofRealMulVec,
      comapBd frameA.H 1 (range5 h*U (valSr27 δ xl ofRealMulVec)) = adjTop (xl = ofRealMulVec)/2 +
        comapBd frameA.H r (range5 h*PrA.natDeg (unifEqRoot δ) (fun j z a b => sm39 j (algIndepAlg z a b)) xl ofRealMulVec):= by
  have hCellsE:= (inrGt6 hψ hn n.cells n.pSL n.trEnd n.x1 n.x2Aux sm39 hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ,hΨ,hvalAux⟩:= valEqFinsupp.{0,0} (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.w1A
    (by have:= n.b2A; omega) (valSubalgGt.{0,0} n.ok n.b1A n.b2A hCellsE)
  obtain ⟨U,hU,hδ⟩:= PrP11.intgBd3 (h₀:= h₀) (y:= y) hΨ n.hPowLeMat (by
    have h1:= n.inlGt
    have h2:= n.pSL
    rw [mul_assoc _ _ (b+1), ← pow_succ,show 3+1 = 4 from rfl]
    omega)
  refine ⟨U,hU,fun PrA => (hδ PrA).imp fun δ H xl ofRealMulVec => ?_⟩
  have h0:= finsuppEqPow4 (H:= frameA.H) (by rw [n.H0,n.hh]; omega)
  have h1:= hvalAux PrA (valSr27 δ xl ofRealMulVec)
  simp only [sm57,valSr9,ite_true,one_ne_zero,ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H,range5,h0,Int.cast_add,h1,n.hh,pow_succ]
  by_cases q:xl = ofRealMulVec
  · simp [q]; field_simp
  · simp [q]
/-- 化简传递CoreH条件 -/
private lemma ValCells.split {E:(𝓛.sm38 → F) → sm3} (hψ:𝓛.InjInl) {U:(zMod 𝓛.T → 𝓛.valSr → F) → sm3} {PrA:GoodSrc 𝓛 x}
    (H: ∀ L:(zMod 𝓛.T → 𝓛.valSr → F) → sm3,(∀ z,CoeffSupp 0 1 (L z)) → ∑ z,idealEqLog frameA.D (L z) ≤ 2^c₁ →
      CoreH (2*k₀/2^frameA.s) (comapBd frameA.H 1 (∑ z,L z*U z))
        (comapBd frameA.H (1+k₀) (∑ z,L z * ∑ κ,adjTop (PrA.good κ)*(PrA.cardBd3 κ).val E (𝓛.sm127 z))))
    (δ:mat398 𝓛) (xl ofRealMulVec:𝓛.srMvP) :
    CoreH (2*k₀/2^frameA.s) (comapBd frameA.H 1 (range5 h*U (valSr27 δ xl ofRealMulVec))) (comapBd frameA.H (1+k₀)
      (range5 h*PrA.natDeg (unifEqRoot δ) (fun _ z a b => 𝓛.oneLeVal (sm98 E) z*adjTop (a = b)) xl ofRealMulVec)):= by
  have h1:= H (fun z => adjTop (z = valSr27 δ xl ofRealMulVec)*range5 h) (fun z => (SignExacts.adjTop _).epA.mul (range29 h)) (by
    rw [Fintype.sum_eq_single (valSr27 δ xl ofRealMulVec) fun z hz => by simp [hz]]
    simpa using powBd145 (rangeLePow frameA.valuePos_26 h) n.c1)
  simp only [mul_assoc,sum4] at h1
  have hl:= valSr9 δ xl ofRealMulVec 0
  have hr:= valSr9 δ xl ofRealMulVec 1
  simp only [ite_true,one_ne_zero,ite_false] at hl hr
  rw [goodEqInr PrA hψ n.cells,sm57] at h1
  change CoreH _ _ (comapBd _ _ (_*PrA.natDeg _ _ (𝓛.mulReal 0 _) (𝓛.mulReal 1 _))) at h1
  rwa [hl,hr] at h1
end
open PrP11 in
/-- 构造False所需见证 -/
theorem midCells {𝓛:MatSrc} {V:Val.{0}} {frameA:Frame} {p:AddBoxD} {y k₀ k₁ r h h₀ x act13 c₁ c m toSm3 g m₁ m₃ b w modularFormEta:ℕ}
    (n:ValCells 𝓛 V frameA p y k₀ k₁ r h h₀ x act13 c₁ c m toSm3 g m₁ m₃ b w modularFormEta) {E:(𝓛.sm38 → F) → sm3} (hψ:𝓛.InjInl)
    (hn:𝓛.MatSm2 act13) (hE: ∀ z,idealEqLog frameA.D (E z) ≤ 2^toSm3 ∧ CoeffSupp 0 (1+k₀) (E z))
    (dualNum2: ∀ f:(zMod 𝓛.T → 𝓛.valSr → F) → sm3, @sa7 Val.aevalEqZero_2.{0} _ _ y f →
      ∃ PrA:GoodSrc 𝓛 x, ∀ L:(zMod 𝓛.T → 𝓛.valSr → F) → sm3,(∀ z,CoeffSupp 0 1 (L z)) → ∑ z,idealEqLog frameA.D (L z) ≤ 2^c₁ →
        CoreH (2*k₀/2^frameA.s) (comapBd frameA.H 1 (∑ z,L z*f z))
          (comapBd frameA.H (1+k₀) (∑ z,L z * ∑ κ,adjTop (PrA.good κ)*(PrA.cardBd3 κ).val E (𝓛.sm127 z))))
    (cells: ∀ j:Fin (𝓛.H+1),
      MidEnd frameA 𝓛 E h (1+k₀+j*k₁) k₁ c m (1+k₀+(𝓛.H+1)*k₁+1) r p):False:= by
  choose mid hIsGtOne hmid shift6 using cells
  have hj: ∀ (j:Fin (𝓛.H+1)) (k:ℕ),j*k+k ≤ (𝓛.H+1)*k:= fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr:= n.hr
  choose sm39 hB hNatLeN3 sm706 using fun j:Fin (𝓛.H+1) =>
    (shift6 j (1+k₀+(𝓛.H+1)*k₁+1+j*p.epA) (by omega) (by have:= hj j p.epA; omega)).mvPId6 𝓛.saValSr n.faces
  obtain ⟨U,hU,hδ⟩:= n.valEqSm hψ hn hB
  obtain ⟨PrA,pr32⟩:= dualNum2 U hU
  obtain ⟨δ,hδ⟩:= hδ PrA
  have g1:= n.g1
  have hCardBd3:= n.hCardBd3
  have hFrameBd2:= n.hFrameBd2
  have hFrameLeH:= n.hFrameLeH
  rw [add_mul] at g1 hFrameBd2
  have hPowEqLeOfAddLeLeft:m*2^𝓛.T+p.cm*2^𝓛.T ≤ m₃:= le_of_add_le_left (le_of_add_le_left hFrameBd2)
  have hΓ:card 𝓛.sa8 ≤ 2^g:= card55.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS:card 𝓛.srMvP ≤ 2^g:= card56.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh:(𝓛.H+3)*(g+m₃)+m₃+frameA.s ≤ h:= by
    rw [show 𝓛.H+4 = 𝓛.H+3+1 from rfl,add_mul (𝓛.H+3)] at hFrameLeH; omega
  have hFrame18: ∀ j z (a b:zMod 𝓛.T → 𝓛.saValSr → F),idealEqLog frameA.D (mid j z*adjTop (a = b)) ≤ 2^m₃:= fun j z a b =>
    mulLePow22 (powBd145 (hmid j z).1 (by omega)) (SignExacts.adjTop _)
  have hMidId2: ∀ j z (a b:zMod 𝓛.T → 𝓛.saValSr → F),CoeffSupp 0 (1+k₀+j.1*k₁+k₁) (mid j z*adjTop (a = b)) :=
    fun j z a b => (hmid j z).2.mul (SignExacts.adjTop _).epA
  have hFrameGt:= frameGt3 PrA (unifEqRoot δ) h (r:= r) (fun j => frameGtMul (hIsGtOne j)) (by omega) (by omega)
    (fun j z a b => (smAux273 (fun z => (hE z).2) z).mul (SignExacts.adjTop _).epA) hMidId2
    (fun j z a b => mulLePow22 (powBd145 (smLeCard2 (fun z => (hE z).1) z) (by omega)) (SignExacts.adjTop _))
    (fun j z a b => powBd145 (hFrame18 j z a b) (by omega)) (by omega) hΓ hS n.hAddLeC
  have pure:= coreFrame PrA (unifEqRoot δ) h (i:= 1+k₀+(𝓛.H+1)*k₁) (by omega)
    (fun j z a b => (hMidId2 j z a b).mono le_rfl (by have:= hj j k₁; omega)) hFrame18 (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have hFrameGt2:= frameGt3 PrA (unifEqRoot δ) h (r:= r) (fun j => sm706 j ((𝓛.H+3)*(g+m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (hMidId2 j z a b).mono le_rfl (by have:= hj j k₁; omega)) (fun j z a b => (hNatLeN3 j _).2) hFrame18
    (fun j z a b => powBd145 (hNatLeN3 j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at hFrameGt2
  obtain ⟨A,hA,ha,hc⟩:= rankLeCore (r:= r) (fun xl ofRealMulVec => hδ xl ofRealMulVec ▸ n.split hψ pr32 δ xl ofRealMulVec) hFrameGt pure hFrameGt2
    (by omega)
  refine accAcc (R:= 4*r*(2*(frameA.D*h)+1)^r*card 𝓛.sa8) card56 A (hA.trans ?_) ha hc n.acc
    (card55 (𝓛:= 𝓛) ▸ n.mvP4)
  have hk:(((𝓛.H+1)*k₁:ℕ):ℝ)+((𝓛.H+1)*p.epA:ℕ) ≤ 2*r:= by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring
end
end APF.DCB
end

/- P.M33067 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 规定FrameElim的结构 -/
structure FrameElim where
  (a e K n₀ cp:ℕ)
/-- 规定PreD的结构 -/
structure PreD where
  (e' x C C₂ C₃ n₀ β K:ℕ)
/-- 规定PowSqLe的结构 -/
structure PowSqLe where
  (T' l H π b q ratFuncSubmodule MatHyp mat10 k₀ W₀ T₂ l₂ y:ℕ)
  (I₁ Co MatrixSubmoduleMvPolynomialCondition no γ₁ mvP119 σ₁ q₁ I₂ Ci log4 sr24 γ₂ hAddE σ₂ σ₃:ℕ)
  (D₁ D s Δ h h₀ log3 logH2 log6 logH5 Λ sm29 x₂ d kkA W₃:ℕ)
  (v₀ v lam z kt C₀ C₀' n ptSm c₁ c c₂ g m₁ m₃ bbA w modularFormEta:ℕ)
  valuePos_26:0 < D
namespace PowSqLe
variable (k:FrameElim) (k4:PreD) (P:PowSqLe)
/-- 取T为P.T'+(P.l+1) -/
abbrev T:= P.T'+(P.l+1)
/-- 定义TwoNeg -/
abbrev TwoNeg:= Fin P.W₀ × zMod (P.T₂+P.l₂)
/-- 由Lst构造lstMvP -/
abbrev lstMvP:= Lst (k.a*P.I₁+1) (k.a*P.I₁+1) P.γ₁ P.mvP119 (P.l+1) (0+k.a+1)
/-- 由lstFac构造lst -/
abbrev lst:= lstFac (k.a*P.I₁+1) (k.a*P.I₁+1)
/-- 由P.lstMvP构造lstLst -/
abbrev lstLst:= P.lstMvP k ⊕ P.lst k × zMod (P.l+1)
/-- 取α为0+k.K*P.no -/
abbrev α:= 0+k.K*P.no
/-- 由Lst构造lst2 -/
abbrev lst2:= Lst (k.a*P.I₂+1) (k.a*P.I₂+1) P.γ₂ P.hAddE P.l₂ (P.α k+k.a+1) ⊕
  lstFac (k.a*P.I₂+1) (k.a*P.I₂+1) × zMod P.l₂
/-- 以P.T'为首项构造matLst -/
abbrev matLst (ε:zMod P.T' × zMod (P.l+1) ≃+ zMod P.T)
    (ψ:(zMod P.T × Fin (P.H+1) × Fin P.π → Fin P.b → F) → zMod P.T × Fin (P.H+1) × Fin P.π →
      zMod P.T × (Fin (P.H+1) × Fin P.π ⊕ Fin P.ratFuncSubmodule))
    (cn:Fin (P.H+1) × Fin P.π ⊕ Fin P.MatHyp × Bool ⊕ Fin P.mat10 ↪ zMod P.T):MatSrc :=
  ⟨P.T',P.l,P.T,P.H,P.π,P.b,P.ratFuncSubmodule,P.MatHyp,P.mat10,P.k₀,ε,P.TwoNeg,P.lstMvP k,P.lst k,ψ,cn⟩
/-- 取i₁为1+k.e*P.I₁ -/
def i₁:= 1+k.e*P.I₁
/-- 取k₁为k.e*P.I₂+1 -/
def k₁:= k.e*P.I₂+1
/-- 用和定义frameFrame -/
def frameFrame:= P.i₁ k+(P.H+1)*P.k₁ k
/-- 组合Frame数据得到frameA -/
def frameA:Frame:= ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.log3 else if j < P.frameFrame k then P.logH2 else P.h,
  P.D,P.s,P.Δ,P.valuePos_26⟩
/-- 取n₁为(0+3)^2*P.y*2^P.T' -/
def n₁:= (0+3)^2*P.y*2^P.T'
/-- 用积定义y₂ -/
def y₂:= (k.a*P.I₁+2)*2^(k.a*P.I₁+1)*P.γ₁*(k.K*2^(P.l+1)*logAbs (2^(P.l+1))*P.q₁^50)
/-- 用积定义preA -/
def preA:= (k.a*P.I₁+2)*2^(k.a*P.I₁+1)*P.γ₁ *
  ((0+k.a+1)*2^(P.l+1)+2*(k.K*2^(P.l+1)*logAbs (2^(P.l+1))))
/-- 用积定义n₂ -/
def n₂:= (P.α k+3)^2*P.y₂ k*2^P.T₂
/-- 用积定义liH -/
def liH:= 2^(k.a*P.I₂)*P.n₂ k
/-- 用积定义liCond2 -/
def liCond2:= (k.a*P.I₂+2)*2^(k.a*P.I₂+1)*P.γ₂ *
  ((P.α k+k.a+1)*2^P.l₂+2*(k.K*2^P.l₂*logAbs (2^P.l₂)))
/-- 用和定义q₂ -/
def q₂:= 10^5+4*2^(k.a*P.I₂+1)*P.γ₂+P.hAddE+(P.α k+k.a+1)*(P.l₂+(k.a*P.I₂+1))
/-- 取值为cond b P.logH5 P.log6 -/
def liA (b:Bool):= cond b P.logH5 P.log6
/-- 用积定义cardSm -/
def cardSm:= 2^(P.T₂+P.l₂)*card (P.lstLst k)
/-- 用和定义logLeRk2 -/
def logLeRk2 (b:Bool):= 2*P.liA b*2^(k.a*P.I₂+1)*(P.q₂ k+3*P.Λ)^1020+P.liH k +
  10^6*(P.liA b*card (P.lst2 k)+P.cardSm k+1)*(P.Λ+P.l₂+1)^3
/-- 用和定义smMvP -/
def smMvP:= P.W₀*P.log6+P.sm29*P.logH5
/-- 用积定义mvP9 -/
def mvP9:= card P.TwoNeg*card (P.lst k)*2^(P.l+1)
/-- 以0为首项构造p₁ -/
def p₁:AddBoxD:= ⟨0,0,P.mvP9 k,0,P.mvP9 k⟩
/-- 以k.e*P.I₂为首项构造p₂ -/
def p₂:AddBoxD:= ⟨k.e*P.I₂,0,10^6*(P.W₀*(P.logLeRk2 k false+P.log6*card (P.lst2 k)+P.liH k+(k.e*P.I₂+1)*P.T) +
    P.sm29*(P.logLeRk2 k true+P.logH5*card (P.lst2 k)+P.liH k+P.cardSm k)+(k.e*P.I₂+1)*P.T^2)+2*P.x₂*P.T^4,
  P.x₂*P.T^2,P.W₀*(P.liH k+P.log6*card (P.lst2 k)+3*P.T) +
    P.sm29*(P.liH k+P.cardSm k+P.logH5*card (P.lst2 k)+3*P.T)⟩
/-- 以1为首项构造p₃ -/
def p₃:AddBoxD:= ⟨1,P.smMvP*P.kkA,10*(P.smMvP*P.kkA+1),0,P.smMvP*P.kkA+1⟩
/-- 用和定义pre -/
def pre:AddBoxD:= P.p₁ k+(P.p₂ k+P.p₃)
/-- 取srA为Nat.log 2 P.T+1 -/
def srA:= Nat.log 2 P.T+1
/-- 用和定义sm41 -/
def sm41 (u:ℕ):AddBoxD:= cA2 k4.C₂ k4.K P.srA P.v u+⟨0,0,0,P.v/u*(P.T+P.T+P.T)^11,0⟩
/-- 取lamSm为P.liH k+P.cardSm k -/
def lamSm:= P.liH k+P.cardSm k
/-- 以P.lam为首项构造cbA -/
def cbA:AddBoxD:= ⟨P.lam,P.z^2*P.lam*k4.K*P.v,P.z^2*P.lam*k4.K*P.v*(P.kt+1)^2,0,
  P.z^2*P.lam*P.v⟩
/-- 用和定义powInj -/
def powInj:AddBoxD:= P.sm41 k4 (2^(P.l+1))+(P.sm41 k4 (P.lamSm k)+P.cbA k4)
/-- 用和定义p -/
def p:AddBoxD:= P.powInj k k4+⟨0,(P.pre k).S+(P.pre k).cm,(P.pre k).s+(P.pre k).S,(P.pre k).α,0⟩
/-- 用和定义r -/
def r:= P.frameFrame k+1+(P.H+1)*(P.p k k4).epA
/-- 用mprA定义VsA -/
abbrev VsA (φ:(Fin (8*P.n+8) → F) → SignType × ℤ):Val.{0} :=
  (Val.valA6 (P.frameFrame k+1) ((P.H+1)*(P.p k k4).epA) φ).mprA (Val.valA6 0 (P.frameFrame k+1) (signType_6 P.d))
end PowSqLe
/-- 要求BindD含onePow及powBd -/
structure BindD (k:FrameElim) (k4:PreD) (P:PowSqLe):Prop where
  onePow:1 ≤ P.I₁
  powBd:0+3 ≤ 2^P.I₁
  oneBd:1 ≤ P.Co
  mulBd4:k.K*P.Co ≤ P.MatrixSubmoduleMvPolynomialCondition
  powBd18:k.n₀*(P.Co+P.MatrixSubmoduleMvPolynomialCondition)^3 ≤ P.no
  powDvd2:P.no ∣ 2^(P.l+1)
  mulLePow13:k.K*P.no ≤ 2^(P.l+1)
  addBd44:k.K*(P.Co+P.MatrixSubmoduleMvPolynomialCondition)*P.no ≤ P.D₁
  oneBd53:1 ≤ P.γ₁
  powBd69:P.γ₁ ≤ 2^P.I₁
  addLtMvP:6561+k.a*P.I₁ < 2^P.mvP119
  powBd122:2^(k.a*P.I₁+1)*P.γ₁ ≤ 2^(P.l+1)
  mvPBd5:6561+k.a*P.I₁+P.mvP119 ≤ P.q₁
  addBd84:0+k.a+1000 ≤ P.q₁
  addBd77:P.l+1 ≤ P.q₁
  matBd31:2^(P.l+1)*((P.H+1)*P.π+P.mat10) ≤ P.y
  powBd152:(0+3)^2*P.y*2^(k.a*P.I₁) ≤ 2^P.T'
  powBd147:2^(k.a*P.I₁)*P.σ₁ ≤ P.n₁
  powBd130:P.c₁+1*(2^(k.a*P.I₁)*P.n₁)*(4*(k.K*2^(P.l+1)*logAbs (2^(P.l+1)))+3)+P.s ≤ P.log3
  small2:(signType4 k.K P.Co P.MatrixSubmoduleMvPolynomialCondition (P.l+1)).SignVec P.log3 (1*(2^(k.a*P.I₁)*P.n₁)) P.σ₁
  matLeCard3:2*(k.a*(P.I₁+2)*P.n₁+P.γ₁*(2^(P.l+1)*((P.H+1)*P.π+P.mat10)*2^P.T')) ≤
    2^P.T*((P.H+1)*card P.TwoNeg)*(2^(k.a*P.I₁+1)*P.γ₁)
  y1A:1 ≤ P.y
  D0Aux:0 < P.D₁
  D1:P.D₁ ≤ P.D
  hH:P.h ≤ P.log3
  HH:P.log3 ≤ P.logH2
  l1:0 < P.q
  l2A:P.q*(P.H+1)*2^(P.T/2+3) ≤ (P.H+1)*P.π
  expLeNorm:(P.H+1)*P.π+P.MatHyp*2+P.mat10 ≤ 2^P.T
  logLeMul:k.cp*(Nat.log 2 P.q+1)*(P.H+1)*((P.H+1)*P.π) ≤ P.q*P.ratFuncSubmodule
  addBd3:P.ratFuncSubmodule ≤ (P.H+1)*P.π
  addLePow2:P.H+1 ≤ 2^P.b
  pSCardLe:P.b ≤ P.T
  pSL:10^8 ≤ P.T
  b1A:2^(k.a*P.I₁)*P.n₁ ≤ P.k₀*2^P.T
  b2A:k.a*P.n₁ ≤ 2^P.I₁*(P.MatHyp*2^P.T)
  b3A:card (P.lst k) ≤ 2^P.T
  b4A:(P.k₀+k.e*P.I₁+P.MatHyp+P.mat10+(P.H+1)*(P.π+card P.TwoNeg *
      (2^(k.a*P.I₁+1)+card (P.lstMvP k)+card (P.lst k))+1))*(10^5+4*2^(k.a*P.I₁+1)*P.γ₁+P.mvP119 +
      (0+k.a+1)*(P.l+1+(k.a*P.I₁+1))+10*P.T)^1030 ≤ P.ptSm
  ptLePow:P.ptSm ≤ 2^P.T
  i1A:1 ≤ P.I₂
  i2A:P.α k+3 ≤ 2^P.I₂
  i3A:1 ≤ P.Ci
  i4A:k.K*P.Ci ≤ P.log4
  powBd12:k.n₀*(P.Ci+P.log4)^3 ≤ P.sr24
  powDvd:P.sr24 ∣ 2^P.l₂
  mulLePow6:k.K*P.sr24 ≤ 2^P.l₂
  addBd23:k.K*(P.Ci+P.log4)*P.sr24 ≤ P.D₁
  oneBd24:1 ≤ P.γ₂
  powBd48:P.γ₂ ≤ 2^P.I₂
  powBd4:6561+2*(k.e*P.I₁)*(4*4^P.α k)+k.a*P.I₂ < 2^P.hAddE
  oneBd20:1 ≤ P.y₂ k
  cardBd23:card (P.lstLst k) ≤ P.y₂ k
  powBd110:(P.α k+3)^2*P.y₂ k*2^(k.a*P.I₂) ≤ 2^P.T₂
  powBd102:2^(k.a*P.I₂)*P.σ₃ ≤ P.n₂ k
  powBd98:P.c₂+P.W₀*2^P.T*P.liH k*(4*(k.K*2^P.l₂*logAbs (2^P.l₂))+3)+P.s ≤ P.logH2
  smallAux:(signType4 k.K P.Ci P.log4 P.l₂).SignVec P.logH2 (P.W₀*2^P.T*P.liH k) P.σ₂
  cardLePow8:2*(k.a*(P.I₂+2)*P.n₂ k+P.γ₂*(card (P.lstLst k)*2^P.T₂)) ≤ P.log6*(2^(k.a*P.I₂+1)*P.γ₂)
  powBdA119:16*k.a*2^(k.a*P.I₂)*P.n₂ k ≤ P.logH5*2^(k.a*P.I₂+1)
  liLePow: ∀ b,2*(P.liA b*(2^(k.a*P.I₂+1)+card (P.lst2 k))+P.cardSm k+1) ≤ 2^P.Λ
  powStrictBd6:P.liH k < 2^P.Λ
  powBd109:P.q₂ k ≤ 2^P.Λ
  mulLeSm:2*(k.e*P.I₂)*P.σ₂ ≤ P.σ₃*(P.sm29*2^P.T)
  smBd16:(P.W₀+P.sm29+1)*P.T^5 ≤ P.x₂
  powBd129:P.x₂ ≤ 2^P.T
  mulLePow23:P.W₀*P.liH k ≤ 2^P.T
  mvPBd8:P.c+P.mvP9 k*2^P.T ≤ P.c₂
  d1:P.D₁*P.liCond2 k+P.liCond2 k < 2^P.d
  d2:2^P.d ≤ P.D
  d3:card (P.lst2 k)+(P.frameFrame k+1)*(P.d+1)+3 ≤ P.kkA
  mulLePow:2*P.smMvP ≤ P.W₃*2^(2*P.kkA)
  val8:P.c+(P.mvP9 k+(P.p₂ k).S)*2^P.T+2*(P.smMvP*P.kkA+1)*2^P.T+P.s ≤ P.logH2
  x1:1 ≤ P.C₀
  x2Aux:32*(k4.x+1+1)*(P.C₀+k4.β) ≤ P.C₀'
  powBdA2:k4.n₀*(P.C₀+P.C₀')^3 ≤ P.n
  powBd8:P.Δ ≤ P.v₀*2^P.T
  valPos6:0 < P.n
  powBdBdLe:P.n ≤ P.T
  mulLePow7:256*k4.C*P.h ≤ P.C₀*P.v₀*2^P.T
  powBd43:512*k4.C^2 ≤ P.C₀
  powBd63:256*k4.C^2*(k4.x+2)*(P.C₀+k4.β) ≤ P.C₀'
  addBd49:(P.C₀+P.C₀'+k4.β)*P.n ≤ P.D
  powBd88:(P.T+P.T+P.T)^k4.C₂ ≤ 2^(P.l+1)
  cardBd24:(card P.TwoNeg*card (P.lst k)+(P.π+(P.ratFuncSubmodule+(P.MatHyp*2+P.mat10))))*2^(P.l+1) ≤ P.v
  powBd93:2^(3*P.T/4+k4.C₂)*2^(P.l+1) ≤ P.v
  mulBd31:k4.C₂*P.v₀ ≤ P.v
  mulLePow18:k4.C₂*P.v ≤ 2^P.T
  powLeSm:(P.T+P.T+P.T)^k4.C₂ ≤ P.lamSm k
  smBd12:(P.W₀+P.sm29)*P.lamSm k ≤ P.v
  lamSmBd:2^(3*P.T/4+k4.C₂)*P.lamSm k ≤ P.v
  logLamLe2:P.kkA ≤ P.T
  powBd106:P.kkA^2 ≤ P.z^k4.e'
  logLamLe:k4.C₃ ≤ P.z
  logLeLam:(Nat.log 2 P.T+2)^k4.C₃ ≤ P.lam
  logBd56:k4.C₃*(P.n+(Nat.log 2 P.T+2)^2) ≤ P.kt
  powBd111:P.W₃*2^(2*P.kkA)*(P.kkA+1) ≤ P.v
  powBd103:2^(P.T/2+2*P.kkA+P.kt)*P.T^k4.C₃ ≤ P.v
  mulBd30:k4.C₃*P.v₀ ≤ P.v
  lamLePow:P.z^2*P.lam*P.v ≤ 2^P.T
  topSetoidLe:2 ≤ P.kkA
  fin: ∀ ε ψ cn φ,(∀ v, |(φ v).2| ≤ (P.D:ℤ)) → ValCells (P.matLst k ε ψ cn) (P.VsA k k4 φ) (P.frameA k) (P.p k k4) P.y (k.e*P.I₁)
    (P.k₁ k) (P.r k k4) P.h P.h₀ P.ptSm (k.cp*P.q^2) P.c₁ P.c ((P.pre k).S+(P.pre k).cm) (P.preA k) P.g P.m₁ P.m₃
    P.bbA P.w P.modularFormEta
end
end APF.DCB
end

/- P.M37059 -/
section
namespace APF.DCB
open LogA
/-- 规定TacticA的结构 -/
structure TacticA where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ wbA w₃ s₁ s₂:ℕ)
/-- 要求ProjVarsCond3含A₁及A₂ -/
structure ProjVarsCond3 (k:FrameElim) (k4:PreD) (P:PowSqLe) (g:TacticA):Prop where
  A₁:k.a*P.I₁ = g.A₁
  A₂:k.a*P.I₂ = g.A₂
  Γ:g.Γ = 464*g.ζ
  I₁:P.I₁ = g.Γ+2*g.ζ
  α₀:g.α₀ = 12*g.A₁+11*g.ζ
  I₂:P.I₂ = g.Γ+2*g.α₀
  l₂:P.l₂ = 1021*(g.A₂+P.I₂)
  τ:g.τ = g.A₂+P.l₂+g.ζ
  l:P.l = 1040*g.τ+k4.C₂*(2*g.τ)
  T₂:P.T₂ = g.A₁+P.I₂+g.A₂+(P.l+1)+g.ζ
  Λ:P.Λ = P.T₂+P.l₂+g.A₁+(P.l+1)+g.A₂+P.I₂+2*g.ζ
  w₀:g.w₀ = g.wbA+g.A₂+P.I₂
  p:g.p = g.w₀+(g.A₁+P.I₂+g.A₂+(P.l+1))+P.l₂+g.A₁
  R:g.R = g.w₀+(g.A₁+(463*g.ζ+2*g.α₀)+g.A₂+(P.l+1))+P.l₂+g.A₁
  Ω:g.Ω = g.p+(P.l+1)
  T':P.T' = g.Ω+g.Γ+g.A₁+g.ζ
  s₁:g.s₁ = g.Γ+g.p+(g.Ω+g.Γ+g.ζ+(P.l+1))
  s₂:g.s₂ = g.wbA+2*g.A₁+P.I₂+2*(P.l+1)+P.T+g.Γ
  b:P.b = 10*g.ζ
  mvP119:P.mvP119 = g.ζ
  hAddE:P.hAddE = 4*P.α k+g.ζ
  q₁:P.q₁ = g.μ
  d:P.d = 2*P.l₂
  w:P.w = 3*P.T
  bbA:P.bbA = P.kt
/-- 要求OrderTactic含阶数及kt -/
structure OrderTactic (k:FrameElim) (k4:PreD) (P:PowSqLe) (g:TacticA):Prop where
  order:10000 ≤ g.ν ∧ 10000*g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10*P.l ≤ g.μ ∧
    g.Ω = 10*P.kkA
  kt:100*g.μ ≤ P.kt ∧ 100*P.kt ≤ P.kkA
  valEqZero23:1000+k.a+k.e+k.K+k.n₀+k.cp+k4.x+k4.C+k4.C₂+k4.C₃+k4.n₀+k4.β+k4.K +
    k4.C₃*(2*g.τ) ≤ g.μ
  ζ:k4.C₃*g.ν ≤ g.ζ
  τ:2*g.τ ≤ k4.e'*g.ζ
  w₃:g.w₃+g.τ+2*P.kkA = g.Ω+4*g.ζ
/-- 要求sm12含μ及z -/
structure sm12 (P:PowSqLe) (g:TacticA):Prop where
  μ:mvP6 g.μ g.ν
  z:Log8 P.z g.ζ
  lam:Log8 P.lam g.ζ
  kkA:Log8 P.kkA g.τ
  H:Log8 (P.H+1) P.b
  π:Log8 P.π g.p
  q:Log8 P.q (22*g.ζ)
  ratFuncSubmodule:Log8 P.ratFuncSubmodule g.R
  MatHyp:Log8 P.MatHyp g.R
  mat10:Log8 P.mat10 g.R
  ptSm:Log8 P.ptSm (g.p+1032*g.τ)
  y:Log8 P.y (g.Γ+g.Ω)
  γ₁:Log8 P.γ₁ g.Γ
  k₀:Log8 P.k₀ (g.A₁+g.Γ+g.p+g.ζ)
  σ₁:Log8 P.σ₁ g.s₁
  Co:Log8 P.Co (2*g.A₁+2*g.ζ)
  MatrixSubmoduleMvPolynomialCondition:Log8 P.MatrixSubmoduleMvPolynomialCondition (4*g.A₁+3*g.ζ)
  no:Log8 P.no (12*g.A₁+10*g.ζ)
  log3:Log8 P.log3 (g.Ω+P.T+g.A₁+g.Γ+g.ζ)
  γ₂:Log8 P.γ₂ P.I₂
  W₀:Log8 P.W₀ g.w₀
  sm29:Log8 P.sm29 g.wbA
  W₃:Log8 P.W₃ g.w₃
  σ₂:Log8 P.σ₂ g.s₂
  σ₃:Log8 P.σ₃ (2*g.A₁+g.Γ+2*(P.l+1)+P.I₂+g.ζ)
  Ci:Log8 P.Ci (3*g.A₂+2*P.I₂+3*g.ζ)
  log4:Log8 P.log4 (6*g.A₂+4*P.I₂+5*g.ζ)
  sr24:Log8 P.sr24 (18*g.A₂+12*P.I₂+16*g.ζ)
  logH2:Log8 P.logH2 (g.Ω+P.T+g.A₂+P.I₂+2*g.ζ)
  log6:Log8 P.log6 (2*g.A₁+2*(P.l+1)+P.I₂+2*g.ζ)
  logH5:Log8 P.logH5 (2*g.A₁+2*(P.l+1)+2*P.I₂+g.A₂+2*g.ζ)
  x₂:Log8 P.x₂ (g.w₀+5*g.τ+g.ζ)
  D₁:Log8 P.D₁ (25*(g.A₂+P.I₂))
  D:Log8 P.D P.d
  v₀:Log8 P.v₀ g.Ω
  v:Log8 P.v (g.Ω+5*g.ζ)
  C₀:Log8 P.C₀ (23*g.ζ)
  C₀':Log8 P.C₀' (24*g.ζ)
  n:Log8 P.n (73*g.ζ)
  kt:Log8 P.kt (74*g.ζ)
  Δ:Log8 P.Δ (g.Ω+P.T)
  m₃:Log8 P.m₃ (g.Ω+P.T+9*g.ζ)
  g':Log8 P.g (g.Ω+P.T+11*g.ζ)
  s:Log8 P.s (g.Ω+P.T+11*g.ζ)
  h₀:Log8 P.h₀ (g.Ω+22*g.ζ)
  c₁:Log8 P.c₁ (g.Ω+P.T+23*g.ζ)
  m₁:Log8 P.m₁ (g.Ω+P.T+g.Γ+2*g.ζ)
  c:Log8 P.c (g.Ω+P.T+g.Γ+13*g.ζ)
  c₂:Log8 P.c₂ (g.Ω+P.T+g.Γ+14*g.ζ)
  modularFormEta:Log8 P.modularFormEta (g.Ω+167*g.ζ)
/-- 要求Choice含lin及sc -/
structure Choice (k:FrameElim) (k4:PreD) (P:PowSqLe) (g:TacticA):Prop where
  lin:ProjVarsCond3 k k4 P g
  sc:OrderTactic k k4 P g
  rkEqSm:sm12 P g
  h:P.h = P.h₀*2^P.T+1
  K:1 ≤ k.K
/-- 要求Flat含Γ及I₁ -/
structure Flat (P:PowSqLe) (g:TacticA):Prop where
  Γ:g.Γ = 464*g.ζ
  I₁:P.I₁ = 466*g.ζ
  α₀:g.α₀ = 12*g.A₁+11*g.ζ
  l₂:P.l₂ = 1021*g.A₂+1021*P.I₂
  T₂:P.T₂ = g.A₁+g.A₂+P.I₂+P.l+g.ζ+1
  Λ:P.Λ = 2*g.A₁+1023*g.A₂+1023*P.I₂+2*P.l+3*g.ζ+2
  w₀:g.w₀ = g.wbA+g.A₂+P.I₂
  p:g.p = g.wbA+2*g.A₁+1023*g.A₂+1023*P.I₂+P.l+1
  R:g.R = g.wbA+26*g.A₁+1023*g.A₂+1022*P.I₂+P.l+485*g.ζ+1
  Ω:g.Ω = g.wbA+2*g.A₁+1023*g.A₂+1023*P.I₂+2*P.l+2
  T':P.T' = g.wbA+3*g.A₁+1023*g.A₂+1023*P.I₂+2*P.l+465*g.ζ+2
  T:P.T = g.wbA+3*g.A₁+1023*g.A₂+1023*P.I₂+3*P.l+465*g.ζ+3
  s₁:g.s₁ = 2*g.wbA+4*g.A₁+2046*g.A₂+2046*P.I₂+4*P.l+929*g.ζ+4
  s₂:g.s₂ = 2*g.wbA+5*g.A₁+1023*g.A₂+1024*P.I₂+5*P.l+929*g.ζ+5
  b:P.b = 10*g.ζ
  mvP119:P.mvP119 = g.ζ
  q₁:P.q₁ = g.μ
  d:P.d = 2042*g.A₂+2042*P.I₂
  bbA:P.bbA = P.kt
  order:10000 ≤ g.ν ∧ 10000*g.ν ≤ g.ζ ∧ 466*g.ζ ≤ g.A₁ ∧ P.I₂ = 24*g.A₁+486*g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022*g.A₂+1021*P.I₂+g.ζ ∧ 1040*g.τ ≤ P.l ∧ 10*P.l ≤ g.μ ∧ 10000*g.μ ≤ P.kkA ∧
    g.wbA+2*g.A₁+1023*g.A₂+1023*P.I₂+2*P.l+2 = 10*P.kkA
/-- 环化简证整数运算得Flat P g -/
theorem Choice.flat {k:FrameElim} {k4:PreD} {P:PowSqLe} {g:TacticA} (h:Choice k k4 P g):Flat P g:= by
  have l:= h.lin
  have Γ:= l.Γ
  have I₁:P.I₁ = 466*g.ζ:= by rw [l.I₁,Γ]; ring
  have I₂:P.I₂ = 24*g.A₁+486*g.ζ:= by rw [l.I₂,l.α₀,Γ]; ring
  have l₂:P.l₂ = 1021*g.A₂+1021*P.I₂:= by rw [l.l₂]; ring
  have Ω:g.Ω = g.wbA+2*g.A₁+1023*g.A₂+1023*P.I₂+2*P.l+2:= by rw [l.Ω,l.p,l.w₀,l₂]; ring
  have T':P.T' = g.wbA+3*g.A₁+1023*g.A₂+1023*P.I₂+2*P.l+465*g.ζ+2:= by rw [l.T',Ω,Γ]; ring
  obtain ⟨onePow,powBd,oneBd,mulBd4,powBd18,powDvd2⟩:= h.sc.order
  obtain ⟨t1,t2⟩:= h.sc.kt
  refine ⟨Γ,I₁,l.α₀,l₂, ?_, ?_,l.w₀, ?_, ?_,Ω,T', ?_, ?_, ?_,l.b,l.mvP119,l.q₁, ?_,l.bbA,onePow,powBd,I₁ ▸ oneBd,I₂,mulBd4,
    ?_,l.l ▸ Nat.le_add_right .., powBd18,by omega,Ω ▸ powDvd2⟩
  · rw [l.T₂]; ring
  · rw [l.Λ,l.T₂,l₂]; ring
  · rw [l.p,l.w₀,l₂]; ring
  · rw [l.R,l.w₀,l₂,l.α₀]; ring
  · rw [PowSqLe.T,T']; ring
  · rw [l.s₁,Ω,l.p,l.w₀,l₂,Γ]; ring
  · rw [l.s₂,PowSqLe.T,T',Γ]; ring
  · rw [l.d,l₂]; ring
  · rw [l.τ,l₂]; ring
end APF.DCB
end

/- P.M20205 -/
section
namespace APF.DCB.Choice
open LogA hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
variable {k:FrameElim} {k4:PreD} {P:PowSqLe} {g:TacticA} (h:Choice k k4 P g)
include h
/-- 参数选择中有mvP6 x g.ν -/
theorem small {x:ℕ} (hx:x ≤ g.μ):mvP6 x g.ν:= h.rkEqSm.μ.lam2 hx
/-- 要求MatDer含a及e -/
structure MatDer (k:FrameElim) (k4:PreD) (P:PowSqLe) (g:TacticA):Prop where
  a:mvP6 k.a g.ν
  e:mvP6 k.e g.ν
  K:mvP6 k.K g.ν
  n₀:mvP6 k.n₀ g.ν
  cp:mvP6 k.cp g.ν
  x:mvP6 k4.x g.ν
  C:mvP6 k4.C g.ν
  C₂:mvP6 k4.C₂ g.ν
  C₃:mvP6 k4.C₃ g.ν
  n₄:mvP6 k4.n₀ g.ν
  β:mvP6 k4.β g.ν
  mvP61:mvP6 k4.K g.ν
  ζ:mvP6 g.ζ g.ν
  τ:mvP6 g.τ g.ν
  I₁:mvP6 P.I₁ g.ν
  I₂:mvP6 P.I₂ g.ν
  l:mvP6 P.l g.ν
  l₂:mvP6 P.l₂ g.ν
  mvP119:mvP6 P.mvP119 g.ν
  q₁:mvP6 P.q₁ g.ν
  d:mvP6 P.d g.ν
  Λ:mvP6 P.Λ g.ν
set_option maxHeartbeats 9000000 in
/-- 把参数次序和展开后的线性关系代入各分量，用 h.small 统一推出以 g.ν 为指数的上界。 -/
theorem small3:MatDer k k4 P g:= by
  have:= h.sc.valEqZero23
  have:= h.flat.Λ; have:= h.flat.I₁; have:= h.flat.l₂; have:= h.flat.d; have:= h.flat.q₁; have:= h.flat.mvP119
  constructor <;> exact h.small (by (have:= h.flat.order; omega))
/-- 参数选择中有idealMvP2 k.K 0 -/
theorem mvPLam4:idealMvP2 k.K 0:= h.K
set_option maxHeartbeats 1200000 in
/-- 由单调性得mvP6 P.T (g.τ+16) -/
theorem mvP158:mvP6 P.T (g.τ+16):= by
  refine mvP6.lam2 (y:= 16*P.kkA) ?_ (by (have:= h.flat.T; have:= h.flat.order; omega))
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | (apply Log8.up; assumption) | exact mvP6.mvPNat _ | apply mvP6.mul
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得idealMvP2 P.T g.τ -/
theorem lamMvP:idealMvP2 P.T g.τ:= by
  exact h.rkEqSm.kkA.lo.lam2 (by (have:= h.flat.T; have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 推出mvP6 (P.T+P.T+P.T) (2*g.τ) -/
theorem mvP331:mvP6 (P.T+P.T+P.T) (2*g.τ):= by
  have:= h.mvP158
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | apply mvP6.add
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得Nat.log 2 P.T+2≤g.μ -/
theorem logBd336:Nat.log 2 P.T+2 ≤ g.μ:= by
  have:= h.mvP158.logBd7
  (have:= h.flat.order; omega)
/-- 推出mvP6 (Nat.log 2 P.T+2) g.ν -/
theorem mvPLog3:mvP6 (Nat.log 2 P.T+2) g.ν:= h.small h.logBd336
/-- 参数选择中有mvP6 P.srA g.ν -/
theorem mvPSr4:mvP6 P.srA g.ν:= h.mvPLog3.lam2 (Nat.le_succ _)
/-- 参数选择中有mvP6 P.H P.b -/
theorem mvP547:mvP6 P.H P.b:= h.rkEqSm.H.up.lam2 (Nat.le_succ _)
set_option maxHeartbeats 1200000 in
/-- 推出mvP6 P.h (g.Ω+P.T+22*g.ζ+1) -/
theorem mvP412:mvP6 P.h (g.Ω+P.T+22*g.ζ+1):= by
  cases h.rkEqSm
  cases h.small3
  rw [h.h]
  apply mvP6.mono
  · repeat' with_reducible first | (apply Log8.up; assumption) | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用aevalIff推出mvP6 -/
theorem mvP579:mvP6 (P.α k) (12*g.A₁+10*g.ζ+2*g.ν):= by
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.aevalIff | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 由单调性得mvP6 P.hAddE g.α₀ -/
theorem mvP609:mvP6 P.hAddE g.α₀:= by
  have:= h.mvP579
  rw [h.lin.hAddE]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.α₀; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算验证mvP6 -/
theorem mvP536:mvP6 (logAbs (2^(P.l+1))) (3*g.ν):= (mvP6.powLeExp3 _).logAbs (h.small (by (have:= h.flat.order; omega)))
set_option maxHeartbeats 1200000 in
/-- 整数运算验证mvP6 -/
theorem mvP533:mvP6 (logAbs (2^P.l₂)) (3*g.ν):= (mvP6.powLeExp3 _).logAbs (h.small (by (have:= h.flat.l₂; have:= h.flat.order; omega)))
omit h in
/-- 化简得card (zMod n)=2^n -/
theorem cardEqPow9 (n:ℕ):card (zMod n) = 2^n:= by simp
set_option maxHeartbeats 1200000 in
/-- 用ackMem推出mvP6 -/
theorem mvPCard5:mvP6 (card (P.lst k)) (g.A₁+3*g.ν):= by
  rw [cardEqPow7 le_rfl]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.I₁; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用aevalIff推出mvP6 -/
theorem mvPCard3:mvP6 (card (P.lstMvP k)) (2*g.A₁+g.Γ+7*g.ν):= by
  refine mvP6.lam2 ?_ (cardLeCardFac le_rfl)
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.aevalIff | exact mvP6.ackMem | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用powLeExp3推出mvP6 -/
theorem mvPCard2:mvP6 (card (P.lstLst k)) (g.A₁+(P.l+1)+4*g.ν):= by
  have:= h.mvPCard5
  have:= h.mvPCard3
  rw [Fintype.card_sum,Fintype.card_prod (P.lst k),cardEqPow9]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.order; omega)
omit h in
/-- 改写验证idealMvP2 -/
theorem card63:idealMvP2 (card (P.lstLst k)) (P.l+1):= by
  rw [Fintype.card_sum,Fintype.card_prod (P.lst k),cardEqPow9,cardEqPow7 le_rfl]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
set_option maxHeartbeats 1200000 in
/-- 用ackMem推出mvP6 -/
theorem mvPCard4:mvP6 (card (P.lst2 k)) (g.A₂+P.l₂+4*g.ν):= by
  rw [Fintype.card_sum,Fintype.card_prod (lstFac _ _),cardEqPow9,cardEqPow7 le_rfl]
  refine mvP6.lam2 ?_ (Nat.add_le_add_right (cardLeCardFac le_rfl) _)
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvP609; have:= h.mvP579
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.α₀; have:= h.flat.l₂; have:= h.lin.A₂; have:= h.flat.order; omega)
/-- 用幂律验证Log8 -/
theorem card49:Log8 (card P.TwoNeg) (g.w₀+P.T₂+P.l₂):= by
  rw [Fintype.card_prod,cardEqPow9,Fintype.card_fin,h.rkEqSm.W₀, ← pow_add,add_assoc]
  rfl
end APF.DCB.Choice
end

/- P.M18624 -/
section
namespace APF.DCB.Choice
open LogA hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
variable {k:FrameElim} {k4:PreD} {P:PowSqLe} {g:TacticA} (h:Choice k k4 P g)
include h
set_option maxHeartbeats 1200000 in
/-- 推出mvP6 P.n₁ (g.Γ+g.p+P.T+g.ν) -/
theorem mvP615:mvP6 P.n₁ (g.Γ+g.p+P.T+g.ν):= by
  unfold PowSqLe.n₁
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  apply mvP6.mono
  · repeat' with_reducible first | (apply Log8.up; assumption) | exact mvP6.aevalIff | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.T'; have:= h.flat.T; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出idealMvP2 P.n₁ (g.Γ+g.p+P.T) -/
theorem unfoldMvP5:idealMvP2 P.n₁ (g.Γ+g.p+P.T):= by
  have:idealMvP2 (0+3) 0:= .aTwoPos (by omega)
  unfold PowSqLe.n₁
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  apply idealMvP2.mono
  · repeat' with_reducible first | assumption | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _ | apply idealMvP2.pow
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.T'; have:= h.flat.T; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用starE推出mvP6 -/
theorem mvP470:mvP6 (P.y₂ k) (g.A₁+g.Γ+(P.l+1)+60*g.ν):= by
  unfold PowSqLe.y₂
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvP536
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用powLeExp3推出idealMvP2 -/
theorem unfoldMvP3:idealMvP2 (P.y₂ k) (g.A₁+g.Γ+(P.l+1)):= by
  have:idealMvP2 (k.a*P.I₁+2) 0:= .aTwoPos (by omega)
  have:idealMvP2 P.q₁ 0:= .aTwoPos (by (have:= h.flat.q₁; have:= h.flat.order; omega))
  have:= idealMvP2.logAbs (2^(P.l+1))
  unfold PowSqLe.y₂
  cases h.rkEqSm
  cases h.small3
  apply idealMvP2.mono
  have:= h.mvPLam4
  · repeat' with_reducible first | assumption | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _ | apply idealMvP2.pow
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用aevalIff推出mvP6 -/
theorem mvP578:mvP6 (P.preA k) (g.A₁+g.Γ+(P.l+1)+10*g.ν):= by
  unfold PowSqLe.preA
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvP536
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.aevalIff | exact mvP6.ackMem | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用mvPNat推出mvP6 -/
theorem mvP539:mvP6 (P.n₂ k) (g.A₁+P.I₂+(P.l+1)+P.T₂):= by
  have:= h.mvP470
  unfold PowSqLe.n₂
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvP579
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.T₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用powLeExp3推出idealMvP2 -/
theorem unfoldMvP4:idealMvP2 (P.n₂ k) (g.A₁+g.Γ+(P.l+1)+P.T₂):= by
  have:= h.unfoldMvP3
  have:idealMvP2 (P.α k+3) 0:= .aTwoPos (by omega)
  unfold PowSqLe.n₂
  apply idealMvP2.mono
  · repeat' with_reducible first | assumption | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _ | apply idealMvP2.pow
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用powLeExp3推出mvP6 -/
theorem mvP640:mvP6 (P.liH k) (g.A₂+g.A₁+P.I₂+(P.l+1)+P.T₂):= by
  have:= h.mvP539
  unfold PowSqLe.liH
  apply mvP6.mono
  · repeat' with_reducible first | assumption | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.T₂; have:= h.lin.A₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用ackMem推出mvP6 -/
theorem mvP672:mvP6 (P.liCond2 k) (g.A₂+P.I₂+g.α₀+P.l₂):= by
  unfold PowSqLe.liCond2
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvP533; have:= h.mvP579
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.α₀; have:= h.flat.l₂; have:= h.lin.A₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用ackMem推出mvP6 -/
theorem mvP585:mvP6 (P.q₂ k) (g.A₂+P.I₂+g.ν):= by
  unfold PowSqLe.q₂
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvP609
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · clear * - h; (have:= h.flat.α₀; have:= h.lin.A₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用powLeExp3推出mvP6 -/
theorem mvPSm:mvP6 (P.cardSm k) (P.T₂+P.l₂+g.A₁+(P.l+1)+4*g.ν):= by
  have:= h.mvPCard2
  unfold PowSqLe.cardSm
  apply mvP6.mono
  · repeat' with_reducible first | assumption | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 由单调性验证mvP6 -/
theorem mvPLamSm:mvP6 (P.lamSm k) (P.T₂+P.l₂+g.A₁+(P.l+1)+5*g.ν):= by
  have:= h.mvPSm
  have:= h.mvP640
  unfold PowSqLe.lamSm
  apply mvP6.mono
  · repeat' with_reducible first | assumption | apply mvP6.add
  · clear * - h; (have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.order; omega)
omit h in
/-- 推出idealMvP2 (P.lamSm k) (P.l+1) -/
theorem lamSubm2:idealMvP2 (P.lamSm k) (P.l+1):= by
  unfold PowSqLe.lamSm PowSqLe.cardSm
  exact card63.lam2 ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_left ..))
set_option maxHeartbeats 1200000 in
/-- 整数运算验证mvP6 -/
theorem mvPSm2:mvP6 (logAbs (P.lamSm k)) (3*g.ν):= h.mvPLamSm.logAbs (h.small (by (have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.order; omega)))
set_option maxHeartbeats 1200000 in
/-- 用ackMem推出mvP6 -/
theorem mvP454:mvP6 (P.logLeRk2 k false) (P.T₂+P.l₂+g.A₁+(P.l+1)+g.ζ+12*g.ν):= by
  have:= h.mvP585; have:= h.mvP640; have:= h.mvPCard4; have:= h.mvPSm
  simp only [PowSqLe.logLeRk2,PowSqLe.liA,Bool.cond_false]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.starE | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · clear * - h; (have:= h.flat.T₂; have:= h.lin.A₂; have:= h.flat.l₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用ackMem推出mvP6 -/
theorem mvP553:mvP6 (P.logLeRk2 k true) (P.T₂+P.l₂+g.A₁+(P.l+1)+g.A₂+P.I₂+g.ζ+12*g.ν):= by
  have:= h.mvP585; have:= h.mvP640; have:= h.mvPCard4; have:= h.mvPSm
  simp only [PowSqLe.logLeRk2,PowSqLe.liA,Bool.cond_true]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.starE | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · clear * - h; (have:= h.flat.T₂; have:= h.lin.A₂; have:= h.flat.l₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 由单调性验证mvP6 -/
theorem mvP301:mvP6 P.smMvP (g.w₀+2*g.A₁+2*(P.l+1)+P.I₂+2*g.ζ+1):= by
  unfold PowSqLe.smMvP
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.w₀; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用powLeExp3推出mvP6 -/
theorem mvP401:mvP6 (P.mvP9 k) (g.Ω+g.ζ+3*g.ν):= by
  have:= h.card49; have:= h.mvPCard5
  unfold PowSqLe.mvP9
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.order; omega)
set_option maxHeartbeats 5200000 in
/-- 推出mvP6 (P.p₂ k).s (g.Ω+3*g.ζ) -/
theorem mvP647:mvP6 (P.p₂ k).s (g.Ω+3*g.ζ):= by
  have:= h.mvP454; have:= h.mvP553
  simp only [PowSqLe.p₂]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvPCard4; have:= h.mvP640; have:= h.mvP158; have:= h.mvPSm
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.starE | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · clear * - h; (have:= h.flat.T₂; have:= h.flat.l₂; have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.order; simp only [← max_add_add_left, ← max_add_add_right,max_le_iff]; omega)
set_option maxHeartbeats 1200000 in
/-- 验证α满足mvP6 -/
theorem mvP620:mvP6 (P.p₂ k).α (g.w₀+8*g.τ):= by
  simp only [PowSqLe.p₂]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvP158
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul | apply mvP6.pow
  · clear * - h; (have:= h.lin.w; cases h.flat; omega)
set_option maxHeartbeats 5200000 in
/-- 推出mvP6 (P.p₂ k).S (g.Ω+3*g.ζ) -/
theorem mvP357:mvP6 (P.p₂ k).S (g.Ω+3*g.ζ):= by
  simp only [PowSqLe.p₂]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvPCard4; have:= h.mvP640; have:= h.mvP158; have:= h.mvPSm
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.T₂; have:= h.flat.l₂; have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.order; simp only [← max_add_add_left, ← max_add_add_right,max_le_iff]; omega)
set_option maxHeartbeats 1200000 in
/-- 推出mvP6 (P.pre k).cm (g.Ω+4*g.ζ) -/
theorem mvPPre:mvP6 (P.pre k).cm (g.Ω+4*g.ζ):= by
  change mvP6 (0+(0+P.smMvP*P.kkA)) _
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP301
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.aevalIff | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出mvP6 (P.pre k).s (g.Ω+4*g.ζ) -/
theorem mvPPre4:mvP6 (P.pre k).s (g.Ω+4*g.ζ):= by
  have:= h.mvP647
  change mvP6 (P.mvP9 k+((P.p₂ k).s+10*(P.smMvP*P.kkA+1))) _
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP301
  have:= h.mvP401
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 验证α满足mvP6 -/
theorem mvPPre3:mvP6 (P.pre k).α (g.w₀+9*g.τ):= by
  have:= h.mvP620
  change mvP6 (0+((P.p₂ k).α+0)) _
  apply mvP6.mono
  · repeat' with_reducible first | assumption | exact mvP6.aevalIff | apply mvP6.add
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出mvP6 (P.pre k).S (g.Ω+4*g.ζ) -/
theorem mvPPre2:mvP6 (P.pre k).S (g.Ω+4*g.ζ):= by
  have:= h.mvP357
  change mvP6 (P.mvP9 k+((P.p₂ k).S+(P.smMvP*P.kkA+1))) _
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP301
  have:= h.mvP401
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出mvP6 (P.p k k4).epA (g.ζ+g.ν) -/
theorem mvP525:mvP6 (P.p k k4).epA (g.ζ+g.ν):= by
  change mvP6 (3*P.srA+0+(3*P.srA+0+P.lam)+0) _
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPSr4
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.aevalIff | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 验证cm满足mvP6 -/
theorem mvP362:mvP6 (P.p k k4).cm (g.Ω+8*g.ζ+2*g.ν):= by
  have:= h.mvPPre2; have:= h.mvPPre; have:= h.mvPSm2
  change mvP6 (k4.C₂*k4.K*P.srA*P.v*logAbs (2^(P.l+1))+0+(k4.C₂*k4.K*P.srA*P.v*logAbs (P.lamSm k)+0 +
    P.z^2*P.lam*k4.K*P.v)+((P.pre k).S+(P.pre k).cm)) _
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPSr4
  have:= h.mvP536
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.aevalIff | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 验证s满足mvP6 -/
theorem mvP364:mvP6 (P.p k k4).s (g.Ω+156*g.ζ+2*g.ν):= by
  have:= h.mvPPre2; have:= h.mvPPre4; have:= h.mvPSm2
  change mvP6 (k4.C₂*k4.K*P.srA*P.v*logAbs (2^(P.l+1))+0+(k4.C₂*k4.K*P.srA*P.v*logAbs (P.lamSm k)+0 +
    P.z^2*P.lam*k4.K*P.v*(P.kt+1)^2)+((P.pre k).s+(P.pre k).S)) _
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPSr4
  have:= h.mvP536
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.aevalIff | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 验证α满足mvP6 -/
theorem mvP318:mvP6 (P.p k k4).α (g.p+12*g.τ):= by
  have:= h.mvPPre3
  have:mvP6 (P.v/2^(P.l+1)) (g.p+5*g.ζ):= (h.rkEqSm.v.up.evalLePow (.powLeExp3 _)).mono (by (have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.order; omega))
  have:mvP6 (P.v/P.lamSm k) (g.p+5*g.ζ):= (h.rkEqSm.v.up.evalLePow lamSubm2).mono (by (have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.order; omega))
  change mvP6 (0+P.v/2^(P.l+1)*(P.T+P.T+P.T)^11+(0+P.v/P.lamSm k*(P.T+P.T+P.T)^11+0) +
    (P.pre k).α) _
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  apply mvP6.mono
  · repeat' with_reducible first | assumption | exact mvP6.aevalIff | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · clear * - h; (have:= h.flat.w₀; have:= h.flat.p; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出mvP6 (P.p k k4).S (g.Ω+9*g.ζ) -/
theorem mvP348:mvP6 (P.p k k4).S (g.Ω+9*g.ζ):= by
  change mvP6 (k4.C₂*P.srA*P.v+0+(k4.C₂*P.srA*P.v+0+P.z^2*P.lam*P.v)+0) _
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPSr4
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.aevalIff | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用ackMem推出mvP6 -/
theorem mvPFrame:mvP6 (P.frameFrame k) (10*g.ζ+3*g.ν):= by
  unfold PowSqLe.frameFrame PowSqLe.i₁ PowSqLe.k₁
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形得mvP6 (P.r k k4) (12*g.ζ) -/
theorem mvP176:mvP6 (P.r k k4) (12*g.ζ):= by
  have:= h.mvPFrame; have:= h.mvP525
  unfold PowSqLe.r
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.b; have:= h.flat.order; omega)
end APF.DCB.Choice
end

/- P.M71162 -/
section
namespace APF.DCB.Choice
open LogA hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
variable {k:FrameElim} {k4:PreD} {P:PowSqLe} {g:TacticA} (h:Choice k k4 P g)
include h
set_option maxHeartbeats 1200000 in
/-- 整数运算得1≤P.I₁ -/
theorem onePow:1 ≤ P.I₁:= by (have:= h.flat.I₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得0+3≤2^P.I₁ -/
theorem powBd:0+3 ≤ 2^P.I₁:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | exact mvP6.aevalIff | exact mvP6.mvPNat _ | apply mvP6.add
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.I₁; have:= h.flat.order; omega)
/-- 参数选择中有1≤P.Co -/
theorem oneBd:1 ≤ P.Co:= h.rkEqSm.Co.lo.aId
set_option maxHeartbeats 1200000 in
/-- 整数运算估计k.K*P.Co的上界 -/
theorem mulBd4:k.K*P.Co ≤ P.MatrixSubmoduleMvPolynomialCondition:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.no控制积 -/
theorem powBd18:k.n₀*(P.Co+P.MatrixSubmoduleMvPolynomialCondition)^3 ≤ P.no:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.no∣2^(P.l+1) -/
theorem powDvd2:P.no ∣ 2^(P.l+1):= by
  rw [h.rkEqSm.no]
  exact pow_dvd_pow _ (by (have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 整数运算得k.K*P.no≤2^(P.l+1) -/
theorem mulLePow13:k.K*P.no ≤ 2^(P.l+1):= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用P.D₁控制乘k.K的积 -/
theorem addBd44:k.K*(P.Co+P.MatrixSubmoduleMvPolynomialCondition)*P.no ≤ P.D₁:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
/-- 参数选择中有1≤P.γ₁ -/
theorem oneBd53:1 ≤ P.γ₁:= h.rkEqSm.γ₁.lo.aId
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.γ₁≤2^P.I₁ -/
theorem powBd69:P.γ₁ ≤ 2^P.I₁:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出6561+k.a*P.I₁<2^P.mvP119 -/
theorem addLtMvP:6561+k.a*P.I₁ < 2^P.mvP119:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply valLtOne13
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.mvP119; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^(P.l+1)控制积 -/
theorem powBd122:2^(k.a*P.I₁+1)*P.γ₁ ≤ 2^(P.l+1):= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption) | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用P.q₁控制和 -/
theorem mvPBd5:6561+k.a*P.I₁+P.mvP119 ≤ P.q₁:= by (have:= h.flat.I₁; have:= h.flat.mvP119; have:= h.flat.q₁; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得0+k.a+1000≤P.q₁ -/
theorem addBd84:0+k.a+1000 ≤ P.q₁:= by
  have:= h.sc.valEqZero23
  (have:= h.flat.q₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.l+1≤P.q₁ -/
theorem addBd77:P.l+1 ≤ P.q₁:= by (have:= h.flat.q₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.y控制积 -/
theorem matBd31:2^(P.l+1)*((P.H+1)*P.π+P.mat10) ≤ P.y:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP547
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.p; have:= h.flat.R; have:= h.flat.Ω; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^P.T'控制积 -/
theorem powBd152:(0+3)^2*P.y*2^(k.a*P.I₁) ≤ 2^P.T':= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption) | exact mvP6.aevalIff | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.flat.Ω; have:= h.flat.T'; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出2^(k.a*P.I₁)*P.σ₁≤P.n₁ -/
theorem powBd147:2^(k.a*P.I₁)*P.σ₁ ≤ P.n₁:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP615
  have:= h.unfoldMvP5
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption) | apply mvP6.mul | exact mvP6.powLeExp3 _
  · with_reducible assumption
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.flat.p; have:= h.flat.T; have:= h.flat.s₁; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.log3控制和 -/
theorem powBd130 :
    P.c₁+1*(2^(k.a*P.I₁)*P.n₁)*(4*(k.K*2^(P.l+1)*logAbs (2^(P.l+1)))+3)+P.s ≤ P.log3:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  have:= h.mvP536
  have:= h.mvP615
  have:= h.unfoldMvP5
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.T; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 由SignVec推得small2 -/
theorem small2:(signType4 k.K P.Co P.MatrixSubmoduleMvPolynomialCondition (P.l+1)).SignVec P.log3 (1*(2^(k.a*P.I₁)*P.n₁)) P.σ₁:= by
  have:idealMvP2 (P.Co*2^(P.l+1)/k.K) (2*g.A₁+2*g.ζ+(P.l+1)-g.ν) :=
    (h.rkEqSm.Co.lo.mul (.powLeExp3 _)).evalLePow h.small3.K h.K (by (have:= h.flat.order; omega))
  have:idealMvP2 (P.MatrixSubmoduleMvPolynomialCondition*2^(P.l+1)/k.K) (4*g.A₁+3*g.ζ+(P.l+1)-g.ν) :=
    (h.rkEqSm.MatrixSubmoduleMvPolynomialCondition.lo.mul (.powLeExp3 _)).evalLePow h.small3.K h.K (by (have:= h.flat.order; omega))
  simp only [AMAlgD.SignVec,signType4]
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  have:= h.mvP615
  have:= h.unfoldMvP5
  constructor <;> (with_reducible apply xLeY; (· repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _); (· repeat' with_reducible first | assumption | (apply Log8.lo; assumption) | apply idealMvP2.mul); (· clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.s₁; have:= h.lin.A₁; have:= h.flat.order; omega)))
set_option maxHeartbeats 1200000 in
/-- 以乘2^P.T的积约束乘2的积 -/
theorem matLeCard3:2*(k.a*(P.I₁+2)*P.n₁+P.γ₁*(2^(P.l+1)*((P.H+1)*P.π+P.mat10)*2^P.T')) ≤
    2^P.T*((P.H+1)*card P.TwoNeg)*(2^(k.a*P.I₁+1)*P.γ₁):= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP547
  have:= h.card49
  have:= h.mvP615
  have:= h.unfoldMvP5
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.p; have:= h.flat.R; have:= h.flat.T'; have:= h.flat.T; have:= h.flat.b; have:= h.lin.A₁; have:= h.flat.order; omega)
/-- 参数选择中有1≤P.y -/
theorem y1A:1 ≤ P.y:= h.rkEqSm.y.lo.aId
/-- 参数选择中P.D₁为正 -/
theorem D0Aux:0 < P.D₁:= h.rkEqSm.D₁.lo.aId
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.D₁≤P.D -/
theorem oneBd21:P.D₁ ≤ P.D:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.d; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.h≤P.log3 -/
theorem smLe:P.h ≤ P.log3:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP412
  with_reducible apply xLeY
  · with_reducible assumption
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.log3≤P.logH2 -/
theorem smAux44:P.log3 ≤ P.logH2:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.order; omega)
/-- 参数选择中P.q为正 -/
theorem expLeY:0 < P.q:= h.rkEqSm.q.lo.aId
set_option maxHeartbeats 1200000 in
/-- 用(P.H+1)*P.π控制乘P.q的积 -/
theorem l2A:P.q*(P.H+1)*2^(P.T/2+3) ≤ (P.H+1)*P.π:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP547
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption) | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul
  · clear * - h; (have:= h.flat.p; have:= h.flat.T; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^P.T控制和 -/
theorem expLeNorm:(P.H+1)*P.π+P.MatHyp*2+P.mat10 ≤ 2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP547
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption) | exact mvP6.starE | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.p; have:= h.flat.R; have:= h.flat.T; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 以乘P.q的积约束乘k.cp的积 -/
theorem logLeMul:k.cp*(Nat.log 2 P.q+1)*(P.H+1)*((P.H+1)*P.π) ≤ P.q*P.ratFuncSubmodule:= by
  have:mvP6 (Nat.log 2 P.q+1) g.ν:= h.small ((Nat.succ_le_succ h.rkEqSm.q.up.logBd7).trans (by (have:= h.flat.order; omega)))
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP547
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul
  · clear * - h; (have:= h.flat.p; have:= h.flat.R; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用(P.H+1)*P.π控制ratFuncSubmodule -/
theorem addBd3:P.ratFuncSubmodule ≤ (P.H+1)*P.π:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP547
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul
  · clear * - h; (have:= h.flat.p; have:= h.flat.R; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.H+1≤2^P.b -/
theorem addLePow2:P.H+1 ≤ 2^P.b:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP547
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.b≤P.T -/
theorem pSCardLe:P.b ≤ P.T:= by (have:= h.flat.T; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形证整数运算得10^8≤P.T -/
theorem pSL:10^8 ≤ P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  with_reducible apply xLeY
  · repeat' with_reducible first | exact mvP6.mvPNat _ | apply mvP6.pow
  · with_reducible assumption
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.k₀*2^P.T控制积 -/
theorem b1A:2^(k.a*P.I₁)*P.n₁ ≤ P.k₀*2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP615
  have:= h.unfoldMvP5
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.flat.p; have:= h.flat.T; have:= h.lin.A₁; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用积控制乘k.a的积 -/
theorem b2A:k.a*P.n₁ ≤ 2^P.I₁*(P.MatHyp*2^P.T):= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP615
  have:= h.unfoldMvP5
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.I₁; have:= h.flat.p; have:= h.flat.R; have:= h.flat.T; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得card (P.lst k)≤2^P.T -/
theorem b3A:card (P.lst k) ≤ 2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvPCard5
  with_reducible apply xLeY
  · with_reducible assumption
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.T; have:= h.flat.order; omega)
set_option maxHeartbeats 6000000 in
/-- 估计消元时的乘积。以 2 为底，先将第一因子限制在指数 g.p + g.τ 内，第二因子在取幂前限制在 g.τ + 40 内。取 1030 次幂后，指数乘上 1030。利用参数次序给出的 41200 ≤ g.τ，合并为 g.p + 1032 * g.τ，正是 P.ptSm 的指数。 -/
theorem b4A:(P.k₀+k.e*P.I₁+P.MatHyp+P.mat10+(P.H+1)*(P.π+card P.TwoNeg *
      (2^(k.a*P.I₁+1)+card (P.lstMvP k)+card (P.lst k))+1)) *
      (10^5+4*2^(k.a*P.I₁+1)*P.γ₁+P.mvP119 +
        (0+k.a+1)*(P.l+1+(k.a*P.I₁+1))+10*P.T)^1030 ≤ P.ptSm:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP547
  have:= h.mvPCard5
  have:= h.mvPCard3
  have:= h.card49
  refine xLeY (mvP6.mul (n:= g.p+g.τ) (m:= 1030*(g.τ+40)) ?_ (mvP6.pow ?_ 1030)) h.rkEqSm.ptSm.lo ?_
  · apply mvP6.mono
    · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
    · clear * - h; have:= h.flat.I₁; have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.p; have:= h.flat.R; have:= h.flat.b; have:= h.lin.A₁; have:= h.flat.Γ; have:= h.flat.order; simp only [← max_add_add_left, ← max_add_add_right,max_le_iff]; (repeat' apply And.intro) <;> omega
  · apply mvP6.mono
    · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.aevalIff | exact mvP6.ackMem | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
    · clear * - h; have:= h.flat.Γ; have:= h.lin.A₁; have:= h.flat.order; simp only [← max_add_add_left, ← max_add_add_right,max_le_iff]; (repeat' apply And.intro) <;> omega
  · have:= h.flat.order; omega
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.ptSm≤2^P.T -/
theorem ptLePow:P.ptSm ≤ 2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.p; have:= h.flat.T; have:= h.flat.order; omega)
end APF.DCB.Choice
end

/- P.M61378 -/
section
namespace APF.DCB.Choice
open LogA hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
variable {k:FrameElim} {k4:PreD} {P:PowSqLe} {g:TacticA} (h:Choice k k4 P g)
include h
section
variable (ε ψ cn)
/-- 用mul推出mvP6 -/
theorem mvPCard9:mvP6 (card (P.matLst k ε ψ cn).matSm) (P.b+g.p):= by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact h.rkEqSm.H.up.mul h.rkEqSm.π.up
set_option maxHeartbeats 1200000 in
/-- 由单调性验证mvP6 -/
theorem mvPCard8:mvP6 (card (P.matLst k ε ψ cn).matSm4) (g.R+2):= by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  change mvP6 (P.ratFuncSubmodule+(P.MatHyp+P.mat10)) _
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | (apply Log8.up; assumption) | apply mvP6.add
  · clear * - h; (have:= h.flat.order; omega)
omit h in
/-- 将card化为积 -/
theorem cardEqPow14:card (P.matLst k ε ψ cn).saValSr = P.H*(P.π*2^P.l):= by simp
set_option maxHeartbeats 1200000 in
/-- 用powLeExp3推出mvP6 -/
theorem mvPCard13:mvP6 (card (P.matLst k ε ψ cn).saValSr) (g.Ω+10*g.ζ):= by
  rw [cardEqPow14]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvP547
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.b; have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用powLeExp3推出idealMvP2 -/
theorem cardLst:idealMvP2 (card (P.matLst k ε ψ cn).saValSr) (g.Ω+9*g.ζ+g.ν):= by
  have:idealMvP2 P.H (P.b-1):= by
    have e:P.H+1 = 2^(P.b-1)*2:= by rw [h.rkEqSm.H, ← pow_succ,Nat.sub_add_cancel (by (have:= h.flat.b; have:= h.flat.order; omega))]
    have:= Nat.two_pow_pos (P.b-1)
    unfold idealMvP2
    omega
  rw [cardEqPow14]
  cases h.rkEqSm
  cases h.small3
  apply idealMvP2.mono
  · repeat' with_reducible first | assumption | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用powLeExp3推出mvP6 -/
theorem mvPCard11:mvP6 (card (P.matLst k ε ψ cn).valSr) (g.Ω+11*g.ζ):= by
  have e:card (P.matLst k ε ψ cn).valSr = 2^(P.l+1)*((P.H+1)*P.π+P.mat10):= by simp
  rw [e]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  · repeat' with_reducible first | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · clear * - h; (have:= h.flat.p; have:= h.flat.R; have:= h.flat.Ω; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用starE推出mvP6 -/
theorem mvPCard6:mvP6 (card (P.matLst k ε ψ cn).Cc) (g.p+2*g.τ):= by
  have e:card (P.matLst k ε ψ cn).Cc = card P.TwoNeg*card (P.lstMvP k) +
      (card P.TwoNeg*card (P.lst k)+(P.π+(P.ratFuncSubmodule+(P.MatHyp*2+P.mat10))))*(2+(P.T+P.T)):= by
    simp only [Fintype.card_sum,Fintype.card_prod P.TwoNeg,Fintype.card_prod (P.matLst k ε ψ cn).ValVal,
      Fintype.card_prod (Fin P.MatHyp),Fintype.card_fin,Fintype.card_bool]
  rw [e]
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvPCard5
  have:= h.mvPCard3
  have:= h.card49
  apply mvP6.mono
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.starE | apply mvP6.add | apply mvP6.mul
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.p; have:= h.flat.R; have:= h.flat.order; omega)
end
omit h in
/-- 推出P.frameFrame k<P.r k k4 -/
theorem frameFrameBd:P.frameFrame k < P.r k k4:= Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)
omit h in
/-- 分类得(P.frameA k).H j=P.h -/
theorem frame9 {j:ℕ} (hj:P.frameFrame k ≤ j):(P.frameA k).H j = P.h:= by
  have:P.i₁ k ≤ P.frameFrame k:= Nat.le_add_right ..
  simp only [PowSqLe.frameA]
  split_ifs <;> omega
set_option maxHeartbeats 1200000 in
/-- 分类得(P.frameA k).H j<2^P.w -/
theorem frameLtPow (j:ℕ):(P.frameA k).H j < 2^P.w:= by
  simp only [PowSqLe.frameA]
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP412
  split_ifs <;> (with_reducible apply valLtOne13; (· repeat' with_reducible first | assumption | (apply Log8.up; assumption)); (· repeat' with_reducible first | exact idealMvP2.powLeExp3 _); (· clear * - h; (have:= h.lin.w; have:= h.flat.Γ; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.order; omega)))
omit h in
/-- 用(2^d:ℕ):ℤ控制绝对值 -/
theorem signLePow (d:ℕ) (v:Fin (d+1) → F): |(signType_6 d v).2| ≤ ((2^d:ℕ):ℤ):= by
  have:(Comp.fldNorm v:ℤ) < 2^(d+1):= by exact_mod_cast Comp.powLt v
  rw [signType_6,abs_le]
  push_cast
  omega
/-- 验证valZeroLe -/
theorem valZeroLe {φ} (hφ: ∀ v, |(φ v).2| ≤ (P.D:ℤ)):(P.VsA k k4 φ).SrLam P.D 0 (P.r k k4) :=
  (Val.valLo hφ (Nat.zero_le _) le_rfl).mprA
    (Val.valLo (fun v => h.rkEqSm.D ▸ signLePow P.d v) le_rfl ((Nat.zero_add _).trans_le frameFrameBd))
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^P.bbA控制积 -/
theorem cardLePow58 (φ):card (P.VsA k k4 φ).mat55*2^(P.VsA k k4 φ).a ≤ 2^P.bbA:= by
  have inlGtEqX:card (P.VsA k k4 φ).mat55 = P.r k k4:= by
    change card (Fin ((P.H+1)*(P.p k k4).epA) ⊕ Fin (P.frameFrame k+1)) = _
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,add_comm,PowSqLe.r]
  refine xLeY ((inlGtEqX ▸ h.mvP176).mul (.powLeExp3 _)) (.powLeExp3 _) ?_
  change 12*g.ζ+(8*P.n+8+(P.d+1)) ≤ _
  rw [h.lin.bbA]
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出mvP6 (P.h/P.D) (g.Ω+P.T) -/
theorem mvP509:mvP6 (P.h/P.D) (g.Ω+P.T):= (h.mvP412.evalLePow h.rkEqSm.D.lo).mono (by (have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.d; have:= h.flat.order; omega))
/-- 推出mvP6 P.bbA (74*g.ζ) -/
theorem mvP518:mvP6 P.bbA (74*g.ζ):= h.lin.bbA ▸ h.rkEqSm.kt.up
set_option maxHeartbeats 1200000 in
/-- 由单调性得mvP6 (2^P.bbA) g.Ω -/
theorem mvP600:mvP6 (2^P.bbA) g.Ω:= (mvP6.powLeExp3 _).mono (by have:= h.sc.kt; (have:= h.flat.Ω; have:= h.flat.bbA; have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 由单调性得mvP6 P.w (g.τ+g.ν) -/
theorem mvP456:mvP6 P.w (g.τ+g.ν):= by
  rw [h.lin.w]
  cases h.rkEqSm
  cases h.small3
  apply mvP6.mono
  have:= h.mvP158
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.mul
  · clear * - h; (have:= h.flat.order; omega)
section
variable (ε ψ cn)
set_option maxHeartbeats 1200000 in
/-- 分情形时估计消元时的乘积。以 2 为底，先将第一因子限制在指数 g.p + g.τ 内，第二因子在取幂前限制在 g.τ + 40 内。取 1030 次幂后，指数乘上 1030。利用参数次序给出的 41200 ≤ g.τ，合并为 g.p + 1032 * g.τ，正是 P.ptSm 的指数。 -/
theorem cardLeSm:(P.k₀+(P.H+1)*(card (P.matLst k ε ψ cn).Cc+1) +
    (k.cp*P.q^2+1)*(card (P.matLst k ε ψ cn).matSm+1))*P.T^5 ≤ P.ptSm:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP547
  have:= h.mvPCard9 ε ψ cn
  have:= h.mvPCard6 ε ψ cn
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.p; have:= h.flat.b; have:= h.flat.order; omega)
/-- 用基数控制S -/
theorem cardBd235:(P.p k k4).S ≤ card (P.matLst k ε ψ cn).saValSr:= xLeY h.mvP348 (h.cardLst ε ψ cn) (by omega)
set_option maxHeartbeats 1200000 in
/-- 用P.modularFormEta控制和 -/
theorem ptSmBd:20*P.ptSm*P.T^4+(P.H+1)*((P.p k k4).s+card (P.matLst k ε ψ cn).saValSr) +
    10^4*2^P.l*((k.cp*P.q^2+P.l+P.H+2)*card (P.matLst k ε ψ cn).matSm +
      (P.l+2)*card (P.matLst k ε ψ cn).matSm4) ≤ P.modularFormEta:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP547
  have:= h.mvPCard9 ε ψ cn
  have:= h.mvPCard8 ε ψ cn
  have:= h.mvPCard13 ε ψ cn
  have:= h.mvP364
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.starE | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · apply Log8.lo; assumption
  · clear * - h; (have:= h.flat.p; have:= h.flat.R; have:= h.flat.b; have:= h.flat.Ω; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^P.w控制和 -/
theorem powBd26:(10^5*(P.modularFormEta+2^P.bbA)*(P.bbA+1)^3+1)*2^(P.bbA+P.T)+P.D < 2^P.w:= by
  have kt:= h.sc.kt
  have:= h.mvP518; have:= h.mvP600
  cases h.rkEqSm
  cases h.small3
  apply valLtOne13
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h kt
    (have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.d; have:= h.flat.bbA; have:= h.lin.w; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.y控制乘10^7的积 -/
theorem argInlEqSm:10^7*(10^5*(P.modularFormEta+2^P.bbA)*(P.bbA+1)^4 +
    P.r k k4*(P.T+P.r k k4+1)*(P.w+P.r k k4+1)+P.h₀+card (P.matLst k ε ψ cn).valSr+P.T) ≤ P.y:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvPCard11 ε ψ cn
  have:= h.mvP518
  have:= h.mvP600
  have:= h.mvP456
  have:= h.mvP176
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · apply Log8.lo; assumption
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.Ω; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用积控制和 -/
theorem ptLeMat:3*P.ptSm*P.T^2+(P.H+1)*(P.p k k4).α+P.T ≤ 2^(P.l+1)*P.mat10:= by
  have:= h.mvP318
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP547
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.p; have:= h.flat.R; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.h/P.D+1≤P.c₁ -/
theorem addBd720:P.h/P.D+1 ≤ P.c₁:= xLeY (h.mvP509.add .ackMem) h.rkEqSm.c₁.lo (by (have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.g控制积 -/
theorem cardBd208:(P.k₀+card (P.matLst k ε ψ cn).matSm4*2^(P.l+1)+card (P.matLst k ε ψ cn).matSm*2^P.l)*2^P.T ≤
    P.g:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvPCard9 ε ψ cn
  have:= h.mvPCard8 ε ψ cn
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.p; have:= h.flat.R; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.m₁控制和 -/
theorem cardBd160:card P.TwoNeg*(card (P.lst k)*2^(P.l+1)+P.preA k)*2^P.T+P.m₃ ≤ P.m₁:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvPCard5
  have:= h.card49
  have:= h.mvP578
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出(P.H+3)*(P.g+P.m₁)≤P.c -/
theorem addBd303:(P.H+3)*(P.g+P.m₁) ≤ P.c:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP547
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.m₃控制和 -/
theorem preBd:((P.pre k).S+(P.pre k).cm+(P.p k k4).cm)*2^P.T+P.h/P.D+1 ≤ P.m₃:= by
  have:= h.mvPPre2; have:= h.mvPPre; have:= h.mvP362; have:= h.mvP509
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出(P.H+4)*(P.g+P.m₃)+P.s≤P.h -/
theorem addBd290:(P.H+4)*(P.g+P.m₃)+P.s ≤ P.h:= by
  have:idealMvP2 P.h (g.Ω+22*g.ζ+P.T):= (h.rkEqSm.h₀.lo.mul (.powLeExp3 _)).lam2 (h.h ▸ Nat.le_succ _)
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP547
  have:= h.mvP412
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · assumption
  · clear * - h; (have:= h.flat.T; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^P.s控制乘64的积 -/
theorem cardLePow42:64*P.r k k4*2^(card (P.matLst k ε ψ cn).matSm*2^P.l*2^P.T) ≤ 2^P.s:= by
  refine xLeY (((mvP6.mvPNat _:mvP6 64 64).mul h.mvP176).mul (.powLeExp3 _)) (.powLeExp3 _) ?_
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvPCard9 ε ψ cn
  have:= h.mvP176
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · apply Log8.lo; assumption
  · clear * - h; (have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.b; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用2^P.Δ控制乘4的积 -/
theorem cardLtPow:4*P.r k k4*(2*(P.D*P.h)+1)^P.r k k4 *
    2^((P.k₀+card (P.matLst k ε ψ cn).matSm4*2^(P.l+1))*2^P.T) *
    (P.h+P.r k k4+card (P.matLst k ε ψ cn).matSm*2^P.l*2^P.T+9) < 2^P.Δ:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP412
  have:= h.mvPCard9 ε ψ cn
  have:= h.mvPCard8 ε ψ cn
  have:= h.mvP456
  have:= h.mvP176
  have range:mvP6 (2*(P.D*P.h)+1) P.w:= by (apply mvP6.mono; (· repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.starE | apply mvP6.add | apply mvP6.mul); (· clear * - h; (have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.d; have:= h.lin.w; have:= h.flat.order; omega)))
  have count:mvP6 (P.h+P.r k k4+card (P.matLst k ε ψ cn).matSm*2^P.l*2^P.T+9) P.w:= by (apply mvP6.mono; (· repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _); (· clear * - h; (have:= h.flat.p; have:= h.flat.Ω; have:= h.flat.b; have:= h.lin.w; have:= h.flat.T; have:= h.flat.order; omega)))
  refine valLtOne13 (((((mvP6.mvPNat _:mvP6 4 4).mul h.mvP176).mul (range.pow _)).mul (.powLeExp3 _)).mul count) (.powLeExp3 _) ?_
  with_reducible apply valLtOne13
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · apply Log8.lo; assumption
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.p; have:= h.flat.R; have:= h.flat.Ω; have:= h.flat.order; omega)
end
set_option maxHeartbeats 1200000 in
/-- 化简证整数运算验证ValCells -/
theorem matFrame (ε ψ cn φ) (hφ: ∀ v, |(φ v).2| ≤ (P.D:ℤ)):ValCells (P.matLst k ε ψ cn) (P.VsA k k4 φ) (P.frameA k) (P.p k k4) P.y
    (k.e*P.I₁) (P.k₁ k) (P.r k k4) P.h P.h₀ P.ptSm (k.cp*P.q^2) P.c₁ P.c ((P.pre k).S+(P.pre k).cm) (P.preA k)
    P.g P.m₁ P.m₃ P.bbA P.w P.modularFormEta where
  hr:= rfl
  hh:= h.h
  H0:= by simp [PowSqLe.frameA]
  H1:= frame9 le_rfl
  H2:= frame9 (Nat.le_sub_one_of_lt frameFrameBd)
  Hw:= h.frameLtPow
  ok:= h.valZeroLe hφ
  b1A:= h.cardLePow58 φ
  b2A:= valLtOne13 (mvP6.starE.mul h.rkEqSm.D.up) (.powLeExp3 _) (by have:= h.sc.kt; (have:= h.flat.d; have:= h.flat.bbA; have:= h.flat.order; omega))
  cells:= h.addLePow2
  pSL:= h.pSL
  trEnd:= h.pSCardLe
  x1:= h.cardLeSm ε ψ cn
  x2Aux:= h.ptLePow
  faces:= h.cardBd235 ε ψ cn
  size:= h.ptSmBd ε ψ cn
  w1A:= h.powBd26
  inlGt:= h.argInlEqSm ε ψ cn
  hPowLeMat:= h.ptLeMat
  c1:= h.addBd720
  g1:= h.cardBd208 ε ψ cn
  hCardBd3:= h.cardBd160
  hAddLeC:= h.addBd303
  hFrameBd2:= h.preBd
  hFrameLeH:= h.addBd290
  acc:= h.cardLePow42 ε ψ cn
  mvP4:= h.cardLtPow ε ψ cn
end APF.DCB.Choice
end

/- P.M55487 -/
section
namespace APF.DCB.Choice
open LogA hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
variable {k:FrameElim} {k4:PreD} {P:PowSqLe} {g:TacticA} (h:Choice k k4 P g)
include h
set_option maxHeartbeats 1200000 in
/-- 整数运算得1≤P.I₂ -/
theorem i1A:1 ≤ P.I₂:= by (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.α k+3≤2^P.I₂ -/
theorem i2A:P.α k+3 ≤ 2^P.I₂:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP579
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.add
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.order; omega)
/-- 参数选择中有1≤P.Ci -/
theorem i3A:1 ≤ P.Ci:= h.rkEqSm.Ci.lo.aId
set_option maxHeartbeats 1200000 in
/-- 整数运算得k.K*P.Ci≤P.log4 -/
theorem i4A:k.K*P.Ci ≤ P.log4:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出k.n₀*(P.Ci+P.log4)^3≤P.sr24 -/
theorem powBd12:k.n₀*(P.Ci+P.log4)^3 ≤ P.sr24:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.sr24∣2^P.l₂ -/
theorem powDvd:P.sr24 ∣ 2^P.l₂:= by
  rw [h.rkEqSm.sr24]
  exact pow_dvd_pow _ (by (have:= h.flat.l₂; have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 整数运算得k.K*P.sr24≤2^P.l₂ -/
theorem mulLePow6:k.K*P.sr24 ≤ 2^P.l₂:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.l₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用P.D₁控制乘k.K的积 -/
theorem addBd23:k.K*(P.Ci+P.log4)*P.sr24 ≤ P.D₁:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
/-- 参数选择中有1≤P.γ₂ -/
theorem oneBd24:1 ≤ P.γ₂:= h.rkEqSm.γ₂.lo.aId
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.γ₂≤2^P.I₂ -/
theorem powBd48:P.γ₂ ≤ 2^P.I₂:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^P.hAddE控制和 -/
theorem powBd4:6561+2*(k.e*P.I₁)*(4*4^P.α k)+k.a*P.I₂ < 2^P.hAddE:= by
  rw [h.lin.hAddE]
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP579
  have:= h.mvP609
  with_reducible apply valLtOne13
  · repeat' with_reducible first | assumption | exact mvP6.starE | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.order; omega)
/-- 参数选择中有1≤P.y₂ k -/
theorem oneBd20:1 ≤ P.y₂ k:= h.unfoldMvP3.aId
set_option maxHeartbeats 1200000 in
/-- 推出card (P.lstLst k)≤P.y₂ k -/
theorem cardBd23:card (P.lstLst k) ≤ P.y₂ k:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPCard2
  have:= h.mvP470
  have:= h.unfoldMvP3
  with_reducible apply xLeY
  · with_reducible assumption
  · with_reducible assumption
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^P.T₂控制积 -/
theorem powBd110:(P.α k+3)^2*P.y₂ k*2^(k.a*P.I₂) ≤ 2^P.T₂:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP579
  have:= h.mvP470
  have:= h.unfoldMvP3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _ | apply mvP6.pow
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.T₂; have:= h.lin.A₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.n₂ k控制积 -/
theorem powBd102:2^(k.a*P.I₂)*P.σ₃ ≤ P.n₂ k:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP539
  have:= h.unfoldMvP4
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption) | apply mvP6.mul | exact mvP6.powLeExp3 _
  · with_reducible assumption
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.T₂; have:= h.lin.A₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.logH2控制和 -/
theorem powBd98:P.c₂+P.W₀*2^P.T*P.liH k*(4*(k.K*2^P.l₂*logAbs (2^P.l₂))+3)+P.s ≤ P.logH2:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP533
  have:= h.mvP640
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 由SignVec推得smallAux -/
theorem smallAux:(signType4 k.K P.Ci P.log4 P.l₂).SignVec P.logH2 (P.W₀*2^P.T*P.liH k) P.σ₂:= by
  have:idealMvP2 (P.Ci*2^P.l₂/k.K) (3*g.A₂+2*P.I₂+3*g.ζ+P.l₂-g.ν) :=
    (h.rkEqSm.Ci.lo.mul (.powLeExp3 _)).evalLePow h.small3.K h.K (by (have:= h.flat.order; omega))
  have:idealMvP2 (P.log4*2^P.l₂/k.K) (6*g.A₂+4*P.I₂+5*g.ζ+P.l₂-g.ν) :=
    (h.rkEqSm.log4.lo.mul (.powLeExp3 _)).evalLePow h.small3.K h.K (by (have:= h.flat.order; omega))
  simp only [AMAlgD.SignVec,signType4]
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLam4
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP640
  constructor <;> (with_reducible apply xLeY; (· repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _); (· repeat' with_reducible first | assumption | (apply Log8.lo; assumption) | apply idealMvP2.mul); (· clear * - h; (have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.s₂; have:= h.flat.order; omega)))
set_option maxHeartbeats 1200000 in
/-- 分情形时用积控制乘2的积 -/
theorem cardLePow8 :
    2*(k.a*(P.I₂+2)*P.n₂ k+P.γ₂*(card (P.lstLst k)*2^P.T₂)) ≤ P.log6*(2^(k.a*P.I₂+1)*P.γ₂):= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPCard2
  have:= h.mvP539
  have:= h.unfoldMvP4
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.T₂; have:= h.lin.A₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用积控制乘16的积 -/
theorem powBdA119:16*k.a*2^(k.a*P.I₂)*P.n₂ k ≤ P.logH5*2^(k.a*P.I₂+1):= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP539
  have:= h.unfoldMvP4
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.T₂; have:= h.lin.A₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^P.Λ控制乘2的积 -/
theorem liLePow: ∀ b,2*(P.liA b*(2^(k.a*P.I₂+1)+card (P.lst2 k))+P.cardSm k+1) ≤ 2^P.Λ:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPCard4
  have:= h.mvPSm
  rintro (_ | _) <;> simp only [PowSqLe.liA,Bool.cond_false,Bool.cond_true] <;> (with_reducible apply xLeY; (· repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _); (· repeat' with_reducible first | exact idealMvP2.powLeExp3 _); (· clear * - h; (have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.Λ; have:= h.lin.A₂; have:= h.flat.order; omega)))
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.liH k<2^P.Λ -/
theorem powStrictBd6:P.liH k < 2^P.Λ:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP640
  with_reducible apply valLtOne13
  · with_reducible assumption
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.T₂; have:= h.flat.Λ; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.q₂ k≤2^P.Λ -/
theorem powBd109:P.q₂ k ≤ 2^P.Λ:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP585
  with_reducible apply xLeY
  · with_reducible assumption
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Λ; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用积控制乘2的积 -/
theorem mulLeSm:2*(k.e*P.I₂)*P.σ₂ ≤ P.σ₃*(P.sm29*2^P.T):= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.starE | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.T; have:= h.flat.s₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.x₂控制积 -/
theorem smBd16:(P.W₀+P.sm29+1)*P.T^5 ≤ P.x₂:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.w₀; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.x₂≤2^P.T -/
theorem powBd129:P.x₂ ≤ 2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.w₀; have:= h.flat.T; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.W₀*P.liH k≤2^P.T -/
theorem mulLePow23:P.W₀*P.liH k ≤ 2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP640
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.T; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出P.c+P.mvP9 k*2^P.T≤P.c₂ -/
theorem mvPBd8:P.c+P.mvP9 k*2^P.T ≤ P.c₂:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP401
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用2^P.d控制和 -/
theorem inrLeCard:P.D₁*P.liCond2 k+P.liCond2 k < 2^P.d:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP672
  with_reducible apply valLtOne13
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.α₀; have:= h.flat.l₂; have:= h.flat.d; have:= h.flat.order; omega)
/-- 参数选择中有2^P.d≤P.D -/
theorem hasGtEval:2^P.d ≤ P.D:= h.rkEqSm.D.lo
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.kkA控制和 -/
theorem mulGtLe:card (P.lst2 k)+(P.frameFrame k+1)*(P.d+1)+3 ≤ P.kkA:= by
  have:= h.mvPFrame
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPCard4
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | exact mvP6.ackMem | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.l₂; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 推出2*P.smMvP≤P.W₃*2^(2*P.kkA) -/
theorem mulLePow:2*P.smMvP ≤ P.W₃*2^(2*P.kkA):= by
  have:= h.sc.w₃
  exact xLeY (mvP6.starE.mul h.mvP301) (h.rkEqSm.W₃.lo.mul (.powLeExp3 _)) (by (have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.logH2控制和 -/
theorem val8:P.c+(P.mvP9 k+(P.p₂ k).S)*2^P.T+2*(P.smMvP*P.kkA+1)*2^P.T+P.s ≤ P.logH2:= by
  have:= h.mvP357
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP301
  have:= h.mvP401
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · apply Log8.lo; assumption
  · clear * - h; (have:= h.flat.Γ; have:= h.flat.w₀; have:= h.flat.T; have:= h.flat.Ω; have:= h.flat.order; omega)
end APF.DCB.Choice
end

/- P.M38830 -/
section
namespace APF.DCB.Choice
open LogA hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
variable {k:FrameElim} {k4:PreD} {P:PowSqLe} {g:TacticA} (h:Choice k k4 P g)
include h
/-- 参数选择中有1≤P.C₀ -/
theorem oneBd62:1 ≤ P.C₀:= h.rkEqSm.C₀.lo.aId
set_option maxHeartbeats 1200000 in
/-- 用P.C₀'控制乘32的积 -/
theorem x2Aux:32*(k4.x+1+1)*(P.C₀+k4.β) ≤ P.C₀':= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.ackMem | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.n控制积 -/
theorem powBdA2:k4.n₀*(P.C₀+P.C₀')^3 ≤ P.n:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.Δ≤P.v₀*2^P.T -/
theorem powBd8:P.Δ ≤ P.v₀*2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.order; omega)
/-- 参数选择中P.n为正 -/
theorem valPos6:0 < P.n:= h.rkEqSm.n.lo.aId
set_option maxHeartbeats 1200000 in
/-- 分情形证整数运算得P.n≤P.T -/
theorem powBdBdLe:P.n ≤ P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption)
  · with_reducible assumption
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用积控制乘256的积 -/
theorem mulLePow7:256*k4.C*P.h ≤ P.C₀*P.v₀*2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvP412
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption) | apply idealMvP2.mul | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得512*k4.C^2≤P.C₀ -/
theorem powBd43:512*k4.C^2 ≤ P.C₀:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | exact mvP6.mvPNat _ | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用P.C₀'控制乘256的积 -/
theorem powBd63:256*k4.C^2*(k4.x+2)*(P.C₀+k4.β) ≤ P.C₀':= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.starE | exact mvP6.mvPNat _ | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.D控制积 -/
theorem addBd49:(P.C₀+P.C₀'+k4.β)*P.n ≤ P.D:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.d; have:= h.flat.order; omega)
/-- 用2^(P.l+1)控制幂 -/
theorem powBd88:(P.T+P.T+P.T)^k4.C₂ ≤ 2^(P.l+1):= xLeY (h.mvP331.pow _) (.powLeExp3 _) (by rw [h.lin.l]; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.v控制积 -/
theorem cardBd24:(card P.TwoNeg*card (P.lst k)+(P.π+(P.ratFuncSubmodule+(P.MatHyp*2+P.mat10))))*2^(P.l+1) ≤ P.v:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPCard5
  have:= h.card49
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | exact mvP6.starE | apply mvP6.add | apply mvP6.mul | exact mvP6.powLeExp3 _
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.p; have:= h.flat.R; have:= h.flat.Ω; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用P.v控制积 -/
theorem powBd93:2^(3*P.T/4+k4.C₂)*2^(P.l+1) ≤ P.v:= by
  have:= h.sc.valEqZero23
  exact xLeY ((mvP6.powLeExp3 _).mul (.powLeExp3 _)) h.rkEqSm.v.lo (by (have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 整数运算得k4.C₂*P.v₀≤P.v -/
theorem mulBd31:k4.C₂*P.v₀ ≤ P.v:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得k4.C₂*P.v≤2^P.T -/
theorem mulLePow18:k4.C₂*P.v ≤ 2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.order; omega)
/-- 用P.lamSm k控制幂 -/
theorem powLeSm:(P.T+P.T+P.T)^k4.C₂ ≤ P.lamSm k:= xLeY (h.mvP331.pow _) lamSubm2 (by rw [h.lin.l]; omega)
set_option maxHeartbeats 1200000 in
/-- 推出(P.W₀+P.sm29)*P.lamSm k≤P.v -/
theorem smBd12:(P.W₀+P.sm29)*P.lamSm k ≤ P.v:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvPLamSm
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.w₀; have:= h.flat.Ω; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用P.v控制积 -/
theorem lamSmBd:2^(3*P.T/4+k4.C₂)*P.lamSm k ≤ P.v:= by
  have:= h.sc.valEqZero23
  exact xLeY ((mvP6.powLeExp3 _).mul h.mvPLamSm) h.rkEqSm.v.lo (by (have:= h.flat.l₂; have:= h.flat.T₂; have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 整数运算得P.kkA≤P.T -/
theorem logLamLe2:P.kkA ≤ P.T:= by (have:= h.flat.T; have:= h.flat.order; omega)
/-- 推出P.kkA^2≤P.z^k4.e' -/
theorem powBd106:P.kkA^2 ≤ P.z^k4.e':= xLeY (h.rkEqSm.kkA.up.pow _) (h.rkEqSm.z.lo.pow _) h.sc.τ
set_option maxHeartbeats 1200000 in
/-- 整数运算得k4.C₃≤P.z -/
theorem logLamLe:k4.C₃ ≤ P.z:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · with_reducible assumption
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
/-- 用P.lam控制幂 -/
theorem logLeLam:(Nat.log 2 P.T+2)^k4.C₃ ≤ P.lam:= xLeY (h.mvPLog3.pow _) h.rkEqSm.lam.lo h.sc.ζ
set_option maxHeartbeats 1200000 in
/-- 分情形时用P.kt控制积 -/
theorem logBd56:k4.C₃*(P.n+(Nat.log 2 P.T+2)^2) ≤ P.kt:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  have:= h.mvPLog3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.add | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 用P.v控制积 -/
theorem powBd111:P.W₃*2^(2*P.kkA)*(P.kkA+1) ≤ P.v:= by
  have:= h.sc.w₃
  exact xLeY ((h.rkEqSm.W₃.up.mul (.powLeExp3 _)).mul (h.rkEqSm.kkA.up.add .ackMem)) h.rkEqSm.v.lo (by (have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 用P.v控制积 -/
theorem powBd103:2^(P.T/2+2*P.kkA+P.kt)*P.T^k4.C₃ ≤ P.v:= by
  have:= h.sc.valEqZero23
  have:= h.sc.kt
  exact xLeY ((mvP6.powLeExp3 _).mul ((h.mvP331.lam2 (by omega)).pow _)) h.rkEqSm.v.lo (by (have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.order; omega))
set_option maxHeartbeats 1200000 in
/-- 整数运算得k4.C₃*P.v₀≤P.v -/
theorem mulBd30:k4.C₃*P.v₀ ≤ P.v:= by
  cases h.rkEqSm
  cases h.small3
  with_reducible apply xLeY
  · repeat' with_reducible first | assumption | (apply Log8.up; assumption) | apply mvP6.mul
  · repeat' with_reducible first | (apply Log8.lo; assumption)
  · clear * - h; (have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 分情形得P.z^2*P.lam*P.v≤2^P.T -/
theorem lamLePow:P.z^2*P.lam*P.v ≤ 2^P.T:= by
  cases h.rkEqSm
  cases h.small3
  have:= h.mvP158
  have:= h.lamMvP
  with_reducible apply xLeY
  · repeat' with_reducible first | (apply Log8.up; assumption) | apply mvP6.mul | apply mvP6.pow
  · repeat' with_reducible first | exact idealMvP2.powLeExp3 _
  · clear * - h; (have:= h.flat.Ω; have:= h.flat.T; have:= h.flat.order; omega)
set_option maxHeartbeats 1200000 in
/-- 整数运算得2≤P.kkA -/
theorem topSetoidLe:2 ≤ P.kkA:= by (have:= h.flat.order; omega)
end APF.DCB.Choice
end

/- P.M04637 -/
section
namespace APF.DCB
open LogA
/-- 推出∃ν,10000≤ν∧c*ν≤2^ν -/
private theorem genEqMap (c:ℕ): ∃ ν,10000 ≤ ν ∧ c*ν ≤ 2^ν:= by
  obtain ⟨b₀,hb⟩:= powGe c 1
  have:= hb (b₀+10000) (Nat.le_add_right ..)
  rw [pow_one] at this
  exact ⟨b₀+10000,Nat.le_add_left .., (Nat.le_add_right ..).trans this⟩
/-- 取值为464+2*(12*(a*466)+11) -/
private def leRight2 (a:ℕ):ℕ:= 464+2*(12*(a*466)+11)
/-- 用和定义leRight -/
private def leRight (a:ℕ):ℕ:= a*leRight2 a+1021*(a*leRight2 a+leRight2 a)+1
/-- 定义mat659 -/
private def mat659 (k:FrameElim) (g:TacticA) (I₁ I₂ l l₂ T₂ T':ℕ):PowSqLe :=
  let T:= T'+(l+1)
  { T',l,T₂,l₂,I₁,I₂
    H:= 2^(10*g.ζ)-1,b:= 10*g.ζ,π:= 2^g.p,q:= 2^(22*g.ζ)
    ratFuncSubmodule:= 2^g.R,MatHyp:= 2^g.R,mat10:= 2^g.R,k₀:= 2^(g.A₁+g.Γ+g.p+g.ζ),W₀:= 2^g.w₀
    y:= 2^(g.Γ+g.Ω),Co:= 2^(2*g.A₁+2*g.ζ),MatrixSubmoduleMvPolynomialCondition:= 2^(4*g.A₁+3*g.ζ)
    no:= 2^(12*g.A₁+10*g.ζ),γ₁:= 2^g.Γ,mvP119:= g.ζ,σ₁:= 2^g.s₁,q₁:= g.μ
    Ci:= 2^(3*g.A₂+2*I₂+3*g.ζ),log4:= 2^(6*g.A₂+4*I₂+5*g.ζ)
    sr24:= 2^(18*g.A₂+12*I₂+16*g.ζ),γ₂:= 2^I₂
    hAddE:= 4*(0+k.K*2^(12*g.A₁+10*g.ζ))+g.ζ
    σ₂:= 2^g.s₂,σ₃:= 2^(2*g.A₁+g.Γ+2*(l+1)+I₂+g.ζ)
    D₁:= 2^(25*(g.A₂+I₂)),D:= 2^(2*l₂),d:= 2*l₂,valuePos_26:= Nat.two_pow_pos _
    s:= 2^(g.Ω+T+11*g.ζ),Δ:= 2^(g.Ω+T),h₀:= 2^(g.Ω+22*g.ζ)
    h:= 2^(g.Ω+22*g.ζ)*2^T+1
    log3:= 2^(g.Ω+T+g.A₁+g.Γ+g.ζ),logH2:= 2^(g.Ω+T+g.A₂+I₂+2*g.ζ)
    log6:= 2^(2*g.A₁+2*(l+1)+I₂+2*g.ζ),logH5:= 2^(2*g.A₁+2*(l+1)+2*I₂+g.A₂+2*g.ζ)
    Λ:= T₂+l₂+g.A₁+(l+1)+g.A₂+I₂+2*g.ζ
    sm29:= 2^g.wbA,x₂:= 2^(g.w₀+5*g.τ+g.ζ),kkA:= 2^g.τ,W₃:= 2^g.w₃
    v₀:= 2^g.Ω,v:= 2^(g.Ω+5*g.ζ),lam:= 2^g.ζ,z:= 2^g.ζ,kt:= 2^(74*g.ζ)
    C₀:= 2^(23*g.ζ),C₀':= 2^(24*g.ζ),n:= 2^(73*g.ζ),ptSm:= 2^(g.p+1032*g.τ)
    c₁:= 2^(g.Ω+T+23*g.ζ),c:= 2^(g.Ω+T+g.Γ+13*g.ζ),c₂:= 2^(g.Ω+T+g.Γ+14*g.ζ)
    g:= 2^(g.Ω+T+11*g.ζ),m₁:= 2^(g.Ω+T+g.Γ+2*g.ζ),m₃:= 2^(g.Ω+T+9*g.ζ)
    bbA:= 2^(74*g.ζ),w:= 3*T,modularFormEta:= 2^(g.Ω+167*g.ζ) }
/-- 用hμ推出sm12 -/
private theorem subOneLePow (k:FrameElim) {g:TacticA} (hμ:mvP6 g.μ g.ν) (I₁ I₂ l l₂ T₂ T':ℕ) :
    sm12 (mat659 k g I₁ I₂ l l₂ T₂ T') g:= by
  constructor
  case μ => exact hμ
  case H => exact Nat.sub_add_cancel Nat.one_le_two_pow
  all_goals rfl
/-- 选取e控制8 -/
theorem matE54 (k:FrameElim) (h1:1 ≤ k.a) (h3:1 ≤ k.K): ∃ e',8 ≤ e' ∧ ∀ k4:PreD,k4.e' = e' →
    ∃ P g,Choice k k4 P g:= by
  refine ⟨2*leRight k.a+8,Nat.le_add_left .., fun k4 he => ?_⟩
  obtain ⟨S,hS⟩: ∃ S,S = 1000+k.a+k.e+k.K+k.n₀+k.cp+k4.x+k4.C+k4.C₂+k4.C₃+k4.n₀+k4.β+k4.K :=
    ⟨_,rfl⟩
  obtain ⟨ν,hValuePos_28,hν⟩:= genEqMap ((10400+20*k4.C₂+2*k4.C₃)*leRight k.a*(10000+k4.C₃)+S)
  obtain ⟨ζ,hζ⟩: ∃ ζ,ζ = (10000+k4.C₃)*ν:= ⟨_,rfl⟩
  have natural46:10000*ν+k4.C₃*ν = ζ:= by rw [hζ,add_mul]
  obtain ⟨A₁,hA₁⟩: ∃ A₁,k.a*(464*ζ+2*ζ) = A₁:= ⟨_,rfl⟩
  obtain ⟨I₂,hI₂⟩: ∃ I₂,I₂ = 464*ζ+2*(12*A₁+11*ζ):= ⟨_,rfl⟩
  obtain ⟨A₂,hA₂⟩: ∃ A₂,k.a*I₂ = A₂:= ⟨_,rfl⟩
  obtain ⟨l₂,hl₂⟩: ∃ l₂,l₂ = 1021*(A₂+I₂):= ⟨_,rfl⟩
  obtain ⟨τ,hτ⟩: ∃ τ,τ = A₂+l₂+ζ:= ⟨_,rfl⟩
  obtain ⟨l,hl⟩: ∃ l,l = 1040*τ+k4.C₂*(2*τ):= ⟨_,rfl⟩
  obtain ⟨μ,hμ⟩: ∃ μ,μ = 10*l+(S+k4.C₃*(2*τ)):= ⟨_,rfl⟩
  have a1:464*ζ+2*ζ ≤ A₁:= hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have a2:I₂ ≤ A₂:= hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have hPow20:τ = leRight k.a*ζ:= by rw [hτ,hl₂, ← hA₂,hI₂, ← hA₁,leRight,leRight2]; ring
  have μν:mvP6 μ ν:= by
    refine le_trans ?_ hν
    calc μ = (10400+20*k4.C₂+2*k4.C₃)*leRight k.a*(10000+k4.C₃)*ν+S:= by rw [hμ,hl,hPow20,hζ]; ring
      _ ≤ _:= by rw [add_mul _ S]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by                omega)) _
  have kt:100*μ ≤ 2^(74*ζ):= xLeY ((mvP6.mvPNat _:mvP6 100 100).mul μν) (.powLeExp3 _) (by omega)
  have kkA:100*2^(74*ζ) ≤ 2^τ:= xLeY ((mvP6.mvPNat _:mvP6 100 100).mul (.powLeExp3 _)) (.powLeExp3 _) (by omega)
  obtain ⟨wbA,hwb⟩: ∃ wbA,wbA+A₂+I₂+(A₁+I₂+A₂+(l+1))+l₂+A₁+(l+1) = 10*2^τ :=
    ⟨10*2^τ-(A₂+I₂+(A₁+I₂+A₂+(l+1))+l₂+A₁+(l+1)),by omega⟩
  obtain ⟨w₃,hw₃⟩: ∃ w₃,w₃+τ+2*2^τ = 10*2^τ+4*ζ:= ⟨8*2^τ+4*ζ-τ,by omega⟩
  let p:= wbA+A₂+I₂+(A₁+I₂+A₂+(l+1))+l₂+A₁
  let T':= p+(l+1)+464*ζ+A₁+ζ
  let g:TacticA :=
    { ν,ζ,μ,τ,A₁,A₂,p,wbA,w₃,Γ:= 464*ζ,Ω:= p+(l+1),α₀:= 12*A₁+11*ζ,w₀:= wbA+A₂+I₂
      R:= wbA+A₂+I₂+(A₁+(463*ζ+2*(12*A₁+11*ζ))+A₂+(l+1))+l₂+A₁
      s₁:= 464*ζ+p+(p+(l+1)+464*ζ+ζ+(l+1))
      s₂:= wbA+2*A₁+I₂+2*(l+1)+(T'+(l+1))+464*ζ }
  refine ⟨mat659 k g (464*ζ+2*ζ) I₂ l l₂ (A₁+I₂+A₂+(l+1)+ζ) T',g, ?_, ?_,subOneLePow k μν .., rfl,h3⟩
  · constructor
    case A₁ => exact hA₁
    case A₂ => exact hA₂
    case I₂ => exact hI₂
    case l₂ => exact hl₂
    case τ => exact hτ
    case l => exact hl
    all_goals rfl
  · refine ⟨⟨hValuePos_28,(Nat.le_add_right ..).trans natural46.le,a1,a2,(Nat.le_add_right ..).trans hμ.ge,hwb⟩,⟨kt,kkA⟩,
      hS ▸ (Nat.le_add_left ..).trans hμ.ge,(Nat.le_add_left ..).trans natural46.le, ?_,
      hw₃.trans (congrArg (· + 4*ζ) hwb.symm)⟩
    change 2*τ ≤ k4.e'*ζ
    rw [he,hPow20, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
end APF.DCB
end

/- P.M44470 -/
section
namespace APF.DCB
/-- 参数选择中有BindD k k4 P -/
private theorem Choice.evalIffEval {k:FrameElim} {k4:PreD} {P:PowSqLe} {g:TacticA} (h:Choice k k4 P g):BindD k k4 P :=
  ⟨h.onePow,h.powBd,h.oneBd,h.mulBd4,h.powBd18,h.powDvd2,h.mulLePow13,h.addBd44,h.oneBd53,h.powBd69,h.addLtMvP,h.powBd122,h.mvPBd5,h.addBd84,h.addBd77,h.matBd31,h.powBd152,
    h.powBd147,h.powBd130,h.small2,h.matLeCard3,h.y1A,h.D0Aux,h.oneBd21,h.smLe,h.smAux44,h.expLeY,h.l2A,h.expLeNorm,h.logLeMul,h.addBd3,h.addLePow2,h.pSCardLe,h.pSL,h.b1A,
    h.b2A,h.b3A,h.b4A,h.ptLePow,h.i1A,h.i2A,h.i3A,h.i4A,h.powBd12,h.powDvd,h.mulLePow6,h.addBd23,h.oneBd24,h.powBd48,h.powBd4,h.oneBd20,h.cardBd23,h.powBd110,
    h.powBd102,h.powBd98,h.smallAux,h.cardLePow8,h.powBdA119,h.liLePow,h.powStrictBd6,h.powBd109,h.mulLeSm,h.smBd16,h.powBd129,h.mulLePow23,h.mvPBd8,h.inrLeCard,h.hasGtEval,h.mulGtLe,h.mulLePow,
    h.val8,h.oneBd62,h.x2Aux,h.powBdA2,h.powBd8,h.valPos6,h.powBdBdLe,h.mulLePow7,h.powBd43,h.powBd63,h.addBd49,h.powBd88,h.cardBd24,h.powBd93,h.mulBd31,h.mulLePow18,h.powLeSm,
    h.smBd12,h.lamSmBd,h.logLamLe2,h.powBd106,h.logLamLe,h.logLeLam,h.logBd56,h.powBd111,h.powBd103,h.mulBd30,h.lamLePow,h.topSetoidLe,h.matFrame⟩
/-- 选取e控制8 -/
theorem exMatE (k:FrameElim) (h1:1 ≤ k.a) (_h2:1 ≤ k.e) (h3:1 ≤ k.K): ∃ e',8 ≤ e' ∧ ∀ k4:PreD,k4.e' = e' →
    0 < k4.K → ∃ P,BindD k k4 P:= by
  obtain ⟨e',e8,H⟩:= matE54 k h1 h3
  refine ⟨e',e8,fun k4 he _ => ?_⟩
  obtain ⟨P,g,h⟩:= H k4 he
  exact ⟨P,h.evalIffEval⟩
end APF.DCB
end

/- P.M89301 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
open LevelRed
/-- 化简证和非空 -/
lemma detLtSum (m l:ℕ):Nonempty (zMod m × zMod l ≃+ zMod (m+l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R:= F) (zMod m × zMod l) (zMod (m+l)) (by simp)).toAddEquiv⟩
variable {k:FrameElim} {k4:PreD} {P:PowSqLe}
/-- 由frameA推得frameFlat2 -/
lemma frameFlat2 (h:BindD k k4 P):(P.frameA k).Flat 1 (1+k.e*P.I₁) P.log3 :=
  ⟨le_rfl,by simpa [PowSqLe.frameA] using h.hH,fun j a b => by
    have b':j < P.i₁ k:= b
    simp only [PowSqLe.frameA]; rw [ite_eq_right (by omega),ite_eq_left b']⟩
/-- 由ite_eq_right推得frameFlat3 -/
lemma frameFlat3 (h:BindD k k4 P):(P.frameA k).Flat (P.i₁ k) (P.frameFrame k) P.logH2:= by
  have a:= h.hH; have b:= h.HH
  refine ⟨by unfold PowSqLe.i₁; omega, ?_,fun j a b => ?_⟩
  · simp only [PowSqLe.frameA]; split_ifs <;> omega
  · have:1 ≤ P.i₁ k:= by unfold PowSqLe.i₁; omega
    simp only [PowSqLe.frameA]; rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left b]
/-- 由frameA推得frameFlat4 -/
lemma frameFlat4 (r):(P.frameA k).Flat (P.frameFrame k+1) r P.h:= by
  have:P.i₁ k ≤ P.frameFrame k:= Nat.le_add_right ..
  refine ⟨by omega, ?_,fun j a b => ?_⟩ <;> simp only [PowSqLe.frameA] <;> split_ifs <;> omega
/-- 由both推得boxFrame -/
lemma boxFrame (h:BindD k k4 P) (X:ValFrame3 k4.x k4.C k4.C₂) (Y:ValFrame k4.e' k4.x k4.C k4.C₃) (hK:0 < k4.K) {φ}
    (hφ:Val2.{0} (k4.x+1) k4.K P.C₀ P.C₀' k4.β P.n φ) {J₁ J₂ Kv:Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1:card J₁ ≤ card P.TwoNeg*card (P.lst k)+(P.π+(P.ratFuncSubmodule+(P.MatHyp*2+P.mat10)))) (h2:card J₂ ≤ P.W₀+P.sm29)
    (h3:card Kv ≤ P.lamSm k) (i) (hi:P.frameFrame k+1 ≤ i) (hr:i+(P.powInj k k4).epA ≤ P.r k k4) :
    @Box _ _ (P.VsA k k4 φ) (P.frameA k) P.h i (P.powInj k k4) _ (both
      (sm93 (T:= P.T) (J:= J₁) (smEnd:= Fin P.T ⊕ Fin P.T) (Kv:= zMod (P.l+1)))
      (both (sm93 (J:= J₂) (smEnd:= Fin P.T ⊕ Fin P.T) (Kv:= Kv))
        (sm148 (Q:= Fin P.W₃) (J:= Fin (2^(2*P.kkA))) (smEnd:= Fin (P.kkA-2)) (Kv:= Fin 2)))):= by
  let _:= P.VsA k k4 φ
  have env:FrameFlat (P.VsA k k4 φ) (P.frameA k) k4.x k4.C P.T P.h (P.frameFrame k+1) (P.r k k4) P.v₀ k4.K P.n :=
    ⟨frameFlat4 _,h.powBd8,h.pSL,h.valPos6,h.powBdBdLe,hK,_,_,_,φ,hφ,fun j a b =>
      (Val.valA8 a b).mono Val.inlEmb,h.mulLePow7,h.powBd43,h.powBd63,h.addBd49⟩
  have e:(P.powInj k k4).epA = 3*P.srA+0+(3*P.srA+0+P.lam):= rfl
  have sp: ∀ {ι:Type} {J smEnd Kv:Type} (x:zMod P.T → J × ((Bool ⊕ smEnd) ⊕ Kv) → F),SignExacts (sm93 x) :=
    fun x => SignExacts.adjTop _
  have sc: ∀ x,SignExacts (sm148 (T:= P.T) (Q:= Fin P.W₃) (J:= Fin (2^(2*P.kkA))) (smEnd:= Fin (P.kkA-2))
    (Kv:= Fin 2) x):= fun x => SignExacts.inlMemInr fun _ => SignExacts.inlMemInr fun _ => SignExacts.adjTop _
  have b1A:= X _ _ _ _ _ _ _ _ _ env i _ (P.T+P.T) _ P.v P.srA hi (by omega) rfl h.powBd88 h.cardBd24 h.powBd93 h.mulBd31 h.mulLePow18
    J₁ (Fin P.T ⊕ Fin P.T) (zMod (P.l+1)) h1 (by simp) (by simp)
  have b2A:= X _ _ _ _ _ _ _ _ _ env (i+(3*P.srA+0)) _ (P.T+P.T) _ P.v P.srA (by omega) (by omega) rfl h.powLeSm h.smBd12
    h.lamSmBd h.mulBd31 h.mulLePow18 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have b3A:= Y _ _ _ _ _ _ _ _ _ env (i+(3*P.srA+0)+(3*P.srA+0)) P.W₃ P.kkA P.kt P.z P.lam P.v (by omega)
    (by omega) h.logLamLe2 h.powBd106 h.logLamLe h.logLeLam h.logBd56 h.powBd111 h.powBd103 h.mulBd30 h.lamLePow (Fin P.W₃) (Fin (2^(2*P.kkA)))
    (Fin (P.kkA-2)) (Fin 2) (by simp) (by simp) (by have:= h.topSetoidLe; simp; omega)
  exact b1A.both (b2A.both b3A (sp (ι:= Unit)) sc ((frameFlat4 (P.r k k4)).midFldGt (by omega) (by omega) (by
    change _+(3*P.srA+0+P.lam) ≤ _; omega))) (sp (ι:= Unit)) (fun x => (sp (ι:= Unit) _).mul (sc _))
    ((frameFlat4 (P.r k k4)).midFldGt hi (by omega) hr)
/-- 由card33推得framePre -/
lemma framePre (h:BindD k k4 P) (L:GenElim k.a k.e k.K k.n₀) (X:ValFrame3 k4.x k4.C k4.C₂) (Y:ValFrame k4.e' k4.x k4.C k4.C₃)
    (hK:0 < k4.K) {φ} (hφ:Val2.{0} (k4.x+1) k4.K P.C₀ P.C₀' k4.β P.n φ) {V₁:Val.{0}} {E:(P.lstLst k → F) → sm3}
    (v1:V₁.SrLam P.D₁ 0 (1+k.e*P.I₁)) (v2:V₁.a = P.α k) (v3:card V₁.mat55 ≤ 2*(k.e*P.I₁))
    (hE: @sm14 V₁ _ (P.y₂ k) E) (ε ψ cn) (j:Fin (P.H+1)) :
    @MidEnd (P.VsA k k4 φ) (P.frameA k) (P.matLst k ε ψ cn) E P.h (1+k.e*P.I₁+j*P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S+(P.pre k).cm) (P.frameFrame k+1) (P.r k k4) (P.p k k4):= by
  obtain ⟨ε₂⟩:= detLtSum P.T₂ P.l₂
  have matrixIdentityEqToP:P.i₁ k+j*P.k₁ k+P.k₁ k ≤ P.frameFrame k:= by
    have:= Nat.mul_le_mul_right (P.k₁ k) (show j.1+1 ≤ P.H+1 from j.2)
    unfold PowSqLe.frameFrame; linarith
  have e1:P.k₁ k = k.e*P.I₂+1:= rfl
  have e2:P.i₁ k = 1+k.e*P.I₁:= rfl
  obtain ⟨V₂,E', -, -, -, w1A,w2A, -, smSym⟩:= L V₁ P.D₁ (P.i₁ k+j*P.k₁ k) P.l₂ P.I₂ P.Ci P.log4 P.sr24
    (k.a*P.I₂+1) P.γ₂ P.hAddE (v1.mono le_rfl le_rfl (by omega)) h.i1A (v2 ▸ h.i2A) h.i3A h.i4A h.powBd12 h.powDvd h.mulLePow6 h.addBd23 h.oneBd24
    h.powBd48 le_rfl (lt_of_le_of_lt (by rw [card33,v2]; gcongr) h.powBd4)
  have s1:= smSym P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.lstLst k) ⟨P.frameA k,P.logH2,P.i₁ k+j*P.k₁ k,P.W₀*2^P.T,P.c₂,P.σ₂⟩
    P.liA h.oneBd20 h.cardBd23 (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.powBd110) h.powBd102 h.D1 rfl ((frameFlat3 h).midFldGt (by omega) (by omega) (by omega))
    h.powBd98 h.smallAux h.cardLePow8 h.powBdA119 _ (@MonoArg.loc V₁ (@mat12 V₁) _ _ _ _ hE)
  clear smSym
  revert E'
  rw [v2]
  intro E' w1A w2A s1
  let _:= P.VsA k k4 φ
  have ofRealIdentity:card (zMod (P.T₂+P.l₂) × P.lstLst k) = P.cardSm k:= by simp [PowSqLe.cardSm]
  have s2:= liGt4 (X:= zMod (P.T₂+P.l₂) × P.lstLst k) (f:= fun x => ∏ g,E fun i => x (g,i))
    ⟨fun p => ((p.2,(ε₂.symm p.1).1),(ε₂.symm p.1).2),fun p => (ε₂ (p.1.2,p.2),p.1.1),fun p => by simp,
      fun p => by simp⟩ s1 (ofRealIdentity ▸ h.liLePow) h.powStrictBd6 h.powBd109
  have s3A:= smFrame7 (T:= P.T) (Q:= Fin P.W₀) s2 w1A h.pSL (by simp) h.mulLeSm (by simpa using h.smBd16) h.powBd129
    (by simpa [PowSqLe.liH] using h.mulLePow23)
  have sr20:card (Fin P.W₀ × Fin (P.liA false) ⊕ Fin P.sm29 × Fin (P.liA true)) = P.smMvP:= by simp [PowSqLe.smMvP,PowSqLe.liA]
  have s4A:= smFrame4 (frameA:= P.frameA k) (T:= P.T) (W:= P.W₃) (k:= P.kkA)
    (J:= Fin P.W₀ × Fin (P.liA false) ⊕ Fin P.sm29 × Fin (P.liA true))
    (c:= P.c+(P.mvP9 k+(P.p₂ k).S)*2^P.T) w2A h.D0Aux h.d1 h.d2
    (fun i hi => (Val.valA8 i.zero_le (by omega)).mono Val.inrEmb)
    (le_trans (by gcongr; omega) h.d3) (sr20 ▸ h.mulLePow) ((frameFlat3 h).midFldGt (by omega) (by omega) (by omega)) (sr20 ▸ h.val8)
  rw [ofRealIdentity,Fintype.card_fin] at s3A
  rw [sr20] at s4A
  have cardGt:sm22 (P.frameA k) (P.i₁ k+j*P.k₁ k) (P.c+P.mvP9 k*2^P.T) (P.p₂ k+P.p₃) (sm98 (J:= P.TwoNeg) E) _ :=
    ((sm22.srMap (sm249 E)).trans ((((s3A.mono (q:= P.p₂ k) h.mvPBd8 rfl ⟨le_rfl,le_rfl,(by dsimp only [PowSqLe.p₂,PowSqLe.logLeRk2,PowSqLe.q₂,PowSqLe.liA,PowSqLe.liH]; exact le_rfl),le_rfl,le_rfl⟩).trans
      ((s4A.both fun _ => SignExacts.adjTop _).mono (q:= P.p₃) (by simp [PowSqLe.p₂,add_mul,add_assoc]) rfl
      ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩))).mono (by simp) rfl ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le,(Nat.zero_add _).le,(Nat.zero_add _).le,(Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have synthInstanceCheckSynthOrder:sm22 (P.frameA k) (P.i₁ k+j*P.k₁ k) P.c (P.pre k) ((P.matLst k ε ψ cn).oneLeVal (sm98 E)) _ :=
    (sm22.srMap (cardSm3 (P.matLst k ε ψ cn) _)).trans (cardGt.both fun _ => SignExacts.adjTop _)
  have e3A:(P.pre k).epA = P.k₁ k:= Nat.zero_add _
  have:= frame50 (h:= P.h) (i₂:= P.frameFrame k+1) (r:= P.r k k4) synthInstanceCheckSynthOrder (fun x => (SignExacts.adjTop _).mul ((SignExacts.adjTop _).mul
    (SignExacts.inlMemInr fun _ => SignExacts.inlMemInr fun _ => SignExacts.adjTop _))) (by omega) fun i a b =>
    boxFrame h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum,Fintype.card_fin,ofRealIdentity]; rfl) i a b
  rwa [e3A] at this
end
end APF.DCB
end

/- P.M22157 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
open LevelRed
/-- 用frameLeCore推出False -/
theorem dualNum3 (h₁:Perm2) (h₂:SmSpan8):False:= by
  obtain ⟨a,e,K,n₀,a1,e1,K1,L⟩:= exLogCard h₁ h₂
  obtain ⟨cp,hp⟩:= exLogInj2
  obtain ⟨e',e8,par⟩:= exMatE ⟨a,e,K,n₀,cp⟩ a1 e1 K1
  obtain ⟨x,c,c₂,C,c2,ofRealIdentity,c3A,ofNatH,xC,W⟩:= restrict2 e'
  have htRkBd:c^8 ≤ x:= (Nat.pow_le_pow_right (by omega) e8).trans ofRealIdentity
  obtain ⟨C₁,polyMvP⟩:= maxIdealId c2 htRkBd ofNatH xC c3A W
  obtain ⟨C₂,X⟩:= existsC (c2.trans ((Nat.le_self_pow (by omega) c).trans htRkBd)) polyMvP
  obtain ⟨C₃,Y⟩:= totalEqZero (by omega) c2 ofRealIdentity ofNatH xC c3A W polyMvP
  obtain ⟨n₁,β,K',K0,q⟩:= impMid h₁ (x+1)
  obtain ⟨P,h⟩:= par ⟨e',x,C,C₂,C₃,n₁,β,K'⟩ rfl K0
  obtain ⟨φ,hφ⟩:= q _ _ _ h.x1 h.x2Aux h.powBdA2
  obtain ⟨ε⟩:= detLtSum P.T' (P.l+1)
  obtain ⟨ψ,p1,p2⟩:= hp P.T (P.H+1) P.π P.q P.b P.ratFuncSubmodule h.l1 P.H.succ_pos h.addLePow2 h.pSCardLe h.l2A
    (le_trans (by omega) h.expLeNorm) h.logLeMul h.addBd3
  obtain ⟨cn⟩:= Function.Embedding.nonempty_of_card_le (α:= Fin (P.H+1) × Fin P.π ⊕ Fin P.MatHyp × Bool ⊕ Fin P.mat10)
    (β:= zMod P.T) (by simpa [add_assoc] using h.expLeNorm)
  have c0:card Val.aevalEqZero_2.{0}.mat55 = 0:= Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf:card (@MatOver Val.aevalEqZero_2.{0}) = 6561:= by rw [card33,c0]; rfl
  obtain ⟨V₁,E,v1,v2,v3, -, isDedekindOneSpec,v6,hCardEqCardFin⟩:= L Val.aevalEqZero_2.{0} P.D₁ 1 (P.l+1) P.I₁ P.Co P.MatrixSubmoduleMvPolynomialCondition P.no (a*P.I₁+1) P.γ₁ P.mvP119
    Val.valA9 h.onePow h.powBd h.oneBd h.mulBd4 h.powBd18 h.powDvd2 h.mulLePow13 h.addBd44 h.oneBd53 h.powBd69 le_rfl (cf ▸ h.addLtMvP)
  have countablePolynomial:card (P.matLst ⟨a,e,K,n₀,cp⟩ ε ψ cn).valSr = 2^(P.l+1)*((P.H+1)*P.π+P.mat10):= by simp
  refine midCells (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.addBd49)) (E:= E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(unfoldFinsuppLe h.D0Aux h.D1 _).trans (isDedekindOneSpec z).1,(isDedekindOneSpec z).2⟩) (fun f hf => ?_)
    fun j => framePre h L X Y K0 hφ v1 v2 (by rwa [c0,Nat.zero_add] at v3) (v6 P.q₁ h.powBd122 (cf ▸ h.mvPBd5) h.addBd84 h.addBd77) ε ψ cn j
  exact frameLeCore (𝓛:= P.matLst ⟨a,e,K,n₀,cp⟩ ε ψ cn) (P:= ⟨P.frameA _,P.log3,1,1,P.c₁,P.σ₁⟩)
    (hCardEqCardFin P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16*a*2^(a*P.I₁)*P.n₁) (2^P.T*((P.H+1)*card P.TwoNeg))) h.y1A
      (countablePolynomial ▸ h.matBd31) rfl h.powBd152 h.powBd147 h.D1 rfl (frameFlat2 h) h.powBd130 h.small2 (countablePolynomial ▸ h.matLeCard3)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.b1A h.b2A (by positivity) h.b3A h.addLePow2 h.pSL h.pSCardLe
    (by simpa only [PowSqLe.matLst,PowSqLe.frameA,show @Val.a Val.aevalEqZero_2.{0} = 0 from rfl] using h.b4A) h.ptLePow
end
end APF.DCB
end

/- P.M91195 -/
section
namespace APF.DCB
/-- 选取δ控制0 -/
theorem dyadicCycleLowerBound:DyadicBd :=
  Classical.byContradiction fun h => dualNum3 (ForTranscendental.permH h) (ForTranscendental.hspan2 h)
end APF.DCB
end

/- P.M71855 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
/-- 环化简证FlatMove F非空 -/
theorem moveMat (F:Flat) (hF:F.IsPoslyHomog):Nonempty (FlatMove F):= by
  obtain ⟨r,hr,hs⟩:= exUltrafilterOfLe F
  have h0:MatTag r:= ⟨hs,hr.move,hr.differentialEqEval,hr.add⟩
  obtain ⟨ρ⟩:= r.hcolsMat
  obtain ⟨m⟩:= h0.leSupRightEvalIff ρ
  have hw: ∀ I I',Disjoint I I' → Nonempty (MatMat r I I'):= fun _ _ hd => hFFlat hF hr h0 hd
  refine ⟨⟨m.W.N,h0.eNNRealLeMetric m,m.F,h0.moveEqStep m,h0.subEqSubmSys m,h0.add' m,infNotFinset h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E hvAux
  obtain ⟨w⟩:= hw I ∅ (disjoint_empty_right I)
  have hJA:= tendstoGtCard h0 m w.A s ⟨fun i => ⟨(hvAux.1 i).1,(hvAux.1 i).2.1⟩,hvAux.2⟩
  have inner: ∀ᶠ L:ℕ in atTop,Tendsto (fun j => cardSup (polyNonneg F.toTensVal (inlInr8 E j L)) s I j L) elimNe
      (𝓝 ((Fintype.card σ:ℝ)*(L*(Real.log (evalIff22 r s (1/L))-Real.log (Fintype.card σ))))):= by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [cardSup]
    · have:= ((hr.limNe hF s I E hvAux (L:= L) (by exact_mod_cast hL)).sub_const
        (L*Real.log (Fintype.card σ))).const_mul (Fintype.card σ:ℝ)
      convert this using 2 <;> first | (unfold cardSup; ring) | ring
  intro U hU
  obtain ⟨V,hVU,hV,hm⟩:= mem_nhds_iff.1 hU
  have: ∀ᶠ L:ℕ in atTop, ∀ᶠ j in (elimNe:Filter ℕ),cardSup (polyNonneg F.toTensVal (inlInr8 E j L)) s I j L ∈ U:= by
    filter_upwards [inner,hJA (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this
end APF.FlatR
end
end

/- P.M27339 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
/-- 选取Δ满足PrAxioms -/
theorem exprrealiz (C:LiouvilleCertificate) (Z:FlatMove C.F): ∃ Δ,PrAxioms PathP.IsNonnegativeFil (integratedColRank Z.F) Δ:= by
  refine exprtests _ fun I E P hP => ?_
  refine exLogPos I E _ (Z.add88 I E) (Z.massCongr I E) P hP (mat360 C Z I E) (fun ℓ hℓ => ?_)
    (matA345 C Z P hP)
  have hp:= hP ℓ hℓ
  rw [mat345 C hp Z]
  set Φ:= flatSingle C hp Z I E
  exact ⟨⟨Φ.hsCard,Φ.hsLeTendsto,Φ.hsMono hp.ne_zero (flatVleftE C hp),Φ.hsMove,Φ.hsHx,Φ.hsLeAntisymm,
    Φ.diagonalLePow Z⟩,Φ.matGt4,Φ.leMatGt⟩
/-- 超滤极限中BinGauss非空 -/
theorem massMove2 (C:LiouvilleCertificate) (Z:FlatMove C.F):HasBinModel :=
  let ⟨Δ,hΔ⟩:= exprrealiz C Z
  ⟨⟨Z.M,Z.mass,Z.F,Z.move,Z.normal,Z.add,Z.prod,Δ,hΔ⟩⟩
/-- 超滤极限中BinGauss非空 -/
theorem nonempty_binaryGaussianModel_of_liouvilleFlat (C:LiouvilleCertificate):HasBinModel :=
  let ⟨Z⟩:= moveMat C.F (C.homogeneous _ C.mem)
  massMove2 C Z
end APF.FlatR
end
end

/- P.M14770 -/
section
namespace Arithmetic.G
open APF
/-- BinGauss非空 -/
theorem nonempty_binaryGaussianModel:HasBinModel :=
  let ⟨c⟩:= DCB.dyadicCycleLowerBound.nonempCertificate
  FlatR.nonempty_binaryGaussianModel_of_liouvilleFlat c
end Arithmetic.G
end
