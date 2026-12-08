import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData

namespace PrimePowerAP.CertificateNumbers

abbrev x777855677e7f : Nat := 0x48e1ab3fe7fa2e4a2d4428cfe167213dda00ea470619fd3f916dc34f81427e8b373a51f6d2d23813cfd9fa8b928ade0a33f059c8511a7c2291bb2e7e4fc45db7d830529f62ceb683bb1a748dadd3ee7da2f6da74829cfa16795530c22ca46cfa9f53e9176df8c814a7c8b3ad970a9165236604f99f28bdb695f0a73e059e55669d16091b12e7c4f845ffeb100549ee2cf9f110f13648d7393de7ba309109b02acf616809be05317246b629ed3d918915c1215a7a8b421feb8e0752351fcf59ea8c6d196c0af3d05a1f900bacf891a3867a4f4462457968569e62d087d9b44bb48d0633ce79a309119302acf216809858ff972467f79e53c918915cfc15a788b421fb6d0ab1233a3cf19e28c6d16760af3c05a1f9ade90fe9197a2784f04648bedf0589de2d171d43de8148c9873be77a32d78e9c2ccee168f37cd6f77a463d99dd3b919b490d616a768b497102a2515231b1ced9da8cfeac450b73b05a5a3450cb96918ca2764ec469187d485c9d62d34711da56a48c5673ae75a33fab2042dcea16968cde50dba461179d53a91a461e6a172748b4d1c7d54ab522fa04e99d28cfeae1e0b73a05a5a2d9079bc917a3e744e8469186af85c9ce2d347558b07a48bbbd39e73a351dafbc2ece6169dea979ab2245c419cd3991a461c22172728b4d1d048b98d22de54e59ca8d476a530bb3905a77b0558f0a916e3e724e446b5e30f05e9c62d433d1dfbd548b4cf38e71a364086b82fce216a5513f4857245a2c9c53891ad78e8e17a708b50cebe96d6522c81ce19c28d9021740bf3805a9545d87a68916322704e046da3d3c0609be2d520d033c4048b02d37e6fa37634d0430cde16acbbc41a0ea456ed9bd3791bfa56b018a6e8b5838d5d8bbd22b594dd9ba8e2182460c73705ad0a29bd9d09155366e4dc4722ec7c8649b62d6fbfb2e2b848a9ad36e6da39a8b91c32cda16bb9857b699a453709b53691d1d063c19a6c8b5fa8a2640a122940cd99b28e6a2fae0cb3605aee5c2adc0e91482a6c4d8474741180669ae2d7ea446926f48a39d35e6ba3acb50ec33cd616c30dab42eba44ff09ad3591d1d04da19a6a8b5fa8f5c5dc9227804d59aa8eb2d25e0cf3505b0c3da865c69139366a4d4476b90af8689a62d8d9b915e7f489b3334e69a3bedbeb434cd216ca8ccf8ff6a44d219a53491e3f7a8e1aa688b67263f7b5dd22636cd19a28f440a690d73405b48327b5f2a912c12684d047b42b6b86c99e2dab9acf43824894a133e67a3e32877036cce16d98f82f00fa4499b99d3391f61d85a1ba668b6ea923ed071224554cd99a8fd535c90df3305b8456da6e50911fd6664cc47fcbf3a0709962dc9b4105e36488efb32e65a407719a838cca16e89f042645a4468b99532920841bd01ca648b763238eb551223094c9992906654740e73205bc0ab0d2800911486644c848454d4387498e2de7e30d8e404888d731e63a42bb7ea43acc616f7b92ea8a6a4428698d31921a6482a1da628b7dc0c10e2c1220e84c598a90f7669c0ef3105bfd2e80ff40910652624c4488dd4368789862e062cd5aa9d4881bd30e61a43dd9b643bcc216ff4b66b6d8a4406498530921a64bf61da608b7dbfdaea43d22013cc198290f766600ef3005bfd2f68190290feba604c0488dd34407897e2e06306fd3e3

end PrimePowerAP.CertificateNumbers

namespace PrimePowerAP.NodeCertificate
open Finset Boxes BinTransfer Long FiniteBand
open scoped ArithmeticFunction.Moebius

abbrev cap : ℕ := 1000000000
noncomputable def uniform : ℕ → ℝ
  | 25 => 587484512 / 1616615
  | 27 => 110008960 / 323323
  | 49 => 653663680 / 2263261
  | 9 => 78969952 / 323323
  | _ => 0

def allowance : ℕ → ℕ
  | 25 => 498
  | 27 => 472
  | 49 => 403
  | 9 => 336
  | _ => 0

def fac (q : ℕ) := Center.F * Rank.denominator q
def den (q : ℕ) := 840 * (Mesh.rate q : ℕ) * fac q

def enclosure (q j nz : ℕ) (s c : Box) : Box :=
  let f : ℤ := fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := allowance q
  ⟨f*s.lo + 840*h*c.lo - 840*f*nz*d*(j+1),
   f*s.hi + 840*h*c.hi + 840*f*(nz*d+13)*(j+1)⟩

noncomputable def box (q a x : ℕ) : Box :=
  let r := Mesh.rate q
  let j := logBin r x
  enclosure q j (nonzeroDivs cap x).card (ShortInt.shortBox r q cap a j) (Center.center r cap x)

private theorem clear_den {f rd R₀ F₀ H ρ z d J L m l u sl su cl cu v : ℝ}
    (hR : 0 < R₀) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (rden : rd = 840*R₀*f) (rcenter : rd*ρ = 840*H*(F₀*R₀))
    (hlog : R₀*L ≤ J) (slo : sl = (840*R₀)*l) (shi : su = (840*R₀)*u)
    (clo : cl ≤ F₀*R₀*m) (chi : F₀*R₀*m ≤ cu)
    (vl : l + ρ*m - z*(d*L) ≤ v) (vu : v ≤ u + ρ*m + z*(d*L) + 13*L) :
    f*sl+840*H*cl-840*f*z*d*J ≤ rd*v ∧ rd*v ≤ f*su+840*H*cu+840*f*(z*d+13)*J := by
  have rd0 : 0 ≤ rd := by rw [rden]; positivity
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 840*H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 840*H by positivity)
  have cE : rd*(ρ*m) = 840*H*(F₀*R₀*m) := by rw [← mul_assoc,rcenter]; ring
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840*f*z*d by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840*f*(z*d+13) by positivity)
  have lv := mul_le_mul_of_nonneg_left vl rd0
  have uv := mul_le_mul_of_nonneg_left vu rd0
  simp only [mul_add,mul_sub,cE] at lv uv
  rw [slo,shi]
  rw [rden] at lv uv ⊢
  constructor <;> linarith only [cL,cU,eL,eU,lv,uv]


theorem sound {q a x : ℕ} (hm : q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49) (ha : a < q)
    (hc : a.Coprime q) (xl : 3 ≤ x) (xu : x ≤ 9500000000000)
    (discrepancy : Density.ErrorBound q LogShort.wheel (Rank.rho q) (uniform q)) :
    Contains (box q a x) ((den q : ℝ)*psi q a x) := by
  let R := Mesh.rate q
  have hq : 0 < q := by omega
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have hD : 0 ≤ uniform q ∧ 0 ≤ Rank.endpointError q ∧
      4*uniform q+3*Rank.endpointError q ≤ 3*(allowance q : ℝ) ∧ 0 < Rank.denominator q := by
    rcases hm with rfl | rfl | rfl | rfl <;> norm_num [uniform, Rank.endpointError, Rank.errNum,
      Rank.denominator, allowance, show Nat.totient 9 = 6 by decide, show Nat.totient 25 = 20 by decide,
      show Nat.totient 27 = 18 by decide, show Nat.totient 49 = 42 by decide]
  have hlog := logBin_bounds R (n:=x) (by omega)
  have power := (Nat.pow_le_pow_left xu 2).trans (by decide : (9500000000000:ℕ)^2 ≤ cap^3)
  have h := sharp_bounds (q:=q) (a:=a) (B:=cap) (x:=x) (j:=logBin R x)
    hq (LogShort.modulus_dvd_wheel hm) ha hc discrepancy (by decide) (by omega)
    hD.1 (Rank.endpoint hm) hD.2.1 hD.2.2.1 power (xu.trans_lt (by decide)) (xu.trans_lt (by decide))
    (logBin_good R cap) hlog.1 hlog.2
  have cc := Center.center_ok R (by decide : 0 < cap) xl
  have ss := ShortInt.endpoints R q cap a (logBin R x)
  have rden : (den q : ℝ) = 840*((R : ℕ) : ℝ)*(fac q : ℝ) := by simp [den,R]
  have hpos : (0 : ℝ) < Rank.denominator q := by exact_mod_cast hD.2.2.2
  have rc : (den q : ℝ)*Rank.rho q = 840*(Rank.numerator : ℝ)*((Center.F : ℝ)*(R : ℕ)) := by
    rw [rden]
    unfold fac Rank.rho
    push_cast
    field_simp <;> ring
  have upperLog : ((R : ℕ) : ℝ)*Real.log x ≤ (logBin R x : ℝ)+1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hr).1 hlog.2).le
  have bounds := @clear_den (fac q : ℝ) (den q : ℝ) (R : ℕ) Center.F Rank.numerator
    (Rank.rho q) ((nonzeroDivs cap x).card : ℝ) (allowance q : ℝ) ((logBin R x : ℝ)+1)
    (Real.log x) (∑ d ∈ divs cap x, (μ d : ℝ)*mainTerm cap x d)
    _ _ _ _ _ _ (psi q a x) hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc upperLog ss.1 ss.2 cc.1 cc.2 h.1 h.2
  simpa only [box, enclosure, R, Contains, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using bounds

end PrimePowerAP.NodeCertificate

namespace PrimePowerAP.Registers
open Finset Boxes BinTransfer LogShort Long Center Mesh Edges TileEdges
open scoped ArithmeticFunction.Moebius

structure Reg where
  il : ℤ
  iu : ℤ
  mass : ℤ
  ll : ℤ
  lu : ℤ
  nz : ℕ
deriving DecidableEq

def empty : Reg := ⟨0,0,0,0,0,0⟩
def moeb (d : ℕ) : ℤ := if d.Coprime wheel then μ d else 0
def update (s : Reg) (m : ℤ) (j d : ℕ) : Reg :=
  let inv := reciprocal ((F:ℤ)*m) d
  let b := times m ⟨j,(j:ℤ)+1⟩
  ⟨s.il+inv.lo,s.iu+inv.hi,s.mass+m,s.ll+b.lo,s.lu+b.hi,s.nz+(if m=0 then 0 else 1)⟩

theorem no_change (s : Reg) (j d : ℕ) : update s 0 j d=s := by
  cases s
  simp [update,reciprocal,times]

noncomputable def record (R : ℕ+) : ℕ → Reg
  | 0 => empty
  | n+1 => update (record R n) (moeb (n+1)) (logBin R (n+1)) (n+1)

def dividers (n : ℕ) := (Icc 1 n).filter (fun d => d.Coprime wheel)

noncomputable def refState (R : ℕ+) (D : Finset ℕ) : Reg :=
  ⟨(invBox D).lo,(invBox D).hi,total D,(logBox R D).lo,(logBox R D).hi,(D.filter fun d=>μ d≠0).card⟩

private theorem addTerm (R : ℕ+) {d : ℕ} {D : Finset ℕ} (fresh : d∉D) :
    refState R (insert d D) = update (refState R D) (μ d) (logBin R d) d := by
  have nz : d ∉ D.filter (fun e => μ e≠0) := by simp [fresh]
  by_cases active : μ d=0
  · simp [refState,update,logarithm,invBox,logBox,total,sum,fresh,filter_insert,active,
      reciprocal,times,add_comm]
  · simp [refState,update,logarithm,invBox,logBox,total,sum,fresh,filter_insert,active,nz,add_comm]

theorem record_eq (R : ℕ+) (n : ℕ) : record R n=refState R (dividers n) := by
  induction n with
  | zero => simp [record,empty,refState,dividers,invBox,logBox,total,sum]
  | succ n ih =>
    have upto : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext d; simp only [mem_Icc,mem_insert]; omega
    have fresh : n+1∉dividers n := by simp [dividers]
    rw [record,ih]
    by_cases cop : (n+1).Coprime wheel
    · have changeD : dividers (n+1)=insert (n+1) (dividers n) := by
        simp [dividers,upto,filter_insert,cop]
      rw [changeD,addTerm R fresh,moeb,ite_eq_left cop]
    · have changeD : dividers (n+1)=dividers n := by simp [dividers,upto,filter_insert,cop]
      rw [changeD,moeb,ite_eq_right cop,no_change]

def centerUse (R : ℕ+) (B x j jb : ℕ) (s : Reg) : Box :=
  let lx := sub ⟨j,(j:ℤ)+1⟩ (point (R:ℕ))
  let lb := sub ⟨jb,(jb:ℤ)+1⟩ (point (R:ℕ))
  sub (times x (posProd lx ⟨s.il,s.iu⟩))
    (times ((B:ℤ)*F) (add (times s.mass lb) ⟨s.ll,s.lu⟩))

theorem center_use (R : ℕ+) (B x : ℕ) : centerUse R B x (logBin R x) (logBin R B) (record R (x/B)) = center R B x := by
  rw [record_eq]
  rfl

theorem nz_use (R : ℕ+) (B x : ℕ) : (record R (x/B)).nz = (nonzeroDivs B x).card := by
  rw [record_eq]; rfl


def pin (q n j : ℕ) :=
  let l := quick (seed q) j
  let u := quick (seed q) (j+1)
  exactEdge l && exactEdge u && Nat.ble (up l.1) n && Nat.blt n (up u.1)

theorem pin_sound {q n j : ℕ} (hm : q=9 ∨ q=25 ∨ q=27 ∨ q=49) (hn : 0<n)
    (ok : pin q n j=true) : logBin (rate q) n=j := by
  apply pins_sound (seed_ok hm) hn
  simp only [pin,quick_eq,Bool.and_eq_true_iff,Nat.ble_eq,Nat.blt_eq] at ok
  simpa only [pins,Bool.and_eq_true_iff,decide_eq_true_eq] using ok

def step (q : ℕ) (data : ℕ→Reg) (logs : ℕ→ℕ) (d : ℕ) :=
  let m := moeb d
  if m=0 then decide (data d=data (d-1))
  else pin q d (logs d) && decide (data d=update (data (d-1)) m (logs d) d)

theorem step_ok {q : ℕ} {data : ℕ→Reg} {logs : ℕ→ℕ} {n : ℕ}
    (hm : q=9 ∨ q=25 ∨ q=27 ∨ q=49) (ok : step q data logs (n+1)=true)
    (prev : data n=record (rate q) n) : data (n+1)=record (rate q) (n+1) := by
  rw [record]
  by_cases hz : moeb (n+1)=0
  · rw [hz,no_change,← prev]
    simpa only [step,hz,ite_true,Nat.add_sub_cancel,decide_eq_true_eq] using ok
  · simp only [step,hz,ite_false,Bool.and_eq_true_iff,decide_eq_true_eq,Nat.add_sub_cancel] at ok
    rw [pin_sound hm (Nat.succ_pos _) ok.1,← prev]
    exact ok.2

def batch (q : ℕ) (data : ℕ→Reg) (logs : ℕ→ℕ) (s n : ℕ) :=
  (List.range n).all fun i => step q data logs (s+i+1)

abbrev Valid (q : ℕ) (data : ℕ→Reg) (logs : ℕ→ℕ) (s n : ℕ) :=
  ∀ (i : ℕ), (s ≤ i) → (i < s+n) → step q data logs (i+1)=true

theorem batch_ok {q s n : ℕ} {data : ℕ→Reg} {logs : ℕ→ℕ}
    (h : batch q data logs s n=true) : Valid q data logs s n := by
  intro i l u
  have H := List.all_eq_true.mp h (i-s) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using H

theorem append {q s l r : ℕ} {data : ℕ→Reg} {logs : ℕ→ℕ}
    (a : Valid q data logs s l) (b : Valid q data logs (s+l) r) : Valid q data logs s (l+r) := by
  intro i lo hi
  by_cases h : i<s+l
  · exact a i lo h
  · exact b i (by omega) (by omega)

structure Table (q : ℕ) where
  data : ℕ→Reg
  correct : ∀ n≤9500, data n=record (rate q) n

def checkedTable {q : ℕ} (hm : q=9 ∨ q=25 ∨ q=27 ∨ q=49) (data : ℕ→Reg) (logs : ℕ→ℕ)
    (z : data 0=empty) (all : Valid q data logs 0 9500) : Table q where
  data := data
  correct n hn := by
    induction n with
    | zero => exact z
    | succ n ih => exact step_ok hm (all n (Nat.zero_le _) (by omega)) (ih (by omega))

end PrimePowerAP.Registers

namespace PrimePowerAP.Q25Hist
open SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10176x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb20352k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb20352k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10176x6 : HistBank.Block 25 6 10176 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20352k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20352+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10176 i) vb10176x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10240x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb20480k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb20480k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10240x6 : HistBank.Block 25 6 10240 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20480k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20480+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10240 i) vb10240x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10304x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb20608k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb20608k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10304x6 : HistBank.Block 25 6 10304 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20608k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20608+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10304 i) vb10304x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10368x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb20736k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb20736k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10368x6 : HistBank.Block 25 6 10368 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20736k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20736+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10368 i) vb10368x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10432x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb20864k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb20864k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10432x6 : HistBank.Block 25 6 10432 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20864k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20864+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10432 i) vb10432x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10496x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb20992k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb20992k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10496x6 : HistBank.Block 25 6 10496 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20992k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20992+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10496 i) vb10496x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10560x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb21120k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb21120k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10560x6 : HistBank.Block 25 6 10560 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21120k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21120+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10560 i) vb10560x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10624x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb21248k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb21248k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10624x6 : HistBank.Block 25 6 10624 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21248k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21248+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10624 i) vb10624x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10688x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb21376k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb21376k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10688x6 : HistBank.Block 25 6 10688 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21376k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21376+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10688 i) vb10688x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10752x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb21504k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb21504k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10752x6 : HistBank.Block 25 6 10752 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21504k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21504+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10752 i) vb10752x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10816x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb21632k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb21632k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10816x6 : HistBank.Block 25 6 10816 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21632k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21632+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10816 i) vb10816x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10880x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb21760k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb21760k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10880x6 : HistBank.Block 25 6 10880 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21760k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21760+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10880 i) vb10880x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10944x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb21888k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb21888k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10944x6 : HistBank.Block 25 6 10944 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21888k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21888+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10944 i) vb10944x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11008x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb22016k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb22016k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11008x6 : HistBank.Block 25 6 11008 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22016k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22016+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11008 i) vb11008x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11072x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb22144k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb22144k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11072x6 : HistBank.Block 25 6 11072 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22144k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22144+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11072 i) vb11072x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11136x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb22272k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb22272k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11136x6 : HistBank.Block 25 6 11136 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22272k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22272+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11136 i) vb11136x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11200x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb22400k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb22400k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11200x6 : HistBank.Block 25 6 11200 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22400k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22400+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11200 i) vb11200x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11264x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb22528k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb22528k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11264x6 : HistBank.Block 25 6 11264 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22528k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22528+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11264 i) vb11264x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11328x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb22656k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb22656k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11328x6 : HistBank.Block 25 6 11328 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22656k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22656+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11328 i) vb11328x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11392x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb22784k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb22784k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11392x6 : HistBank.Block 25 6 11392 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22784k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22784+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11392 i) vb11392x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11456x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb22912k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb22912k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11456x6 : HistBank.Block 25 6 11456 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22912k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22912+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11456 i) vb11456x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11520x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb23040k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb23040k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11520x6 : HistBank.Block 25 6 11520 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23040k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23040+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11520 i) vb11520x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11584x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb23168k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb23168k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11584x6 : HistBank.Block 25 6 11584 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23168k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23168+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11584 i) vb11584x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11648x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb23296k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb23296k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11648x6 : HistBank.Block 25 6 11648 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23296k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23296+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11648 i) vb11648x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11712x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb23424k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb23424k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11712x6 : HistBank.Block 25 6 11712 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23424k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23424+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11712 i) vb11712x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11776x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb23552k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb23552k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11776x6 : HistBank.Block 25 6 11776 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23552k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23552+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11776 i) vb11776x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11840x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb23680k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb23680k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11840x6 : HistBank.Block 25 6 11840 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23680k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23680+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11840 i) vb11840x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11904x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb23808k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb23808k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11904x6 : HistBank.Block 25 6 11904 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23808k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23808+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11904 i) vb11904x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11968x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb23936k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb23936k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11968x6 : HistBank.Block 25 6 11968 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23936k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23936+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 11968 i) vb11968x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12032x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb24064k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb24064k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12032x6 : HistBank.Block 25 6 12032 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24064k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24064+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12032 i) vb12032x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12096x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb24192k7)) := by
  refine SmallWindow.restore (q:=25) (FastRows.permute 25 6) (by decide) CommonBands.hb24192k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12096x6 : HistBank.Block 25 6 12096 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24192k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24192+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12096 i) vb12096x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12160x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb24320k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12160x6 : HistBank.Block 25 6 12160 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24320k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24320+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12160 i) vb12160x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12224x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb24448k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12224x6 : HistBank.Block 25 6 12224 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24448k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24448+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12224 i) vb12224x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12288x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb24576k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12288x6 : HistBank.Block 25 6 12288 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24576k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24576+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12288 i) vb12288x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12352x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb24704k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12352x6 : HistBank.Block 25 6 12352 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24704k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24704+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12352 i) vb12352x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12416x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb24832k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12416x6 : HistBank.Block 25 6 12416 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24832k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24832+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12416 i) vb12416x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12480x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb24960k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12480x6 : HistBank.Block 25 6 12480 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24960k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24960+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12480 i) vb12480x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12544x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb25088k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12544x6 : HistBank.Block 25 6 12544 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25088k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25088+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12544 i) vb12544x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12608x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb25216k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12608x6 : HistBank.Block 25 6 12608 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25216k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25216+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12608 i) vb12608x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12672x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb25344k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12672x6 : HistBank.Block 25 6 12672 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25344k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25344+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12672 i) vb12672x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12736x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb25472k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12736x6 : HistBank.Block 25 6 12736 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25472k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25472+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12736 i) vb12736x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12800x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb25600k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12800x6 : HistBank.Block 25 6 12800 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25600k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25600+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12800 i) vb12800x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12864x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb25728k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12864x6 : HistBank.Block 25 6 12864 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25728k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25728+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12864 i) vb12864x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12928x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb25856k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12928x6 : HistBank.Block 25 6 12928 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25856k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25856+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12928 i) vb12928x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12992x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb25984k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12992x6 : HistBank.Block 25 6 12992 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25984k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25984+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 12992 i) vb12992x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13056x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb26112k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13056x6 : HistBank.Block 25 6 13056 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26112k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26112+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13056 i) vb13056x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13120x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb26240k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13120x6 : HistBank.Block 25 6 13120 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26240k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26240+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13120 i) vb13120x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13184x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb26368k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13184x6 : HistBank.Block 25 6 13184 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26368k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26368+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13184 i) vb13184x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13248x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb26496k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13248x6 : HistBank.Block 25 6 13248 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26496k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26496+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13248 i) vb13248x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13312x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb26624k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13312x6 : HistBank.Block 25 6 13312 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26624k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26624+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13312 i) vb13312x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13376x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb26752k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13376x6 : HistBank.Block 25 6 13376 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26752k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26752+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13376 i) vb13376x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13440x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb26880k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13440x6 : HistBank.Block 25 6 13440 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26880k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26880+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13440 i) vb13440x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13504x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb27008k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13504x6 : HistBank.Block 25 6 13504 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27008k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27008+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13504 i) vb13504x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13568x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb27136k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13568x6 : HistBank.Block 25 6 13568 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27136k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27136+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13568 i) vb13568x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13632x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb27264k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13632x6 : HistBank.Block 25 6 13632 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27264k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27264+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13632 i) vb13632x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13696x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb27392k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13696x6 : HistBank.Block 25 6 13696 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27392k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27392+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13696 i) vb13696x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13760x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb27520k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13760x6 : HistBank.Block 25 6 13760 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27520k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27520+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13760 i) vb13760x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13824x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb27648k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13824x6 : HistBank.Block 25 6 13824 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27648k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27648+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13824 i) vb13824x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13888x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb27776k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13888x6 : HistBank.Block 25 6 13888 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27776k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27776+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13888 i) vb13888x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13952x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb27904k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13952x6 : HistBank.Block 25 6 13952 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27904k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27904+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13952 i) vb13952x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14016x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb28032k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14016x6 : HistBank.Block 25 6 14016 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28032k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28032+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14016 i) vb14016x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14080x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb28160k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14080x6 : HistBank.Block 25 6 14080 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28160k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28160+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14080 i) vb14080x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14144x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb28288k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14144x6 : HistBank.Block 25 6 14144 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28288k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28288+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14144 i) vb14144x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14208x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb28416k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14208x6 : HistBank.Block 25 6 14208 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28416k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28416+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14208 i) vb14208x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14272x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb28544k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14272x6 : HistBank.Block 25 6 14272 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28544k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28544+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14272 i) vb14272x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14336x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb28672k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14336x6 : HistBank.Block 25 6 14336 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28672k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28672+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14336 i) vb14336x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14400x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb28800k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14400x6 : HistBank.Block 25 6 14400 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28800k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28800+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14400 i) vb14400x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14464x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb28928k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14464x6 : HistBank.Block 25 6 14464 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28928k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28928+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14464 i) vb14464x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14528x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb29056k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14528x6 : HistBank.Block 25 6 14528 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29056k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29056+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14528 i) vb14528x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14592x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb29184k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14592x6 : HistBank.Block 25 6 14592 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29184k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29184+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14592 i) vb14592x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14656x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb29312k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14656x6 : HistBank.Block 25 6 14656 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29312k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29312+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14656 i) vb14656x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14720x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb29440k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14720x6 : HistBank.Block 25 6 14720 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29440k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29440+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14720 i) vb14720x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14784x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb29568k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14784x6 : HistBank.Block 25 6 14784 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29568k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29568+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14784 i) vb14784x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14848x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb29696k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14848x6 : HistBank.Block 25 6 14848 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29696k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29696+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14848 i) vb14848x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14912x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb29824k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14912x6 : HistBank.Block 25 6 14912 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29824k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29824+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14912 i) vb14912x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14976x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb29952k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14976x6 : HistBank.Block 25 6 14976 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29952k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29952+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14976 i) vb14976x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15040x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb30080k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15040x6 : HistBank.Block 25 6 15040 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30080k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30080+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15040 i) vb15040x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15104x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb30208k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15104x6 : HistBank.Block 25 6 15104 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30208k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30208+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15104 i) vb15104x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15168x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb30336k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15168x6 : HistBank.Block 25 6 15168 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30336k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30336+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15168 i) vb15168x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15232x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb30464k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15232x6 : HistBank.Block 25 6 15232 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30464k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30464+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15232 i) vb15232x6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15296x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb30592k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15296x6 : HistBank.Block 25 6 15296 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30592k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30592+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15296 i) vb15296x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15360x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb30720k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15360x6 : HistBank.Block 25 6 15360 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30720k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30720+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15360 i) vb15360x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15424x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb30848k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15424x6 : HistBank.Block 25 6 15424 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30848k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30848+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15424 i) vb15424x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15488x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb30976k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15488x6 : HistBank.Block 25 6 15488 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30976k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30976+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15488 i) vb15488x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15552x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb31104k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15552x6 : HistBank.Block 25 6 15552 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31104k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31104+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15552 i) vb15552x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15616x6 : Cache (FastRows.permute 25 6 (projected 25 CommonBands.hb31232k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15616x6 : HistBank.Block 25 6 15616 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31232k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31232+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15616 i) vb15616x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15680x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31360k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15680x5 : HistBank.Block 25 5 15680 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31360k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31360+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15680 i) vb15680x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15712x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31424k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15712x5 : HistBank.Block 25 5 15712 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31424k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31424+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15712 i) vb15712x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15744x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31488k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15744x5 : HistBank.Block 25 5 15744 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31488k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31488+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15744 i) vb15744x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15776x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31552k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15776x5 : HistBank.Block 25 5 15776 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31552k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31552+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15776 i) vb15776x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15808x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31616k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15808x5 : HistBank.Block 25 5 15808 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31616k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31616+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15808 i) vb15808x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15840x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31680k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15840x5 : HistBank.Block 25 5 15840 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31680k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31680+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15840 i) vb15840x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15872x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31744k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15872x5 : HistBank.Block 25 5 15872 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31744k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31744+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15872 i) vb15872x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15904x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31808k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15904x5 : HistBank.Block 25 5 15904 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31808k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31808+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15904 i) vb15904x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15936x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31872k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15936x5 : HistBank.Block 25 5 15936 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31872k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31872+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15936 i) vb15936x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15968x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb31936k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15968x5 : HistBank.Block 25 5 15968 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31936k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31936+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15968 i) vb15968x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16000x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32000k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16000x5 : HistBank.Block 25 5 16000 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32000k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32000+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16000 i) vb16000x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16032x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32064k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16032x5 : HistBank.Block 25 5 16032 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32064k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32064+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16032 i) vb16032x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16064x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32128k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16064x5 : HistBank.Block 25 5 16064 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32128k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32128+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16064 i) vb16064x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16096x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32192k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16096x5 : HistBank.Block 25 5 16096 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32192k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32192+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16096 i) vb16096x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16128x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32256k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16128x5 : HistBank.Block 25 5 16128 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32256k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32256+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16128 i) vb16128x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16160x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32320k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16160x5 : HistBank.Block 25 5 16160 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32320k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32320+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16160 i) vb16160x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16192x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32384k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16192x5 : HistBank.Block 25 5 16192 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32384k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32384+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16192 i) vb16192x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16224x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32448k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16224x5 : HistBank.Block 25 5 16224 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32448k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32448+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16224 i) vb16224x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16256x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32512k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16256x5 : HistBank.Block 25 5 16256 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32512k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32512+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16256 i) vb16256x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16288x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32576k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16288x5 : HistBank.Block 25 5 16288 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32576k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32576+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16288 i) vb16288x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16320x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32640k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16320x5 : HistBank.Block 25 5 16320 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32640k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32640+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16320 i) vb16320x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16352x5 : Cache (FastRows.permute 25 5 (projected 25 CommonBands.hb32704k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16352x5 : HistBank.Block 25 5 16352 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32704k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32704+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16352 i) vb16352x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16384x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb32768k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16384x4 : HistBank.Block 25 4 16384 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32768k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32768+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16384 i) vb16384x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16400x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb32800k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16400x4 : HistBank.Block 25 4 16400 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32800k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32800+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16400 i) vb16400x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16416x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb32832k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16416x4 : HistBank.Block 25 4 16416 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32832k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32832+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16416 i) vb16416x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16432x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb32864k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16432x4 : HistBank.Block 25 4 16432 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32864k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32864+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16432 i) vb16432x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16448x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb32896k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16448x4 : HistBank.Block 25 4 16448 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32896k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32896+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16448 i) vb16448x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16464x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb32928k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16464x4 : HistBank.Block 25 4 16464 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32928k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32928+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16464 i) vb16464x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16480x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb32960k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16480x4 : HistBank.Block 25 4 16480 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32960k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32960+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16480 i) vb16480x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16496x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb32992k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16496x4 : HistBank.Block 25 4 16496 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32992k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32992+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16496 i) vb16496x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16512x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33024k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16512x4 : HistBank.Block 25 4 16512 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33024k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33024+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16512 i) vb16512x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16528x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33056k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16528x4 : HistBank.Block 25 4 16528 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33056k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33056+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16528 i) vb16528x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16544x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33088k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16544x4 : HistBank.Block 25 4 16544 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33088k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33088+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16544 i) vb16544x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16560x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33120k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16560x4 : HistBank.Block 25 4 16560 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33120k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33120+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16560 i) vb16560x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16576x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33152k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16576x4 : HistBank.Block 25 4 16576 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33152k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33152+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16576 i) vb16576x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16592x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33184k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16592x4 : HistBank.Block 25 4 16592 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33184k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33184+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16592 i) vb16592x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16608x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33216k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16608x4 : HistBank.Block 25 4 16608 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33216k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33216+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16608 i) vb16608x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16624x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33248k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16624x4 : HistBank.Block 25 4 16624 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33248k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33248+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16624 i) vb16624x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16640x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33280k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16640x4 : HistBank.Block 25 4 16640 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33280k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33280+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16640 i) vb16640x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16656x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33312k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16656x4 : HistBank.Block 25 4 16656 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33312k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33312+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16656 i) vb16656x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16672x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33344k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16672x4 : HistBank.Block 25 4 16672 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33344k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33344+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16672 i) vb16672x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16688x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33376k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16688x4 : HistBank.Block 25 4 16688 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33376k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33376+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16688 i) vb16688x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16704x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33408k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16704x4 : HistBank.Block 25 4 16704 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33408k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33408+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16704 i) vb16704x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16720x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33440k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16720x4 : HistBank.Block 25 4 16720 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33440k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33440+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16720 i) vb16720x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16736x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33472k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16736x4 : HistBank.Block 25 4 16736 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33472k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33472+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16736 i) vb16736x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16752x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33504k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16752x4 : HistBank.Block 25 4 16752 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33504k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33504+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16752 i) vb16752x4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16768x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33536k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16768x4 : HistBank.Block 25 4 16768 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33536k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33536+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16768 i) vb16768x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16784x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33568k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16784x4 : HistBank.Block 25 4 16784 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33568k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33568+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16784 i) vb16784x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16800x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33600k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16800x4 : HistBank.Block 25 4 16800 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33600k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33600+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16800 i) vb16800x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16816x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33632k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16816x4 : HistBank.Block 25 4 16816 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33632k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33632+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16816 i) vb16816x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16832x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33664k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16832x4 : HistBank.Block 25 4 16832 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33664k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33664+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16832 i) vb16832x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16848x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33696k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16848x4 : HistBank.Block 25 4 16848 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33696k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33696+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16848 i) vb16848x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16864x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33728k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16864x4 : HistBank.Block 25 4 16864 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33728k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33728+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16864 i) vb16864x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16880x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33760k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16880x4 : HistBank.Block 25 4 16880 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33760k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33760+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16880 i) vb16880x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16896x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33792k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16896x4 : HistBank.Block 25 4 16896 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33792k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33792+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16896 i) vb16896x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16912x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33824k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16912x4 : HistBank.Block 25 4 16912 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33824k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33824+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16912 i) vb16912x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16928x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33856k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16928x4 : HistBank.Block 25 4 16928 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33856k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33856+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16928 i) vb16928x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16944x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33888k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16944x4 : HistBank.Block 25 4 16944 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33888k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33888+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16944 i) vb16944x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16960x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33920k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16960x4 : HistBank.Block 25 4 16960 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33920k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33920+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16960 i) vb16960x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16976x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33952k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16976x4 : HistBank.Block 25 4 16976 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33952k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33952+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16976 i) vb16976x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16992x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb33984k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16992x4 : HistBank.Block 25 4 16992 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33984k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33984+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16992 i) vb16992x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17008x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb34016k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17008x4 : HistBank.Block 25 4 17008 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34016k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34016+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17008 i) vb17008x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17024x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb34048k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17024x4 : HistBank.Block 25 4 17024 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34048k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34048+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17024 i) vb17024x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17040x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb34080k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17040x4 : HistBank.Block 25 4 17040 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34080k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34080+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17040 i) vb17040x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17056x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb34112k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17056x4 : HistBank.Block 25 4 17056 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34112k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34112+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17056 i) vb17056x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17072x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb34144k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17072x4 : HistBank.Block 25 4 17072 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34144k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34144+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17072 i) vb17072x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17088x4 : Cache (FastRows.permute 25 4 (projected 25 CommonBands.hb34176k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17088x4 : HistBank.Block 25 4 17088 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34176k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34176+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17088 i) vb17088x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17104x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34208k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17104x3 : HistBank.Block 25 3 17104 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34208k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34208+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17104 i) vb17104x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17112x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34224k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17112x3 : HistBank.Block 25 3 17112 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34224k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34224+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17112 i) vb17112x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17120x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34240k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17120x3 : HistBank.Block 25 3 17120 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34240k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34240+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17120 i) vb17120x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17128x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34256k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17128x3 : HistBank.Block 25 3 17128 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34256k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34256+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17128 i) vb17128x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17136x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34272k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17136x3 : HistBank.Block 25 3 17136 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34272k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34272+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17136 i) vb17136x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17144x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34288k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17144x3 : HistBank.Block 25 3 17144 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34288k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34288+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17144 i) vb17144x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17152x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34304k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17152x3 : HistBank.Block 25 3 17152 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34304k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34304+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17152 i) vb17152x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17160x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34320k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17160x3 : HistBank.Block 25 3 17160 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34320k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34320+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17160 i) vb17160x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17168x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34336k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17168x3 : HistBank.Block 25 3 17168 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34336k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34336+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17168 i) vb17168x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17176x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34352k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17176x3 : HistBank.Block 25 3 17176 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34352k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34352+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17176 i) vb17176x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17184x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34368k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17184x3 : HistBank.Block 25 3 17184 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34368k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34368+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17184 i) vb17184x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17192x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34384k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17192x3 : HistBank.Block 25 3 17192 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34384k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34384+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17192 i) vb17192x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17200x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34400k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17200x3 : HistBank.Block 25 3 17200 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34400k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34400+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17200 i) vb17200x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17208x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34416k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17208x3 : HistBank.Block 25 3 17208 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34416k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34416+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17208 i) vb17208x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17216x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34432k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17216x3 : HistBank.Block 25 3 17216 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34432k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34432+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17216 i) vb17216x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17224x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34448k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17224x3 : HistBank.Block 25 3 17224 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34448k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34448+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17224 i) vb17224x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17232x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34464k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17232x3 : HistBank.Block 25 3 17232 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34464k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34464+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17232 i) vb17232x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17240x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34480k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17240x3 : HistBank.Block 25 3 17240 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34480k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34480+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17240 i) vb17240x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17248x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34496k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17248x3 : HistBank.Block 25 3 17248 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34496k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34496+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17248 i) vb17248x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17256x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34512k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17256x3 : HistBank.Block 25 3 17256 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34512k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34512+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17256 i) vb17256x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17264x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34528k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17264x3 : HistBank.Block 25 3 17264 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34528k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34528+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17264 i) vb17264x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17272x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34544k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17272x3 : HistBank.Block 25 3 17272 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34544k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34544+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17272 i) vb17272x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17280x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34560k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17280x3 : HistBank.Block 25 3 17280 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34560k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34560+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17280 i) vb17280x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17288x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34576k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17288x3 : HistBank.Block 25 3 17288 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34576k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34576+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17288 i) vb17288x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17296x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34592k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17296x3 : HistBank.Block 25 3 17296 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34592k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34592+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17296 i) vb17296x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17304x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34608k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17304x3 : HistBank.Block 25 3 17304 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34608k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34608+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17304 i) vb17304x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17312x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34624k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17312x3 : HistBank.Block 25 3 17312 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34624k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34624+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17312 i) vb17312x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17320x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34640k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17320x3 : HistBank.Block 25 3 17320 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34640k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34640+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17320 i) vb17320x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17328x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34656k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17328x3 : HistBank.Block 25 3 17328 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34656k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34656+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17328 i) vb17328x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17336x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34672k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17336x3 : HistBank.Block 25 3 17336 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34672k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34672+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17336 i) vb17336x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17344x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34688k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17344x3 : HistBank.Block 25 3 17344 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34688k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34688+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17344 i) vb17344x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17352x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34704k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17352x3 : HistBank.Block 25 3 17352 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34704k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34704+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17352 i) vb17352x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17360x3 : Cache (FastRows.permute 25 3 (projected 25 CommonBands.hb34720k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17360x3 : HistBank.Block 25 3 17360 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34720k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34720+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17360 i) vb17360x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17368x1 : Cache (FastRows.permute 25 1 (projected 25 CommonBands.hb34736k2)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17368x1 : HistBank.Block 25 1 17368 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34736k2 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34736+2*i)=_
    exact e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17368 i) vb17368x1 (by decide +kernel)

end PrimePowerAP.Q25Hist
