import Mathlib.Data.Real.Basic
import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.SourceArithmeticCore
import Conjectures.OptimizationConstants.SidonAutoconvolutionLower.PrimeGap186.StepIntervals

section
open PrimeGap186
namespace Physical186.SourceCertificate
open PackedNat

def RankData.directOrdinary (rho : ℕ) (first len : ℕ) : ℕ :=
  zipFields lanes lanes (fun _ u g => rankEntry (rankScale*u) g)
    17 len first (rho >>> (lanes*first)) (FiberTable.directGUp >>> (lanes*first))

def RankData.directOther (p : RankData) (rho lower : ℕ) (first len : ℕ) : ℕ :=
  zipFour lanes lanes (fun j a b _ g =>
    if ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order then 0
    else rankEntry (rankScale*(a-b)) g)
    17 len first (rho >>> (lanes*first)) (lower >>> (lanes*(first+1))) 0
    (FiberTable.directGUp >>> (lanes*first))

def RankData.directOwner (p : RankData) (rho log : ℕ) (first len : ℕ) : ℕ :=
  let u := rankResidue lanes N p.bUp rho >>> (lanes*first)
  zipFour lanes lanes (fun _ a _ o g => rankEntry (a*o) g)
    17 len first u 0 log (FiberTable.directGUp >>> (lanes*first))

def RankData.directSame (p : RankData) (ordinary lower log : ℕ) (first len : ℕ) : ℕ :=
  let u := rankResidue lanes N p.bUp ordinary >>> (lanes*first)
  let l := rankResidue lanes (N+1) p.aDown lower >>> (lanes*(first+1))
  zipFour lanes lanes (fun _ a b s g => rankEntry ((a-b)*s) g)
    17 len first u l log (FiberTable.directGUp >>> (lanes*first))

def RankData.packedDirect (p : RankData) (v : RankFields) (o s : ℕ)
    (channel first len : ℕ) : ℕ :=
  match channel with
  | 0 => RankData.directOrdinary v.ordinary first len
  | 1 => p.directOwner v.owner o first len
  | 2 => p.directOther v.ordinary v.lower first len
  | _ => p.directSame v.ordinary v.lower s first len

noncomputable def RankData.directBound (p : RankData) (v : RankFields) (channel first len : ℕ) : Row :=
  let logO := p.globalLogWindow rawOwner lanes first len
  let logS := p.globalLogWindow p.rawSame lanes first len
  let a := p.packedDirect v logO logS channel first len
  ⟨a,digitSum lanes a,len⟩

end Physical186.SourceCertificate
end


section
open Finset
namespace Physical186.SourceCertificate.Swift
open PackedNat

def divZ (n x : ℕ) :=
  let y := floorPacked 334 (x * ((2^334)/zBase)) (highMask lanes 334 n)
  let m := highMask lanes 479 n
  y + floorPacked 479 (m+x-(DickmanNat.rep lanes n+y)*zBase) m

def reciproc (x : ℕ) := x*((2^334)/zBase)/2^334

theorem recip_lo {x : ℕ} (hx : x < 2^334) :
    reciproc x * zBase ≤ x ∧ x < (reciproc x + 2) * zBase := by
  have h₁ := Nat.div_mul_le_self (2^334) zBase
  have h₂ := Nat.mod_lt (2^334) zBase_pos
  have h₃ := Nat.div_add_mod (2^334) zBase
  have h₄ := Nat.div_mul_le_self (x*((2^334)/zBase)) (2^334)
  have h₅ := Nat.mod_lt (x*((2^334)/zBase)) (by decide : 0 < 2^334)
  have h₆ := Nat.div_add_mod (x*((2^334)/zBase)) (2^334)
  unfold reciproc
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^334)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right zBase h₄).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₁)
  · have ht : (2:ℕ)^334 < ((2^334)/zBase+1)*zBase := by decide
    have hv : x*((2^334)/zBase) < (x*((2^334)/zBase)/2^334+1)*2^334 := by
      rw [add_mul,one_mul,mul_comm (x * _ / _)]
      omega
    apply Nat.lt_of_mul_lt_mul_right (a := (2:ℕ)^334)
    nlinarith only [Nat.mul_le_mul_left x ht.le, Nat.mul_lt_mul_of_pos_right hv zBase_pos,
      Nat.mul_lt_mul_of_pos_right hx zBase_pos]

theorem correction {x : ℕ} (hx : x < 2^334) :
    let r := 2^479+x-(1+reciproc x)*zBase
    (1+reciproc x)*zBase ≤ 2^479+x ∧ r < 2^lanes ∧
      reciproc x + r / 2^479 = x / zBase := by
  obtain ⟨h₁,h₂⟩ := recip_lo hx
  dsimp only
  simp only [add_mul,one_mul] at h₂ ⊢
  unfold zBase lanes at *
  omega

theorem rounded_pack {n p : ℕ} (hp : p ≤ lanes) {f : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2^lanes) :
    floorPacked p (pack (2^lanes) n f) (highMask lanes p n) =
      pack (2^lanes) n (fun i => f i / 2^p) := by
  have ht : highMask lanes p n < (2^lanes)^n := by
    rw [highMask_eq_pack (by decide : 0 < lanes)]
    exact pack_lt _ (fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have hr : floorPacked p (pack (2^lanes) n f) (highMask lanes p n) < (2^lanes)^n :=
    (Nat.shiftRight_le _ _).trans_lt (Nat.and_le_right.trans_lt ht)
  conv_lhs => rw [← Nat.mod_eq_of_lt hr,← pack_get]
  rw [pack,pack]
  exact sum_congr rfl fun i hi =>
    congrArg (· * (2^lanes)^i) ((get_rounded (by decide) hp (mem_range.mp hi)).trans
      (congrArg (· / 2^p) (get_pack (mem_range.mp hi) _ hf)))

end Physical186.SourceCertificate.Swift
end


section
open Finset
namespace Physical186.SourceCertificate.Swift
open PackedNat

def mulN (n w bits mask x y : ℕ) :=
  let h := n.log2+1
  let u := resize lanes w h n x
  let v := resize lanes w h n y
  widen w lanes h n (mixedHadamard w n bits mask u v)

theorem mulN_eq {n w bits mask x y : ℕ} (hw : w ≤ lanes) (hb : bits+mask ≤ w) (hm : bits ≤ mask)
    (hx : ∀ i<n, get lanes x i < 2^bits) (hy : ∀ i<n, get lanes y i < 2^mask) :
    mulN n w bits mask x y = pack (2^lanes) n (fun i => get lanes x i*get lanes y i) := by
  have hn : n  ≤  2^(n.log2+1) := Nat.lt_log2_self.le
  have ha (i : ℕ) (hi : i<n) :
      get w (resize lanes w (n.log2+1) n x) i = get lanes x i :=
    get_resize hw hn (fun i hi => (hx _ hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hi
  have hd (i : ℕ) (hi : i<n) :
      get w (resize lanes w (n.log2+1) n y) i = get lanes y i :=
    get_resize hw hn (fun i hi => (hy _ hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hi
  have hu (i : ℕ) (hi : i<n) : get w (resize lanes w (n.log2+1) n x) i < 2^bits :=
    (ha i hi).trans_lt (hx i hi)
  have hv (i : ℕ) (hi : i<n) : get w (resize lanes w (n.log2+1) n y) i < 2^mask :=
    (hd i hi).trans_lt (hy i hi)
  have ht : 2^bits * 2^mask  ≤  (2:ℕ)^w := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hb
  unfold mulN
  dsimp only
  rw [mixedHadamard_eq (by omega) hm hu hv,widen_eq hw (by decide) hn]
  conv_lhs => rw [pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  rw [get_pack (mem_range.mp hi) _
    (fun j hj => (Nat.mul_lt_mul_of_lt_of_lt (hu _ hj) (hv _ hj)).trans_le ht)]
  rw [ha _ (mem_range.mp hi),hd _ (mem_range.mp hi)]

end Physical186.SourceCertificate.Swift
end


section
open Finset
namespace Physical186.SourceCertificate.Swift
open PackedNat

theorem divZ_eq {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2^334) :
    divZ n (pack (2^lanes) n f) = pack (2^lanes) n (fun i => f i / zBase) := by
  let g (i : ℕ) := reciproc (f i)
  let h (i : ℕ) := 2^479+f i-(1+g i)*zBase
  have hv (i : ℕ) (hi : i < n) : (1+g i)*zBase ≤ 2^479+f i ∧ h i < 2^lanes ∧
      g i + h i / 2^479 = f i / zBase := correction (hf i hi)
  have hy : floorPacked 334 (pack (2^lanes) n f * (2^334/zBase)) (highMask lanes 334 n) =
      pack (2^lanes) n g := by
    have fit (i : ℕ) (hi : i < n) : f i * (2^334/zBase) < 2^lanes :=
      (Nat.mul_lt_mul_of_lt_of_lt (hf i hi) (by decide : 2^334/zBase < 2^116)).trans_le (by decide)
    have e : pack (2^lanes) n f * (2^334/zBase) =
        pack (2^lanes) n (fun i => f i * (2^334/zBase)) := by
      simp only [pack,sum_mul]
      exact sum_congr rfl fun _ _ => mul_right_comm .. 
    rw [e]
    exact rounded_pack (by decide) fit
  have hc : highMask lanes 479 n + pack (2^lanes) n f -
      (DickmanNat.rep lanes n + pack (2^lanes) n g)*zBase = pack (2^lanes) n h := by
    apply Nat.sub_eq_of_eq_add
    rw [highMask_eq_pack (by decide : 0 < lanes),← mul_one (DickmanNat.rep lanes n),
      DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat]
    simp only [pack,← sum_add_distrib,sum_mul]
    apply sum_congr rfl
    intro i hi
    have et : 2^479+f i = h i+(1+g i)*zBase := (Nat.sub_add_cancel (hv i (mem_range.mp hi)).1).symm
    rw [show 2^lanes-2^479 = 2^479 by decide,← add_mul,et]
    ring
  rw [divZ,hy,hc,rounded_pack (by decide) (fun i hi => (hv i hi).2.1)]
  simp only [pack,← sum_add_distrib,← add_mul]
  exact sum_congr rfl fun i hi => congrArg (· * (2^lanes)^i) (hv i (mem_range.mp hi)).2.2

end Physical186.SourceCertificate.Swift
end


section
open Finset
namespace Physical186.SourceCertificate.Swift
open PackedNat

def fullQuotient (n x : ℕ) :=
  let y := divZ n (floorPacked 104 x (highMask lanes 104 n)) <<< 104
  y + divZ n (x-y*zBase)

def profileFast (n bits shift x q : ℕ) :=
  let g2 := mulN n 138 69 69 q q
  let u := mulN n (138+bits) 138 bits g2 x
  fullQuotient n (u <<< shift)

theorem fullQuotient_eq {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2^436) :
    fullQuotient n (pack (2^lanes) n f) = pack (2^lanes) n (fun i => f i / zBase) := by
  let g (i : ℕ) := f i / 2^104 / zBase * 2^104
  let h (i : ℕ) := f i - g i*zBase
  have hv (i : ℕ) : g i*zBase ≤ f i ∧ h i < 2^334 ∧ g i + h i / zBase = f i / zBase := by
    unfold h g zBase
    omega
  have hx : divZ n (floorPacked 104 (pack (2^lanes) n f) (highMask lanes 104 n)) <<< 104 =
      pack (2^lanes) n g := by
    rw [rounded_pack (by decide) (fun i hi => (hf i hi).trans_le (by decide)),
      divZ_eq (fun i hi => by have := hf i hi;omega),Nat.shiftLeft_eq]
    simp only [pack,sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm ..
  have hc : pack (2^lanes) n f - pack (2^lanes) n g*zBase = pack (2^lanes) n h := by
    apply Nat.sub_eq_of_eq_add
    simp only [pack,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_right_comm (g i),← add_mul]
    exact congrArg (· * (2^lanes)^i) (Nat.sub_add_cancel (hv i).1).symm
  rw [fullQuotient,hx,hc,divZ_eq (fun i _ => (hv i).2.1)]
  simp only [pack,← sum_add_distrib,← add_mul]
  exact sum_congr rfl fun i _ => congrArg (· * (2^lanes)^i) (hv i).2.2

theorem profileFast_eq {n bits shift x q : ℕ}
    (h₁ : 138 ≤ bits) (h₂ : bits+shift ≤ 298)
    (hx : ∀ i<n, get lanes x i < 2^bits) (hq : ∀ i<n, get lanes q i < 2^69) :
    profileFast n bits shift x q = pack (2^lanes) n
      (fun i => ((get lanes x i * (get lanes q i)^2) <<< shift) / zBase) := by
  let g := mulN n 138 69 69 q q
  have ha (i : ℕ) (hi : i<n) : get lanes q i * get lanes q i < 2^138 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hq i hi) (hq i hi)).trans_le (by decide)
  have he (i : ℕ) (hi : i<n) : get lanes g i = get lanes q i * get lanes q i := by
    rw [show g = mulN n 138 69 69 q q from rfl,
      mulN_eq (by decide) (by decide) le_rfl hq hq,get_pack hi _ (fun j hj => (ha j hj).trans_le (by decide))]
  have hg (i : ℕ) (hi : i<n) : get lanes g i < 2^138 := (he i hi).trans_lt (ha i hi)
  let f (i : ℕ) := (get lanes x i * (get lanes q i)^2) <<< shift
  have hfit (i : ℕ) (hi : i < n) : f i < 2^436 := by
    unfold f
    rw [Nat.shiftLeft_eq,pow_two]
    refine (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt (hx i hi) (ha i hi))
      (Nat.two_pow_pos _)).trans_le ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : mulN n (138+bits) 138 bits g x <<< shift = pack (2^lanes) n f := by
    have hh : 138+bits ≤ lanes := by unfold lanes;omega
    rw [mulN_eq hh le_rfl h₁ hg hx,Nat.shiftLeft_eq,pack,pack,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    unfold f
    rw [he i (mem_range.mp hi),Nat.shiftLeft_eq]
    ring
  rw [profileFast,hc,fullQuotient_eq hfit]

end Physical186.SourceCertificate.Swift
end


section
open PrimeGap186
namespace Physical186.SourceCertificate.Swift
open PackedNat

def between (first len x : ℕ) := lowField lanes len (x >>> (lanes*first))
def threshold (p : RankData) : ℕ := (⌊(p.top-p.hi)/p.order/trialMesh⌋).toNat

def otherFast (p : RankData) (v : RankFields) (first len : ℕ) :=
    let y := between first len v.ordinary
    let z := between (first+1) len v.lower
    let l := min len (threshold p-first)
    let diff := clipDiff (lanes-1) len y z
    (diff-lowField lanes l diff) <<< 96

def choose (ch x y z t : ℕ) := if ch=0 then x else if ch=1 then y else if ch=2 then z else t

def baseFast (p : RankData) (v : RankFields) (ch first len : ℕ) :=
  choose ch (between first len v.ordinary <<< 96) (
    let y := between first len (rankResidue lanes N p.bUp v.owner)
    let z := p.globalLogWindow rawOwner lanes first len
    mulN len 194 97 97 y z) (otherFast p v first len) (
    let y := between first len (rankResidue lanes N p.bUp v.ordinary)
    let z := between (first+1) len (rankResidue lanes (N+1) p.aDown v.lower)
    let diff := clipDiff (lanes-1) len y z
    let lg := p.globalLogWindow p.rawSame lanes first len
    mulN len 194 97 97 diff lg)

def direct (p : RankData) (v : RankFields) (ch first len : ℕ) : Row :=
  let q := between first len FiberTable.directGUp
  let t := profileFast len 193 104 (baseFast p v ch first len) q
  ⟨t,digitSum lanes t,len⟩

def power (p : RankData) (v : RankFields) (channel first stop maxPower : ℕ) : List Row :=
  shortPowers first stop maxPower (direct p v channel first (stop-first))

end Physical186.SourceCertificate.Swift
end


section
namespace Physical186.SourceCertificate

structure Chunk where
  count : ℕ
  packed : ℕ
  constants : ℕ
  parameters : ℕ

/-- A 40-bit gate holds a tag, an 8-bit table index and two 14-bit references.
    Tags 5, 6 and 7 read the first argument from the row parameter table. -/
def readFixedGate (constants parameters packed : ℕ) : Gate :=
  let tag := packed &&& 7
  let idx := (packed >>> 3) &&& 255
  let i := (packed >>> 11) &&& 16383
  let j := (packed >>> 25) &&& 16383
  let constant := (constants >>> (32 * idx)) &&& 4294967295
  let parameter := (parameters >>> (32 * idx)) &&& 4294967295
  match tag with
  | 0 => .input idx
  | 1 => .add constant i j
  | 2 => .mul constant i j
  | 3 => .scale constant i
  | 4 => .shift constant i
  | 5 => .add parameter i j
  | 6 => .mul parameter i j
  | _ => .shift parameter i

def fixedDecode (constants parameters : ℕ) : ℕ → ℕ → List Gate
  | 0, _ => []
  | n + 1, bits =>
    readFixedGate constants parameters bits ::
      fixedDecode constants parameters n (bits >>> 40)

def unpack (chunk : Chunk) : List Gate :=
  fixedDecode chunk.constants chunk.parameters chunk.count chunk.packed

variable {σ : Type}

private def foldFixed (step : σ → Gate → σ) (constants parameters : ℕ) : ℕ → ℕ → σ → σ
  | 0, _, s => s
  | n + 1, bits, s =>
    foldFixed step constants parameters n (bits >>> 40)
      (step s (readFixedGate constants parameters bits))

def foldChunk (step : σ → Gate → σ) (chunk : Chunk) (s : σ) : σ :=
  foldFixed step chunk.constants chunk.parameters chunk.count chunk.packed s

def foldCode (step : σ → Gate → σ) : List Chunk → σ → σ
  | [], s => s
  | c :: cs, s => foldCode step cs (foldChunk step c s)

private theorem foldFixed_eq (step : σ → Gate → σ) (constants parameters n bits : ℕ) (s : σ) :
    foldFixed step constants parameters n bits s =
      (fixedDecode constants parameters n bits).foldl step s := by
  induction n generalizing bits s with
  | zero => rfl
  | succ n ih =>
    rw [foldFixed, fixedDecode, List.foldl_cons]
    exact ih _ _

theorem foldChunk_eq (step : σ → Gate → σ) (chunk : Chunk) (s : σ) :
    foldChunk step chunk s = (unpack chunk).foldl step s :=
  foldFixed_eq step chunk.constants chunk.parameters chunk.count chunk.packed s

theorem foldCode_eq (step : σ → Gate → σ) (cs : List Chunk) (s : σ) :
    foldCode step cs s = (cs.flatMap unpack).foldl step s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [foldCode, ih, foldChunk_eq, List.flatMap_cons, List.foldl_append]

end Physical186.SourceCertificate
end


section
open PrimeGap186

namespace Physical186.SourceCertificate
open PackedNat

noncomputable def RankData.fastFields (p : RankData) (J : ℕ) : RankFields :=
  ⟨RhoFast.upper p.bUp J,RhoFast.upper p.rHi J,RhoFast.lower p.rLo J⟩

structure RankAtom where
  channel : ℕ
  power : ℕ
  offset : ℕ
  length : ℕ

def RankAtom.end (a : RankAtom) : ℕ := a.offset+a.length

def layout (tag : ℕ) (atoms : List RankAtom) : ℕ × ℕ × ℕ :=
  let use := atoms.filter (fun a => a.channel == tag)
  ((use.map RankAtom.offset).foldl min N,(use.map RankAtom.end).foldl max 0,(use.map RankAtom.power).foldl max 0)

noncomputable def RankData.powerRowFor (p : RankData) (v : RankFields) (channel first stop maxPower : ℕ) : List Row :=
  let a := p.directBound v channel first (stop-first)
  powers stop maxPower (shifted lanes first a)

noncomputable def RankData.packedAtomList (p : RankData) (atoms : List RankAtom) : List Stored :=
  let v := p.fastFields (N+1)
  let (f₀,k₀,e₀) := layout 0 atoms
  let (f₁,k₁,e₁) := layout 1 atoms
  let (f₂,k₂,e₂) := layout 2 atoms
  let (f₃,k₃,e₃) := layout 3 atoms
  let a₀ := Swift.power p v 0 f₀ k₀ e₀
  let a₁ := Swift.power p v 1 f₁ k₁ e₁
  let a₂ := Swift.power p v 2 f₂ k₂ e₂
  let a₃ := Swift.power p v 3 f₃ k₃ e₃
  atoms.map fun a =>
    let value := if a.channel=0 then a₀ else if a.channel=1 then a₁ else if a.channel=2 then a₂ else a₃
    restrict a.offset a.length (value.getD a.power zero)

noncomputable def RankData.packedAtoms (p : RankData) (atoms : List RankAtom) (i : ℕ) : Stored :=
  (p.packedAtomList atoms).getD i Stored.empty

noncomputable def positiveGateCheck (p : RankData) (atoms : List RankAtom) (gates : List Gate) : Bool :=
  let inputs := p.packedAtomList atoms
  let (ok,values) := execute lanes precision (inputs.getD · Stored.empty) gates [] true
  ok && (values.headD Stored.empty).row.packed != 0

end Physical186.SourceCertificate
end


section
open PrimeGap186

namespace Physical186.SourceCertificate
def RankData.geometryCheck (p : RankData) : Bool :=
  p.readyCheck && decide (1 < p.order ∧ p.bUp ≤ N ∧ p.aDown ≤ N+1)

def checkRankRow (b : Fin 6) (q : ℕ) : Bool :=
  if q < physicalSourceRowCount b ∧ physicalSourceComponentKind b q = 1
  then (RankData.ofRow b q).geometryCheck else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem geometry_checks : (List.finRange 6).all (fun b =>
    (List.range (physicalSourceRowCount b)).all (checkRankRow b)) = true := by decide +kernel

theorem rank_geometry_check (b : Fin 6) (q : ℕ) (hq : q < physicalSourceRowCount b)
    (hk : physicalSourceComponentKind b q = 1) : (RankData.ofRow b q).geometryCheck = true := by
  have h := (List.all_eq_true.mp geometry_checks) b (by simp)
  have h' := (List.all_eq_true.mp h) q (List.mem_range.mpr hq)
  simpa [checkRankRow,hq,hk] using h'

end Physical186.SourceCertificate
end


section
open PrimeGap186
set_option maxRecDepth 8192 in
private theorem rankMesh_nonneg : 0 ≤ (trialMesh:ℝ) := Physical186.mesh_pos.le

namespace Physical186.SourceCertificate

theorem rank_algebra (a u l o x S : ℕ) (hS : 0 < S) (h : ℝ) :
    h*((a:ℝ)/S) = h/(S:ℝ)^2*((S*a:ℕ):ℝ) ∧
    h*((u:ℝ)/S)*((o:ℝ)/S) = h/(S:ℝ)^2*((u*o:ℕ):ℝ) ∧
    h*max 0 ((a:ℝ)/S-(l:ℝ)/S) = h/(S:ℝ)^2*((S*(a-l):ℕ):ℝ) ∧
    h*max 0 ((a:ℝ)/S-(l:ℝ)/S)*((x:ℝ)/S) = h/(S:ℝ)^2*(((a-l)*x:ℕ):ℝ) := by
  have hs := Nat.cast_pos (α := ℝ) |>.mpr hS
  have he : max 0 ((a:ℝ)/S-(l:ℝ)/S) = ((a-l:ℕ):ℝ)/S := by
    by_cases hh : l ≤ a
    · rw [Nat.cast_sub hh,sub_div,max_eq_right]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) hs.le)
    · have hh' : a ≤ l := by omega
      have hc : (a:ℝ)/S ≤ (l:ℝ)/S := div_le_div_of_nonneg_right (Nat.cast_le.mpr hh') hs.le
      rw [Nat.sub_eq_zero_of_le hh',Nat.cast_zero,zero_div,max_eq_left (sub_nonpos.mpr hc)]
  rw [he]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [hs.ne']

private theorem rawScale_cast : (RankData.rawScale:ℝ) = (rankScale:ℝ)^2 := by
  rw [RankData.rawScale_eq,Nat.cast_pow]

private theorem rankScale_pos : 0 < rankScale := by decide +kernel

private theorem palmRaw_nonneg (r : ℕ) : 0 ≤ ((trialMesh:ℝ)/RankData.rawScale)*(r:ℝ) :=
  mul_nonneg (div_nonneg rankMesh_nonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private theorem rankA (p : RankData) (v : RankFields) (o s : ℕ → ℕ) (j : ℕ) :
    (p.tableAt v.ordinary v.owner v.lower o s).upper.ordinary j =
    (p.palmAt v o s).ordinary j := by
  let a := PackedNat.get 97 v.ordinary j
  change (trialMesh:ℝ)*((a:ℝ)/rankScale) = ((trialMesh:ℝ)/RankData.rawScale)*((rankScale*a:ℕ):ℝ)
  rw [rawScale_cast]
  exact (rank_algebra a 0 0 0 0 rankScale rankScale_pos _).1

private theorem rankB (p : RankData) (v : RankFields) (o s : ℕ → ℕ) (j : ℕ) :
    (p.tableAt v.ordinary v.owner v.lower o s).upper.owner j =
    (p.palmAt v o s).owner j := by
  let u := PackedNat.get 97 v.owner (j-p.bUp)
  change (trialMesh:ℝ)*((u:ℝ)/rankScale)*((o j:ℝ)/rankScale) =
    ((trialMesh:ℝ)/RankData.rawScale)*((u*o j:ℕ):ℝ)
  rw [rawScale_cast]
  exact (rank_algebra 0 u 0 (o j) 0 rankScale rankScale_pos _).2.1

private theorem rankC (p : RankData) (v : RankFields) (o s : ℕ → ℕ) (j : ℕ) :
    (if ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order
      then 0 else (p.tableAt v.ordinary v.owner v.lower o s).upper.other j) =
    (p.palmAt v o s).other j := by
  let u := PackedNat.get 97 v.ordinary j
  let d := PackedNat.get 97 v.lower (j+1)
  change (if ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order then 0
    else (trialMesh:ℝ)*max 0 ((u:ℝ)/rankScale-(d:ℝ)/rankScale)) =
    ((trialMesh:ℝ)/RankData.rawScale)*
      ((if ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order then 0 else rankScale*(u-d):ℕ):ℝ)
  split_ifs
  · rw [Nat.cast_zero,mul_zero]
  · rw [rawScale_cast]
    exact (rank_algebra u 0 d 0 0 rankScale rankScale_pos _).2.2.1

private theorem rankD (p : RankData) (v : RankFields) (o s : ℕ → ℕ) (j : ℕ) :
    (p.tableAt v.ordinary v.owner v.lower o s).upper.same j =
    (p.palmAt v o s).same j := by
  let u := PackedNat.get 97 v.ordinary (j-p.bUp)
  let d := PackedNat.get 97 v.lower (j+1-p.aDown)
  change (trialMesh:ℝ)*max 0 ((u:ℝ)/rankScale-(d:ℝ)/rankScale)*((s j:ℝ)/rankScale) =
    ((trialMesh:ℝ)/RankData.rawScale)*(((u-d)*s j:ℕ):ℝ)
  rw [rawScale_cast]
  exact (rank_algebra u 0 d 0 (s j) rankScale rankScale_pos _).2.2.2

set_option maxRecDepth 8192 in
theorem rank_palm_comparison {b : Fin 6} {q : ℕ}
    (hk : physicalSourceComponentKind b q = 1) {p : RankData} (h : p.Ready (rankBand hk)) :
    (rankKernel hk).EnclosesOn p.palm N := by
  apply rank_sparse_transfer hk (rank_to_kernel_le hk (RankData.table_valid h))
  · intro j _
    exact (rankA p p.fields p.ownerLog p.sameLog j).le
  · intro j _
    split
    · exact palmRaw_nonneg _
    · exact (rankB p p.fields p.ownerLog p.sameLog j).le
  · intro j _
    have hc : (width (j+1) ≤ (rankBand hk).threshold (rankBand hk).hi) ↔
        (((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order) := by
      rw [width,RankBand.threshold,← h.htop,← h.hhi,← h.horder]
      exact_mod_cast (Iff.rfl : (((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order) ↔ _)
    rw [if_congr hc rfl rfl]
    exact (rankC p p.fields p.ownerLog p.sameLog j).le
  · intro j _
    split
    · exact palmRaw_nonneg _
    · exact (rankD p p.fields p.ownerLog p.sameLog j).le

end Physical186.SourceCertificate
end


section
open PrimeGap186
namespace Physical186.SourceCertificate
open PackedNat

theorem RankData.ownerCut_mono (p : RankData) : Monotone p.ownerCut := by
  intro a b hab
  unfold RankData.ownerCut
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hab))
    (Rat.cast_nonneg.mp mesh_pos.le)

theorem RankData.sameCut_mono (p : RankData) (hp : 1 < p.order) : Monotone p.sameCut := by
  intro a b hab
  unfold RankData.sameCut
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (p.ownerCut_mono hab) (by linarith only [hp])) _) (sub_nonneg.mpr hp.le)

noncomputable def RankData.logTables (p : RankData) (v : RankFields) (owner same : ℕ) : PalmTable :=
  p.tableAt v.ordinary v.owner v.lower
    (get 97 owner) (get 97 same)

private theorem RankData.logTables_valid_of {p : RankData} {B : RankBand}
    (v : RankFields) (o s : ℕ → ℕ) (h₀ : (p.tableAt v.ordinary v.owner v.lower o s).Valid B)
    (owner same : ℕ)
    (ho : ∀ j < N, feasibleLog B.lo B.hi (width (j+1)) ≤ (get 97 owner j:ℝ)/rankScale)
    (hs : ∀ j < N, feasibleLog B.lo B.hi (B.sameCut j) ≤ (get 97 same j:ℝ)/rankScale) :
    (p.logTables v owner same).Valid B := by
  exact ⟨h₀.hi,h₀.lo,h₀.rpos,h₀.rmin,h₀.rmax,h₀.ordinary,h₀.owner,h₀.lower,ho,hs⟩

theorem RankData.logTables_valid {p : RankData} {B : RankBand}
    (h : p.Ready B) (hp : 1 < p.order) :
    (p.logTables p.fields (p.logArray p.ownerCut 0 N) (p.logArray p.sameCut 0 N)).Valid B := by
  apply RankData.logTables_valid_of p.fields p.ownerLog p.sameLog (p.table_valid h)
  · intro j hj
    have he : (p.ownerCut j:ℝ) = width (j+1) := by simp [RankData.ownerCut,width]
    have ht := RankData.logArrayAux_sound h p.ownerCut p.ownerCut_mono 11 hj (first := 0)
    simpa only [zero_add,he,RankData.logArray] using ht.1
  · intro j hj
    have he : (p.sameCut j:ℝ) = B.sameCut j := by
      simp [RankData.sameCut,RankBand.sameCut,← h.htop,← h.horder,width]
    have ht := RankData.logArrayAux_sound h p.sameCut (p.sameCut_mono hp) 11 hj (first := 0)
    simpa only [zero_add,he,RankData.logArray] using ht.1

end Physical186.SourceCertificate
end


section
open PrimeGap186
namespace Physical186.SourceCertificate
open PackedNat

noncomputable def RankData.numericTable (p : RankData) (w : ℕ) (v : RankFields)
    (owner same : ℕ → ℕ) : PalmTable :=
  ⟨p.bUp,p.aDown,p.rLo,p.rHi,
    fun j => (get w v.ordinary j:ℝ)/rankScale,
    fun j => (get w v.owner j:ℝ)/rankScale,
    fun j => (get w v.lower j:ℝ)/rankScale,
    fun j => (owner j:ℝ)/rankScale,
    fun j => (same j:ℝ)/rankScale⟩

structure RankData.Numerical (p : RankData) (w : ℕ) (v : RankFields) : Prop where
  A : ∀ j < N, DickmanNat.endpoint p.bUp j ≤ (get w v.ordinary j:ℝ)/rankScale
  U : ∀ j < N, DickmanNat.endpoint p.rHi j ≤ (get w v.owner j:ℝ)/rankScale
  L : ∀ j ≤ N, (get w v.lower j:ℝ)/rankScale ≤ DickmanNat.endpoint p.rLo j

theorem RankData.numericTable_valid {p : RankData} {B : RankBand} {w : ℕ} {v : RankFields}
    (h : p.Ready B) (hv : p.Numerical w v) {o s : ℕ → ℕ}
    (ho : ∀ j < N, feasibleLog B.lo B.hi (width (j+1)) ≤ (o j:ℝ)/rankScale)
    (hs : ∀ j < N, feasibleLog B.lo B.hi (B.sameCut j) ≤ (s j:ℝ)/rankScale) :
    (p.numericTable w v o s).Valid B := by
  have h₀ := p.table_valid h
  exact ⟨h₀.hi,h₀.lo,h₀.rpos,h₀.rmin,h₀.rmax,hv.A,hv.U,hv.L,ho,hs⟩

def RankData.rawNumeric (p : RankData) (w : ℕ) (v : RankFields) (o s : ℕ → ℕ) (channel j : ℕ) : ℕ :=
  match channel with
  | 0 => rankScale * get w v.ordinary j
  | 1 => get w v.owner (j-p.bUp)*o j
  | 2 => if ((j+1:ℕ)*trialMesh : ℚ) ≤ (p.top-p.hi)/p.order then 0 else
      rankScale * (get w v.ordinary j-get w v.lower (j+1))
  | _ => (get w v.ordinary (j-p.bUp)-get w v.lower (j+1-p.aDown))*s j

noncomputable def RankData.numericPalm (p : RankData) (w : ℕ) (v : RankFields)
    (o s : ℕ → ℕ) : Palm :=
  let h := (trialMesh:ℝ)/(RankData.rawScale:ℝ)
  let a := p.rawNumeric w v o s
  ⟨fun j => h*a 0 j,fun j => h*a 1 j,fun j => h*a 2 j,fun j => h*a 3 j⟩

private theorem real_scale : (RankData.rawScale:ℝ) = (rankScale:ℝ)^2 := by
  rw [RankData.rawScale_eq,Nat.cast_pow]

private theorem nat_scale : 0 < rankScale := by decide +kernel

theorem numeric_rank_dominates {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 1)
    {p : RankData} {w : ℕ} {v : RankFields} {o s : ℕ → ℕ}
    (h : p.Ready (rankBand hk)) (ht : (p.numericTable w v o s).Valid (rankBand hk)) :
    (rankKernel hk).EnclosesOn (p.numericPalm w v o s) N := by
  apply rank_sparse_transfer hk (rank_to_kernel_le hk ht)
  · intro j _
    let a := get w v.ordinary j
    change (trialMesh:ℝ)*((a:ℝ)/rankScale) ≤ ((trialMesh:ℝ)/RankData.rawScale)*((rankScale*a:ℕ):ℝ)
    rw [real_scale]
    exact (rank_algebra a 0 0 0 0 rankScale nat_scale _).1.le
  · intro j _
    split
    · exact mul_nonneg (div_nonneg mesh_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · let u := get w v.owner (j-p.bUp)
      change (trialMesh:ℝ)*((u:ℝ)/rankScale)*((o j:ℝ)/rankScale) ≤
        ((trialMesh:ℝ)/RankData.rawScale)*((u*o j:ℕ):ℝ)
      rw [real_scale]
      exact (rank_algebra 0 u 0 (o j) 0 rankScale nat_scale _).2.1.le
  · intro j _
    have hc : (width (j+1) ≤ (rankBand hk).threshold (rankBand hk).hi) ↔
        (((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order) := by
      rw [width,RankBand.threshold,← h.htop,← h.hhi,← h.horder]
      exact_mod_cast (Iff.rfl : (((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order) ↔ _)
    rw [if_congr hc rfl rfl]
    let u := get w v.ordinary j
    let d := get w v.lower (j+1)
    change (if ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order then 0
      else (trialMesh:ℝ)*max 0 ((u:ℝ)/rankScale-(d:ℝ)/rankScale)) ≤
      ((trialMesh:ℝ)/RankData.rawScale)*
      ((if ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order then 0 else rankScale*(u-d):ℕ):ℝ)
    split_ifs
    · simp
    · rw [real_scale]
      exact (rank_algebra u 0 d 0 0 rankScale nat_scale _).2.2.1.le
  · intro j _
    split
    · exact mul_nonneg (div_nonneg mesh_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · let u := get w v.ordinary (j-p.bUp)
      let d := get w v.lower (j+1-p.aDown)
      change (trialMesh:ℝ)*max 0 ((u:ℝ)/rankScale-(d:ℝ)/rankScale)*((s j:ℝ)/rankScale) ≤
        ((trialMesh:ℝ)/RankData.rawScale)*(((u-d)*s j:ℕ):ℝ)
      rw [real_scale]
      exact (rank_algebra u 0 d 0 (s j) rankScale nat_scale _).2.2.2.le

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ConvolutionError

noncomputable def directIdeal (n : ℕ) (x : ℕ → ℕ) : ℝ[X] :=
  fastIdeal RankData.rawScale 0 n x

private theorem directEntry (x j : ℕ) :
    let u := (fastEntry RankData.rawScale x (FiberTable.G j+1):ℝ)/scale
    let v := (x:ℝ)/RankData.rawScale*gUpper j^2/zLower
    u ≤ v ∧ v-u ≤ 1/scale := by
  have h := fastEntry_sound (x := x) (q := FiberTable.G j+1) (by decide : 0 < RankData.rawScale)
  simpa only [Nat.cast_add,Nat.cast_one,← gUpper.eq_def] using h

theorem rankPackedDirect_sound {s first len packed : ℕ} {x : ℕ → ℕ} (hs : s = RankData.rawScale)
    (hp : packed = pack (2^lanes) len (fun i => fastEntry s (x (first+i)) (FiberTable.G (first+i)+1)))
    (hM : (∑ i ∈ range len, fastEntry s (x (first+i)) (FiberTable.G (first+i)+1)) < 2^lanes-1) :
    Sound lanes precision len (fastIdeal s first len x) ⟨packed,digitSum lanes packed,len⟩ := by
  subst s
  let a (i : ℕ) := fastEntry RankData.rawScale (x (first+i)) (FiberTable.G (first+i)+1)
  have hf (i : ℕ) (hi : i<len) : a i < 2^lanes :=
    ((single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans_lt hM).trans_le (Nat.sub_le ..)
  have hS : (scale:ℝ) = 2^precision := by rw [scale,Nat.cast_pow,Nat.cast_ofNat]
  have hE (i : Fin len) :
      estimate lanes precision len ⟨packed,digitSum lanes packed,len⟩ i = (a i.val:ℝ)/scale := by
    rw [estimate,scaled,hp,get_pack i.isLt a hf,hS]
  have hP (i : Fin len) : truncate len (fastIdeal RankData.rawScale first len x) i =
      (x (first+i.val):ℝ)/RankData.rawScale*gUpper (first+i.val)^2/zLower := by
    rw [fastIdeal,truncate_poly]
  refine ⟨?_,?_,?_,?_⟩
  · change packed < _
    rw [hp]
    exact pack_lt _ hf
  · intro i
    rw [hE,hP]
    exact (directEntry (x (first+i.val)) (first+i.val)).1
  · change ∑ j ∈ range len, get lanes packed j ≤ digitSum lanes packed
    rw [hp,digitSum_pack _ hM]
    exact (sum_congr rfl (fun j hj => get_pack (mem_range.mp hj) a hf)).le
  · change (∑ i : Fin len, (truncate len (fastIdeal RankData.rawScale first len x) i-
        estimate lanes precision len ⟨packed,digitSum lanes packed,len⟩ i)) ≤ (len:ℝ)/2^precision
    rw [← hS]
    simp only [hP,hE]
    calc
      _ ≤ ∑ _ : Fin len, (1:ℝ)/scale := sum_le_sum fun i _ => (directEntry _ (first+i.val)).2
      _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

theorem RankData.dyadicOwner_valid {p : RankData} {B : RankBand} (h : p.Ready B)
    {first len i : ℕ} (hi : i<len) :
    let z := get lanes (p.dyadicLog rawOwner lanes first len) i
    feasibleLog B.lo B.hi (width (first+i+1)) ≤ (z:ℝ)/rankScale ∧ z ≤ rankScale := by
  have hf : Monotone (fun j => (rawOwner j).value) := by
    intro a b hab
    dsimp only
    rw [rawOwner_value,rawOwner_value]
    exact p.ownerCut_mono hab
  have ht := RankData.dyadicLogAux_sound h rawOwner rawOwner_den_pos hf (by decide : 96<lanes) 13 hi
    (first := first)
  simpa only [rawOwner_value,RankData.dyadicLog,Rat.cast_mul,Rat.cast_natCast,width] using ht

theorem RankData.dyadicSame_valid {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1 < p.order)
    {first len i : ℕ} (hi : i<len) :
    let z := get lanes (p.dyadicLog p.rawSame lanes first len) i
    feasibleLog B.lo B.hi (B.sameCut (first+i)) ≤ (z:ℝ)/rankScale ∧ z ≤ rankScale := by
  have hf : Monotone (fun j => (p.rawSame j).value) := by
    intro a b hab
    dsimp only
    rw [p.rawSame_value hp,p.rawSame_value hp]
    exact p.sameCut_mono hp hab
  have ht := RankData.dyadicLogAux_sound h p.rawSame (p.rawSame_den_pos hp) hf
    (by decide : 96<lanes) 13 hi (first := first)
  have he (j : ℕ) : (p.sameCut j:ℝ) = B.sameCut j := by
    simp [RankData.sameCut,RankBand.sameCut,← h.htop,← h.horder,width]
  simpa only [p.rawSame_value hp,RankData.dyadicLog,he] using ht

private theorem directG_digit {j : ℕ} (hj : j<N) :
    get lanes FiberTable.directGUp j = FiberTable.G j+1 := FiberTable.directGUp_get hj

theorem directOrdinary_pack {rho first len : ℕ} (h0 : 0<len) (hN : first+len ≤ N) :
    RankData.directOrdinary rho first len =
      pack (2^lanes) len (fun i => fastEntry RankData.rawScale
        (rankScale*get lanes rho (first+i)) (FiberTable.G (first+i)+1)) := by
  have hlen : len ≤ 2^17 := (Nat.le_add_left ..).trans (hN.trans (by decide))
  rw [RankData.directOrdinary,zipFields_eq h0 hlen]
  unfold pack
  simp only [rankEntry_eq]
  apply sum_congr rfl
  intro i hi
  try dsimp only
  rw [get_shiftRight,get_shiftRight,directG_digit (by have := mem_range.mp hi; omega)]

theorem directOwner_pack {p : RankData} {rho log first len : ℕ} (h0 : 0<len)
    (hN : first+len ≤ N) (hc : p.bUp ≤ N) (hu : get lanes rho 0 = rankScale) :
    p.directOwner rho log first len =
      pack (2^lanes) len (fun i => fastEntry RankData.rawScale
        (get lanes rho (first+i-p.bUp)*get lanes log i) (FiberTable.G (first+i)+1)) := by
  have hlen : len ≤ 2^17 := (Nat.le_add_left ..).trans (hN.trans (by decide))
  rw [RankData.directOwner,zipFour_eq h0 hlen]
  unfold pack
  simp only [rankEntry_eq]
  apply sum_congr rfl
  intro i hi
  try dsimp only
  have hj : first+i<N := by have := mem_range.mp hi; omega
  rw [get_shiftRight,get_shiftRight,rankResidue_get (by decide : 96<lanes) hu hc hj,
    directG_digit hj]

theorem directSame_pack {p : RankData} {rho lower log first len : ℕ} (h0 : 0<len)
    (hN : first+len ≤ N) (hc : p.bUp ≤ N) (hd : p.aDown ≤ N+1)
    (hu : get lanes rho 0 = rankScale) (hl : get lanes lower 0 = rankScale) :
    p.directSame rho lower log first len =
      pack (2^lanes) len (fun i => fastEntry RankData.rawScale
        ((get lanes rho (first+i-p.bUp)-get lanes lower (first+i+1-p.aDown))*get lanes log i)
        (FiberTable.G (first+i)+1)) := by
  have hlen : len ≤ 2^17 := (Nat.le_add_left ..).trans (hN.trans (by decide))
  rw [RankData.directSame,zipFour_eq h0 hlen]
  unfold pack
  simp only [rankEntry_eq]
  apply sum_congr rfl
  intro i hi
  try dsimp only
  have hj : first+i<N := by have := mem_range.mp hi; omega
  have hj' : first+1+i<N+1 := by omega
  rw [get_shiftRight,get_shiftRight,get_shiftRight,
    rankResidue_get (by decide : 96<lanes) hu hc hj,
    rankResidue_get (by decide : 96<lanes) hl hd hj',
    directG_digit hj,show first+1+i=first+i+1 by omega]

theorem directOther_pack {p : RankData} {rho lower first len : ℕ} (h0 : 0<len)
    (hN : first+len ≤ N) :
    p.directOther rho lower first len =
      pack (2^lanes) len (fun i => fastEntry RankData.rawScale
        (p.rawNumeric lanes ⟨rho,0,lower⟩ (fun _ => 0) (fun _ => 0) 2 (first+i))
        (FiberTable.G (first+i)+1)) := by
  have hlen : len ≤ 2^17 := (Nat.le_add_left ..).trans (hN.trans (by decide))
  rw [RankData.directOther,zipFour_eq h0 hlen]
  unfold pack
  simp only [rankEntry_eq]
  apply sum_congr rfl
  intro i hi
  try dsimp only
  have hj : first+i<N := by have := mem_range.mp hi; omega
  rw [get_shiftRight,get_shiftRight,get_shiftRight,directG_digit hj,
    show first+1+i=first+i+1 by omega]
  simp only [RankData.rawNumeric]
  split_ifs
  · simp [fastEntry]
  · rfl

end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ConvolutionError ProfileInt

noncomputable def fastAngular (s e first len : ℕ) (x : ℕ → ℕ) : ℝ[X] :=
  ∑ i : Fin len, C ((x (first+i.val):ℝ)/s*gUpper (first+i.val)^2/zLower *
    t (first+i.val)^e) * X^i.val

theorem fastAngular_zero (s first len : ℕ) (x : ℕ → ℕ) :
    fastAngular s 0 first len x = fastIdeal s first len x := by
  simp only [fastAngular,fastIdeal,pow_zero,mul_one]

private theorem angularStep_fast (s e n : ℕ) (x : ℕ → ℕ) :
    angularStep n (fastAngular s e 0 n x) = fastAngular s (e+1) 0 n x := by
  unfold angularStep fastAngular
  apply sum_congr rfl
  intro i _
  have hc := congrFun (truncate_poly n
    (fun j : Fin n => (x (0+j.val):ℝ)/s*gUpper (0+j.val)^2/zLower * t (0+j.val)^e)) i
  dsimp only [truncate] at hc
  rw [hc]
  simp only [zero_add,pow_succ]
  ring

theorem fastPowers_sound {s n : ℕ} {x : ℕ → ℕ} {a : Row}
    (ha : Sound lanes precision n (fastIdeal s 0 n x) a) (hn : n ≤ N)
    (e k : ℕ) (hek : e ≤ k) (hm : 2^k*a.massBound*(2*scale) < 2^lanes) :
    Sound lanes precision n (fastAngular s e 0 n x) ((powers n k a).getD e zero) := by
  suffices h : ∀ (e₀ : ℕ) (u : Row), Sound lanes precision n (fastAngular s e₀ 0 n x) u →
      2^k*u.massBound*(2*scale)<2^lanes →
      Sound lanes precision n (fastAngular s (e₀+e) 0 n x) ((powers n k u).getD e zero) by
    have h₀ : Sound lanes precision n (fastAngular s 0 0 n x) a := by
      rwa [fastAngular_zero]
    simpa only [zero_add] using h 0 a h₀ hm
  clear hm ha a
  induction k generalizing e with
  | zero =>
    have he : e=0 := by omega
    subst e
    intro e₀ u hu _
    simpa [powers,List.getD] using hu
  | succ k ih =>
    cases e with
    | zero =>
      intro e₀ u hu _
      simpa [powers,List.getD] using hu
    | succ e =>
      intro e₀ u hu hM
      have hroom : u.massBound*(2*scale) < 2^lanes := by
        apply lt_of_le_of_lt ?_ hM
        apply Nat.mul_le_mul_right
        simpa using Nat.mul_le_mul_right u.massBound (Nat.one_le_iff_ne_zero.mpr (Nat.two_pow_pos _).ne')
      have hh := hu.liftAngular hn hroom
      rw [angularStep_fast] at hh
      have hk' : 2^k*(liftAngular n u).massBound*(2*scale) < 2^lanes := by
        simpa only [liftAngular,pow_succ,mul_assoc] using hM
      simpa only [powers,List.getD_cons_succ,show e₀+1+e=e₀+(e+1) by omega] using
        ih e (Nat.le_of_succ_le_succ hek) (e₀+1) (liftAngular n u) hh hk'

theorem fastRestrict_sound {s e n first len : ℕ} {x : ℕ → ℕ} {a : Row}
    (ha : Sound lanes precision n (fastAngular s e 0 n x) a) (h : first+len ≤ n) :
    Realizes lanes precision (restrict first len a) (fastAngular s e first len x) := by
  have hd (i : ℕ) (hi : i<len) : get lanes (restrict first len a).row.packed i = get lanes a.packed (first+i) := by
    unfold restrict
    dsimp only
    rw [get_lowField _ _ hi]
    simp only [PackedNat.get,Nat.shiftRight_add,Nat.mul_add]
  have hP (i : Fin len) : truncate len (fastAngular s e first len x) i =
      truncate n (fastAngular s e 0 n x) ⟨first+i.val,by omega⟩ := by
    rw [fastAngular,fastAngular,truncate_poly,truncate_poly,zero_add]
  refine ⟨?_,?_,?_,?_⟩
  · change lowField lanes len (a.packed >>> (lanes*first)) < _
    rw [lowField_pack]
    exact pack_lt _ (fun _ _ => get_lt ..)
  · intro i
    let j : Fin len := ⟨i.val,i.isLt⟩
    have hj := hP j
    change (get lanes (restrict first len a).row.packed j.val:ℝ)/2^precision ≤
      (fastAngular s e first len x).coeff j.val
    rw [hd j.val j.isLt]
    dsimp only [truncate] at hj
    rw [hj]
    exact ha.below ⟨first+j.val,by have := j.isLt; omega⟩
  · change (∑ i ∈ range len, get lanes (restrict first len a).row.packed i) ≤ a.massBound
    rw [sum_congr rfl (fun i hi => hd i (mem_range.mp hi))]
    refine le_trans ?_ ha.mass_le
    have he := sum_range_add (fun i => get lanes a.packed i) first len
    calc
      _ ≤ _ + _ := Nat.le_add_left ..
      _ = _ := he.symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)
  · change ConvolutionError.mass (truncate len (fastAngular s e first len x) -
      estimate lanes precision len (restrict first len a).row) ≤ (a.loss:ℝ)/2^precision
    refine le_trans ?_ ha.loss_le
    let f (i : ℕ) := (fastAngular s e 0 n x).coeff i - (get lanes a.packed i:ℝ)/2^precision
    have hleft : ConvolutionError.mass (truncate len (fastAngular s e first len x) -
        estimate lanes precision len (restrict first len a).row) = ∑ i ∈ range len, f (first+i) := by
      rw [ConvolutionError.mass,← Fin.sum_univ_eq_sum_range (fun i => f (first+i)) len]
      exact sum_congr rfl (fun i _ => by
        rw [Pi.sub_apply,hP]
        simp only [f,truncate,estimate,scaled,hd i.val i.isLt])
    rw [hleft]
    change _ ≤ ∑ i : Fin n, f i.val
    rw [Fin.sum_univ_eq_sum_range]
    have hp (i : ℕ) (hi : i<n) : 0 ≤ f i := sub_nonneg.mpr (ha.below ⟨i,hi⟩)
    calc
      _ ≤ (∑ i ∈ range first, f i) + ∑ i ∈ range len, f (first+i) :=
        le_add_of_nonneg_left (sum_nonneg fun i hi => hp i ((mem_range.mp hi).trans_le (by omega)))
      _ = ∑ i ∈ range (first+len), f i := (sum_range_add ..).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i hi _ => hp i (mem_range.mp hi))

end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate

structure Target where
  index : ℕ
  weight : SignedWeight

private def sumResults (w : ℕ) (s : List Stored) : List Target → ℤ
  | [] => 0
  | t::ts =>
    let v := s.getD t.index Stored.empty
    numerator w v.length v.row t.weight + sumResults w s ts

private def checkWeights (w : ℕ) (s : List Stored) : List Target → Bool
  | [] => true
  | t::ts =>
    let v := s.getD t.index Stored.empty
    (decide (0 < v.length ∧ v.row.massBound*t.weight.positiveMass < 2^w ∧
       v.row.massBound*t.weight.negativeMass < 2^w)) && checkWeights w s ts

noncomputable def weightedResult (s : List Stored) (p : List ℝ[X])
    (weight : ∀ n : ℕ, SignedWeight → Fin n → ℝ) (t : Target) : ℝ :=
  let n := (s.getD t.index Stored.empty).length
  ∑ i : Fin n, weight n t.weight i * (p.getD t.index 0).coeff i.val

private theorem sumResults_sound {w b c : ℕ} {s : List Stored} {P : List ℝ[X]}
    (hs : List.Forall₂ (Realizes w b) s P)
    (weight : ∀ n : ℕ, SignedWeight → Fin n → ℝ) (ts : List Target)
    (hWeight : ∀ t ∈ ts, WeightSound w c (s.getD t.index Stored.empty).length
      (weight (s.getD t.index Stored.empty).length t.weight) t.weight)
    (hCheck : checkWeights w s ts = true) :
    (ts.map (weightedResult s P weight)).sum ≤ (sumResults w s ts:ℝ)/2^(b+c) := by
  induction ts with
  | nil => simp [sumResults]
  | cons t ts ih =>
    rw [checkWeights,Bool.and_eq_true] at hCheck
    obtain ⟨hn,hpos,hneg⟩ := of_decide_eq_true hCheck.1
    have hRow := get_realizes_public hs t.index
    have hHead := contraction_le hn hRow (hWeight t (by simp)) hpos hneg
    have hTail := ih (fun u hu => hWeight u (by simp [hu])) hCheck.2
    simp only [List.map_cons,List.sum_cons,sumResults,Int.cast_add,add_div]
    exact add_le_add hHead hTail


def checkBlock (w b : ℕ) (atom : ℕ → Stored) (gates : List Gate) (ts : List Target) (expected : ℤ) : Bool :=
  let (ok,v) := execute w b atom gates [] true
  ok && checkWeights w v ts && (sumResults w v ts == expected)

noncomputable def blockValue (w b : ℕ) (atom : ℕ → Stored) (A : ℕ → ℝ[X])
    (gates : List Gate) (ts : List Target) (weight : ∀ n : ℕ, SignedWeight → Fin n → ℝ) : ℝ :=
  (ts.map (weightedResult (evaluate w b atom gates []) (expressions A gates []) weight)).sum

theorem block_upper {w b c : ℕ} (hw : 0 < w) (hb : b ≤ w)
    {atom : ℕ → Stored} {A : ℕ → ℝ[X]} (hAtom : ∀ i, Realizes w b (atom i) (A i))
    (gates : List Gate) (ts : List Target) (weight : ∀ n : ℕ, SignedWeight → Fin n → ℝ)
    (hWeight : ∀ t ∈ ts, WeightSound w c (evaluateRegister w b atom gates t.index).length
      (weight (evaluateRegister w b atom gates t.index).length t.weight) t.weight)
    (v : ℤ) (h : checkBlock w b atom gates ts v = true) :
    blockValue w b atom A gates ts weight ≤ (v:ℝ)/2^(b+c) := by
  simp only [checkBlock,execute_eq,Bool.true_and,Bool.and_eq_true,beq_iff_eq] at h
  unfold blockValue
  rw [← h.2]
  exact sumResults_sound (evaluate_realizes hw hb hAtom gates .nil h.1.1) weight ts hWeight h.1.2

end Physical186.SourceCertificate
end


section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical BigOperators

namespace Physical186.SourceCertificate
noncomputable section

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]


def rawComponent (n d : ℕ) (K : ℕ → R) (b : List ℕ) :=
  AngularLists.component d (taggedSeries n K) b

def signatures (σ : Multiset ℕ) : Finset (List ℕ) := AngularLists.blocks σ

theorem channel_eq_sum (n d : ℕ) (K : ℕ → R) (σ : Multiset ℕ) (h : σ.card ≤ d) :
    channel n d K σ = ∑ b ∈ signatures σ, C (AngularLists.multiplicity d σ b : R) *
      rawComponent n d K b := by
  unfold channel taggedSeries
  exact AngularLists.contracted_patterns n d _ _ h

theorem contraction_by_blocks (n d : ℕ) (K : ℕ → R) (φ : ℕ → R →ₗ[ℝ] ℝ)
    (A : ℕ → Table) (hd : ∀ σ ∈ trialMergedSignatures, σ.card ≤ d) :
    contraction n d K φ A =
      ∑ σ ∈ trialMergedSignatures, ∑ b ∈ signatures σ, ∑ r ∈ range n,
        (AngularLists.multiplicity d σ b : ℝ)*mergedWeight (A r) σ * φ r ((rawComponent n d K b).coeff r) := by
  unfold contraction
  rw [sum_comm]
  refine sum_congr rfl fun σ hσ => ?_
  simp only [channel_eq_sum n d K σ (hd σ hσ),finsetSum_coeff,map_sum,mul_sum,coeff_C_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun r _ => ?_
  have he : (AngularLists.multiplicity d σ b:R)*(rawComponent n d K b).coeff r =
      (AngularLists.multiplicity d σ b:ℝ) • (rawComponent n d K b).coeff r := by
    rw [Algebra.smul_def,map_natCast]
  rw [he,map_smul,smul_eq_mul]
  ring

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset
open scoped BigOperators Classical

namespace Physical186.SourceCertificate
open PackedNat

def radialArg (r : ℕ) : ℚ := ((r:ℚ)+20)*trialMesh-9/10

def radialRat (s : Basis) (r : ℕ) : ℚ :=
  ∑ i : Fin 7, ((trialCoefficientInteger s i:ℤ):ℚ)/10000000000 * (radialArg r)^i.val

theorem radialRat_eq (s : Basis) (r : ℕ) : (radialRat s r:ℝ) = p s r := by
  unfold p radialRat
  simp only [trialRadialPolynomial_eval, Rat.cast_sum, Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_intCast,
    Rat.cast_ofNat, radialArg, Rat.cast_sub,Rat.cast_add,Rat.cast_natCast]

def rootWeight (W : ℕ → ℚ) (σ : Multiset ℕ) (r : ℕ) : ℚ := W r *
  ∑ j : Basis × Basis,
    if trialAngularSignature j.1 + trialAngularSignature j.2 = σ then radialRat j.1 r*radialRat j.2 r else 0

set_option maxRecDepth 8192 in
theorem rootWeight_eq (W : ℕ → ℚ) (σ : Multiset ℕ) (r : ℕ) :
    (rootWeight W σ r:ℝ) = (W r:ℝ)*mergedWeight (outerTable r) σ := by
  unfold rootWeight mergedWeight
  simp only [Rat.cast_mul,Rat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold merge
  split_ifs <;> simp [radialRat_eq,outerTable,squareForm]

def weightNumerator (p : ℕ) (q : ℚ) : ℤ := ⌈((2^p:ℕ):ℚ)*q⌉
def positiveDigit (p : ℕ) (q : ℚ) := (weightNumerator p q).toNat
def negativeDigit (p : ℕ) (q : ℚ) := (-(weightNumerator p q)).toNat

private theorem cast_pos_sub_neg (z : ℤ) : (z.toNat:ℝ) - ((-z).toNat:ℝ) = z := by
  rcases le_total 0 z with h | h
  · have h' : -z ≤ 0 := neg_nonpos.mpr h
    rw [Int.toNat_of_nonpos h',Nat.cast_zero,sub_zero]
    exact_mod_cast Int.toNat_of_nonneg h
  · have h' : 0 ≤ -z := neg_nonneg.mpr h
    rw [Int.toNat_of_nonpos h,Nat.cast_zero,zero_sub]
    have he : ((-z).toNat:ℝ) = -(z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h'
    rw [he,neg_neg]

theorem packed_round_upper (c : ℕ) (q : ℚ) :
    (q:ℝ) ≤ ((positiveDigit c q:ℝ)-negativeDigit c q)/2^c := by
  rw [positiveDigit,negativeDigit,cast_pos_sub_neg]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2^c)).mpr
  have h := Int.le_ceil (((2^c:ℕ):ℚ)*q)
  exact_mod_cast (by rwa [mul_comm] : q*((2^c:ℕ):ℚ) ≤ weightNumerator c q)


def packedWeight (w c first len cap : ℕ) (f : ℕ → ℚ) : SignedWeight :=
  let pos := packTree w (fun i => positiveDigit c (f (first+(len-1-i)))) 0 len
  let neg := packTree w (fun i => negativeDigit c (f (first+(len-1-i)))) 0 len
  ⟨pos,neg,digitSum w pos,digitSum w neg,cap⟩

theorem packedWeight_sound {w c first len cap : ℕ} {f : ℕ → ℚ}
    (hp : (∑ i ∈ range len, positiveDigit c (f (first+(len-1-i)))) < 2^w-1)
    (hm : (∑ i ∈ range len, negativeDigit c (f (first+(len-1-i)))) < 2^w-1)
    (hcap : ∀ i < len, (f (first+i):ℝ) ≤ (cap:ℝ)/2^c) :
    WeightSound w c len (fun i => (f (first+i.val):ℝ)) (packedWeight w c first len cap f) := by
  let a (i : ℕ) := positiveDigit c (f (first+(len-1-i)))
  let z (i : ℕ) := negativeDigit c (f (first+(len-1-i)))
  have ha (i : ℕ) (hi : i < len) : a i < 2^w :=
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans_lt
      (hp.trans_le (Nat.sub_le _ _))
  have hz (i : ℕ) (hi : i < len) : z i < 2^w :=
    (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans_lt
      (hm.trans_le (Nat.sub_le _ _))
  have he (g : ℕ → ℕ) : packTree w g 0 len = pack (2^w) len g := by simp [packTree_eq]
  dsimp only [packedWeight]
  rw [he,he]
  refine ⟨pack_lt _ ha,pack_lt _ hz,?_,?_,?_,fun i => hcap i.val i.isLt⟩
  · rw [digitSum_pack _ hp]
    exact (sum_congr rfl fun i hi => get_pack (mem_range.mp hi) a ha).le
  · rw [digitSum_pack _ hm]
    exact (sum_congr rfl fun i hi => get_pack (mem_range.mp hi) z hz).le
  · intro i
    change (f (first+i.val):ℝ) ≤ ((get w (pack (2^w) len a) (len-1-i.val):ℝ)-
      (get w (pack (2^w) len z) (len-1-i.val):ℝ))/2^c
    have hr : len-1-i.val < len := by have := i.isLt; omega
    rw [get_pack hr _ ha,get_pack hr _ hz]
    have hi : len-1-(len-1-i.val) = i.val := by have := i.isLt; omega
    dsimp only [a,z]
    rw [hi]
    exact packed_round_upper c _

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

private def hadamardScalar (s a b : ℕ) (up : Bool) : ℕ :=
  if up then DickmanNat.up (a*b) s else a*b/s

def hadamard (w W s n a b : ℕ) (up : Bool) : ℕ :=
  zipFields w W (fun _ x y => hadamardScalar s x y up) 17 n 0 a b

theorem hadamard_get {w W s n a b j : ℕ} {up : Bool}
    (hn : 0 < n) (ht : n ≤ 2^17) (hj : j < n)
    (hfit : ∀ i < n, hadamardScalar s (get w a i) (get w b i) up < 2^W) :
    get W (hadamard w W s n a b up) j = hadamardScalar s (get w a j) (get w b j) up := by
  rw [hadamard,zipFields_eq hn ht,get_pack hj _ hfit]

theorem hadamard_lower (S a b : ℕ) (_hS : 0 < S) :
    ((hadamardScalar S a b false:ℕ):ℝ)/S ≤ ((a:ℝ)/S)*((b:ℝ)/S) := by
  rw [hadamardScalar,ite_eq_right (by decide),div_mul_div_comm,← div_div]
  rw [← Nat.cast_mul]
  exact div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg _)

theorem hadamard_upper (S a b : ℕ) (hS : 0 < S) :
    ((a:ℝ)/S)*((b:ℝ)/S) ≤ ((hadamardScalar S a b true:ℕ):ℝ)/S := by
  rw [hadamardScalar,ite_eq_left (by decide),div_mul_div_comm,← div_div]
  have h := DickmanNat.le_up (a*b) S hS
  rw [Nat.cast_mul] at h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

structure Ends where
  lo : ℝ
  hi : ℝ

def Ends.Contains (r : Ends) (x : ℝ) : Prop := r.lo ≤ x ∧ x ≤ r.hi

private theorem product_bracket {a b c d x y : ℝ}
    (h₀ : a ≤ x) (h₁ : x ≤ b) (h₂ : c ≤ y) (h₃ : y ≤ d) :
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  by_cases hx : 0 ≤ x
  · have he := mul_le_mul_of_nonneg_left h₃ hx
    by_cases hd : 0 ≤ d
    · exact he.trans ((mul_le_mul_of_nonneg_right h₁ hd).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact he.trans ((mul_le_mul_of_nonpos_right h₀ (le_of_not_ge hd)).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
  · have he := mul_le_mul_of_nonpos_left h₂ (le_of_not_ge hx)
    by_cases hc : 0 ≤ c
    · exact he.trans ((mul_le_mul_of_nonneg_right h₁ hc).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact he.trans ((mul_le_mul_of_nonpos_right h₀ (le_of_not_ge hc)).trans
        ((le_max_left _ _).trans (le_max_left _ _)))


structure IntEnds where
  lo : ℤ
  hi : ℤ

def IntEnds.upperProduct (u v : IntEnds) : ℤ :=
  max (max (u.lo*v.lo) (u.lo*v.hi)) (max (u.hi*v.lo) (u.hi*v.hi))

theorem IntEnds.upperProduct_sound {S : ℕ} (hS : 0 < S) {u v : IntEnds}
    {x y : ℝ} (hx : (Ends.mk ((u.lo:ℝ)/S) ((u.hi:ℝ)/S)).Contains x)
    (hy : (Ends.mk ((v.lo:ℝ)/S) ((v.hi:ℝ)/S)).Contains y) :
    x*y ≤ (u.upperProduct v:ℝ)/(S:ℝ)^2 := by
  have h := product_bracket hx.1 hx.2 hy.1 hy.2
  simpa only [IntEnds.upperProduct,Int.cast_max,Int.cast_mul,div_mul_div_comm,← pow_two,
    min_div_div_right,← max_div_div_right (sq_nonneg (S:ℝ))] using h

def fiberEndsDigit (s : Fin 3) (u : Basis) (r : ℕ) : IntEnds :=
  ⟨(FiberTable.scaled false false s u r:ℤ)-FiberTable.scaled true true s u r,
   (FiberTable.scaled true false s u r:ℤ)-FiberTable.scaled false true s u r⟩

theorem fiberEndsDigit_sound (s : Fin 3) (u : Basis) {r : ℕ} (hr : r < N) :
    let v := fiberEndsDigit s u r
    (Ends.mk ((v.lo:ℝ)/FiberTable.denom) ((v.hi:ℝ)/FiberTable.denom)).Contains
      (prefixCoeff s r u/(trialMesh:ℝ)) := by
  simpa only [fiberEndsDigit,Ends.Contains,Int.cast_sub,Int.cast_natCast] using
    FiberTable.actual_bounds s u hr

noncomputable def faceMerged (s : Fin 3) (σ : Multiset ℕ) (r : ℕ) : ℝ :=
  mergedWeight (squareForm (fun u => prefixCoeff s r u/(trialMesh:ℝ))) σ

def faceMergedInt (s : Fin 3) (σ : Multiset ℕ) (r : ℕ) : ℤ :=
  ∑ u : Basis × Basis,
    if trialAngularSignature u.1 + trialAngularSignature u.2 = σ
      then (fiberEndsDigit s u.1 r).upperProduct (fiberEndsDigit s u.2 r) else 0

theorem faceMerged_upper (s : Fin 3) (σ : Multiset ℕ) {r : ℕ} (hr : r < N) :
    faceMerged s σ r ≤ (faceMergedInt s σ r:ℝ)/(FiberTable.denom:ℝ)^2 := by
  unfold faceMerged faceMergedInt mergedWeight
  simp only [Int.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro u _
  unfold merge
  split_ifs
  · exact IntEnds.upperProduct_sound (by decide +kernel) (fiberEndsDigit_sound s u.1 hr)
      (fiberEndsDigit_sound s u.2 hr)
  · simp

theorem faceMerged_upper_mul {a b c : ℝ} {s : Fin 3} {σ : Multiset ℕ} {r : ℕ}
    (hr : r < N) (ha : 0 ≤ a) (hb : a ≤ b) (hc : c ≤ a) :
    faceMerged s σ r * a ≤
      max (((faceMergedInt s σ r:ℝ)/(FiberTable.denom:ℝ)^2)*c)
        (((faceMergedInt s σ r:ℝ)/(FiberTable.denom:ℝ)^2)*b) := by
  let u := (faceMergedInt s σ r:ℝ)/(FiberTable.denom:ℝ)^2
  have hm : faceMerged s σ r ≤ u := faceMerged_upper s σ hr
  have h := mul_le_mul_of_nonneg_right hm ha
  by_cases hu : 0 ≤ u
  · exact h.trans ((mul_le_mul_of_nonneg_left hb hu).trans (le_max_right ..))
  · exact h.trans ((mul_le_mul_of_nonpos_left hc (le_of_not_ge hu)).trans (le_max_left ..))

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186.SourceCertificate
open ProfileInt
noncomputable section

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]

def renorm (K : ℕ → R) (j : ℕ) : R := ((trialMesh:ℝ)*zLower)⁻¹ • K j

theorem renormScale_pos : 0 < (trialMesh:ℝ)*zLower := mul_pos mesh_pos zLower_pos

theorem renorm_total (K : ℕ → R) {d : ℕ} (j : Fin d → ℕ) :
    ((trialMesh:ℝ)*zLower)^d • productAt (renorm K) j = productAt K j := by
  unfold renorm productAt
  have h (i : Fin d) : ((trialMesh:ℝ)*zLower) • (((trialMesh:ℝ)*zLower)⁻¹ • K (j i)) = K (j i) := by
    rw [smul_smul,mul_inv_cancel₀ renormScale_pos.ne',one_smul]
  rw [Algebra.smul_def,map_pow]
  have hp : (algebraMap ℝ R ((trialMesh:ℝ)*zLower))^d =
      ∏ _ : Fin d, algebraMap ℝ R ((trialMesh:ℝ)*zLower) := by simp
  rw [hp]
  rw [← Finset.prod_mul_distrib]
  simp only [← Algebra.smul_def,h]

theorem renorm_read (d : ℕ) (K : ℕ → R) (j : Fin d → ℕ) (φ : R →ₗ[ℝ] ℝ) :
    φ (productAt K j) = (((trialMesh:ℝ)*zLower)^d)*φ (productAt (renorm K) j) := by
  have h := congrArg φ (renorm_total K j)
  rw [map_smul,smul_eq_mul] at h
  exact h.symm

theorem renorm_normalizer_le :
    ((trialMesh:ℝ)*zLower)^40 ≤ trialPhysicalNormalizer :=
  pow_le_pow_left₀ renormScale_pos.le (mul_le_mul_of_nonneg_left zLower_range.2 mesh_pos.le) _

theorem applyGrid_renorm (d : ℕ) (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (f : (Fin d → ℕ) → ℝ) :
    applyGrid N d K (readWeighted W φ) f =
      ((trialMesh:ℝ)*zLower)^d * applyGrid N d (renorm K) (readWeighted W φ) f := by
  unfold applyGrid
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  split
  · simp only [readWeighted,LinearMap.smul_apply,smul_eq_mul,renorm_read d K (natGrid j) φ]
    ring
  · simp

theorem normalized_grid_nonneg (d : ℕ) (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (f : (Fin d → ℕ) → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hn : ∀ j : Fin d → ℕ, total j < N → 0 ≤ W (total j)*φ (productAt K j)) :
    0 ≤ applyGrid N d (renorm K) (readWeighted W φ) f := by
  unfold applyGrid
  apply sum_nonneg
  intro j _
  split
  · rename_i hj
    rw [readWeighted,LinearMap.smul_apply,smul_eq_mul]
    have hh := hn (natGrid j) hj
    rw [renorm_read d K (natGrid j) φ,mul_left_comm] at hh
    exact mul_nonneg (nonneg_of_mul_nonneg_right hh (pow_pos renormScale_pos _)) (hf _)
  · exact le_rfl

theorem normalized_root_le (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (hn : ∀ j : Fin 40 → ℕ, total j < N → 0 ≤ W (total j)*φ (productAt K j)) :
    rootUpper K W φ ≤ 40*contraction N 40 (renorm K) (readWeighted W φ) outerTable := by
  rw [rootUpper,rootContraction_eq,rootContraction_eq,applyGrid_renorm]
  have hN : 0 < trialPhysicalNormalizer := (pow_pos renormScale_pos _).trans_le renorm_normalizer_le
  apply (div_le_iff₀ hN).mpr
  have hp := normalized_grid_nonneg 40 K W φ rootSquare (fun _ => sq_nonneg _) hn
  have h := mul_le_mul_of_nonneg_right renorm_normalizer_le hp
  nlinarith only [h]

theorem normalized_inner_le (b : Fin 6) (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (hn : ∀ j : Fin 39 → ℕ, total j < N → 0 ≤ W (total j)*φ (productAt K j)) :
    innerFaceUpper b K W φ ≤
      (40/((trialMesh:ℝ)*zLower))*faceContraction N (renorm K) (readWeighted W φ) b := by
  rw [innerFaceUpper,faceContraction_eq,faceContraction_eq,applyGrid_renorm]
  have hN : 0 < trialPhysicalNormalizer := (pow_pos renormScale_pos _).trans_le renorm_normalizer_le
  apply (div_le_iff₀ hN).mpr
  have hp := normalized_grid_nonneg 39 K W φ (faceBound b) (faceBound_nonneg b) hn
  have h := mul_le_mul_of_nonneg_right renorm_normalizer_le hp
  calc
    _ ≤ 40*(trialPhysicalNormalizer * applyGrid N 39 (renorm K) (readWeighted W φ) (faceBound b))/
        ((trialMesh:ℝ)*zLower) := by
      apply (le_div_iff₀ renormScale_pos).mpr
      rw [pow_succ] at h
      nlinarith only [h]
    _ = _ := by ring

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186.SourceCertificate
open ProfileInt
noncomputable section

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]

def erasedMesh (K : ℕ → R) (j : ℕ) : R := (trialMesh:ℝ)⁻¹ • K j

def erasedRead (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ) :=
  readErased N (erasedMesh K) W φ

theorem erasedMesh_total (K : ℕ → R) (j : Fin 39 → ℕ) (a : ℕ) (φ : R →ₗ[ℝ] ℝ) :
    φ (K a * productAt K j) = (trialMesh:ℝ)*((trialMesh:ℝ)*zLower)^39 *
      φ (erasedMesh K a * productAt (renorm K) j) := by
  have he : (trialMesh:ℝ) • erasedMesh K a = K a := by
    rw [erasedMesh,smul_smul,mul_inv_cancel₀ mesh_pos.ne',one_smul]
  have hp : (((trialMesh:ℝ)*zLower)^39) • productAt (renorm K) j = productAt K j :=
    renorm_total K j
  calc
    _ = φ (((trialMesh:ℝ) • erasedMesh K a) *
        ((((trialMesh:ℝ)*zLower)^39) • productAt (renorm K) j)) := by rw [he,hp]
    _ = _ := by rw [smul_mul_smul_comm,map_smul,smul_eq_mul]

theorem erased_read_renorm (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ) (j : Grid N 39) {b : Fin 6} :
    let r := total (natGrid j)
    (if r < N then readErased N K W φ r (productAt K (natGrid j)) * faceBound b (natGrid j) else 0) =
    ((trialMesh:ℝ)*((trialMesh:ℝ)*zLower)^39) *
      (if r < N then erasedRead K W φ r (productAt (renorm K) (natGrid j)) * faceBound b (natGrid j) else 0) := by
  dsimp only [erasedRead]
  rw [readErased_apply,readErased_apply,mul_sum]
  apply sum_congr rfl
  intro a _
  split
  · simp only [readWeighted,LinearMap.smul_apply,smul_eq_mul,erasedMesh_total K (natGrid j) a φ]
    ring
  · simp

theorem normalized_outer_le (b : Fin 6) (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (hn : ∀ j : Fin 40 → ℕ, total j < N → 0 ≤ W (total j)*φ (productAt K j)) :
    outerFaceUpper b K W φ ≤ (40/zLower)*faceContraction N (renorm K) (erasedRead K W φ) b := by
  rw [outerFaceUpper,faceContraction_eq,faceContraction_eq]
  let A := applyGrid N 39 (renorm K) (erasedRead K W φ) (faceBound b)
  have he : applyGrid N 39 K (readErased N K W φ) (faceBound b) =
      ((trialMesh:ℝ)*((trialMesh:ℝ)*zLower)^39)*A := by
    unfold A applyGrid
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun j _ => erased_read_renorm K W φ j)
  have htotal : 0 ≤ applyGrid N 39 K (readErased N K W φ) (faceBound b) := by
    rw [← applyGrid_erased N K W φ b 0]
    refine sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (hn _ ‹_›) (mul_nonneg (facePrice_range _).1 (faceBound_nonneg _ _))
    · exact le_rfl
  rw [he] at htotal
  have hA : 0 ≤ A :=
    nonneg_of_mul_nonneg_right htotal (mul_pos mesh_pos (pow_pos renormScale_pos _))
  rw [he]
  have hN : 0 < trialPhysicalNormalizer := (pow_pos renormScale_pos _).trans_le renorm_normalizer_le
  apply (div_le_iff₀ hN).mpr
  calc
    _ = (40*(((trialMesh:ℝ)*zLower)^40*A))/zLower := by
      rw [pow_succ]
      field_simp [zLower_pos.ne']
    _ ≤ (40*(trialPhysicalNormalizer*A))/zLower :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right renorm_normalizer_le hA) (by norm_num)) zLower_pos.le
    _ = _ := by ring

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186.SourceCertificate
noncomputable section

theorem normalized_face_by_blocks
    {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (n d : ℕ) (K : ℕ → R) (φ : ℕ → R →ₗ[ℝ] ℝ) (s : Fin 3)
    (hd : ∀ σ ∈ trialMergedSignatures, σ.card ≤ d) :
    contraction n d K φ (fun r => squareForm (prefixCoeff s r)) =
      (trialMesh:ℝ)^2 *
      (∑ σ ∈ trialMergedSignatures, ∑ b ∈ signatures σ, ∑ r ∈ range n,
        (AngularLists.multiplicity d σ b:ℝ)*faceMerged s σ r *
          φ r ((rawComponent n d K b).coeff r)) := by
  rw [contraction_by_blocks _ _ _ _ _ hd]
  simp only [mul_sum]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro r _
  have h : mergedWeight (squareForm (prefixCoeff s r)) σ = (trialMesh:ℝ)^2 * faceMerged s σ r := by
    unfold faceMerged mergedWeight
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    unfold merge
    split_ifs
    · simp only [squareForm]
      field_simp [mesh_pos.ne']
    · simp
  rw [h]
  ring

theorem palm_nonneg {d : ℕ} (P : Palm) (j : Fin d → ℕ)
    (h : ∀ i, 0 ≤ P.ordinary (j i) ∧ 0 ≤ P.owner (j i) ∧ 0 ≤ P.other (j i) ∧ 0 ≤ P.same (j i)) :
    0 ≤ bothTags (productAt P.poly j) := by
  rw [Palm.coeff_both]
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => prod_nonneg fun i _ => ?_
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h i
  unfold Palm.leg
  split_ifs <;> assumption

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186.SourceCertificate
noncomputable section

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]

def profileFactor (j : ℕ) : ℝ := (gUpper j/g j)^2

def withUpperProfile (K : ℕ → R) (j : ℕ) : R := profileFactor j • K j

theorem renorm_profile_commute (K : ℕ → R) :
    renorm (withUpperProfile K) = withUpperProfile (renorm K) := by
  funext j
  unfold renorm withUpperProfile
  rw [smul_smul,smul_smul,mul_comm]

private theorem profile_pos (j : ℕ) : 0 < g j := by
  rw [ProfileInt.g_eq]
  apply div_pos _ (Nat.cast_pos.mpr (ProfileInt.V_pos j))
  apply Nat.cast_pos.mpr
  unfold ProfileInt.U ProfileInt.a ProfileInt.b ProfileInt.D
  positivity

theorem profileFactor_ge (j : ℕ) : 1 ≤ profileFactor j := by
  have hg := profile_pos j
  have h := (one_le_div hg).mpr (gUpper_sound j)
  unfold profileFactor
  nlinarith only [h,sq_nonneg (gUpper j/g j-1)]

theorem profile_product (K : ℕ → R) {d : ℕ} (j : Fin d → ℕ) :
    productAt (withUpperProfile K) j =
      (∏ i, profileFactor (j i)) • productAt K j := by
  simp only [productAt,withUpperProfile,Algebra.smul_def,map_prod,prod_mul_distrib]

private theorem profile_prod_ge {d : ℕ} (j : Fin d → ℕ) :
    1 ≤ ∏ i, profileFactor (j i) := by
  calc
    _ = ∏ _i : Fin d, (1:ℝ) := (prod_const_one).symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => profileFactor_ge (j i))

theorem profile_read (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (d : ℕ) (hn : ∀ j : Fin d → ℕ, total j < N → 0 ≤ W (total j)*φ (productAt K j)) :
    KernelBound d K W φ (withUpperProfile K) W φ := by
  intro j hj
  rw [profile_product,map_smul,smul_eq_mul]
  rw [mul_left_comm (W (total j))]
  exact le_mul_of_one_le_left (hn _ hj) (profile_prod_ge j)

theorem profile_ideal (K : ℕ → R) (j : ℕ) :
    withUpperProfile K j * algebraMap ℝ R (g j^2) =
      K j * algebraMap ℝ R (gUpper j^2) := by
  rw [withUpperProfile,Algebra.smul_def,mul_assoc,mul_left_comm,mul_comm (algebraMap ℝ R _),← map_mul]
  congr 2
  unfold profileFactor
  have h := (profile_pos j).ne'
  field_simp [h]

theorem profile_outer (b : Fin 6) (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (hn : ∀ j : Fin 40 → ℕ, total j < N → 0 ≤ W (total j)*φ (productAt K j)) :
    faceContraction N (renorm K) (erasedRead K W φ) b ≤
      faceContraction N (withUpperProfile (renorm K)) (erasedRead K W φ) b := by
  rw [faceContraction_eq,faceContraction_eq]
  unfold applyGrid
  refine sum_le_sum fun j _ => ?_
  rw [erasedRead,readErased_apply,readErased_apply]
  refine sum_le_sum fun a _ => ?_
  split
  · rename_i hj
    rw [profile_product,mul_smul_comm,map_smul,smul_eq_mul]
    have hprod := profile_prod_ge (natGrid j)
    have hp : 0 ≤ readWeighted W φ (total (natGrid j)+a.val)
        (erasedMesh K a * productAt (renorm K) (natGrid j)) := by
      have hi := hn (natGrid ((0:Fin 40).insertNth a j)) (by rwa [total_insert_index])
      rw [product_insert_index,total_insert_index,erasedMesh_total] at hi
      simp only [readWeighted,LinearMap.smul_apply,smul_eq_mul]
      have hS := mul_pos mesh_pos (pow_pos renormScale_pos 39)
      rw [← mul_left_comm] at hi
      exact nonneg_of_mul_nonneg_right hi hS
    have h₀ := le_mul_of_one_le_left hp hprod
    have hx := mul_le_mul_of_nonneg_right h₀
      (mul_nonneg (facePrice_range (total (natGrid j))).1 (faceBound_nonneg b (natGrid j)))
    simpa only [readWeighted,LinearMap.smul_apply,smul_eq_mul,mul_left_comm (W _)] using hx
  · exact le_rfl

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186.SourceCertificate
noncomputable section

theorem root_from_upperProfile {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (hn : ∀ j : Fin 40 → ℕ, total j < N → 0 ≤ W (total j)*φ (productAt K j)) :
    rootUpper K W φ ≤ 40*contraction N 40 (withUpperProfile (renorm K)) (readWeighted W φ) outerTable := by
  have h := profile_read K W φ 40 hn
  simpa only [renorm_profile_commute] using
    h.root.trans (normalized_root_le _ _ _ (fun j hj => (hn j hj).trans (h j hj)))

theorem inner_from_upperProfile {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (b : Fin 6) (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (hn : ∀ j : Fin 39 → ℕ, total j < N → 0 ≤ W (total j)*φ (productAt K j)) :
    innerFaceUpper b K W φ ≤
      (40/((trialMesh:ℝ)*zLower))*faceContraction N (withUpperProfile (renorm K)) (readWeighted W φ) b := by
  have h := profile_read K W φ 39 hn
  simpa only [renorm_profile_commute] using
    (h.inner b).trans (normalized_inner_le _ _ _ _ (fun j hj => (hn j hj).trans (h j hj)))

theorem outer_from_upperProfile {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (b : Fin 6) (K : ℕ → R) (W : ℕ → ℝ) (φ : R →ₗ[ℝ] ℝ)
    (hn : ∀ j : Fin 40 → ℕ, total j < N → 0 ≤ W (total j)*φ (productAt K j)) :
    outerFaceUpper b K W φ ≤
      (40/zLower)*faceContraction N (withUpperProfile (renorm K)) (erasedRead K W φ) b := by
  exact (normalized_outer_le b K W φ hn).trans
    (mul_le_mul_of_nonneg_left (profile_outer b K W φ hn) (div_nonneg (by norm_num) zLower_pos.le))

end
end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open ConvolutionError

theorem ideal_coeff {s e first len r : ℕ} {x : ℕ → ℕ} (hr : r < len) :
    (idealSeries s e first len x).coeff r = idealEntry s e (first+r) (x (first+r)) := by
  have h := congrFun (truncate_poly len (fun j : Fin len => idealEntry s e (first+j.val) (x (first+j.val)))) ⟨r,hr⟩
  exact h

theorem shift_ideal {s e first len : ℕ} {x : ℕ → ℕ} (h : ∀ i < first, x i = 0) :
    X^first * idealSeries s e first len x = idealSeries s e 0 (first+len) x := by
  ext r
  rw [coeff_X_pow_mul']
  by_cases hr : r < first+len
  · rw [ideal_coeff hr,Nat.zero_add]
    split_ifs with hf
    · rw [ideal_coeff (by omega : r-first<len),Nat.add_sub_of_le hf]
    · simp [idealEntry,h r (by omega)]
  · have hzero {f n : ℕ} (hj : n ≤ r-f) : (idealSeries s e f n x).coeff (r-f) = 0 := by
      unfold idealSeries
      rw [finsetSum_coeff]
      apply sum_eq_zero
      intro j _
      have he : (j:ℕ) ≠ r-f := by have := j.isLt; omega
      rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm he)]
    have hf : (idealSeries s e 0 (first+len) x).coeff r = 0 := by
      simpa only [Nat.sub_zero] using hzero (f := 0) (n := first+len) (by omega)
    rw [hf]
    split_ifs
    · exact hzero (by omega)
    · rfl


theorem ideal_length {s e first m n r : ℕ} {x : ℕ → ℕ} (hm : r < m) (hn : r < n) :
    (idealSeries s e first m x).coeff r = (idealSeries s e first n x).coeff r := by
  rw [ideal_coeff hm,ideal_coeff hn]

end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate

def Agree (n : ℕ) (P Q : ℝ[X]) : Prop := ∀ i<n, P.coeff i = Q.coeff i

theorem Agree.restrict {m n : ℕ} {P Q : ℝ[X]} (h : Agree n P Q) (hm : m ≤ n) : Agree m P Q :=
  fun _ hi => h _ (hi.trans_le hm)

theorem Agree.add {n : ℕ} {P Q R S : ℝ[X]} (h : Agree n P Q) (hz : Agree n R S) :
    Agree n (P+R) (Q+S) := by
  intro i hi
  simp only [coeff_add,h _ hi,hz _ hi]

theorem Agree.mul {n : ℕ} {P Q R S : ℝ[X]} (h : Agree n P Q) (hz : Agree n R S) :
    Agree n (P*R) (Q*S) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  exact sum_congr rfl fun ⟨a,b⟩ hab => by
    have he := (Finset.HasAntidiagonal.mem_antidiagonal.mp hab : a+b=i)
    change P.coeff a*R.coeff b = Q.coeff a*S.coeff b
    rw [h a (by omega),hz b (by omega)]

theorem Agree.shift {n l : ℕ} {P Q : ℝ[X]} (h : Agree n P Q) :
    Agree (l+n) (X^l*P) (X^l*Q) := by
  intro i hi
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  split_ifs with H
  · exact h _ (by omega)
  · rfl

theorem Agree.scale {n : ℕ} {P Q : ℝ[X]} (h : Agree n P Q) (c : ℝ) :
    Agree n (C c*P) (C c*Q) := by
  intro i hi
  rw [coeff_C_mul,coeff_C_mul,h _ hi]

theorem Agree.sum_weighted {n : ℕ} {P Q : ℝ[X]} (h : Agree n P Q) (f : ℕ → ℝ) :
    (∑ i ∈ range n, f i * P.coeff i) = ∑ i ∈ range n, f i * Q.coeff i := by
  exact sum_congr rfl fun i hi => by rw [h _ (mem_range.mp hi)]

end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ConvolutionError

def widenRow (w W n : ℕ) (a : Row) : Row :=
  {a with packed := widen w W 17 n a.packed}

theorem Sound.widen {w W b n : ℕ} {P : ℝ[X]} {a : Row} (h : Sound w b n P a)
    (hw : w ≤ W) (hW : 0 < W) (hn : n ≤ 2^17) : Sound W b n P (widenRow w W n a) := by
  have he : PackedNat.widen w W 17 n a.packed = pack (2^W) n (get w a.packed) := widen_eq hw hW hn
  have hg {i : ℕ} (hi : i < n) : get W (widenRow w W n a).packed i = get w a.packed i :=
    get_widen hw hW hn hi
  have eq : estimate W b n (widenRow w W n a) = estimate w b n a := by
    funext i
    unfold estimate scaled
    rw [hg i.isLt]
  refine ⟨?_,fun i => by rw [eq]; exact h.below i,?_,?_⟩
  · change PackedNat.widen w W 17 n a.packed < _
    rw [he]
    exact pack_lt _ fun i _ => (get_lt w a.packed i).trans_le (Nat.pow_le_pow_right (by decide) hw)
  · change ∑ i ∈ range n, get W (widenRow w W n a).packed i ≤ a.massBound
    rw [sum_congr rfl (fun i hi => hg (mem_range.mp hi))]
    exact h.mass_le
  · change ConvolutionError.mass (truncate n P-estimate W b n (widenRow w W n a)) ≤ (a.loss:ℝ)/2^b
    rw [eq]
    exact h.loss_le

def widenWeight (w W n : ℕ) (a : SignedWeight) : SignedWeight :=
  ⟨PackedNat.widen w W 17 n a.positiveReversed, PackedNat.widen w W 17 n a.negativeReversed,
    a.positiveMass,a.negativeMass,a.errorWeight⟩

theorem WeightSound.widen {w W c n : ℕ} {V : Fin n → ℝ} {a : SignedWeight}
    (h : WeightSound w c n V a) (hw : w≤W) (hW : 0<W) (hn : n≤2^17) :
    WeightSound W c n V (widenWeight w W n a) := by
  have fit (x : ℕ) : PackedNat.widen w W 17 n x < (2^W)^n := by
    rw [widen_eq hw hW hn]
    exact pack_lt _ fun i _ => (get_lt w x i).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have eq (x : ℕ) {i : ℕ} (hi : i<n) : get W (PackedNat.widen w W 17 n x) i = get w x i :=
    get_widen hw hW hn hi
  refine ⟨fit _,fit _,?_,?_,?_,h.upper⟩
  · change ∑ i ∈ range n, get W (PackedNat.widen w W 17 n a.positiveReversed) i ≤ a.positiveMass
    rw [sum_congr rfl fun i hi => eq _ (mem_range.mp hi)]
    exact h.positiveMass
  · change ∑ i ∈ range n, get W (PackedNat.widen w W 17 n a.negativeReversed) i ≤ a.negativeMass
    rw [sum_congr rfl fun i hi => eq _ (mem_range.mp hi)]
    exact h.negativeMass
  · intro i
    have hi : n-1-i.val<n := by have := i.isLt; omega
    change V i ≤ ((get W (PackedNat.widen w W 17 n a.positiveReversed) (n-1-i.val):ℝ)-
      get W (PackedNat.widen w W 17 n a.negativeReversed) (n-1-i.val))/2^c
    rw [eq _ hi,eq _ hi]
    exact h.above i

def dotChecked (w n : ℕ) (a : Row) (z : SignedWeight) : Bool :=
  decide (n≤2^17 ∧ a.massBound*z.positiveMass<2^(w+160) ∧ a.massBound*z.negativeMass<2^(w+160))

def weightMassCap (z : SignedWeight) : SignedWeight :=
  {z with errorWeight := min z.positiveMass z.errorWeight}

theorem WeightSound.massCap {w c n : ℕ} {V : Fin n → ℝ} {z : SignedWeight}
    (h : WeightSound w c n V z) : WeightSound w c n V (weightMassCap z) := by
  refine ⟨h.positiveFit,h.negativeFit,h.positiveMass,h.negativeMass,h.above,?_⟩
  intro i
  have hi : n-1-i.val<n := by have := i.isLt; omega
  have hp : get w z.positiveReversed (n-1-i.val) ≤ z.positiveMass :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans h.positiveMass
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^c)).mpr
  rw [weightMassCap,Nat.cast_min]
  refine le_min ?_ ((le_div_iff₀ (by positivity)).mp (h.upper i))
  have hz := (le_div_iff₀ (by positivity)).mp (h.above i)
  exact hz.trans ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hp))

def directedNumerator (w n : ℕ) (a : Row) (z : SignedWeight) : ℤ :=
  let v := weightMassCap z
  if a.massBound*z.positiveMass < 2^w ∧ a.massBound*z.negativeMass < 2^w then
    numerator w n a v
  else numerator (w+160) n (widenRow w (w+160) n a) (widenWeight w (w+160) n v)

private theorem widenedContraction {w W b c n : ℕ} {P : ℝ[X]} {V : Fin n → ℝ} {a : Row} {z : SignedWeight}
    (hw : w≤W) (hW : 0<W) (ht : n≤2^17) (hn : 0<n) (ha : Sound w b n P a)
    (hz : WeightSound w c n V z) (hp : a.massBound*z.positiveMass < 2^W)
    (hq : a.massBound*z.negativeMass < 2^W) :
    (∑ i, V i * P.coeff i.val) ≤
      (numerator W n (widenRow w W n a) (widenWeight w W n z):ℝ)/2^(b+c) :=
  contraction_le hn (ha.widen hw hW ht) (hz.widen hw hW ht) hp hq

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1000000 in
theorem directedContraction {w b c n : ℕ} {P : ℝ[X]} {V : Fin n → ℝ} {a : Row} {z : SignedWeight}
    (hn : 0<n) (ha : Sound w b n P a) (hz : WeightSound w c n V z)
    (hc : dotChecked w n a z = true) :
    (∑ i, V i * P.coeff i.val) ≤ (directedNumerator w n a z:ℝ)/2^(b+c) := by
  obtain ⟨ht,hp,hq⟩ := of_decide_eq_true hc
  by_cases h : a.massBound*z.positiveMass<2^w ∧ a.massBound*z.negativeMass<2^w
  · simp only [directedNumerator,ite_eq_left h]
    exact contraction_le hn ha hz.massCap h.1 h.2
  · simp only [directedNumerator,ite_eq_right h]
    exact widenedContraction (Nat.le_add_right ..) (by omega) ht hn ha hz.massCap hp hq

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

def correlate (w n x y : ℕ) : ℕ := lowField w n ((x*y) >>> (w*(n-1)))

theorem correlate_get {w n x y r : ℕ} (hn : 0 < n) (hr : r<n)
    (hx : x < (2^w)^n) (hy : y < (2^w)^n)
    (hM : (∑ i ∈ range n, get w x i)*(∑ i ∈ range n, get w y i) < 2^w) :
    get w (correlate w n x y) r = ∑ a ∈ range n,
      if r+a<n then get w x (r+a)*get w y (n-1-a) else 0 := by
  have hx' : pack (2^w) n (get w x) = x := by rw [pack_get,Nat.mod_eq_of_lt hx]
  have hy' : pack (2^w) n (get w y) = y := by rw [pack_get,Nat.mod_eq_of_lt hy]
  unfold correlate
  rw [get_lowField _ _ hr]
  have hShift : PackedNat.get w ((x*y) >>> (w*(n-1))) r =
      PackedNat.get w (x*y) (n-1+r) := by
    simp only [PackedNat.get,Nat.shiftRight_add,Nat.mul_add]
  rw [hShift]
  conv_lhs => rw [← hx',← hy',get_mul _ _ (by omega) hM]
  rw [← forwardCorrelation hn]
  unfold PackedNat.convolution
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  have he : n-1-(n-1-j) = j := by
    have h := mem_range.mp hj
    omega
  simp only [he]

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

def lowerInt (S : ℕ) (x : ℤ) : ℤ := x/(S:ℤ)
def ceilInt (S : ℕ) (x : ℤ) : ℤ := -lowerInt S (-x)

theorem ceilInt_upper {S : ℕ} (hS : 0 < S) (x : ℤ) :
    (x:ℝ)/S ≤ (ceilInt S x:ℝ) := by
  have h : lowerInt S (-x) * (S:ℤ) ≤ -x := Int.ediv_mul_le _ (by omega : (S:ℤ)≠0)
  have hh : ((lowerInt S (-x):ℤ):ℝ)*(S:ℝ) ≤ -(x:ℝ) := by exact_mod_cast h
  rw [ceilInt,Int.cast_neg,div_le_iff₀ (Nat.cast_pos.mpr hS)]
  linarith only [hh]

def positiveInt (x : ℤ) : ℕ := x.toNat
def negativeInt (x : ℤ) : ℕ := (-x).toNat

theorem int_split (x : ℤ) : (positiveInt x:ℝ) - negativeInt x = (x:ℝ) := by
  rcases le_total 0 x with h|h
  · unfold positiveInt negativeInt
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr h),Nat.cast_zero,sub_zero]
    exact_mod_cast Int.toNat_of_nonneg h
  · unfold positiveInt negativeInt
    rw [Int.toNat_of_nonpos h,Nat.cast_zero,zero_sub]
    have hh : ((-x).toNat:ℝ) = -(x:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr h)
    rw [hh,neg_neg]

theorem intUpperScaled {D : ℕ} (hD : 0 < D) (c : ℕ)
    (x : ℤ) :
    (x:ℝ)/D ≤ ((positiveInt (ceilInt D (x*2^c)):ℝ)-negativeInt (ceilInt D (x*2^c)))/2^c := by
  rw [int_split,le_div_iff₀ (by positivity)]
  have h := ceilInt_upper hD (x*2^c)
  push_cast at h
  rwa [mul_div_right_comm] at h

def signedIntWeight (w first len cap : ℕ) (u : ℕ → ℤ) : SignedWeight :=
  let p := packTree w (fun i => positiveInt (u (first+(len-1-i)))) 0 len
  let m := packTree w (fun i => negativeInt (u (first+(len-1-i)))) 0 len
  ⟨p,m,digitSum w p,digitSum w m,cap⟩

theorem signedIntWeight_sound {w c first len cap : ℕ} {f : ℕ → ℤ}
    (hp : (∑ i ∈ range len, positiveInt (f (first+(len-1-i)))) < 2^w-1)
    (hm : (∑ i ∈ range len, negativeInt (f (first+(len-1-i)))) < 2^w-1)
    (hcap : ∀ i < len, (f (first+i):ℝ)/2^c ≤ (cap:ℝ)/2^c) :
    WeightSound w c len (fun i => (f (first+i.val):ℝ)/2^c) (signedIntWeight w first len cap f) := by
  let a (i : ℕ) := positiveInt (f (first+(len-1-i)))
  let z (i : ℕ) := negativeInt (f (first+(len-1-i)))
  have ha (i : ℕ) (hi : i < len) : a i < 2^w :=
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans_lt
      (hp.trans_le (Nat.sub_le _ _))
  have hz (i : ℕ) (hi : i < len) : z i < 2^w :=
    (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans_lt
      (hm.trans_le (Nat.sub_le _ _))
  have he (g : ℕ → ℕ) : packTree w g 0 len = pack (2^w) len g := by simp [packTree_eq]
  dsimp only [signedIntWeight]
  rw [he,he]
  refine ⟨pack_lt _ ha,pack_lt _ hz,?_,?_,?_,fun i => hcap i.val i.isLt⟩
  · rw [digitSum_pack _ hp]
    exact (sum_congr rfl fun i hi => get_pack (mem_range.mp hi) a ha).le
  · rw [digitSum_pack _ hm]
    exact (sum_congr rfl fun i hi => get_pack (mem_range.mp hi) z hz).le
  · intro i
    change (f (first+i.val):ℝ)/2^c ≤ ((get w (pack (2^w) len a) (len-1-i.val):ℝ)-
      (get w (pack (2^w) len z) (len-1-i.val):ℝ))/2^c
    have hr : len-1-i.val < len := by have := i.isLt; omega
    rw [get_pack hr _ ha,get_pack hr _ hz]
    have hi : len-1-(len-1-i.val) = i.val := by have := i.isLt; omega
    dsimp only [a,z]
    rw [hi]
    rw [int_split]


end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
open scoped BigOperators

namespace Physical186.SourceCertificate

structure PrefixRadius where
  below : ℕ
  above : ℕ

def centeredInterval (x : ℤ) (r : PrefixRadius) : IntEnds :=
  ⟨x-r.below,x+1+r.above⟩

theorem centeredInterval_sound {S : ℕ} (hS : 0<S) {x : ℤ} {r : PrefixRadius} {u v : ℝ}
    (hl : (x:ℝ)/S ≤ u) (hh : u ≤ ((x+1:ℤ):ℝ)/S)
    (hlo : u-(r.below:ℝ)/S ≤ v) (hhi : v ≤ u+(r.above:ℝ)/S) :
    (Ends.mk (((centeredInterval x r).lo:ℝ)/S) (((centeredInterval x r).hi:ℝ)/S)).Contains v := by
  unfold Ends.Contains centeredInterval
  simp only [Int.cast_add,Int.cast_one,add_div] at hh
  simp only [Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast,sub_div,add_div]
  exact ⟨(sub_le_sub_right hl _).trans hlo,hhi.trans (add_le_add_left hh _)⟩

def signedFaceTerm (x y : ℤ) (a b : PrefixRadius) : ℤ :=
  (centeredInterval x a).upperProduct (centeredInterval y b)

theorem signedFaceTerm_sound {S : ℕ} (hS : 0<S) {x y : ℤ}
    {a b : PrefixRadius} {u v : ℝ}
    (hu : (Ends.mk (((centeredInterval x a).lo:ℝ)/S) (((centeredInterval x a).hi:ℝ)/S)).Contains u)
    (hv : (Ends.mk (((centeredInterval y b).lo:ℝ)/S) (((centeredInterval y b).hi:ℝ)/S)).Contains v) :
    u*v ≤ (signedFaceTerm x y a b:ℝ)/(S:ℝ)^2 := IntEnds.upperProduct_sound hS hu hv

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat


def extract (w start len x : ℕ) := lowField w len (x >>> (w*start))

theorem extract_get {w start len x i : ℕ} (hi : i<len) :
    get w (extract w start len x) i = get w x (start+i) := by
  unfold extract
  rw [get_lowField _ _ hi]
  simp only [PackedNat.get,Nat.shiftRight_add,Nat.mul_add]

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

structure FaceEncoding where
  center : ℕ
  below : ℕ
  above : ℕ

def faceBias : ℕ := 2^97
def liftedCenter : ℕ := FaceMatrix.center+faceBias

def faceEndpoints (w first len : ℕ) (C : FaceEncoding) : ℕ × ℕ :=
  let c := extract w first len C.center + DickmanNat.rep w len * faceBias
  let lo := extract w first len C.below
  let hi := extract w first len C.above
  (c-lo,c+DickmanNat.rep w len+hi)

def faceTermDigit (stride a b c d : ℕ) : ℤ :=
  let a₁ := (a:ℤ)-liftedCenter
  let b₁ := (b:ℤ)-liftedCenter
  let c₁ := (c:ℤ)-liftedCenter
  let d₁ := (d:ℤ)-liftedCenter
  stride * (IntEnds.mk a₁ b₁).upperProduct (IntEnds.mk c₁ d₁)

def faceWeightRaw (first len stride : ℕ) (A B : FaceEncoding) : ℕ :=
  let w := FiberTable.lane
  let a := faceEndpoints w first len A
  let b := faceEndpoints w first len B
  zipFour w lanes (fun _ a₀ a₁ b₀ b₁ =>
    let z := faceTermDigit stride a₀ a₁ b₀ b₁
    positiveInt z + ((negativeInt z) <<< 224)) 17 len 0 a.1 a.2 b.1 b.2

def reverseSigned (len cap : ℕ) (x : ℕ) : SignedWeight :=
  let p := reverseMap lanes lanes (fun _ a => a &&& ((1<<<224)-1)) 17 len 0 x
  let m := reverseMap lanes lanes (fun _ a => a >>> 224) 17 len 0 x
  ⟨p,m,digitSum lanes p,digitSum lanes m,cap⟩

def faceWeightAcc (first len cap stride : ℕ) (A B : FaceEncoding) : SignedWeight :=
  reverseSigned len cap (faceWeightRaw first len stride A B)

theorem faceTermDigit_upper {S a b c d stride : ℕ} (hS : 0<S) {x y : ℝ}
    (hx : (Ends.mk ((((a:ℤ)-liftedCenter:ℤ):ℝ)/S)
        ((((b:ℤ)-liftedCenter:ℤ):ℝ)/S)).Contains x)
    (hy : (Ends.mk ((((c:ℤ)-liftedCenter:ℤ):ℝ)/S)
        ((((d:ℤ)-liftedCenter:ℤ):ℝ)/S)).Contains y) :
    (stride:ℝ) * (x*y) ≤ (faceTermDigit stride a b c d:ℝ)/(S:ℝ)^2 := by
  let u : IntEnds := ⟨(a:ℤ)-liftedCenter,(b:ℤ)-liftedCenter⟩
  let v : IntEnds := ⟨(c:ℤ)-liftedCenter,(d:ℤ)-liftedCenter⟩
  have h := IntEnds.upperProduct_sound (u := u) (v := v) hS hx hy
  have hz := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg stride)
  have he : faceTermDigit stride a b c d = (stride:ℤ)*u.upperProduct v := rfl
  rw [he,Int.cast_mul,Int.cast_natCast,mul_div_assoc]
  exact hz

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

theorem unpack_extract {w start len x : ℕ} :
    extract w start len x = pack (2^w) len (fun i => get w x (start+i)) := by
  unfold extract
  rw [lowField_pack]
  unfold pack
  apply sum_congr rfl
  intro i _
  dsimp only
  simp only [PackedNat.get,Nat.shiftRight_add,Nat.mul_add]

theorem faceEndpoints_spec {w first len : ℕ} (hw : 0<w) (C : FaceEncoding)
    (hL : ∀ i<len, get w C.below (first+i) ≤ get w C.center (first+i)+faceBias) :
    faceEndpoints w first len C =
      (pack (2^w) len (fun i => get w C.center (first+i)+faceBias-get w C.below (first+i)),
        pack (2^w) len (fun i => get w C.center (first+i)+faceBias+1+get w C.above (first+i))) := by
  unfold faceEndpoints
  dsimp only
  have rep (z : ℕ) : DickmanNat.rep w len*z = pack (2^w) len (fun _ => z) := by
    rw [DickmanNat.rep_eq_pack hw,DickmanNat.pack_eq_packedNat]
  rw [unpack_extract,unpack_extract,unpack_extract,rep faceBias,
    ← mul_one (DickmanNat.rep w len),rep 1]
  congr 1
  · have he : pack (2^w) len (fun i => get w C.center (first+i)) + pack (2^w) len (fun _ => faceBias) =
        pack (2^w) len (fun i => get w C.center (first+i)+faceBias-get w C.below (first+i)) +
          pack (2^w) len (fun i => get w C.below (first+i)) := by
      simp only [pack,← sum_add_distrib,← add_mul]
      apply sum_congr rfl
      intro i hi
      rw [Nat.sub_add_cancel (hL _ (mem_range.mp hi))]
    rw [he,Nat.add_sub_cancel]
  · simp only [pack,← sum_add_distrib,← add_mul]

theorem faceEndpoints_get {w first len i : ℕ} (hw : 0<w) (C : FaceEncoding)
    (hL : ∀ i<len, get w C.below (first+i) ≤ get w C.center (first+i)+faceBias)
    (hR : ∀ i<len, get w C.center (first+i)+faceBias+1+get w C.above (first+i) < 2^w)
    (hi : i < len) :
    get w (faceEndpoints w first len C).1 i = get w C.center (first+i)+faceBias-get w C.below (first+i) ∧
    get w (faceEndpoints w first len C).2 i = get w C.center (first+i)+faceBias+1+get w C.above (first+i) := by
  rw [faceEndpoints_spec hw C hL]
  exact ⟨get_pack hi _ (fun j hj => (Nat.sub_le ..).trans_lt
    ((show get w C.center (first+j)+faceBias ≤
      get w C.center (first+j)+faceBias+1+get w C.above (first+j) by omega).trans_lt (hR _ hj))),
    get_pack hi _ hR⟩

end Physical186.SourceCertificate
end


section
open PrimeGap186
namespace Physical186.SourceCertificate

def trueFaceEncoding (s : Fin 3) (u : Basis) : FaceEncoding :=
  ⟨FaceMatrix.strip s u,FaceMatrix.lowerRad s u,FaceMatrix.upperRad s u⟩

def trueFaceWeight (first len cap stride : ℕ) (s : Fin 3) (u v : Basis) : SignedWeight :=
  faceWeightAcc first len cap stride (trueFaceEncoding s u) (trueFaceEncoding s v)

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate

def mergeWeight (a b : SignedWeight) : SignedWeight :=
  ⟨a.positiveReversed+b.positiveReversed,a.negativeReversed+b.negativeReversed,
   a.positiveMass+b.positiveMass,a.negativeMass+b.negativeMass,a.errorWeight+b.errorWeight⟩

def zeroWeight : SignedWeight := ⟨0,0,0,0,0⟩

def scaleWeight (c : ℕ) (a : SignedWeight) : SignedWeight :=
  ⟨c*a.positiveReversed,c*a.negativeReversed,c*a.positiveMass,c*a.negativeMass,c*a.errorWeight⟩

theorem mergeWeight_sound {w c n : ℕ} {a b : SignedWeight} {X Y : Fin n → ℝ}
    (ha : WeightSound w c n X a) (hb : WeightSound w c n Y b)
    (hP : a.positiveMass+b.positiveMass < 2^w)
    (hM : a.negativeMass+b.negativeMass < 2^w) :
    WeightSound w c n (fun i => X i+Y i) (mergeWeight a b) := by
  open PackedNat in
  have hAdd {u v U V : ℕ} (hu : u < (2^w)^n) (hv : v < (2^w)^n)
      (hU : ∑ j ∈ range n, get w u j ≤ U) (hV : ∑ j ∈ range n, get w v j ≤ V)
      (hCap : U+V < 2^w) :
      u+v < (2^w)^n ∧ (∑ j ∈ range n, get w (u+v) j) ≤ U+V ∧
      ∀ j<n, get w (u+v) j = get w u j + get w v j := by
    have hfit (j : ℕ) (hj : j<n) : get w u j + get w v j < 2^w :=
      (Nat.add_le_add
        ((single_le_sum (f := get w u) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)).trans hU)
        ((single_le_sum (f := get w v) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)).trans hV)).trans_lt hCap
    have h := show u+v = pack (2^w) n (fun i => get w u i + get w v i) by
      conv_lhs =>
        rw [← (show pack (2^w) n (get w u) = u by rw [pack_get,Nat.mod_eq_of_lt hu]),
          ← (show pack (2^w) n (get w v) = v by rw [pack_get,Nat.mod_eq_of_lt hv])]
      simp only [pack,← sum_add_distrib,← add_mul]
    rw [h]
    have hf (j : ℕ) (hj : j<n) := get_pack hj _ hfit
    refine ⟨pack_lt _ hfit,?_,hf⟩
    calc
      _ = ∑ j ∈ range n, (get w u j+get w v j) := sum_congr rfl (fun j hj => hf _ (mem_range.mp hj))
      _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add hU hV
  have hpos := hAdd ha.positiveFit hb.positiveFit ha.positiveMass hb.positiveMass hP
  have hneg := hAdd ha.negativeFit hb.negativeFit ha.negativeMass hb.negativeMass hM
  refine ⟨hpos.1,hneg.1,hpos.2.1,hneg.2.1,?_,?_⟩
  · intro i
    have hi : n-1-i.val<n := by have := i.isLt;omega
    unfold weightAt mergeWeight
    rw [hpos.2.2 _ hi,hneg.2.2 _ hi]
    push_cast
    have h := add_le_add (ha.above i) (hb.above i)
    unfold weightAt at h
    rw [← add_div] at h
    rw [
      show (↑(PackedNat.get w a.positiveReversed (n-1-i.val)):ℝ) +
        ↑(PackedNat.get w b.positiveReversed (n-1-i.val)) -
        (↑(PackedNat.get w a.negativeReversed (n-1-i.val)) +
          ↑(PackedNat.get w b.negativeReversed (n-1-i.val))) =
        (↑(PackedNat.get w a.positiveReversed (n-1-i.val)) -
          ↑(PackedNat.get w a.negativeReversed (n-1-i.val))) +
        (↑(PackedNat.get w b.positiveReversed (n-1-i.val)) -
          ↑(PackedNat.get w b.negativeReversed (n-1-i.val))) by ring]
    exact h
  · intro i
    change _ ≤ ((a.errorWeight+b.errorWeight:ℕ):ℝ)/2^c
    rw [Nat.cast_add,add_div]
    exact add_le_add (ha.upper i) (hb.upper i)

end Physical186.SourceCertificate
end


section
namespace Physical186.SourceCertificate

def pos (x : ℝ) := max 0 x
def neg (x : ℝ) := max 0 (-x)

theorem interval_magnitudes {a b c d x y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    x*y ≤ max (pos b*pos d) (neg a*neg c) -
      (pos a*neg d + neg b*pos c) := by
  unfold pos neg
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · rw [max_eq_left (ha.trans hx),max_eq_left (hc.trans hy),zero_mul,mul_zero,add_zero,sub_zero]
    calc
      _ = (-x)*(-y) := by ring
      _ ≤ max 0 (-a)*max 0 (-c) := by
        rw [max_eq_right (neg_nonneg.mpr (ha.trans hx)),max_eq_right (neg_nonneg.mpr (hc.trans hy))]
        exact mul_le_mul (by linarith only [ha]) (by linarith only [hc])
          (neg_nonneg.mpr hy) (neg_nonneg.mpr (ha.trans hx))
      _ ≤ _ := le_max_right ..
  · rw [max_eq_left (ha.trans hx),max_eq_left (neg_nonpos.mpr (hy.trans hd)),zero_mul,zero_add]
    have hp : 0 ≤ max (max 0 b*max 0 d) (max 0 (-a)*max 0 (-c)) :=
      (mul_nonneg (le_max_left ..) (le_max_left ..)).trans (le_max_left ..)
    have hl : max 0 (-b)*max 0 c ≤ (-x)*y := by
      apply mul_le_mul
      · exact max_le (neg_nonneg.mpr hx) (by linarith only [hb])
      · exact max_le hy hc
      · exact le_max_left ..
      · exact neg_nonneg.mpr hx
    have h := neg_le_neg hl
    rw [neg_mul,neg_neg] at h
    linarith only [h,hp]
  · rw [max_eq_left (hc.trans hy),max_eq_left (neg_nonpos.mpr (hx.trans hb)),zero_mul,add_zero]
    have hp : 0 ≤ max (max 0 b*max 0 d) (max 0 (-a)*max 0 (-c)) :=
      (mul_nonneg (le_max_left ..) (le_max_left ..)).trans (le_max_left ..)
    have hl : max 0 a*max 0 (-d) ≤ x*(-y) := by
      apply mul_le_mul
      · exact max_le hx ha
      · exact max_le (neg_nonneg.mpr hy) (by linarith only [hd])
      · exact le_max_left ..
      · exact hx
    have h := neg_le_neg hl
    rw [← mul_neg, neg_neg] at h
    linarith only [h,hp]
  · rw [max_eq_left (neg_nonpos.mpr (hx.trans hb)),max_eq_left (neg_nonpos.mpr (hy.trans hd)),
      mul_zero,zero_mul,add_zero,sub_zero]
    exact (mul_le_mul (hb.trans (le_max_right ..)) (hd.trans (le_max_right ..)) hy
      (le_max_left ..)).trans (le_max_left ..)

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

def clipPair (w n x : ℕ) : ℕ × ℕ :=
  let r := DickmanNat.rep w n*liftedCenter
  (clipDiff (w-1) n x r,clipDiff (w-1) n r x)

def rawFaceSigns (w n a b c d : ℕ) : ℕ × ℕ :=
  let (pA,mA) := clipPair w n a
  let (pB,mB) := clipPair w n b
  let (pC,mC) := clipPair w n c
  let (pD,mD) := clipPair w n d
  let p := PackedNat.hadamard w n 97 pB pD
  let q := PackedNat.hadamard w n 97 mA mC
  let u := PackedNat.hadamard w n 97 pA mD
  let v := PackedNat.hadamard w n 97 mB pC
  (p + clipDiff (w-1) n q p,u+v)

def reverseWidth (w W n x : ℕ) : ℕ :=
  revResize w W 17 n x

def faceBitWeight (first len cap stride : ℕ) (A B : FaceEncoding) : SignedWeight :=
  let w := FiberTable.lane
  let a := faceEndpoints w first len A
  let b := faceEndpoints w first len B
  let a₀ := reverseWidth w lanes len a.1
  let a₁ := reverseWidth w lanes len a.2
  let b₀ := reverseWidth w lanes len b.1
  let b₁ := reverseWidth w lanes len b.2
  let v := rawFaceSigns lanes len a₀ a₁ b₀ b₁
  let p := stride*v.1
  let q := stride*v.2
  ⟨p,q,digitSum lanes p,digitSum lanes q,cap⟩

def trueFaceBitWeight (first len cap stride : ℕ) (s : Fin 3) (u v : Basis) : SignedWeight :=
  faceBitWeight first len cap stride (trueFaceEncoding s u) (trueFaceEncoding s v)

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

private theorem clip_pair_numeral {w n i x : ℕ} (hw : 0<w)
    (hc : liftedCenter < 2^(w-1)) (hx : x < (2^w)^n)
    (hj : ∀ j<n, get w x j < 2^(w-1)) (hi : i<n) :
    get w (clipPair w n x).1 i = get w x i - liftedCenter ∧
    get w (clipPair w n x).2 i = liftedCenter - get w x i := by
  have hx' : pack (2^w) n (get w x) = x := by rw [pack_get,Nat.mod_eq_of_lt hx]
  have hy : DickmanNat.rep w n*liftedCenter = pack (2^w) n (fun _ => liftedCenter) := by
    rw [DickmanNat.rep_eq_pack hw,DickmanNat.pack_eq_packedNat]
  have he : w-1+1=w := by omega
  dsimp only [clipPair]
  rw [hy,← hx']
  have h₁ := clipDiff_eq (b := w-1) (n := n) (get w x) (fun _ => liftedCenter)
    hj (fun _ _ => hc)
  have h₂ := clipDiff_eq (b := w-1) (n := n) (fun _ => liftedCenter) (get w x)
    (fun _ _ => hc) hj
  rw [he] at h₁ h₂
  rw [h₁,h₂]
  have hg (j : ℕ) (_ : j<n) : get w x j-liftedCenter<2^w := (Nat.sub_le ..).trans_lt (get_lt ..)
  have hh (j : ℕ) (_ : j<n) : liftedCenter-get w x j<2^w :=
    (Nat.sub_le ..).trans_lt (hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))
  exact ⟨by rwa [get_pack hi _ hg,get_pack hi _ (fun _ _ => get_lt ..)],
    by rwa [get_pack hi _ hh,get_pack hi _ (fun _ _ => get_lt ..)]⟩

theorem mag_scaled {s : ℕ} (hs : 0 < (s:ℝ)) (a b : ℕ) :
    pos (((a:ℝ)-b)/s) = ((a-b:ℕ):ℝ)/s ∧
    neg (((a:ℝ)-b)/s) = ((b-a:ℕ):ℝ)/s := by
  constructor
  · unfold pos
    by_cases h : b≤a
    · rw [Nat.cast_sub h,max_eq_right]
      exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) hs.le
    · have h' : a≤b := by omega
      rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,zero_div,max_eq_left]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h')) hs.le
  · unfold neg
    rw [← neg_div,neg_sub]
    exact (mag_scaled_positive hs b a)
where
  mag_scaled_positive {s : ℕ} (hs : 0 < (s:ℝ)) (a b : ℕ) :
      pos (((a:ℝ)-b)/s) = ((a-b:ℕ):ℝ)/s := by
    unfold pos
    by_cases h : b≤a
    · rw [Nat.cast_sub h,max_eq_right]
      exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) hs.le
    · have h' : a≤b := by omega
      rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,zero_div,max_eq_left]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h')) hs.le

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

private theorem rep_pack_any {w n z : ℕ} (hw : 0<w) :
    DickmanNat.rep w n*z = pack (2^w) n (fun _ => z) := by
  rw [DickmanNat.rep_eq_pack hw,DickmanNat.pack_eq_packedNat]

theorem packed_sum {w n a b : ℕ} (ha : a < (2^w)^n) (hb : b < (2^w)^n) :
    a+b = pack (2^w) n (fun i => get w a i+get w b i) := by
  have h₁ : pack (2^w) n (get w a) = a := by rw [pack_get,Nat.mod_eq_of_lt ha]
  have h₂ : pack (2^w) n (get w b) = b := by rw [pack_get,Nat.mod_eq_of_lt hb]
  conv_lhs => rw [← h₁,← h₂]
  simp only [pack,← sum_add_distrib,← add_mul]

theorem clipDiff_digits {w n x y : ℕ} (hw : 0<w)
    (hx : x < (2^w)^n) (hy : y < (2^w)^n)
    (hxw : ∀ i<n, get w x i < 2^(w-1)) (hyw : ∀ i<n, get w y i < 2^(w-1)) :
    clipDiff (w-1) n x y = pack (2^w) n (fun i => get w x i-get w y i) := by
  have h := clipDiff_eq (b := w-1) (n := n) (get w x) (get w y) hxw hyw
  rw [show w-1+1=w by omega,pack_get,pack_get,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  exact h

theorem clipPair_pack {w n x : ℕ} (hw : 0<w)
    (hx : x < (2^w)^n) (hc : liftedCenter < 2^(w-1))
    (h : ∀ i<n, get w x i < 2^(w-1)) :
    clipPair w n x = (pack (2^w) n (fun i => get w x i-liftedCenter),
      pack (2^w) n (fun i => liftedCenter-get w x i)) := by
  have hp := rep_pack_any (w := w) (n := n) (z := liftedCenter) hw
  have hc' := hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have hr : DickmanNat.rep w n*liftedCenter < (2^w)^n := by
    rw [hp]
    exact pack_lt _ (fun _ _ => hc')
  have gd (i : ℕ) (hi : i<n) : get w (DickmanNat.rep w n*liftedCenter) i = liftedCenter := by
    rw [hp,get_pack hi _ (fun _ _ => hc')]
  unfold clipPair
  dsimp only
  rw [clipDiff_digits hw hx hr h (fun i hi => by rw [gd i hi]; exact hc),
    clipDiff_digits hw hr hx (fun i hi => by rw [gd i hi]; exact hc) h]
  apply Prod.ext <;> dsimp only
  · refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [gd i (mem_range.mp hi)]
  · refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [gd i (mem_range.mp hi)]

theorem bounded_diff {a B L : ℕ} (h : a ≤ B+L) (h' : B ≤ a+L) :
    a-B ≤ L ∧ B-a ≤ L := by omega

theorem rawFaceSigns_pack {w n a b c d : ℕ} (hw : 200 ≤ w)
    (ha : a < (2^w)^n) (hb : b < (2^w)^n) (hc : c < (2^w)^n) (hd : d < (2^w)^n)
    (hA : ∀ i<n, get w a i < 2^(w-1) ∧
      (get w a i-liftedCenter < 2^97 ∧ liftedCenter-get w a i < 2^97))
    (hB : ∀ i<n, get w b i < 2^(w-1) ∧
      (get w b i-liftedCenter < 2^97 ∧ liftedCenter-get w b i < 2^97))
    (hC : ∀ i<n, get w c i < 2^(w-1) ∧
      (get w c i-liftedCenter < 2^97 ∧ liftedCenter-get w c i < 2^97))
    (hD : ∀ i<n, get w d i < 2^(w-1) ∧
      (get w d i-liftedCenter < 2^97 ∧ liftedCenter-get w d i < 2^97)) :
    let P (x i : ℕ) := get w x i-liftedCenter
    let M (x i : ℕ) := liftedCenter-get w x i
    rawFaceSigns w n a b c d =
      (pack (2^w) n (fun i => max (P b i*P d i) (M a i*M c i)),
       pack (2^w) n (fun i => P a i*M d i + M b i*P c i)) := by
  have hcenter : liftedCenter < 2^(w-1) :=
    (show liftedCenter < 2^199 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have H (x : ℕ) (hx : x<(2^w)^n) (hl : ∀ i<n, get w x i<2^(w-1)) :=
    clipPair_pack (by omega : 0<w) hx hcenter hl
  have hmul (X Y : ℕ → ℕ) (hX : ∀ j<n, X j<2^97) (hY : ∀ j<n, Y j<2^97) :
      PackedNat.hadamard w n 97 (pack (2^w) n X) (pack (2^w) n Y) =
        pack (2^w) n (fun i => X i*Y i) := by
    have hx (i : ℕ) (hi : i<n) : X i < 2^w :=
      (hX i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hy (i : ℕ) (hi : i<n) : Y i < 2^w :=
      (hY i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [PackedNat.hadamard_eq (by omega)
      (fun i hi => by rw [get_pack hi _ hx]; exact hX i hi)
      (fun i hi => by rw [get_pack hi _ hy]; exact hY i hi)]
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [get_pack (mem_range.mp hi) _ hx,get_pack (mem_range.mp hi) _ hy]
  have addPacked (X Y : ℕ → ℕ) :
      pack (2^w) n X+pack (2^w) n Y = pack (2^w) n (fun i => X i+Y i) := by
    simp only [pack,← sum_add_distrib,add_mul]
  dsimp only [rawFaceSigns]
  rw [H a ha (fun i hi => (hA i hi).1),H b hb (fun i hi => (hB i hi).1),
      H c hc (fun i hi => (hC i hi).1),H d hd (fun i hi => (hD i hi).1)]
  dsimp only
  rw [hmul _ _ (fun i hi => (hB i hi).2.1) (fun i hi => (hD i hi).2.1),
    hmul _ _ (fun i hi => (hA i hi).2.2) (fun i hi => (hC i hi).2.2),
    hmul _ _ (fun i hi => (hA i hi).2.1) (fun i hi => (hD i hi).2.2),
    hmul _ _ (fun i hi => (hB i hi).2.2) (fun i hi => (hC i hi).2.1)]
  have hk (X Y : ℕ → ℕ) (hX : ∀ i<n, X i <2^97) (hY : ∀ i<n, Y i<2^97)
      (i : ℕ) (hi : i<n) : X i*Y i < 2^(w-1) := by
    have hh := Nat.mul_lt_mul_of_lt_of_lt (hX i hi) (hY i hi)
    exact hh.trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hclip := clipDiff_eq (b := w-1) (n := n)
    (fun i => (liftedCenter-get w a i)*(liftedCenter-get w c i))
    (fun i => (get w b i-liftedCenter)*(get w d i-liftedCenter))
    (hk _ _ (fun i hi => (hA i hi).2.2) (fun i hi => (hC i hi).2.2))
    (hk _ _ (fun i hi => (hB i hi).2.1) (fun i hi => (hD i hi).2.1))
  rw [show w-1+1=w by omega] at hclip
  rw [hclip,addPacked,addPacked]
  apply Prod.ext
  · dsimp only
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    apply congrArg (fun z => z*(2^w)^i)
    rw [add_comm,Nat.sub_add_eq_max,max_comm]
  · rfl

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat


set_option maxRecDepth 8192 in
def DigitRoom (C : FaceEncoding) (j : ℕ) : Prop :=
  get FiberTable.lane C.center j < 2^96 ∧
  get FiberTable.lane C.below j < 2^48 ∧ get FiberTable.lane C.above j < 2^48

set_option maxRecDepth 8192 in
def fitsFace (C : FaceEncoding) (first len : ℕ) : Prop :=
  ∀ i < len, DigitRoom C (first+i)

set_option maxRecDepth 8192 in
private theorem endpoint_room {C : FaceEncoding} {first len : ℕ} (h : fitsFace C first len) :
    let a := faceEndpoints FiberTable.lane first len C
    ∀ i < len, get FiberTable.lane C.below (first+i) ≤ get FiberTable.lane C.center (first+i)+faceBias ∧
      get FiberTable.lane a.1 i < 2^98 ∧ get FiberTable.lane a.2 i < 2^98 ∧
      get FiberTable.lane a.1 i-liftedCenter < 2^97 ∧
      liftedCenter-get FiberTable.lane a.1 i < 2^97 ∧
      get FiberTable.lane a.2 i-liftedCenter < 2^97 ∧
      liftedCenter-get FiberTable.lane a.2 i < 2^97 := by
  intro a i hi
  have hL (k : ℕ) (hk : k < len) : get FiberTable.lane C.below (first+k) ≤
      get FiberTable.lane C.center (first+k)+faceBias := by
    have H := (h k hk).2.1
    norm_num [faceBias] at *
    omega
  have hR (k : ℕ) (hk : k < len) : get FiberTable.lane C.center (first+k)+faceBias+1+
      get FiberTable.lane C.above (first+k) < 2^98 := by
    obtain ⟨H,_,K⟩ := h k hk
    norm_num [faceBias] at *
    omega
  have he := faceEndpoints_get (by decide : 0<FiberTable.lane) C hL
    (fun k hk => (hR k hk).trans_le (by decide)) hi
  change _ ∧ get FiberTable.lane (faceEndpoints _ _ _ _).1 i < _ ∧ _
  rw [he.1,he.2]
  obtain ⟨H,L,K⟩ := h i hi
  have hR' := hR i hi
  refine ⟨hL i hi,?_,hR',?_,?_,?_,?_⟩ <;> norm_num [liftedCenter,FaceMatrix.center,faceBias] at * <;> omega

set_option maxRecDepth 8192 in
private def roomAt (w x i : ℕ) : Prop :=
  get w x i < 2^98 ∧ (get w x i-liftedCenter < 2^97 ∧ liftedCenter-get w x i < 2^97)

set_option maxRecDepth 8192 in
private theorem reversed_room {len x : ℕ} (hn : len ≤ 2^17)
    (h : ∀ i < len, roomAt FiberTable.lane x i) :
    let y := reverseWidth FiberTable.lane lanes len x
    y < (2^lanes)^len ∧
    ∀ i < len, get lanes y i < 2^(lanes-1) ∧
      (get lanes y i-liftedCenter < 2^97 ∧ liftedCenter-get lanes y i < 2^97) := by
  dsimp only
  have hf (i : ℕ) (hi : i < len) : get FiberTable.lane x i < 2^lanes :=
    (h i hi).1.trans_le (by decide)
  constructor
  · change revResize FiberTable.lane lanes 17 len x < _
    rw [revResize_eq (by decide) hn hf]
    exact pack_lt _ fun i hi => hf _ (by omega)
  · intro i hi
    have hi' : get lanes (reverseWidth FiberTable.lane lanes len x) i =
        get FiberTable.lane x (len-1-i) := get_revResize (by decide) hn hf hi
    rw [hi']
    obtain ⟨h₁,h₂⟩ := h (len-1-i) (by omega)
    have hw : (98 : ℕ) ≤ lanes-1 := by decide
    have hx : get FiberTable.lane x (len-1-i) < 2^(lanes-1) :=
      lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (n := 2) (by decide) hw)
    exact ⟨hx,h₂⟩

set_option maxRecDepth 8192 in
private theorem reversed_left {C : FaceEncoding} {first len : ℕ}
    (h : fitsFace C first len) (i : ℕ) (hi : i < len) :
    roomAt FiberTable.lane (faceEndpoints FiberTable.lane first len C).1 i := by
  obtain ⟨_,hx,_,hpos,hneg,_,_⟩ := endpoint_room h i hi
  exact ⟨hx,hpos,hneg⟩

set_option maxRecDepth 8192 in
private theorem reversed_right {C : FaceEncoding} {first len : ℕ}
    (h : fitsFace C first len) (i : ℕ) (hi : i < len) :
    roomAt FiberTable.lane (faceEndpoints FiberTable.lane first len C).2 i := by
  obtain ⟨_,_,hx,_,_,hpos,hneg⟩ := endpoint_room h i hi
  exact ⟨hx,hpos,hneg⟩

set_option maxRecDepth 8192 in
private theorem endpoint_interval {C : FaceEncoding} {first len i : ℕ}
    {x : ℝ} (hi : i < len) (h : fitsFace C first len)
    (hx : ((get FiberTable.lane C.center (first+i):ℝ)-FaceMatrix.center-
      get FiberTable.lane C.below (first+i))/2^54 ≤ x)
    (hy : x ≤ ((get FiberTable.lane C.center (first+i):ℝ)-FaceMatrix.center+1+
      get FiberTable.lane C.above (first+i))/2^54) :
    let a := faceEndpoints FiberTable.lane first len C
    ((get FiberTable.lane a.1 i:ℝ)-liftedCenter)/2^54 ≤ x ∧
      x ≤ ((get FiberTable.lane a.2 i:ℝ)-liftedCenter)/2^54 := by
  intro a
  have hL (k : ℕ) (hk : k < len) := (endpoint_room h k hk).1
  have hR (k : ℕ) (hk : k < len) : get FiberTable.lane C.center (first+k)+faceBias+1+
      get FiberTable.lane C.above (first+k) < 2^FiberTable.lane := by
    obtain ⟨H,_,K⟩ := h k hk
    norm_num [faceBias,FiberTable.lane] at *
    omega
  have he := faceEndpoints_get (by decide : 0<FiberTable.lane) C hL hR hi
  change ((get FiberTable.lane (faceEndpoints _ _ _ _).1 i:ℝ)-liftedCenter)/2^54 ≤ x ∧ _
  rw [he.1,he.2,Nat.cast_sub (hL i hi)]
  push_cast
  unfold liftedCenter
  push_cast
  constructor
  · convert hx using 1
    ring
  · convert hy using 1
    ring

set_option maxRecDepth 8192 in
private theorem scaled_face_product {a b c d stride : ℕ} {x y : ℝ}
    (h₁ : ((a:ℝ)-liftedCenter)/2^54 ≤ x) (h₂ : x ≤ ((b:ℝ)-liftedCenter)/2^54)
    (h₃ : ((c:ℝ)-liftedCenter)/2^54 ≤ y) (h₄ : y ≤ ((d:ℝ)-liftedCenter)/2^54) :
    let P (z : ℕ) := z-liftedCenter
    let M (z : ℕ) := liftedCenter-z
    (stride:ℝ)*(x*y) ≤
      (((stride*max (P b*P d) (M a*M c):ℕ):ℝ)-
        ((stride*(P a*M d + M b*P c):ℕ):ℝ))/2^108 := by
  have hs : 0 < ((2^54:ℕ):ℝ) := by norm_num
  have h := interval_magnitudes h₁ h₂ h₃ h₄
  have only_pos (z : ℕ) : pos (((z:ℝ)-liftedCenter)/2^54) = ((z-liftedCenter:ℕ):ℝ)/2^54 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (mag_scaled hs z liftedCenter).1
  have only_neg (z : ℕ) : neg (((z:ℝ)-liftedCenter)/2^54) = ((liftedCenter-z:ℕ):ℝ)/2^54 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (mag_scaled hs z liftedCenter).2
  rw [only_pos,only_pos,only_neg,only_neg,only_pos,only_neg,only_neg,only_pos] at h
  simp only [div_mul_div_comm,← add_div,← pow_add,show 54+54=108 by decide] at h
  rw [max_div_div_right (by positivity : (0:ℝ) ≤ 2^108),← sub_div] at h
  dsimp only
  push_cast
  rw [← mul_sub,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
private theorem contraction_mass {len : ℕ} (hn : len ≤ 2^17) (f : ℕ → ℕ)
    (h : ∀ i < len, f i < 2^218) : ∑ i ∈ range len, f i < 2^lanes-1 := by
  calc
    _ ≤ ∑ _ ∈ range len, 2^218 := sum_le_sum fun i hi => (h i (mem_range.mp hi)).le
    _ = len*2^218 := by simp
    _ ≤ 2^17*2^218 := Nat.mul_le_mul_right _ hn
    _ < _ := by decide

set_option maxRecDepth 8192 in
private theorem faceWeightSound_of_pack {n cap : ℕ} (hn : n ≤ 2^17) (W : Fin n → ℝ)
    (a b : ℕ → ℕ) (ha : ∀ i < n, a i < 2^218) (hb : ∀ i < n, b i < 2^218)
    (hC : ∀ i < n, a i ≤ cap)
    (hW : ∀ i, W i ≤ ((a (n-1-i.val):ℝ)-b (n-1-i.val))/2^108)
    :
    WeightSound lanes 108 n W
      ⟨pack (2^lanes) n a,pack (2^lanes) n b,
        digitSum lanes (pack (2^lanes) n a),digitSum lanes (pack (2^lanes) n b),cap⟩ := by
  have ha' (i : ℕ) (hi : i < n) := (ha i hi).trans_le (by decide : 2^218 ≤ 2^lanes)
  have hb' (i : ℕ) (hi : i < n) := (hb i hi).trans_le (by decide : 2^218 ≤ 2^lanes)
  refine ⟨pack_lt _ ha',pack_lt _ hb',?_,?_,?_,?_⟩
  · simp only [digitSum_pack _ (contraction_mass hn _ ha)]
    exact (sum_congr rfl fun i hi => get_pack (mem_range.mp hi) a ha').le
  · simp only [digitSum_pack _ (contraction_mass hn _ hb)]
    exact (sum_congr rfl fun i hi => get_pack (mem_range.mp hi) b hb').le
  · intro i
    have hi : n-1-i.val < n := by have := i.isLt; omega
    change W i ≤ ((get lanes (pack (2^lanes) n a) (n-1-i.val):ℝ)-
      get lanes (pack (2^lanes) n b) (n-1-i.val))/2^108
    rw [get_pack hi _ ha',get_pack hi _ hb']
    exact hW i
  · intro i
    have hi : n-1-i.val < n := by have := i.isLt; omega
    exact (hW i).trans (div_le_div_of_nonneg_right
      ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (hC _ hi))) (by positivity))

set_option maxRecDepth 8192 in
private theorem get_reversedEndpoint {C : FaceEncoding} {first len i : ℕ}
    (hn : len ≤ 2^17) (hi : i < len) (h : fitsFace C first len) (p : Bool) :
    let a := faceEndpoints FiberTable.lane first len C
    let v := if p then a.2 else a.1
    get lanes (reverseWidth FiberTable.lane lanes len v) i = get FiberTable.lane v (len-1-i) := by
  intro a v
  exact get_revResize (by decide) hn (fun j hj => by
    obtain ⟨_,h₁,h₂,_⟩ := endpoint_room h j hj
    change get FiberTable.lane (if p then a.2 else a.1) j < _
    cases p
    · exact h₁.trans_le (by decide)
    · exact h₂.trans_le (by decide)) hi

set_option maxRecDepth 8192 in
theorem faceBitWeight_sound {first len cap stride : ℕ} {A B : FaceEncoding}
    (hn : len ≤ 2^17) (hc : stride*2^194 ≤ cap) (ht : stride ≤ 2^22)
    (hA : fitsFace A first len) (hB : fitsFace B first len) (X Y : Fin len → ℝ)
    (hX : ∀ i, ((get FiberTable.lane A.center (first+i.val):ℝ)-FaceMatrix.center-
        get FiberTable.lane A.below (first+i.val))/2^54 ≤ X i ∧
      X i ≤ ((get FiberTable.lane A.center (first+i.val):ℝ)-FaceMatrix.center+1+
        get FiberTable.lane A.above (first+i.val))/2^54)
    (hY : ∀ i, ((get FiberTable.lane B.center (first+i.val):ℝ)-FaceMatrix.center-
        get FiberTable.lane B.below (first+i.val))/2^54 ≤ Y i ∧
      Y i ≤ ((get FiberTable.lane B.center (first+i.val):ℝ)-FaceMatrix.center+1+
        get FiberTable.lane B.above (first+i.val))/2^54) :
    WeightSound lanes 108 len (fun i => stride*(X i*Y i)) (faceBitWeight first len cap stride A B) := by
  obtain ⟨ha,HA⟩ := reversed_room hn (reversed_left hA)
  obtain ⟨hb,HB⟩ := reversed_room hn (reversed_right hA)
  obtain ⟨hC,HC⟩ := reversed_room hn (reversed_left hB)
  obtain ⟨hd,HD⟩ := reversed_room hn (reversed_right hB)
  have he := rawFaceSigns_pack (by decide : 200 ≤ lanes) ha hb hC hd HA HB HC HD
  dsimp only at he
  unfold faceBitWeight
  dsimp only
  rw [he]
  dsimp only
  have hs (f : ℕ → ℕ) : stride*pack (2^lanes) len f = pack (2^lanes) len (fun i => stride*f i) := by
    simp [pack,mul_sum,mul_assoc]
  rw [hs,hs]
  have hp (i : ℕ) (hi : i < len) := max_lt
    (Nat.mul_lt_mul_of_lt_of_lt (HB i hi).2.1 (HD i hi).2.1)
    (Nat.mul_lt_mul_of_lt_of_lt (HA i hi).2.2 (HC i hi).2.2)
  apply faceWeightSound_of_pack hn _ _ _
  · intro i hi
    refine (Nat.mul_le_mul ht (hp i hi).le).trans_lt ?_
    decide
  · intro i hi
    have h₁ := Nat.mul_lt_mul_of_lt_of_lt (HA i hi).2.1 (HD i hi).2.2
    have h₂ := Nat.mul_lt_mul_of_lt_of_lt (HB i hi).2.2 (HC i hi).2.1
    have hm := Nat.add_lt_add h₁ h₂
    refine (Nat.mul_le_mul ht hm.le).trans_lt ?_
    decide
  · exact fun i hi => (Nat.mul_le_mul_left _ (hp i hi).le).trans hc
  · intro i
    have hi : len-1-i.val < len := by have := i.isLt; omega
    have hr : len-1-(len-1-i.val)=i.val := by have := i.isLt; omega
    have a₀ := get_reversedEndpoint hn hi hA false
    have a₁ := get_reversedEndpoint hn hi hA true
    have b₀ := get_reversedEndpoint hn hi hB false
    have b₁ := get_reversedEndpoint hn hi hB true
    simp only [Bool.false_eq_true,ite_false,ite_true,hr] at a₀ a₁ b₀ b₁
    rw [a₀,a₁,b₀,b₁]
    exact scaled_face_product (endpoint_interval i.isLt hA (hX i).1 (hX i).2).1
      (endpoint_interval i.isLt hA (hX i).1 (hX i).2).2
      (endpoint_interval i.isLt hB (hY i).1 (hY i).2).1
      (endpoint_interval i.isLt hB (hY i).1 (hY i).2).2

set_option maxRecDepth 8192 in
theorem faceBitWeight_digit_room {first len cap stride : ℕ} {A B : FaceEncoding}
    (hn : len ≤ 2^17) (ht : stride ≤ 2^10) (hA : fitsFace A first len)
    (hB : fitsFace B first len) (i : ℕ) (hi : i < len) :
    get lanes (faceBitWeight first len cap stride A B).positiveReversed i < 2^208 ∧
    get lanes (faceBitWeight first len cap stride A B).negativeReversed i < 2^208 := by
  obtain ⟨ha,HA⟩ := reversed_room hn (reversed_left hA)
  obtain ⟨hb,HB⟩ := reversed_room hn (reversed_right hA)
  obtain ⟨hC,HC⟩ := reversed_room hn (reversed_left hB)
  obtain ⟨hd,HD⟩ := reversed_room hn (reversed_right hB)
  have he := rawFaceSigns_pack (by decide : 200 ≤ lanes) ha hb hC hd HA HB HC HD
  dsimp only at he
  unfold faceBitWeight
  dsimp only
  rw [he]
  dsimp only
  have hs (f : ℕ → ℕ) : stride*pack (2^lanes) len f = pack (2^lanes) len (fun i => stride*f i) := by
    simp [pack,mul_sum,mul_assoc]
  rw [hs,hs]
  have H {x y : ℕ} (hx : x<2^97) (hy : y<2^97) : x*y < 2^194 :=
    (Nat.mul_lt_mul_of_lt_of_lt hx hy).trans_le (by decide)
  have p (j : ℕ) (hj : j<len) := max_lt (H (HB j hj).2.1 (HD j hj).2.1)
    (H (HA j hj).2.2 (HC j hj).2.2)
  have q (j : ℕ) (hj : j<len) := Nat.add_lt_add (H (HA j hj).2.1 (HD j hj).2.2)
    (H (HB j hj).2.2 (HC j hj).2.1)
  have P (x : ℕ) (h : x < 2^194) : stride*x < 2^208 :=
    (Nat.mul_le_mul ht h.le).trans_lt (by decide)
  have Q (x : ℕ) (h : x < 2^194+2^194) : stride*x < 2^208 :=
    (Nat.mul_le_mul ht h.le).trans_lt (by decide)
  rw [get_pack hi _ (fun j hj => (P _ (p j hj)).trans_le (by decide)),
    get_pack hi _ (fun j hj => (Q _ (q j hj)).trans_le (by decide))]
  exact ⟨P _ (p i hi),Q _ (q i hi)⟩

end Physical186.SourceCertificate
end


section
open PrimeGap186

namespace Physical186.SourceCertificate
open PackedNat

theorem actual_room (s : Fin 3) (u : Basis) {first len : ℕ} (h : first+len ≤ N) :
    fitsFace (trueFaceEncoding s u) first len := by
  intro i hi
  have hj : first+i < N := by omega
  exact ⟨FaceMatrix.width (FaceMatrix.strip_valid s u) hj,FaceMatrix.lowerRad_lt s u hj,
    FaceMatrix.upperRad_lt s u hj⟩

theorem trueFaceBitWeight_sound (s : Fin 3) (u v : Basis) {first len cap stride : ℕ}
    (h : first+len ≤ N) (hc : stride*2^194 ≤ cap) (ht : stride ≤ 2^22) :
    WeightSound lanes 108 len (fun i => (stride:ℝ)*
      ((prefixCoeff s (first+i.val) u/(trialMesh:ℝ))*(prefixCoeff s (first+i.val) v/(trialMesh:ℝ))))
      (trueFaceBitWeight first len cap stride s u v) := by
  have hn : len ≤ 2^17 := by
    have H : N ≤ 2^17 := by decide
    omega
  apply faceBitWeight_sound hn hc ht (actual_room s u h) (actual_room s v h)
  · intro i
    have hi : first+i.val < N := by have := i.isLt; omega
    simpa [trueFaceEncoding,FaceMatrix.entry] using FaceMatrix.radius_bounds s u hi
  · intro i
    have hi : first+i.val < N := by have := i.isLt; omega
    simpa [trueFaceEncoding,FaceMatrix.entry] using FaceMatrix.radius_bounds s v hi

end Physical186.SourceCertificate
end
