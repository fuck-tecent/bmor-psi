import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.JetRowsCore

section
section
open PrimeGap186
namespace Physical186.SourceCertificate
open PackedNat

def leftRounded (w b n : ℕ) (a z : Row) : Row :=
  {rounded w b n a z with packed := floorPacked b (a.packed*z.packed) (highMask w b n)}

theorem leftRounded_eq {w : ℕ} (hw : 0 < w) (b n : ℕ) (a z : Row) :
    leftRounded w b n a z = rounded w b n a z := by
  have ht : highMask w b n < 2^(w*n) := by
    rw [highMask_eq_pack hw,pow_mul]
    exact pack_lt _ (fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have he (x y : ℕ) :
      (x*y &&& highMask w b n) = (lowField w n x * lowField w n y &&& highMask w b n) := by
    have ht' (u : ℕ) : u &&& highMask w b n = (u % 2^(w*n)) &&& highMask w b n := by
      have h := Nat.and_mod_two_pow (a:=u) (b:=highMask w b n) (n:=w*n)
      rw [Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ ht),Nat.mod_eq_of_lt ht] at h
      exact h
    rw [ht',ht' (lowField w n x*lowField w n y)]
    simp only [lowField,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
    rw [← Nat.mul_mod]
  simp only [leftRounded,rounded,roundedMul,floorPacked,he a.packed z.packed]

namespace Jets

def shortTimes (a z : Eval) : Eval :=
  {times a z with row := leftRounded lanes precision N a.row z.row}

theorem shortTimes_eq (a z : Eval) : shortTimes a z = times a z := by
  simp only [shortTimes,leftRounded_eq (show 0 < lanes by decide),times]

def orderPower (q : Eval) : ℕ → Eval
  | 0 => identity
  | n+1 => shortTimes (orderPower q n) (shortTimes (invConst (n+1)) q)

def termsAt (q : Eval) (e : Fin 2) (n : ℕ) :=
  shortTimes (orderPower q n) (carryRow (n+e.val+1))

def onlySum (q : Eval) (e : Fin 2) : ℕ → Eval
  | 0 => empty
  | n+1 => plus (onlySum q e n) (integer 1 (termsAt q e n))

theorem orderPower_eq (q : Eval) (e : Fin 2) (k n : ℕ) :
    orderPower q n = (partialSum q e k n).1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orderPower,partialSum,shortTimes_eq,shortTimes_eq,ih]; rfl

theorem onlySum_eq (q : Eval) (e : Fin 2) (n : ℕ) : onlySum q e n = (partialSum q e 0 n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [onlySum,termsAt,orderPower_eq q e 0,shortTimes_eq,partialSum,ih,Nat.choose_zero_right]
    rfl

def sharedBackground (q : Eval) (e : Fin 2) (k t : ℕ) :=
  let r := times (scaledPower q k) linear
  plus (onlySum q e k) (shortTimes (termsAt q e k) (doubled r t).2)

theorem sharedBackground_eq (q : Eval) (e : Fin 2) (k t : ℕ) :
    sharedBackground q e k t = background q e k t := by
  rw [sharedBackground,background,onlySum_eq,termsAt,orderPower_eq q e 0,shortTimes_eq,shortTimes_eq]
  rfl

noncomputable def rawFast (b : Fin 6) (q : ℕ) (e : Fin 2) :=
  let A := firstBin b q
  let B := lastBin b q
  let y := tiltedRow A (lowStep b q)
  let f := sharedBackground (recipRow A (hardCap b)) e (exactOrder A) (tailDepth A)
  raw (e.val*A) (shortTimes (shortTimes y (markFactor A B e)) f)

theorem rawFast_eq (b : Fin 6) (q : ℕ) (e : Fin 2) :
    rawFast b q e = lowInput b q e := by
  simp only [rawFast,lowInput,lowEval,shortTimes_eq,sharedBackground_eq]

end Jets
end Physical186.SourceCertificate
end

section
open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Jets
open PackedNat

def leanEntry (x q : ℕ) := ((x*q^2) <<< 72)/zBase

theorem leanEntry_eq (x q : ℕ) : leanEntry x q = fastEntry scale x q := by
  have hg : gScale^2=2^136 := by decide +kernel
  have hS : ProfileInt.S=2^72*2^136 := by decide +kernel
  rw [leanEntry,fastEntry,Nat.shiftLeft_eq,hg,hS]
  have he : scale*(2^72*2^136)*x*q^2=(x*q^2*2^72)*(scale*2^136) := by ring
  have hd : scale*zBase*2^136=zBase*(scale*2^136) := by ring
  rw [he,hd,Nat.mul_div_mul_right _ _ (Nat.mul_pos (by decide : 0<scale) (Nat.two_pow_pos _))]

def leanProfile (first len raw : ℕ) : Row :=
  let a := zipFields lanes lanes (fun _ x g => leanEntry x g) 17 len first
    (raw >>> (lanes*first)) (FiberTable.directGUp >>> (lanes*first))
  ⟨a,digitSum lanes a,len⟩

theorem leanProfile_eq (first len raw : ℕ) :
    leanProfile first len raw = directProfileBound scale first len raw := by
  simp only [leanProfile,leanEntry_eq,directProfileBound,fastProfileBoundFrom,fastProfileFrom]

def bandIndex (n x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => bandIndex n x k + ((x &&& lowField lanes n (stripe lanes k (17-(k+1)))) <<< k)

theorem bandIndex_eq (n x k : ℕ) : bandIndex n x k = indexed lanes n 17 x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bandIndex,indexed,ih]

def leanLift (n : ℕ) (a : Row) : Row :=
  let u := lowField lanes n a.packed+(bandIndex n a.packed 17 <<< 1)
  {liftAngular n a with packed := floorPacked midpointBits (u*midpointFactor) (highMask lanes midpointBits n)}

theorem leanLift_eq (n : ℕ) (a : Row) : leanLift n a = liftAngular n a := by
  simp only [leanLift,bandIndex_eq,liftAngular,midpoint,midpointMul,midpointRaw]

def leanPowers (n : ℕ) : ℕ → Row → List Row
  | 0, a => [a]
  | k+1, a => a::leanPowers n k (leanLift n a)

theorem leanPowers_eq (n k : ℕ) (a : Row) : leanPowers n k a = powers n k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [leanPowers,powers,ih,leanLift_eq]

def leanOrders (f : Family) (k first stop e : ℕ) :=
  leanPowers stop e (shifted lanes first (leanProfile first (stop-first) (f.raw k)))

theorem leanOrders_eq (f : Family) (k first stop e : ℕ) :
    leanOrders f k first stop e = f.powersFor k first stop e := by
  simp only [leanOrders,leanPowers_eq,leanProfile_eq,Family.powersFor]

def leanList (f : Family) (as : List RankAtom) : List Stored :=
  let (l₀,r₀,k₀) := layout 0 as
  let (l₁,r₁,k₁) := layout 1 as
  let (l₂,r₂,k₂) := layout 2 as
  let (l₃,r₃,k₃) := layout 3 as
  let x₀ := leanOrders f 0 l₀ r₀ k₀
  let x₁ := leanOrders f 1 l₁ r₁ k₁
  let x₂ := leanOrders f 2 l₂ r₂ k₂
  let x₃ := leanOrders f 3 l₃ r₃ k₃
  as.map fun a =>
    let x := if a.channel=0 then x₀ else if a.channel=1 then x₁ else if a.channel=2 then x₂ else x₃
    restrict a.offset a.length (x.getD a.power zero)

theorem leanList_eq (f : Family) (as : List RankAtom) : leanList f as = f.atomList as := by
  simp only [leanList,leanOrders_eq,Family.atomList]

noncomputable def quickLow (b : Fin 6) (q : ℕ) : Family :=
  ⟨1,firstBin b q,fun k => rawFast b q (if k=0 then 0 else 1)⟩

theorem quickLow_eq (b : Fin 6) (q : ℕ) : quickLow b q = lowFamily b q := by
  simp only [quickLow,rawFast_eq,lowFamily]

open Symbols

def leanCheck (f : Family) (pack : Pack) (x : Piece) : Bool :=
  let a := x.1
  f.layoutCheck a.atoms && f.offsets a.atoms &&
    Pages.combinedCheck a (fun i => (leanList f a.atoms).getD i Stored.empty) pack x.2

theorem leanCheck_eq (f : Family) (pack : Pack) (x : Piece) :
    leanCheck f pack x = JetCheck f pack x := by
  simp only [leanCheck,leanList_eq,JetCheck]
  rfl

end Physical186.SourceCertificate.Jets
end

section
open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat Jets
noncomputable section

def jointWeight (n x f : ℕ) : SignedWeight :=
  let a := mixedHadamard lanes n 245 245 f x
  let m := lowField lanes n f * rootOffset
  let p := clipDiff 479 n a m
  let q := clipDiff 479 n m a
  ⟨p,q,digitSum lanes p,digitSum lanes q,2^203*2^245⟩

private theorem center_bound {i : ℕ} (hi : i<N) (j : ℕ) : rootCentered 128 j i < 2^225 := by
  have ht := (rootDigit_limit (by decide : 128≤144) hi j).1
  have hu : (rootOffset:ℤ) + rootLimit < ((2^225:ℕ):ℤ) := by decide +kernel
  unfold rootCentered
  omega

set_option maxRecDepth 8192 in
theorem jointWeight_eq {first n f : ℕ} (hn : first+n≤N) (j : ℕ)
    (hf : ∀ i<n, get lanes f i < 2^245) :
    jointWeight n (centerRow 128 first n j) f =
      multiplyWeight lanes n f (2^245) (fastRootDigits 128 first n (2^203) j) := by
  let x := centerRow 128 first n j
  let z := fastRootDigits 128 first n (2^203) j
  have hc (i : ℕ) (hi : i<n) :
      get lanes x i = rootCentered 128 j (first+(n-1-i)) := by
    rw [show x = _ from centerRow_eq (by decide : 128≤144) hn j,
      get_pack hi _ (fun a ha => (center_bound (by omega : first+(n-1-a)<N) j).trans (by decide))]
  have hx (i : ℕ) (hi : i<n) : get lanes x i < 2^225 := by
    rw [hc i hi]
    exact center_bound (by omega) j
  have hm : lowField lanes n f * rootOffset =
      pack (2^lanes) n (fun i => get lanes f i * rootOffset) := by
    rw [lowField_pack,pack,pack,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have ho : rootOffset < 2^225 := by decide +kernel
  have hu (i : ℕ) (hi : i<n) : get lanes f i * get lanes x i < 2^479 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hf i hi) (hx i hi)).trans_le (by decide +kernel)
  have hv (i : ℕ) (hi : i<n) : get lanes f i * rootOffset < 2^479 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hf i hi) ho).trans_le (by decide +kernel)
  have hr (i : ℕ) (hi : i<n) :
      get lanes z.positiveReversed i < 2^208 ∧ get lanes z.negativeReversed i < 2^208 := by
    unfold z
    rw [fastRootDigits_eq (by decide) hn,rootDigits_eq]
    exact root_room _ hn hi
  have hw := DickmanNat.rep_eq_pack (show 0 < lanes by decide) n rootOffset
  rw [DickmanNat.pack_eq_packedNat] at hw
  have he (i : ℕ) (hi : i<n) := (center_bound (by omega : first+(n-1-i)<N) j).trans
    (by decide : 2^225 < 2^479)
  have hp (i : ℕ) (hi : i<n) :
      get lanes z.positiveReversed i = get lanes x i - rootOffset := by
    dsimp only [z,fastRootDigits]
    rw [centerRow_eq (by decide) hn,hw,show lanes=479+1 by rfl,
      clipDiff_eq (b:=479) _ _ he (fun _ _ => ho.trans (by decide)),
      get_pack hi _ (fun i hi => (Nat.sub_le ..).trans_lt ((he i hi).trans (by decide)))]
    exact congrArg (·-rootOffset) (hc i hi).symm
  have hq (i : ℕ) (hi : i<n) :
      get lanes z.negativeReversed i = rootOffset - get lanes x i := by
    dsimp only [z,fastRootDigits]
    rw [centerRow_eq (by decide) hn,hw,show lanes=479+1 by rfl,
      clipDiff_eq (b:=479) _ _ (fun _ _ => ho.trans (by decide)) he,
      get_pack hi _ (fun _ _ => (Nat.sub_le ..).trans_lt (ho.trans (by decide)))]
    exact congrArg (rootOffset-·) (hc i hi).symm
  have hX := mixedHadamard_eq (by decide : 245≤lanes) le_rfl hf
    (fun i hi => (hx i hi).trans (by decide : 2^225<2^245))
  have hF (i : ℕ) (hi : i<n) := (hf i hi).trans (by decide : 2^245<2^251)
  have hP := mixedHadamard_eq (by decide : 251≤lanes) (by decide : 208≤251) (fun i hi =>
    (hr i hi).1) hF
  have hQ := mixedHadamard_eq (by decide : 251≤lanes) (by decide : 208≤251) (fun i hi =>
    (hr i hi).2) hF
  rw [show lanes=479+1 by rfl] at hu hv hp hq
  have h₁ : clipDiff 479 n (mixedHadamard lanes n 245 245 f x)
      (lowField lanes n f*rootOffset) = mixedHadamard lanes n 208 251 z.positiveReversed f := by
    rw [hX,hm,hP,show lanes=479+1 by rfl,clipDiff_eq _ _ hu hv,pack,pack]
    refine sum_congr rfl fun i hi => ?_
    rw [← Nat.mul_sub,show get (479+1) z.positiveReversed i = _ from hp i (mem_range.mp hi),mul_comm _ (get (479+1) f i)]
  have h₂ : clipDiff 479 n (lowField lanes n f*rootOffset)
      (mixedHadamard lanes n 245 245 f x) = mixedHadamard lanes n 208 251 z.negativeReversed f := by
    rw [hX,hm,hQ,show lanes=479+1 by rfl,clipDiff_eq _ _ hv hu,pack,pack]
    refine sum_congr rfl fun i hi => ?_
    rw [← Nat.mul_sub,show get (479+1) z.negativeReversed i = _ from hq i (mem_range.mp hi),mul_comm _ (get (479+1) f i)]
  change jointWeight n x f = multiplyWeight lanes n f (2^245) z
  dsimp only [jointWeight,multiplyWeight]
  rw [h₁,h₂]
  rfl

def shortFactor (b : Fin 6) (q first n : ℕ) :=
  revResize lanes lanes (n.log2+1) n ((radialInput b q 40) >>> (lanes*first))

theorem shortFactor_eq (b : Fin 6) (q : ℕ) {first n : ℕ} (hn : first+n≤N) :
    shortFactor b q first n = lowFactor b q 40 first n := by
  have hl : n ≤ 2^17 := (Nat.le_add_left n first).trans (hn.trans (by decide))
  rw [shortFactor,lowFactor,revResize_eq le_rfl Nat.lt_log2_self.le (fun _ _ => get_lt ..),
    revResize_eq le_rfl hl (fun _ _ => get_lt ..)]

def jointLow (b : Fin 6) (q : ℕ) : OnePack := fun y first n =>
  if first≤firstRadial b q 40 ∧ first+ n=endRadial b q ∧ firstRadial b q 40≤endRadial b q ∧
      endRadial b q≤N ∧ radialCheck b q 40=true then
    let r := firstRadial b q 40
    let m := endRadial b q-r
    roundedWeight lanes m 208
      (jointWeight m (centerRow 128 r m (y/4)) (shortFactor b q r m))
  else lowRoot b q y first n

theorem jointLow_eq (b : Fin 6) (q : ℕ) : jointLow b q = lowRoot b q := by
  funext y first n
  unfold jointLow
  split
  · next h =>
    obtain ⟨ha,he,hz,hn,hc⟩ := h
    have hl : firstRadial b q 40+(endRadial b q-firstRadial b q 40)≤N := by omega
    dsimp only
    rw [shortFactor_eq b q hl,jointWeight_eq hl _ (fun i hi => by
      rw [lowFactor_get _ _ _ hl hi]
      exact lowDigit_bound hc _)]
    simp only [lowRoot,lowWindowed,lowRootInside,lowTimes,he,max_eq_right ha,
      min_eq_right hz,min_self,max_eq_right hz,Nat.sub_self,padWeight,mul_zero,Nat.shiftLeft_zero]
  · rfl

end
end Physical186.SourceCertificate.Symbols
end
end


section
section
namespace Physical186.SourceCertificate.Batch
open PackedNat

def sparse (w k y : ℕ) : ℕ :=
  y * DickmanNat.rep (w*k) k &&& (DickmanNat.rep (w*(k+1)) k * ((1 <<< w)-1))

def select (w k x y : ℕ) : ℕ :=
  x * sparse w k y &&& (DickmanNat.rep (w*(k+2)) k * ((1 <<< w)-1))

def diag (w k x y : ℕ) : ℕ :=
  select w k x y % ((1 <<< (w*(k+1)))-1)

def fast (w k n x y : ℕ) :=
  if n=0 then 0 else
  let m := (n+k-1)/k
  zipFields (w*k) (w*k) (fun _ => diag w k) (m.log2+1) m 0
    (lowField w n x) (lowField w n y)

end Physical186.SourceCertificate.Batch
end

section
namespace Physical186.SourceCertificate.Batch
open PackedNat Finset

private theorem grouped_get (w p x j i : ℕ) (hi : i<p) :
    get w (get (w*p) x j) i = get w x (p*j+i) := by
  have h : get (w*p) x j = lowField w p (x >>> (w*(p*j))) := by
    simp only [PackedNat.get,lowField,mul_assoc]
  rw [h,get_lowField _ _ hi,get_shiftRight]

private theorem select_eq {w s k x : ℕ} (hw : 0 < w) (hs : k ≤ s)
    (y : ℕ → ℕ) (hx : x < (2^w)^s) (hy : ∀ i<k, ∀ j < s, get w x j*y i < 2^w) :
    (x*pack (2^(w*s)) k y &&& DickmanNat.rep (w*(s+1)) k * ((1 <<< w)-1)) =
      pack (2^(w*(s+1))) k (fun i => get w x i*y i) := by
  have hp (i : ℕ) : x*y i = pack (2^w) s (fun j => get w x j*y i) := by
    rw [← low_of_lt hx,lowField_pack]
    conv_lhs => rw [pack,sum_mul]
    conv_rhs => rw [pack]
    exact sum_congr rfl fun j hj => by rw [get_pack (mem_range.mp hj) _ (fun _ _ => get_lt ..)]; ring
  have hlt (i : ℕ) (hi : i<k) : x*y i < 2^(w*s) := by
    rw [hp,pow_mul]
    exact pack_lt _ (hy _ hi)
  have hm : x*pack (2^(w*s)) k y = pack (2^(w*s)) k (fun i => x*y i) := by
    rw [pack,pack,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hmask := DickmanNat.rep_eq_pack (show 0<w*(s+1) by positivity) k (2^w-1)
  rw [DickmanNat.pack_eq_packedNat] at hmask
  have hmaskLt (i : ℕ) (_ : i<k) : 2^w-1 < 2^(w*(s+1)) :=
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right w (by omega)))
  rw [Nat.shiftLeft_eq,one_mul,hmask,hm,← low_of_lt (Nat.and_le_right.trans_lt (pack_lt _ hmaskLt)),
    lowField_pack,pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [get_land,get_pack h _ hmaskLt,Nat.and_two_pow_sub_one_eq_mod,get_eq_div_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_right w (by omega))),
    ← pow_mul,show w*(s+1)*i=w*(s*i+i) by ring,pow_mul 2 w (s*i+i),← get_eq_div_mod,
    ← grouped_get w s _ i i (h.trans_le hs),get_pack h _ hlt,hp i,get_pack (h.trans_le hs) _ (hy _ h)]


private theorem packCongr {a b d : ℕ} (h : Nat.ModEq d a b) (k : ℕ) (f : ℕ → ℕ) :
    Nat.ModEq d (pack a k f) (pack b k f) := by
  induction k with
  | zero => simp [pack,Nat.ModEq]
  | succ n ih =>
    rw [pack,pack,sum_range_succ,sum_range_succ]
    exact ih.add ((h.pow _).mul_left _)

private theorem diag_eq {w k x y : ℕ}
    (hw : 0 < w) (hk : 0<k) (hx : x < 2^(w*k)) (hy : y < 2^(w*k))
    (hxy : ∀ i<k, ∀ j<k, get w x i * get w y j < 2^w) :
    diag w k x y = pack (2^w) k (fun i => get w x i * get w y i) := by
  have hr : DickmanNat.rep (w*k) k = pack (2^(w*k)) k (fun _ => 1) := by
    rw [← mul_one (DickmanNat.rep _ _),DickmanNat.rep_eq_pack (by positivity),DickmanNat.pack_eq_packedNat]
  have hsp : sparse w k y = pack (2^(w*(k+1))) k (get w y) := by
    rw [sparse,hr,select_eq hw le_rfl _ (by rwa [← pow_mul]) (fun _ _ _ _ => by
      rw [mul_one]; exact get_lt ..)]
    simp only [mul_one]
  have hx' : x < (2^w)^(k+1) := by
    rw [pow_mul] at hx
    exact hx.trans_le (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  have hxy' (i : ℕ) (hi : i<k) (j : ℕ) (hj : j<k+1) : get w x j * get w y i < 2^w := by
    by_cases hu : j<k
    · exact hxy j hu i hi
    · rw [show j=k by omega,get_eq_div_mod,Nat.div_eq_of_lt (by rwa [← pow_mul]),Nat.zero_mod,zero_mul]
      exact Nat.two_pow_pos _
  have he : Nat.ModEq (2^(w*(k+1))-1) (2^(w*(k+1))) 1 := by
    have h₀ := Nat.two_pow_pos (w*(k+1))
    exact (Nat.modEq_iff_dvd' h₀).mpr dvd_rfl |>.symm
  have he' := he.mul_right (2^w)
  rw [← pow_add,show w*(k+1)+w=w*(k+2) by ring,one_mul] at he'
  have hf : pack (2^w) k (fun i => get w x i * get w y i) < 2^(w*(k+1))-1 := by
    have ha := pack_lt _ (fun i hi => hxy i hi i hi)
    have hb : (2^w)^k < 2^(w*(k+1)) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_right (one_lt_pow₀ (by decide) hw.ne') (Nat.lt_succ_self k)
    omega
  rw [diag,select,hsp,select_eq hw (Nat.le_succ k) _ hx' hxy',Nat.shiftLeft_eq,one_mul,
    show _ % _ = _ from packCongr he' k (fun i => get w x i * get w y i),Nat.mod_eq_of_lt hf]


private theorem blocks (w k m : ℕ) (f : ℕ → ℕ) :
    pack (2^(w*k)) m (fun i => pack (2^w) k (fun j => f (k*i+j))) =
      pack (2^w) (k*m) f := by
  induction m with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.mul_succ,pack_append (2^w) (k*n) k f,pack,sum_range_succ,← pack,ih,pow_mul,pow_mul _ k n]
    exact congrArg (_ + ·) (mul_comm ..)

private theorem get_pad {i n : ℕ} (w x : ℕ) : get w (lowField w n x) i = if i<n then get w x i else 0 := by
  split
  · next h => exact get_lowField _ _ h
  · next h =>
    have hu : lowField w n x < (2^w)^i := by
      rw [lowField_pack]
      exact (pack_lt _ (fun _ _ => get_lt ..)).trans_le (Nat.pow_le_pow_right (by positivity) (by omega))
    rw [get_eq_div_mod,Nat.div_eq_of_lt hu,Nat.zero_mod]

theorem fast_eq {w k n x y : ℕ} (hw : 0<w) (hk : 0<k)
    (hxy : ∀ i<n, ∀ j<n, get w x i * get w y j < 2^w) :
    fast w k n x y = pack (2^w) n (fun i => get w x i * get w y i) := by
  by_cases ht : n=0
  · simp [fast,ht,pack]
  let m := (n+k-1)/k
  have hm : n≤k*m := by
    have := Nat.mod_lt (n+k-1) hk
    have := Nat.mod_add_div (n+k-1) k
    unfold m
    omega
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro h;rw [h,mul_zero] at hm;omega)
  let f (i : ℕ) := if i<n then get w x i * get w y i else 0
  have hp (i : ℕ) :
      diag w k (get (w*k) (lowField w n x) i) (get (w*k) (lowField w n y) i) =
      pack (2^w) k (fun j => f (k*i+j)) := by
    have hg (j : ℕ) (hj : j<k) (a : ℕ) :
        get w (get (w*k) (lowField w n a) i) j = if k*i+j<n then get w a (k*i+j) else 0 := by
      rw [grouped_get w k _ i j hj,get_pad]
    have h (u : ℕ) (hu : u<k) (v : ℕ) (hv : v<k) :
        get w (get (w*k) (lowField w n x) i) u *
        get w (get (w*k) (lowField w n y) i) v < 2^w := by
      rw [hg u hu,hg v hv]
      split_ifs with ha hb
      · exact hxy _ ha _ hb
      all_goals simp
    rw [diag_eq hw hk (get_lt ..) (get_lt ..) h,pack,pack]
    refine sum_congr rfl fun j hj => ?_
    simp only [hg _ (mem_range.mp hj),f]
    split <;> simp
  have he : pack (2^w) (k*m) f = pack (2^w) n (fun i => get w x i * get w y i) := by
    rw [pack,pack]
    trans ∑ i ∈ range n, f i * (2^w)^i
    · symm
      apply sum_subset (range_mono hm)
      intro i _ hi
      simp [f,mt mem_range.mpr hi]
    · exact sum_congr rfl fun i hi => by rw [show f i = _ by exact ite_eq_left (mem_range.mp hi)]
  rw [fast,ite_eq_right ht]
  change zipFields (w*k) (w*k) _ _ m 0 _ _ = _
  rw [zipFields_eq hm' Nat.lt_log2_self.le]
  simp only [hp,blocks,he]

theorem fast_mixed {w k n u v x y : ℕ} (hw : 0<w) (hk : 0<k)
    (hu : u≤v) (hv : u+v≤w) (hx : ∀ i<n, get w x i < 2^u)
    (hy : ∀ i<n, get w y i < 2^v) :
    fast w k n x y = mixedHadamard w n u v x y := by
  rw [mixedHadamard_eq (by omega) hu hx hy]
  apply fast_eq hw hk
  intro i hi j hj
  exact (Nat.mul_lt_mul_of_lt_of_lt (hx _ hi) (hy _ hj)).trans_le
    (by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) hv)

end Physical186.SourceCertificate.Batch
end
end


section
section
open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open PackedNat Jets
noncomputable section

def batchWeight (n x f : ℕ) : SignedWeight :=
  let a := Batch.fast lanes 16 n f x
  let m := lowField lanes n f * rootOffset
  let p := clipDiff 479 n a m
  let q := clipDiff 479 n m a
  ⟨p,q,digitSum lanes p,digitSum lanes q,2^203*2^245⟩

theorem batchWeight_eq {first n f : ℕ} (hn : first+n≤N) (j : ℕ)
    (hf : ∀ i<n, get lanes f i < 2^245) :
    batchWeight n (centerRow 128 first n j) f = jointWeight n (centerRow 128 first n j) f := by
  have hc (i : ℕ) (hi : i<N) : rootCentered 128 j i < 2^225 := by
    have ht := (rootDigit_limit (by decide : 128≤144) hi j).1
    have hu : (rootOffset:ℤ)+rootLimit < ((2^225:ℕ):ℤ) := by decide +kernel
    unfold rootCentered
    omega
  have hx (i : ℕ) (hi : i<n) : get lanes (centerRow 128 first n j) i < 2^225 := by
    rw [centerRow_eq (by decide) hn,get_pack hi _ (fun i hi =>
      (hc (first+(n-1-i)) (by omega)).trans (by decide))]
    exact hc _ (by omega)
  have he : Batch.fast lanes 16 n f (centerRow 128 first n j) =
      mixedHadamard lanes n 245 245 f (centerRow 128 first n j) := by
    rw [mixedHadamard_eq (by decide) le_rfl hf
      (fun i hi => (hx i hi).trans (by decide : 2^225<2^245)),Batch.fast_eq (by decide) (by decide)]
    intro i hi k hk
    exact (Nat.mul_lt_mul_of_lt_of_lt (hf i hi) (hx k hk)).trans_le (by decide +kernel)
  rw [batchWeight,he]
  rfl

def batchLow (b : Fin 6) (q : ℕ) : OnePack := fun y first n =>
  if first≤firstRadial b q 40 ∧ first+n=endRadial b q ∧ firstRadial b q 40≤endRadial b q ∧
      endRadial b q≤N ∧ radialCheck b q 40=true then
    let r := firstRadial b q 40
    let m := endRadial b q-r
    roundedWeight lanes m 208
      (batchWeight m (centerRow 128 r m (y/4)) (shortFactor b q r m))
  else lowRoot b q y first n

theorem batchLow_eq (b : Fin 6) (q : ℕ) : batchLow b q = lowRoot b q := by
  rw [← jointLow_eq b q]
  funext y first n
  unfold batchLow jointLow
  split
  · next h =>
    obtain ⟨ha,he,hz,hn,hc⟩ := h
    have hl : firstRadial b q 40+(endRadial b q-firstRadial b q 40)≤N := by omega
    dsimp only
    rw [shortFactor_eq b q hl,batchWeight_eq hl _ (fun i hi => by
      rw [lowFactor_get _ _ _ hl hi]
      exact lowDigit_bound hc _)]
  · rfl

end
end Physical186.SourceCertificate.Symbols
end
end


section
namespace Physical186.SourceCertificate.Symbols
noncomputable section

def cutRead (b : Block) (atom : ℕ → Stored) (pack : Pack) (start len : ℕ) (z : ℤ) : Bool :=
  let (dims,good,regs) := Pages.readStream b atom
  let (ok,total) := Pages.sumCharges pack dims regs ((b.outs.drop start).take len)
  good && ok && decide (total≤z)

theorem cutRead_spec {b : Block} {atom : ℕ → Stored} {pack : Pack} {a n : ℕ} {z : ℤ} :
    cutRead b atom pack a n z=true ↔
      let regs := Pages.compute atom b.gates [] true
      let out := (b.outs.drop a).take n
      regs.1=true ∧
      (out.all fun u => decide ((Pages.cost b pack u).positiveMass<2^lanes ∧
          (Pages.cost b pack u).negativeMass<2^lanes))=true ∧
      out.all (Pages.fitsWeight b pack regs.2)=true ∧ (out.map (Pages.charge b pack regs.2)).sum ≤ z := by
  unfold cutRead
  rw [Pages.readStream_eq]
  cases Pages.compute atom b.gates [] true
  simp only [Pages.sumCharges_spec,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

private theorem split_take {α : Type*} (l : List α) (a n m : ℕ) :
    (l.drop a).take (n+m) = (l.drop a).take n ++ (l.drop (a+n)).take m := by
  have h := List.take_append_drop n ((l.drop a).take (n+m))
  rw [List.take_take,min_eq_left (Nat.le_add_right ..),← List.take_drop,List.drop_drop] at h
  exact h.symm

theorem cutRead.join {b : Block} {atom : ℕ → Stored} {pack : Pack} {a n m : ℕ} {u v : ℤ}
    (h₁ : cutRead b atom pack a n u=true) (h₂ : cutRead b atom pack (a+n) m v=true) :
    cutRead b atom pack a (n+m) (u+v)=true := by
  rw [cutRead_spec] at *
  rcases h₁ with ⟨ha,hb,hc,hd⟩
  rcases h₂ with ⟨_,he,hf,hg⟩
  dsimp only
  rw [split_take,List.all_append,List.all_append,List.map_append,List.sum_append]
  exact ⟨ha,Bool.and_eq_true_iff.mpr ⟨hb,he⟩,Bool.and_eq_true_iff.mpr ⟨hc,hf⟩,add_le_add hd hg⟩

theorem cutRead.final {b : Block} {atom : ℕ → Stored} {pack : Pack} {n : ℕ} {z total : ℤ}
    (h : cutRead b atom pack 0 n z=true) (hn : n=b.outs.length) (hz : z≤total) :
    Pages.combinedCheck b atom pack total=true := by
  subst n
  unfold cutRead at h
  rw [Pages.readStream_eq] at h
  rw [List.drop_zero,List.take_length] at h
  unfold Pages.combinedCheck
  rw [Pages.readStream_eq]
  cases he : Pages.compute atom b.gates [] true with
  | mk good regs =>
    rw [he] at h
    cases he' : Pages.sumCharges pack (Pages.dimensions b) regs b.outs with
    | mk ok v =>
      simp only [he',Bool.and_eq_true,decide_eq_true_eq] at h ⊢
      exact ⟨h.1,h.2.trans hz⟩

def palmCut (p : RankData) (pack : Pack) (x : Piece) (offset len : ℕ) (bound : ℤ) : Bool :=
  p.atomLayoutCheck x.1.atoms && RankData.sameStarts x.1.atoms &&
    x.1.atoms.all p.supportOK && cutRead x.1 (p.packedAtoms x.1.atoms) pack offset len bound

def jetCut (f : Jets.Family) (pack : Pack) (x : Piece) (offset len : ℕ) (bound : ℤ) : Bool :=
  f.layoutCheck x.1.atoms && f.offsets x.1.atoms &&
    cutRead x.1 (f.storage x.1.atoms) pack offset len bound

variable {p : RankData} {f : Jets.Family} {pack : Pack} {x : Piece} {a n m : ℕ} {u v z : ℤ}

theorem palmCut.join (h₁ : palmCut p pack x a n u=true)
    (h₂ : palmCut p pack x (a+n) m v=true) : palmCut p pack x a (n+m) (u+v)=true := by
  simp only [palmCut,Bool.and_eq_true] at *
  exact ⟨h₁.1,cutRead.join h₁.2 h₂.2⟩

theorem jetCut.join (h₁ : jetCut f pack x a n u=true)
    (h₂ : jetCut f pack x (a+n) m v=true) : jetCut f pack x a (n+m) (u+v)=true := by
  simp only [jetCut,Bool.and_eq_true] at *
  exact ⟨h₁.1,cutRead.join h₁.2 h₂.2⟩

theorem palmCut.final (h : palmCut p pack x 0 n z=true)
    (hn : n=x.1.outs.length) (hz : z≤x.2) : PalmCheck p pack x=true := by
  simp only [palmCut,PalmCheck,Bool.and_eq_true] at *
  exact ⟨h.1,cutRead.final h.2 hn hz⟩

theorem jetCut.final (h : jetCut f pack x 0 n z=true)
    (hn : n=x.1.outs.length) (hz : z≤x.2) : JetCheck f pack x=true := by
  simp only [jetCut,JetCheck,Bool.and_eq_true] at *
  exact ⟨h.1,cutRead.final h.2 hn hz⟩

theorem palmCut_eq (p : RankData) (pack : Pack) (x : Piece)
    (h : palmCut p pack x 0 x.1.outs.length x.2=true) : PalmCheck p pack x=true :=
  palmCut.final h rfl le_rfl

theorem jetCut_eq (f : Jets.Family) (pack : Pack) (x : Piece)
    (h : jetCut f pack x 0 x.1.outs.length x.2=true) : JetCheck f pack x=true :=
  jetCut.final h rfl le_rfl

end
end Physical186.SourceCertificate.Symbols
end


section
open Finset PrimeGap186
namespace Physical186.SourceCertificate.WindowDot
open PackedNat

def leading (w z : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k+1, a, b =>
    let d := (a+b+1)/2
    if lowField w d z = 0 then leading w z k d b else leading w z k a (d-1)

def col (w W n x : ℕ) :=
  if w=W then lowField w n x else widen w W 17 n x

theorem col_eq {w W n : ℕ} (hw : w≤W) (hW : 0<W) (hn : n≤2^17) (x : ℕ) :
    col w W n x = pack (2^W) n (get w x) := by
  unfold col
  split
  · subst W
    exact lowField_pack w n x
  · exact widen_eq hw hW hn

theorem middle_low {n : ℕ} (hn : 0<n) (w x y : ℕ) :
    middle w n (lowField w n x) (lowField w n y) = middle w n x y := by
  have he : lowField w n (lowField w n x*lowField w n y) = lowField w n (x*y) := by
    simp only [lowField_pack,pack_get,Nat.mod_mul_mod,Nat.mul_mod_mod]
  unfold middle
  rw [← get_lowField w _ (by omega : n-1<n),he,get_lowField w _ (by omega : n-1<n)]

theorem left_col {w W n : ℕ} (hw : w≤W) (hW : 0<W) (hn : n≤2^17) (x : ℕ)
    {m : ℕ} (hm : m≤n) :
    lowField W m (col w W n x) = col w W m x := by
  rw [col_eq hw hW hn,col_eq hw hW (hm.trans hn),lowField_pack,pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  rw [get_pack ((mem_range.mp hi).trans_le hm) _ (fun j _ =>
    (get_lt w x j).trans_le (Nat.pow_le_pow_right (by decide) hw))]

theorem slide_col {w W n d y : ℕ} (hw : w≤W) (hW : 0<W) (hn : n≤2^17)
    (hd : d≤n) (hz : lowField w d y=0) :
    col w W n y = col w W (n-d) (y >>> (w*d)) <<< (W*d) := by
  have hz' : pack (2^W) d (get w y) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [← get_lowField w _ (mem_range.mp hi),hz,get_eq_div_mod,Nat.zero_div,Nat.zero_mod,zero_mul]
  rw [col_eq hw hW hn,col_eq hw hW ((Nat.sub_le n d).trans hn)]
  conv_lhs => arg 2; rw [← Nat.add_sub_of_le hd]
  rw [pack_append,hz',zero_add,Nat.shiftLeft_eq,pow_mul,mul_comm,pack,pack]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [get_shiftRight]

def short (w W n x y : ℕ) :=
  if y=0 then 0 else
  let d := leading w y 5 0 n
  if d<n ∧ lowField w d y = 0 then
    middle W (n-d) (col w W (n-d) x) (col w W (n-d) (y >>> (w*d)))
  else middle W n (col w W n x) (col w W n y)

theorem short_eq {w W n : ℕ} (hw : w≤W) (hW : 0<W) (hn : n≤2^17) (x y : ℕ) :
    short w W n x y = middle W n (col w W n x) (col w W n y) := by
  unfold short
  split
  · subst y
    simp [col_eq hw hW hn,get_eq_div_mod,pack,middle]
  dsimp only
  split
  · rename_i h
    let d := leading w y 5 0 n
    have hd : d<n := h.1
    have hs : n-1-d=n-d-1 := by omega
    rw [slide_col hw hW hn hd.le h.2]
    conv_rhs =>
      rw [middle,show ∀ a b, a * (b <<< (W*d)) = (a*b) <<< (W*d) from
        fun a b => by rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,mul_assoc],
        get_shifted,ite_eq_left (by omega),hs]
    change _ = middle W (n-d) (col w W n x) (col w W (n-d) (y >>> (w*d)))
    conv_rhs =>
      rw [← middle_low (by omega : 0<n-d),left_col hw hW hn _ (Nat.sub_le n d),
        left_col hw hW ((Nat.sub_le n d).trans hn) _ le_rfl]
  · rfl

def total (w W n : ℕ) (a : Row) (z : SignedWeight) : ℤ :=
  (short w W n a.packed z.positiveReversed:ℤ) - short w W n a.packed z.negativeReversed +
    (a.loss*z.errorWeight:ℕ)

theorem total_eq {w W n : ℕ} (hw : w≤W) (hW : 0<W) (hn : n≤2^17)
    (a : Row) (z : SignedWeight) :
    total w W n a z = numerator W n (widenRow w W n a) (widenWeight w W n z) := by
  simp only [total,short_eq hw hW hn,col_eq hw hW hn,numerator,widenRow,widenWeight,widen_eq hw hW hn]

theorem total_same {w n : ℕ} (hn : 0<n) (ht : n≤2^17) (a : Row) (z : SignedWeight) :
    total w w n a z = numerator w n a z := by
  by_cases hw : 0<w
  · simp only [total,short_eq le_rfl hw ht,col,ite_true,middle_low hn,numerator]
  · have h0 : w=0 := by omega
    subst w
    simp [total,short,numerator,middle,get_eq_div_mod]

end Physical186.SourceCertificate.WindowDot
end

section
open Finset
namespace Physical186.SourceCertificate.ShortRows
open PackedNat Pages Symbols

def E (k x y : ℕ) : Prop := Nat.ModEq ((2^lanes)^k) x y

theorem E.smaller {k m x y : ℕ} (h : E k x y) (hm : m≤k) : E m x y :=
  Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ hm) h

theorem E.low {k m x y : ℕ} (h : E k x y) (hm : m≤k) :
    lowField lanes m x = lowField lanes m y := by
  rw [lowField_pack,lowField_pack,pack_get,pack_get]
  exact h.smaller hm

theorem E.cut {k x y : ℕ} (h : E k x y) (n : ℕ) :
    E k (Trimmed.cut lanes n x) (lowField lanes n y) := by
  rw [Trimmed.cut_eq]
  by_cases hn : n≤k
  · rw [h.low hn]
    exact Nat.ModEq.refl _
  · unfold E Nat.ModEq
    simp only [lowField_pack,pack_get,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : k≤n))]
    exact h

theorem E.digit {k x y : ℕ} (h : E k x y) {i : ℕ} (hi : i<k) :
    get lanes x i = get lanes y i := by
  rw [← get_lowField lanes _ hi,h.low le_rfl,get_lowField lanes _ hi]

def prod (k n x y : ℕ) :=
  let m := min k n
  floorPacked precision (Trimmed.cut lanes m x * Trimmed.cut lanes m y)
    (Trimmed.maskAt lanes precision m)

theorem E.prod {k x x' y y' : ℕ} (hx : E k x x') (hy : E k y y') (n : ℕ) :
    E k (ShortRows.prod k n x y) (roundedMul lanes precision n x' y') := by
  have hw : 0<lanes := by decide
  have hp : precision≤lanes := by decide
  simp only [ShortRows.prod,Trimmed.maskAt_eq,Trimmed.cut_eq]
  by_cases hn : n≤k
  · rw [min_eq_right hn,hx.low hn,hy.low hn]
    exact Nat.ModEq.refl _
  · rw [min_eq_left (by omega : k≤n)]
    have he : E k (lowField lanes k x*lowField lanes k y)
        (lowField lanes n x'*lowField lanes n y') := by
      apply Nat.ModEq.mul
      · unfold Nat.ModEq
        rw [lowField_pack,lowField_pack,pack_get,pack_get,Nat.mod_mod,
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : k≤n))]
        exact hx
      · unfold Nat.ModEq
        rw [lowField_pack,lowField_pack,pack_get,pack_get,Nat.mod_mod,
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : k≤n))]
        exact hy
    unfold E Nat.ModEq
    rw [← pack_get,← pack_get]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [get_rounded hw hp hi',roundedMul,get_rounded hw hp (hi'.trans_le (by omega : k≤n)),he.digit hi']

def ptr := load 0

def numAt (k : ℕ) (atom : ℕ → Stored) (s : File ℕ) : Gate → ℕ
  | .input i => (atom i).row.packed
  | .add n i j => Trimmed.cut lanes n (ptr s i) + Trimmed.cut lanes n (ptr s j)
  | .mul n i j => prod k n (ptr s i) (ptr s j)
  | .scale c i => c * ptr s i
  | .shift l i => ptr s i <<< (lanes*l)

def Matches (k : ℕ) (s : File ℕ) (r : File Stored) : Prop :=
  ∀ i, E k (ptr s i) (reg r i).row.packed

theorem matches_num {k : ℕ} {s : File ℕ} {r : File Stored}
    (h : Matches k s r) (atom : ℕ → Stored) (g : Gate) :
    E k (numAt k atom s g) (num atom r g).row.packed := by
  cases g with
  | input i => exact Nat.ModEq.refl _
  | add n i j =>
    simp only [numAt,num,added,Trimmed.clip_eq,clipped]
    exact Nat.ModEq.add ((h i).cut n) ((h j).cut n)
  | scale c i =>
    simp only [numAt,num,multiplied]
    exact Nat.ModEq.mul_left c (h i)
  | shift l i =>
    simp only [numAt,num,shifted,Nat.shiftLeft_eq]
    exact Nat.ModEq.mul_right _ (h i)
  | mul n i j =>
    simp only [numAt,num,narrowMul]
    split
    · simp only [Trimmed.product_eq,rounded]
      exact (h i).prod (h j) n
    · have hn (a : Row) : (exactMass lanes (clipped lanes n a)).packed = lowField lanes n a.packed := by
        simp only [exactMass]
        split <;> rfl
      have hid (x : ℕ) : lowField lanes n (lowField lanes n x) = lowField lanes n x := by
        simp only [lowField_pack,pack_get,Nat.mod_mod]
      simp only [Trimmed.product_eq,rounded,hn,roundedMul,hid]
      exact (h i).prod (h j) n

theorem matches_push {k : ℕ} {s : File ℕ} {r : File Stored} (h : Matches k s r)
    {x : ℕ} {a : Stored} (hx : E k x a.row.packed) : Matches k (push x s) (push a r) := by
  intro i
  specialize h (i-1)
  simp only [ptr,reg,load_eq,flatten_push] at *
  cases i with
  | zero => exact hx
  | succ i => exact h

def more (k : ℕ) (atom : ℕ → Stored) (s : File ℕ) (g : Gate) :=
  push (numAt k atom s g) s

theorem matches_all {k : ℕ} (atom : ℕ → Stored) (gs : List Gate) (good : Bool)
    {s : File ℕ} {r : File Stored} (h : Matches k s r) :
    Matches k (gs.foldl (more k atom) s) (compute atom gs r good).2 := by
  induction gs generalizing s r good with
  | nil => exact h
  | cons g gs ih =>
    rw [List.foldl_cons,compute]
    exact ih _ (matches_push h (matches_num h atom g))

def shortRead (k : ℕ) (b : Block) (atom : ℕ → Stored) :=
  foldCode (more k atom) b.code []

theorem shortRead_eq (k : ℕ) (b : Block) (atom : ℕ → Stored) :
    Matches k (shortRead k b atom) (readStream b atom).2.2 := by
  rw [shortRead,foldCode_eq,readStream_eq]
  apply matches_all
  intro i
  exact Nat.ModEq.refl _

end Physical186.SourceCertificate.ShortRows
end

section
open Finset
namespace Physical186.SourceCertificate.ShortRows
open PackedNat Pages Symbols

def short (k W n x t y : ℕ) :=
  if y=0 then 0 else
  if 0<k ∧ k<n ∧ n≤2^17 ∧ lowField lanes (n-k) y = 0 then
    middle W k (WindowDot.col lanes W k t)
      (WindowDot.col lanes W k (y >>> (lanes*(n-k))))
  else WindowDot.short lanes W n x y

theorem short_eq {k W n x t y : ℕ} (hw : lanes≤W) (h : E k t x) :
    short k W n x t y = WindowDot.short lanes W n x y := by
  unfold short
  split
  · subst y
    simp only [WindowDot.short,ite_true]
  split
  · rename_i hz
    obtain ⟨hk,hn,ht,hz⟩ := hz
    have hW : 0<W := lt_of_lt_of_le (by decide : 0<lanes) hw
    have h₁ : WindowDot.col lanes W k t = WindowDot.col lanes W k x := by
      rw [WindowDot.col_eq hw hW (hn.le.trans ht),WindowDot.col_eq hw hW (hn.le.trans ht)]
      apply sum_congr rfl
      intro i hi
      rw [h.digit (mem_range.mp hi)]
    rw [h₁,WindowDot.short_eq hw hW ht,WindowDot.slide_col hw hW ht (Nat.sub_le n k) hz,
        Nat.sub_sub_self hn.le]
    conv_rhs =>
      rw [middle,show ∀ a b, a * (b <<< (W*(n-k))) = (a*b) <<< (W*(n-k)) from
        fun a b => by rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,mul_assoc],
        get_shifted,ite_eq_left (by omega),show n-1-(n-k)=k-1 by omega]
    change _ = middle W k (WindowDot.col lanes W n x)
      (WindowDot.col lanes W k (y >>> (lanes*(n-k))))
    conv_rhs =>
      rw [← WindowDot.middle_low hk,WindowDot.left_col hw hW ht _ hn.le,
        WindowDot.left_col hw hW (hn.le.trans ht) _ le_rfl]
  · rfl

def partialCharge (k n : ℕ) (a : Row) (t : ℕ) (z : SignedWeight) : ℤ :=
  let W := if a.massBound*z.positiveMass < 2^lanes ∧ a.massBound*z.negativeMass < 2^lanes
    then lanes else lanes+160
  (short k W n a.packed t z.positiveReversed:ℤ) - short k W n a.packed t z.negativeReversed +
    (a.loss*(weightMassCap z).errorWeight:ℕ)

def charge (k n : ℕ) (a : Row) (t : ℕ) (z : SignedWeight) : ℤ :=
  if 0<n ∧ n≤2^17 then partialCharge k n a t z else directedNumerator lanes n a z

theorem charge_eq {k n : ℕ} {a : Row} {t : ℕ} {z : SignedWeight}
    (h : E k t a.packed) : charge k n a t z = directedNumerator lanes n a z := by
  unfold charge
  split <;> try rfl
  rename_i hn
  unfold partialCharge directedNumerator
  by_cases hm : a.massBound*z.positiveMass < 2^lanes ∧ a.massBound*z.negativeMass < 2^lanes
  · simp only [ite_eq_left hm,short_eq le_rfl h]
    rw [← WindowDot.total_same hn.1 hn.2]
    rfl
  · simp only [ite_eq_right hm,short_eq (Nat.le_add_right lanes 160) h]
    rw [← WindowDot.total_eq (Nat.le_add_right ..) (by decide : 0<lanes+160) hn.2]
    rfl

def totals (k : ℕ) (pack : Pack) (dims : File (ℕ × ℕ)) (regs : File Stored) (r : File ℕ) :
    List Use → Bool × ℤ
  | [] => (true,0)
  | u::us =>
    let (l,n) := shapeLoad dims u.idx
    let row := reg regs u.idx
    let w := sameWindow pack u.labels l n
    let (good,z) := totals k pack dims regs r us
    let ok := decide (w.positiveMass < 2^lanes ∧ w.negativeMass < 2^lanes) &&
      (decide (row.length=n) && dotChecked lanes row.length row.row w)
    (ok && good,charge k row.length row.row (ptr r u.idx) w+z)

theorem totals_eq {k : ℕ} {r : File ℕ} {regs : File Stored} (pack : Pack) (dims : File (ℕ × ℕ))
    (h : Matches k r regs) (us : List Use) :
    totals k pack dims regs r us = sumCharges pack dims regs us := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [totals,sumCharges,ih,charge_eq (h u.idx)]


def height (pack : Pack) (dims : File (ℕ × ℕ)) : List Use → ℕ
  | [] => 0
  | u::_ =>
    let (l,n) := shapeLoad dims u.idx
    let z := sameWindow pack u.labels l n
    let d := WindowDot.leading lanes (z.positiveReversed ||| z.negativeReversed) 5 0 n
    if 5*d < n then 0 else n-d

def read (b : Block) (atom : ℕ → Stored) (pack : Pack) (us : List Use) : Bool × ℤ :=
  let r := readStream b atom
  let k := height pack r.1 us
  if k=0 then sumCharges pack r.1 r.2.2 us
  else totals k pack r.1 r.2.2 (shortRead k b atom) us

theorem read_eq (b : Block) (atom : ℕ → Stored) (pack : Pack) (us : List Use) :
    read b atom pack us = sumCharges pack (readStream b atom).1 (readStream b atom).2.2 us := by
  unfold read
  dsimp only
  split
  · rfl
  · exact totals_eq _ _ (shortRead_eq _ _ _) us

end Physical186.SourceCertificate.ShortRows
end

section
namespace Physical186.SourceCertificate.Symbols
noncomputable section

def viewRead (b : Block) (atom : ℕ → Stored) (pack : Pack) (start len : ℕ) (z : ℤ) : Bool :=
  let (ok,total) := ShortRows.read b atom pack ((b.outs.drop start).take len)
  ok && decide (total≤z)

variable {b : Block} {atom : ℕ → Stored} {pack : Pack} {a n m : ℕ} {u v z : ℤ}

theorem cutRead_iff : cutRead b atom pack a n z=true ↔
    (Pages.compute atom b.gates [] true).1=true ∧ viewRead b atom pack a n z=true := by
  unfold cutRead viewRead
  simp only [ShortRows.read_eq,Pages.readStream_eq]
  cases Pages.compute atom b.gates [] true
  simp only [Bool.and_eq_true,and_assoc]

theorem viewRead.join (h₁ : viewRead b atom pack a n u=true)
    (h₂ : viewRead b atom pack (a+n) m v=true) : viewRead b atom pack a (n+m) (u+v)=true := by
  have h := List.take_append_drop n ((b.outs.drop a).take (n+m))
  rw [List.take_take,min_eq_left (Nat.le_add_right ..),← List.take_drop,List.drop_drop] at h
  simp only [viewRead,ShortRows.read_eq,Pages.readStream_eq,Pages.sumCharges_spec,Bool.and_eq_true,decide_eq_true_eq] at *
  rw [← h,List.all_append,List.all_append,List.map_append,List.sum_append]
  exact ⟨⟨Bool.and_eq_true_iff.mpr ⟨h₁.1.1,h₂.1.1⟩,
    Bool.and_eq_true_iff.mpr ⟨h₁.1.2,h₂.1.2⟩⟩,add_le_add h₁.2 h₂.2⟩

def jetView (f : Jets.Family) (pack : Pack) (x : Piece) :=
  viewRead x.1 (f.storage x.1.atoms) pack

def palmView (p : RankData) (pack : Pack) (x : Piece) :=
  viewRead x.1 (p.packedAtoms x.1.atoms) pack

def jetGood (f : Jets.Family) (x : Piece) : Bool :=
  f.layoutCheck x.1.atoms && f.offsets x.1.atoms &&
    (Pages.compute (f.storage x.1.atoms) x.1.gates [] true).1

def palmGood (p : RankData) (x : Piece) : Bool :=
  p.atomLayoutCheck x.1.atoms && RankData.sameStarts x.1.atoms && x.1.atoms.all p.supportOK &&
    (Pages.compute (p.packedAtoms x.1.atoms) x.1.gates [] true).1

def leanView (f : Jets.Family) (pack : Pack) (x : Piece) :=
  viewRead x.1 (fun i => (Jets.leanList f x.1.atoms).getD i Stored.empty) pack

theorem leanView_eq (f : Jets.Family) (pack : Pack) (x : Piece) :
    leanView f pack x = jetView f pack x := by
  simp only [leanView,jetView,Jets.leanList_eq]
  rfl

variable {f : Jets.Family} {p : RankData} {x y : Piece}

theorem jetGood.of_check (h : JetCheck f pack y=true)
    (ha : x.1.atoms=y.1.atoms) (hg : x.1.gates=y.1.gates) : jetGood f x=true := by
  simp only [jetGood,ha,hg,JetCheck,Pages.combinedCheck,Pages.readStream_eq,Bool.and_eq_true] at h ⊢
  exact ⟨h.1,h.2.1.1⟩

theorem palmGood.of_check (h : PalmCheck p pack y=true)
    (ha : x.1.atoms=y.1.atoms) (hg : x.1.gates=y.1.gates) : palmGood p x=true := by
  simp only [palmGood,ha,hg,PalmCheck,Pages.combinedCheck,Pages.readStream_eq,Bool.and_eq_true] at h ⊢
  exact ⟨h.1,h.2.1.1⟩

theorem jetView.join (h₁ : jetView f pack x a n u=true)
    (h₂ : jetView f pack x (a+n) m v=true) : jetView f pack x a (n+m) (u+v)=true :=
  viewRead.join h₁ h₂

theorem palmView.join (h₁ : palmView p pack x a n u=true)
    (h₂ : palmView p pack x (a+n) m v=true) : palmView p pack x a (n+m) (u+v)=true :=
  viewRead.join h₁ h₂

theorem jetCut_iff : jetCut f pack x a n z=true ↔ jetGood f x=true ∧ jetView f pack x a n z=true := by
  simp only [jetCut,jetGood,jetView,Bool.and_eq_true,cutRead_iff,and_assoc]

theorem palmCut_iff : palmCut p pack x a n z=true ↔ palmGood p x=true ∧ palmView p pack x a n z=true := by
  simp only [palmCut,palmGood,palmView,Bool.and_eq_true,cutRead_iff,and_assoc]

theorem jetCut.extend (h₁ : jetCut f pack x a n u=true)
    (h₂ : jetView f pack x (a+n) m v=true) : jetCut f pack x a (n+m) (u+v)=true := by
  rw [jetCut_iff] at h₁ ⊢
  exact ⟨h₁.1,jetView.join h₁.2 h₂⟩

theorem palmCut.extend (h₁ : palmCut p pack x a n u=true)
    (h₂ : palmView p pack x (a+n) m v=true) : palmCut p pack x a (n+m) (u+v)=true := by
  rw [palmCut_iff] at h₁ ⊢
  exact ⟨h₁.1,palmView.join h₁.2 h₂⟩

theorem jetView.final (h : jetView f pack x 0 n z=true) (hg : jetGood f x=true)
    (hn : n=x.1.outs.length) (hz : z≤x.2) : JetCheck f pack x=true :=
  jetCut.final (jetCut_iff.mpr ⟨hg,h⟩) hn hz

theorem palmView.final (h : palmView p pack x 0 n z=true) (hg : palmGood p x=true)
    (hn : n=x.1.outs.length) (hz : z≤x.2) : PalmCheck p pack x=true :=
  palmCut.final (palmCut_iff.mpr ⟨hg,h⟩) hn hz

end
end Physical186.SourceCertificate.Symbols
end


section
namespace Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.Pages
noncomputable section

def captured (b : Block) (atom : ℕ → Stored) : List Stored :=
  let r := (compute atom b.gates [] true).2
  b.outs.map (fun u => reg r u.idx)

def readCaptured (pack : Pack) (dims : File (ℕ × ℕ)) :
    List Use → List Stored → Bool × ℤ
  | [], _ => (true,0)
  | _::_, [] => (false,0)
  | u::us, row::rs =>
    let (l,n) := shapeLoad dims u.idx
    let w := sameWindow pack u.labels l n
    let (good,z) := readCaptured pack dims us rs
    let ok := decide (w.positiveMass < 2^lanes ∧ w.negativeMass < 2^lanes) &&
      (decide (row.length=n) && dotChecked lanes row.length row.row w)
    (ok && good,directedNumerator lanes row.length row.row w+z)

private theorem readCaptured_eq (pack : Pack) (dims : File (ℕ × ℕ))
    (rs : File Stored) (xs : List Use) :
    readCaptured pack dims xs (xs.map fun u => reg rs u.idx) = sumCharges pack dims rs xs := by
  induction xs with
  | nil => rfl
  | cons u us ih => rw [List.map_cons,readCaptured,sumCharges,ih]

def snapshot (b : Block) (rows : List Stored) (pack : Pack) (a n : ℕ) (u : ℤ) : Bool :=
  let (ok,z) := readCaptured pack (dimensions b)
    ((b.outs.drop a).take n) ((rows.drop a).take n)
  ok && decide (z≤u)

theorem snapshot_eq {b : Block} {atom : ℕ → Stored} {rows : List Stored}
    (hr : rows = captured b atom) : snapshot b rows = viewRead b atom := by
  funext pack a n u
  simp only [snapshot,viewRead,ShortRows.read_eq,Pages.readStream_eq,hr,captured,← List.map_drop,← List.map_take,readCaptured_eq]

theorem palmSnapshot_eq {p : RankData} {x : Piece} {rows : List Stored}
    (hr : rows = captured x.1 (p.packedAtoms x.1.atoms)) :
    ∀ pack, snapshot x.1 rows pack = palmView p pack x := by
  intro pack
  rw [snapshot_eq hr]
  rfl

end
end Physical186.SourceCertificate.Symbols
end


section
namespace Physical186.SourceCertificate.Symbols
noncomputable section

def splitBlock (b : Block) : Block :=
  ⟨b.atoms,b.code,b.outs.flatMap fun u => u.labels.map (fun k => ⟨u.idx,[k]⟩)⟩

def splitPiece (x : Piece) : Piece := (splitBlock x.1,x.2)

theorem splitPiece_eq (x : Piece) :
    splitPiece x = (⟨x.1.atoms,x.1.code,
      x.1.outs.flatMap fun u => u.labels.map (fun k => ⟨u.idx,[k]⟩)⟩,x.2) := rfl

theorem split_entries (b : Block) : (splitBlock b).entries = b.entries := by
  simp only [Block.entries,splitBlock,Block.slot,Block.record,Block.gates,List.flatMap_assoc]
  apply congrArg (fun f => b.outs.flatMap f)
  funext u
  simp [List.flatMap_map]
  generalize u.labels = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_cons,ih,List.singleton_append]

theorem split_fits {b : Block} {stop : ℕ} (h : b.fits stop=true) :
    (splitBlock b).fits stop=true := by
  simp only [Block.fits,Bool.and_eq_true,List.all_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  intro u hu
  obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hu
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv'
  exact h.2 v hv

theorem Schedule.split {stop : ℕ} {chs : List ℕ} {t : ℕ → Poly} {xs : List Piece}
    (h : Schedule stop chs t xs) : Schedule stop chs t (xs.map splitPiece) := by
  have he (ys : List Piece) :
      (blockList (ys.map splitPiece)).flatMap Block.entries =
        (blockList ys).flatMap Block.entries := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [blockList,List.map_cons,List.flatMap_cons] at ih ⊢
      rw [ih]
      exact congrArg (· ++ _) (split_entries y.1)
  simp only [Schedule,Pages.agree_eq,validRow,Bool.and_eq_true,List.all_eq_true] at h ⊢
  rw [he]
  refine ⟨?_,h.2⟩
  intro b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact split_fits (h.1 y.1 (List.mem_map_of_mem hy))

theorem split_total (xs : List Piece) : totalBound (xs.map splitPiece) = totalBound xs := by
  simp only [totalBound,List.map_map]
  rfl

end
end Physical186.SourceCertificate.Symbols
end


section
open PrimeGap186
namespace Physical186.SourceCertificate
open PackedNat

def batchSigns (n : ℕ) (x y : ℕ × ℕ) :=
  let (pA,mA) := clipPair 200 n x.1
  let (pB,mB) := clipPair 200 n x.2
  let (pC,mC) := clipPair 200 n y.1
  let (pD,mD) := clipPair 200 n y.2
  let p := Batch.fast 200 16 n pB pD
  let q := Batch.fast 200 16 n mA mC
  let u := Batch.fast 200 16 n pA mD
  let v := Batch.fast 200 16 n mB pC
  (p + clipDiff 199 n q p,u+v)

private theorem clipSignSmall {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i<n, goodEnd (f i)) :
    let a := clipPair 200 n (pack (2^200) n f)
    (∀ i<n, get 200 a.1 i < 2^97) ∧ (∀ i<n, get 200 a.2 i < 2^97) := by
  have ht (i : ℕ) (hi : i<n) : f i < 2^200 := (hf i hi).1.trans_le (by decide)
  have hu (i : ℕ) (hi : i<n) : goodEnd (get 200 (pack (2^200) n f) i) := by
    rw [get_pack hi _ ht]
    exact hf i hi
  dsimp only
  rw [clipPair_pack (by decide) (pack_lt _ ht) (by decide)
    (fun i hi => (hu i hi).1.trans_le (by decide))]
  constructor
  · intro i hi
    dsimp only
    rw [get_pack hi _ (fun j hj => (hu j hj).2.1.trans_le (by decide))]
    exact (hu i hi).2.1
  · intro i hi
    dsimp only
    rw [get_pack hi _ (fun j hj => (hu j hj).2.2.trans_le (by decide))]
    exact (hu i hi).2.2

theorem batchSigns_eq {n : ℕ} {f g : ℕ → ℕ × ℕ} (hf : goodEnds n f) (hg : goodEnds n g) :
    batchSigns n (endVec 200 n f) (endVec 200 n g) =
    shortSigns n (endVec 200 n f) (endVec 200 n g) := by
  have ha := clipSignSmall (f:=fun i => (f i).1) (fun i hi => (hf i hi).1)
  have hb := clipSignSmall (f:=fun i => (f i).2) (fun i hi => (hf i hi).2)
  have hc := clipSignSmall (f:=fun i => (g i).1) (fun i hi => (hg i hi).1)
  have hd := clipSignSmall (f:=fun i => (g i).2) (fun i hi => (hg i hi).2)
  have h {x y : ℕ} (hx : ∀ i<n, get 200 x i < 2^97) (hy : ∀ i<n, get 200 y i < 2^97) :
      Batch.fast 200 16 n x y = fastHadamard 200 n 97 x y :=
    Batch.fast_mixed (by decide) (by decide) le_rfl (by decide) hx hy
  dsimp only [batchSigns,shortSigns,endVec]
  rw [h hb.1 hd.1,h ha.2 hc.2,h ha.1 hd.2,h hb.2 hc.1]

def batchRawFaceWeight (first len cap stride : ℕ) (s : Fin 3) (u v : Basis) : SignedWeight :=
  let atU := memoBasis (fun i => compactEnd s i first len)
  let z := batchSigns len (atU u) (atU v)
  pairWeight cap stride (widen 200 lanes (len.log2+1) len z.1,widen 200 lanes (len.log2+1) len z.2)

theorem batchRawFaceWeight_eq (s : Fin 3) (u v : Basis) {first len cap stride : ℕ}
    (h : first+len ≤ N) :
    batchRawFaceWeight first len cap stride s u v = rawFaceWeight first len cap stride s u v := by
  simp only [batchRawFaceWeight,rawFaceWeight,memoBasis_eq]
  rw [compactEnd_eq s u h,compactEnd_eq s v h,
    batchSigns_eq (endAt_good (compactFits s u h)) (endAt_good (compactFits s v h))]

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
namespace Physical186.SourceCertificate
open PackedNat

def fullSigns (s : Fin 3) (u v : Basis) : ℕ × ℕ :=
  batchSigns N (compactEnd s u 0 N) (compactEnd s v 0 N)

def windowRawFace (f : Fin 3 → Basis → Basis → ℕ × ℕ)
    (first len cap stride : ℕ) (s : Fin 3) (u v : Basis) : SignedWeight :=
  let z := f s u v
  let start := N-(first+len)
  let col := fun x => widen 200 lanes (len.log2+1) len (extract 200 start len x)
  pairWeight cap stride (col z.1,col z.2)

private def faceDigit (s : Fin 3) (u v : Basis) (first len i : ℕ) : ℕ × ℕ :=
  signDigits (endAt (compactFace s u) first len i) (endAt (compactFace s v) first len i)

private theorem faceDigit_eq (s : Fin 3) (u v : Basis)
    {first len : ℕ} (h : first+len≤N) :
    batchSigns len (compactEnd s u first len) (compactEnd s v first len) =
      endVec 200 len (faceDigit s u v first len) := by
  have ha := endAt_good (compactFits s u h)
  have hb := endAt_good (compactFits s v h)
  rw [compactEnd_eq s u h,compactEnd_eq s v h,batchSigns_eq ha hb,
    shortSigns_eq,endSigns_eq le_rfl ha hb]
  rfl

private theorem faceDigit_shift (s : Fin 3) (u v : Basis)
    {first len i : ℕ} (h : first+len≤N) (hi : i<len) :
    faceDigit s u v 0 N (N-(first+len)+i) = faceDigit s u v first len i := by
  have hshift : 0+(N-1-(N-(first+len)+i)) = first+(len-1-i) := by omega
  simp only [faceDigit,endAt,hshift]

private theorem narrowColumn {first len : ℕ} (h : first+len ≤ N)
    (x y : ℕ → ℕ) (hx : ∀ i<N, x i < 2^200)
    (hy : ∀ i<len, x (N-(first+len)+i) = y i) :
    extract 200 (N-(first+len)) len (pack (2^200) N x) = pack (2^200) len y := by
  rw [extract,lowField_pack]
  conv_lhs => rw [pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [get_shiftRight,get_pack (by omega) _ hx,hy i hi']

theorem fullSigns_window (s : Fin 3) (u v : Basis)
    {first len : ℕ} (h : first+len≤N) :
    (extract 200 (N-(first+len)) len (fullSigns s u v).1,
     extract 200 (N-(first+len)) len (fullSigns s u v).2) =
      batchSigns len (compactEnd s u first len) (compactEnd s v first len) := by
  have hN : 0+N≤N := by omega
  have hx (i : ℕ) (hi : i<N) :
      (faceDigit s u v 0 N i).1 < 2^200 ∧ (faceDigit s u v 0 N i).2 < 2^200 :=
    signDigits_bound (endAt_good (compactFits s u hN) i hi) (endAt_good (compactFits s v hN) i hi)
  rw [fullSigns,faceDigit_eq s u v hN,faceDigit_eq s u v h]
  apply Prod.ext <;> dsimp only [endVec]
  · exact narrowColumn h (fun i => (faceDigit s u v 0 N i).1)
      (fun i => (faceDigit s u v first len i).1) (fun i hi => (hx i hi).1)
      (fun i hi => congrArg Prod.fst (faceDigit_shift s u v h hi))
  · exact narrowColumn h (fun i => (faceDigit s u v 0 N i).2)
      (fun i => (faceDigit s u v first len i).2) (fun i hi => (hx i hi).2)
      (fun i hi => congrArg Prod.snd (faceDigit_shift s u v h hi))

theorem windowRawFace_eq {f : Fin 3 → Basis → Basis → ℕ × ℕ}
    {first len cap stride : ℕ} {s : Fin 3} {u v : Basis}
    (hf : ∀ s u v, f s u v=fullSigns s u v) (h : first+len≤N) :
    windowRawFace f first len cap stride s u v =
      batchRawFaceWeight first len cap stride s u v := by
  simp only [windowRawFace,batchRawFaceWeight,memoBasis_eq,hf,← fullSigns_window s u v h]

end Physical186.SourceCertificate
end



section
open Finset PrimeGap186
namespace Physical186.SourceCertificate.Single
open PackedNat

def top (z i : ℕ) : Prop := PackedNat.flag 479 (get lanes z i)=1

instance (z i : ℕ) : Decidable (top z i) := by unfold top; infer_instance

def side (n z a : ℕ) := lowField lanes n (a &&& selectMask lanes n lanes z 479)
def other (n z a : ℕ) := lowField lanes n a - side n z a
def merge (n z x y : ℕ) := side n z x + other n z y

theorem side_eq (n z a : ℕ) :
    side n z a = pack (2^lanes) n (fun i => if top z i then get lanes a i else 0) := by
  rw [side,lowField_pack,pack,pack]
  apply sum_congr rfl
  intro i hi
  rw [select_value (by decide : lanes ≤ lanes) (by decide : 479 < lanes)
    (mem_range.mp hi) (get_lt ..)]
  unfold top
  rcases Nat.mod_two_eq_zero_or_one (get lanes z i / 2^479) with h|h <;> simp [PackedNat.flag,h]

theorem other_eq (n z a : ℕ) :
    other n z a = pack (2^lanes) n (fun i => if top z i then 0 else get lanes a i) := by
  rw [other,lowField_pack,side_eq]
  apply Nat.sub_eq_of_eq_add
  simp only [pack,← sum_add_distrib,← add_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem merge_eq (n z x y : ℕ) :
    merge n z x y = pack (2^lanes) n (fun i => if top z i then get lanes x i else get lanes y i) := by
  rw [merge,side_eq,other_eq]
  simp only [pack,← sum_add_distrib,← add_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem lower {n z i : ℕ} (a : ℕ) (hi : i<n) :
    get lanes (side n z a) i = if top z i then get lanes a i else 0 := by
  rw [side_eq,get_pack hi]
  intro j _
  split
  · exact get_lt ..
  · exact Nat.two_pow_pos _

theorem upper {n z i : ℕ} (a : ℕ) (hi : i<n) :
    get lanes (other n z a) i = if top z i then 0 else get lanes a i := by
  rw [other_eq,get_pack hi]
  intro j _
  split
  · exact Nat.two_pow_pos _
  · exact get_lt ..

theorem getMerge {n z i : ℕ} (x y : ℕ) (hi : i<n) :
    get lanes (merge n z x y) i = if top z i then get lanes x i else get lanes y i := by
  rw [merge_eq,get_pack hi]
  intro j _
  split <;> exact get_lt ..


def dual (n p q x y : ℕ) := (Batch.fast lanes 16 n p x, Batch.fast lanes 16 n q y)

def one (n p q x y : ℕ) :=
  let z := highMask lanes 479 n+p-q
  let u := p+q
  if side n z u = p ∧ other n z u = q then
    let r := Batch.fast lanes 16 n u (merge n z x y)
    (side n z r,other n z r)
  else dual n p q x y

theorem masked (n z u x y : ℕ)
    (hp : ∀ i<n, get lanes (side n z u) i < 2^208)
    (hq : ∀ i<n, get lanes (other n z u) i < 2^208)
    (hx : ∀ i<n, get lanes x i < 2^251)
    (hy : ∀ i<n, get lanes y i < 2^251) :
    let r := Batch.fast lanes 16 n u (merge n z x y)
    (side n z r,other n z r) = dual n (side n z u) (other n z u) x y := by
  have hu (i : ℕ) (hi : i<n) : get lanes u i < 2^208 := by
    have ha := hp _ hi
    have hb := hq _ hi
    rw [lower _ hi] at ha
    rw [upper _ hi] at hb
    split_ifs at * <;> assumption
  have hm (i : ℕ) (hi : i<n) : get lanes (merge n z x y) i < 2^251 := by
    rw [getMerge _ _ hi]
    split
    · exact hx _ hi
    · exact hy _ hi
  have room {a b : ℕ} (ha : a<2^208) (hb : b<2^251) : a*b < 2^lanes :=
    (Nat.mul_lt_mul_of_lt_of_lt ha hb).trans_le (by decide +kernel)
  have expand {a b : ℕ} (ha : ∀ i<n, get lanes a i<2^208) (hb : ∀ i<n, get lanes b i<2^251) :
      Batch.fast lanes 16 n a b = pack (2^lanes) n (fun i => get lanes a i*get lanes b i) :=
    Batch.fast_eq (by decide) (by decide) (fun i hi j hj => room (ha i hi) (hb j hj))
  have hr (i : ℕ) (hi : i<n) :
      get lanes (Batch.fast lanes 16 n u (merge n z x y)) i =
          get lanes u i * (if top z i then get lanes x i else get lanes y i) := by
    rw [expand hu hm,get_pack hi _ (fun j hj => room (hu _ hj) (hm _ hj)),getMerge _ _ hi]
  dsimp only
  rw [dual,expand hp hx,expand hq hy,side_eq,other_eq]
  apply Prod.ext <;> dsimp only
  · rw [pack,pack]
    apply sum_congr rfl
    intro i hi
    rw [hr i (mem_range.mp hi),lower u (mem_range.mp hi)]
    split <;> simp
  · rw [pack,pack]
    apply sum_congr rfl
    intro i hi
    rw [hr i (mem_range.mp hi),upper u (mem_range.mp hi)]
    split <;> simp

theorem one_eq {n p q x y : ℕ}
    (hp : ∀ i<n, get lanes p i < 2^208)
    (hq : ∀ i<n, get lanes q i < 2^208)
    (hx : ∀ i<n, get lanes x i < 2^251)
    (hy : ∀ i<n, get lanes y i < 2^251) :
    one n p q x y = dual n p q x y := by
  unfold one
  dsimp only
  split
  · rename_i h
    have h' := masked n (highMask lanes 479 n+p-q) (p+q) x y
      (by rwa [h.1]) (by rwa [h.2]) hx hy
    rwa [h.1,h.2] at h'
  · rfl

end Physical186.SourceCertificate.Single

open Finset PrimeGap186
namespace Physical186.SourceCertificate.Single
open PackedNat

/-- Locate the leading inactive fields in five comparisons at most. -/
def detect (z : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k+1, a, b =>
    let d := (a+b+1)/2
    if lowField lanes d z = 0 then detect z k d b else detect z k a (d-1)

def dropFields (d x : ℕ) := x >>> (lanes*d)
def padFields (d x : ℕ) := x <<< (lanes*d)

theorem drop_get (d x i : ℕ) : get lanes (dropFields d x) i = get lanes x (d+i) :=
  get_shiftRight .. 

theorem trimmedFast {n d x y : ℕ} (hd : d≤n) (hs : lowField lanes d y = 0)
    (hx : ∀ i<n, get lanes x i < 2^208) (hy : ∀ i<n, get lanes y i < 2^251) :
    padFields d (Batch.fast lanes 16 (n-d) (dropFields d x) (dropFields d y)) =
      Batch.fast lanes 16 n x y := by
  have small (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) :
      get lanes x i * get lanes y j < 2^lanes :=
    (Nat.mul_lt_mul_of_lt_of_lt (hx i hi) (hy j hj)).trans_le (by decide +kernel)
  have reduced (i : ℕ) (hi : i<n-d) (j : ℕ) (hj : j<n-d) :
      get lanes (dropFields d x) i * get lanes (dropFields d y) j < 2^lanes := by
    rw [drop_get,drop_get]
    exact small _ (by omega) _ (by omega)
  have zero : pack (2^lanes) d (fun i => get lanes x i * get lanes y i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h : get lanes y i = 0 := by
      rw [← get_lowField lanes y (mem_range.mp hi),hs,get_eq_div_mod,Nat.zero_div,Nat.zero_mod]
    simp only [h,mul_zero,zero_mul]
  rw [Batch.fast_eq (by decide) (by decide) reduced,Batch.fast_eq (by decide) (by decide) small]
  conv => rhs; arg 2; rw [← Nat.add_sub_of_le hd]
  rw [pack_append,zero,zero_add,padFields,Nat.shiftLeft_eq,pow_mul,mul_comm]
  simp only [drop_get]

def short (n p q x y : ℕ) :=
  let d := detect (x ||| y) 5 0 n
  if d≤n ∧ lowField lanes d x = 0 ∧ lowField lanes d y = 0 then
    let t := one (n-d) (dropFields d p) (dropFields d q) (dropFields d x) (dropFields d y)
    (padFields d t.1,padFields d t.2)
  else one n p q x y

theorem short_eq {n p q x y : ℕ}
    (hp : ∀ i<n, get lanes p i < 2^208)
    (hq : ∀ i<n, get lanes q i < 2^208)
    (hx : ∀ i<n, get lanes x i < 2^251)
    (hy : ∀ i<n, get lanes y i < 2^251) :
    short n p q x y = dual n p q x y := by
  unfold short
  dsimp only
  split
  · rename_i h
    have trim {t w : ℕ} (ht : ∀ i<n, get lanes t i < 2^w) {d : ℕ} :
        ∀ i<n-d, get lanes (dropFields d t) i < 2^w := by
      intro i hi
      rw [drop_get]
      exact ht _ (by omega)
    rw [one_eq (trim hp) (trim hq) (trim hx) (trim hy),dual,dual]
    exact Prod.ext (trimmedFast h.1 h.2.1 hp hx) (trimmedFast h.1 h.2.2 hq hy)
  · exact one_eq hp hq hx hy

end Physical186.SourceCertificate.Single


end

section
open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open PackedNat
noncomputable section

def batchPalmWeight (n factor : ℕ) (z : SignedWeight) : SignedWeight :=
  let (pos,neg) := Single.short n z.positiveReversed z.negativeReversed factor factor
  ⟨pos,neg,digitSum lanes pos,digitSum lanes neg,z.errorWeight*(10^10*N*RankData.rawScale)⟩

def batchPalmTerm (p : RankData) (b : Fin 6) (k first n : ℕ) (s : Fin 3) (u : Pair) :=
  let f := p.outerFactor (3-k) (rankMaskFirst b 40) (rankMaskEnd b) first n
  let z := batchRawFaceWeight first n (stride u*2^194) (stride u) s u.1 u.2
  roundedWeight lanes n 136 (batchPalmWeight n f z)

def batchPalm (p : RankData) (b : Fin 6) : OnePack := fun y first n =>
  if first+n≤N then
    combineCases b (fun s => combineWeight (batchPalmTerm p b (y % 4) first n s) (pairs (y/4)))
  else erasedPalm p b y first n

theorem batchPalmTerm_eq {b : Fin 6} {q : ℕ} {p : RankData} (h : PalmSetup p b q)
    (hl : rankMaskFirst b 40 ≤ rankMaskEnd b) {first n : ℕ} (hn : first+n≤N)
    (k : ℕ) (s : Fin 3) (u : Pair) :
    batchPalmTerm p b k first n s u =
      p.outerWeight k (rankMaskFirst b 40) (rankMaskEnd b) first n
        (stride u*2^194) (stride u) s u.1 u.2 := by
  have hf (i : ℕ) (hi : i<n) :
      get lanes (p.outerFactor (3-k) (rankMaskFirst b 40) (rankMaskEnd b) first n) i < 2^251 := by
    rw [p.outerFactor_get h.hr h.ho _ hl h.hn hn hi]
    exact (Nat.mul_le_mul (priceNum_le _)
      (erasedPacked_bound h.hr h.ho _ hl h.hn (by omega))).trans_lt (by decide +kernel)
  have ht := (stride_le u).trans (by decide : 2≤2^10)
  have hd := rawFaceWeight_room (cap:=stride u*2^194) s u.1 u.2 hn ht
  simp only [batchPalmTerm,batchRawFaceWeight_eq s u.1 u.2 hn,batchPalmWeight,RankData.outerWeight,RankData.outerPair,multiplyWeight,
    Single.short_eq (fun i hi => (hd i hi).1) (fun i hi => (hd i hi).2) hf hf,Single.dual,
    Batch.fast_mixed (by decide : 0<lanes) (by decide : 0<16) (by decide : 208≤251)
      (by decide : 208+251≤lanes) (fun i hi => (hd i hi).1) hf,
    Batch.fast_mixed (by decide : 0<lanes) (by decide : 0<16) (by decide : 208≤251)
      (by decide : 208+251≤lanes) (fun i hi => (hd i hi).2) hf]

theorem batchPalm_eq {b : Fin 6} {q : ℕ} {p : RankData} (h : PalmSetup p b q)
    (hl : rankMaskFirst b 40 ≤ rankMaskEnd b) :
    batchPalm p b = erasedPalm p b := by
  funext y first n
  unfold batchPalm
  split
  · next hn =>
    have he (s : Fin 3) : batchPalmTerm p b (y % 4) first n s =
        fun u => p.outerWeight (y % 4) (rankMaskFirst b 40) (rankMaskEnd b) first n
          (stride u*2^194) (stride u) s u.1 u.2 := by
      funext u
      exact batchPalmTerm_eq h hl hn _ _ _
    simp only [he,erasedPalm]
    rfl
  · rfl
end
end Physical186.SourceCertificate.Symbols
end


section
open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets PackedNat
noncomputable section

def batchDualProduct (n x y : ℕ) (z : SignedWeight) : SignedWeight :=
  let (p,q) := Single.short n z.positiveReversed z.negativeReversed x y
  ⟨p,q,digitSum lanes p,digitSum lanes q,z.errorWeight*2^250⟩

theorem batchDualProduct_eq {n x y : ℕ} {z : SignedWeight}
    (hp : ∀ i<n, get lanes z.positiveReversed i < 2^208)
    (hq : ∀ i<n, get lanes z.negativeReversed i < 2^208)
    (hx : ∀ i<n, get lanes x i < 2^250)
    (hy : ∀ i<n, get lanes y i < 2^250) :
    batchDualProduct n x y z = dualProduct n x y z := by
  rw [batchDualProduct,Single.short_eq hp hq (fun i hi => (hx i hi).trans (by decide : 2^250<2^251))
    (fun i hi => (hy i hi).trans (by decide : 2^250<2^251)),Single.dual,Batch.fast_mixed (by decide) (by decide) (by decide : 208≤251)
    (by decide) hp (fun i hi => (hx i hi).trans (by decide : 2^250<2^251)),
    Batch.fast_mixed (by decide) (by decide) (by decide : 208≤251)
    (by decide) hq (fun i hi => (hy i hi).trans (by decide : 2^250<2^251))]
  rfl

def batchDualFace (z first len : ℕ) (w : SignedWeight) :=
  roundedWeight lanes len 120 (batchDualProduct len
    (dirFactor z first len true) (dirFactor z first len false) w)

theorem batchDualFace_eq {z first len : ℕ} {w : SignedWeight}
    (hp : ∀ i<len, get lanes w.positiveReversed i < 2^208)
    (hn : ∀ i<len, get lanes w.negativeReversed i < 2^208)
    (hz : ∀ i<N, get Wide z i < 2^521) (hN : first+len≤N) :
    batchDualFace z first len w = dualFace z first len w := by
  unfold batchDualFace dualFace
  rw [batchDualProduct_eq hp hn (fun _ hi => dirFactor_lt hz hN hi true)
    (fun _ hi => dirFactor_lt hz hN hi false)]

def batchJetPair (f : Family) (x k first len : ℕ) (s : Fin 3) (u : Pair) :=
  if first+len≤N then
    let z := memoMark (fun i => priceCorr (pairCorr x (f.raw i))) (f.channels-k)
    batchDualFace z first len (rawFaceWeight first len (stride u*2^194) (stride u) s u.1 u.2)
  else jetPair f x k first len s u

theorem batchJetPair_eq {f : Family} {x : ℕ} {W : ℕ → ℝ} (hf : f.Bounded) (hx : RadialTable W x)
    (k first len : ℕ) (s : Fin 3) (u : Pair) : batchJetPair f x k first len s u = jetPair f x k first len s u := by
  unfold batchJetPair
  split
  · rename_i h
    have hs := (stride_le u).trans (by decide : 2≤2^10)
    have hr := rawFaceWeight_room (cap:=stride u*2^194) s u.1 u.2 h hs
    have hy : ∀ i<N, get lanes (f.raw (f.channels-k)) i ≤ 2^225 := (hf _ (Nat.sub_le ..)).1
    unfold jetPair
    rw [memoMark_eq]
    exact batchDualFace_eq (fun i hi => (hr i hi).1) (fun i hi => (hr i hi).2)
      (fun _ hi => priced_lt hx.cap hy hi) h
  · rfl

def batchErasedJets (f : Family) (b : Fin 6) (x : ℕ) : OnePack := fun y first len =>
  combineCases b fun s => combineWeight (batchJetPair f x (y % 4) first len s) (pairs (y/4))

theorem batchErasedJets_eq {f : Family} {x : ℕ} {W : ℕ → ℝ} (hf : f.Bounded) (hx : RadialTable W x)
    (b : Fin 6) : batchErasedJets f b x = erasedJets f b x := by
  funext y first len
  unfold batchErasedJets erasedJets
  apply congrArg (combineCases b)
  funext s
  unfold jetPiece
  apply congrArg (fun g => combineWeight g (pairs (y/4)))
  funext u
  exact batchJetPair_eq hf hx (y % 4) first len s u

end
end Physical186.SourceCertificate.Symbols
end


section
open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets PackedNat
noncomputable section

def batchFaceJetPair (f : Family) (x k first len : ℕ) (s : Fin 3) (u : Pair) :=
  if first+len≤N then
    let z := memoMark (fun i => priceCorr (pairCorr x (f.raw i))) (f.channels-k)
    batchDualFace z first len (batchRawFaceWeight first len (stride u*2^194) (stride u) s u.1 u.2)
  else jetPair f x k first len s u

theorem batchFaceJetPair_eq {f : Family} {x : ℕ} {W : ℕ → ℝ} (hf : f.Bounded) (hx : RadialTable W x)
    (k first len : ℕ) (s : Fin 3) (u : Pair) : batchFaceJetPair f x k first len s u = jetPair f x k first len s u := by
  unfold batchFaceJetPair
  split
  · rename_i h
    have hs := (stride_le u).trans (by decide : 2≤2^10)
    have hr := rawFaceWeight_room (cap:=stride u*2^194) s u.1 u.2 h hs
    have hy : ∀ i<N, get lanes (f.raw (f.channels-k)) i ≤ 2^225 := (hf _ (Nat.sub_le ..)).1
    rw [batchRawFaceWeight_eq s u.1 u.2 h]
    unfold jetPair
    rw [memoMark_eq]
    exact batchDualFace_eq (fun i hi => (hr i hi).1) (fun i hi => (hr i hi).2)
      (fun _ hi => priced_lt hx.cap hy hi) h
  · rfl

def batchFacesErasedJets (f : Family) (b : Fin 6) (x : ℕ) : OnePack := fun y first len =>
  combineCases b fun s => combineWeight (batchFaceJetPair f x (y % 4) first len s) (pairs (y/4))

theorem batchFacesErasedJets_eq {f : Family} {x : ℕ} {W : ℕ → ℝ} (hf : f.Bounded) (hx : RadialTable W x)
    (b : Fin 6) : batchFacesErasedJets f b x = erasedJets f b x := by
  funext y first len
  unfold batchFacesErasedJets erasedJets
  apply congrArg (combineCases b)
  funext s
  unfold jetPiece
  apply congrArg (fun g => combineWeight g (pairs (y/4)))
  funext u
  exact batchFaceJetPair_eq hf hx (y % 4) first len s u


end
end Physical186.SourceCertificate.Symbols
end

section
open PrimeGap186
namespace Physical186.SourceCertificate.Symbols

variable {f : Jets.Family} {p : RankData} {pack : Pack} {x : Piece}
variable {a b n m len : ℕ} {u v z : ℤ}

theorem jetView.joinChecked (h₁ : jetView f pack x a n u = true)
    (h₂ : jetView f pack x b m v = true)
    (ha : a+n=b) (hn : n+m=len) (hz : u+v=z) : jetView f pack x a len z = true := by
  subst b
  subst len
  subst z
  exact jetView.join h₁ h₂

theorem palmView.joinChecked (h₁ : palmView p pack x a n u = true)
    (h₂ : palmView p pack x b m v = true)
    (ha : a+n=b) (hn : n+m=len) (hz : u+v=z) : palmView p pack x a len z = true := by
  subst b
  subst len
  subst z
  exact palmView.join h₁ h₂

theorem jetCut.extendChecked (h₁ : jetCut f pack x a n u = true)
    (h₂ : jetView f pack x b m v = true)
    (ha : a+n=b) (hn : n+m=len) (hz : u+v=z) : jetCut f pack x a len z = true := by
  subst b
  subst len
  subst z
  exact jetCut.extend h₁ h₂

theorem palmCut.extendChecked (h₁ : palmCut p pack x a n u = true)
    (h₂ : palmView p pack x b m v = true)
    (ha : a+n=b) (hn : n+m=len) (hz : u+v=z) : palmCut p pack x a len z = true := by
  subst b
  subst len
  subst z
  exact palmCut.extend h₁ h₂

end Physical186.SourceCertificate.Symbols

end

section
open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets PackedNat
noncomputable section

abbrev FaceTable := Fin 3 → Basis → Basis → ℕ × ℕ

def cachedSignsPair (t : FaceTable) (f : Family) (x k first len : ℕ) (s : Fin 3) (u : Pair) :=
  if first+len≤N then
    let z := memoMark (fun i => priceCorr (pairCorr x (f.raw i))) (f.channels-k)
    batchDualFace z first len (windowRawFace t first len (stride u*2^194) (stride u) s u.1 u.2)
  else jetPair f x k first len s u

theorem cachedSignsPair_eq {t : FaceTable} (ht : ∀ s u v, t s u v = fullSigns s u v)
    (f : Family) (x k first len : ℕ) (s : Fin 3) (u : Pair) :
    cachedSignsPair t f x k first len s u = batchFaceJetPair f x k first len s u := by
  unfold cachedSignsPair batchFaceJetPair
  split
  · rename_i h
    rw [windowRawFace_eq ht h]
  · rfl

def cachedSignsErasedJets (t : FaceTable) (f : Family) (b : Fin 6) (x : ℕ) : OnePack := fun y first len =>
  combineCases b fun s => combineWeight (cachedSignsPair t f x (y % 4) first len s) (pairs (y/4))

theorem cachedSignsErasedJets_eq {t : FaceTable} (ht : ∀ s u v, t s u v = fullSigns s u v)
    (f : Family) (b : Fin 6) (x : ℕ) :
    cachedSignsErasedJets t f b x = batchFacesErasedJets f b x := by
  funext y first len
  unfold cachedSignsErasedJets batchFacesErasedJets
  apply congrArg (combineCases b)
  funext s
  apply congrArg (fun g => combineWeight g (pairs (y/4)))
  funext u
  exact cachedSignsPair_eq ht f x (y % 4) first len s u

end
end Physical186.SourceCertificate.Symbols
end

section
open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open PackedNat
noncomputable section

def palmCorr (p : RankData) (b : Fin 6) (k : ℕ) : ℕ :=
  pricedFields lanes (p.erasedPacked k (rankMaskFirst b 40) (rankMaskEnd b))

def cachedPalmTerm (t : Fin 3 → Basis → Basis → ℕ × ℕ) (corr : ℕ → ℕ)
    (k first n : ℕ) (s : Fin 3) (u : Pair) :=
  let v := corr (3-k)
  let f := revResize lanes lanes (n.log2+1) n (v >>> (lanes*first))
  let z := windowRawFace t first n (stride u*2^194) (stride u) s u.1 u.2
  roundedWeight lanes n 136 (batchPalmWeight n f z)

def cachedPalm (p : RankData) (b : Fin 6) (t : Fin 3 → Basis → Basis → ℕ × ℕ)
    (corr : ℕ → ℕ) : OnePack := fun y first n =>
  if first+n≤N then
    combineCases b (fun s => combineWeight (cachedPalmTerm t corr (y % 4) first n s) (pairs (y / 4)))
  else erasedPalm p b y first n

theorem cachedPalm_eq {p : RankData} {b : Fin 6} {t : Fin 3 → Basis → Basis → ℕ × ℕ}
    {corr : ℕ → ℕ} (ht : ∀ s u v, t s u v = fullSigns s u v)
    (hc : ∀ k, k≤3 → corr k = palmCorr p b k) : cachedPalm p b t corr = batchPalm p b := by
  funext y first n
  unfold cachedPalm batchPalm
  split
  · rename_i hn
    apply congrArg (combineCases b)
    funext s
    apply congrArg (fun g => combineWeight g (pairs (y / 4)))
    funext u
    simp only [cachedPalmTerm,hc _ (Nat.sub_le 3 _),windowRawFace_eq ht hn,
      batchPalmTerm,RankData.outerFactor,memoMark_eq,palmCorr]
  · rfl

def fourCorr (x y z t : ℕ) (k : ℕ) :=
  if k=0 then x else if k=1 then y else if k=2 then z else t

theorem fourCorr_eq (f : ℕ → ℕ) (k : ℕ) (hk : k≤3) :
    fourCorr (f 0) (f 1) (f 2) (f 3) k = f k := by
  interval_cases k <;> rfl

end
end Physical186.SourceCertificate.Symbols
end

section
open PrimeGap186 Finset
namespace Physical186.PackedNat

def signMask (w stride : ℕ) : ℕ → ℕ
  | 0 => (1 <<< w)-1
  | k+1 =>
    let z := signMask w stride k
    z + (z <<< (stride*2^k))

theorem signMask_eq (w : ℕ) {W : ℕ} (hw : 0<W) (k : ℕ) :
    signMask w W k = DickmanNat.rep W (2^k) * ((1 <<< w)-1) := by
  rw [DickmanNat.rep_eq_pack hw]
  induction k with
  | zero =>
    rw [signMask,pow_zero,DickmanNat.pack.eq_def]
    simp [DickmanNat.pack]
  | succ k ih =>
    rw [signMask,ih,pow_succ,Nat.mul_two,DickmanNat.pack_add]

def signRepeat (w n : ℕ) :=
  lowField w n (signMask 1 w (n.log2+1))

theorem signRepeat_eq {w : ℕ} (hw : 0<w) (n : ℕ) :
    signRepeat w n = DickmanNat.rep w n := by
  have hone : (1 <<< 1)-1 = 1 := by decide
  have ht : n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
  have hd : 1 < 2^w := Nat.one_lt_pow (by omega : w ≠ 0) (by decide)
  have hp (m : ℕ) : DickmanNat.rep w m = pack (2^w) m (fun _ => 1) := by
    simpa only [Nat.mul_one,DickmanNat.pack_eq_packedNat]
      using DickmanNat.rep_eq_pack hw m 1
  rw [signRepeat,signMask_eq 1 hw,hone,mul_one,hp,hp,lowField_pack]
  conv_lhs => rw [pack]
  conv_rhs => rw [pack]
  exact sum_congr rfl (fun _ hi => by
    rw [get_pack ((mem_range.mp hi).trans_le ht) _ (fun _ _ => hd)])

def signHigh (w p n : ℕ) :=
  signRepeat w n * (((1 : ℕ) <<< w)-((1 : ℕ) <<< p))

theorem signHigh_eq {w : ℕ} (hw : 0<w) (p n : ℕ) :
    signHigh w p n = highMask w p n := by
  rw [signHigh,signRepeat_eq hw]
  rfl

def signClipDiff (b n x y : ℕ) :=
  let mask := signHigh (b+1) b n
  let z := mask + x - y
  let u := lowField (b+1) n (floorPacked b z mask)
  lowField (b+1) n (z &&& (u * ((1 <<< b)-1)))

theorem signClipDiff_eq (b n x y : ℕ) :
    signClipDiff b n x y = clipDiff b n x y := by
  simp only [signClipDiff,clipDiff,signHigh_eq (Nat.zero_lt_succ b)]

end Physical186.PackedNat

namespace Physical186.SourceCertificate
open PackedNat

def signEnd (s : Fin 3) (u : Basis) (first len : ℕ) : ℕ × ℕ :=
  let center := widen 192 200 (len.log2+1) len (FaceMatrix.revCenter s u first len)
  let below := revRadius first len (FaceMatrix.lowerRad s u)
  let above := revRadius first len (FaceMatrix.upperRad s u)
  let m := signRepeat 200 len
  let c := center + m*faceBias
  (c-below,c+m+above)

theorem signEnd_eq (s : Fin 3) (u : Basis) (first len : ℕ) :
    signEnd s u first len = compactEnd s u first len := by
  simp only [signEnd,signRepeat_eq (by decide : 0<200)]
  rfl

def signClip (n x : ℕ) : ℕ × ℕ :=
  let r := signRepeat 200 n * liftedCenter
  (signClipDiff 199 n x r, signClipDiff 199 n r x)

theorem signClip_eq (n x : ℕ) : signClip n x = clipPair 200 n x := by
  simp only [signClip,signClipDiff_eq,signRepeat_eq (by decide : 0<200)]
  rfl

def signProduct (n : ℕ) (x y : ℕ × ℕ) :=
  let (pA,mA) := signClip n x.1
  let (pB,mB) := signClip n x.2
  let (pC,mC) := signClip n y.1
  let (pD,mD) := signClip n y.2
  let p := Batch.fast 200 16 n pB pD
  let q := Batch.fast 200 16 n mA mC
  let u := Batch.fast 200 16 n pA mD
  let v := Batch.fast 200 16 n mB pC
  (p + signClipDiff 199 n q p,u+v)

theorem signProduct_eq (n : ℕ) (x y : ℕ × ℕ) :
    signProduct n x y = batchSigns n x y := by
  simp only [signProduct,batchSigns,signClip_eq,signClipDiff_eq]

def signFull (s : Fin 3) (u v : Basis) : ℕ × ℕ :=
  signProduct N (signEnd s u 0 N) (signEnd s v 0 N)

theorem signFull_eq (s : Fin 3) (u v : Basis) : signFull s u v = fullSigns s u v := by
  simp only [signFull,signProduct_eq,signEnd_eq,fullSigns]

end Physical186.SourceCertificate
end

section
open PrimeGap186 Finset
namespace Physical186.SourceCertificate
open PackedNat

private theorem shiftEnd (s : Fin 3) (u : Basis) {first len i : ℕ}
    (h : first+len≤N) (hi : i<len) :
    endAt (compactFace s u) 0 N (N-(first+len)+i) =
      endAt (compactFace s u) first len i := by
  have hv : 0+(N-1-(N-(first+len)+i)) = first+(len-1-i) := by omega
  simp only [endAt,hv]

def shrinkEnds (z : ℕ × ℕ) : ℕ × ℕ :=
  (resize 200 98 17 N z.1,resize 200 98 17 N z.2)

def compactEnds98 (s : Fin 3) (u : Basis) : ℕ × ℕ :=
  shrinkEnds (compactEnd s u 0 N)

def fastEnds98 (s : Fin 3) (u : Basis) : ℕ × ℕ :=
  shrinkEnds (signEnd s u 0 N)

theorem fastEnds98_eq (s : Fin 3) (u : Basis) :
    fastEnds98 s u = compactEnds98 s u := by
  simp only [fastEnds98,compactEnds98,signEnd_eq]

def narrowWindow (first len : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  let start := N-(first+len)
  let convert := fun x => widen 98 200 (len.log2+1) len (extract 98 start len x)
  (convert z.1,convert z.2)

private theorem widenPackedEnd {x y : ℕ → ℕ} {first len : ℕ} (h : first+len≤N)
    (hx : ∀ i<N, x i<2^98) (hy : ∀ i<len, x (N-(first+len)+i)=y i) :
    widen 98 200 (len.log2+1) len
      (extract 98 (N-(first+len)) len (pack (2^98) N x)) =
        pack (2^200) len y := by
  rw [widen_eq (by decide) (by decide) Nat.lt_log2_self.le]
  conv_lhs => rw [pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  have ht := mem_range.mp hi
  rw [extract_get ht,get_pack (by omega) _ hx,hy _ ht]

theorem narrowWindow_eq (s : Fin 3) (u : Basis) {first len : ℕ} (h : first+len≤N) :
    narrowWindow first len (compactEnds98 s u) = compactEnd s u first len := by
  have hN : 0+N≤N := by omega
  have hx (i : ℕ) (hi : i<N) := endAt_good (compactFits s u hN) i hi
  have hr (x : ℕ → ℕ) (hx : ∀ i<N, x i<2^98) :
      resize 200 98 17 N (pack (2^200) N x) = pack (2^98) N x := by
    have H (i : ℕ) (hi : i<N) : x i<2^200 := (hx i hi).trans_le (by decide)
    rw [resize_eq (by decide) (by decide) (fun i hi => by rw [get_pack hi _ H]; exact hx i hi)]
    conv_lhs => rw [pack]
    conv_rhs => rw [pack]
    exact sum_congr rfl fun i hi => by rw [get_pack (mem_range.mp hi) _ H]
  rw [compactEnds98,compactEnd_eq s u hN,compactEnd_eq s u h]
  apply Prod.ext <;> dsimp only [narrowWindow,shrinkEnds,endVec]
  · rw [hr _ (fun i hi => (hx i hi).1.1)]
    exact widenPackedEnd h (fun i hi => (hx i hi).1.1)
      (fun i hi => congrArg Prod.fst (shiftEnd s u h hi))
  · rw [hr _ (fun i hi => (hx i hi).2.1)]
    exact widenPackedEnd h (fun i hi => (hx i hi).2.1)
      (fun i hi => congrArg Prod.snd (shiftEnd s u h hi))

abbrev SignedEnds := Fin 3 → Basis → ℕ × ℕ

def fastWindow (ends : SignedEnds) (first len cap stride : ℕ)
    (s : Fin 3) (u v : Basis) : SignedWeight :=
  let z := signProduct len (narrowWindow first len (ends s u)) (narrowWindow first len (ends s v))
  pairWeight cap stride (widen 200 lanes (len.log2+1) len z.1,
    widen 200 lanes (len.log2+1) len z.2)

theorem fastWindow_eq {ends : SignedEnds} (he : ∀ s u, ends s u = compactEnds98 s u)
    {first len cap stride : ℕ} {s : Fin 3} {u v : Basis} (h : first+len≤N) :
    fastWindow ends first len cap stride s u v = batchRawFaceWeight first len cap stride s u v := by
  simp only [fastWindow,he,narrowWindow_eq s u h,narrowWindow_eq s v h,signProduct_eq,
    batchRawFaceWeight,memoBasis_eq]

end Physical186.SourceCertificate
open PrimeGap186
namespace Physical186.SourceCertificate.OuterR00AllSigns

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_0 : {x : ℕ × ℕ // x = compactEnds98 1 0} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_1 : {x : ℕ × ℕ // x = compactEnds98 1 1} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_2 : {x : ℕ × ℕ // x = compactEnds98 1 2} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_3 : {x : ℕ × ℕ // x = compactEnds98 1 3} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_4 : {x : ℕ × ℕ // x = compactEnds98 1 4} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_5 : {x : ℕ × ℕ // x = compactEnds98 1 5} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_6 : {x : ℕ × ℕ // x = compactEnds98 1 6} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_7 : {x : ℕ × ℕ // x = compactEnds98 1 7} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_8 : {x : ℕ × ℕ // x = compactEnds98 1 8} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_9 : {x : ℕ × ℕ // x = compactEnds98 1 9} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end1_10 : {x : ℕ × ℕ // x = compactEnds98 1 10} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_0 : {x : ℕ × ℕ // x = compactEnds98 2 0} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_1 : {x : ℕ × ℕ // x = compactEnds98 2 1} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_2 : {x : ℕ × ℕ // x = compactEnds98 2 2} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_3 : {x : ℕ × ℕ // x = compactEnds98 2 3} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_4 : {x : ℕ × ℕ // x = compactEnds98 2 4} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_5 : {x : ℕ × ℕ // x = compactEnds98 2 5} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_6 : {x : ℕ × ℕ // x = compactEnds98 2 6} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_7 : {x : ℕ × ℕ // x = compactEnds98 2 7} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_8 : {x : ℕ × ℕ // x = compactEnds98 2 8} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_9 : {x : ℕ × ℕ // x = compactEnds98 2 9} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
noncomputable def end2_10 : {x : ℕ × ℕ // x = compactEnds98 2 10} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← fastEnds98_eq]
    reduce


abbrev EndKey := Fin 3 × Basis
abbrev EndCell := Σ k : EndKey, {z : ℕ × ℕ // z = compactEnds98 k.1 k.2}

noncomputable def readEnds : List EndCell → SignedEnds
  | [], s, u => fastEnds98 s u
  | c::cs, s, u =>
    if c.1.1 = s ∧ c.1.2 = u then c.2.val else readEnds cs s u

theorem readEnds_eq (cs : List EndCell) (s : Fin 3) (u : Basis) :
    readEnds cs s u = compactEnds98 s u := by
  induction cs with
  | nil => exact fastEnds98_eq s u
  | cons c cs ih =>
    rw [readEnds]
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      exact c.2.property
    · exact ih

noncomputable def endpointTable : SignedEnds := readEnds [
  ⟨(1,0),end1_0⟩,
  ⟨(1,1),end1_1⟩,
  ⟨(1,2),end1_2⟩,
  ⟨(1,3),end1_3⟩,
  ⟨(1,4),end1_4⟩,
  ⟨(1,5),end1_5⟩,
  ⟨(1,6),end1_6⟩,
  ⟨(1,7),end1_7⟩,
  ⟨(1,8),end1_8⟩,
  ⟨(1,9),end1_9⟩,
  ⟨(1,10),end1_10⟩,
  ⟨(2,0),end2_0⟩,
  ⟨(2,1),end2_1⟩,
  ⟨(2,2),end2_2⟩,
  ⟨(2,3),end2_3⟩,
  ⟨(2,4),end2_4⟩,
  ⟨(2,5),end2_5⟩,
  ⟨(2,6),end2_6⟩,
  ⟨(2,7),end2_7⟩,
  ⟨(2,8),end2_8⟩,
  ⟨(2,9),end2_9⟩,
  ⟨(2,10),end2_10⟩
  ]

theorem endpointTable_eq (s : Fin 3) (u : Basis) :
    endpointTable s u = compactEnds98 s u := readEnds_eq _ s u

noncomputable def productFromEnds (s : Fin 3) (u v : Basis) : ℕ × ℕ :=
  signProduct N (narrowWindow 0 N (endpointTable s u)) (narrowWindow 0 N (endpointTable s v))

theorem productFromEnds_eq (s : Fin 3) (u v : Basis) :
    productFromEnds s u v = fullSigns s u v := by
  simp only [productFromEnds,endpointTable_eq,narrowWindow_eq s u (by omega : 0+N≤N),
    narrowWindow_eq s v (by omega : 0+N≤N),signProduct_eq,fullSigns]

end Physical186.SourceCertificate.OuterR00AllSigns

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.MergedAngles
open PackedNat

theorem signDigits_tight {a b : ℕ × ℕ} (ha : goodEnd a.1 ∧ goodEnd a.2)
    (hb : goodEnd b.1 ∧ goodEnd b.2) (hle : a.1≤a.2) :
    (signDigits a b).1 < 2^194 ∧ (signDigits a b).2 < 2^194 := by
  have hm {x y : ℕ} (hx : x<2^97) (hy : y<2^97) : x*y < 2^194 :=
    (Nat.mul_lt_mul_of_lt_of_lt hx hy).trans_le (by decide)
  refine ⟨max_lt (hm ha.2.2.1 hb.2.2.1) (hm ha.1.2.2 hb.1.2.2),?_⟩
  change (a.1-liftedCenter)*(liftedCenter-b.2) + (liftedCenter-a.2)*(b.1-liftedCenter) < _
  by_cases h : a.1≤liftedCenter
  · rw [Nat.sub_eq_zero_of_le h,zero_mul,zero_add]
    exact hm ha.2.2.2 hb.1.2.1
  · rw [Nat.sub_eq_zero_of_le ((Nat.le_of_lt (Nat.lt_of_not_ge h)).trans hle),zero_mul,add_zero]
    exact hm ha.1.2.1 hb.2.2.2

set_option maxRecDepth 8192 in
theorem angularDigits (s : Fin 3) (u v : Basis) {i : ℕ} (hi : i<N) :
    get 200 (fullSigns s u v).1 i < 2^194 ∧ get 200 (fullSigns s u v).2 i < 2^194 := by
  have h : 0+N≤N := by omega
  have ha := endAt_good (compactFits s u h)
  have hb := endAt_good (compactFits s v h)
  let f := endAt (compactFace s u) 0 N
  let g := endAt (compactFace s v) 0 N
  have hbnd (j : ℕ) (hj : j<N) : (signDigits (f j) (g j)).1 < 2^194 ∧
      (signDigits (f j) (g j)).2 < 2^194 := by
    apply signDigits_tight (ha j hj) (hb j hj)
    simp only [endAt]
    omega
  rw [fullSigns,compactEnd_eq s u h,compactEnd_eq s v h,batchSigns_eq ha hb,
    shortSigns_eq,endSigns_eq (by decide) ha hb]
  simp only [endVec]
  constructor
  · rw [get_pack (w:=200) hi _ (fun j hj => (hbnd j hj).1.trans (by decide))]
    exact (hbnd i hi).1
  · rw [get_pack (w:=200) hi _ (fun j hj => (hbnd j hj).2.trans (by decide))]
    exact (hbnd i hi).2

theorem addCeil (x y d : ℕ) (hd : 0<d) :
    DickmanNat.up (x+y) d ≤ DickmanNat.up x d + DickmanNat.up y d := by
  have one (a : ℕ) : a≤DickmanNat.up a d*d := by
    have h := (div_le_iff₀ (show 0<(d:ℝ) by exact_mod_cast hd)).mp (DickmanNat.le_up a d hd)
    exact_mod_cast h
  have hh := Nat.add_le_add (one x) (one y)
  rw [← add_mul] at hh
  apply Nat.lt_succ_iff.mp
  change (x+y+d-1)/d < DickmanNat.up x d + DickmanNat.up y d + 1
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.add_mul,one_mul]
  omega

theorem roundedAdd (d x y z t : ℕ) (hd : 0<d) :
    (DickmanNat.up (x+y) d:ℤ) - ((z+t)/d:ℕ) ≤
      ((DickmanNat.up x d:ℤ)-(z/d:ℕ))+((DickmanNat.up y d:ℤ)-(t/d:ℕ)) := by
  have hp := addCeil x y d hd
  have hq := Nat.div_add_div_le_add_div (x:=z) (y:=t) (z:=d)
  omega

end Physical186.SourceCertificate.MergedAngles

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.AngleSum
open PackedNat Symbols

abbrev Key := Fin 3 × Pair

def strideSum (xs : List Key) : ℕ := (xs.map fun a => stride a.2).sum

def column (t : FaceTable) (pos : Bool) (a : Key) : ℕ :=
  let z := t a.1 a.2.1 a.2.2
  if pos then z.1 else z.2

def digit (t : FaceTable) (xs : List Key) (pos : Bool) (i : ℕ) : ℕ :=
  (xs.map fun a => stride a.2*get 200 (column t pos a) i).sum

def narrow (t : FaceTable) (xs : List Key) (pos : Bool) (first len : ℕ) : ℕ :=
  (xs.map fun a => stride a.2*extract 200 (N-(first+len)) len (column t pos a)).sum

def wide (t : FaceTable) (xs : List Key) (pos : Bool) (first len : ℕ) : ℕ :=
  widen 200 lanes (len.log2+1) len (narrow t xs pos first len)

def weight (t : FaceTable) (xs : List Key) (first len : ℕ) : SignedWeight :=
  let p := wide t xs true first len
  let q := wide t xs false first len
  ⟨p,q,digitSum lanes p,digitSum lanes q,strideSum xs*2^194⟩

private theorem mul_pack (m B n : ℕ) (f : ℕ → ℕ) :
    m*pack B n f = pack B n (fun i => m*f i) := by
  simp only [pack,Finset.mul_sum,mul_assoc]

private theorem add_pack (B n : ℕ) (f g : ℕ → ℕ) :
    pack B n f+pack B n g = pack B n (fun i => f i+g i) := by
  simp only [pack,add_mul,sum_add_distrib]

private theorem narrow_eq (t : FaceTable) (xs : List Key) (pos : Bool) (first len : ℕ) :
    narrow t xs pos first len = pack (2^200) len (fun i => digit t xs pos (N-(first+len)+i)) := by
  induction xs with
  | nil => simp [narrow,digit,pack]
  | cons a xs ih =>
    have h : extract 200 (N-(first+len)) len (column t pos a) =
        pack (2^200) len (fun i => get 200 (column t pos a) (N-(first+len)+i)) := by
      rw [extract,lowField_pack]
      congr 1
      funext i
      exact get_shiftRight _ _ _ _
    unfold narrow digit at ih ⊢
    simp only [List.map_cons,List.sum_cons,ih,h,mul_pack,add_pack]

private theorem one_lt {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (pos : Bool) (a : Key) {i : ℕ} (hi : i<N) : get 200 (column t pos a) i < 2^194 := by
  cases pos
  · exact (by simpa only [column,Bool.false_eq_true,ite_false,ht] using
      (MergedAngles.angularDigits a.1 a.2.1 a.2.2 hi).2)
  · exact (by simpa only [column,ite_true,ht] using (MergedAngles.angularDigits a.1 a.2.1 a.2.2 hi).1)

private theorem digit_bound {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (xs : List Key) (pos : Bool) {i : ℕ} (hi : i<N) :
    digit t xs pos i ≤ strideSum xs * 2^194 := by
  induction xs with
  | nil => simp [digit,strideSum]
  | cons a xs ih =>
    simp only [digit,strideSum,List.map_cons,List.sum_cons,add_mul] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (one_lt ht pos a hi).le) ih

theorem wide_eq {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (xs : List Key) (pos : Bool) {first len : ℕ} (h : first+len≤N) (hs : strideSum xs<64) :
    wide t xs pos first len = pack (2^lanes) len (fun i => digit t xs pos (N-(first+len)+i)) := by
  rw [wide,widen_eq (by decide) (by decide) Nat.lt_log2_self.le,narrow_eq]
  conv_lhs => rw [pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [get_pack (w:=200) hi' _]
  intro j hj
  exact (digit_bound ht xs pos (by omega)).trans_lt
    ((Nat.mul_lt_mul_of_pos_right hs (by decide)).trans_le (by decide))

theorem wide_digits {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (xs : List Key) (pos : Bool) {first len : ℕ} (h : first+len≤N) (hs : strideSum xs<64) :
    ∀ i<len, get lanes (wide t xs pos first len) i < 2^208 := by
  have hroom (i : ℕ) (hi : i<len) : digit t xs pos (N-(first+len)+i) < 2^208 :=
    (digit_bound ht xs pos (by omega)).trans_lt
      ((Nat.mul_lt_mul_of_pos_right hs (by decide)).trans_le (by decide))
  intro i hi
  rw [wide_eq ht xs pos h hs,get_pack hi _ (fun j hj => (hroom j hj).trans (by decide))]
  exact hroom i hi

private theorem realSumLe {α : Type*} (xs : List α) (f g : α → ℝ) (h : ∀ a, f a≤g a) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simpa only [List.map_cons,List.sum_cons] using add_le_add (h a) ih

private theorem signedSum {α : Type*} (xs : List α) (f g : α → ℕ) (d : ℝ) :
    (xs.map (fun x => ((f x:ℝ)-g x)/d)).sum = (((xs.map f).sum:ℝ)-(xs.map g).sum)/d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add]
    rw [←add_div]
    ring

noncomputable def angle (r : ℕ) (a : Key) : ℝ :=
  (stride a.2:ℝ)*((prefixCoeff a.1 r a.2.1/(trialMesh:ℝ))*(prefixCoeff a.1 r a.2.2/(trialMesh:ℝ)))

theorem weight_sound {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (xs : List Key) {first len : ℕ} (h : first+len≤N) (hs : strideSum xs<64) :
    WeightSound lanes 108 len (fun i => (xs.map (angle (first+i.val))).sum) (weight t xs first len) := by
  let D (b : Bool) (i : ℕ) := digit t xs b (N-(first+len)+i)
  have hlen : len≤2^17 := (Nat.le_add_left ..).trans (h.trans (by decide))
  have hd (b : Bool) (i : ℕ) (hi : i<len) : D b i < 2^208 :=
    (digit_bound ht xs b (by omega)).trans_lt
      ((Nat.mul_lt_mul_of_pos_right hs (by decide)).trans_le (by decide))
  have hroom (b : Bool) (i : ℕ) (hi : i<len) : D b i < 2^lanes := (hd b i hi).trans (by decide)
  have hm (b : Bool) : (∑ i ∈ range len, D b i) < 2^lanes-1 := by
    calc
      _ ≤ ∑ _i ∈ range len, 2^208 := sum_le_sum (fun i hi => (hd b i (mem_range.mp hi)).le)
      _ = len*2^208 := by rw [sum_const,card_range,smul_eq_mul]
      _ ≤ 2^17*2^208 := Nat.mul_le_mul_right _ hlen
      _ < _ := by decide
  have one (a : Key) : WeightSound lanes 108 len (fun i => angle (first+i.val) a)
      (windowRawFace t first len (stride a.2*2^194) (stride a.2) a.1 a.2.1 a.2.2) := by
    rw [windowRawFace_eq ht h,batchRawFaceWeight_eq a.1 a.2.1 a.2.2 h]
    exact rawFaceWeight_sound _ _ _ h le_rfl ((stride_le _).trans (by decide))
  have key (a : Key) (b : Bool) (i : ℕ) (hi : i<len) :
      get lanes (stride a.2*widen 200 lanes (len.log2+1) len
        (extract 200 (N-(first+len)) len (column t b a))) i =
      stride a.2*get 200 (column t b a) (N-(first+len)+i) := by
    rw [widen_eq (by decide) (by decide) Nat.lt_log2_self.le,mul_pack,get_pack hi,extract_get hi]
    intro j hj
    exact (Nat.mul_le_mul (stride_le a.2) (get_lt ..).le).trans_lt (by decide)
  simp only [weight,wide_eq ht xs true h hs,wide_eq ht xs false h hs]
  refine ⟨pack_lt _ (hroom true),pack_lt _ (hroom false),?_,?_,?_,?_⟩
  · rw [digitSum_pack _ (hm true)]
    exact sum_le_sum (fun i hi => (get_pack (mem_range.mp hi) _ (hroom true)).le)
  · rw [digitSum_pack _ (hm false)]
    exact sum_le_sum (fun i hi => (get_pack (mem_range.mp hi) _ (hroom false)).le)
  · intro i
    have hi : len-1-i.val<len := by have := i.isLt; omega
    change _ ≤ (((get lanes (pack (2^lanes) len (D true)) (len-1-i.val):ℕ):ℝ)-
      (get lanes (pack (2^lanes) len (D false)) (len-1-i.val):ℕ))/2^108
    rw [get_pack hi _ (hroom true),get_pack hi _ (hroom false)]
    simp only [D,digit]
    rw [← signedSum]
    apply realSumLe
    intro a
    have ho := (one a).above i
    have cep : column t true a = (t a.1 a.2.1 a.2.2).1 := rfl
    have cen : column t false a = (t a.1 a.2.1 a.2.2).2 := rfl
    simpa only [weightAt,windowRawFace,pairWeight,← cep,← cen,key a true _ hi,key a false _ hi] using ho
  · intro i
    have sums (ys : List Key) : (((strideSum ys*2^194:ℕ):ℝ)/2^108) =
        (ys.map (fun a => ((stride a.2*2^194:ℕ):ℝ)/2^108)).sum := by
      induction ys with
      | nil => simp [strideSum]
      | cons a ys ih =>
        simp only [strideSum,List.map_cons,List.sum_cons,Nat.add_mul,Nat.cast_add] at ih ⊢
        rw [← ih,add_div]
    have hh := realSumLe xs (angle (first+i.val)) (fun a => ((stride a.2*2^194:ℕ):ℝ)/2^108)
      (fun a => (one a).upper i)
    exact (sums xs).symm ▸ hh

end Physical186.SourceCertificate.AngleSum

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.AngleSum
open PackedNat Symbols Jets
noncomputable section

def keys (b : Fin 6) (y : ℕ) : List Key :=
  let ps := pairs (y/4)
  ps.map (fun u => (2,u)) ++ if b=0 then ps.map (fun u => (1,u)) else []

private theorem pairsLength (j : ℕ) : (pairs j).length≤2 := by
  by_cases h : j<53
  · exact (show ∀ k : Fin 53, (pairs k).length≤2 by decide +kernel) ⟨j,h⟩
  · rw [pairs,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by
      rw [show pairTable.length=53 by decide]; omega)]
    decide

private theorem stride_le_length (xs : List Key) : strideSum xs≤2*xs.length := by
  induction xs with
  | nil => simp [strideSum]
  | cons a xs ih =>
    simp only [strideSum,List.map_cons,List.sum_cons,List.length_cons,mul_add,mul_one] at ih ⊢
    have ha := stride_le a.2
    omega

theorem keys_room (b : Fin 6) (y : ℕ) : strideSum (keys b y)<64 := by
  have ht := pairsLength (y/4)
  have hl : (keys b y).length ≤ 4 := by
    unfold keys
    split <;> simp only [List.length_append,List.length_map,List.length_nil] <;> omega
  exact ((stride_le_length _).trans (Nat.mul_le_mul_left 2 hl)).trans_lt (by decide)

theorem keys_angle (b : Fin 6) (C : ℕ → ℕ → ℝ) (y r : ℕ) :
    (10^10*facePrice r*C (y % 4) r)*(List.map (angle r) (keys b y)).sum =
      10^10*price (combined (erasedV C) b) y r := by
  have hk (s : Fin 3) : (10^10*facePrice r*C (y % 4) r)*
      ((pairs (y/4)).map (fun u => angle r (s,u))).sum = 10^10*price (erasedV C s) y r := by
    have hh := congrArg (fun v : ℝ => (10^10*facePrice r*C (y % 4) r)*v)
      (pairs_eval (y/4) (fun u => prefixCoeff s r u/(trialMesh:ℝ)))
    simpa only [angle,erase_scale] using hh
  by_cases h : b=0
  · subst b
    have hp : price (combined (erasedV C) 0) y r =
        price (erasedV C 2) y r+price (erasedV C 1) y r := by simp [price,combined]
    simp only [keys,ite_true,List.map_append,List.map_map,Function.comp_def,List.sum_append,
      hp,mul_add,hk]
  · have hp : price (combined (erasedV C) b) y r = price (erasedV C 2) y r := by simp [price,combined,h]
    simp only [keys,h,ite_false,List.append_nil,List.map_map,Function.comp_def,hp,hk]

def mergedJets (t : FaceTable) (f : Family) (b : Fin 6) (corr : ℕ → ℕ) : OnePack :=
  fun y first len => batchDualFace (corr (f.channels-y % 4)) first len (weight t (keys b y) first len)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mergedJets_sound {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    {f : Family} (hf : f.Bounded) {W : ℕ → ℝ} {x : ℕ} (hx : RadialTable W x)
    {corr : ℕ → ℕ} (hc : ∀ k≤f.channels,corr k = priceCorr (pairCorr x (f.raw k)))
    (b : Fin 6) (y : ℕ) {first len : ℕ} (h : first+len≤N) :
    WeightSound lanes 164 len (fun i => 10^10*price (combined (erasedV (jetDensity f W)) b) y (first+i.val))
      (mergedJets t f b corr y first len) := by
  let z := priceCorr (pairCorr x (f.raw (f.channels-y % 4)))
  let raw := weight t (keys b y) first len
  have hy : ∀ i<N, get lanes (f.raw (f.channels-y % 4)) i ≤ 2^225 := (hf _ (Nat.sub_le ..)).1
  have hz : ∀ i<N, get Wide z i < 2^521 := fun i hi => priced_lt hx.cap hy hi
  have hp : ∀ i<len, get lanes raw.positiveReversed i < 2^208 := wide_digits ht (keys b y) true h (keys_room b y)
  have hn : ∀ i<len, get lanes raw.negativeReversed i < 2^208 := wide_digits ht (keys b y) false h (keys_room b y)
  have hw := weight_sound ht (keys b y) h (keys_room b y)
  have hcorr : corr (f.channels-y % 4) = z := hc _ (Nat.sub_le ..)
  have he : (fun i : Fin len => (get Wide z (first+i.val):ℝ)/2^448 *
      (List.map (angle (first+i.val)) (keys b y)).sum) =
      (fun i : Fin len => 10^10*price (combined (erasedV (jetDensity f W)) b) y (first+i.val)) := by
    funext i
    rw [show z = priceCorr (pairCorr x (f.raw (f.channels-y % 4))) by rfl,
        priced_real hx hy (by have := i.isLt; omega)]
    exact keys_angle b (jetDensity f W) y (first+i.val)
  have hdual : batchDualFace z first len raw = dualFace z first len raw :=
    batchDualFace_eq (z:=z) (first:=first) (len:=len) (w:=raw) hp hn hz h
  rw [mergedJets,hcorr,show weight t (keys b y) first len=raw by rfl,hdual,← he]
  exact dualFace_sound (z:=z) (first:=first) (len:=len) (w:=raw) hw hp hn hz h

theorem mergedJets_valid {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    {f : Family} (hf : f.Bounded) {W : ℕ → ℝ} {x : ℕ} (hx : RadialTable W x)
    {corr : ℕ → ℕ} (hc : ∀ k≤f.channels,corr k = priceCorr (pairCorr x (f.raw k)))
    (b : Fin 6) {stop : ℕ} (hn : stop≤N) {a : Block} (hs : a.fits stop=true)
    (hm : a.fitsPack lanes (group (mergedJets t f b corr))=true) :
    a.ValidPrice (fun y r => 10^10*price (combined (erasedV (jetDensity f W)) b) y r)
      (group (mergedJets t f b corr)) 164 :=
  a.group_valid hs hm (fun y l n he _ _ => mergedJets_sound ht hf hx hc b y (he.le.trans hn))

variable {b : Fin 6} {q : ℕ} {xs : List Piece} {limit : ℕ}

theorem merged_low_outer_row {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : LowSetup b q) (ho : b.val<2) {f : Family} (hf : f = lowFamily b q)
    {corr : ℕ → ℕ} (hr : ∀ k≤f.channels,corr k = priceCorr (pairCorr (radialInput b q 40) (f.raw k)))
    (hs : Schedule (endRadial b q) [0,1] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, JetCheck f (group (mergedJets t f b corr)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  subst f
  have hf := low_bounded ctx.hk ctx.he
  have ht' : Receipts ((lowFamily b q).views N) (endRadial b q)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (lowFamily b q) (lowW b q 40))) b) y r) 164 xs :=
    fun x h => jet_certified hf (mergedJets_valid ht hf (lowTable (ctx.rad40 ho)) hr b ctx.hn) (hx x h)
  refine jetOuterUnits ((low_outer_bound ctx.hk ho ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (lowFamily b q) (by decide : 1<4) b ctx.hn (low_supported b q 40 (ctx.rad40 ho) le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht'.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

theorem merged_high_outer_row {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : HighSetup b q) {f : Family} (hf : f = highFamily b)
    {corr : ℕ → ℕ} (hr : ∀ k≤f.channels,corr k = priceCorr (pairCorr (highWindow b) (f.raw k)))
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, JetCheck f (group (mergedJets t f b corr)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  subst f
  have hf := high_bounded b ctx.he
  have ht' : Receipts ((highFamily b).views N) (rankMaskEnd b)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (highFamily b)
        (physicalSourceRadialMask b q 40))) b) y r) 164 xs :=
    fun x h => jet_certified hf (mergedJets_valid ht hf (highTable ctx.hq ctx.nonlow) hr b ctx.hn) (hx x h)
  refine jetOuterUnits ((high_outer_bound ctx.hk ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (highFamily b) (by decide : 3<4) b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht'.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

end
end Physical186.SourceCertificate.AngleSum

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.AngleSum
open PackedNat Symbols
noncomputable section

def mergedPalm (t : FaceTable) (b : Fin 6) (corr : ℕ → ℕ) : OnePack := fun y first len =>
  let z := revResize lanes lanes (len.log2+1) len (corr (3-y % 4) >>> (lanes*first))
  roundedWeight lanes len 136 (batchPalmWeight len z (weight t (keys b y) first len))

variable {p : RankData} {b : Fin 6} {q : ℕ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem mergedPalm_sound {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : PalmSetup p b q) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    {corr : ℕ → ℕ} (hc : ∀ k≤3,corr k = palmCorr p b k)
    (y : ℕ) {first len : ℕ} (h : first+len≤N) :
    WeightSound lanes 164 len
      (fun i => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y (first+i.val))
      (mergedPalm t b corr y first len) := by
  let lo := rankMaskFirst b 40
  let hi := rankMaskEnd b
  let k := 3-y % 4
  let z := p.outerFactor k lo hi first len
  let w := weight t (keys b y) first len
  let err := 10^10*N*RankData.rawScale
  have hlen : len≤2^17 := (Nat.le_add_left _ first).trans (h.trans (by decide))
  have hw := weight_sound ht (keys b y) h (keys_room b y)
  have hp : ∀ i<len, get lanes w.positiveReversed i < 2^208 := wide_digits ht (keys b y) true h (keys_room b y)
  have hn : ∀ i<len, get lanes w.negativeReversed i < 2^208 := wide_digits ht (keys b y) false h (keys_room b y)
  have he : err < 2^251 := by decide +kernel
  have hfactor (i : ℕ) (hj : i<len) : get lanes z i ≤ err := by
    rw [show z = p.outerFactor k lo hi first len by rfl,p.outerFactor_get ctx.hr ctx.ho _ hl ctx.hn h hj]
    change _ ≤ 10^10*N*RankData.rawScale
    rw [mul_assoc]
    exact Nat.mul_le_mul (priceNum_le _) (erasedPacked_bound ctx.hr ctx.ho _ hl ctx.hn (by omega))
  have hft (i : ℕ) (hj : i<len) : get lanes z i < 2^251 := (hfactor i hj).trans_lt he
  have hs : batchPalmWeight len z w = multiplyWeight lanes len z err w := by
    unfold batchPalmWeight multiplyWeight
    rw [Single.short_eq hp hn hft hft]
    simp only [Single.dual]
    rw [Batch.fast_mixed (by decide) (by decide : 0<16) (by decide : 208≤251) (by decide) hp hft,
      Batch.fast_mixed (by decide) (by decide : 0<16) (by decide : 208≤251) (by decide) hn hft]
  have H := multiplyWeight_sound (d:=192) hw hlen z hp hn hfactor he
  have HM : massFits (multiplyWeight lanes len z err w) 479 :=
    ⟨digitSum_mul_lt hlen hp hft,digitSum_mul_lt hlen hn hft⟩
  have hRaw : (RankData.rawScale:ℝ) = 2^192 := by
    exact_mod_cast (show RankData.rawScale=2^192 by decide)
  have hv (i : Fin len) : ((get lanes z (len-1-i.val):ℝ)/2^192) =
      10^10*facePrice (first+i.val)*p.erasedDensity (palmWindow b) k (first+i.val) := by
    have hj : len-1-i.val<len := by have := i.isLt; omega
    have hrev : len-1-(len-1-i.val)=i.val := by have := i.isLt; omega
    rw [show z = p.outerFactor k lo hi first len by rfl,p.outerFactor_get ctx.hr ctx.ho _ hl ctx.hn h hj,
      hrev,Nat.cast_mul,priceNum_eq,mul_div_assoc,← hRaw,
      p.erasedPacked_get ctx.hr ctx.ho k hl ctx.hn (by have := i.isLt; omega)]
    rfl
  have hc' : revResize lanes lanes (len.log2+1) len (corr k >>> (lanes*first)) = z := by
    rw [hc k (by unfold k;omega)]
    simp only [z,RankData.outerFactor,memoMark_eq,palmCorr,lo,hi]
  have hu := round_mass_sound (c:=164) (shift:=136) H hlen (by decide) HM
  have hW : (fun i : Fin len => (List.map (angle (first+i.val)) (keys b y)).sum *
      ((get lanes z (len-1-i.val):ℝ)/2^192)) =
      (fun i : Fin len => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y (first+i.val)) := by
    funext i
    rw [hv,mul_comm,window_eq ctx.hq ctx.nonlow]
    exact keys_angle b (fun k r => p.erasedDensity (palmWindow b) (3-k) r) y (first+i.val)
  rw [mergedPalm,hc',hs,← hW]
  exact hu

theorem mergedPalm_valid {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : PalmSetup p b q) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    {corr : ℕ → ℕ} (hc : ∀ k≤3,corr k = palmCorr p b k)
    {a : Block} (hs : a.fits (rankMaskEnd b)=true)
    (hm : a.fitsPack lanes (group (mergedPalm t b corr))=true) :
    a.ValidPrice (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y r)
      (group (mergedPalm t b corr)) 164 :=
  a.group_valid hs hm (fun y l n he _ _ => mergedPalm_sound ht ctx hl hc y (he.le.trans ctx.hn))

theorem merged_palm_outer_row {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : PalmSetup p b q) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    {corr : ℕ → ℕ} (hc : ∀ k≤3,corr k = palmCorr p b k)
    {xs : List Piece} {limit : ℕ}
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (palmTarget 39) xs)
    (hx : ∀ x ∈ xs, PalmCheck p (group (mergedPalm t b corr)) x=true)
    (hc' : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have ht' : Receipts p.fullFeed (rankMaskEnd b)
      (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y r) 164 xs :=
    fun x h => palm_certified ctx.hr ctx.ho ctx.hb ctx.ha (mergedPalm_valid ht ctx hl hc) (hx x h)
  refine rankOuterUnits ctx.hk ctx.hr ctx.ho ?_ hc'
  rw [palm_outer_eq p b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (required_descaled (ht'.bound hs)) (sq_nonneg _)

end
end Physical186.SourceCertificate.AngleSum

open PrimeGap186
namespace Physical186.SourceCertificate.AngleSum
open Symbols Jets
noncomputable section

def standardCorr (f : Family) (x : ℕ) := memoMark (fun k => priceCorr (pairCorr x (f.raw k)))

def low (t : FaceTable) (b : Fin 6) (q : ℕ) : OnePack :=
  mergedJets t (lowFamily b q) b (standardCorr (lowFamily b q) (radialInput b q 40))

def high (t : FaceTable) (b : Fin 6) : OnePack :=
  mergedJets t (highFamily b) b (standardCorr (highFamily b) (highWindow b))

def palm (t : FaceTable) (p : RankData) (b : Fin 6) : OnePack := mergedPalm t b (palmCorr p b)

theorem storedLow_eq (t : FaceTable) {b : Fin 6} {q : ℕ} {f : Family} (hf : f = lowFamily b q)
    {corr : ℕ → ℕ} (hc : ∀ k≤(lowFamily b q).channels,
      corr k = priceCorr (pairCorr (radialInput b q 40) ((lowFamily b q).raw k))) :
    mergedJets t f b corr = low t b q := by
  subst f
  funext y first len
  simp only [low,mergedJets,standardCorr,memoMark_eq,hc _ (Nat.sub_le ..)]

variable {b : Fin 6} {q : ℕ} {xs : List Piece} {limit : ℕ}

theorem low_row {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : LowSetup b q) (ho : b.val<2)
    (hs : Schedule (endRadial b q) [0,1] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, JetCheck (lowFamily b q) (group (low t b q)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 :=
  merged_low_outer_row ht ctx ho rfl (fun k _ => memoMark_eq _ k) hs hx hc

theorem high_row {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : HighSetup b q)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, JetCheck (highFamily b) (group (high t b)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 :=
  merged_high_outer_row ht ctx rfl (fun k _ => memoMark_eq _ k) hs hx hc

theorem palm_row {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    {p : RankData} (ctx : PalmSetup p b q) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (palmTarget 39) xs)
    (hx : ∀ x ∈ xs, PalmCheck p (group (palm t p b)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 :=
  merged_palm_outer_row ht ctx hl (fun _ _ => rfl) hs hx hc

end
end Physical186.SourceCertificate.AngleSum
