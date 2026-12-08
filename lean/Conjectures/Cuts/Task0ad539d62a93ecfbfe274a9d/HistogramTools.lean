import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum

namespace PrimePowerAP.SharedBand
open Finset Packing WordOps LaneTools SieveLanes BinWindows HistBank HistTile HistSieve Mesh

theorem payload_lt {w s l u : ℕ} (lo : l ≤ u) (cap : u+49 ≤ w) : payload w s l u<2^u := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [payload_bit lo cap]
  simp [Nat.not_lt.mpr hk]

theorem payload_move {w p s u r : ℕ} (rs : r ≤ s) (cap : u+49 ≤ w) (wide : r+u+49 ≤ p) :
    payload w s 0 u <<< r = payload p (s-r) r (r+u) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftLeft,payload_bit (Nat.zero_le _) cap,payload_bit (Nat.le_add_right ..) wide]
  by_cases small : k<r
  · simp [Nat.not_le_of_gt small]
  · have ge : r ≤ k := by omega
    have eqn : s+(k-r)+1=(s-r)+k+1 := by omega
    have h : k-r<u ↔ k<r+u := by omega
    simp [ge,eqn,h]

theorem payload_merge {w s l u : ℕ} (lc : l+49 ≤ w) (uc : u+49 ≤ w) :
    payload w s 0 l ||| (payload w (s+l) 0 u <<< l)=payload (2*w) s 0 (l+u) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,payload_bit (Nat.zero_le _) lc,payload_bit (Nat.zero_le _) uc,
    payload_bit (Nat.zero_le _) (by omega)]
  by_cases small : k<l
  · have more : k<l+u := by omega
    simp [small,more,Nat.not_le_of_gt small]
  · have ge : l ≤ k := by omega
    have h : k-l<u ↔ k<l+u := by omega
    have e : s+l+(k-l)+1=s+k+1 := by omega
    simp [ge,small,h,e]

structure Block (g : ℕ) (f : ℕ→ℕ) where
  width : ℕ
  edges : ℕ
  last : ℕ
  data : ℕ
  minWidth : 96 ≤ width
  monotone : ∀ i<2^g, f i ≤ f (i+1)
  bound : ∀ i≤2^g, f i ≤ HistTile.bound
  span : ∀ i<2^g, f (i+1)-f i+49 ≤ width
  edges_eq : edges=packed 96 (2^g) f
  last_eq : last=f (2^g)
  data_eq : data=packed width (2^g) (fun i => payload width (f i) 0 (f (i+1)-f i))

private theorem pair_parts {w n : ℕ} (wp : 0<w) (f : ℕ→ℕ) (fit : Fits w (2*n) f) :
    slice (2*w) n 0 w (packed w (2*n) f)=packed (2*w) n (fun i=>f (2*i)) ∧
    slice (2*w) n w w (packed w (2*n) f)=packed (2*w) n (fun i=>f (2*i+1)) := by
  let F := fun i => f (2*i)+f (2*i+1)*2^w
  have l (i : ℕ) (hi : i<n) := fit (2*i) (by omega)
  have h (i : ℕ) (hi : i<n) := fit (2*i+1) (by omega)
  have both : Fits (2*w) n F := fun i hi => pair_bound (le_refl w) (l i hi) (h i hi)
  rw [pairs w n f]
  change slice (2*w) n 0 w (packed (2*w) n F)=_ ∧ slice (2*w) n w w (packed (2*w) n F)=_
  rw [slice_eq (by omega) 0 w F both (by omega),slice_eq (by omega) w w F both (by omega)]
  constructor <;> apply pack_congr <;> intro i hi <;> dsimp only [F,Nat.shiftRight_zero]
  · rw [add_right_mod,small_mod (l i hi)]
  · rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt (l i hi),
      Nat.zero_add,small_mod (h i hi)]

def evens (w g x : ℕ) := compact g (2*w) w (slice (2*w) (1 <<< g) 0 w x)

theorem evens_eq {w : ℕ} (wp : 0<w) (g : ℕ) (f : ℕ→ℕ) (fit : Fits w (2^(g+1)) f) :
    evens w g (packed w (2^(g+1)) f)=packed w (2^g) (fun i=>f (2*i)) := by
  rw [pow_succ'] at fit ⊢
  rw [evens,Nat.one_shiftLeft,(pair_parts wp f fit).1,compact_eq g _ _ (by omega) (by omega) _]
  exact fun i hi => fit _ (by omega)

def pairData {g : ℕ} {f : ℕ→ℕ} (a : Block (g+1) f) :=
  let n := 1 <<< g
  let w := a.width
  let W := 2*w
  let left := slice W n 0 w a.data
  let right := slice W n w w a.data
  let L := slice 192 n 0 96 a.edges
  let R := slice 192 n 96 96 a.edges
  let diff := spread g 192 W (R-L) g
  left ||| reach W (ones W n) diff (Nat.log2 w+1) right

noncomputable def coarsen {g : ℕ} {f : ℕ→ℕ} (a : Block (g+1) f) :
    Block g (fun i => f (2*i)) := by
  let n := 2^g
  let w := a.width
  let W := 2*w
  have wp : 96 ≤ w := a.minWidth
  have pos : 0<w := by omega
  have size : 2^(g+1)=2*n := pow_succ' ..
  have low (i : ℕ) (hi : i<n) : 2*i<2^(g+1) := by rw [size]; omega
  have high (i : ℕ) (hi : i<n) : 2*i+1<2^(g+1) := by rw [size]; omega
  let gap := fun i => f (2*i+1)-f (2*i)
  let rightSpan := fun i => f (2*i+1+1)-f (2*i+1)
  have one (i : ℕ) (hi : i<n) : f (2*i)+gap i=f (2*i+1) := Nat.add_sub_of_le (a.monotone _ (low i hi))
  have two (i : ℕ) (hi : i<n) : f (2*i+1)+rightSpan i=f (2*i+1+1) := Nat.add_sub_of_le (a.monotone _ (high i hi))
  have bounds (i : ℕ) (hi : i<n) : gap i+49 ≤ w ∧ rightSpan i+49 ≤ w :=
    ⟨a.span _ (low i hi),a.span _ (high i hi)⟩
  have whole (i : ℕ) (hi : i<n) : 2*(i+1)=2*i+1+1 ∧
      f (2*(i+1))-f (2*i)=gap i+rightSpan i := by
    have eqn : 2*(i+1)=2*i+1+1 := by omega
    have v := one i hi; have u := two i hi
    exact ⟨eqn,by rw [eqn]; omega⟩
  let pay := fun i => payload w (f i) 0 (f (i+1)-f i)
  have fit (i : ℕ) (hi : i<2^(g+1)) : pay i<2^w :=
    payload_fit (Nat.zero_le _) (by have := a.span i hi; omega)
  have ef (i : ℕ) (hi : i<2^(g+1)) : f i<2^96 := (a.bound i hi.le).trans_lt (by decide)
  refine ⟨W,evens 96 g a.edges,a.last,pairData a,by dsimp [W]; omega,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have e := (whole i hi).1
    rw [e]
    exact (a.monotone _ (low i hi)).trans (a.monotone _ (high i hi))
  · intro i hi; apply a.bound; rw [size]; omega
  · intro i hi
    rw [(whole i hi).2]
    have b := bounds i hi; dsimp only [W]; omega
  · rw [a.edges_eq,evens_eq (by decide) g f ef]
  · rw [a.last_eq,size]
  · have eb := pair_parts (by decide : 0<96) f (size ▸ ef)
    have hb := pair_parts pos pay (size ▸ fit)
    have gf : Fits 192 n gap := fun i hi =>
      (Nat.sub_le _ _).trans_lt ((ef _ (high i hi)).trans_le (by decide))
    have gr : Fits W n gap := fun i hi => (gf i hi).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [W]; omega))
    have data := a.data_eq
    change a.data=packed w (2^(g+1)) pay at data
    rw [size] at data
    have ee := a.edges_eq
    rw [size] at ee
    have val (i : ℕ) (hi : i<n) : Nat.mod (gap i) (2^(Nat.log2 w+1))=gap i :=
      Nat.mod_eq_of_lt ((by have b := bounds i hi; omega : gap i < w).trans Nat.lt_log2_self)
    have rr : ∀ i<n, pay (2*i+1)*2^(Nat.mod (gap i) (2^(Nat.log2 w+1)))<2^W := by
      intro i hi
      rw [val i hi]
      have lt := payload_lt (s:=f (2*i+1)) (Nat.zero_le _) (bounds i hi).2
      have top : rightSpan i+gap i ≤ W := by dsimp [W]; have b := bounds i hi; omega
      exact (Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos _)).trans_le
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) top)
    have reachOk := reach_eq (by dsimp [W]; omega : 0<W) gap gr (Nat.log2 w+1)
      (by have := Nat.log2_le_self w; dsimp [W]; omega) _ rr
    rw [pairData,Nat.one_shiftLeft,data,ee,eb.1,eb.2,hb.1,hb.2,pack_sub _ _ _ _ (fun i hi=>a.monotone _ (low i hi)),
      spread_eq (by decide : 0<192) (by dsimp [W]; omega : 192≤W) g gap gf,reachOk,
      packed_or (by dsimp [W]; omega : 0<W)
        (fun i hi=>(fit _ (low i hi)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [W]; omega : w≤W))) rr]
    apply pack_congr
    intro i hi
    rw [val i hi,← Nat.shiftLeft_eq,(whole i hi).2]
    change payload w (f (2*i)) 0 (gap i) ||| (payload w (f (2*i+1)) 0 (rightSpan i) <<< gap i)=_
    rw [← one i hi]
    exact payload_merge (bounds i hi).1 (bounds i hi).2

end PrimePowerAP.SharedBand

namespace PrimePowerAP.SharedBand
open Finset Packing WordOps LaneTools SieveLanes BinWindows HistTile HistSieve Mesh

def ncycles (q w : ℕ) := max (8*q) (w+q)/q+1

private theorem wide_enough {q : ℕ} (qp : 0<q) (w : ℕ) :
    w+q ≤ q*ncycles q w ∧ 8*q ≤ q*ncycles q w := by
  let x := max (8*q) (w+q)
  have h : x < q*(x/q+1) := by
    rw [Nat.mul_comm q]; exact (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self _)
  exact ⟨(le_max_right ..).trans h.le,(le_max_left ..).trans h.le⟩

def projectedLegacy {g : ℕ} {f : ℕ→ℕ} (q : ℕ) (a : Block g f) :=
  let n := 1 <<< g
  let b := ncycles q a.width
  let w := q*b
  let r := remainder q (SieveBank.mu q) (ones 96 n) a.edges
  let org := spread g 96 w r g
  let v := spread g a.width w a.data g
  let moved := reach w (ones w n) org (Nat.log2 q+1) v
  compact g w (8*q) (SwarG.selected (q == 49) q w b n (ones w n) (ones q (n*b)) moved)

theorem projected_legacy_eq {q g : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (a : Block g f)
    (fits : ncycles q a.width ≤ 256) (gap : ∀ i<2^g, f (i+1)-f i ≤ 250*q) :
    projectedLegacy q a=packed (8*q) (2^g) (fun i => packed 8 q (countCell q (f i) (f (i+1)-f i))) := by
  let n := 2^g
  let b := ncycles q a.width
  let w := q*b
  let rem := fun i => Nat.mod (f i) q
  let start := fun i => f i-rem i
  let len := fun i => f (i+1)-f i
  let pay := fun i => payload a.width (f i) 0 (len i)
  let moved := fun i => payload w (start i) (rem i) (rem i+len i)
  have qpos : 9 ≤ q ∧ q ≤ 49 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have qp : 0<q := by omega
  have bp : 0<b := Nat.succ_pos _
  have shape := wide_enough qp a.width
  change a.width+q ≤ w ∧ 8*q ≤ w at shape
  have bound := a.minWidth
  have wp : 0<w := by omega
  have old : a.width ≤ w := by omega
  have hi96 : 96 ≤ w := by omega
  have rl (i : ℕ) : rem i<q := Nat.mod_lt _ qp
  have md (i : ℕ) : Nat.mod (rem i) (2^(Nat.log2 q+1))=rem i := Nat.mod_eq_of_lt ((rl i).trans Nat.lt_log2_self)
  have rr (i : ℕ) : rem i ≤ f i := Nat.mod_le .. 
  have st (i : ℕ) : start i+rem i=f i := Nat.sub_add_cancel (rr i)
  have cap (i : ℕ) (hi : i<n) : rem i+len i+49 ≤ w := by
    have l : len i+49 ≤ a.width := a.span i hi
    have r := rl i; omega
  have whole (i : ℕ) (hi : i<n) : pay i*2^(rem i)=moved i := by
    rw [← Nat.shiftLeft_eq]
    exact payload_move (rr i) (a.span i hi) (cap i hi)
  have fit0 : Fits a.width n pay := by
    intro i hi
    have v : len i+49 ≤ a.width := a.span i hi
    exact payload_fit (Nat.zero_le _) (show len i ≤ a.width by omega)
  have fit1 : Fits w n moved :=
    fun i hi => payload_fit (by have h:=cap i hi; omega) (by have h:=cap i hi; omega)
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (qpos.2.trans (by decide))
  have wf : Fits w n rem := fun i hi => (rf i hi).trans_le (Nat.pow_le_pow_right (by decide) hi96)
  have data0 : a.data=packed a.width n pay := a.data_eq
  have eqn : ∀ i<n, pay i*2^(Nat.mod (rem i) (2^(Nat.log2 q+1)))<2^w := by
    intro i hi; rw [md,whole i hi]; exact fit1 i hi
  have ksmall : Nat.log2 q+1 ≤ w := by have := Nat.log2_le_self q; omega
  have move := (reach_eq wp rem wf (Nat.log2 q+1) ksmall pay eqn).trans
    (pack_congr _ _ (fun i hi => by rw [md,whole i hi]))
  have params : 2^40 ≤ q*SieveBank.mu q ∧ q*SieveBank.mu q ≤ 2^40+q ∧
      1000000000*q<2^40 ∧ SieveBank.mu q ≤ 2^40 := by
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have rword := remainder_eq qp params.1 params.2.1 params.2.2.1 params.2.2.2 f (n:=n) (fun i hi=>a.bound i hi.le)
  change remainder q (SieveBank.mu q) (ones 96 (2^g)) (packed 96 (2^g) f)=packed 96 (2^g) rem at rword
  have actual (i c : ℕ) (hi : i<n) (hc : c<q) :
      window q b (residue q c) (moved i)=countCell q (f i) (len i) c := by
    have origin : q ∣ start i := by
      refine ⟨f i/q,?_⟩
      have d : q*(f i/q)+rem i=f i := Nat.div_add_mod .. 
      dsimp [start]; omega
    have v := window_eq qp bp (rfl : w=q*b) origin (Nat.le_add_right (rem i) (len i)) (cap i hi) hc
    simpa only [moved,st,Nat.add_sub_cancel_left] using v
  have sizes (i c : ℕ) (hi : i<n) : countCell q (f i) (len i) c<256 := (count_cap qp (gap i hi) _ _).trans_lt (by decide)
  have result := SwarG.selected_eq (n:=n) (q == 49) hm qpos.1 bp fits shape.2 moved fit1
    (fun c hc i hi => by rw [actual i c hi hc]; exact sizes i c hi)
  have roweq : packed w n (fun i => packed 8 q (fun c => window q b (residue q c) (moved i))) =
      packed w n (fun i => packed 8 q (countCell q (f i) (len i))) := by
    apply pack_congr
    intro i hi; exact pack_congr _ _ (fun c hc => actual i c hi hc)
  rw [projectedLegacy,Nat.one_shiftLeft,a.edges_eq,rword,data0]
  change compact g w (8*q) (SwarG.selected (q == 49) q w b n _ _
    (reach w _ (spread g 96 w (packed 96 n rem) g) _ (spread g a.width w (packed a.width n pay) g)))=_
  rw [spread_eq (by decide : 0<96) hi96 g rem rf,spread_eq (by omega) old g pay fit0,move,result,roweq]
  exact compact_eq g w (8*q) wp shape.2 _ (fun i hi => packed_lt _ _ _ (fun c _ => sizes i c hi))

end PrimePowerAP.SharedBand

namespace PrimePowerAP.RotateRows
open SharedBand LaneTools WordOps SieveLanes BinWindows

def maskedOne (w h d x : ℕ) :=
  let b := pattern (2*w) ((1 <<< h)-1) d
  (x &&& b)+(((x >>> w) &&& b) <<< h)

def maskedCompact : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,h,x => maskedCompact d (2*w) (2*h) (maskedOne w h d x)

def load {α : Type} (x : ℕ) (next : ℕ→α) := if Nat.beq x 0 then next 0 else next x

def orbit (p op origin : ℕ) : ℕ→ℕ→ℕ
  | 0,x => x
  | k+1,x =>
    let s := 8*(1 <<< k)
    let tag := (origin >>> k) &&& op
    let active := x &&& wideMask tag p
    let top := active &&& ((wideMask op s) <<< (p-s))
    orbit p op origin k (x-active+((active-top) <<< s)+(top >>> (p-s)))

def orbitReady (p op origin : ℕ) : ℕ→ℕ→ℕ
  | 0,x => x
  | k+1,x =>
    let s := 8*(1 <<< k)
    let tag := (origin >>> k) &&& op
    load x fun x=>load (x &&& wideMask tag p) fun active=>
      load (active &&& ((wideMask op s) <<< (p-s))) fun top=>
        orbitReady p op origin k (x-active+((active-top) <<< s)+(top >>> (p-s)))

def tightCycles (q width : ℕ) := max 8 ((width+q-1)/q)
def resize (g w p v : ℕ) := if w=p then v else if p<w then maskedCompact g w p v else spread g w p v g

def late (tight forced : Bool) (g q width edges data : ℕ) :=
  let n := 1 <<< g
  let b := if tight then tightCycles q width else ncycles q width
  let w := q*b
  let p := 8*q
  let r := remainder q (SieveBank.mu q) (ones 96 n) edges
  let addr := resize g 96 p r
  let v := resize g width w data
  let counts := SwarG.ready q w b n (ones w n) (ones q (n*b)) v
  let rows := resize g w p counts
  if forced then load addr fun o=>load (ones p n) fun op=>orbitReady p op o (Nat.log2 q+1) rows
  else orbit p (ones p n) addr (Nat.log2 q+1) rows

end PrimePowerAP.RotateRows

namespace PrimePowerAP.RotateRows
open Finset Packing WordOps LaneTools SieveLanes BinWindows SharedBand HistBank HistSieve

theorem mod_plus_q (a q : ℕ) : Nat.mod (a+q) q=Nat.mod a q := Nat.add_mod_right .. 
theorem mod_nested (a q u : ℕ) : Nat.mod (Nat.mod a q+u) q=Nat.mod (a+u) q := Nat.mod_add_mod .. 

def cycle (q s : ℕ) (f : ℕ→ℕ) (c : ℕ) := f (Nat.mod (c+q-s) q)

theorem cycle_zero {q c : ℕ} (hc : c<q) (f : ℕ→ℕ) : cycle q 0 f c=f c := by
  rw [cycle,Nat.sub_zero,mod_plus_q,small_mod hc]

theorem cycle_add {q d s : ℕ} (h : s+d ≤ q) (f : ℕ→ℕ) (c : ℕ) :
    cycle q d (cycle q s f) c=cycle q (s+d) f c := by
  unfold cycle
  rw [show Nat.mod (c+q-d) q+q-s=Nat.mod (c+q-d) q+(q-s) by omega,mod_nested,
    show c+q-d+(q-s)=(c+q-(s+d))+q by omega,mod_plus_q]

theorem top_bits {p s y : ℕ} (cap : s≤p) (bound : y<2^p) :
    y &&& ((2^s-1) <<< (p-s))=(y >>> (p-s)) <<< (p-s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases lo : p-s ≤ i
  · have eqn : p-s+(i-(p-s))=i := by omega
    by_cases hi : i-(p-s)<s
    · simp [lo,hi,eqn]
    · have zero := Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega : p ≤ i)))
      simp [lo,hi,eqn,zero]
  · simp [lo]

theorem turn_row {q d : ℕ} (cap : d ≤ q) (f : ℕ→ℕ) (fit : Fits 8 q f) :
    let v:=packed 8 q f
    let h:=8*q-8*d
    ((v-((v >>> h) <<< h)) <<< (8*d))+(v >>> h)=packed 8 q (cycle q d f) := by
  dsimp only
  let l:=q-d
  let low:=packed 8 l f
  let high:=packed 8 d (fun c=>f (l+c))
  let v:=packed 8 q f
  have wq : l+d=q := by dsimp [l]; omega
  have hx : 8*q-8*d=8*l := by dsimp [l]; omega
  have split:=split_word 8 l d f (fun c hc => fit c (by omega))
  change Nat.mod (packed 8 (l+d) f) (1 <<< (8*l))=low ∧ packed 8 (l+d) f >>> (8*l)=high at split
  rw [wq] at split
  have combine : v=low+(high <<< (8*l)) := by
    have e:=Packing.split (2^8) l d f
    rw [wq,←pow_mul,Nat.mul_comm (2^(8*l))] at e
    simpa only [v,low,high,Nat.shiftLeft_eq] using e
  have diff : v-(high <<< (8*l))=low := by omega
  have pre : packed 8 d (cycle q d f)=high := by
    apply pack_congr; intro c hc
    have ex : c+q-d=l+c := by dsimp [l]; omega
    rw [cycle,ex,small_mod (by omega : l+c<q)]
  have post : packed 8 l (fun j=>cycle q d f (d+j))=low := by
    apply pack_congr; intro j hj
    rw [cycle,show d+j+q-d=j+q by omega,mod_plus_q,small_mod (by omega : j<q)]
  have splitR:=Packing.split (2^8) d l (cycle q d f)
  change packed 8 (d+l) (cycle q d f)=packed 8 d (cycle q d f)+(2^8)^d*packed 8 l _ at splitR
  rw [show d+l=q by omega,pre,post,←pow_mul,Nat.mul_comm (2^(8*d))] at splitR
  change ((v-((v >>> _) <<< _)) <<< (8*d))+(v >>> _)=_
  rw [hx,split.2,diff,Nat.shiftLeft_eq,Nat.add_comm,splitR]

private theorem residue_plus {q a : ℕ} (qp : 0<q) :
    residue q a+1 ≡ a [MOD q] := by
  have e := (Nat.mod_modEq (a+q-1) q).add_right 1
  rw [show a+q-1+1=a+q by omega] at e
  exact e.trans (Nat.modEq_iff_dvd.mpr (by simp))

theorem window_at {q b w s u a : ℕ} (qp : 0<q) (room : u≤q*b) (cap : u+49 ≤ w) :
    window q b (residue q a) (payload w s 0 u)=countCell q s u (Nat.mod (s+a) q) := by
  let r:=residue q a
  have hr : r<q := Nat.mod_lt _ qp
  have r1 := residue_plus (a:=a) qp
  have rem (j : ℕ) : Nat.mod (s+(q*j+r)+1) q=Nat.mod (s+a) q := by
    have mul : q*j ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
    have e := (mul.add r1).add_left s
    change Nat.mod (s+(q*j+(r+1))) q=Nat.mod (s+(0+a)) q at e
    simpa only [Nat.zero_add,show s+(q*j+r)+1=s+(q*j+(r+1)) by omega] using e
  unfold window countCell active
  apply card_bij (fun j _=>q*j+r)
  · intro j hj
    obtain ⟨_,up,ok⟩ := of_decide_eq_true ((payload_bit (Nat.zero_le _) cap _).symm.trans (mem_filter.mp hj).2)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr up,ok⟩,rem j⟩
  · intro j _ k _ eqn
    exact Nat.eq_of_mul_eq_mul_left qp (by omega)
  · intro x hx
    obtain ⟨hx,mod⟩:=mem_filter.mp hx
    obtain ⟨hx,good⟩:=mem_filter.mp hx
    have hi:=mem_range.mp hx
    have near : x/q<b := (Nat.div_lt_iff_lt_mul qp).mpr (by rw [Nat.mul_comm b q]; omega)
    have e : s+(x+1) ≡ s+a [MOD q] := by
      change Nat.mod (s+(x+1)) q=Nat.mod (s+a) q
      simpa only [Nat.add_assoc] using mod
    have same:=Nat.ModEq.add_right_cancel' 1 ((Nat.ModEq.add_left_cancel' s e).trans r1.symm)
    have res : Nat.mod x q=r := same.trans (Nat.mod_eq_of_lt hr)
    have sp : q*(x/q)+r=x := res ▸ Nat.div_add_mod x q
    refine ⟨x/q,mem_filter.mpr ⟨mem_range.mpr near,?_⟩,sp⟩
    rw [sp,payload_bit (Nat.zero_le _) cap]
    exact decide_eq_true ⟨Nat.zero_le _,hi,good⟩

end PrimePowerAP.RotateRows

namespace PrimePowerAP.RotateRows
open Finset Packing WordOps LaneTools

theorem load_eq {α : Type} (x : ℕ) (f : ℕ→α) : load x f=f x := by
  unfold load
  split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h]
  · rfl

def stage (p op origin k x : ℕ) :=
  let s:=8*(1 <<< k)
  let tag:=(origin >>> k) &&& op
  let active:=x &&& wideMask tag p
  let top:=active &&& ((wideMask op s) <<< (p-s))
  x-active+((active-top) <<< s)+(top >>> (p-s))

theorem stage_eq {q n k : ℕ} (qp : 0<q) (hq : 2^k ≤ q) (hk : k+1 ≤ 8*q)
    (a : ℕ→ℕ) (af : Fits (8*q) n a) (f : ℕ→ℕ→ℕ) (ff : ∀ i<n,Fits 8 q (f i)) :
    stage (8*q) (ones (8*q) n) (packed (8*q) n a) k (packed (8*q) n (fun i=>packed 8 q (f i)))=
      packed (8*q) n (fun i=>packed 8 q (fun c=>
        if Nat.mod (a i >>> k) 2=1 then cycle q (2^k) (f i) c else f i c)) := by
  let p:=8*q
  let s:=8*2^k
  let D:=p-s
  let bit:=fun i=>Nat.mod (a i >>> k) 2
  let y:=fun i=>packed 8 q (f i)
  let live:=fun i=>if bit i=1 then y i else 0
  let upper:=fun i=>live i >>> D
  have pp : 0<p := by dsimp [p]; omega
  have sp : s≤p := Nat.mul_le_mul_left 8 hq
  have sb (i : ℕ) : bit i<2 := Nat.mod_lt _ (by decide)
  have yf : Fits p n y := fun i hi=>packed_lt _ _ _ (ff i hi)
  have lsmall (i : ℕ) : live i≤y i := by unfold live; split <;> omega
  have lf : Fits p n live := fun i hi=>(lsmall i).trans_lt (yf i hi)
  have tag : (packed p n a >>> k) &&& ones p n=packed p n bit := by
    have e : ones p n=mask p n 1 := by simp [mask]
    rw [e]; exact slice_eq pp k 1 a af hk
  have picked : packed p n y &&& wideMask (packed p n bit) p=packed p n live := by
    rw [wideMask_eq,pack_scale,word_and pp _ _ yf (fun i _=>by
      have h:=sb i
      rcases (show bit i=0 ∨ bit i=1 by omega) with v|v <;> simp [v])]
    apply pack_congr; intro i hi
    by_cases e : bit i=1
    · simp [live,e,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (yf i hi)]
    · have h:=sb i
      have z : bit i=0 := by omega
      simp [live,z]
  have bitmask : (wideMask (ones p n) s) <<< D=packed p n (fun _=>(2^s-1) <<< D) := by
    rw [wideMask_eq,Nat.shiftLeft_eq,Nat.mul_assoc,constant_eq _ _ _ pp,Nat.shiftLeft_eq]
  have mf : (2^s-1) <<< D < 2^p := by
    rw [Nat.shiftLeft_eq]
    have z:=Nat.mul_lt_mul_of_pos_right (show 2^s-1<2^s by have:=Nat.two_pow_pos s; omega) (Nat.two_pow_pos D)
    rwa [←pow_add,show s+D=p by dsimp [D]; omega] at z
  have tops : packed p n live &&& ((wideMask (ones p n) s) <<< D)=(packed p n upper) <<< D := by
    rw [bitmask,word_and pp _ _ lf (fun _ _=>mf),Nat.shiftLeft_eq (packed p n upper) D,pack_scale]
    apply pack_congr; intro i hi
    exact (top_bits sp (lf i hi)).trans (Nat.shiftLeft_eq ..)
  have top_le (i : ℕ) : upper i*2^D ≤ live i := by
    dsimp [upper]
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm]
    exact Nat.mul_div_le .. 
  change stage p _ _ k (packed p n y)=_
  rw [stage,Nat.one_shiftLeft,tag,picked,tops,Nat.shiftLeft_shiftRight,
    Nat.shiftLeft_eq (packed p n upper),pack_scale,pack_sub _ _ _ _ (fun i _=>lsmall i),
    pack_sub _ _ _ _ (fun i _=>top_le i),Nat.shiftLeft_eq,pack_scale,pack_add,pack_add]
  apply pack_congr; intro i hi
  by_cases en : bit i=1
  · have rot:=turn_row hq (f i) (ff i hi)
    simp only [upper,live,en,ite_true,Nat.sub_self,Nat.zero_add]
    change _=packed 8 q (fun c=>if bit i=1 then _ else _)
    simp only [en,ite_true]
    simpa only [Nat.shiftLeft_eq] using rot
  · have disabled : ¬Nat.mod (a i >>> k) 2=1 := en
    simp only [upper,live,en,disabled,ite_false,Nat.zero_shiftRight,Nat.zero_mul,Nat.sub_zero,Nat.add_zero]
    rfl

private theorem digit (a k : ℕ) :
    Nat.mod a (2^(k+1))=Nat.mod a (2^k)+2^k*Nat.mod (a >>> k) 2 := by
  rw [Nat.shiftRight_eq_div_pow,pow_succ]
  exact Nat.mod_mul ..

theorem orbit_eq {q n : ℕ} (qp : 0<q) (a : ℕ→ℕ) (ab : ∀ i<n, a i<q)
    (k : ℕ) (hk : k≤8*q) (hbit : ∀ h<k,2^h≤q)
    (f : ℕ→ℕ→ℕ) (ff : ∀ i<n,Fits 8 q (f i)) :
    orbit (8*q) (ones (8*q) n) (packed (8*q) n a) k (packed (8*q) n (fun i=>packed 8 q (f i)))=
      packed (8*q) n (fun i=>packed 8 q (cycle q (Nat.mod (a i) (2^k)) (f i))) := by
  have af : Fits (8*q) n a := fun i hi=>(ab i hi).trans_le ((Nat.lt_two_pow_self (n:=q)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega : q≤8*q)))
  induction k generalizing f with
  | zero =>
    have z (x : ℕ) : Nat.mod x 1=0 := Nat.mod_one _
    simp only [orbit,pow_zero,z]
    exact pack_congr _ _ (fun i _=>pack_congr _ _ (fun c hc=>(cycle_zero hc (f i)).symm))
  | succ k ih =>
    let target:=fun i c=>if Nat.mod (a i >>> k) 2=1 then cycle q (2^k) (f i) c else f i c
    have good : ∀ i<n,Fits 8 q (target i) := by
      intro i hi c hc
      dsimp [target]
      split
      · exact ff i hi _ (Nat.mod_lt _ qp)
      · exact ff i hi c hc
    change orbit _ _ _ k (stage _ _ _ k _)=_
    rw [stage_eq qp (hbit k (by omega)) hk a af f ff,ih (by omega) (fun m hm=>hbit m (by omega)) target good]
    apply pack_congr; intro i hi
    apply pack_congr; intro c _
    have sum:=digit (a i) k
    have z : Nat.mod (a i >>> k) 2<2 := Nat.mod_lt _ (by decide)
    by_cases bit : Nat.mod (a i >>> k) 2=1
    · simp only [bit,Nat.mul_one] at sum
      have lim : Nat.mod (a i) (2^(k+1))≤q := (Nat.mod_le _ _).trans (ab i hi).le
      have idx : 2^k+Nat.mod (a i) (2^k)=Nat.mod (a i) (2^(k+1)) := by omega
      change cycle q _ (fun c=>if Nat.mod (a i >>> k) 2=1 then _ else _) c=_
      simp only [bit,ite_true]
      exact (cycle_add (s:=2^k) (d:=Nat.mod (a i) (2^k)) (by rwa [idx]) (f i) c).trans
        (congrArg (fun shift=>cycle q shift (f i) c) idx)
    · have zero : Nat.mod (a i >>> k) 2=0 := by omega
      simp only [zero,Nat.mul_zero,Nat.add_zero] at sum
      simp only [cycle,target,bit,ite_false,sum]

theorem forced_eq (p op a k x : ℕ) : orbitReady p op a k x=orbit p op a k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [orbitReady,orbit,load_eq,ih]

end PrimePowerAP.RotateRows

namespace PrimePowerAP.RotateRows
open Finset Packing WordOps LaneTools SieveLanes BinWindows SharedBand HistSieve

private theorem masked_one (w h d x : ℕ) (hw : 0<w) :
    maskedOne w h d x=one w h (2^d) x := by
  have b : pattern (2*w) ((1 <<< h)-1) d=mask (2*w) (2^d) h := by
    rw [pattern_eq,mask_eq _ _ _ (by omega),Nat.one_shiftLeft]
  unfold maskedOne
  rw [b]
  simp only [one,LaneTools.slice,Nat.shiftRight_zero,Nat.shiftLeft_eq,one_mul]

private theorem masked_eq (d w h : ℕ) (wp : 0<w) (hw : h≤w) (f : ℕ→ℕ)
    (fit : Fits h (2^d) f) : maskedCompact d w h (packed w (2^d) f)=packed h (2^d) f := by
  induction d generalizing w h f with
  | zero => simp [maskedCompact,packed,word]
  | succ d ih =>
    rw [pow_succ'] at fit ⊢
    rw [maskedCompact,masked_one _ _ _ _ wp,one_eq wp hw f fit,pairs h (2^d) f]
    apply ih (2*w) (2*h) (by omega) (by omega)
    intro i hi
    exact pair_bound (le_rfl (a:=h)) (fit (2*i) (by omega)) (fit (2*i+1) (by omega))

theorem resize_eq {w p : ℕ} (hw : 0<w) (g : ℕ) (f : ℕ→ℕ)
    (fw : Fits w (2^g) f) (fp : Fits p (2^g) f) :
    resize g w p (packed w (2^g) f)=packed p (2^g) f := by
  unfold resize
  split_ifs with eq sm
  · cases eq; rfl
  · exact masked_eq g w p hw (by omega) f fp
  · exact spread_eq hw (by omega) g f fw

theorem tight_shape {q : ℕ} (qp : 0<q) (u : ℕ) :
    u ≤ q*tightCycles q u ∧ 8*q ≤ q*tightCycles q u ∧ tightCycles q u ≤ ncycles q u := by
  let d:=(u+q-1)/q
  have x:=Nat.div_add_mod (u+q-1) q
  have r:=Nat.mod_lt (u+q-1) qp
  have ineq : u≤q*d := by dsimp [d]; omega
  have du := (Nat.div_le_div_right (show u+q-1 ≤ max (8*q) (u+q) by have:=le_max_right (8*q) (u+q); omega) :
    d ≤ max (8*q) (u+q)/q)
  have lo := Nat.div_le_div_right (le_max_left (8*q) (u+q)) (c:=q)
  rw [Nat.mul_div_cancel _ qp] at lo
  change u≤q*max 8 d ∧ 8*q≤q*max 8 d ∧ max 8 d ≤ max (8*q) (u+q)/q+1
  refine ⟨ineq.trans (Nat.mul_le_mul_left _ (le_max_right ..)),?_,by omega⟩
  rw [Nat.mul_comm 8 q]
  exact Nat.mul_le_mul_left _ (le_max_left ..)

theorem absolute_class {q c : ℕ} (qp : 0<q) (hc : c<q) (e : ℕ) :
    Nat.mod (e+Nat.mod (c+q-Nat.mod e q) q) q=c := by
  let r:=Nat.mod e q
  have hr : r<q := Nat.mod_lt _ qp
  have add (x z : ℕ) : Nat.mod (x+Nat.mod z q) q=Nat.mod (x+z) q := Nat.add_mod_mod .. 
  rw [add,←mod_nested e q (c+q-Nat.mod e q)]
  change Nat.mod (r+(c+q-r)) q=c
  rw [show r+(c+q-r)=c+q by omega,mod_plus_q,small_mod hc]

theorem late_eq {q g : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (a : Block g f)
    (cap : ncycles q a.width≤256) (gap : ∀ i<2^g, f (i+1)-f i≤250*q) :
    late true true g q a.width a.edges a.data=
      packed (8*q) (2^g) (fun i=>packed 8 q (countCell q (f i) (f (i+1)-f i))) := by
  let n:=2^g
  let b:=tightCycles q a.width
  let w:=q*b
  let p:=8*q
  let delta:=fun i=>f (i+1)-f i
  let rem:=fun i=>Nat.mod (f i) q
  let pay:=fun i=>payload a.width (f i) 0 (delta i)
  let rel:=fun i c=>window q b (residue q c) (pay i)
  let row:=fun i=>packed 8 q (rel i)
  have limits : 9≤q ∧ q≤49 := by rcases hm with rfl|rfl|rfl|rfl <;> decide
  have qp : 0<q := by omega
  obtain ⟨ww,pw,bound⟩:=tight_shape qp a.width
  change a.width≤w at ww
  change p≤w at pw
  have bc : b≤256 := bound.trans cap
  have bp : 0<b := lt_of_lt_of_le (by decide : 0<8) (le_max_left ..)
  have pp : 0<p := by dsimp [p]; omega
  have wp : 0<w := by omega
  have iw:=a.minWidth
  have rl (i : ℕ) : rem i<q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _=>(rl i).trans_le (limits.2.trans (by decide))
  have rp : Fits p n rem := fun i _=>(rl i).trans_le ((Nat.lt_two_pow_self (n:=q)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega : q≤p)))
  have ff : Fits a.width n pay := fun i hi=>payload_fit (Nat.zero_le _)
    (by have:=a.span i hi; dsimp [delta]; omega)
  have wf : Fits w n pay := fun i hi=>(ff i hi).trans_le (Nat.pow_le_pow_right (by decide) ww)
  have absolute (i c : ℕ) (hi : i<n) : rel i c=countCell q (f i) (delta i) (Nat.mod (f i+c) q) :=
    window_at qp (by have:=a.span i hi; change _≤w; dsimp [delta]; omega) (a.span i hi)
  have ok (i : ℕ) (hi : i<n) : Fits 8 q (rel i) := by
    intro c hc; rw [absolute i c hi]
    exact (count_cap qp (gap i hi) _ _).trans_lt (by decide)
  have rp0 : Fits p n row := fun i hi=>packed_lt 8 q _ (ok i hi)
  have rw0 : Fits w n row := fun i hi=>(rp0 i hi).trans_le (Nat.pow_le_pow_right (by decide) pw)
  have params : 2^40 ≤ q*SieveBank.mu q ∧ q*SieveBank.mu q ≤ 2^40+q ∧
      1000000000*q<2^40 ∧ SieveBank.mu q≤2^40 := by
    rcases hm with rfl|rfl|rfl|rfl <;> decide
  have rword := remainder_eq qp params.1 params.2.1 params.2.2.1 params.2.2.2 f (n:=n) (fun i hi=>a.bound i hi.le)
  change remainder q (SieveBank.mu q) (ones 96 n) (packed 96 n f)=packed 96 n rem at rword
  have collected := SwarG.ready_eq hm bp bc pw pay wf (fun c hc i hi=>ok i hi c hc)
  have turned:=orbit_eq qp rem (fun i _=>rl i) (Nat.log2 q+1) (by have:=Nat.log2_le_self q; omega)
    (fun t ht=>(Nat.pow_le_pow_right (by decide : 0<2) (by omega : t≤Nat.log2 q)).trans (Nat.log2_self_le qp.ne')) rel ok
  have cfinal (i c : ℕ) (hi : i<n) (hc : c<q) :
      cycle q (Nat.mod (rem i) (2^(Nat.log2 q+1))) (rel i) c=countCell q (f i) (delta i) c := by
    rw [small_mod ((rl i).trans Nat.lt_log2_self),cycle,absolute i _ hi,absolute_class qp hc]
  simp only [late,ite_true,Nat.one_shiftLeft,load_eq,forced_eq]
  rw [a.edges_eq,rword,a.data_eq,resize_eq (by decide : 0<96) g rem rf rp,
    resize_eq (by omega : 0<a.width) g pay ff wf,collected,resize_eq wp g row rw0 rp0,turned]
  exact pack_congr _ _ (fun i hi=>pack_congr _ _ (fun c hc=>cfinal i c hi hc))

end PrimePowerAP.RotateRows

namespace PrimePowerAP.SharedBand
open WordOps HistSieve

def projected {g : ℕ} {f : ℕ→ℕ} (q : ℕ) (a : Block g f) :=
  if (q == 25 || q == 49) then RotateRows.late true true g q a.width a.edges a.data else projectedLegacy q a

theorem projected_eq {q g : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (a : Block g f)
    (fits : ncycles q a.width ≤ 256) (gap : ∀ i<2^g, f (i+1)-f i ≤ 250*q) :
    projected q a=packed (8*q) (2^g) (fun i => packed 8 q (countCell q (f i) (f (i+1)-f i))) := by
  unfold projected
  split
  · exact RotateRows.late_eq hm a fits gap
  · exact projected_legacy_eq hm a fits gap

end PrimePowerAP.SharedBand

namespace PrimePowerAP.SharedBand
open Finset Packing WordOps LaneTools HistTile HistSieve Mesh SieveLanes FineGeometry

def wordWidth (q last : ℕ) :=
  let v := last/(rate q:ℕ)
  max 96 (v+v/256+54)
def endValue {q : ℕ} (src : Source q) (k t : ℕ) :=
  tile src (t+(1 <<< k)) &&& ((1 <<< 96)-1)
def gaps (g edges last : ℕ) := SieveBank.nextCuts g edges last-edges
def flagWord (g w edges last : ℕ) := SieveBank.bits g w edges 0 (gaps g edges last)
def valid {q : ℕ} (src : Source q) (k t edges : ℕ) :=
  let last := endValue src k t
  let w := wordWidth q last
  (collect src k t).1 && checked src (t+(1 <<< k)) && Nat.ble w (2^14) &&
    SieveBank.fitsBand (8+k) w (gaps (8+k) edges last)

private theorem shift_cuts (g : ℕ) (f : ℕ→ℕ) (fit : ∀ i<2^g, f i<2^96) :
    SieveBank.nextCuts g (packed 96 (2^g) f) (f (2^g))=packed 96 (2^g) (fun i => f (i+1)) := by
  let n := 2^g-1
  have dim : 2^g=n+1 := by dsimp [n]; have := Nat.two_pow_pos g; omega
  have split := (split_word 96 1 n f (fun i hi => fit i (by omega))).2
  have idx (i : ℕ) : 1+i=i+1 := by omega
  rw [Nat.add_comm 1 n,← dim] at split
  simp only [Nat.mul_one,idx] at split
  rw [SieveBank.nextCuts,Nat.one_shiftLeft,split,Nat.shiftLeft_eq,pow_mul]
  conv_rhs => rw [dim]
  change packed 96 n (fun i => f (i+1))+f (2^g)*(2^96)^n=_
  rw [show packed 96 (n+1) (fun i => f (i+1)) =
    packed 96 n (fun i => f (i+1))+f (n+1)*(2^96)^n from sum_range_succ ..,← dim]

abbrev Cache (x : ℕ) := {v : ℕ // v=Nat.mul x 1}
theorem value {x : ℕ} (c : Cache x) : c.val=x := c.property.trans (Nat.mul_one _)

noncomputable def memo {g : ℕ} {f : ℕ→ℕ} (a : Block g f) (e : Cache a.edges) (v : Cache a.data) :
    Block g f :=
  ⟨a.width,e.val,a.last,v.val,a.minWidth,a.monotone,a.bound,a.span,
    (value e).trans a.edges_eq,a.last_eq,(value v).trans a.data_eq⟩

noncomputable def input {q k t : ℕ} (hm : HistBank.Good q) (src : Source q)
    (ec : Cache (collect src k t).2)
    (bc : Cache (flagWord (8+k) (wordWidth q (endValue src k t)) ec.val (endValue src k t)))
    (ok : valid src k t ec.val=true) : Block (8+k) (fun i => e q (HistBank.startBinAt q t+i)) := by
  let g := 8+k
  let j := HistBank.startBinAt q t
  let n := 2^g
  let f := fun i => e q (j+i)
  let delta := fun i => f (i+1)-f i
  let w := wordWidth q (endValue src k t)
  have size : 2^(8+k)=256*2^k := by rw [pow_add]; rfl
  have wp : 96 ≤ w := le_max_left .. 
  have fsm (i : ℕ) : f i ≤ HistTile.bound := min_le_left _ _
  have fit (i : ℕ) : f i<2^96 := (fsm i).trans_lt (by decide)
  have mon (i : ℕ) : f i ≤ f (i+1) := e_mono q (by omega)
  simp only [valid,Bool.and_eq_true_iff,Nat.ble_eq] at ok
  obtain ⟨⟨⟨h0,h1⟩,ws⟩,sp⟩ := ok
  have ed : ec.val=packed 96 n f := by
    rw [value,collect_eq hm src k t h0]; dsimp [n,g,j]; rw [size]
  have tail : endValue src k t=f n := by
    let next := t+(1 <<< k)
    let F := fun i => e q (HistBank.startBinAt q next+i)
    have clean : tile src next=packed 96 256 F := FineGeometry.tile_eq hm _ _ h1
    have H : Nat.mod (packed 96 256 F) (1 <<< 96)=F 0 := LaneTools.first F
      (fun i (_:i<256) => (min_le_left _ _ : e q (HistBank.startBinAt q next+i) ≤ HistTile.bound).trans_lt
        (by decide : HistTile.bound<2^96)) (by decide : 0<256)
    have ix : HistBank.startBinAt q next=j+n := by
      dsimp [next,n,g,j,HistBank.startBinAt]; rw [Nat.one_shiftLeft,size]; ring
    calc
      _ = Nat.mod (tile src next) (1 <<< 96) := mask_mod _ _
      _ = F 0 := (congrArg (fun x => Nat.mod x (1 <<< 96)) clean).trans H
      _ = _ := by dsimp only [F,f]; rw [Nat.add_zero,ix]
  have gw : gaps g ec.val (endValue src k t)=packed 96 n delta := by
    have next := (congrArg₂ (SieveBank.nextCuts g) ed tail).trans (shift_cuts g f (fun i _=>fit i))
    exact (congrArg₂ Nat.sub next ed).trans (pack_sub 96 n _ _ (fun i _=>mon i))
  have cap (i : ℕ) (hi : i<n) : delta i+49 ≤ w := by
    change SieveBank.fitsBand g w (gaps g ec.val (endValue src k t))=true at sp
    rw [gw] at sp
    simp only [SieveBank.fitsBand,Nat.one_shiftLeft,beq_iff_eq] at sp
    change ((ones 96 n*2^95+ones 96 n*(w-49)-packed 96 n delta) &&& _)=_ at sp
    rw [constant_eq 96 n (w-49) (by decide)] at sp
    change w ≤ 2^14 at ws
    have v := tagged_le (by decide : 0<96) delta (fun _ => w-49)
      (fun j _ => (Nat.sub_le _ _).trans_lt ((fsm (j+1)).trans_lt (by decide)))
      (fun _ _ => by omega) sp hi
    omega
  refine ⟨w,ec.val,endValue src k t,bc.val,wp,fun i _=>mon i,fun i _=>fsm i,cap,ed,tail,?_⟩
  rw [value,flagWord]
  change SieveBank.bits g w ec.val 0 (gaps g ec.val (endValue src k t))=_
  rw [gw,ed]
  have z : 0=packed 96 n (fun _ => 0) := by simp [packed,word]
  exact (congrArg (fun v => SieveBank.bits g w (packed 96 n f) v (packed 96 n delta)) z).trans
    (SieveBank.bits_eq wp g f (fun _=>0) delta (fun i _=>fsm i) (fun _ _=>by decide)
      cap ws (fun _ _=>Nat.zero_le _))

theorem e_rate {p q r : ℕ} (rpos : 0<r) (hr : (rate p:ℕ)=r*(rate q:ℕ)) (i : ℕ) :
    e p (r*i)=e q i := by
  have pos : (0:ℝ)<r := Nat.cast_pos.mpr rpos
  have qp : (0:ℝ)<(rate q:ℕ) := Nat.cast_pos.mpr (rate q).2
  have eqn : ((r*i:ℕ):ℝ)/((rate p:ℕ):ℝ)=(i:ℝ)/((rate q:ℕ):ℝ) := by
    rw [hr]; push_cast; field_simp
  simp only [e,TileEdges.ideal,eqn]

theorem e_group {p q r : ℕ} (rpos : 0<r) (hr : (rate p:ℕ)=r*(rate q:ℕ))
    (hb : baseBin p=r*baseBin q) (t i : ℕ) :
    e p (HistBank.startBinAt p (r*t)+r*i)=e q (HistBank.startBinAt q t+i) := by
  have idx : HistBank.startBinAt p (r*t)+r*i=r*(HistBank.startBinAt q t+i) := by
    unfold HistBank.startBinAt; rw [hb]; ring
  rw [idx,e_rate rpos hr]

private theorem usable {q j : ℕ} (hm : HistBank.Good q) (h : baseBin q ≤ j) :
    1 < TileEdges.ideal (rate q) j := by
  have first : 0<baseBin q := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  by_contra! cap
  have atOne := (TileEdges.ideal_log (by decide : 0<1)).1 cap
  have z : BinTransfer.logBin (rate q) 1=0 := by simp [BinTransfer.logBin]
  omega

noncomputable def asBlock {q k t : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (a : Block (8+k) f)
    (h : ∀ i, f i=e q (HistBank.startBinAt q t+i)) (num : Cache (projected q a))
    (cap : ncycles q a.width ≤ 256) : HistBank.Block q k t where
  data w c := HistBank.column q (8+k) w c num.val
  correct w lo hi c hc := by
    let j := HistBank.startBinAt q t
    have first : baseBin q ≤ j := by dsimp [j,HistBank.startBinAt]; omega
    have gap (i : ℕ) : f (i+1)-f i ≤ 250*q := by
      rw [h,h]; simpa only [Nat.add_assoc] using HistTile.gap hm (j+i)
    have e := (value num).trans (projected_eq hm a cap (fun i _=>gap i))
    have cells (i c : ℕ) (hc : c<q) : countCell q (f i) (f (i+1)-f i) c=hist q c (j+i) := by
      rw [h,h,hist_eq hc (usable hm (by omega : baseBin q ≤ j+i))]
      dsimp only [j]; simp only [Nat.add_assoc]
    have data := e.trans (pack_congr (8*q) (2^(8+k)) fun i _ => pack_congr 8 q (fun c hc => cells i c hc))
    have dim : 2^(8+k)=256*2^k := by rw [pow_add]; rfl
    rw [data,← dim]
    apply HistBank.column_eq (fun i b => hist q b (j+i)) (by omega) hc lo hi
    intro i _
    exact HistBank.fits_bytes hm (by omega)

end PrimePowerAP.SharedBand

namespace PrimePowerAP.SwapCore
open Finset Packing WordOps LaneTools

-- The index swaps and their bit semantics follow Ap105HistSwap.
private theorem mod_sub {a b : ℕ} (h : b ≤ a) : Nat.mod a b=Nat.mod (a-b) b :=
  Nat.mod_eq_sub_mod h
private theorem mod_nested {b c : ℕ} (a : ℕ) (h : c ∣ b) :
    Nat.mod (Nat.mod a b) c=Nat.mod a c := Nat.mod_mod_of_dvd a h
theorem bit_add_pow {x k : ℕ} (h : x.testBit k = false) (i : ℕ) :
    (x + 2^k).testBit i = (x.testBit i || decide (i = k)) := by
  have hdec : 2^(k+1) * (x / 2^(k+1)) + Nat.mod x (2^(k+1)) = x := Nat.div_add_mod x _
  have hr1 : Nat.mod x (2^(k+1)) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (Nat.mod x (2^(k+1))).testBit k = false := by
    rw [LaneTools.bit_mod]; simp [h]
  have hr : Nat.mod x (2^(k+1)) < 2^k := by
    by_contra hc
    have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt hc) hr1
    rw [hrk] at this; exact Bool.false_ne_true this
  have hs : 2^k + Nat.mod x (2^(k+1)) < 2^(k+1) := by have e := pow_succ 2 k; omega
  have ex : x + 2^k = 2^(k+1) * (x / 2^(k+1)) + (2^k + Nat.mod x (2^(k+1))) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs]
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k+1
  · simp only [hi, ite_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_two_pow_add_eq, hrk]; simp
    · rw [Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, ite_false]
    simp [show i ≠ k by omega]

theorem bit_sub_pow {x k : ℕ} (h : x.testBit k = true) (i : ℕ) :
    (x - 2^k).testBit i = (x.testBit i && !decide (i = k)) := by
  have hdec : 2^(k+1) * (x / 2^(k+1)) + Nat.mod x (2^(k+1)) = x := Nat.div_add_mod x _
  have hr1 : Nat.mod x (2^(k+1)) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (Nat.mod x (2^(k+1))).testBit k = true := by
    rw [LaneTools.bit_mod]; simp [h]
  have hr : 2^k ≤ Nat.mod x (2^(k+1)) := Nat.ge_two_pow_of_testBit hrk
  have hs : Nat.mod x (2^(k+1)) - 2^k < 2^k := by have e := pow_succ 2 k; omega
  have hs' : Nat.mod x (2^(k+1)) - 2^k < 2^(k+1) := by have e := pow_succ 2 k; omega
  have ex : x - 2^k = 2^(k+1) * (x / 2^(k+1)) + (Nat.mod x (2^(k+1)) - 2^k) := by omega
  have er : Nat.mod x (2^(k+1)) = 2^k + (Nat.mod x (2^(k+1)) - 2^k) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs']
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k+1
  · simp only [hi, ite_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_lt_two_pow hs]; simp
    · rw [er, Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, ite_false]
    simp [show i ≠ k by omega]

theorem bit_mod_iff (j k : ℕ) : j.testBit k = decide (2^k ≤ Nat.mod j (2^(k+1))) := by
  have hm : (Nat.mod j (2^(k+1))).testBit k = j.testBit k := by
    rw [LaneTools.bit_mod]; simp
  rw [← hm]
  by_cases h : 2^k ≤ Nat.mod j (2^(k+1))
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]; simp [h]

theorem add_shuffle (j a b : ℕ) (hb : b ≤ j) (hab : b ≤ a) : j + (a - b) = (j - b) + a := by omega
theorem sub_shuffle (j a b : ℕ) (hab : b ≤ a) (ha : a ≤ j) : j - (a - b) = (j - a) + b := by omega

def tau (A B i : ℕ) : ℕ := if i = A then B else if i = B then A else i

def sw (A B j : ℕ) : ℕ :=
  if j.testBit A = j.testBit B then j else if j.testBit B then j + (2^A - 2^B) else j - (2^A - 2^B)

theorem sw_bit {A B : ℕ} (hBA : B < A) (j i : ℕ) : (sw A B j).testBit i = j.testBit (tau A B i) := by
  have p2 : 2^B < 2^A := Nat.pow_lt_pow_right (by decide) hBA
  unfold sw tau
  by_cases he : j.testBit A = j.testBit B
  · rw [if_pos he]
    by_cases hA : i = A
    · subst hA; simp [he]
    · by_cases hB : i = B
      · subst hB; simp [hA, he]
      · simp [hA, hB]
  · rw [if_neg he]
    by_cases hb : j.testBit B = true
    · have ha : j.testBit A = false := by
        cases h : j.testBit A <;> simp_all
      rw [if_pos hb]
      have le : 2^B ≤ j := Nat.ge_two_pow_of_testBit hb
      have ex : j + (2^A - 2^B) = (j - 2^B) + 2^A := add_shuffle j _ _ le p2.le
      have ha' : (j - 2^B).testBit A = false := by
        rw [bit_sub_pow hb]; simp [ha]
      rw [ex, bit_add_pow ha', bit_sub_pow hb]
      by_cases hA : i = A
      · subst hA; simp [hb, hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]
    · have hb' : j.testBit B = false := by simpa using hb
      have ha : j.testBit A = true := by
        cases h : j.testBit A <;> simp_all
      rw [if_neg hb]
      have le : 2^A ≤ j := Nat.ge_two_pow_of_testBit ha
      have ex : j - (2^A - 2^B) = (j - 2^A) + 2^B := sub_shuffle j _ _ p2.le le
      have hb2 : (j - 2^A).testBit B = false := by
        rw [bit_sub_pow ha]; simp [hb']
      rw [ex, bit_add_pow hb2, bit_sub_pow ha]
      by_cases hA : i = A
      · subst hA; simp [hb', hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]

-- periodic masks

def rep : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d+1, w, v => rep d (2*w) (Nat.lor v (Nat.shiftLeft v w))

theorem rep_spec (d : ℕ) : ∀ (w v : ℕ), 0 < w → v < 2^w →
    rep d w v < 2^(w*2^d) ∧ ∀ j, (rep d w v).testBit j = (decide (j < w*2^d) && v.testBit (Nat.mod j w)) := by
  induction d with
  | zero =>
    intro w v _ hv
    refine ⟨by simpa [rep] using hv, ?_⟩
    intro j
    simp only [rep, pow_zero, Nat.mul_one]
    by_cases hj : j < w
    · simp [hj, LaneTools.small_mod hj]
    · simp only [hj, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))
  | succ d ih =>
    intro w v hw hv
    have hsh : Nat.shiftLeft v w < 2^(2*w) := by
      change v <<< w < _
      rw [Nat.shiftLeft_eq, two_mul, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos w)
    have hv2 : v < 2^(2*w) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hor : Nat.lor v (Nat.shiftLeft v w) < 2^(2*w) := Nat.or_lt_two_pow hv2 hsh
    obtain ⟨b1, b2⟩ := ih (2*w) _ (by omega) hor
    have e : 2*w*2^d = w*2^(d+1) := by rw [pow_succ]; ring
    refine ⟨by simpa [rep, e] using b1, ?_⟩
    intro j
    change (rep d (2*w) (Nat.lor v (Nat.shiftLeft v w))).testBit j = _
    rw [b2 j, e]
    congr 1
    have hk : Nat.mod j (2*w) < 2*w := Nat.mod_lt _ (by omega)
    have hmod : Nat.mod j w = Nat.mod (Nat.mod j (2*w)) w := (Nat.mod_mod_of_dvd j (Dvd.intro_left 2 rfl)).symm
    change (v ||| (v <<< w)).testBit (Nat.mod j (2*w)) = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, hmod]
    by_cases hlt : Nat.mod j (2*w) < w
    · rw [LaneTools.small_mod hlt]; simp [Nat.not_le.mpr hlt]
    · have hge : w ≤ Nat.mod j (2*w) := Nat.le_of_not_lt hlt
      have e2 : Nat.mod (Nat.mod j (2*w)) w = Nat.mod j (2*w) - w := by
        rw [mod_sub hge, LaneTools.small_mod (by omega)]
      rw [e2, Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hge))]
      simp [hge]

-- bits j < 2^n with bit A of j clear and bit B of j set
def swapMask (n A B : ℕ) : ℕ :=
  rep (n-A-1) (2^(A+1)) (rep (A-B-1) (2^(B+1))
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2^B)) 1) (2^B)))

theorem swapMask_bit {n A B : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) :
    (swapMask n A B).testBit j = (decide (j < 2^n) && !j.testBit A && j.testBit B) := by
  let v0 := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2^B)) 1) (2^B)
  have v0e : v0 = (2^(2^B) - 1) * 2^(2^B) := by
    change ((1 <<< 2^B) - 1) <<< 2^B = _
    rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  have v0lt : v0 < 2^(2^(B+1)) := by
    rw [v0e, pow_succ, pow_mul, sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)
  have v0bit (k : ℕ) (hk : k < 2^(B+1)) : v0.testBit k = decide (2^B ≤ k) := by
    change ((((1 <<< 2^B) - 1) <<< 2^B)).testBit k = _
    rw [Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h : 2^B ≤ k
    · have : k - 2^B < 2^B := by rw [pow_succ] at hk; omega
      simp [h, this]
    · simp [h]
  obtain ⟨i1, i2⟩ := rep_spec (A-B-1) (2^(B+1)) v0 (Nat.two_pow_pos _) v0lt
  have eA : 2^(B+1)*2^(A-B-1) = 2^A := by rw [← pow_add]; congr 1; omega
  rw [eA] at i1
  have i1' : rep (A-B-1) (2^(B+1)) v0 < 2^(2^(A+1)) :=
    i1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨_, o2⟩ := rep_spec (n-A-1) (2^(A+1)) _ (Nat.two_pow_pos _) i1'
  have eN : 2^(A+1)*2^(n-A-1) = 2^n := by rw [← pow_add]; congr 1; omega
  change (rep (n-A-1) (2^(A+1)) (rep (A-B-1) (2^(B+1)) v0)).testBit j = _
  rw [o2, eN, i2, eA]
  have dv : 2^(B+1) ∣ 2^(A+1) := Nat.pow_dvd_pow 2 (by omega)
  rw [mod_nested _ dv, v0bit (Nat.mod j (2^(B+1))) (Nat.mod_lt _ (Nat.two_pow_pos _)), bit_mod_iff j A, bit_mod_iff j B]
  by_cases hlt : Nat.mod j (2^(A+1)) < 2^A
  · simp [hlt, Nat.not_le.mpr hlt]
  · simp [hlt, Nat.le_of_not_lt hlt]

def dswap (S M x : ℕ) : ℕ :=
  let t := Nat.land (Nat.xor (Nat.shiftRight x S) x) M
  Nat.xor (Nat.xor x t) (Nat.shiftLeft t S)

theorem sw_ne {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    sw A B k = k + (2^A - 2^B) := by
  unfold sw; simp [ha, hb]

theorem partner {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    (k + (2^A - 2^B)).testBit A = true ∧ (k + (2^A - 2^B)).testBit B = false := by
  have h1 := sw_bit hBA k A
  have h2 := sw_bit hBA k B
  rw [sw_ne hBA ha hb] at h1 h2
  simp only [tau, ite_true, hBA.ne, ite_false] at h1 h2
  exact ⟨h1.trans hb, h2.trans ha⟩

theorem dswap_bit {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2^(2^n)) (j : ℕ) :
    (dswap (2^A - 2^B) (swapMask n A B) x).testBit j = x.testBit (sw A B j) := by
  have p2 : 2^B < 2^A := Nat.pow_lt_pow_right (by decide) hBA
  have xb : ∀ k, 2^n ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hk))
  have noPrev : ∀ k, 2^A - 2^B ≤ k → (k - (2^A - 2^B)).testBit A = false →
      (k - (2^A - 2^B)).testBit B = true → k.testBit A = true ∧ k.testBit B = false := by
    intro k hk ha hb
    have := partner hBA ha hb
    rwa [Nat.sub_add_cancel hk] at this
  have Mb := swapMask_bit hBA hA
  have ex : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  have ea : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  have er : ∀ a b : ℕ, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have el : ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  simp only [dswap, ex, ea, er, el, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Mb]
  cases hjA : j.testBit A <;> cases hjB : j.testBit B
  · -- 0 0
    have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]; simp
  · -- A = 0, B = 1
    rw [sw_ne hBA hjA hjB]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]
    rw [Nat.add_comm (2^A - 2^B) j]
    by_cases hj : j < 2^n
    · simp only [hj, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.xor_false]
      cases x.testBit j <;> simp
    · have h1 := xb j (Nat.le_of_not_lt hj)
      have h2 := xb (j + (2^A - 2^B)) ((Nat.le_of_not_lt hj).trans (Nat.le_add_right _ _))
      simp [hj, h1, h2]
  · -- A = 1, B = 0
    have le : 2^A ≤ j := Nat.ge_two_pow_of_testBit hjA
    have hs : 2^A - 2^B ≤ j := (Nat.sub_le _ _).trans le
    have e : sw A B j = j - (2^A - 2^B) := by unfold sw; simp [hjA, hjB]
    have k1 := sw_bit hBA j A
    have k2 := sw_bit hBA j B
    rw [e] at k1 k2
    simp only [tau, ite_true, hBA.ne, ite_false, hjA, hjB] at k1 k2
    rw [e, Nat.add_sub_cancel' hs, k1, k2]
    by_cases hk : j - (2^A - 2^B) < 2^n
    · simp [hs, hk]
    · have h1 := xb j ((Nat.le_of_not_lt hk).trans (Nat.sub_le _ _))
      have h2 := xb (j - (2^A - 2^B)) (Nat.le_of_not_lt hk)
      simp [h1, h2]
  · -- 1 1
    have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjB] at this; simp at this
      · simp [hs]
    rw [z]; simp

def swapAB (n A B x : ℕ) : ℕ := dswap (2^A - 2^B) (swapMask n A B) x

theorem sw_high {A B n : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) (hj : 2^n ≤ j) : 2^n ≤ sw A B j := by
  by_contra hc
  have small := Nat.lt_of_not_le hc
  have : j < 2^n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have e := sw_bit hBA j i
    have t : tau A B i = i := by unfold tau; simp [show i ≠ A by omega, show i ≠ B by omega]
    rw [t] at e
    rw [← e]
    exact Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) hi))
  omega

theorem swapAB_spec {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2^(2^n)) :
    swapAB n A B x < 2^(2^n) ∧ ∀ j, (swapAB n A B x).testBit j = x.testBit (sw A B j) := by
  refine ⟨?_, dswap_bit hBA hA hx⟩
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [swapAB, dswap_bit hBA hA hx]
  exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (sw_high hBA hA j hj)))

def applySwaps (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | p :: L, x => applySwaps n L (swapAB n p.1 p.2 x)

def perm : List (ℕ × ℕ) → ℕ → ℕ
  | [], j => j
  | p :: L, j => sw p.1 p.2 (perm L j)

def rho : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | p :: L, i => rho L (tau p.1 p.2 i)

def ValidL (n : ℕ) (L : List (ℕ × ℕ)) : Prop := ∀ p ∈ L, p.2 < p.1 ∧ p.1 < n

theorem perm_bit (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (j i : ℕ) :
    (perm L j).testBit i = j.testBit (rho L i) := by
  induction L generalizing i with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [perm, rho]
    rw [sw_bit hp.1, ih hL']

theorem apply_spec (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (x : ℕ) (hx : x < 2^(2^n)) :
    applySwaps n L x < 2^(2^n) ∧ ∀ j, (applySwaps n L x).testBit j = x.testBit (perm L j) := by
  induction L generalizing x with
  | nil => exact ⟨hx, fun j => rfl⟩
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨b1, b2⟩ := swapAB_spec hp.1 hp.2 hx
    obtain ⟨c1, c2⟩ := ih hL' _ b1
    refine ⟨c1, fun j => ?_⟩
    simp only [applySwaps, perm]
    rw [c2, b2]

theorem rho_high (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (i : ℕ) (hi : n ≤ i) : rho L i = i := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [rho]
    have t : tau p.1 p.2 i = i := by unfold tau; simp [show i ≠ p.1 by omega, show i ≠ p.2 by omega]
    rw [t, ih hL']

-- the transpose: byte (b, r) of the bin-major word goes to byte (r, b)


end PrimePowerAP.SwapCore

namespace PrimePowerAP.Transpose
open Packing WordOps LaneTools SwapCore

def target (d e b : ℕ) := if b<3 then b else if b<3+e then b+d else b-e

private theorem triple (u l h w k : ℕ) (hu : u<8) (hl : l<2^w) :
    (2^3*(l+2^w*h)+u).testBit k =
      if k<3 then u.testBit k else if k-3<w then l.testBit (k-3) else h.testBit (k-3-w) := by
  rw [Nat.testBit_two_pow_mul_add _ (by simpa using hu)]
  by_cases small : k<3
  · simp [small]
  · simp only [small,ite_false]
    rw [Nat.add_comm l,Nat.testBit_two_pow_mul_add _ hl]

private theorem address {d e : ℕ} (L : List (ℕ×ℕ)) (ok : ValidL (3+e+d) L)
    (mapping : ∀ k<3+e+d, rho L k=target d e k) {i c u : ℕ} (hi : i<2^d) (hc : c<2^e) (hu : u<8) :
    perm L (2^3*(i+2^d*c)+u)=2^3*(c+2^e*i)+u := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [perm_bit _ L ok,triple _ _ _ _ _ hu hi,triple _ _ _ _ _ hu hc]
  by_cases top : k<3+e+d
  · rw [mapping k top]
    by_cases low : k<3
    · simp [target,low]
    · by_cases middle : k<3+e
      · simp only [target,low,middle,ite_false,ite_true,show ¬k+d<3 by omega,
          show ¬k+d-3<d by omega,show k-3<e by omega,show k+d-3-d=k-3 by omega]
      · simp only [target,low,middle,ite_false,show ¬k-e<3 by omega,show k-e-3<d by omega,
          show ¬k-3<e by omega,ite_true,show k-e-3=k-3-e by omega,show k-3-e<d by omega]
  · rw [rho_high _ _ ok k (by omega)]
    have ci : c.testBit (k-3-d)=false := Nat.testBit_lt_two_pow (hc.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : e≤k-3-d)))
    have ii : i.testBit (k-3-e)=false := Nat.testBit_lt_two_pow (hi.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : d≤k-3-e)))
    simp [show ¬k<3 by omega,show ¬k-3<d by omega,show ¬k-3<e by omega,ci,ii]

def row (d c x : ℕ) := cut 8 (1 <<< d) ((1 <<< d)*c) x

theorem transposed_row {d e c : ℕ} (L : List (ℕ×ℕ)) (ok : ValidL (3+e+d) L)
    (mapping : ∀ k<3+e+d, rho L k=target d e k) (hc : c<2^e) (f : ℕ→ℕ→ℕ)
    (fit : ∀ i<2^d, ∀ a<2^e, f i a<256) :
    row d c (applySwaps (3+e+d) L (packed (8*2^e) (2^d) (fun i=>packed 8 (2^e) (f i))))=
      packed 8 (2^d) (fun i=>f i c) := by
  let data := fun i => packed 8 (2^e) (f i)
  have inner : Fits (8*2^e) (2^d) data := fun i hi => packed_lt _ _ _ (fit i hi)
  have dim : 8*2^e*2^d=2^(3+e+d) := by rw [pow_add,pow_add]; rfl
  have valid := packed_lt _ _ _ inner
  rw [dim] at valid
  have trace := (apply_spec _ _ ok _ valid).2
  have low (i u : ℕ) (hi : i<2^d) (hu : u<8) : 8*i+u<8*2^d := by
    have b := Nat.mul_le_mul_left 8 (show i+1≤2^d by omega); omega
  have clow (u : ℕ) (hu : u<8) : 8*c+u<8*2^e := by
    have b := Nat.mul_le_mul_left 8 (show c+1≤2^e by omega); omega
  rw [row,Nat.one_shiftLeft,cut,Nat.one_shiftLeft]
  apply word_eq_of_testBit (by decide : 0<8) _ (fun i hi=>fit i hi c hc)
  · intro i hi u hu
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (low i u hi hu),Bool.and_true,
      Nat.testBit_shiftRight,show 8*(2^d*c)+(8*i+u)=2^3*(i+2^d*c)+u by ring,trace,address L ok mapping hi hc hu,
      show 2^3*(c+2^e*i)+u=(8*2^e)*i+(8*c+u) by ring,word_testBit data inner hi (clow u hu)]
    exact word_testBit _ (fit i hi) hc hu
  · intro k hk
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false (by omega : ¬ k<8*2^d),Bool.and_false]

private theorem zero_pad {q Q : ℕ} (h : q≤Q) (f : ℕ→ℕ) :
    packed 8 Q (fun i=>if i<q then f i else 0)=packed 8 q f := by
  have e := Packing.split (2^8) q (Q-q) (fun i=>if i<q then f i else 0)
  rw [Nat.add_sub_of_le h] at e
  have zero : packed 8 (Q-q) (fun i=>if q+i<q then f (q+i) else 0)=0 := by
    apply Finset.sum_eq_zero; intro i _; simp
  have left : packed 8 q (fun i=>if i<q then f i else 0)=packed 8 q f :=
    pack_congr _ _ fun i hi => by simp [hi]
  exact e.trans (by change packed 8 q _+_*packed 8 (Q-q) _=_; rw [zero,left]; simp)

def matrix (d e q : ℕ) (L : List (ℕ×ℕ)) (x : ℕ) :=
  applySwaps (3+e+d) L (spread d (8*q) (8*2^e) x d)

theorem column {d e q c : ℕ} (qp : 0<q) (cap : q≤2^e) (hc : c<q)
    (L : List (ℕ×ℕ)) (ok : ValidL (3+e+d) L)
    (mapping : ∀ k<3+e+d, rho L k=target d e k) (f : ℕ→ℕ→ℕ) (fit : ∀ i<2^d, Fits 8 q (f i)) :
    row d c (matrix d e q L (packed (8*q) (2^d) (fun i=>packed 8 q (f i))))=
      packed 8 (2^d) (fun i => f i c) := by
  let padded := fun i a => if a<q then f i a else 0
  have pad (i : ℕ) : packed 8 q (f i)=packed 8 (2^e) (padded i) := (zero_pad cap _).symm
  have pf (i : ℕ) (hi : i<2^d) (a : ℕ) (_ : a<2^e) : padded i a<256 := by
    unfold padded; split_ifs with h
    · exact fit i hi a h
    · decide
  rw [matrix,spread_eq (by omega : 0<8*q) (Nat.mul_le_mul_left 8 cap) d _ (fun i hi=>packed_lt 8 q (f i) (fit i hi))]
  rw [pack_congr (8*2^e) (2^d) (fun i _=>pad i),transposed_row L ok mapping (hc.trans_le cap) padded pf]
  exact pack_congr _ _ fun i _=>by simp [padded,hc]

end PrimePowerAP.Transpose

namespace PrimePowerAP.FastRows
open Packing WordOps LaneTools SwapCore Transpose SharedBand HistTile Mesh

def degree (q : ℕ) := if q=9 then 4 else if q=49 then 6 else 5
def swaps : ℕ → ℕ → List (ℕ×ℕ)
  | 4,8 => [(11,3), (12,4), (13,5), (14,6), (7,3), (8,4), (9,5), (10,6)]
  | 4,9 => [(12,3), (13,4), (14,5), (15,6), (7,3), (8,4), (9,5), (10,6), (11,7), (11,8), (11,9), (11,10)]
  | 4,10 => [(13,3), (14,4), (15,5), (16,6), (7,3), (8,4), (9,5), (10,6), (11,7), (12,8), (11,9), (12,10)]
  | 4,11 => [(14,3), (15,4), (16,5), (17,6), (7,3), (8,4), (9,5), (10,6), (11,7), (12,8), (13,9), (11,10), (12,11), (13,12)]
  | 4,12 => [(15,3), (16,4), (17,5), (18,6), (7,3), (8,4), (9,5), (10,6), (11,7), (12,8), (13,9), (14,10)]
  | 4,13 => [(16,3), (17,4), (18,5), (19,6), (7,3), (8,4), (9,5), (10,6), (11,7), (12,8), (13,9), (14,10), (15,11), (15,12), (15,13), (15,14)]
  | 4,14 => [(17,3), (18,4), (19,5), (20,6), (7,3), (8,4), (9,5), (10,6), (11,7), (12,8), (13,9), (14,10), (15,11), (16,12), (15,13), (16,14)]
  | 4,15 => [(18,3), (19,4), (20,5), (21,6), (7,3), (8,4), (9,5), (10,6), (11,7), (12,8), (13,9), (14,10), (15,11), (16,12), (17,13), (15,14), (16,15), (17,16)]
  | 5,8 => [(11,3), (12,4), (13,5), (14,6), (15,7), (8,3), (9,4), (10,5), (8,6), (9,7), (10,8), (10,9)]
  | 5,9 => [(12,3), (13,4), (14,5), (15,6), (16,7), (8,3), (9,4), (10,5), (11,6), (8,7), (9,8), (10,9), (11,10)]
  | 5,10 => [(13,3), (14,4), (15,5), (16,6), (17,7), (8,3), (9,4), (10,5), (11,6), (12,7)]
  | 5,11 => [(14,3), (15,4), (16,5), (17,6), (18,7), (8,3), (9,4), (10,5), (11,6), (12,7), (13,8), (13,9), (13,10), (13,11), (13,12)]
  | 5,12 => [(15,3), (16,4), (17,5), (18,6), (19,7), (8,3), (9,4), (10,5), (11,6), (12,7), (13,8), (14,9), (13,10), (14,11), (13,12), (14,13)]
  | 5,13 => [(16,3), (17,4), (18,5), (19,6), (20,7), (8,3), (9,4), (10,5), (11,6), (12,7), (13,8), (14,9), (15,10), (13,11), (14,12), (15,13), (15,14)]
  | 5,14 => [(17,3), (18,4), (19,5), (20,6), (21,7), (8,3), (9,4), (10,5), (11,6), (12,7), (13,8), (14,9), (15,10), (16,11), (13,12), (14,13), (15,14), (16,15)]
  | 5,15 => [(18,3), (19,4), (20,5), (21,6), (22,7), (8,3), (9,4), (10,5), (11,6), (12,7), (13,8), (14,9), (15,10), (16,11), (17,12)]
  | 6,8 => [(11,3), (12,4), (13,5), (14,6), (15,7), (16,8), (9,3), (10,4), (9,5), (10,6), (9,7), (10,8)]
  | 6,9 => [(12,3), (13,4), (14,5), (15,6), (16,7), (17,8), (9,3), (10,4), (11,5), (9,6), (10,7), (11,8)]
  | 6,10 => [(13,3), (14,4), (15,5), (16,6), (17,7), (18,8), (9,3), (10,4), (11,5), (12,6), (9,7), (10,8), (11,9), (12,10)]
  | 6,11 => [(14,3), (15,4), (16,5), (17,6), (18,7), (19,8), (9,3), (10,4), (11,5), (12,6), (13,7), (9,8), (10,9), (11,10), (12,11), (13,12)]
  | 6,12 => [(15,3), (16,4), (17,5), (18,6), (19,7), (20,8), (9,3), (10,4), (11,5), (12,6), (13,7), (14,8)]
  | 6,13 => [(16,3), (17,4), (18,5), (19,6), (20,7), (21,8), (9,3), (10,4), (11,5), (12,6), (13,7), (14,8), (15,9), (15,10), (15,11), (15,12), (15,13), (15,14)]
  | 6,14 => [(17,3), (18,4), (19,5), (20,6), (21,7), (22,8), (9,3), (10,4), (11,5), (12,6), (13,7), (14,8), (15,9), (16,10), (15,11), (16,12), (15,13), (16,14)]
  | 6,15 => [(18,3), (19,4), (20,5), (21,6), (22,7), (23,8), (9,3), (10,4), (11,5), (12,6), (13,7), (14,8), (15,9), (16,10), (17,11), (15,12), (16,13), (17,14)]

  | _,_ => []

private theorem table {q : ℕ} (hm : HistBank.Good q) : ∀ k<8,
    ValidL (3+degree q+(8+k)) (swaps (degree q) (8+k)) ∧
    ∀ i<3+degree q+(8+k), rho (swaps (degree q) (8+k)) i=target (8+k) (degree q) i := by
  rcases hm with rfl | rfl | rfl | rfl <;> unfold ValidL <;> decide +kernel

def permute (q k x : ℕ) := Transpose.matrix (8+k) (degree q) q (swaps (degree q) (8+k)) x
def classWord (q k w a x : ℕ) := spread (8+k) 8 w (Transpose.row (8+k) a x) (8+k)

private theorem class_eq {q k c w : ℕ} (hm : HistBank.Good q) (hk : k<8) (hc : c<q) (lw : 8 ≤ w)
    (f : ℕ→ℕ→ℕ) (fit : ∀ i<2^(8+k), Fits 8 q (f i)) :
    classWord q k w c (FastRows.permute q k (packed (8*q) (2^(8+k)) (fun i=>packed 8 q (f i))))=
      packed w (2^(8+k)) (fun i=>f i c) := by
  have cap : q ≤ 2^(degree q) := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨valid,perm⟩ := table hm k hk
  rw [classWord,FastRows.permute,Transpose.column (by omega : 0<q) cap hc _ valid perm f fit,
    spread_eq (by decide : 0<8) lw _ _ (fun i hi=>fit i hi c hc)]

private theorem usable {q j : ℕ} (hm : HistBank.Good q) (h : baseBin q ≤ j) :
    1 < TileEdges.ideal (rate q) j := by
  have first : 0<baseBin q := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  by_contra! cap
  have atOne := (TileEdges.ideal_log (by decide : 0<1)).1 cap
  have z : BinTransfer.logBin (rate q) 1=0 := by simp [BinTransfer.logBin]
  omega

noncomputable def block {q k t : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (hk : k<8)
    (a : SharedBand.Block (8+k) f) (h : ∀ i, f i=e q (HistBank.startBinAt q t+i))
    (raw : Cache (projected q a)) (mat : Cache (FastRows.permute q k raw.val))
    (cap : ncycles q a.width ≤ 256) : HistBank.Block q k t where
  data w r := classWord q k w r mat.val
  correct w lo _ c hc := by
    let j := HistBank.startBinAt q t
    have first : baseBin q ≤ j := by dsimp [j,HistBank.startBinAt]; omega
    have small (i : ℕ) : f (i+1)-f i ≤ 250*q := by
      rw [h,h]; simpa only [Nat.add_assoc] using HistTile.gap hm (j+i)
    let entries := fun i => HistSieve.countCell q (f i) (f (i+1)-f i)
    have rawEq : raw.val=packed (8*q) (2^(8+k)) (fun i=>packed 8 q (entries i)) :=
      (value raw).trans (projected_eq hm a cap (fun i _=>small i))
    have fit (i : ℕ) (_ : i<2^(8+k)) : Fits 8 q (entries i) := fun c _ =>
      (HistSieve.count_cap (by omega) (small i) (f i) c).trans_lt (by decide)
    have size : 2^(8+k)=256*2^k := by rw [pow_add]; rfl
    rw [value mat,rawEq,class_eq hm hk hc lo entries fit,← size]
    apply pack_congr
    intro i _
    dsimp only [entries]
    rw [h,h,hist_eq hc (usable hm (show baseBin q ≤ j+i by omega))]
    simp only [j,Nat.add_assoc]

noncomputable def fromBand {q k t : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (hk : k<8)
    (a : SharedBand.Block (8+k) f) (h : ∀ i, f i=e q (HistBank.startBinAt q t+i))
    (mat : Cache (FastRows.permute q k (projected q a)))
    (cap : ncycles q a.width ≤ 256) : HistBank.Block q k t :=
  block hm hk a h ⟨projected q a,(Nat.mul_one _).symm⟩ mat cap

end PrimePowerAP.FastRows

namespace PrimePowerAP.SingleGap
open Finset Packing WordOps LaneTools SieveLanes HistSieve SharedBand

private def maskedOne (w h d x : ℕ) :=
  let b := pattern (2*w) ((1 <<< h)-1) d
  (x &&& b)+(((x >>> w) &&& b) <<< h)

private def maskedCompact : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,h,x => maskedCompact d (2*w) (2*h) (maskedOne w h d x)

private theorem maskedOne_eq (w h d x : ℕ) (hw : 0<w) :
    maskedOne w h d x=one w h (2^d) x := by
  have b : pattern (2*w) ((1 <<< h)-1) d=mask (2*w) (2^d) h := by
    rw [pattern_eq,mask_eq _ _ _ (by omega),Nat.one_shiftLeft]
  unfold maskedOne
  rw [b]
  simp only [one,LaneTools.slice,Nat.shiftRight_zero,Nat.shiftLeft_eq,one_mul]

private theorem masked_eq (d w h : ℕ) (wp : 0 < w) (hw : h ≤ w) (f : ℕ→ℕ)
    (fit : Fits h (2^d) f) : maskedCompact d w h (packed w (2^d) f)=packed h (2^d) f := by
  induction d generalizing w h f with
  | zero => simp [maskedCompact,packed,word]
  | succ d ih =>
    rw [pow_succ'] at fit ⊢
    rw [maskedCompact,maskedOne_eq _ _ _ _ wp,one_eq wp hw f fit,pairs h (2^d) f]
    apply ih (2*w) (2*h) (by omega) (by omega)
    intro i hi
    exact pair_bound (le_rfl (a:=h)) (fit (2*i) (by omega)) (fit (2*i+1) (by omega))

def resize (g w p x : ℕ) :=
  bif Nat.beq w p then x else bif Nat.ble w p then spread g w p x g else maskedCompact g w p x

def project {g : ℕ} {f : ℕ→ℕ} (q : ℕ) (a : Block g f) :=
  let out := 8*q
  let p := max 96 out
  let op := pattern 96 1 g
  let r := remainder q (SieveBank.mu q) op (a.edges+op)
  let adr := (resize g 96 p r) <<< 3
  let flags := resize g a.width p a.data
  let base := reach p (pattern p 1 g) adr (Nat.log2 out+1) flags
  resize g p out base

def atMostOne {g : ℕ} {f : ℕ→ℕ} (a : Block g f) :=
  let delta := SieveBank.nextCuts g a.edges a.last-a.edges
  Nat.beq (delta &&& pattern 96 1 g) delta

theorem next_remainder {p m n : ℕ} (hp : 0<p) (pm : 2^40 ≤ p*m) (mp : p*m ≤ 2^40+p)
    (small : 1000000001*p<2^40) (mm : m≤2^40) (f : ℕ→ℕ) (ff : ∀ i<n, f i ≤ 1000000001) :
    remainder p m (ones 96 n) (packed 96 n f)=packed 96 n (fun i => Nat.mod (f i) p) := by
  have mf : Fits 96 n (fun i => f i*m) := fun i hi =>
    (Nat.mul_le_mul (ff i hi) mm).trans_lt (by decide)
  have dd (i : ℕ) (hi : i<n) : Nat.mod ((f i*m) >>> 40) (2^32)=f i/p := by
    rw [Nat.shiftRight_eq_div_pow,magic_div hp (by decide) pm mp
      ((Nat.mul_le_mul_right p (ff i hi)).trans_lt small)]
    exact Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt ((ff i hi).trans_lt (by decide)))
  have h : wideMask (ones 96 n) 32=mask 96 n 32 := by rw [wideMask_eq,mask,Nat.one_shiftLeft]
  rw [remainder,h,pack_scale]
  change packed 96 n f-p*slice 96 n 40 32 (packed 96 n (fun i => f i*m))=_
  rw [slice_eq (by decide) _ _ _ mf (by decide),pack_congr _ _ dd,scale_pack,
    pack_sub _ _ _ _ (fun i _ => Nat.mul_div_le (f i) p)]
  apply pack_congr
  intro i _
  have eqn : p*(f i/p)+Nat.mod (f i) p=f i := Nat.div_add_mod _ _
  omega

private theorem shift_cuts (g : ℕ) (f : ℕ→ℕ) (fit : ∀ i<2^g, f i<2^96) :
    SieveBank.nextCuts g (packed 96 (2^g) f) (f (2^g))=packed 96 (2^g) (fun i => f (i+1)) := by
  let n := 2^g-1
  have dim : 2^g=n+1 := by dsimp [n]; have := Nat.two_pow_pos g; omega
  have split := (split_word 96 1 n f (fun i hi => fit i (by omega))).2
  have idx (i : ℕ) : 1+i=i+1 := by omega
  rw [Nat.add_comm 1 n,← dim] at split
  simp only [Nat.mul_one,idx] at split
  rw [SieveBank.nextCuts,Nat.one_shiftLeft,split,Nat.shiftLeft_eq,pow_mul]
  conv_rhs => rw [dim]
  change packed 96 n (fun i => f (i+1))+f (2^g)*(2^96)^n=_
  rw [show packed 96 (n+1) (fun i => f (i+1)) =
    packed 96 n (fun i => f (i+1))+f (n+1)*(2^96)^n from sum_range_succ ..,← dim]

theorem pat_eq (w g : ℕ) (hw : 0 < w) : pattern w 1 g=ones w (2^g) :=
  (pattern_eq w 1 g).trans (ones_eq w (2^g) hw).symm

theorem resize_eq {w p : ℕ} (hw : 0 < w) (g : ℕ) (f : ℕ→ℕ)
    (fw : Fits w (2^g) f) (fp : Fits p (2^g) f) :
    resize g w p (packed w (2^g) f)=packed p (2^g) f := by
  by_cases eqn : w=p
  · subst p
    simp [resize]
  · have ne : Nat.beq w p=false := by
      cases h : Nat.beq w p with
      | false => rfl
      | true => exact (eqn (Nat.eq_of_beq_eq_true h)).elim
    by_cases le : w ≤ p
    · have v := Nat.ble_eq.mpr le
      simpa only [resize,ne,v,Bool.cond_false,Bool.cond_true] using spread_eq hw le g f fw
    · have v : Nat.ble w p=false := by
        cases h : Nat.ble w p with
        | false => rfl
        | true => exact (le (Nat.ble_eq.mp h)).elim
      simpa only [resize,ne,v,Bool.cond_false] using
        masked_eq g w p hw (by omega) f fp

theorem gap_word {g : ℕ} {f : ℕ→ℕ} (a : Block g f) :
    SieveBank.nextCuts g a.edges a.last-a.edges=packed 96 (2^g) (fun i=>f (i+1)-f i) := by
  have fit (i : ℕ) (hi : i < 2^g) : f i < 2^96 := (a.bound i hi.le).trans_lt (by decide)
  rw [a.edges_eq,a.last_eq,shift_cuts g f fit]
  exact pack_sub 96 _ _ _ a.monotone

theorem gaps_le_one {g : ℕ} {f : ℕ→ℕ} (a : Block g f) (ok : atMostOne a=true) :
    ∀ i < 2^g, f (i+1)-f i ≤ 1 := by
  let n:=2^g
  let d:=fun i=>f (i+1)-f i
  have df : Fits 96 n d := fun i hi=>(Nat.sub_le _ _).trans_lt
    ((a.bound (i+1) (by omega)).trans_lt (by decide))
  have ds : SieveBank.nextCuts g a.edges a.last-a.edges=packed 96 n d := gap_word a
  have ez := Nat.eq_of_beq_eq_true ok
  change (SieveBank.nextCuts g a.edges a.last-a.edges) &&& pattern 96 1 g=_ at ez
  have oneFits : Fits 96 n (fun _=>1) := fun _ _=>(by decide : 1 < 2^96)
  rw [ds,pattern_eq,word_and (by decide : 0 < 96) d (fun _=>1) df oneFits] at ez
  intro i hi
  have hz := congrArg (lane 96 i) ez
  rw [lane_word _ _ _ (fun j hj=>Nat.and_le_left.trans_lt (df j hj)) hi,lane_word _ _ _ df hi] at hz
  exact hz.symm.trans_le Nat.and_le_right

theorem flag {w s n : ℕ} (hn : n ≤ 1) (cap : n+49 ≤ w) :
    payload w s 0 n=if n=1 ∧ (s+1).Coprime LogShort.wheel then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [payload_bit (Nat.zero_le _) cap]
  by_cases keep : n=1 ∧ (s+1).Coprime LogShort.wheel
  · rw [ite_eq_left keep]
    by_cases zero : j=0
    · subst j; simp [keep.1]; exact keep.2
    · simp [show ¬j < n by omega,Nat.testBit_lt_two_pow (Nat.one_lt_two_pow_iff.mpr zero)]
  · rw [ite_eq_right keep]
    by_cases zero : j=0
    · subst j
      have h : ¬(0 < n ∧ (s+1).Coprime LogShort.wheel) := by
        intro v; exact keep ⟨by omega,v.2⟩
      simp [h]
    · simp [show ¬j < n by omega]

private theorem cell {q s n c : ℕ} (hn : n ≤ 1) :
    countCell q s n c=if (n=1 ∧ (s+1).Coprime LogShort.wheel) ∧ Nat.mod (s+1) q=c then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with zero | one
  · subst n; simp [countCell,active]
  · subst n
    simp only [countCell,active,Finset.filter_filter,Finset.range_one,Finset.card_filter,
      Finset.sum_singleton,Nat.add_zero]; simp

private theorem row {q w s n : ℕ} (qp : 0 < q) (hn : n ≤ 1) (cap : n+49 ≤ w) :
    payload w s 0 n*2^(Nat.mod (s+1) q*8)=packed 8 q (countCell q s n) := by
  let z:=Nat.mod (s+1) q
  have hz : z < q:=Nat.mod_lt _ qp
  rw [flag hn cap]
  by_cases keep : n=1 ∧ (s+1).Coprime LogShort.wheel
  · rw [ite_eq_left keep,one_mul]
    unfold packed word
    rw [sum_eq_single z]
    · rw [cell hn,ite_eq_left (by exact ⟨keep,rfl⟩),one_mul,←pow_mul]
      rw [Nat.mul_comm 8]
    · intro b hb ne
      have bad : ¬((n=1 ∧ (s+1).Coprime LogShort.wheel) ∧ Nat.mod (s+1) q=b) := fun v=>ne v.2.symm
      rw [cell hn,ite_eq_right bad,zero_mul]
    · intro bad; exact (bad (mem_range.mpr hz)).elim
  · rw [ite_eq_right keep,zero_mul]
    symm; apply sum_eq_zero
    intro b _
    rw [cell hn,ite_eq_right (fun h=>keep h.1),zero_mul]

theorem project_eq {q g : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (a : Block g f)
    (gap : ∀ i < 2^g, f (i+1)-f i ≤ 1) :
    project q a=packed (8*q) (2^g) (fun i=>packed 8 q (countCell q (f i) (f (i+1)-f i))) := by
  let n:=2^g
  let w:=8*q
  let p:=max 96 w
  let rem:=fun i=>Nat.mod (f i+1) q
  let addr:=fun i=>rem i*8
  let pay:=fun i=>payload a.width (f i) 0 (f (i+1)-f i)
  let out:=fun i=>pay i*2^(addr i)
  have qp : 0 < q := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have wp : 0 < w := Nat.mul_pos (by decide) qp
  have wp' : w ≤ p := le_max_right .. 
  have p96 : 96 ≤ p := le_max_left .. 
  have pp : 0 < p := wp.trans_le wp'
  have qmax : q ≤ 49 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have params : 2^40 ≤ q*SieveBank.mu q ∧ q*SieveBank.mu q ≤ 2^40+q ∧
      1000000001*q < 2^40 ∧ SieveBank.mu q ≤ 2^40 := by
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have input : a.edges+pattern 96 1 g=packed 96 n (fun i=>f i+1) := by
    rw [a.edges_eq,pattern_eq,pack_add]
  have residue : remainder q (SieveBank.mu q) (pattern 96 1 g) (a.edges+pattern 96 1 g)=packed 96 n rem := by
    rw [input,pat_eq 96 g (by decide)]
    apply next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i ≤ 1000000000:=a.bound i (by omega); omega
  have rl (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _=>(rl i).trans_le (qmax.trans (by decide))
  have rf' : Fits p n rem := fun i hi=>(rf i hi).trans_le (Nat.pow_le_pow_right (by decide) p96)
  have al (i : ℕ) : addr i < w := by
    change rem i*8 < 8*q
    rw [Nat.mul_comm 8 q]
    exact Nat.mul_lt_mul_of_pos_right (rl i) (by decide)
  have af : Fits p n addr := fun i _=>(al i).trans_le (wp'.trans (Nat.le_of_lt Nat.lt_two_pow_self))
  have sized (i : ℕ) (hi : i < n) : pay i ≤ 1 := by
    have e:=flag (s:=f i) (gap i hi) (a.span i hi)
    change payload a.width (f i) 0 (f (i+1)-f i) ≤ 1
    rw [e]; split <;> decide
  have fit (u : ℕ) (pos : 0 < u) : Fits u n pay := fun i hi=>
    (sized i hi).trans_lt (Nat.one_lt_two_pow_iff.mpr pos.ne')
  have ofit : Fits w n out := by
    intro i hi
    exact ((Nat.mul_le_mul_right (2^(addr i)) (sized i hi)).trans_eq (Nat.one_mul _)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (al i))
  have cnt (i : ℕ) : Nat.mod (addr i) (2^(Nat.log2 w+1))=addr i :=
    Nat.mod_eq_of_lt ((al i).trans Nat.lt_log2_self)
  have steps : Nat.log2 w+1 ≤ p := by
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have dataEq : a.data=packed a.width n pay := a.data_eq
  have first : resize g 96 p (packed 96 n rem) <<< 3=packed p n addr := by
    rw [resize_eq (by decide) g rem rf rf',Nat.shiftLeft_eq,pack_scale]
  have validMove : ∀ i < n, pay i*2^(Nat.mod (addr i) (2^(Nat.log2 w+1))) < 2^p := by
    intro i hi; rw [cnt]; exact (ofit i hi).trans_le (Nat.pow_le_pow_right (by decide) wp')
  have moved := (reach_eq pp addr af (Nat.log2 w+1) steps pay validMove).trans
    (pack_congr p n (fun i _=>by rw [cnt i]))
  rw [project]
  change resize g p w (reach p (pattern p 1 g)
    (resize g 96 p (remainder q (SieveBank.mu q) (pattern 96 1 g) (a.edges+pattern 96 1 g)) <<< 3)
    (Nat.log2 w+1) (resize g a.width p a.data))=_
  rw [residue,first,dataEq,resize_eq (by have:=a.minWidth; omega) g pay (fit _ (by have:=a.minWidth; omega)) (fit _ pp),
    pat_eq p g pp,moved]
  change resize g p w (packed p n out)=_
  rw [resize_eq pp g out (fun i hi=>(ofit i hi).trans_le (Nat.pow_le_pow_right (by decide) wp')) ofit]
  exact pack_congr w n (fun i hi=>row qp (gap i hi) (a.span i hi))

theorem same {q g : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (a : Block g f)
    (ok : atMostOne a=true) (cap : ncycles q a.width ≤ 256) : project q a=SharedBand.projected q a := by
  have h:=gaps_le_one a ok
  have qpos : 0 < q := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  exact (project_eq hm a h).trans
    (SharedBand.projected_eq hm a cap (fun i hi=>by have:=h i hi; omega)).symm

noncomputable def restore {q g : ℕ} {f : ℕ→ℕ} (F : ℕ→ℕ) (hm : HistBank.Good q) (a : Block g f)
    (ok : atMostOne a=true) (cap : ncycles q a.width ≤ 256) (v : Cache (F (project q a))) :
    Cache (F (SharedBand.projected q a)) :=
  ⟨v.val,v.property.trans (congrArg (fun z=>Nat.mul (F z) 1) (same hm a ok cap))⟩

end PrimePowerAP.SingleGap

namespace PrimePowerAP.SmallWindow
open SharedBand LaneTools WordOps SieveLanes RotateRows
def m32 (q : ℕ) : ℕ := if q=9 then 0x0 else if q=25 then 0x0 else if q=27 then 0x0 else 0x1ffff00000000000000000000000000000000000000000000000000000000ffffffff
def m16 (q : ℕ) : ℕ := if q=9 then 0x0 else if q=25 then 0x1ff0000000000000000000000000000ffff else if q=27 then 0x7ff0000000000000000000000000000ffff else 0x10000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff
def m8 (q : ℕ) : ℕ := if q=9 then 0x100000000000000ff else if q=25 then 0x100000000000000ff00000000000000ff00000000000000ff else if q=27 then 0x700000000000000ff00000000000000ff00000000000000ff else 0x100000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff
def m4 (q : ℕ) : ℕ := if q=9 then 0x10000000f0000000f else if q=25 then 0x10000000f0000000f0000000f0000000f0000000f0000000f else if q=27 then 0x70000000f0000000f0000000f0000000f0000000f0000000f else 0x10000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f
def m2 (q : ℕ) : ℕ := if q=9 then 0x10003000300030003 else if q=25 then 0x1000300030003000300030003000300030003000300030003 else if q=27 then 0x10003000300030003000300030003000300030003000300030003 else 0x1000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003
def m1 (q : ℕ) : ℕ := if q=9 then 0x10101010101010101 else if q=25 then 0x1010101010101010101010101010101010101010101010101 else if q=27 then 0x10101010101010101010101010101010101010101010101010101 else 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101

def applyStep (q op j value fieldMask : ℕ) :=
  if j<q then (value ||| (value <<< (7*j))) &&& (op*fieldMask) else value

def bits (q op value : ℕ) :=
  let u := applyStep q op 32 value (m32 q)
  let v := applyStep q op 16 u (m16 q)
  let w := applyStep q op 8 v (m8 q)
  let x := applyStep q op 4 w (m4 q)
  let y := applyStep q op 2 x (m2 q)
  applyStep q op 1 y (m1 q)

def project {g : ℕ} {f : ℕ→ℕ} (q : ℕ) (a : Block g f) :=
  let n:=1 <<< g
  let p:=8*q
  let op0:=ones 96 n
  let r:=remainder q (SieveBank.mu q) op0 (a.edges+op0)
  let o:=resize g 96 p r
  let flags:=resize g a.width p a.data
  load o fun org=>load (ones p n) fun op=>
    let row:=bits q op flags
    orbitReady p op org (Nat.log2 q+1) row

def cap {g : ℕ} {f : ℕ→ℕ} (q : ℕ) (a : Block g f) :=
  SieveBank.fitsBand g (q+49) (SieveBank.nextCuts g a.edges a.last-a.edges)

end PrimePowerAP.SmallWindow

namespace PrimePowerAP.SmallWindow
open Finset Packing WordOps LaneTools

def position (s v : ℕ) := 8*s*(v/s)+Nat.mod v s

abbrev Route (q k m j : ℕ) : Prop :=
  let p:=8*q
  let a:=position (2*k) j
  let b:=position k j
  a<p ∧ b<p ∧ m<2^p ∧
    (if k<q then
      ((b=a ∧ m.testBit a=true ∧ m.testBit (Nat.mod (a+7*k) p)=false) ∨
       (b=a+7*k ∧ m.testBit a=false ∧ m.testBit b=true))
     else b=a)

private theorem routes {q : ℕ} (hm : HistBank.Good q) : ∀ j : Fin q,
    Route q 32 (m32 q) j.val ∧ Route q 16 (m16 q) j.val ∧ Route q 8 (m8 q) j.val ∧
    Route q 4 (m4 q) j.val ∧ Route q 2 (m2 q) j.val ∧ Route q 1 (m1 q) j.val := by
  rcases hm with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem pick_power (m j : ℕ) : 2^j &&& m=if m.testBit j then 2^j else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases eqn : j=t
  · subst t
    cases h : m.testBit j <;> simp [h,Nat.testBit_two_pow]
  · cases h : m.testBit j <;> simp [h,Nat.testBit_two_pow,eqn]

private theorem masking {p n m : ℕ} (pp : 0<p) (sm : m<2^p) (i j : ℕ) :
    (ones p n*m).testBit (p*i+j)=
      (decide (i+j/p<n) && m.testBit (Nat.mod j p)) := by
  let a:=i+j/p
  let b:=Nat.mod j p
  have z : p*i+j=p*a+b := by
    dsimp [a,b]
    have e : p*(j/p)+Nat.mod j p=j := Nat.div_add_mod ..
    rw [Nat.mul_add]; omega
  rw [constant_eq _ _ _ pp,z]
  by_cases inside : a<n
  · have hb : b<p := Nat.mod_lt _ pp
    rw [word_testBit _ (fun _ _=>sm) inside hb]
    change m.testBit b=(decide (a<n) && m.testBit b)
    simp only [decide_eq_true inside,Bool.true_and]
  · have ge:=Nat.mul_le_mul_left p (Nat.le_of_not_gt inside)
    rw [high_bit _ (fun _ _=>sm) (by omega : p*n≤p*a+b)]
    simp [show ¬i+j/p<n from inside]

private theorem fullbit {p n m i j : ℕ} (pp : 0<p) (mm : m<2^p) (hi : i<n) (hj : j<p) :
    (ones p n*m).testBit (p*i+j)=m.testBit j := by
  rw [masking pp mm,Nat.div_eq_of_lt hj,Nat.add_zero,decide_eq_true hi,small_mod hj,Bool.true_and]

private theorem stage_power {q k m j n i : ℕ} (qp : 0<q) (hi : i<n) (h : Route q k m j) :
    applyStep q (ones (8*q) n) k (2^(8*q*i+position (2*k) j)) m=2^(8*q*i+position k j) := by
  let p:=8*q
  let a:=position (2*k) j
  let b:=position k j
  have pp : 0<p := by dsimp [p]; omega
  obtain ⟨ha,hb,mm,route⟩:=h
  change applyStep q (ones p n) k (2^(p*i+a)) m=2^(p*i+b)
  by_cases act : k<q
  · simp only [act,ite_true] at route
    rw [applyStep,if_pos act,Nat.shiftLeft_eq,←pow_add,Nat.add_assoc,Nat.and_or_distrib_right,pick_power,pick_power,
      fullbit pp mm hi ha]
    rcases route with ⟨same,keep,drop⟩|⟨same,drop,keep⟩
    · have off : (ones p n*m).testBit (p*i+(a+7*k))=false := by
        rw [masking pp mm,drop,Bool.and_false]
      simp only [off,keep,Bool.false_eq_true,ite_false,ite_true,Nat.or_zero]
      exact congrArg (fun t=>2^(p*i+t)) same.symm
    · have e : a+7*k=b := same.symm
      rw [e,fullbit pp mm hi hb,keep,drop]
      simp
  · simp only [act,ite_false] at route
    rw [applyStep,if_neg act]
    exact congrArg (fun t=>2^(p*i+t)) route.symm

theorem basis {q n i j : ℕ} (hm : HistBank.Good q) (hi : i<n) (hj : j<q) :
    bits q (ones (8*q) n) (2^(8*q*i+j))=2^(8*q*i+8*j) := by
  have qp : 0<q := by omega
  have small : j<64 := by rcases hm with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨a,b,c,d,e,f⟩:=routes hm ⟨j,hj⟩
  have first : position 64 j=j := by rw [position,Nat.div_eq_of_lt small,small_mod small]; omega
  have last : position 1 j=8*j := by
    have z : Nat.mod j 1=0 := Nat.mod_one _
    simp [position,z]
  rw [bits,←first,stage_power qp hi a,stage_power qp hi b,stage_power qp hi c,
    stage_power qp hi d,stage_power qp hi e,stage_power qp hi f,last,first]

private theorem left_or (u v s : ℕ) : (u ||| v) <<< s=(u <<< s) ||| (v <<< s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftLeft,Nat.testBit_or,Bool.and_or_distrib_left]

private theorem apply_or (q op k m u v : ℕ) :
    applyStep q op k (u ||| v) m=applyStep q op k u m ||| applyStep q op k v m := by
  by_cases h : k<q
  · simp only [applyStep,if_pos h,left_or]
    rw [show (u ||| v) ||| (u <<< (7*k) ||| (v <<< (7*k)))=
      (u ||| (u <<< (7*k))) ||| (v ||| (v <<< (7*k))) by ac_rfl,Nat.and_or_distrib_right]
  · simp [applyStep,h]

private theorem bits_or (q op u v : ℕ) : bits q op (u ||| v)=bits q op u ||| bits q op v := by
  simp only [bits,apply_or]

private theorem apply_zero (q op k m : ℕ) : applyStep q op k 0 m=0 := by
  by_cases h : k<q <;> simp [applyStep,h]

private theorem bits_zero (q op : ℕ) : bits q op 0=0 := by simp only [bits,apply_zero]

private theorem append {w k : ℕ} (f : ℕ→ℕ) (fit : Fits w k f) :
    packed w (k+1) f=packed w k f ||| (f k <<< (w*k)) := by
  have low:=packed_lt _ _ _ fit
  have plus : packed w k f+(f k <<< (w*k))=packed w k f ||| (f k <<< (w*k)) := by
    rw [show packed w k f+(f k <<< (w*k))=2^(w*k)*f k+packed w k f by rw [Nat.shiftLeft_eq]; ring]
    apply Nat.eq_of_testBit_eq
    intro j; rw [Nat.testBit_two_pow_mul_add _ low,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : j<w*k
    · simp [h,show ¬w*k≤j by omega]
    · have z := Nat.testBit_lt_two_pow (low.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w*k≤j)))
      simp [h,z,show w*k≤j by omega]
  apply Eq.trans _ plus
  simp only [packed,word,sum_range_succ,Nat.shiftLeft_eq,pow_mul]

theorem matrix {q n : ℕ} (hm : HistBank.Good q) (f : ℕ→ℕ→ℕ) (fit : ∀ i<n,Fits 1 q (f i)) :
    bits q (ones (8*q) n) (packed (8*q) n (fun i=>packed 1 q (f i)))=
      packed (8*q) n (fun i=>packed 8 q (f i)) := by
  let p:=8*q
  let op:=ones p n
  have wide (i : ℕ) (hi : i<n) : Fits 8 q (f i) := fun c hc=>(fit i hi c hc).trans_le (by decide)
  have row (i t : ℕ) (hi : i<n) (ht : t≤q) :
      bits q op ((packed 1 t (f i)) <<< (p*i))=(packed 8 t (f i)) <<< (p*i) := by
    induction t with
    | zero => simp [packed,word,bits_zero]
    | succ t ih =>
      rw [append _ (fun c hc=>fit i hi c (by omega)),append _ (fun c hc=>wide i hi c (by omega)),
        left_or,left_or,bits_or,ih (by omega)]
      apply congrArg (fun x=>(packed 8 t (f i) <<< (p*i)) ||| x)
      have bound : f i t<2 := fit i hi t (by omega)
      rcases (show f i t=0 ∨ f i t=1 by omega) with hu|hu
      · simp [hu,bits_zero]
      · simpa only [hu,Nat.one_mul,Nat.one_shiftLeft,Nat.shiftLeft_eq,←pow_add,Nat.add_comm t (p*i),
          Nat.add_comm (8*t) (p*i)] using basis (n:=n) (i:=i) (j:=t) hm hi (by omega)
  have low (i : ℕ) (hi : i<n) : packed 1 q (f i)<2^p :=
    (packed_lt 1 q _ (fit i hi)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega))
  have out (i : ℕ) (hi : i<n) : packed 8 q (f i)<2^p := packed_lt 8 q _ (wide i hi)
  have all (t : ℕ) (cap : t≤n) :
      bits q op (packed p t (fun i=>packed 1 q (f i)))=packed p t (fun i=>packed 8 q (f i)) := by
    induction t with
    | zero => simp [packed,word,bits_zero]
    | succ t ih =>
      rw [append _ (fun i hi=>low i (by omega)),append _ (fun i hi=>out i (by omega)),
        bits_or,ih (by omega),row t q (by omega) le_rfl]
  exact all n le_rfl

end PrimePowerAP.SmallWindow

namespace PrimePowerAP.SmallWindow
open Finset Packing WordOps LaneTools SieveLanes BinWindows HistSieve SharedBand

private theorem cap_le {q g : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (a : Block g f)
    (ok : cap q a=true) : ∀ i<2^g, f (i+1)-f i≤q := by
  let n:=2^g
  let gap:=fun i=>f (i+1)-f i
  have delta:=SingleGap.gap_word a
  have ql : q≤49 := by rcases hm with rfl|rfl|rfl|rfl <;> decide
  change SieveBank.fitsBand g (q+49) (SieveBank.nextCuts g a.edges a.last-a.edges)=true at ok
  rw [delta] at ok
  simp only [SieveBank.fitsBand,Nat.one_shiftLeft,beq_iff_eq,Nat.add_sub_cancel] at ok
  change (ones 96 n*2^95+ones 96 n*q-packed 96 n gap) &&& _=_ at ok
  rw [constant_eq 96 n q (by decide)] at ok
  intro i hi
  exact tagged_le (by decide : 0<96) gap (fun _=>q)
    (fun j hj=>(Nat.sub_le ..).trans_lt ((a.bound (j+1) (by omega)).trans_lt (by decide)))
    (fun _ _=>ql.trans_lt (by decide)) ok hi

def digit (v j : ℕ) := indicator (v.testBit j)

private theorem digit_fit (v q : ℕ) : Fits 1 q (digit v) := by
  intro j _
  unfold digit indicator
  split <;> decide

private theorem binary {q v : ℕ} (fit : v<2^q) : packed 1 q (digit v)=v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<q
  · have eqn:=word_testBit (digit v) (digit_fit v q) hj (by decide : 0<1)
    simp only [Nat.one_mul,Nat.add_zero] at eqn
    rw [eqn]
    cases e : v.testBit j <;> simp [digit,indicator,e]
  · have bound := packed_lt 1 q _ (digit_fit v q)
    rw [Nat.one_mul] at bound
    have pow:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : q≤j)
    rw [Nat.testBit_lt_two_pow (bound.trans_le pow),Nat.testBit_lt_two_pow (fit.trans_le pow)]

private theorem residue_index {q : ℕ} (hm : HistBank.Good q) :
    ∀ j : Fin q, residue q (Nat.mod (j.val+1) q)=j.val := by
  rcases hm with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem one_window (q j v : ℕ) : window q 1 j v=digit v j := by
  rw [window,card_filter,sum_range_one]
  cases h : v.testBit j <;> simp [window,digit,indicator,h]

private theorem assign {q w s d j : ℕ} (hm : HistBank.Good q) (qp : 0<q) (hj : j<q)
    (len : d≤q) (wide : d+49≤w) :
    digit (payload w s 0 d) j=countCell q s d (Nat.mod ((s+1)+j) q) := by
  have actual:=RotateRows.window_at (s:=s) (b:=1) (a:=Nat.mod (j+1) q) qp (by omega) wide
  rw [residue_index hm ⟨j,hj⟩,one_window] at actual
  have e : Nat.mod (s+Nat.mod (j+1) q) q=Nat.mod (s+(j+1)) q := Nat.add_mod_mod ..
  simpa only [e,show s+(j+1)=s+1+j by omega] using actual

theorem project_eq {q g : ℕ} {f : ℕ→ℕ} (hm : HistBank.Good q) (a : Block g f) (checked : cap q a=true) :
    project q a=packed (8*q) (2^g) (fun i=>packed 8 q (countCell q (f i) (f (i+1)-f i))) := by
  let n:=2^g
  let p:=8*q
  let gap:=fun i=>f (i+1)-f i
  let pay:=fun i=>payload a.width (f i) 0 (gap i)
  let rem:=fun i=>Nat.mod (f i+1) q
  let flags:=fun i=>digit (pay i)
  have ql : 0<q ∧ q≤49 := by rcases hm with rfl|rfl|rfl|rfl <;> decide
  have qp:=ql.1
  have pp : 0<p := by dsimp [p]; omega
  have l:=cap_le hm a checked
  have width:=a.minWidth
  have small (i : ℕ) (hi : i<n) : pay i<2^q :=
    (payload_lt (Nat.zero_le _) (a.span i hi)).trans_le (Nat.pow_le_pow_right (by decide) (l i hi))
  have input_fit : Fits a.width n pay := fun i hi=>payload_fit (Nat.zero_le _)
    (by have:=a.span i hi; dsimp [gap]; omega)
  have out_fit : Fits p n pay := fun i hi=>(small i hi).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega))
  have ro (i : ℕ) : rem i<q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _=>(ro i).trans_le (ql.2.trans (by decide))
  have rp : Fits p n rem := fun i _=>(ro i).trans_le ((Nat.lt_two_pow_self (n:=q)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega : q≤p)))
  have params : 2^40≤q*SieveBank.mu q ∧ q*SieveBank.mu q≤2^40+q ∧
      1000000001*q<2^40 ∧ SieveBank.mu q≤2^40 := by rcases hm with rfl|rfl|rfl|rfl <;> decide
  have inc : a.edges+ones 96 n=packed 96 n (fun i=>f i+1) := by
    rw [a.edges_eq,ones_eq _ _ (by decide),pack_add]
  have addr : remainder q (SieveBank.mu q) (ones 96 n) (a.edges+ones 96 n)=packed 96 n rem := by
    rw [inc]
    apply SingleGap.next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i≤1000000000:=a.bound i hi.le; omega
  have lift : packed p n pay=packed p n (fun i=>packed 1 q (flags i)) :=
    pack_congr _ _ (fun i hi=>(binary (small i hi)).symm)
  have vf : ∀ i<n,Fits 1 q (flags i) := fun i _=>digit_fit (pay i) q
  have wide : ∀ i<n,Fits 8 q (flags i) := fun i hi c hc=>(vf i hi c hc).trans_le (by decide)
  have rot:=RotateRows.orbit_eq qp rem (fun i _=>ro i) (Nat.log2 q+1) (by have:=Nat.log2_le_self q; omega)
    (fun t ht=>(Nat.pow_le_pow_right (by decide : 0<2) (by omega : t≤Nat.log2 q)).trans
      (Nat.log2_self_le qp.ne')) flags wide
  have answer (i c : ℕ) (hi : i<n) (hc : c<q) :
      RotateRows.cycle q (Nat.mod (rem i) (2^(Nat.log2 q+1))) (flags i) c=countCell q (f i) (gap i) c := by
    rw [small_mod ((ro i).trans Nat.lt_log2_self),RotateRows.cycle]
    exact (assign hm qp (Nat.mod_lt _ qp) (l i hi) (a.span i hi)).trans
      (congrArg (countCell q (f i) (gap i)) (RotateRows.absolute_class qp hc (f i+1)))
  simp only [project,Nat.one_shiftLeft,RotateRows.load_eq,RotateRows.forced_eq]
  rw [addr,a.data_eq,RotateRows.resize_eq (by decide : 0<96) g rem rf rp,
    RotateRows.resize_eq (by omega : 0<a.width) g pay input_fit out_fit,lift,matrix hm flags vf,rot]
  exact pack_congr _ _ (fun i hi=>pack_congr _ _ (fun c hc=>answer i c hi hc))

noncomputable def restore {q g : ℕ} {f : ℕ→ℕ} (F : ℕ→ℕ) (hm : HistBank.Good q) (a : Block g f)
    (checked : cap q a=true) (hc : ncycles q a.width≤256) (v : Cache (F (project q a))) :
    Cache (F (SharedBand.projected q a)) := by
  have qp : 0<q := by rcases hm with rfl|rfl|rfl|rfl <;> decide
  have ok:=cap_le hm a checked
  have same:=(project_eq hm a checked).trans
    (SharedBand.projected_eq hm a hc (fun i hi=>by have:=ok i hi; omega)).symm
  exact ⟨v.val,v.property.trans (congrArg (fun x=>Nat.mul (F x) 1) same)⟩

end PrimePowerAP.SmallWindow

namespace PrimePowerAP.SingleFlag
open WordOps LaneTools SieveLanes SharedBand

def tags (mask32 raised start x : ℕ) : List Divisor→ℕ
  | [] => start
  | t::ts =>
    let r := x-t.p*(((x*t.m) >>> 40) &&& mask32)
    (r+raised) &&& tags mask32 raised start x ts

def evaluate (g w edges last : ℕ) :=
  let op := pattern 96 1 g
  let top := op <<< 6
  let selected := tags (wideMask op 32) (top-op) top (edges+op) divisors
  let gaps := SieveBank.nextCuts g edges last-edges
  SingleGap.resize g 96 w ((selected >>> 6) &&& gaps)


private theorem bit_six : ∀ r : Fin 49, (r.val+63) &&& 64=if r.val=0 then 0 else 64 := by decide +kernel

private def live (x : ℕ) (ts : List Divisor) := if x.Coprime (ts.map Divisor.p).prod then 1 else 0

private theorem live_le (x : ℕ) (ts : List Divisor) : live x ts ≤ 1 := by
  unfold live; split <;> decide

private theorem tags_eq {n : ℕ} (f : ℕ→ℕ) (bound : ∀ i < n, f i ≤ 1000000001) (ts : List Divisor) :
    tags (wideMask (ones 96 n) 32) ((ones 96 n <<< 6)-ones 96 n) (ones 96 n <<< 6) (packed 96 n f) ts =
      packed 96 n (fun i=>live (f i) ts*64) := by
  have top : ones 96 n <<< 6=packed 96 n (fun _=>64) := by
    rw [Nat.shiftLeft_eq]; exact constant_eq 96 n 64 (by decide)
  have raised : (ones 96 n <<< 6)-ones 96 n=packed 96 n (fun _=>63) := by
    change wideMask (ones 96 n) 6=_
    rw [wideMask_eq]; exact constant_eq 96 n 63 (by decide)
  induction ts with
  | nil => simpa [tags,live] using top
  | cons t ts ih =>
    let rem:=fun i=>Nat.mod (f i) t.p
    have sm : 1000000001*t.p < 2^40 := (Nat.mul_le_mul_left _ t.cert.cap).trans_lt (by decide)
    have rword := SingleGap.next_remainder t.cert.prime.pos t.cert.down t.cert.up sm t.cert.bound f bound
    change (remainder t.p t.m (ones 96 n) (packed 96 n f)+((ones 96 n <<< 6)-ones 96 n)) &&&
      tags (wideMask (ones 96 n) 32) ((ones 96 n <<< 6)-ones 96 n) (ones 96 n <<< 6) (packed 96 n f) ts=_
    have rr (i : ℕ) : rem i < 49 := (Nat.mod_lt _ t.cert.prime.pos).trans_le t.cert.cap
    have ff : Fits 96 n (fun i=>rem i+63) := fun i _=>by
      change rem i+63 < 2^96
      have:=rr i; omega
    have ft : Fits 96 n (fun i=>live (f i) ts*64) := fun i _=>
      (Nat.mul_le_mul_right 64 (live_le _ _)).trans_lt (by decide)
    rw [ih,rword,raised,pack_add,word_and (by decide : 0 < 96) _ _ ff ft]
    apply pack_congr
    intro i _
    have hit := bit_six ⟨rem i,rr i⟩
    have cp : (f i).Coprime t.p ↔ ¬t.p ∣ f i := Nat.coprime_comm.trans t.cert.prime.coprime_iff_not_dvd
    change (rem i+63) &&& (live (f i) ts*64)=live (f i) (t::ts)*64
    have both : (f i).Coprime ((t::ts).map Divisor.p).prod ↔
        ¬t.p ∣ f i ∧ (f i).Coprime (ts.map Divisor.p).prod := by
      simp only [List.map_cons,List.prod_cons,Nat.coprime_mul_iff_right,cp]
    by_cases tail : (f i).Coprime (ts.map Divisor.p).prod
    · have rest : live (f i) ts=1 := ite_eq_left tail
      rw [rest,Nat.one_mul,hit]
      by_cases dv : t.p ∣ f i
      · have hz : rem i=0 := Nat.mod_eq_zero_of_dvd dv
        have endTag : live (f i) (t::ts)=0 := ite_eq_right (fun k=>(both.mp k).1 dv)
        rw [ite_eq_left hz,endTag,Nat.zero_mul]
      · have nz : rem i≠0 := fun h=>dv (Nat.dvd_of_mod_eq_zero h)
        have endTag : live (f i) (t::ts)=1 := ite_eq_left (both.mpr ⟨dv,tail⟩)
        rw [ite_eq_right nz,endTag,Nat.one_mul]
    · have rest : live (f i) ts=0 := ite_eq_right tail
      have endTag : live (f i) (t::ts)=0 := ite_eq_right (fun k=>tail (both.mp k).2)
      rw [rest,endTag,Nat.zero_mul,Nat.and_zero]

private theorem masked_flag (n : ℕ) (good : Prop) [Decidable good] (h : n ≤ 1) :
    ((if good then 1 else 0 : ℕ) &&& n)=if n=1 ∧ good then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl|rfl <;> by_cases hg : good <;> simp [hg]

private theorem wheel (x : ℕ) : x.Coprime (divisors.map Divisor.p).prod ↔ x.Coprime LogShort.wheel :=
  ⟨fun good=>(good.pow_right 3).coprime_dvd_right (by decide),fun good=>good.coprime_dvd_right (by decide)⟩

theorem evaluate_eq {g : ℕ} {f : ℕ→ℕ} (a : Block g f) (ok : SingleGap.atMostOne a=true) :
    evaluate g a.width a.edges a.last=a.data := by
  let n:=2^g
  let x:=fun i=>f i+1
  let gap:=fun i=>f (i+1)-f i
  let val:=fun i=>live (x i) divisors
  have small (i : ℕ) (hi : i < n) : x i ≤ 1000000001 := by
    have h : f i ≤ 1000000000:=a.bound i (by omega)
    unfold x; omega
  have plus : a.edges+pattern 96 1 g=packed 96 n x := by
    rw [a.edges_eq,pattern_eq,pack_add]
  have selected :
      tags (wideMask (pattern 96 1 g) 32) ((pattern 96 1 g <<< 6)-pattern 96 1 g) (pattern 96 1 g <<< 6)
        (a.edges+pattern 96 1 g) divisors=packed 96 n val <<< 6 := by
    rw [plus,SingleGap.pat_eq 96 g (by decide),tags_eq x small,Nat.shiftLeft_eq,pack_scale]
  have right (z : ℕ) : (z <<< 6) >>> 6=z := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (by decide)]
  have dw : SieveBank.nextCuts g a.edges a.last-a.edges=packed 96 n gap := SingleGap.gap_word a
  have gs := SingleGap.gaps_le_one a ok
  have fg : Fits 96 n gap := fun i hi=>(gs i hi).trans_lt (by decide)
  have fw : Fits a.width n gap := fun i hi=>(fg i hi).trans_le (Nat.pow_le_pow_right (by decide) a.minWidth)
  have fv : Fits 96 n val := fun i _=>(live_le _ _).trans_lt (by decide)
  rw [evaluate,selected,right,dw,word_and (by decide : 0 < 96) val gap fv fg,
    SingleGap.resize_eq (by decide : 0 < 96) g _
      (fun i hi=>Nat.and_le_right.trans_lt (fg i hi)) (fun i hi=>Nat.and_le_right.trans_lt (fw i hi)),a.data_eq]
  apply pack_congr
  intro i hi
  rw [SingleGap.flag (gs i hi) (a.span i hi)]
  change (if (f i+1).Coprime (divisors.map Divisor.p).prod then 1 else 0) &&& gap i=
    if gap i=1 ∧ (f i+1).Coprime LogShort.wheel then 1 else 0
  have tag (z : ℕ) : (if z.Coprime (divisors.map Divisor.p).prod then (1:ℕ) else 0)=
      (if z.Coprime LogShort.wheel then 1 else 0) := by
    by_cases good : z.Coprime LogShort.wheel
    · rw [ite_eq_left ((wheel z).mpr good),ite_eq_left good]
    · rw [ite_eq_right (fun h=>good ((wheel z).mp h)),ite_eq_right good]
  rw [tag]
  exact masked_flag (gap i) ((f i+1).Coprime LogShort.wheel) (gs i hi)

def edgeCheck (g edges last : ℕ) :=
  let d:=SieveBank.nextCuts g edges last-edges
  Nat.beq (d &&& pattern 96 1 g) d

noncomputable def restore {q k t : ℕ} (hm : HistBank.Good q) (src : FineGeometry.Source q)
    (ec : Cache (FineGeometry.collect src k t).2) (ok : valid src k t ec.val=true)
    (one : edgeCheck (8+k) ec.val (endValue src k t)=true)
    (vc : Cache (evaluate (8+k) (wordWidth q (endValue src k t)) ec.val (endValue src k t))) :
    Cache (flagWord (8+k) (wordWidth q (endValue src k t)) ec.val (endValue src k t)) := by
  let a:=input hm src ec ⟨_,(Nat.mul_one _).symm⟩ ok
  have checked : SingleGap.atMostOne a=true := one
  have eqn : evaluate (8+k) (wordWidth q (endValue src k t)) ec.val (endValue src k t)=
      flagWord (8+k) (wordWidth q (endValue src k t)) ec.val (endValue src k t) := evaluate_eq a checked
  exact ⟨vc.val,vc.property.trans (congrArg (fun v=>Nat.mul v 1) eqn)⟩

end PrimePowerAP.SingleFlag

namespace PrimePowerAP.SinglePair
open Packing WordOps LaneTools SieveLanes SharedBand

def merge (g w x : ℕ) :=
  let b := pattern (2*w) 1 g
  (x &&& b)+((x >>> w) &&& b)

private theorem lanes {w : ℕ} (hw : 0<w) (g : ℕ) (v : ℕ→ℕ)
    (sm : ∀ i<2*2^g,v i≤1) :
    merge g w (packed w (2*2^g) v)=packed (2*w) (2^g) (fun i=>v (2*i)+v (2*i+1)) := by
  let n := 2^g
  let b := fun i=>v (2*i)+v (2*i+1)*2^w
  have low (i : ℕ) (hi : i<n) := sm (2*i) (by change 2*i<2*n; omega)
  have high (i : ℕ) (hi : i<n) := sm (2*i+1) (by change 2*i+1<2*n; omega)
  have o : 1<2^w := Nat.one_lt_two_pow_iff.mpr hw.ne'
  have ff : Fits (2*w) n b := fun i hi=>pair_bound (le_refl w) ((low i hi).trans_lt o) ((high i hi).trans_lt o)
  have pat : pattern (2*w) 1 g=mask (2*w) n 1 := by
    rw [pattern_eq,mask_eq _ _ _ (by omega)];rfl
  rw [pairs w (2^g) v,merge,pat]
  change slice (2*w) n 0 1 (packed (2*w) n b)+slice (2*w) n w 1 (packed (2*w) n b)=_
  rw [slice_eq (by omega) 0 1 b ff (by omega),slice_eq (by omega) w 1 b ff (by omega),pack_add]
  apply pack_congr
  intro i hi
  have e : 2^w=2*(2^(w-1)) := by
    conv_lhs => rw [show w=(w-1)+1 by omega,pow_succ,Nat.mul_comm]
  have a : Nat.mod (b i) 2=v (2*i) := by
    dsimp only [b];rw [e,show v (2*i+1)*(2*2^(w-1))=(v (2*i+1)*2^(w-1))*2 by ring,
      LaneTools.add_right_mod]
    exact LaneTools.small_mod (by have h:=low i hi;omega)
  have z : (b i) >>> w=v (2*i+1) := by
    dsimp only [b];rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt ((low i hi).trans_lt o),Nat.zero_add]
  simp only [Nat.shiftRight_zero,pow_one,a,z,LaneTools.small_mod (by have h:=high i hi;omega : v (2*i+1)<2)]

theorem merge_eq {g : ℕ} {f : ℕ→ℕ} (a : Block (g+1) f) (ok : SingleGap.atMostOne (coarsen a)=true) :
    merge g a.width a.data=(coarsen a).data := by
  let n:=2^g
  let w:=a.width
  have dim : 2^(g+1)=2*n := pow_succ' ..
  have wp : 0<w := by have := a.minWidth;dsimp only [w];omega
  let u := fun i => f (2*i+1)-f (2*i)
  let v := fun i => f (2*i+2)-f (2*i+1)
  let h := fun i => payload w (f i) 0 (f (i+1)-f i)
  have low (i : ℕ) (hi : i<n) : 2*i<2^(g+1) := by rw [dim];omega
  have high (i : ℕ) (hi : i<n) : 2*i+1<2^(g+1) := by rw [dim];omega
  have ueq (i : ℕ) (hi : i<n) : f (2*i)+u i=f (2*i+1) := Nat.add_sub_of_le (a.monotone _ (low i hi))
  have veq (i : ℕ) (hi : i<n) : f (2*i+1)+v i=f (2*i+2) := Nat.add_sub_of_le (a.monotone _ (high i hi))
  have split (i : ℕ) (hi : i<n) : f (2*(i+1))-f (2*i)=u i+v i := by
    rw [show 2*(i+1)=2*i+2 by omega]; have := ueq i hi;have := veq i hi;omega
  have one (i : ℕ) (hi : i<n) : u i+v i≤1 := (split i hi) ▸ SingleGap.gaps_le_one (coarsen a) ok i hi
  have capU (i : ℕ) (hi : i<n) : u i+49≤w := a.span _ (low i hi)
  have capV (i : ℕ) (hi : i<n) : v i+49≤w := a.span _ (high i hi)
  have small (i : ℕ) (hi : i<2*n) : h i≤1 := by
    let j:=i/2
    have ji : j<n := by dsimp [j];omega
    have n1:=one j ji
    have hit : f (i+1)-f i≤1 := by
      rcases (by dsimp [j];omega : i=2*j ∨ i=2*j+1) with e|e
      · rw [e];change u j≤1;omega
      · rw [e];change v j≤1;omega
    dsimp [h];rw [SingleGap.flag hit (a.span i (dim ▸ hi))];split <;> decide
  have merged:=lanes wp g h small
  have src:=a.data_eq
  change a.data=packed w (2^(g+1)) h at src
  rw [dim] at src
  have dst:=(coarsen a).data_eq
  change (coarsen a).data=packed (2*w) n (fun i => payload (2*w) (f (2*i)) 0 (f (2*(i+1))-f (2*i))) at dst
  rw [src,merged,dst]
  apply pack_congr
  intro i hi
  have total:=one i hi;have l:=capU i hi;have r:=capV i hi
  rw [split i hi]
  change payload w (f (2*i)) 0 (u i)+payload w (f (2*i+1)) 0 (v i)=_
  rw [SingleGap.flag (by omega) l,SingleGap.flag (by omega) r,SingleGap.flag total (by omega)]
  rcases (by omega : u i=0 ∨ v i=0) with e|e
  · have eqn:=ueq i hi;rw [e,Nat.add_zero] at eqn
    simp [e,eqn]
  · simp [e]

noncomputable def restore {g : ℕ} {f : ℕ→ℕ} (a : Block (g+1) f) (ok : SingleGap.atMostOne (coarsen a)=true)
    (v : Cache (merge g a.width a.data)) : Cache (coarsen a).data :=
  ⟨v.val,v.property.trans (congrArg (fun x => Nat.mul x 1) (merge_eq a ok))⟩

def edgeCheck (g e last : ℕ) :=
  let d:=SieveBank.nextCuts g e last-e
  Nat.beq (d &&& pattern 96 1 g) d

noncomputable def cached {g : ℕ} {f : ℕ→ℕ} (a : Block (g+1) f) (edges : Cache (coarsen a).edges)
    (ok : edgeCheck g edges.val a.last=true) (v : Cache (merge g a.width a.data)) : Cache (coarsen a).data := by
  apply restore a _ v
  rw [value edges] at ok
  exact ok

end PrimePowerAP.SinglePair

namespace PrimePowerAP.CommonBands
open FineGeometry SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34544k4 : Cache ((collect FineGeometry.Nine.source 4 34544).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34544k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34544)) eb34544k4.val (endValue FineGeometry.Nine.source 4 34544)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34544k4 := input (q:=9) (k:=4) (t:=34544) (by decide) FineGeometry.Nine.source eb34544k4 vb34544k4 (by decide +kernel)
private noncomputable abbrev originalhb34544k4 := coarsen b34544k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34544k4 : Cache (originalhb34544k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34544k4 : Cache (originalhb34544k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34544k4 := memo originalhb34544k4 ehb34544k4 vhb34544k4
private noncomputable abbrev originalub34544k4 := coarsen hb34544k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34544k4 : Cache (originalub34544k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34544k4 : Cache (originalub34544k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34544k4 := memo originalub34544k4 eub34544k4 vub34544k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34560k4 : Cache ((collect FineGeometry.Nine.source 4 34560).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34560k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34560)) eb34560k4.val (endValue FineGeometry.Nine.source 4 34560)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34560k4 := input (q:=9) (k:=4) (t:=34560) (by decide) FineGeometry.Nine.source eb34560k4 vb34560k4 (by decide +kernel)
private noncomputable abbrev originalhb34560k4 := coarsen b34560k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34560k4 : Cache (originalhb34560k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34560k4 : Cache (originalhb34560k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34560k4 := memo originalhb34560k4 ehb34560k4 vhb34560k4
private noncomputable abbrev originalub34560k4 := coarsen hb34560k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34560k4 : Cache (originalub34560k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34560k4 : Cache (originalub34560k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34560k4 := memo originalub34560k4 eub34560k4 vub34560k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34576k4 : Cache ((collect FineGeometry.Nine.source 4 34576).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34576k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34576)) eb34576k4.val (endValue FineGeometry.Nine.source 4 34576)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34576k4 := input (q:=9) (k:=4) (t:=34576) (by decide) FineGeometry.Nine.source eb34576k4 vb34576k4 (by decide +kernel)
private noncomputable abbrev originalhb34576k4 := coarsen b34576k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34576k4 : Cache (originalhb34576k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34576k4 : Cache (originalhb34576k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34576k4 := memo originalhb34576k4 ehb34576k4 vhb34576k4
private noncomputable abbrev originalub34576k4 := coarsen hb34576k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34576k4 : Cache (originalub34576k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34576k4 : Cache (originalub34576k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34576k4 := memo originalub34576k4 eub34576k4 vub34576k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34592k4 : Cache ((collect FineGeometry.Nine.source 4 34592).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34592k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34592)) eb34592k4.val (endValue FineGeometry.Nine.source 4 34592)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34592k4 := input (q:=9) (k:=4) (t:=34592) (by decide) FineGeometry.Nine.source eb34592k4 vb34592k4 (by decide +kernel)
private noncomputable abbrev originalhb34592k4 := coarsen b34592k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34592k4 : Cache (originalhb34592k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34592k4 : Cache (originalhb34592k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34592k4 := memo originalhb34592k4 ehb34592k4 vhb34592k4
private noncomputable abbrev originalub34592k4 := coarsen hb34592k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34592k4 : Cache (originalub34592k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34592k4 : Cache (originalub34592k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34592k4 := memo originalub34592k4 eub34592k4 vub34592k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34608k4 : Cache ((collect FineGeometry.Nine.source 4 34608).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34608k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34608)) eb34608k4.val (endValue FineGeometry.Nine.source 4 34608)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34608k4 := input (q:=9) (k:=4) (t:=34608) (by decide) FineGeometry.Nine.source eb34608k4 vb34608k4 (by decide +kernel)
private noncomputable abbrev originalhb34608k4 := coarsen b34608k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34608k4 : Cache (originalhb34608k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34608k4 : Cache (originalhb34608k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34608k4 := memo originalhb34608k4 ehb34608k4 vhb34608k4
private noncomputable abbrev originalub34608k4 := coarsen hb34608k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34608k4 : Cache (originalub34608k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34608k4 : Cache (originalub34608k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34608k4 := memo originalub34608k4 eub34608k4 vub34608k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34624k4 : Cache ((collect FineGeometry.Nine.source 4 34624).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34624k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34624)) eb34624k4.val (endValue FineGeometry.Nine.source 4 34624)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34624k4 := input (q:=9) (k:=4) (t:=34624) (by decide) FineGeometry.Nine.source eb34624k4 vb34624k4 (by decide +kernel)
private noncomputable abbrev originalhb34624k4 := coarsen b34624k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34624k4 : Cache (originalhb34624k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34624k4 : Cache (originalhb34624k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34624k4 := memo originalhb34624k4 ehb34624k4 vhb34624k4
private noncomputable abbrev originalub34624k4 := coarsen hb34624k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34624k4 : Cache (originalub34624k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34624k4 : Cache (originalub34624k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34624k4 := memo originalub34624k4 eub34624k4 vub34624k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34640k4 : Cache ((collect FineGeometry.Nine.source 4 34640).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34640k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34640)) eb34640k4.val (endValue FineGeometry.Nine.source 4 34640)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34640k4 := input (q:=9) (k:=4) (t:=34640) (by decide) FineGeometry.Nine.source eb34640k4 vb34640k4 (by decide +kernel)
private noncomputable abbrev originalhb34640k4 := coarsen b34640k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34640k4 : Cache (originalhb34640k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34640k4 : Cache (originalhb34640k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34640k4 := memo originalhb34640k4 ehb34640k4 vhb34640k4
private noncomputable abbrev originalub34640k4 := coarsen hb34640k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34640k4 : Cache (originalub34640k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34640k4 : Cache (originalub34640k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34640k4 := memo originalub34640k4 eub34640k4 vub34640k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34656k4 : Cache ((collect FineGeometry.Nine.source 4 34656).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34656k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34656)) eb34656k4.val (endValue FineGeometry.Nine.source 4 34656)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34656k4 := input (q:=9) (k:=4) (t:=34656) (by decide) FineGeometry.Nine.source eb34656k4 vb34656k4 (by decide +kernel)
private noncomputable abbrev originalhb34656k4 := coarsen b34656k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34656k4 : Cache (originalhb34656k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34656k4 : Cache (originalhb34656k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34656k4 := memo originalhb34656k4 ehb34656k4 vhb34656k4
private noncomputable abbrev originalub34656k4 := coarsen hb34656k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34656k4 : Cache (originalub34656k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34656k4 : Cache (originalub34656k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34656k4 := memo originalub34656k4 eub34656k4 vub34656k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34672k4 : Cache ((collect FineGeometry.Nine.source 4 34672).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34672k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34672)) eb34672k4.val (endValue FineGeometry.Nine.source 4 34672)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34672k4 := input (q:=9) (k:=4) (t:=34672) (by decide) FineGeometry.Nine.source eb34672k4 vb34672k4 (by decide +kernel)
private noncomputable abbrev originalhb34672k4 := coarsen b34672k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34672k4 : Cache (originalhb34672k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34672k4 : Cache (originalhb34672k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34672k4 := memo originalhb34672k4 ehb34672k4 vhb34672k4
private noncomputable abbrev originalub34672k4 := coarsen hb34672k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34672k4 : Cache (originalub34672k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34672k4 : Cache (originalub34672k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34672k4 := memo originalub34672k4 eub34672k4 vub34672k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34688k4 : Cache ((collect FineGeometry.Nine.source 4 34688).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34688k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34688)) eb34688k4.val (endValue FineGeometry.Nine.source 4 34688)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34688k4 := input (q:=9) (k:=4) (t:=34688) (by decide) FineGeometry.Nine.source eb34688k4 vb34688k4 (by decide +kernel)
private noncomputable abbrev originalhb34688k4 := coarsen b34688k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34688k4 : Cache (originalhb34688k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34688k4 : Cache (originalhb34688k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34688k4 := memo originalhb34688k4 ehb34688k4 vhb34688k4
private noncomputable abbrev originalub34688k4 := coarsen hb34688k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34688k4 : Cache (originalub34688k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34688k4 : Cache (originalub34688k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34688k4 := memo originalub34688k4 eub34688k4 vub34688k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34704k4 : Cache ((collect FineGeometry.Nine.source 4 34704).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34704k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34704)) eb34704k4.val (endValue FineGeometry.Nine.source 4 34704)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34704k4 := input (q:=9) (k:=4) (t:=34704) (by decide) FineGeometry.Nine.source eb34704k4 vb34704k4 (by decide +kernel)
private noncomputable abbrev originalhb34704k4 := coarsen b34704k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34704k4 : Cache (originalhb34704k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34704k4 : Cache (originalhb34704k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34704k4 := memo originalhb34704k4 ehb34704k4 vhb34704k4
private noncomputable abbrev originalub34704k4 := coarsen hb34704k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34704k4 : Cache (originalub34704k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34704k4 : Cache (originalub34704k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34704k4 := memo originalub34704k4 eub34704k4 vub34704k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34720k4 : Cache ((collect FineGeometry.Nine.source 4 34720).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34720k4 : Cache (flagWord (8+4) (wordWidth 9 (endValue FineGeometry.Nine.source 4 34720)) eb34720k4.val (endValue FineGeometry.Nine.source 4 34720)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34720k4 := input (q:=9) (k:=4) (t:=34720) (by decide) FineGeometry.Nine.source eb34720k4 vb34720k4 (by decide +kernel)
private noncomputable abbrev originalhb34720k4 := coarsen b34720k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34720k4 : Cache (originalhb34720k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34720k4 : Cache (originalhb34720k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34720k4 := memo originalhb34720k4 ehb34720k4 vhb34720k4
private noncomputable abbrev originalub34720k4 := coarsen hb34720k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34720k4 : Cache (originalub34720k4.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34720k4 : Cache (originalub34720k4.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34720k4 := memo originalub34720k4 eub34720k4 vub34720k4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb34736k2 : Cache ((collect FineGeometry.Nine.source 2 34736).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb34736k2 : Cache (flagWord (8+2) (wordWidth 9 (endValue FineGeometry.Nine.source 2 34736)) eb34736k2.val (endValue FineGeometry.Nine.source 2 34736)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b34736k2 := input (q:=9) (k:=2) (t:=34736) (by decide) FineGeometry.Nine.source eb34736k2 vb34736k2 (by decide +kernel)
private noncomputable abbrev originalhb34736k2 := coarsen b34736k2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb34736k2 : Cache (originalhb34736k2.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb34736k2 : Cache (originalhb34736k2.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb34736k2 := memo originalhb34736k2 ehb34736k2 vhb34736k2
private noncomputable abbrev originalub34736k2 := coarsen hb34736k2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub34736k2 : Cache (originalub34736k2.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub34736k2 : Cache (originalub34736k2.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub34736k2 := memo originalub34736k2 eub34736k2 vub34736k2

end PrimePowerAP.CommonBands
