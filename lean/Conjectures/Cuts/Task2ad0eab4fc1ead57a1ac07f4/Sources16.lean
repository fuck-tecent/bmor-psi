import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources10
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources66

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.BinTransfer
open PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.HistSieve

structure AtomGrid (R : ℕ+) (q : ℕ) where
  seed : ℕ
  base : ℕ
  cap : ℕ
  micro : MicroTable seed
  positive : 0 < q
  unitCover : Covers R 1 (unit seed)
  cap_eq : logBin R (10^9)=cap
  first : 1 < ideal R base
  gap : Real.exp (1/((R:ℕ):ℝ)) ≤ 1+250*(q:ℝ)/10^9

def gridPageBank {R : ℕ+} {q : ℕ} (g : AtomGrid R q) (p : ℕ) :=
  atomBank g.micro q g.cap 8 (g.base+65536*p)

structure GridPage {R : ℕ+} {q : ℕ} (g : AtomGrid R q) (p : ℕ) where
  data : ℕ
  data_eq : data=(gridPageBank g p).2
  valid : (gridPageBank g p).1=true

theorem GridPage.sound {R : ℕ+} {q p : ℕ} {g : AtomGrid R q} (page : GridPage g p) :
    page.data=packed (8*q) 65536 (fun i => atomRow R q (g.base+65536*p+i)) := by
  rw [page.data_eq]
  exact atomBank_eq g.positive g.unitCover g.micro g.gap g.cap_eq.le 8 _ (g.first.trans_le (ideal_mono _ (Nat.le_add_right _ _))) page.valid

def gridColumn {R : ℕ+} {q p : ℕ} {g : AtomGrid R q} (page : GridPage g p) (w a : ℕ) :=
  HistBank.column q 16 w a page.data

theorem gridColumn_eq {R : ℕ+} {q p a w : ℕ} {g : AtomGrid R q} (page : GridPage g p)
    (ha : a < q) (hw : 8 ≤ w) (cw : w ≤ 8*q) :
    gridColumn page w a=packed w 65536 (fun i => count q (10^9) (logBin R) 1 a (g.base+65536*p+i)) := by
  rw [gridColumn,page.sound]
  apply HistBank.column_eq (q:=q) (d:=16) (w:=w) (a:=a)
    (fun i a => count q (10^9) (logBin R) 1 a (g.base+65536*p+i)) g.positive ha hw cw
  intro i _ a ha
  change count q (10^9) (logBin R) 1 a (g.base+65536*p+i) < 2^8
  rw [atom_cell (R:=R) (q:=q) (a:=a) ha (g.first.trans_le (ideal_mono _ (by omega)))]
  exact (count_cap (q:=q) g.positive (atomEdge_gap g.gap _) _ a).trans_lt (by decide : 250 < 2^8)

def atomGrid15 : AtomGrid 1048576 15 where
  seed := seed1048576
  base := atomBase9
  cap := atomCap9
  micro := micro1048576
  positive := by decide
  unitCover := unit1048576
  cap_eq := atom_cap9_eq
  first := by
    rw [← edgeValue_eq unit1048576 (by decide +kernel : exactEdge (quick seed1048576 atomBase9)=true)]
    decide +kernel
  gap := rate9_ok.trans (by norm_num)

abbrev AtomPage15 := GridPage atomGrid15

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.RotateRows

def newtonSteps (n : ℕ) : ℕ → ℕ → ℕ
  | 0,r => r
  | k+1,r => load ((r+n/r)/2) fun s => if r ≤ s then r else newtonSteps n k s

def squareRoot (n : ℕ) :=
  load (newtonSteps n 7 (1 <<< (n.log2/2+1))) fun r =>
    if r*r ≤ n ∧ n < (r+1)*(r+1) then r else n.sqrt

theorem squareRoot_eq (n : ℕ) : squareRoot n=n.sqrt := by
  rw [squareRoot,load_eq]
  split
  · next h => exact Nat.eq_sqrt.mpr h
  · rfl

def integerBin (upper : Bool) (R j l u T C t e φ : ℕ) (o : ℤ) :=
  load (squareRoot l) fun root =>
  let scale : ℤ := 840*(R:ℤ)*T
  if upper then
    (scale*(φ*(4*root:ℤ))-maxLinear (highSlope R j T C φ) l u-φ*scaledUpper R j 0 T C t e o 0)/(φ*T:ℤ)
  else
    let diff := maxLinear (lowSlope R j T C φ) l u-φ*(scaledLower R j 0 T C t e o 0+scale*(4*root))
    Neg.neg ((-diff)/(φ*T:ℤ))

theorem integerBin_eq (u : Bool) (R j l h T C t e φ : ℕ) (o : ℤ) :
    integerBin u R j l h T C t e φ o=(if u then binHighTarget else binLowTarget) R j l h T C t e φ o := by
  cases u <;> simp only [integerBin,load_eq,squareRoot_eq,ite_true,Bool.false_eq_true,ite_false]
  all_goals rfl

def integerSubinterval (u : Bool) (R j x y φ e : ℕ) (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (d : ℕ) :=
  load (bucketFor d) fun k => load (s k) fun slope => load (b k) fun budget =>
    integerBin u R j (max x (d*10^9)) (min (y-1) ((d+1)*10^9-1)) (2^40) slope budget e φ (o u k)

theorem integerSubinterval_eq (u : Bool) (R j x y φ e : ℕ) (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) :
    integerSubinterval u R j x y φ e s b o = subintervalTarget u R j x y φ e s b o := by
  funext d
  simp only [integerSubinterval,load_eq,integerBin_eq,subintervalTarget]

def integerAtCode {R : ℕ+} (l : BandLayout R) (φ e : ℕ) (t : IntegerParameters)
    (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool) (i code : ℕ) :=
  let j := l.firstBin p part+4*i
  let edges := readEdges code (enclosedLow l.seed j) (enclosedEnd l.seed j)
  load edges.1 fun x => load edges.2 fun y => load (x/10^9) fun first =>
    clippedTarget (bucketTarget u (integerSubinterval u R j x y φ e
      (IntegerParameters.cached t.slope s) (IntegerParameters.cached t.budget b)
      (fun side => IntegerParameters.cached (t.offset side) (o side))) first ((y-1)/10^9-first))

theorem integerAtCode_eq {R : ℕ+} (l : BandLayout R) (φ e : ℕ) (t : IntegerParameters)
    (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool) :
    integerAtCode l φ e t s b o p part u=targetAtCode l φ e t s b o p part u := by
  funext i code
  simp only [integerAtCode,targetAtCode,load_eq,integerSubinterval_eq,coverTarget]

def integerPiece {R : ℕ+} (l : BandLayout R) (w φ e : ℕ) (t : IntegerParameters)
    (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool)
    (first size edges : ℕ) :=
  load (cut 96 size first edges) (mapLanes 96 w (integerAtCode l φ e t s b o p part u)
    (size.log2+1) size first)

theorem integerPiece_eq {R : ℕ+} (l : BandLayout R) (w φ e : ℕ) (t : IntegerParameters)
    (s b : ℕ → ℕ) (o : Bool → ℕ → ℤ) (p : Fin 4) (part : Fin 3) (u : Bool)
    (first size edges : ℕ) :
    integerPiece l w φ e t s b o p part u first size edges=phasePiece l w φ e t s b o p part u first size edges := by
  rw [integerPiece,integerAtCode_eq,phasePiece]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

theorem fastEdgePack_lt (s : ℕ) (r : Fin 4) (d : ℕ) (v : EdgePair) :
    fastEdgePack s r d v < 2^(96*(1<<<d)) := by
  induction d generalizing v with
  | zero =>
    simp only [fastEdgePack,storedEdgeCode]
    exact (encodeEdges_le _ _).trans_lt (by decide)
  | succ d ih =>
    simp only [fastEdgePack,edgeProduct_eq,Nat.shiftLeft_eq]
    let B := 2^(96*2^d)
    have step (x y : ℕ) (hx : x < B) (hy : y < B) : x+y*B < B*B := by
      calc
        x+y*B < B+y*B := Nat.add_lt_add_right hx _
        _ = (y+1)*B := by ring
        _ ≤ B*B := Nat.mul_le_mul_right _ hy
    have exp : 96*2^(d+1) = 96*2^d+96*2^d := by rw [pow_succ]; ring
    simp only [one_mul]
    rw [exp,show (2:ℕ)^(96*2^d+96*2^d)=B*B from pow_add _ _ _]
    exact step _ _ (by simpa only [Nat.one_shiftLeft] using ih (mul v.1 v.1,mul (mul v.1 v.1) (unit s)))
      (by simpa only [Nat.one_shiftLeft] using ih (mul (mul v.1 v.1) (unit s),mul v.2 v.2))

def consecutiveTree (s : ℕ) : ℕ → EdgePair → ℕ
  | 0,v => storedEdgeCode v
  | d+1,v =>
    edgeProduct v.1 v.1 fun l =>
    edgeProduct l (unit s) fun m =>
    edgeProduct v.2 v.2 fun h =>
    consecutiveTree s d (l,m) + (consecutiveTree s d (m,h) <<< (96*(1<<<d)))

def consecutivePage (s d j : ℕ) := consecutiveTree s (d+2) (quickPair s j)

theorem consecutiveTree_lt (s d : ℕ) (v : EdgePair) : consecutiveTree s d v < 2^(96*2^d) := by
  induction d generalizing v with
  | zero =>
    simp only [consecutiveTree,storedEdgeCode]
    exact (encodeEdges_le _ _).trans_lt (by decide)
  | succ d ih =>
    let B := 2^(96*2^d)
    have step {x y : ℕ} (hx : x < B) (hy : y < B) : x+y*B < B*B :=
      calc
        x+y*B < B+y*B := Nat.add_lt_add_right hx _
        _ = (y+1)*B := by ring
        _ ≤ B*B := Nat.mul_le_mul_right _ hy
    have exp : 96*2^(d+1) = 96*2^d+96*2^d := by rw [pow_succ]; ring
    simp only [consecutiveTree,edgeProduct_eq,Nat.shiftLeft_eq,one_mul]
    rw [exp,show (2:ℕ)^(96*2^d+96*2^d)=B*B from pow_add _ _ _]
    exact step (ih _) (ih _)

private theorem consecutive_lane (s : ℕ) (r : Fin 4) (v : EdgePair) :
    lane 96 r.val (consecutiveTree s 2 v) = fastEdgePack s r 0 v := by
  let f (i : ℕ) := fastEdgePack s (Fin.ofNat 4 i) 0 v
  have packed : consecutiveTree s 2 v = word (2^96) 4 f := by
    simp only [consecutiveTree,edgeProduct_eq,word,Finset.sum_range_succ,Finset.sum_range_zero,
      pow_zero,mul_one,zero_add,Nat.shiftLeft_eq,one_mul]
    change f 0 + f 1*2^96 + (f 2+f 3*2^96)*2^192 =
      f 0+f 1*(2^96)^1+f 2*(2^96)^2+f 3*(2^96)^3
    rw [show (2:ℕ)^192=(2^96)^2 by decide]
    ring
  have bound (i : ℕ) (_ : i<4) : f i < 2^96 := fastEdgePack_lt _ _ 0 _
  rw [packed,lane_word _ _ _ bound r.isLt]
  exact congrArg (fun z => fastEdgePack s z 0 v) (Fin.ext (Nat.mod_eq_of_lt r.isLt) : Fin.ofNat 4 r.val = r)


private def catDigits (n : ℕ) (f g : ℕ → ℕ) (i : ℕ) := if i<n then f i else g (i-n)

private theorem pack_cat (w n : ℕ) (f g : ℕ → ℕ) : packed w (n+n) (catDigits n f g) =
    packed w n f + (packed w n g <<< (w*n)) := by
  have a : packed w n (catDigits n f g) = packed w n f := pack_congr _ _ (fun i hi => by simp [catDigits,hi])
  have b : packed w n (fun i => catDigits n f g (n+i)) = packed w n g :=
    pack_congr _ _ (fun i _ => by simp [catDigits])
  change word (2^w) (n+n) _ = _
  rw [Packing.split]
  change packed w n (catDigits n f g) + (2^w)^n * packed w n (fun i => catDigits n f g (n+i)) = _
  rw [a,b,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm ((2^w)^n)]

private theorem consecutive_rep (s d : ℕ) (v : EdgePair) : ∃ f : ℕ → ℕ,
    Fits 384 (2^d) f ∧ consecutiveTree s (d+2) v = packed 384 (2^d) f ∧
    ∀ r : Fin 4, fastEdgePack s r d v = packed 96 (2^d) (fun i => lane 96 r.val (f i)) := by
  induction d generalizing v with
  | zero =>
    let f := fun _ : ℕ => consecutiveTree s 2 v
    refine ⟨f,fun _ _ => (show consecutiveTree s 2 v < 2^(96*2^2) from consecutiveTree_lt s 2 v),by simp [f,packed,word],?_⟩
    intro r
    simpa [f,packed,word] using (consecutive_lane s r v).symm
  | succ d ih =>
    let l := mul v.1 v.1
    let m := mul l (unit s)
    let h := mul v.2 v.2
    obtain ⟨f,hf,ef,rf⟩ := ih (l,m)
    obtain ⟨g,hg,eg,rg⟩ := ih (m,h)
    let n := 2^d
    have size : 2^(d+1)=n+n := by rw [pow_succ,Nat.mul_two]
    have width : 96*(1<<<(d+2))=384*n := by simp only [Nat.one_shiftLeft,pow_add,n]; ring
    refine ⟨catDigits n f g,?_,?_,?_⟩
    · rw [size]; intro i hi; unfold catDigits; split
      next eqn => exact hf i eqn
      next eqn => exact hg (i-n) (by change i-n<n; omega)
    · rw [size,pack_cat]
      change consecutiveTree s ((d+2)+1) v = _
      rw [consecutiveTree]
      simp only [edgeProduct_eq]
      change consecutiveTree s (d+2) (l,m) + (consecutiveTree s (d+2) (m,h) <<< (96*(1<<<(d+2)))) = _
      rw [ef,eg,width]
    · intro r
      have cat : (fun i => lane 96 r.val (catDigits n f g i)) =
          catDigits n (fun i => lane 96 r.val (f i)) (fun i => lane 96 r.val (g i)) := by
        funext i; unfold catDigits; split <;> rfl
      rw [size,cat,pack_cat,fastEdgePack]
      simp only [edgeProduct_eq,Nat.one_shiftLeft]
      change fastEdgePack s r d (l,m) + (fastEdgePack s r d (m,h) <<< (96*n)) = _
      rw [rf,rg]

def compactStripe (d : ℕ) (r : Fin 4) (x : ℕ) :=
  compact d 384 96 ((x >>> (96*r.val)) &&& pattern 384 ((1<<<96)-1) d)

theorem compactStripe_tree (s d : ℕ) (r : Fin 4) (v : EdgePair) :
    compactStripe d r (consecutiveTree s (d+2) v) = fastEdgePack s r d v := by
  obtain ⟨f,fit,eqn,row⟩ := consecutive_rep s d v
  have maskEq : pattern 384 ((1<<<96)-1) d = mask 384 (2^d) 96 := by
    rw [pattern_eq,mask_eq _ _ _ (by decide),Nat.one_shiftLeft]
  rw [compactStripe,eqn,maskEq,row]
  change compact d 384 96 (LaneTools.slice 384 (2^d) (96*r.val) 96 (packed 384 (2^d) f)) = _
  rw [slice_eq (by decide) _ _ _ fit (by have := r.isLt; omega)]
  exact compact_eq _ _ _ (by decide) (by decide) _ (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))

def compactConsecutiveSlice {R : ℕ+} (l : BandLayout R) (p : Fin 4) (part : Fin 3)
    (start size inner outer : ℕ)
    (positive : 0<(l.firstBin p part+4*start)/4/2^inner)
    (room : ((l.firstBin p part+4*start)/4) % (2^inner)+size ≤ 2^inner*2^outer)
    (pages : (a : ℕ) → {w : ℕ // w=consecutivePage l.seed inner ((l.firstBin p part+4*start)/4/2^inner+a)}) :
    TargetPiece 96 (edgeSequence l p part) start size := by
  let first := l.firstBin p part+4*start
  let b := 2^inner
  let skip := (first/4) % b
  let r : Fin 4 := ⟨first % 4,Nat.mod_lt _ (by decide)⟩
  let data := fun a => compactStripe inner r (pages a).val
  refine ⟨cut 96 size skip (joinPages 96 b (fun a => if b*a<skip+size then data a else 0) outer 0),?_⟩
  have eqn (a : ℕ) : data a=fastEdgePack l.seed r inner (quickPair l.seed (first/4/b+a)) := by
    dsimp only [data]
    rw [(pages a).property]
    exact compactStripe_tree _ _ _ _
  simp only [eqn]
  exact (edgeSlice l p part start size inner outer positive room).correct


theorem firstUpper_lt (d : ℕ) (a : ℕ × ℕ) : firstUpper d a < 2^43 := by
  induction d generalizing a with
  | zero => exact (min_le_left _ _).trans_lt (by decide : 10^12+1 < 2^43)
  | succ d ih => simpa only [firstUpper,edgeProduct_eq] using ih (mul a a)

private theorem read_first {u v : ℕ} (h : u < 2^43) :
    ((u+(v<<<43)) &&& 8796093022207)=u ∧ (u+(v<<<43))>>>43=v := by
  change ((u+(v<<<43)) &&& ((1<<<43)-1))=u ∧ _
  rw [mask_mod,Nat.one_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm v,Nat.shiftRight_eq_div_pow]
  change (u+2^43*v) % (2^43)=u ∧ (u+2^43*v)/2^43=v
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h,zero_add]
  exact ⟨rfl,rfl⟩

theorem edgePoints_eq (s d : ℕ) (a b : ℕ × ℕ) : edgePoints s d a (firstUpper d b) =
    firstUpper d a + (consecutiveTree s d (a,b) <<< 43) := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    let l := mul a a
    let m := mul l (unit s)
    let h := mul b b
    change edgeProduct a a (fun even => edgeProduct even (unit s) (fun odd => bindValue
        (edgePoints s d odd (firstUpper (d+1) b)) (fun right => edgePoints s d even (right &&& 8796093022207) +
          ((right >>> 43) <<< (43+96*(1<<<d)))))) = _
    rw [consecutiveTree]
    simp only [firstUpper]
    simp only [edgeProduct_eq,bindValue_eq]
    change edgePoints s d l (edgePoints s d m (firstUpper d h) &&& 8796093022207) +
        ((edgePoints s d m (firstUpper d h) >>> 43) <<< (43+96*(1<<<d))) =
      firstUpper d l + ((consecutiveTree s d (l,m) + (consecutiveTree s d (m,h) <<< (96*(1<<<d)))) <<< 43)
    rw [ih m h]
    obtain ⟨lo,hi⟩ := read_first (v:=consecutiveTree s d (m,h)) (firstUpper_lt d m)
    rw [lo,hi,ih l m]
    simp only [Nat.shiftLeft_eq,pow_add]; ring

theorem uniquePage_eq (s d j : ℕ) : uniquePage s d j = consecutivePage s d j := by
  unfold uniquePage consecutivePage
  dsimp only
  rw [edgePoints_eq]
  exact (read_first (firstUpper_lt _ _)).2

def savedUniquePage (s d j : ℕ)
    (v : {w : ℕ // w = uniquePage s d j}) : {w : ℕ // w = consecutivePage s d j} :=
  ⟨v.val,v.property.trans (uniquePage_eq s d j)⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.TileEdges

private theorem endpointOne : EndpointArithmetic.one = Edges.one := rfl

private theorem endpointUnit (s : ℕ) : EndpointArithmetic.unit s = Edges.unit s := rfl

private theorem endpointMul (a b : ℕ × ℕ) : EndpointArithmetic.mul a b = Edges.mul a b := rfl

private theorem endpointBind {α : Type} (n : ℕ) (f : ℕ → α) : EndpointArithmetic.bindValue n f = f n := by
  cases n <;> rfl

private theorem endpointProduct {α : Type} (a b : ℕ × ℕ) (f : ℕ × ℕ → α) :
    EndpointArithmetic.edgeProduct a b f = f (Edges.mul a b) := by
  simp only [EndpointArithmetic.edgeProduct,endpointBind,Nat.shiftRight_eq_div_pow,Edges.mul]

private theorem endpointArithmeticDescend (s k j : ℕ) : EndpointArithmetic.descend s k j = descend s k j := by
  induction k generalizing j with
  | zero => exact endpointOne
  | succ k ih => simp only [EndpointArithmetic.descend,descend,endpointOne,endpointUnit,endpointMul,ih]

private theorem endpointArithmeticUpper (d : ℕ) (a : ℕ × ℕ) : EndpointArithmetic.firstUpper d a = firstUpper d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp only [EndpointArithmetic.firstUpper,firstUpper,endpointProduct,edgeProduct_eq,ih]

private theorem endpointArithmeticPoints (s d : ℕ) (a : ℕ × ℕ) (b : ℕ) :
    EndpointArithmetic.edgePoints s d a b = edgePoints s d a b := by
  induction d generalizing a b with
  | zero => rfl
  | succ k ih =>
    change EndpointArithmetic.edgeProduct a a (fun even => EndpointArithmetic.edgeProduct even (EndpointArithmetic.unit s) (fun odd =>
      EndpointArithmetic.bindValue (EndpointArithmetic.edgePoints s k odd b) (fun right =>
      EndpointArithmetic.edgePoints s k even (right &&& 8796093022207) + ((right >>> 43) <<< (43+96*(1<<<k)))))) =
      edgeProduct a a (fun even => edgeProduct even (Edges.unit s) (fun odd =>
      bindValue (edgePoints s k odd b) (fun right =>
      edgePoints s k even (right &&& 8796093022207) + ((right >>> 43) <<< (43+96*(1<<<k))))))
    simp only [endpointProduct,edgeProduct_eq,endpointUnit,endpointBind,bindValue_eq,ih]

theorem independentPage_eq (s d j : ℕ) (room : j+1 < 33554432) :
    EndpointArithmetic.page s d j = uniquePage s d j := by
  have h : j < 33554432 := by omega
  simp only [EndpointArithmetic.page,uniquePage,quickPair,quick,ite_eq_left h,ite_eq_left room,
    endpointArithmeticDescend,endpointArithmeticUpper,endpointArithmeticPoints]

def checkedIndependentPage (s d j : ℕ) (room : j+1 < 33554432)
    (v : {x : ℕ // x = EndpointArithmetic.page s d j}) : {x : ℕ // x = uniquePage s d j} :=
  ⟨v.val,v.property.trans (independentPage_eq s d j room)⟩


def savedPage (s d j : ℕ) (v : {x : ℕ // x = EndpointArithmetic.page s d j})
    (room : j+1 < 33554432 := by decide) : {x : ℕ // x = consecutivePage s d j} :=
  savedUniquePage s d j (checkedIndependentPage s d j room v)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def TargetPiece.withValue {w a n : ℕ} {f : ℕ → ℕ} (piece : TargetPiece w f a n)
    (stored : {v : ℕ // v=piece.data}) : TargetPiece w f a n :=
  ⟨stored.val,stored.property.trans piece.correct⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def phaseRoom1048576Certificate : PLift (ScanRoom bandLayout1048576) :=
  ⟨by
  unfold ScanRoom
  decide +kernel⟩

theorem phaseRoom1048576 : ScanRoom bandLayout1048576 := phaseRoom1048576Certificate.down

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP.Packing PrimePowerAP.WordOps

def rankFlags (off len : ℕ) : List ℕ → ℕ
  | [] => (1 <<< len)-1
  | p::ps => rankFlags off len ps &&& (((1 <<< len)-1) ^^^ Sieve.multiples off len p)

theorem rankFlags_spec (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (off len i : ℕ) :
    (rankFlags off len ps).testBit i = true ↔ i < len ∧ (off+i).Coprime ps.prod := by
  induction ps with
  | nil => simp [rankFlags,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Nat.Coprime]
  | cons p ps ih =>
    have pr := hp p (List.mem_cons_self)
    have rem := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have unit : (off+i).Coprime p ↔ ¬p ∣ off+i := Nat.coprime_comm.trans pr.coprime_iff_not_dvd
    rw [rankFlags,Nat.testBit_and,Bool.and_eq_true,rem,Nat.testBit_xor,
      Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,List.prod_cons,Nat.coprime_mul_iff_right,unit]
    have h := Sieve.multiples_spec pr.pos off len i
    by_cases hi : i < len
    · simp only [hi,true_and,decide_true,Bool.true_xor,Bool.not_eq_true'] at *
      rw [Bool.eq_false_iff]
      exact ⟨fun v => ⟨fun d => v.2 (h.mpr d),v.1⟩,
        fun v => ⟨v.2,fun d => v.1 (h.mp d)⟩⟩
    · simp [hi]

def stripeBit (k b x : ℕ) := (x >>> b) &&& Sieve.pattern 64 k

theorem stripeBit_eq (k b x : ℕ) :
    stripeBit k b x = packed 64 (2^k) (fun i => if x.testBit (64*i+b) then 1 else 0) := by
  let f (i : ℕ) := if x.testBit (64*i+b) then 1 else 0
  have fit : Fits 64 (2^k) f := by intro i _; dsimp [f]; split <;> decide
  apply word_eq_of_testBit (by decide) f fit
  · intro i hi j hj
    rw [stripeBit,Nat.testBit_and,Nat.testBit_shiftRight]
    have bound : 64*i+j < 64*2^k := by omega
    have bit := Sieve.pattern_spec (by decide : 0 < 64) k (64*i+j)
    by_cases z : j=0
    · subst j
      simp only [Nat.add_zero] at bit ⊢
      have tag := bit.mpr ⟨dvd_mul_right _ _,by omega⟩
      simp only [tag,Bool.and_true,f,Nat.add_comm b (64*i)]
      cases x.testBit (64*i+b) <;> decide
    · have nz : ¬64 ∣ 64*i+j := by omega
      have tag : (Sieve.pattern 64 k).testBit (64*i+j)=false := Bool.eq_false_iff.mpr (fun v => nz (bit.mp v).1)
      rw [tag,Bool.and_false]
      dsimp [f]
      split
      · exact (Nat.testBit_lt_two_pow (by
          exact Nat.one_lt_two_pow_iff.mpr z : 1 < 2^j)).symm
      · simp
  · intro t ht
    have tag : (Sieve.pattern 64 k).testBit t=false :=
      Bool.eq_false_iff.mpr (fun v => (not_lt_of_ge ht) ((Sieve.pattern_spec (by decide : 0 < 64) k t).mp v).2)
    simp only [stripeBit,Nat.testBit_and,tag,Bool.and_false]

def rankCounts (k x : ℕ) := ∑ b ∈ range 64, stripeBit k b x

theorem rankCounts_eq (k x : ℕ) :
    rankCounts k x = packed 64 (2^k)
      (fun i => ∑ b ∈ range 64, if x.testBit (64*i+b) then 1 else 0) := by
  simp only [rankCounts,stripeBit_eq,packed,word,sum_mul]
  rw [Finset.sum_comm]

theorem rankCounts_flags (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (off k : ℕ) :
    rankCounts k (rankFlags off (64*2^k) ps) = packed 64 (2^k) (fun i =>
      ∑ b ∈ range 64, if (off+(64*i+b)).Coprime ps.prod then 1 else 0) := by
  rw [rankCounts_eq]
  apply pack_congr
  intro i hi
  apply sum_congr rfl
  intro b hb
  have within : 64*i+b < 64*2^k := by have := mem_range.mp hb; omega
  simp only [rankFlags_spec ps hp,within,true_and]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Cyclic PrimePowerAP.Packing PrimePowerAP.WordOps
open PrimePowerAP.PackedPower PrimePowerAP.BinTransfer

abbrev PageFamily9 := (p : Fin 272) → AtomPage9 p.val

def getColumn9 (pages : PageFamily9) (a p : ℕ) :=
  if h : p < 272 then pageColumn9 (pages ⟨p,h⟩) a else 0

def refinedInput9 (pages : PageFamily9) (a : ℕ) := joinPages 26 65536 (getColumn9 pages a) 9 0

noncomputable def refinedPoly9 (k c : ℕ) := tuplePoly 9 (10^9) (shiftedBin 1048576 atomBase9) k c

theorem refinedPoly9_coeff {c : ℕ} (hc : c < 6) (k i : ℕ) :
    (refinedPoly9 k c).coeff i = count 9 (10^9) (logBin 1048576) k (res 9 c) (k*atomBase9+i) := by
  unfold refinedPoly9
  rw [poly_coeff (Or.inl rfl) _ _ _ _ _ hc, shifted_count atom_base9_eq.ge]

theorem refinedInput9_eq (pages : PageFamily9) {c : ℕ} (hc : c < 6) :
    refinedInput9 pages (res 9 c) = (refinedPoly9 1 c).eval (2^26) := by
  have ha : res 9 c < 9 := Nat.mod_lt _ (by decide)
  let f (i : ℕ) := count 9 (10^9) (logBin 1048576) 1 (res 9 c) (atomBase9+i)
  have past {i : ℕ} (hi : atomCap9 < atomBase9+i) : f i=0 := by
    apply atom_count_after_cap
    rw [atom_cap9_eq]
    exact hi
  have pages_eq (p : ℕ) : getColumn9 pages (res 9 c) p =
      packed 26 65536 (fun i => f (65536*p+i)) := by
    by_cases h : p < 272
    · rw [getColumn9,dite_eq_left h,pageColumn9_eq _ ha]
      apply pack_congr
      intro i _
      simp only [pageStart9,f,Nat.add_assoc]
    · rw [getColumn9,dite_eq_right h]
      unfold packed word
      symm
      apply sum_eq_zero
      intro i _
      change f (65536*p+i) * (2^26)^i = 0
      rw [past (i:=65536*p+i) (by unfold atomBase9 atomCap9; omega),zero_mul]
  have coeff (i : ℕ) : (refinedPoly9 1 c).coeff i = f i := by
    simpa only [one_mul,f] using refinedPoly9_coeff hc 1 i
  have vanish (i : ℕ) (hi : 65536*2^9 ≤ i) : (refinedPoly9 1 c).coeff i=0 := by
    rw [coeff]
    exact past (by unfold atomBase9 atomCap9; omega)
  rw [refinedInput9,joinPages_eq pages_eq,eval_of_vanish _ _ _ vanish]
  simp only [Nat.mul_zero,Nat.zero_add,packed]
  exact congrArg (word (2^26) (65536*2^9)) (funext fun i => (coeff i).symm)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.Boxes

def uniformAllowance (e k : ℕ) (ρ : ℚ) : ℕ := e+(k-1)*e+⌈((k-1:ℕ):ℚ)*ρ⌉₊

theorem uniformAllowance_spec {E ρ : ℚ} {e : ℕ} (bound : E ≤ e) (k : ℕ) :
    E+((k-1:ℕ):ℚ)*(ρ+E) ≤ uniformAllowance e k ρ := by
  let n : ℕ := k-1
  have err := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℚ) n)
  have ceil := Nat.le_ceil ((n:ℚ)*ρ)
  change E+(n:ℚ)*(ρ+E) ≤ ((e+n*e+⌈(n:ℚ)*ρ⌉₊:ℕ):ℚ)
  push_cast
  linarith only [err,ceil,bound]

theorem uniform_model_points {R : ℕ+} {q a w n j e C : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ E : ℚ}
    (hf : Rank.RankCorrect q w f) (hw : w ∣ LogShort.wheel) (hW : LogShort.wheel ∣ w^3) (hq : q ∣ LogShort.wheel)
    (ha : a < q) (hc : a.Coprime q) (hr : 0 ≤ ρ) (he : 0 ≤ E) (bound : E ≤ e)
    (den : Density.ErrorBound q LogShort.wheel (ρ:ℝ) (E:ℝ)) (hn : 0 < n) (hu : n ≤ 10^12)
    (hj : logBin R n=j) {b : Box} (hb : b=ShortInt.shortBox R q (10^9) a j) {o p : ℤ}
    (sl : (C:ℚ)/2^40 ≤ ρ*fixedSlope (n/10^9)) (su : ρ*fixedSlope (n/10^9) ≤ (C:ℚ)/2^40+1/2^40)
    (ol : (o:ℚ) ≤ fixedOffset false q a (n/10^9) f ρ) (ou : fixedOffset true q a (n/10^9) f ρ ≤ (p:ℚ)) :
    let t := uniformAllowance e (bucketFor (n/10^9)) ρ+1
    (modelLow R b (affineEnd false R j n ((C:ℚ)/2^40) t (o-1:ℤ)) e : ℝ) ≤ FiniteBand.psi q a n ∧
    FiniteBand.psi q a n ≤ (modelHigh R j b (affineEnd true R j n ((C:ℚ)/2^40) t (p+1:ℤ)) e : ℝ) := by
  have rank : RankBand q (10^12/43) f ρ E := rankBand_of_uniform hf hw hW den
  obtain ⟨l,u⟩ := rounded_points hf hw hW hq ha hc hr den he rank hn hu hj hb sl su ol ou (uniformAllowance_spec bound _)
  have lm {z : ℚ} : modelLow R b z e ≤ modelLow R b z E := by unfold modelLow; linarith only [bound]
  have um {z : ℚ} : modelHigh R j b z E ≤ modelHigh R j b z e := by unfold modelHigh; linarith only [bound]
  dsimp only
  push_cast
  exact ⟨(Rat.cast_le.mpr lm).trans l,u.trans (Rat.cast_le.mpr um)⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.MomentWords

def widenPhase (w d x : ℕ) := spread d w 104 x d

theorem widenPhase_eq {R : ℕ+} (l : BandLayout R) (scan : ScanRoom l) {w : ℕ} (small : 96 ≤ w) (wide : w ≤ 104)
    (φ e : ℕ) (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ) (p : Fin 4) (s : Fin 3) (u : Bool)
    {d : ℕ} (room : l.length p s+1 ≤ 2^d) :
    widenPhase w d (phaseCover l w φ e slope budget off p s u)=
      phaseCover l 104 φ e slope budget off p s u := by
  let n := l.length p s+1
  let f (i : ℕ) :=
    let j := l.firstBin p s+4*i
    clippedTarget (coverTarget u R j (enclosedLow l.seed j) (enclosedEnd l.seed j) φ e slope budget off)
  rw [phaseCover_eq l scan w φ e small,phaseCover_eq l scan 104 φ e (by decide)]
  change spread d w 104 (packed w n f) d=packed 104 n f
  rw [← padded w n (2^d) f room,← padded 104 n (2^d) f room]
  apply spread_eq (by omega) wide
  intro i _
  change (if i < n then f i else 0) < 2^w
  split
  · exact (clippedTarget_bound _).trans_lt ((by decide : 2^91 < 2^96).trans_le (Nat.pow_le_pow_right (by decide) small))
  · exact Nat.two_pow_pos _

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.TileEdges PrimePowerAP.Edges PrimePowerAP.BinTransfer

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def referenceMicro {r : ℕ} (hr : HistBank.Good r) : MicroTable (seed r) where
  lower := lowMicro r
  upper := highMicro r
  low_eq := low_spec hr
  high_eq := high_spec hr
  max_entry := by rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

namespace SourceCommonAtomGridsDetails
end SourceCommonAtomGridsDetails
open SourceCommonAtomGridsDetails

set_option maxRecDepth 50000 in
private theorem SourceCommonAtomGridsDetails.first_reference {r : ℕ} (hr : HistBank.Good r) : 1 < ideal (rate r) (baseBin r) := by
  have ok : exactEdge (quick (seed r) (baseBin r))=true := by rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel
  rw [← edgeValue_eq (seed_ok hr) ok]
  rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

def referenceAtoms {q r : ℕ} (hq : 0 < q) (hr : HistBank.Good r)
    (space : ((seed r+1:ℕ):ℝ) ≤ Edges.scale*(1+250*(q:ℝ)/10^9)) : AtomGrid (rate r) q where
  seed := Mesh.seed r
  base := baseBin r
  cap := capBin r
  micro := referenceMicro hr
  positive := hq
  unitCover := seed_ok hr
  cap_eq := (pin_constants hr).2.1
  first := first_reference hr
  gap := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Edges.scale by norm_num)
    exact (seed_ok hr).2.trans space

def standardAtoms21 := referenceAtoms (q:=21) (r:=9) (by decide) (by decide)
  (by norm_num [Mesh.seed,seed524288,Edges.scale])

def standardAtoms25 := referenceAtoms (q:=25) (r:=25) (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

def standardAtoms27 := referenceAtoms (q:=27) (r:=9) (by decide) (by decide)
  (by norm_num [Mesh.seed,seed524288,Edges.scale])

def standardAtoms33 := referenceAtoms (q:=33) (r:=25) (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

def standardAtoms35 := referenceAtoms (q:=35) (r:=25) (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

def standardAtoms39 := referenceAtoms (q:=39) (r:=25) (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

def standardAtoms45 := referenceAtoms (q:=45) (r:=25) (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

def standardAtoms49 := referenceAtoms (q:=49) (r:=25) (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

def standardAtoms51 := referenceAtoms (q:=51) (r:=25) (by decide) (by decide)
  (by norm_num [Mesh.seed,seed262144,Edges.scale])

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.PackedPower
open PrimePowerAP.BinTransfer PrimePowerAP.ScalarLayers

structure Grid (R : ℕ+) (q : ℕ) extends AtomGrid R q where
  group : ResidueTable q
  certified : group.Valid
  baseBound : base ≤ logBin R 43
  lastBin : ℕ
  pages : ℕ
  depth : ℕ
  cover : cap < base+65536*pages
  slots : pages ≤ 2^depth

abbrev GridPages {R : ℕ+} {q : ℕ} (g : Grid R q) :=
  (p : Fin g.pages) → GridPage g.toAtomGrid p.val

noncomputable def P {R : ℕ+} {q : ℕ} (g : Grid R q) (k c : ℕ) :=
  g.group.polynomial (10^9) (shiftedBin R g.base) k c

theorem grid_coeff {R : ℕ+} {q c : ℕ} (g : Grid R q) (hc : c < g.group.count) (k i : ℕ) :
    (P g k c).coeff i=count q (10^9) (logBin R) k (g.group.residue c) (k*g.base+i) := by
  rw [P,g.group.coefficient _ _ _ _ _,shifted_count g.baseBound]

def gridInput {R : ℕ+} {q : ℕ} (g : Grid R q) (family : GridPages g) (a : ℕ) :=
  joinPages 26 65536 (fun p => if h : p < g.pages then gridColumn (family ⟨p,h⟩) 26 a else 0) g.depth 0

theorem gridInput_eq {R : ℕ+} {q c : ℕ} (g : Grid R q) (family : GridPages g) (hc : c < g.group.count) (width : 26 ≤ 8*q) :
    gridInput g family (g.group.residue c)=(P g 1 c).eval (2^26) := by
  let f (i : ℕ) := count q (10^9) (logBin R) 1 (g.group.residue c) (g.base+i)
  have past {i : ℕ} (h : g.cap < g.base+i) : f i=0 :=
    atom_count_after_cap (g.cap_eq.trans_lt h)
  have pages_eq (p : ℕ) : (if h : p < g.pages then gridColumn (family ⟨p,h⟩) 26 (g.group.residue c) else 0)=
      packed 26 65536 (fun i => f (65536*p+i)) := by
    by_cases h : p < g.pages
    · have reduced : g.group.residue c < q := Nat.mod_lt _ g.positive
      rw [dite_eq_left h,gridColumn_eq _ reduced (by decide) width]
      apply pack_congr
      intro i _
      simp only [f,Nat.add_assoc]
    · rw [dite_eq_right h]
      unfold packed word
      symm
      apply sum_eq_zero
      intro i _
      have cover := g.cover
      change f (65536*p+i)*(2^26)^i=0
      rw [past (by omega),zero_mul]
  have coeff (i : ℕ) : (P g 1 c).coeff i=f i := by simpa only [f,one_mul] using grid_coeff g hc 1 i
  have vanish (i : ℕ) (h : 65536*2^g.depth ≤ i) : (P g 1 c).coeff i=0 := by
    have cover := g.cover
    have slots := g.slots
    rw [coeff,past (by omega)]
  rw [gridInput,joinPages_eq pages_eq,eval_of_vanish _ _ _ vanish]
  simp only [Nat.mul_zero,Nat.zero_add,packed]
  exact congrArg (word (2^26) (65536*2^g.depth)) (funext fun i => (coeff i).symm)

def gridSpan {R : ℕ+} {q : ℕ} (g : Grid R q) (k : ℕ) := g.lastBin+1-k*g.base

structure GridRow {R : ℕ+} {q : ℕ} (g : Grid R q) (k : ℕ) where
  data : ℕ → ℕ
  valid : ∀ c < g.group.count, Exact 26 (gridSpan g k) (P g k c) (data c)

def firstGridRow {R : ℕ+} {q : ℕ} (g : Grid R q) (family : GridPages g) (width : 26 ≤ 8*q) : GridRow g 1 where
  data c := trim 26 (gridSpan g 1) (gridInput g family (g.group.residue c))
  valid c hc := by rw [trim_eq,gridInput_eq g family hc width]; rfl

def nextGridRow {R : ℕ+} {q : ℕ} (g : Grid R q) (k : ℕ) (top : GridRow g 1) (bottom : GridRow g k) :
    GridRow g (k+1) where
  data c :=
    let n := gridSpan g (k+1)
    trim 26 n (∑ d ∈ range (g.group.count), mulLow (13*n) (trim 26 n (bottom.data d))
      (trim 26 n (top.data (g.group.difference c d))))
  valid c hc := by
    let n := gridSpan g (k+1)
    let modn := (2^26)^n
    have dim : 2^(2*(13*n))=modn := calc
      2^(2*(13*n))=2^(26*n) := congrArg (fun e : ℕ => (2:ℕ)^e) (by omega)
      _ = (2^26)^n := pow_mul 2 26 n
    have eqn := congrArg (fun p : ℕ[X] => p.eval (2^26)) (g.group.convolution (B:=10^9) (a:=k) (b:=1) g.certified (shiftedBin R g.base) hc)
    change (P g (k+1) c).eval (2^26)=(∑ d ∈ range (g.group.count), P g k d*P g 1 (g.group.difference c d)).eval (2^26) at eqn
    simp only [eval_finsetSum,eval_mul] at eqn
    unfold Exact
    rw [trim_eq,eqn]
    apply Nat.ModEq.sum
    intro d hd
    have mono {a b : ℕ} (h : a ≤ b) : gridSpan g b ≤ gridSpan g a :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _
    have l := smaller (bottom.valid d (mem_range.mp hd)) (mono (Nat.le_succ k))
    have r := smaller (top.valid (g.group.difference c d) (Nat.mod_lt _ g.group.positive)) (mono (Nat.le_add_left 1 k))
    rw [mulLow_eq,dim]
    exact (Nat.mod_modEq _ modn).trans (l.mul r)

def memoGridRow {R : ℕ+} {q k : ℕ} {g : Grid R q} (row : GridRow g k)
    (values : (c : Fin (g.group.count)) → {v : ℕ // v=row.data c.val}) : GridRow g k where
  data c := if h : c < g.group.count then (values ⟨c,h⟩).val else 0
  valid c hc := by rw [dite_eq_left hc,(values ⟨c,hc⟩).property]; exact row.valid c hc

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

structure CellLinearForm where
  constant : ℤ
  index : ℤ
  edge : ℤ
  indexEdge : ℤ
  root : ℤ

def CellLinearForm.value (f : CellLinearForm) (i edge root : ℕ) : ℤ :=
  f.constant+f.index*i+f.edge*edge+f.indexEdge*(i:ℤ)*edge+f.root*root

def cellForm (side : Bool) (R first T C t e φ : ℕ) (offset : ℤ) : CellLinearForm :=
  let scale : ℤ := 840*(R:ℤ)*T
  let D : ℤ := φ*(T:ℤ)
  let slope : ℤ := φ*840*(C:ℤ)
  if side then
    ⟨targetBias*D-φ*840*(T:ℤ)*(t+13)*((first:ℤ)+1)-φ*scale*(offset+e*155),
      -4*φ*840*(T:ℤ)*(t+13),scale-slope*((first:ℤ)+1-R),-4*slope,4*φ*scale⟩
  else
    ⟨targetBias*D+D-1+φ*840*(T:ℤ)*t*first-φ*scale*(offset-e*155),
      4*φ*840*(T:ℤ)*t,scale-slope*((first:ℤ)-R),-4*slope,-4*φ*scale⟩

def criticalEdge (side : Bool) (R j T C φ l u : ℕ) :=
  if 0 ≤ (if side then highSlope else lowSlope) R j T C φ then u else l

namespace SourceCellLinearFormDetails
end SourceCellLinearFormDetails
open SourceCellLinearFormDetails

private theorem SourceCellLinearFormDetails.maxLinear_edge (side : Bool) (R j T C φ l u : ℕ) :
    let a := (if side then highSlope else lowSlope) R j T C φ
    maxLinear a l u = a*(criticalEdge side R j T C φ l u:ℤ) := by
  dsimp only
  unfold maxLinear criticalEdge
  split_ifs <;> rfl

private theorem SourceCellLinearFormDetails.ceil_by_floor (z D : ℤ) (pos : 0 < D) :
    -((-z)/D)=(z+D-1)/D := by
  have l := Int.ediv_mul_le (-z) pos.ne'
  have h := Int.lt_ediv_add_one_mul_self (-z) pos
  apply le_antisymm
  · apply (Int.le_ediv_iff_mul_le pos).mpr
    linarith
  · apply Int.le_of_lt_add_one
    apply (Int.ediv_lt_iff_lt_mul pos).mpr
    linarith

theorem cellForm_quotient (side : Bool) (R first i T C t e φ l u : ℕ) (position : ℤ)
    (pos : 0 < (φ:ℤ)*T) :
    (cellForm side R first T C t e φ position).value i
      (criticalEdge side R (first+4*i) T C φ l u) l.sqrt / (φ*T:ℤ) =
    targetBias+(if side then binHighTarget else binLowTarget) R (first+4*i) l u T C t e φ position := by
  let D : ℤ := φ*(T:ℤ)
  let j := first+4*i
  let S : ℤ := 840*(R:ℤ)*T
  cases side
  · let z := maxLinear (lowSlope R j T C φ) l u-φ*(scaledLower R j 0 T C t e position 0+S*(4*l.sqrt))
    have split : (cellForm false R first T C t e φ position).value i
        (criticalEdge false R j T C φ l u) l.sqrt = (z+D-1)+(targetBias:ℤ)*D := by
      unfold z
      rw [show maxLinear (lowSlope R j T C φ) l u = _ from maxLinear_edge false R j T C φ l u]
      generalize criticalEdge false R j T C φ l u = v
      simp only [cellForm,CellLinearForm.value,scaledLower,lowSlope,Bool.false_eq_true,ite_false,D,j,S]
      push_cast
      ring
    change _ / D = targetBias + -((-z)/D)
    rw [split,Int.add_mul_ediv_right _ _ pos.ne',ceil_by_floor z D pos,add_comm]
  · let z := S*(φ*(4*l.sqrt:ℤ))-maxLinear (highSlope R j T C φ) l u-φ*scaledUpper R j 0 T C t e position 0
    have split : (cellForm true R first T C t e φ position).value i
        (criticalEdge true R j T C φ l u) l.sqrt = z+(targetBias:ℤ)*D := by
      unfold z
      rw [show maxLinear (highSlope R j T C φ) l u = _ from maxLinear_edge true R j T C φ l u]
      generalize criticalEdge true R j T C φ l u = v
      simp only [cellForm,CellLinearForm.value,scaledUpper,highSlope,ite_true,D,j,S]
      push_cast
      ring
    change _ / D = targetBias + z/D
    rw [split,Int.add_mul_ediv_right _ _ pos.ne',add_comm]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.MomentWords

def blockRough (V off i : ℕ) := ∑ b ∈ range 64, if (off+(64*i+b)).Coprime V then 1 else 0

theorem blockRough_le (V off i : ℕ) : blockRough V off i ≤ 64 := by
  unfold blockRough
  calc
    _ ≤ ∑ _b ∈ range 64, (1:ℕ) := sum_le_sum fun b _ => by split <;> decide
    _ = _ := by simp

theorem rough_total (V off n : ℕ) :
    total (blockRough V off) n = ∑ i ∈ range (64*n), if (off+i).Coprime V then 1 else 0 := by
  rw [regroup]
  rfl

def countPage (ps : List ℕ) (off k : ℕ) :=
  prefixW 64 (2^k) (rankCounts k (rankFlags off (64*2^k) ps))

theorem countPage_eq (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (off k : ℕ)
    (small : 64*2^k < 2^64-1) :
    countPage ps off k = packed 64 (2^k) (cumulative (blockRough ps.prod off)) := by
  have bounded := total_cap (n:=2^k) (fun i _ => blockRough_le ps.prod off i)
  rw [countPage,rankCounts_flags ps hp]
  apply prefix_eq (by decide)
  exact bounded.trans_lt (by simpa only [Nat.mul_comm 64] using small)

def indicesPage (n : ℕ) := prefixW 64 n (ones 64 n)

theorem indicesPage_eq {n : ℕ} (small : n < 2^64-1) :
    indicesPage n = packed 64 n (fun i => i+1) := by
  have bound : total (fun _ => 1) n < 2^64-1 := by simpa [total] using small
  rw [indicesPage,ones_eq _ _ (by decide),prefix_eq (by decide) _ _ bound]
  apply pack_congr
  intro i _
  simp [cumulative,total]

def pageLE (n x y : ℕ) : Bool :=
  let tag := ones 64 n * 2^63
  decide (((tag+y-x) &&& tag) = tag)

def rankPageCheck (k slope den lower upper word : ℕ) : Bool :=
  let n := 2^k
  let line := slope*indicesPage n
  let cnt := den*word
  pageLE n line (cnt+ones 64 n*lower) && pageLE n cnt (line+ones 64 n*upper)

theorem rankPageCheck_sound {k slope den lower upper V off : ℕ}
    (hline : slope*2^k+upper < 2^63) (hcnt : den*(64*2^k)+lower < 2^63)
    (hn : 2^k < 2^64-1)
    (ok : rankPageCheck k slope den lower upper (packed 64 (2^k) (cumulative (blockRough V off))) = true)
    {i : ℕ} (hi : i < 2^k) :
    slope*(i+1) ≤ den*cumulative (blockRough V off) i + lower ∧
      den*cumulative (blockRough V off) i ≤ slope*(i+1)+upper := by
  let C := cumulative (blockRough V off)
  have lc (j : ℕ) (hj : j < 2^k) : slope*(j+1)+upper < 2^63 :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ hj) _) hline
  have cc (j : ℕ) (hj : j < 2^k) : den*C j+lower < 2^63 := by
    have totalLe : C j ≤ 64*2^k := by
      have first := total_cap (n:=j+1) (fun i _ => blockRough_le V off i)
      exact first.trans (by rw [Nat.mul_comm 64]; exact Nat.mul_le_mul_right _ hj)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ totalLe) _).trans_lt hcnt
  simp only [rankPageCheck,indicesPage_eq hn,scale_pack,constant_eq _ _ _ (by decide : 0 < 64),
    pack_add,Bool.and_eq_true] at ok
  obtain ⟨l,u⟩ := ok
  exact ⟨tagged_le (w:=64) (by decide) (fun j => slope*(j+1)) (fun j => den*C j+lower)
      (fun j h => (Nat.le_add_right _ _).trans_lt (lc j h)) cc (of_decide_eq_true l) hi,
    tagged_le (w:=64) (by decide) (fun j => den*C j) (fun j => slope*(j+1)+upper)
      (fun j h => (Nat.le_add_right _ _).trans_lt (cc j h)) lc (of_decide_eq_true u) hi⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.Boxes

structure UniformTable (q : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ : ℚ) (e : ℕ) where
  slope : ℕ → ℕ
  low : ℕ → ℤ
  high : ℕ → ℤ
  lookup : ∀ a b, a< q → a.Coprime q → b ≤ 1000 →
    let k := bucketFor b
    (slope k:ℚ)/2^40 ≤ ρ*fixedSlope b ∧ ρ*fixedSlope b ≤ (slope k:ℚ)/2^40+1/2^40 ∧
    (low k:ℚ) ≤ fixedOffset false q a b f ρ ∧ fixedOffset true q a b f ρ ≤ (high k:ℚ)
  leading : ∀ b : Fin 1001, 0< b.val →
    2^40*(uniformAllowance e (bucketFor b.val) ρ+1) ≤ slope (bucketFor b.val)*(b.val*10^9)

def rawSlope (s : ℕ → ℚ) (k : ℕ) : ℕ := ⌊s k*2^40⌋₊

set_option maxRecDepth 10000 in
def UniformTable.ofBounds {q : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ : ℚ} {e : ℕ}
    (s lo up : ℕ → ℚ)
    (bounds : ∀ {a b : ℕ}, a< q → a.Coprime q → b ≤ 1000 →
      let k := divisorIndex b
      s k ≤ ρ*fixedSlope b ∧ ρ*fixedSlope b ≤ s k+1/2^40 ∧
      lo k ≤ fixedOffset false q a b f ρ ∧ fixedOffset true q a b f ρ ≤ up k)
    (exactSlope : ∀ k : Fin 157, (rawSlope s k.val:ℚ)/2^40=s k.val)
    (leading : ∀ b : Fin 1001, 0< b.val →
      2^40*(uniformAllowance e (bucketFor b.val) ρ+1) ≤ rawSlope s (bucketFor b.val)*(b.val*10^9)) :
    UniformTable q f ρ e where
  slope := rawSlope s
  low k := ⌊lo k⌋
  high k := ⌈up k⌉
  lookup a b ha hc hb := by
    dsimp only
    obtain ⟨sl,su,fl,fu⟩ := bounds ha hc hb
    have cap := (divisor_rep ⟨b,by omega⟩).2.2
    change divisorIndex b ≤ 156 at cap
    rw [bucketFor_eq hb,exactSlope ⟨divisorIndex b,by omega⟩]
    exact ⟨sl,su,(Int.floor_le (lo (divisorIndex b))).trans fl,fu.trans (Int.le_ceil (up (divisorIndex b)))⟩
  leading := leading

theorem UniformTable.leading_at {q n e : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ : ℚ}
    (t : UniformTable q f ρ e) (hl : 10^11≤ n) (hu : n ≤ 10^12) :
    2^40*(uniformAllowance e (bucketFor (n/10^9)) ρ+1) ≤ t.slope (bucketFor (n/10^9))*n := by
  have low : 0 < n/10^9 := Nat.div_pos (by omega) (by decide)
  have high : n/10^9 ≤ 1000 := (Nat.div_le_div_right hu).trans (by decide)
  exact (t.leading ⟨n/10^9,by omega⟩ low).trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

theorem UniformTable.model {R : ℕ+} {q a w n j e : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ E : ℚ}
    (t : UniformTable q f ρ e) (hf : Rank.RankCorrect q w f) (hw : w∣LogShort.wheel)
    (hW : LogShort.wheel∣w^3) (hq : q∣LogShort.wheel) (ha : a< q) (hc : a.Coprime q)
    (hr : 0≤ ρ) (he : 0≤ E) (bound : E≤ e) (den : Density.ErrorBound q LogShort.wheel (ρ:ℝ) (E:ℝ))
    (hn : 0< n) (hu : n ≤ 10^12) (hj : logBin R n=j) {b : Box} (hb : b=ShortInt.shortBox R q (10^9) a j) :
    let k := bucketFor (n/10^9)
    let budget := uniformAllowance e k ρ+1
    (modelLow R b (affineEnd false R j n ((t.slope k:ℚ)/2^40) budget (t.low k-1:ℤ)) e : ℝ) ≤ FiniteBand.psi q a n ∧
    FiniteBand.psi q a n ≤ (modelHigh R j b (affineEnd true R j n ((t.slope k:ℚ)/2^40) budget (t.high k+1:ℤ)) e : ℝ) := by
  have high : n/10^9 ≤ 1000 := (Nat.div_le_div_right hu).trans (by decide)
  obtain ⟨sl,su,fl,fu⟩ := t.lookup a _ ha hc high
  exact uniform_model_points hf hw hW hq ha hc hr he bound den hn hu hj hb sl su fl fu

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.GroupProduct

open Finset Polynomial PrimePowerAP PrimePowerAP.ScalarLayers PrimePowerAP.BinTransfer

variable {q : ℕ} {g : ResidueTable q}

def dot (w x : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 =>
    let s := dot w x k
    let a := w k
    if a = 0 then s else if a = 1 then s + x k else if a = -1 then s - x k else s + a*x k

theorem dot_eq (w x : ℕ → ℤ) (n : ℕ) : dot w x n = ∑ i ∈ range n, w i * x i := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih, sum_range_succ]
    split_ifs with h₀ h₁ h₂ <;> simp_all [sub_eq_add_neg]

def residue (d bits : ℕ) (z : ℤ) :=
  TraceMachine.difference d bits z.toNat (-z).toNat

theorem residue_eq {d : ℕ} (hd : 0 < d) (bits : ℕ) (z : ℤ) :
    residue d bits z = FactorMixer.normalized (d*2^bits) z := by
  rw [residue, TraceIdentities.difference_eq hd]
  congr 1
  omega

def point (p : GroupProduct g) (bits t : ℕ) (f h : ℕ → ℕ) (square : Bool) : ℕ :=
  let l := dot (p.evaluate t) (fun i => (f i : ℤ)) g.count
  residue p.denominator bits (if square then l^2 else l * dot (p.evaluate t) (fun i => (h i : ℤ)) g.count)

def result (p : GroupProduct g) (bits c : ℕ) (samples : ℕ → ℕ) : ℕ :=
  residue p.denominator bits (dot (p.recover c) (fun t => (samples t : ℤ)) p.points) / p.denominator

theorem result_eq (p : GroupProduct g) (bits : ℕ) (c : Fin g.count) (f h samples : ℕ → ℕ)
    (square : Bool) (same : square = true → f = h)
    (valid : ∀ t < p.points, samples t = point p bits t f h square) :
    result p bits c.val samples =
      Nat.mod (∑ i ∈ range g.count, f i * h (g.difference c.val i)) (2^bits) := by
  let M := p.denominator * 2^bits
  have hm : 0 < M := Nat.mul_pos p.positive (Nat.two_pow_pos _)
  let F := fun i => (f i : ℤ)
  let H := fun i => (h i : ℤ)
  have one (t : ℕ) (ht : t < p.points) :
      (samples t : ℤ) ≡ p.linear F t * p.linear H t [ZMOD (M : ℤ)] := by
    rw [valid t ht, point, residue_eq p.positive]
    cases square with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte, dot_eq, linear, F, H] using
        FactorMixer.normalized_congr hm (p.linear F t * p.linear H t)
    | true =>
      obtain rfl := same rfl
      simpa only [↓reduceIte, dot_eq, linear, F, H, pow_two] using
        FactorMixer.normalized_congr hm (p.linear F t * p.linear F t)
  rw [result, residue_eq p.positive, dot_eq]
  apply FullCyclicReconstruction.read_eq p.positive
  have s := Int.ModEq.sum (s := range p.points) (fun t ht => (one t (mem_range.mp ht)).mul_left (p.recover c.val t))
  rw [p.convolution F H c] at s
  simpa only [F, H, Nat.cast_mul, Nat.cast_sum, M] using s

def row {R : ℕ+} {q a b : ℕ} {grid : Grid R q} (p : GroupProduct grid.group)
    (left : GridRow grid a) (right : GridRow grid b) (square : Bool)
    (same : square = true → left.data = right.data) (samples : ℕ → ℕ)
    (valid : ∀ t < p.points, samples t =
      point p (26*gridSpan grid (a+b)) t (fun i => trim 26 (gridSpan grid (a+b)) (left.data i))
        (fun i => trim 26 (gridSpan grid (a+b)) (right.data i)) square) : GridRow grid (a+b) where
  data c := result p (26*gridSpan grid (a+b)) c samples
  valid c hc := by
    let n := gridSpan grid (a+b)
    let f := fun i => trim 26 n (left.data i)
    let h := fun i => trim 26 n (right.data i)
    have agreement : square = true → f = h := by
      intro hs
      exact congrArg (fun z : ℕ → ℕ => fun i => trim 26 n (z i)) (same hs)
    have eqn := congrArg (fun z : ℕ[X] => z.eval (2^26))
      (grid.group.convolution (B:=10^9) (a:=a) (b:=b) grid.certified (shiftedBin R grid.base) hc)
    change (P grid (a+b) c).eval (2^26) =
      (∑ i ∈ range grid.group.count, P grid a i * P grid b (grid.group.difference c i)).eval (2^26) at eqn
    simp only [eval_finsetSum, eval_mul] at eqn
    have mono {i j : ℕ} (ij : i ≤ j) : gridSpan grid j ≤ gridSpan grid i :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ij) _
    unfold Exact
    rw [result_eq p (26*n) ⟨c,hc⟩ f h samples square agreement valid, pow_mul, eqn]
    apply Nat.ModEq.sum
    intro i hi
    exact (smaller (left.valid i (mem_range.mp hi)) (mono (Nat.le_add_right a b))).mul
      (smaller (right.valid _ (Nat.mod_lt _ grid.group.positive)) (mono (Nat.le_add_left b a)))

end Goldbach.SmallCompositeAP.SortedRows.GroupProduct
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps
open PrimePowerAP.HistSieve PrimePowerAP.BinTransfer PrimePowerAP.PackedPower PrimePowerAP.ScalarLayers
open PrimePowerAP.Edges PrimePowerAP.TileEdges

def blockBase {R : ℕ+} {q : ℕ} (g : Grid R q) (t : ℕ) := g.base+256*t

structure AtomSource {R : ℕ+} {q : ℕ} (g : Grid R q) (d t : ℕ) where
  data : ℕ → ℕ
  exactData : ∀ a < q, data a=packed 26 (256*2^d)
    (fun i => count q (10^9) (logBin R) 1 a (blockBase g t+i))

def projectedSource {R : ℕ+} {q d t : ℕ} (g : Grid R q) (ql : 9 ≤ q) (qu : q ≤ 52)
    {f : ℕ → ℕ} (block : SharedBand.Block (8+d) f)
    (edges : ∀ i, f i=atomEdge R (blockBase g t+i))
    (room : SharedBand.ncycles q block.width ≤ 256) (saved : {v : ℕ // v=projectedFor q block}) :
    AtomSource g d t where
  data a := HistBank.column q (8+d) 26 a saved.val
  exactData a ha := by
    let rows := fun i => countCell q (f i) (f (i+1)-f i)
    have gap (i : ℕ) : f (i+1)-f i ≤ 250*q := by
      simpa only [edges,Nat.add_assoc] using atomEdge_gap g.gap (blockBase g t+i)
    have fit (i : ℕ) (_ : i < 2^(8+d)) : Fits 8 q (rows i) := by
      intro c _
      exact (count_cap g.positive (gap i) _ c).trans_lt (by decide : 250 < 2^8)
    rw [saved.property,projectedFor_eq ql qu block room (fun i _ => gap i),
      HistBank.column_eq rows g.positive ha (by decide) (by omega) fit,
      pow_add,show (2:ℕ)^8=256 by decide]
    apply pack_congr
    intro i _
    have first : 1 < ideal R (blockBase g t+i) :=
      g.first.trans_le (ideal_mono R (by unfold blockBase; omega))
    simpa only [rows,edges,Nat.add_assoc] using (atom_cell ha first).symm

def sourceJoin {R : ℕ+} {q d t : ℕ} {g : Grid R q} (l : AtomSource g d t)
    (r : AtomSource g d (t+2^d)) : AtomSource g (d+1) t where
  data a := l.data a+(r.data a <<< (26*(256*2^d)))
  exactData a ha := by
    let n := 256*2^d
    let f i := count q (10^9) (logBin R) 1 a (blockBase g t+i)
    have right : r.data a=packed 26 n (fun i => f (n+i)) := by
      rw [r.exactData a ha]
      apply pack_congr
      intro i _
      have e : blockBase g (t+2^d)+i=blockBase g t+(n+i) := by unfold blockBase n; ring
      simp only [f,e]
    have left : l.data a=packed 26 n f := l.exactData a ha
    have size : 256*2^(d+1)=n+n := by unfold n; rw [pow_succ]; ring
    change l.data a+(r.data a <<< (26*n))=packed 26 (256*2^(d+1)) f
    rw [left,right,size,Nat.shiftLeft_eq,pow_mul]
    rw [Nat.mul_comm (packed 26 n (fun i => f (n+i)))]
    exact (Packing.split (2^26) n n f).symm

noncomputable def sourceEmpty {R : ℕ+} {q d t : ℕ} (g : Grid R q) (past : g.cap < blockBase g t) :
    AtomSource g d t where
  data _ := 0
  exactData a _ := by
    have zero (i : ℕ) : count q (10^9) (logBin R) 1 a (blockBase g t+i)=0 :=
      atom_count_after_cap (g.cap_eq.trans_lt (by omega))
    simp only [packed,word,zero,zero_mul,sum_const_zero]

noncomputable def initialFromSource {R : ℕ+} {q d : ℕ} (g : Grid R q) (block : AtomSource g d 0)
    (room : g.cap < g.base+256*2^d) : GridRow g 1 where
  data c := trim 26 (gridSpan g 1) (block.data (g.group.residue c))
  valid c hc := by
    have coeff (i : ℕ) : (P g 1 c).coeff i=count q (10^9) (logBin R) 1 (g.group.residue c)
        (blockBase g 0+i) := by simpa only [blockBase,Nat.mul_zero,Nat.add_zero,one_mul] using grid_coeff g hc 1 i
    have vanish (i : ℕ) (late : 256*2^d ≤ i) : (P g 1 c).coeff i=0 := by
      rw [coeff]
      apply atom_count_after_cap
      simp only [blockBase,Nat.mul_zero,Nat.add_zero]
      exact g.cap_eq.trans_lt (by omega)
    unfold Exact
    have reduced : g.group.residue c < q := Nat.mod_lt _ g.positive
    rw [trim_eq,block.exactData (g.group.residue c) reduced,eval_of_vanish _ _ _ vanish]
    apply congrArg (fun v : ℕ => Nat.mod v ((2^26)^(gridSpan g 1)))
    apply pack_congr
    intro i _
    exact (coeff i).symm

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open Finset PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.AtomTuples PrimePowerAP.Packing
open PrimePowerAP.WordOps PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.Boxes
open PrimePowerAP.ScalarLayers PrimePowerAP.PackedPower

abbrev GridFits {R : ℕ+} {q : ℕ} (g : Grid R q) (k c : ℕ) := Fits 26 (gridSpan g k) (P g k c).coeff

namespace SourceSortedMomentsDetails
end SourceSortedMomentsDetails
open SourceSortedMomentsDetails

private theorem SourceSortedMomentsDetails.count_before {R : ℕ+} {q k a i : ℕ} (g : Grid R q) (hi : i < k*g.base) :
    count q (10^9) (logBin R) k a i=0 := by
  rw [count_tuples]
  apply sum_eq_zero
  intro t _
  rw [index_shift g.baseBound t]
  exact ite_eq_right (by intro h; omega)

theorem grid_prefix {R : ℕ+} {q k c : ℕ} (g : Grid R q) (hc : c < g.group.count) (n d : ℕ) :
    (∑ i ∈ range n, (i+d)*count q (10^9) (logBin R) k (g.group.residue c) i) =
      moment (k*g.base+d) (P g k c).coeff (n-k*g.base) := by
  let b := k*g.base
  by_cases hb : b ≤ n
  · have hz : (∑ i ∈ range b, (i+d)*count q (10^9) (logBin R) k (g.group.residue c) i)=0 :=
      sum_eq_zero fun i hi => by rw [count_before g (mem_range.mp hi),mul_zero]
    conv_lhs => rw [show n=b+(n-b) by omega,sum_range_add,hz,zero_add]
    apply sum_congr rfl
    intro i _
    rw [grid_coeff g hc]
    dsimp only [b]
    ring
  · rw [show n-k*g.base=0 by change n-b=0; omega]
    simp only [moment,range_zero,sum_empty]
    exact sum_eq_zero fun i hi => by rw [count_before g ((mem_range.mp hi).trans (lt_of_not_ge hb)),mul_zero]

def gridMoment {R : ℕ+} {q k : ℕ} {g : Grid R q} (row : GridRow g k) (c j : ℕ) (u : Bool) :=
  wideMoment 26 (j+1-delta u k-k*g.base) (k*g.base+beta u k) (row.data c)

theorem gridMoment_eq {R : ℕ+} {q k c j : ℕ} {g : Grid R q} (row : GridRow g k) (hc : c < g.group.count)
    (hj : j ≤ g.lastBin) (top : g.lastBin < 2^25) (fit : GridFits g k c) (u : Bool) :
    gridMoment row c j u = ∑ i ∈ range (j+1-delta u k), (i+beta u k)*count q (10^9) (logBin R) k (g.group.residue c) i := by
  have wordEq := exact_pack (row.valid c hc) fit
  rw [gridMoment,wordEq,wideMoment_eq (by decide) le_rfl
    (show j+1-delta u k-k*g.base ≤ gridSpan g k by unfold gridSpan; omega) (by omega) _ _ fit,
    grid_prefix g hc]

structure GridFamily {R : ℕ+} {q : ℕ} (g : Grid R q) where
  rows : (m : Fin 7) → GridRow g (m.val+1)
  fits : ∀ (m : Fin 7) (c : ℕ), c < g.group.count → GridFits g (m.val+1) c
  lastBound : g.lastBin < 2^25

def gridBox {R : ℕ+} {q : ℕ} {g : Grid R q} (f : GridFamily g) (c j m : ℕ) : Box :=
  if h : m < 7 then ⟨gridMoment (f.rows ⟨m,h⟩) c j false,gridMoment (f.rows ⟨m,h⟩) c j true⟩ else ⟨0,0⟩

def gridShort {R : ℕ+} {q : ℕ} {g : Grid R q} (f : GridFamily g) (c j : ℕ) : Box :=
  Boxes.sum (range 7) (fun m => Boxes.times (ShortInt.coeff m) (gridBox f c j m))

theorem gridShort_eq {R : ℕ+} {q c j : ℕ} {g : Grid R q} (f : GridFamily g) (hc : c < g.group.count) (hj : j ≤ g.lastBin) :
    gridShort f c j = ShortInt.shortBox R q (10^9) (g.group.residue c) j := by
  have term (m : ℕ) (hm : m < 7) : gridBox f c j m=ShortInt.row R q (10^9) (m+1) (g.group.residue c) j := by
    have key : (range (j+1)).filter (fun i => i+(m+1)≤ j) = range (j+1-(m+1)) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    simp only [gridBox,dite_eq_left hm,gridMoment_eq _ hc hj f.lastBound (f.fits ⟨m,hm⟩ c hc),
      ShortInt.row,delta,beta,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,Nat.sub_zero,key]
  simp only [gridShort,ShortInt.shortBox,LogShort.terms,Boxes.sum,Box.mk.injEq]
  constructor <;> apply sum_congr rfl <;> intro m hm <;> rw [term m (mem_range.mp hm)]

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.TileEdges PrimePowerAP.Edges PrimePowerAP.BinTransfer

def referenceWith {q r : ℕ} (coords : ResidueTable q) (valid : coords.Valid) (positive : 0 < q) (hr : HistBank.Good r)
    (space : ((seed r+1:ℕ):ℝ) ≤ Edges.scale*(1+250*(q:ℝ)/10^9)) : Grid (rate r) q where
  toAtomGrid := referenceAtoms positive hr space
  group := coords
  certified := valid
  baseBound := (pin_constants hr).1.ge
  lastBin := startBin r
  pages := (capBin r+65536-baseBin r)/65536
  depth := 8
  cover := by change capBin r < baseBin r+65536*((capBin r+65536-baseBin r)/65536); rcases hr with rfl | rfl | rfl | rfl <;> decide
  slots := by change (capBin r+65536-baseBin r)/65536 ≤ 2^8; rcases hr with rfl | rfl | rfl | rfl <;> decide

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

def endChoice (u : Bool) (R j T C φ : ℕ) :=
  decide (0 ≤ (if u then highSlope else lowSlope) R j T C φ)

theorem endChoice_between (u : Bool) (R T C φ : ℕ) {l j h : ℕ} (a : l ≤ j) (b : j ≤ h)
    {choice : Bool} (first : endChoice u R l T C φ=choice) (last : endChoice u R h T C φ=choice) :
    endChoice u R j T C φ=choice := by
  have scale : (0:ℤ) ≤ φ*840*(C:ℤ) := by positivity
  have lo (v z : ℕ) (vz : v ≤ z) : lowSlope R z T C φ ≤ lowSlope R v T C φ := by
    unfold lowSlope
    gcongr
  have up (v z : ℕ) (vz : v ≤ z) : highSlope R v T C φ ≤ highSlope R z T C φ := by
    unfold highSlope
    gcongr
  cases u <;> cases choice <;> simp only [endChoice,Bool.false_eq_true,ite_false,ite_true,
    decide_eq_true_eq,decide_eq_false_iff_not,not_le] at *
  · exact (lo l j a).trans_lt first
  · exact last.trans (lo j h b)
  · exact (up j h b).trans_lt last
  · exact first.trans (up l j a)

theorem criticalEdge_choice (u : Bool) (R j T C φ x y : ℕ) (v : Bool)
    (agrees : endChoice u R j T C φ=v) :
    criticalEdge u R j T C φ x y=if v then y else x := by
  subst v
  simp only [endChoice,criticalEdge,decide_eq_true_eq]

theorem coverTarget_uniform (u : Bool) (R j x y φ e b : ℕ) (s t : ℕ → ℕ) (o : Bool → ℕ → ℤ)
    (a : b*10^9 ≤ x) (c : x < (b+1)*10^9) (d : b*10^9 < y) (f : y ≤ (b+1)*10^9) :
    coverTarget u R j x y φ e s t o =
      (if u then binHighTarget else binLowTarget) R j x (y-1) (2^40) (s (bucketFor b))
        (t (bucketFor b)) e φ (o u (bucketFor b)) := by
  have lo : x/10^9=b := by omega
  have hi : (y-1)/10^9=b := by omega
  rw [coverTarget,lo,hi,Nat.sub_self,bucketTarget,subintervalTarget,max_eq_left a,min_eq_left (by omega)]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

def laneComparisons (w h n x y : ℕ) :=
  slice w n h 1 (ones w n*2^h+y-x)

namespace SourcePackedSelectionDetails
end SourcePackedSelectionDetails
open SourcePackedSelectionDetails

private theorem SourcePackedSelectionDetails.comparisonDigit {h x y : ℕ} (hx : x < 2^h) (hy : y < 2^h) :
    Nat.mod ((2^h+y-x) >>> h) 2 = if x ≤ y then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  by_cases le : x ≤ y
  · have e : 2^h+y-x=(y-x)+2^h := by omega
    rw [ite_eq_left le,e,Nat.add_div_right _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (by omega : y-x < 2^h)]
  · rw [ite_eq_right le,Nat.div_eq_of_lt (by omega : 2^h+y-x < 2^h)]

theorem laneComparisons_eq {w h n : ℕ} (room : h+1 ≤ w) (x y : ℕ → ℕ)
    (sx : Fits h n x) (sy : Fits h n y) :
    laneComparisons w h n (packed w n x) (packed w n y)=packed w n (fun i => if x i ≤ y i then 1 else 0) := by
  let diff := fun i => 2^h+y i-x i
  have safe (i : ℕ) (hi : i < n) : x i ≤ 2^h+y i := by have := sx i hi; omega
  have fit : Fits w n diff := by
    intro i hi
    have cap := Nat.pow_le_pow_right (by decide : 0 < 2) room
    rw [pow_succ,Nat.mul_two] at cap
    have := sy i hi
    dsimp [diff]
    omega
  rw [laneComparisons,constant_eq _ _ _ (by omega),pack_add,pack_sub _ _ _ _ safe,
    slice_eq (by omega) h 1 diff fit room]
  apply pack_congr
  intro i hi
  exact comparisonDigit (sx i hi) (sy i hi)

def selectedLanes (w flags data : ℕ) := data &&& (flags*(2^w-1))

theorem selectedLanes_eq {w n : ℕ} (wp : 0 < w) (yes : ℕ → Bool) (f : ℕ → ℕ) (fit : Fits w n f) :
    selectedLanes w (packed w n (fun i => if yes i then 1 else 0)) (packed w n f) =
      packed w n (fun i => if yes i then f i else 0) := by
  let m := fun i => (if yes i then 1 else 0)*(2^w-1)
  have mf : Fits w n m := by
    intro i _
    dsimp only [m]
    cases yes i <;> simp only [ite_true,Bool.false_eq_true,ite_false,zero_mul,one_mul]
    all_goals have := Nat.two_pow_pos w; omega
  rw [selectedLanes,pack_scale,word_and wp f m fit mf]
  apply pack_congr
  intro i hi
  dsimp only [m]
  cases yes i
  · simp
  · simp only [ite_true,one_mul]
    rw [← Nat.one_shiftLeft,mask_mod,Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (fit i hi)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

def UniformTable.budget {q e : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ : ℚ}
    (_ : UniformTable q f ρ e) (k : ℕ) := uniformAllowance e k ρ+1

def UniformTable.offset {q e : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ : ℚ}
    (t : UniformTable q f ρ e) (upper : Bool) (k : ℕ) : ℤ :=
  if upper then t.high k+1 else t.low k-1

def UniformTable.target {q e : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ : ℚ}
    (t : UniformTable q f ρ e) (upper : Bool) (R seed j φ : ℕ) :=
  coverTarget upper R j (enclosedLow seed j) (enclosedEnd seed j) φ e t.slope t.budget t.offset

theorem UniformTable.cell {R : ℕ+} {q a w n j e seed φ : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ E : ℚ}
    (t : UniformTable q f ρ e) (unitOk : Covers R 1 (unit seed)) (hp : 0< φ) (tot : q.totient=φ)
    (hf : Rank.RankCorrect q w f) (hw : w∣LogShort.wheel) (hW : LogShort.wheel∣w^3) (hq : q∣LogShort.wheel)
    (ha : a< q) (hc : a.Coprime q) (hr : 0≤ ρ) (he : 0≤ E) (bound : E≤ e)
    (den : Density.ErrorBound q LogShort.wheel (ρ:ℝ) (E:ℝ)) (hl : 10^11≤ n) (hu : n ≤ 10^12)
    (hj : logBin R n=j) {b : Box} (hb : b=ShortInt.shortBox R q (10^9) a j)
    (low : t.target false R seed j φ≤ b.lo) (high : b.hi≤ t.target true R seed j φ) :
    |FiniteBand.psi q a n-(n:ℝ)/q.totient|≤4*Real.sqrt n := by
  obtain ⟨l,u⟩ := bin_enclosure unitOk hl hu hj
  have model := t.model hf hw hW hq ha hc hr he bound den (by omega) hu hj hb
  exact coverTarget_cell t.slope t.budget t.offset hp tot l u (t.leading_at hl hu) model low high

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open Finset PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Packing PrimePowerAP.ScalarLayers
open PrimePowerAP.NodeMoments PrimePowerAP.MomentWords PrimePowerAP.PackedPower

namespace SourceSortedSamplesDetails
end SourceSortedSamplesDetails
open SourceSortedSamplesDetails

private theorem SourceSortedSamplesDetails.moment_eq {R : ℕ+} {q k c j : ℕ} {g : Grid R q} (r : GridRow g k) (hc : c < g.group.count)
    (hj : j ≤ g.lastBin) (top : g.lastBin < 2^25) (fit : GridFits g k c) (u : Bool) :
    gridMoment r c j u = moment (k*g.base+beta u k) (P g k c).coeff (j+1-delta u k-k*g.base) := by
  rw [gridMoment_eq r hc hj top fit,grid_prefix g hc]

theorem gridMoment_bound {R : ℕ+} {q k c j : ℕ} {g : Grid R q} (r : GridRow g k) (hc : c < g.group.count)
    (hj : j ≤ g.lastBin) (top : g.lastBin < 2^25) (fit : GridFits g k c) (offset : k*g.base+k ≤ 2^25) (u : Bool) :
    gridMoment r c j u ≤ 2^77 := by
  rw [moment_eq r hc hj top fit]
  let n := j+1-delta u k-k*g.base
  have room : n ≤ gridSpan g k := by unfold n gridSpan; omega
  have rangeBound : n ≤ 2^25 := by unfold n; omega
  have b : beta u k ≤ k := by cases u <;> simp [beta]
  have val (i : ℕ) (hi : i< n) : (k*g.base+beta u k+i)*(P g k c).coeff i ≤ (2^26)*(2^26) :=
    Nat.mul_le_mul (by omega) (fit i (hi.trans_le room)).le
  exact (total_cap val).trans ((Nat.mul_le_mul_right _ rangeBound).trans (by decide))

def sampledGridWord {R : ℕ+} {q k : ℕ} {g : Grid R q} (r : GridRow g k) (c j depth len : ℕ) (u : Bool) :=
  let b := k*g.base
  if b+delta u k ≤ j+1 then wideSamples 26 depth len (j+1-delta u k-b) (b+beta u k) (r.data c)
  else if j+4*len+1 ≤ b then 0 else packed 104 (len+1) (fun i => gridMoment r c (j+4*i) u)

theorem sampledGridWord_eq {R : ℕ+} {q k c j depth len : ℕ} {g : Grid R q} (r : GridRow g k) (hc : c < g.group.count)
    (hk : k ≤ 7) (hj : j+4*len ≤ g.lastBin) (gridLimit : g.lastBin+8 ≤ 2^25)
    (fit : GridFits g k c) (cap : 4*len ≤ 2^24) (room : len ≤ 2^depth) (u : Bool) :
    sampledGridWord r c j depth len u=packed 104 (len+1) (fun i => gridMoment r c (j+4*i) u) := by
  unfold sampledGridWord
  dsimp only
  split
  · next h =>
      have b : beta u k ≤ k := by cases u <;> simp [beta]
      rw [exact_pack (r.valid c hc) fit,
        wideSamples_eq (start:=j+1-delta u k-k*g.base) (offset:=k*g.base+beta u k) (by decide) le_rfl
          (show j+1-delta u k-k*g.base+4*len ≤ gridSpan g k by unfold gridSpan; omega)
          (by omega) (by omega) cap room _ fit]
      apply pack_congr
      intro i hi
      rw [moment_eq r hc (by omega) (by omega) fit]
      congr 1 <;> omega
  · split
    · next h =>
        symm
        unfold packed word
        apply sum_eq_zero
        intro i hi
        have bound := mem_range.mp hi
        change gridMoment r c (j+4*i) u * (2^104)^i=0
        rw [moment_eq (j:=j+4*i) r hc (by omega) (by omega) fit,
          show j+4*i+1-delta u k-k*g.base=0 by omega]
        simp [moment]
    · rfl

structure GridBatch {R : ℕ+} {q : ℕ} (g : Grid R q) (c j len : ℕ) where
  family : GridFamily g
  data : Fin 7 → Bool → ℕ
  valid : ∀ m u, data m u=packed 104 (len+1) (fun i => gridMoment (family.rows m) c (j+4*i) u)

def gridBatch {R : ℕ+} {q c j len depth : ℕ} {g : Grid R q} (f : GridFamily g) (hc : c < g.group.count)
    (hj : j+4*len ≤ g.lastBin) (limit : g.lastBin+8 ≤ 2^25) (cap : 4*len ≤ 2^24) (room : len ≤ 2^depth) :
    GridBatch g c j len where
  family := f
  data m u := sampledGridWord (f.rows m) c j depth len u
  valid m u := sampledGridWord_eq _ hc m.isLt hj limit (f.fits m c hc) cap room u

def memoGridBatch {R : ℕ+} {q c j len : ℕ} {g : Grid R q} (b : GridBatch g c j len)
    (saved : (m : Fin 7) → (u : Bool) → {v : ℕ // v=b.data m u}) : GridBatch g c j len where
  family := b.family
  data m u := (saved m u).val
  valid m u := (saved m u).property.trans (b.valid m u)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Mesh PrimePowerAP.Edges

def grid15 : Grid 1048576 15 where
  toAtomGrid := atomGrid15
  group := residueMap15
  certified := residueMap15_valid
  baseBound := atom_base9_eq.ge
  lastBin := 28973225
  pages := 272
  depth := 9
  cover := by decide
  slots := by decide

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.SieveLanes

def quotientWord (n divisor data : ℕ) :=
  slice 384 n 192 144 (data*(2^192/divisor+1))

theorem quotientWord_eq {n divisor : ℕ} (pos : 0 < divisor) (small : divisor ≤ 2^48)
    (f : ℕ → ℕ) (fit : Fits 144 n f) :
    quotientWord n divisor (packed 384 n f)=packed 384 n (fun i => f i/divisor) := by
  let m := 2^192/divisor+1
  have ml : 2^192 ≤ divisor*m := by
    rw [Nat.mul_comm]
    exact ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((2^192)/divisor))).le
  have mh : divisor*m ≤ 2^192+divisor := by
    dsimp only [m]
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have mb : m ≤ 2^193 :=
    (Nat.add_le_add_right (Nat.div_le_self (2^192) divisor) 1).trans (by decide)
  have prodFit : Fits 384 n (fun i => f i*m) := by
    intro i h
    exact (Nat.mul_le_mul (fit i h).le mb).trans_lt (by decide : 2^144*2^193 < 2^384)
  rw [quotientWord,pack_scale,slice_eq (by decide) 192 144 _ prodFit (by decide)]
  apply pack_congr
  intro i hi
  have cap : f i*divisor < 2^192 := by
    exact (Nat.mul_le_mul_left _ small).trans_lt ((Nat.mul_lt_mul_of_pos_right (fit i hi)
      (by decide : 0 < 2^48)).trans_le (by decide))
  rw [Nat.shiftRight_eq_div_pow,magic_div pos (by decide) ml mh cap]
  exact Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (fit i hi))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.RotateRows

def rootSearch (x : ℕ) : ℕ → ℕ → ℕ
  | 0,r => r
  | k+1,r => let t := r+2^k
             rootSearch x k (if t*t ≤ x then t else r)

theorem rootSearch_eq (x k r : ℕ) (lo : r*r ≤ x) (hi : x < (r+2^k)*(r+2^k)) :
    rootSearch x k r=x.sqrt := by
  induction k generalizing r with
  | zero =>
    change r=x.sqrt
    exact Nat.eq_sqrt.mpr ⟨lo,by simpa only [pow_zero] using hi⟩
  | succ k ih =>
    rw [rootSearch]
    split
    · next low =>
        apply ih _ low
        simpa only [pow_succ,Nat.mul_two,Nat.add_assoc] using hi
    · next high => exact ih r lo (by omega)

def rootWords (w h n x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,r,_ => r
  | k+1,r,s =>
    let t := 2^k
    load (r*(2*t)+ones w n*(t*t)) fun inc =>
    load (laneComparisons w h n (s+inc) x) fun ok =>
      rootWords w h n x k (r+ok*t) (s+selectedLanes w ok inc)

theorem rootWords_eq {w h n : ℕ} (room : h+1 ≤ w) (x : ℕ → ℕ) (fit : Fits h n x)
    (k : ℕ) (r : ℕ → ℕ) (cap : ∀ i < n, (r i+2^k)*(r i+2^k) ≤ 2^h) :
    rootWords w h n (packed w n x) k (packed w n r) (packed w n (fun i => r i*r i)) =
      packed w n (fun i => rootSearch (x i) k (r i)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    let t := 2^k
    let inc (i : ℕ) := r i*(2*t)+t*t
    let trial (i : ℕ) := r i*r i+inc i
    let yes (i : ℕ) := decide (trial i ≤ x i)
    let next (i : ℕ) := if trial i ≤ x i then r i+t else r i
    have tp : 0 < t := Nat.two_pow_pos _
    have square (i : ℕ) : trial i=(r i+t)*(r i+t) := by dsimp only [trial,inc]; ring
    have large (i : ℕ) (hi : i < n) := cap i hi
    have trialFit : Fits h n trial := by
      intro i hi
      rw [square]
      apply (Nat.mul_self_lt_mul_self (show r i+t < r i+2^(k+1) by rw [pow_succ,Nat.mul_two]; dsimp [t] at *; omega)).trans_le
      exact large i hi
    have incFit : Fits w n inc := by
      intro i hi
      exact ((Nat.le_add_left _ (r i*r i)).trans_lt (trialFit i hi)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    have incEq : packed w n r*(2*t)+ones w n*(t*t)=packed w n inc := by
      rw [pack_scale,constant_eq _ _ _ (by omega),pack_add]
    have trialEq : packed w n (fun i => r i*r i)+packed w n inc=packed w n trial := pack_add ..
    have selectEq := selectedLanes_eq (by omega : 0 < w) yes inc incFit
    simp only [yes,decide_eq_true_eq] at selectEq
    have nextEq : packed w n r+packed w n (fun i => if trial i ≤ x i then 1 else 0)*t=packed w n next := by
      rw [pack_scale,pack_add]
      apply pack_congr
      intro i _
      by_cases v : trial i ≤ x i <;> simp [next,v]
    have sqEq : packed w n (fun i => r i*r i)+packed w n (fun i => if trial i ≤ x i then inc i else 0) =
        packed w n (fun i => next i*next i) := by
      rw [pack_add]
      apply pack_congr
      intro i _
      by_cases v : trial i ≤ x i
      · simpa only [next,ite_eq_left v] using square i
      · simp [next,v]
    have nextCap (i : ℕ) (hi : i < n) : (next i+t)*(next i+t) ≤ 2^h := by
      apply (Nat.mul_self_le_mul_self ?_).trans (large i hi)
      rw [pow_succ,Nat.mul_two]
      dsimp only [next]
      split <;> dsimp [t] <;> omega
    rw [rootWords,load_eq,incEq,load_eq,trialEq,laneComparisons_eq room trial x trialFit fit,
      selectEq,nextEq,sqEq,ih next nextCap]
    apply pack_congr
    intro i _
    rw [rootSearch]
    simp only [next,square,t]

def packedRoots (n data : ℕ) := rootWords 96 44 n data 22 0 0

theorem packedRoots_eq {n : ℕ} (x : ℕ → ℕ) (fit : Fits 44 n x) :
    packedRoots n (packed 96 n x)=packed 96 n (fun i => (x i).sqrt) := by
  have zero : packed 96 n (fun _ => 0)=0 := by simp [packed,word]
  have h := rootWords_eq (w:=96) (by decide : 44+1 ≤ 96) x fit 22 (fun _ => 0) (by intro i hi; decide)
  simp only [Nat.zero_mul,zero] at h
  rw [packedRoots,h]
  apply pack_congr
  intro i hi
  exact rootSearch_eq _ _ _ (by simp) (by simpa using fit i hi)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Boxes PrimePowerAP.Packing PrimePowerAP.PackedPower
open PrimePowerAP.WordOps PrimePowerAP.LaneTools

theorem gridBatch_check {R : ℕ+} {q c j len i : ℕ} {g : Grid R q}
    (b : GridBatch g c j len) (hc : c< g.group.count) (top : j+4*len≤ g.lastBin)
    (offset : 7*g.base+7 ≤ 2^25) (large : g.lastBin < 2^25) (hi : i≤ len)
    (upper : Bool) (f : ℕ → ℤ) (target : ℕ)
    (eqn : target=packed 104 (len+1) (fun k => clippedTarget (f k)))
    (ok : signedWordCheck upper 104 (len+1) target (sideWord b.data upper false) (sideWord b.data upper true)=true) :
    let z := ShortInt.shortBox R q (10^9) (g.group.residue c) (j+4*i)
    if upper then z.hi≤ f i else f i≤ z.lo := by
  let v (m : Fin 7) (u : Bool) (t : ℕ) := gridMoment (b.family.rows m) c (j+4*t) u
  have small (m : Fin 7) (u : Bool) (t : ℕ) (ht : t< len+1) : v m u t ≤ 2^77 := by
    have bnd := Nat.mul_le_mul_right g.base (show m.val+1 ≤ 7 by omega)
    exact gridMoment_bound _ hc (by omega) large (b.family.fits m c hc) (by omega) u
  have check := word_comparison (by decide : 96 ≤ 104) (Nat.lt_succ_of_le hi) upper b.data v b.valid small f target eqn ok
  let vals (m : Fin 7) (u : Bool) := v m u i
  have box : gridShort b.family c (j+4*i)=signedMomentBox vals := rfl
  have side := signedMomentBox_eq vals upper
  rw [← box,gridShort_eq b.family hc (by omega)] at side
  dsimp only
  cases upper
  · exact check.trans_eq side
  · exact side.symm.trans_le check

def wordDepth {R : ℕ+} (l : BandLayout R) (p : Fin 4) (s : Fin 3) := (l.length p s).log2+1

structure LayoutRoom {R : ℕ+} {q : ℕ} (g : Grid R q) (l : BandLayout R) : Prop where
  limit : g.lastBin+8 ≤ 2^25
  offset : 7*g.base+7 ≤ 2^25
  shape : ∀ p s, l.firstBin p s+4*l.length p s≤ g.lastBin ∧
    4*l.length p s ≤ 2^24 ∧ l.length p s+1 ≤ 2^(wordDepth l p s)

abbrev LayoutBatches {R : ℕ+} {q : ℕ} (g : Grid R q) (l : BandLayout R) (c : ℕ) :=
  (p : Fin 4) → (s : Fin 3) → GridBatch g c (l.firstBin p s) (l.length p s)

def buildLayoutBatch {R : ℕ+} {q c : ℕ} {g : Grid R q} {l : BandLayout R}
    (room : LayoutRoom g l) (family : GridFamily g) (hc : c< g.group.count) : LayoutBatches g l c := fun p s =>
  gridBatch (depth:=wordDepth l p s) family hc (room.shape p s).1 room.limit (room.shape p s).2.1
    (Nat.le_trans (Nat.le_succ _) (room.shape p s).2.2)

def GridPhaseCheck {R : ℕ+} {q c : ℕ} {g : Grid R q} {l : BandLayout R}
    (b : LayoutBatches g l c) (f : Bool → ℕ → ℤ) (p : Fin 4) (s : Fin 3) (u : Bool) : Prop :=
  signedWordCheck u 104 (l.length p s+1) (l.word 104 (wordDepth l p s) p s (f u))
    (sideWord (b p s).data u false) (sideWord (b p s).data u true)=true

theorem checks_from_grid {R : ℕ+} {q c : ℕ} {g : Grid R q} {l : BandLayout R} (room : LayoutRoom g l)
    (b : LayoutBatches g l c) (hc : c< g.group.count) (f : Bool → ℕ → ℤ)
    (tests : ∀ p s u, GridPhaseCheck b f p s u) : LayoutChecks l q (g.group.residue c) f := by
  intro p s i hi
  have large := room.limit
  have side (u : Bool) := gridBatch_check (b p s) hc (room.shape p s).1 room.offset (by omega) hi u
    (fun t => f u (l.firstBin p s+4*t)) (l.word 104 (wordDepth l p s) p s (f u))
    (l.word_eq p s (by decide) (room.shape p s).2.2 (f u)) (tests p s u)
  exact ⟨side false,side true⟩

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.MomentWords

def CellLinearForm.natural (f : CellLinearForm) (part : ℤ → ℕ) (i edge root : ℕ) :=
  part f.constant+i*part f.index+edge*part f.edge+(i*edge)*part f.indexEdge+root*part f.root

theorem CellLinearForm.difference (f : CellLinearForm) (i edge root : ℕ) :
    f.natural Int.toNat i edge root-f.natural (fun z => (-z).toNat) i edge root=(f.value i edge root).toNat := by
  have equality : (f.natural Int.toNat i edge root:ℤ)-f.natural (fun z => (-z).toNat) i edge root=f.value i edge root := by
    simp only [natural,value,Nat.cast_add,Nat.cast_mul]
    linear_combination Int.toNat_sub_toNat_neg f.constant + (i:ℤ)*Int.toNat_sub_toNat_neg f.index +
      (edge:ℤ)*Int.toNat_sub_toNat_neg f.edge + (i:ℤ)*edge*Int.toNat_sub_toNat_neg f.indexEdge +
      (root:ℤ)*Int.toNat_sub_toNat_neg f.root
  rw [← equality,Int.toNat_sub]

theorem CellLinearForm.monotone (f : CellLinearForm) (part : ℤ → ℕ) {i j a b x y : ℕ}
    (ij : i ≤ j) (ab : a ≤ b) (xy : x ≤ y) : f.natural part i a x ≤ f.natural part j b y := by
  unfold natural
  gcongr

def CellLinearForm.word (f : CellLinearForm) (part : ℤ → ℕ) (d edge root : ℕ) :=
  let unit := ones 384 (2^d)
  unit*part f.constant+weighted d 384 unit*part f.index+edge*part f.edge+
    weighted d 384 edge*part f.indexEdge+root*part f.root

theorem CellLinearForm.word_eq (f : CellLinearForm) (part : ℤ → ℕ) (d : ℕ)
    (edge root : ℕ → ℕ) (fit : Fits 384 (2^d) edge) :
    f.word part d (packed 384 (2^d) edge) (packed 384 (2^d) root)=
      packed 384 (2^d) (fun i => f.natural part i (edge i) (root i)) := by
  rw [word,ones_eq 384 (2^d) (by decide),weighted_ok _ _ (by decide) _ (fun _ _ => by decide),
    weighted_ok _ _ (by decide) _ fit]
  simp only [pack_scale,pack_add,Nat.mul_one,one_mul,natural]

def clippedDifference (w h n pos neg : ℕ) :=
  let live := laneComparisons w h n neg pos
  selectedLanes w live pos-selectedLanes w live neg

theorem clippedDifference_eq {w h n : ℕ} (room : h+1 ≤ w) (pos neg : ℕ → ℕ)
    (pfit : Fits h n pos) (nfit : Fits h n neg) :
    clippedDifference w h n (packed w n pos) (packed w n neg)=packed w n (fun i => pos i-neg i) := by
  let use := fun i => decide (neg i ≤ pos i)
  have grow {f : ℕ → ℕ} (fit : Fits h n f) : Fits w n f :=
    fun i hi => (fit i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have a := selectedLanes_eq (by omega : 0 < w) use pos (grow pfit)
  have b := selectedLanes_eq (by omega : 0 < w) use neg (grow nfit)
  simp only [use,decide_eq_true_eq] at a b
  rw [clippedDifference,laneComparisons_eq room neg pos nfit pfit,a,b,pack_sub]
  · apply pack_congr
    intro i _
    by_cases h : neg i ≤ pos i <;> simp [h] <;> omega
  · intro i _
    by_cases h : neg i ≤ pos i <;> simp [h]

def CellLinearForm.numerator (f : CellLinearForm) (d edge root : ℕ) :=
  clippedDifference 384 144 (2^d) (f.word Int.toNat d edge root) (f.word (fun z => (-z).toNat) d edge root)

theorem CellLinearForm.numerator_eq (f : CellLinearForm) {d : ℕ} (edge root : ℕ → ℕ)
    (edgeFit : Fits 43 (2^d) edge) (rootFit : Fits 22 (2^d) root)
    (psmall : f.natural Int.toNat (2^d) (2^43) (2^22) < 2^144)
    (nsmall : f.natural (fun z => (-z).toNat) (2^d) (2^43) (2^22) < 2^144) :
    f.numerator d (packed 384 (2^d) edge) (packed 384 (2^d) root)=
      packed 384 (2^d) (fun i => (f.value i (edge i) (root i)).toNat) := by
  have fit : Fits 384 (2^d) edge := fun i h => (edgeFit i h).trans (by decide : 2^43 < 2^384)
  have bound (part : ℤ → ℕ) (small : f.natural part (2^d) (2^43) (2^22) < 2^144) :
      Fits 144 (2^d) (fun i => f.natural part i (edge i) (root i)) :=
    fun i hi => (f.monotone part hi.le (edgeFit i hi).le (rootFit i hi).le).trans_lt small
  rw [numerator,f.word_eq _ _ _ _ fit,f.word_eq _ _ _ _ fit,
    clippedDifference_eq (by decide) _ _ (bound _ psmall) (bound _ nsmall)]
  apply pack_congr
  intro i _
  exact f.difference i (edge i) (root i)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

def allEdges (n codes : ℕ) : Bool :=
  let unit := ones 96 n
  let tag := unit*2^95
  decide (((tag+codes-unit) &&& tag)=tag)

structure GeometryColumns (n : ℕ) (x y : ℕ → ℕ) where
  lower : ℕ
  stop : ℕ
  root : ℕ
  lower_eq : lower=packed 96 n x
  stop_eq : stop=packed 96 n y
  root_eq : root=packed 96 n (fun i => (x i).sqrt)
  lowerFit : Fits 43 n x
  stopFit : Fits 43 n y

def decodeGeometry (n codes : ℕ) (x y : ℕ → ℕ)
    (values : codes=packed 96 n (fun i => encodeEdges (x i) (y i))) (live : allEdges n codes=true) :
    GeometryColumns n x y := by
  let raw := codes-ones 96 n
  let lo := slice 96 n 0 43 raw
  let hi := slice 96 n 43 43 raw
  have good (i : ℕ) (hb : i < n) : 1 ≤ encodeEdges (x i) (y i) := by
    have keep := of_decide_eq_true live
    rw [values,ones_eq 96 n (by decide)] at keep
    apply tagged_le (w:=96) (by decide) (fun _ => 1) (fun j => encodeEdges (x j) (y j))
      (fun _ _ => by decide) (fun j _ => (encodeEdges_le _ _).trans_lt (by decide)) _ hb
    simpa only [← ones_eq 96 n (by decide)] using keep
  have bounds (i : ℕ) (hb : i < n) : x i < 2^43 ∧ y i < 2^43 := by
    have ok := good i hb
    unfold encodeEdges at ok
    split at ok <;> first | assumption | omega
  let code (i : ℕ) := x i+2^43*y i
  have rawEq : raw=packed 96 n code := by
    rw [show raw=codes-ones 96 n from rfl,values,ones_eq 96 n (by decide),pack_sub _ _ _ _ good]
    apply pack_congr
    intro i hb
    simp only [encodeEdges,ite_eq_left (bounds i hb),Nat.add_sub_cancel,code]
  have room : Fits 96 n code := by
    intro i hb
    obtain ⟨small,cap⟩ := bounds i hb
    dsimp only [code]
    omega
  have lEq : lo=packed 96 n x := by
    rw [show lo=slice 96 n 0 43 raw from rfl,rawEq,slice_eq (by decide) 0 43 code room (by decide)]
    apply pack_congr
    intro i hb
    simp only [code,Nat.shiftRight_zero,add_left_mod]
    exact Nat.mod_eq_of_lt (bounds i hb).1
  have hEq : hi=packed 96 n y := by
    rw [show hi=slice 96 n 43 43 raw from rfl,rawEq,slice_eq (by decide) 43 43 code room (by decide)]
    apply pack_congr
    intro i hb
    simp only [code,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos 43),
      Nat.div_eq_of_lt (bounds i hb).1,Nat.zero_add]
    exact Nat.mod_eq_of_lt (bounds i hb).2
  refine ⟨lo,hi,packedRoots n lo,lEq,hEq,?_,fun i h => (bounds i h).1,fun i h => (bounds i h).2⟩
  rw [lEq,packedRoots_eq x (fun i hi => (bounds i hi).1.trans (by decide : 2^43 < 2^44))]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP

def FastGridCheck {R : ℕ+} {q c : ℕ} {g : Grid R q} {l : BandLayout R}
    (b : LayoutBatches g l c) (φ e : ℕ) (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ)
    (p : Fin 4) (s : Fin 3) (u : Bool) : Prop :=
  signedWordCheck u 104 (l.length p s+1) (phaseCover l 104 φ e slope budget off p s u)
    (sideWord (b p s).data u false) (sideWord (b p s).data u true)=true

theorem fast_grid_checks {R : ℕ+} {q c : ℕ} {g : Grid R q} {l : BandLayout R}
    (shape : LayoutRoom g l) (scan : ScanRoom l) (b : LayoutBatches g l c) (hc : c < g.group.count)
    (φ e : ℕ) (slope budget : ℕ → ℕ) (off : Bool → ℕ → ℤ)
    (tests : ∀ p s u, FastGridCheck b φ e slope budget off p s u) :
    LayoutChecks l q (g.group.residue c) (fun u j =>
      coverTarget u R j (enclosedLow l.seed j) (enclosedEnd l.seed j) φ e slope budget off) := by
  apply checks_from_grid shape b hc
  intro p s u
  obtain ⟨start,room⟩ := scan p s
  unfold GridPhaseCheck
  rw [← l.scanned_eq u 104 (wordDepth l p s) φ e slope budget off p s (by decide) (shape.shape p s).2.2 start (by omega)]
  exact tests p s u

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.RotateRows

def capWords (n data : ℕ) :=
  data-clippedDifference 384 144 n data (ones 384 n*2^91)

theorem capWords_eq {n : ℕ} (f : ℕ → ℕ) (fit : Fits 144 n f) :
    capWords n (packed 384 n f)=packed 384 n (fun i => min (2^91) (f i)) := by
  rw [capWords,ones_eq 384 n (by decide),pack_scale]
  simp only [one_mul]
  rw [clippedDifference_eq (by decide) _ _ fit (fun _ _ => by decide),pack_sub]
  · apply pack_congr
    intro i _
    omega
  · intro i _
    exact Nat.sub_le _ _

namespace SourceCellValuesDetails
end SourceCellValuesDetails
open SourceCellValuesDetails

private theorem SourceCellValuesDetails.divNatural (z : ℤ) (D : ℕ) (pos : 0 < D) :
    z.toNat/D=(z/(D:ℤ)).toNat := by
  cases z with
  | ofNat n => exact congrArg Int.toNat (Int.natCast_ediv n D)
  | negSucc n =>
    have h : (Int.negSucc n)/(D:ℤ) < 0 :=
      (Int.ediv_lt_iff_lt_mul (show (0:ℤ) < D by exact_mod_cast pos)).mpr (by simp)
    simp only [Int.toNat_negSucc,Nat.zero_div,Int.toNat_eq_zero.mpr h.le]

def CellLinearForm.targets (f : CellLinearForm) (d w D edge root : ℕ) :=
  load (f.numerator d edge root) fun a =>
    load (quotientWord (2^d) D a) fun b => compact d 384 w (capWords (2^d) b)

theorem CellLinearForm.targets_eq (f : CellLinearForm) {d w D : ℕ} (pos : 0 < D) (small : D ≤ 2^48)
    (wide : 92 ≤ w) (thin : w ≤ 384) (edge root : ℕ → ℕ)
    (edgeFit : Fits 43 (2^d) edge) (rootFit : Fits 22 (2^d) root)
    (psmall : f.natural Int.toNat (2^d) (2^43) (2^22) < 2^144)
    (nsmall : f.natural (fun z => (-z).toNat) (2^d) (2^43) (2^22) < 2^144) :
    f.targets d w D (packed 384 (2^d) edge) (packed 384 (2^d) root) =
      packed w (2^d) (fun i => (min (2^91:ℤ) (f.value i (edge i) (root i)/(D:ℤ))).toNat) := by
  let a := fun i => (f.value i (edge i) (root i)).toNat
  have aFit : Fits 144 (2^d) a := by
    intro i hi
    change (f.value i (edge i) (root i)).toNat < 2^144
    rw [← f.difference]
    exact (Nat.sub_le _ _).trans_lt ((f.monotone Int.toNat hi.le (edgeFit i hi).le (rootFit i hi).le).trans_lt psmall)
  have bFit : Fits 144 (2^d) (fun i => a i/D) := fun i hi => (Nat.div_le_self _ _).trans_lt (aFit i hi)
  have outFit : Fits w (2^d) (fun i => min (2^91) (a i/D)) := fun i _ =>
    (min_le_left _ _).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [targets,load_eq,load_eq,f.numerator_eq _ _ edgeFit rootFit psmall nsmall,
    quotientWord_eq pos small a aFit,capWords_eq _ bFit,compact_eq _ _ _ (by decide) thin _ outFit]
  apply pack_congr
  intro i _
  dsimp only [a]
  rw [divNatural _ D pos]
  omega

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

def phaseLower {R : ℕ+} (l : BandLayout R) (p : Fin 4) (s : Fin 3) (i : ℕ) :=
  enclosedLow l.seed (l.firstBin p s+4*i)

def phaseStop {R : ℕ+} (l : BandLayout R) (p : Fin 4) (s : Fin 3) (i : ℕ) :=
  enclosedEnd l.seed (l.firstBin p s+4*i)

def phaseGeometry {R : ℕ+} (l : BandLayout R) (scan : ScanRoom l) (p : Fin 4) (s : Fin 3)
    (first size : ℕ) (room : first+size ≤ l.length p s+1) {edges : ℕ}
    (agree : edges=phaseEdges l p s) (live : allEdges size (cut 96 size first edges)=true) :
    GeometryColumns size (fun i => phaseLower l p s (first+i)) (fun i => phaseStop l p s (first+i)) := by
  apply decodeGeometry size (cut 96 size first edges) _ _ _ live
  let codes := fun i => encodeEdges (phaseLower l p s i) (phaseStop l p s i)
  have fit : Fits 96 (l.length p s+1) codes := fun i _ =>
    (encodeEdges_le _ _).trans_lt (by decide : 2^86 < 2^96)
  rw [agree,phaseEdges_eq l scan]
  exact cut_eq codes fit room

def GeometryColumns.memo {n : ℕ} {x y : ℕ → ℕ} (g : GeometryColumns n x y)
    (l : {v : ℕ // v=g.lower}) (s : {v : ℕ // v=g.stop}) (r : {v : ℕ // v=g.root}) :
    GeometryColumns n x y :=
  ⟨l.val,s.val,r.val,l.property.trans g.lower_eq,s.property.trans g.stop_eq,r.property.trans g.root_eq,g.lowerFit,g.stopFit⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

theorem GeometryColumns.rootFit {n : ℕ} {x y : ℕ → ℕ} (g : GeometryColumns n x y) :
    Fits 22 n (fun i => (x i).sqrt) := by
  intro i hi
  apply Nat.sqrt_lt.mpr
  exact (g.lowerFit i hi).trans_le (by decide)

def GeometryColumns.window {n : ℕ} {x y : ℕ → ℕ} (g : GeometryColumns n x y)
    (start size : ℕ) (within : start+size ≤ n) :
    GeometryColumns size (fun i => x (start+i)) (fun i => y (start+i)) where
  lower := cut 96 size start g.lower
  stop := cut 96 size start g.stop
  root := cut 96 size start g.root
  lower_eq := by
    rw [g.lower_eq]
    exact cut_eq _ (fun i hi => (g.lowerFit i hi).trans (by decide : 2^43 < 2^96)) within
  stop_eq := by
    rw [g.stop_eq]
    exact cut_eq _ (fun i hi => (g.stopFit i hi).trans (by decide : 2^43 < 2^96)) within
  root_eq := by
    rw [g.root_eq]
    exact cut_eq (fun i => (x i).sqrt) (fun i hi => (g.rootFit i hi).trans (by decide : 2^22 < 2^96)) within
  lowerFit i h := g.lowerFit (start+i) (by omega)
  stopFit i h := g.stopFit (start+i) (by omega)

def geometryLE (n a b : ℕ) :=
  let tag := ones 96 n*2^95
  decide (((tag+b-a) &&& tag)=tag)

theorem geometryLE_sound {n : ℕ} (a b : ℕ → ℕ) (af : Fits 95 n a) (bf : Fits 95 n b)
    (ok : geometryLE n (packed 96 n a) (packed 96 n b)=true) {i : ℕ} (hi : i < n) : a i ≤ b i :=
  tagged_le (w:=96) (by decide) a b af bf (of_decide_eq_true ok) hi

def GeometryColumns.withinBucket {n : ℕ} {x y : ℕ → ℕ} (g : GeometryColumns n x y) (b : ℕ) :=
  let unit := ones 96 n
  let l := b*10^9
  let u := (b+1)*10^9
  geometryLE n (unit*l) g.lower && geometryLE n g.lower (unit*(u-1)) &&
    geometryLE n (unit*(l+1)) g.stop && geometryLE n g.stop (unit*u)

set_option maxRecDepth 4096 in
theorem GeometryColumns.bucketBounds {n : ℕ} {x y : ℕ → ℕ} (g : GeometryColumns n x y) {b : ℕ}
    (cap : (b+1)*10^9 < 2^95) (yes : g.withinBucket b=true) {i : ℕ} (hi : i < n) :
    b*10^9 ≤ x i ∧ x i < (b+1)*10^9 ∧ b*10^9 < y i ∧ y i ≤ (b+1)*10^9 := by
  simp only [withinBucket,Bool.and_eq_true,constant_eq 96 n _ (by decide),g.lower_eq,g.stop_eq] at yes
  have xf : Fits 95 n x := fun j hj => (g.lowerFit j hj).trans (by decide : 2^43 < 2^95)
  have yf : Fits 95 n y := fun j hj => (g.stopFit j hj).trans (by decide : 2^43 < 2^95)
  obtain ⟨⟨⟨a,c⟩,d⟩,e⟩ := yes
  have width : b*10^9+10^9=(b+1)*10^9 := (Nat.succ_mul b (10^9)).symm
  have fitL := (Nat.le_add_right (b*10^9) (10^9)).trans_lt (width.trans_lt cap)
  have fitU := (Nat.sub_le ((b+1)*10^9) 1).trans_lt cap
  have fitY := (Nat.add_le_add_left (by decide : 1 ≤ 10^9) (b*10^9)).trans_lt (width.trans_lt cap)
  have lo := geometryLE_sound (fun _ => b*10^9) x (fun _ _ => fitL) xf a hi
  have up := geometryLE_sound x (fun _ => (b+1)*10^9-1) xf (fun _ _ => fitU) c hi
  have yl := geometryLE_sound (fun _ => b*10^9+1) y (fun _ _ => fitY) yf d hi
  have yu := geometryLE_sound y (fun _ => (b+1)*10^9) yf (fun _ _ => cap) e hi
  exact ⟨lo,up.trans_lt (Nat.sub_lt (by positivity) (by decide)),yl,yu⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

def GeometryColumns.blockData {d : ℕ} {x y : ℕ → ℕ} (g : GeometryColumns (2^d) x y)
    (f : CellLinearForm) (w D : ℕ) (endPt : Bool) :=
  let z := if endPt then g.stop-ones 96 (2^d) else g.lower
  f.targets d w D (spread d 96 384 z d) (spread d 96 384 g.root d)

theorem GeometryColumns.blockData_eq {d w D : ℕ} {x y : ℕ → ℕ} (g : GeometryColumns (2^d) x y)
    (f : CellLinearForm) (endPt : Bool) (positive : 0 < D) (small : D ≤ 2^48)
    (wide : 92 ≤ w) (thin : w ≤ 384) (live : ∀ i < 2^d, 1 ≤ y i)
    (psmall : f.natural Int.toNat (2^d) (2^43) (2^22) < 2^144)
    (nsmall : f.natural (fun z => (-z).toNat) (2^d) (2^43) (2^22) < 2^144) :
    g.blockData f w D endPt=packed w (2^d) (fun i => (min (2^91:ℤ)
      (f.value i (if endPt then y i-1 else x i) (x i).sqrt/(D:ℤ))).toNat) := by
  let z := fun i => if endPt then y i-1 else x i
  have reach : Fits 43 (2^d) z := by
    intro i h
    dsimp only [z]
    split
    · exact (Nat.sub_le _ _).trans_lt (g.stopFit i h)
    · exact g.lowerFit i h
  have stored : (if endPt then g.stop-ones 96 (2^d) else g.lower)=packed 96 (2^d) z := by
    cases endPt
    · exact g.lower_eq
    · simp only [ite_true,g.stop_eq,ones_eq 96 (2^d) (by decide),pack_sub _ _ _ _ live,z]
  rw [blockData,stored,g.root_eq,spread_eq (by decide) (by decide) _ z
    (fun i hi => (reach i hi).trans (by decide : 2^43 < 2^96)),
    spread_eq (by decide) (by decide) _ (fun i => (x i).sqrt)
    (fun i hi => (g.rootFit i hi).trans (by decide : 2^22 < 2^96))]
  exact f.targets_eq positive small wide thin z _ reach g.rootFit psmall nsmall

def uniformVector {R : ℕ+} (l : BandLayout R) (φ e w : ℕ) (p : Fin 4) (part : Fin 3)
    (u : Bool) (start d : ℕ)
    (g : GeometryColumns (2^d) (fun i => phaseLower l p part (start+i)) (fun i => phaseStop l p part (start+i)))
    (s t : ℕ → ℕ) (o : Bool → ℕ → ℤ) (b C budget : ℕ) (offset : ℤ)
    (coeff : s (bucketFor b)=C) (allow : t (bucketFor b)=budget) (shift : o u (bucketFor b)=offset)
    (cap : (b+1)*10^9 < 2^95) (uniform : g.withinBucket b=true)
    (positive : 0 < φ*2^40) (small : φ*2^40 ≤ 2^48) (wide : 92 ≤ w) (thin : w ≤ 384)
    (endPt : Bool)
    (first : endChoice u R (l.firstBin p part+4*start) (2^40) C φ=endPt)
    (last : endChoice u R (l.firstBin p part+4*start+4*(2^d-1)) (2^40) C φ=endPt)
    (psmall : (cellForm u R (l.firstBin p part+4*start) (2^40) C budget e φ offset).natural
      Int.toNat (2^d) (2^43) (2^22) < 2^144)
    (nsmall : (cellForm u R (l.firstBin p part+4*start) (2^40) C budget e φ offset).natural
      (fun z => (-z).toNat) (2^d) (2^43) (2^22) < 2^144) :
    TargetPiece w (phaseCell l φ e s t o p part u) start (2^d) := by
  let j := l.firstBin p part+4*start
  let f := cellForm u R j (2^40) C budget e φ offset
  have pos : (0:ℤ) < (φ:ℤ)*(2^40:ℕ) := by exact_mod_cast positive
  have live (i : ℕ) (hi : i < 2^d) : 1 ≤ phaseStop l p part (start+i) := by
    have h := (g.bucketBounds cap uniform hi).2.2.1
    omega
  refine ⟨g.blockData f w (φ*2^40) endPt,?_⟩
  rw [g.blockData_eq f endPt positive small wide thin live psmall nsmall]
  apply pack_congr
  intro i hi
  let x := phaseLower l p part (start+i)
  let y := phaseStop l p part (start+i)
  change (min (2^91:ℤ) (f.value i (if endPt then y-1 else x) x.sqrt/((φ*2^40:ℕ):ℤ))).toNat =
    clippedTarget (coverTarget u R (l.firstBin p part+4*(start+i)) x y φ e s t o)
  have position : l.firstBin p part+4*(start+i)=j+4*i := by dsimp only [j]; omega
  obtain ⟨a,c,h,k⟩ := g.bucketBounds cap uniform hi
  have vote := endChoice_between u (R:ℕ) (2^40) C φ (j:=j+4*i) (by omega : j ≤ j+4*i)
    (by omega : j+4*i ≤ j+4*(2^d-1)) first last
  rw [position,coverTarget_uniform u _ _ x y φ e b s t o a c h k,coeff,allow,shift,clippedTarget,
    ← criticalEdge_choice u R (j+4*i) (2^40) C φ x (y-1) endPt vote]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact congrArg (fun z : ℤ => (min (2^91:ℤ) z).toNat) (cellForm_quotient u R j i (2^40) C budget e φ x (y-1) offset pos)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

structure RegionSpec (R : ℕ+) where
  layout : BandLayout R
  width : ℕ
  phi : ℕ
  error : ℕ
  parameters : IntegerParameters
  slope : ℕ → ℕ
  budget : ℕ → ℕ
  offset : Bool → ℕ → ℤ
  agrees : parameters.Agrees slope budget offset
  positive : 0 < phi*2^40
  small : phi*2^40 ≤ 2^48
  wide : 92 ≤ width
  thin : width ≤ 384

namespace RegionSpec

abbrev cell {R : ℕ+} (s : RegionSpec R) :=
  phaseCell s.layout s.phi s.error s.slope s.budget s.offset

abbrev geometry {R : ℕ+} (s : RegionSpec R) (p : Fin 4) (part : Fin 3) (start size : ℕ) :=
  GeometryColumns size (fun i => phaseLower s.layout p part (start+i)) (fun i => phaseStop s.layout p part (start+i))

def tryVector {R : ℕ+} (s : RegionSpec R) (p : Fin 4) (part : Fin 3) (u : Bool) (start d : ℕ)
    (g : s.geometry p part start (2^d)) : Option (TargetPiece s.width (s.cell p part u) start (2^d)) :=
  let b := (g.lower % 2^96)/10^9
  let k := bucketFor b
  if uniform : g.withinBucket b=true ∧ (b+1)*10^9 < 2^95 ∧ k < 157 then
    let C := s.parameters.slope k
    let t := s.parameters.budget k
    let o := s.parameters.offset u k
    let j := s.layout.firstBin p part+4*start
    let endPt := endChoice u R j (2^40) C s.phi
    let f := cellForm u R j (2^40) C t s.error s.phi o
    if checked : endChoice u R (j+4*(2^d-1)) (2^40) C s.phi=endPt ∧
        f.natural Int.toNat (2^d) (2^43) (2^22) < 2^144 ∧
        f.natural (fun z => (-z).toNat) (2^d) (2^43) (2^22) < 2^144 then
      let h := s.agrees ⟨k,uniform.2.2⟩
      have shift : s.offset u k=o := by
        cases u
        · exact h.2.2.1.symm
        · exact h.2.2.2.symm
      some (uniformVector s.layout s.phi s.error s.width p part u start d g s.slope s.budget s.offset
        b C t o h.1.symm h.2.1.symm shift uniform.2.1 uniform.1 s.positive s.small s.wide s.thin
        endPt rfl checked.1 checked.2.1 checked.2.2)
    else none
  else none

namespace SourceCheckedRegionsDetails
end SourceCheckedRegionsDetails
open SourceCheckedRegionsDetails

private theorem SourceCheckedRegionsDetails.singleWord (w : ℕ) (f : ℕ → ℕ) : packed w 1 f=f 0 := by simp [packed,word]

def oneCell {R : ℕ+} (s : RegionSpec R) (p : Fin 4) (part : Fin 3) (u : Bool) (start : ℕ)
    (g : s.geometry p part start 1) : TargetPiece s.width (s.cell p part u) start 1 := by
  let j := s.layout.firstBin p part+4*start
  let x := g.lower
  let y := g.stop
  let a := IntegerParameters.cached s.parameters.slope s.slope
  let b := IntegerParameters.cached s.parameters.budget s.budget
  let o := fun side => IntegerParameters.cached (s.parameters.offset side) (s.offset side)
  refine ⟨clippedTarget (bucketTarget u (integerSubinterval u R j x y s.phi s.error a b o)
    (x/10^9) ((y-1)/10^9-x/10^9)),?_⟩
  obtain ⟨ha,hb,ho⟩ := IntegerParameters.values s.agrees
  rw [integerSubinterval_eq,singleWord]
  simp only [x,y,a,b,o,g.lower_eq,g.stop_eq,singleWord,Nat.add_zero,ha,hb,ho]
  rfl

def fullGeometry {R : ℕ+} (s : RegionSpec R) (p : Fin 4) (part : Fin 3) :=
  GeometryColumns (s.layout.length p part+1) (phaseLower s.layout p part) (phaseStop s.layout p part)

def atZero {n : ℕ} {x y : ℕ → ℕ} (g : GeometryColumns n (fun i => x (0+i)) (fun i => y (0+i))) :
    GeometryColumns n x y where
  lower := g.lower
  stop := g.stop
  root := g.root
  lower_eq := by simpa only [Nat.zero_add] using g.lower_eq
  stop_eq := by simpa only [Nat.zero_add] using g.stop_eq
  root_eq := by simpa only [Nat.zero_add] using g.root_eq
  lowerFit := by simpa only [Nat.zero_add] using g.lowerFit
  stopFit := by simpa only [Nat.zero_add] using g.stopFit

def evaluateRegion {R : ℕ+} (s : RegionSpec R) (p : Fin 4) (part : Fin 3) (u : Bool)
    (g : s.fullGeometry p part) : (d start : ℕ) → start+2^d ≤ s.layout.length p part+1 →
    TargetPiece s.width (s.cell p part u) start (2^d)
  | 0,start,room => s.oneCell p part u start (g.window start 1 room)
  | d+1,start,room =>
    match s.tryVector p part u start (d+1) (g.window start (2^(d+1)) room) with
    | some v => v
    | none => by
      have halves : 2^(d+1)=2^d+2^d := by rw [pow_succ,Nat.mul_two]
      have both : start+2^d+2^d ≤ s.layout.length p part+1 := by
        simpa only [halves,Nat.add_assoc] using room
      rw [halves]
      exact (s.evaluateRegion p part u g d start ((Nat.le_add_right _ _).trans both)).join
        (s.evaluateRegion p part u g d (start+2^d) both)

end RegionSpec
end Goldbach.SmallCompositeAP
end
