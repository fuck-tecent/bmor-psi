import Conjectures.Erdos.P364.Arithmetic
import Conjectures.Erdos.P364.Arrays
import Conjectures.Erdos.P364.Navigation
import Conjectures.Erdos.P364.Search

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Block.lean -/
section
namespace BealWork.Packed
open BealWork.Sieve BealWork.Cone

 
def exponent (n : ℕ) :=
  let h (a r : ℕ) := bif Nat.ble (Nat.shiftLeft 1 (Nat.add a r)) n then Nat.add a r else a
  h (h (h (h (h (h (h 0 64) 32) 16) 8) 4) 2) 1

def guessRoot (n d : ℕ) := newton n (d-1) 14 (2^(exponent n/d+1))

def price (m : ℕ) (a : ℤ) :=
  min (2^38) (guessRoot ((gate^2*a.toNat-1)/(2*m^3)) 2)

def calibrated (m : ℕ) (g : Quad) : Prop :=
  Weighted m g (price m g.a) (price m g.c)

instance (m : ℕ) (g : Quad) : Decidable (calibrated m g) := by
  unfold calibrated Weighted; infer_instance

structure Panel where
  B : Bounds
  q : Quad
  g : Quad
  s : Sheet

def Panel.ready (z : Panel) : Prop :=
  z.B.Good ∧ qok z.q ∧ fitsSheet z.s ∧ calibrated z.B.m z.g
instance (z : Panel) : Decidable z.ready := by unfold Panel.ready;infer_instance

def axisTest (z : Panel) (p : Patch) (i : ℕ) :=
  let v := p.lookup i
  let m := (z.q.eval v.1 v.2).toNat
  if fits z.B.b (deg z.s) m z.g.a then accept z.B.b (deg z.s) m z.g.a else true

def axisCheck (z : Panel) (p : Patch) (m : ℕ) (x : Tape) :=
  let h := (m &&& axisHits p.count x) &&& x.a
  Nat.beq h 0 || recheck (axisTest z p) p.count h

def Panel.block (z : Panel) (p : Patch) (depth : ℕ) : Batch :=
  let x := weave p z.s z.q (price z.B.m z.g.a) (price z.B.m z.g.c)
  let m := shortMask z.s.cubic p.count z.B (sizes p z.q)
  ⟨p.count,decide (p.Valid ∧ z.ready) && axisCheck z p m x,x,m,0,
    recheck (extra p z.B.b z.q z.g z.s depth) p.count⟩

structure Pin (z : Panel) (x y j k : ℤ) (m : ℕ) : Prop where
  primitive : PrimitiveCoord x y
  small : Short z.s.cubic z.B m
  norm : z.q.eval x y = m
  pos : z.g.Positive
  hj : 0 < j
  hk : 0 ≤ k
  prim : PrimitiveCoord j k
  bound : (m:ℤ)^2*z.g.eval j k ≤ (z.B.m:ℤ)^3
  fits : Cone.fits z.B.b (deg z.s) m (z.g.eval j k) = true
  unit : unitValue ((z.s.eval x y).eval j k)
  box : (z.s.eval x y).Boxed bias j k

variable {z : Panel} {p : Patch} {i m depth : ℕ} {x y j k : ℤ}

lemma Pin.member (hz : Pin z x y j k m) (hm : Member p i x y)
    (hp : p.Valid) (hr : z.ready) (e : 0<k) : (z.block p depth).Needs z.s.cubic i := by
  obtain ⟨hs,hq,ho,hw⟩ := hr
  have h1 := sizes_spec hp hm hq
  rw [hz.norm] at h1
  have h2 := short_ok hm.lt h1 hs hz.small
  unfold Batch.Needs Panel.block
  dsimp only
  right
  refine ⟨h2,weave_open hp hm ho hq (min_le_left _ _) (min_le_left _ _) hz.pos hw ?_
    (by exact_mod_cast hs.1) hz.hj e ?_ hz.unit hz.box⟩
  · rw [hz.norm]
    exact_mod_cast hz.small.pos
  rw [hz.norm]
  exact hz.bound

lemma Pin.axis (hz : Pin z x y j 0 m) (hm : Member p i x y)
    (hp : p.Valid) (hr : z.ready) {A C : ℕ}
    (hc : axisCheck z p (shortMask z.s.cubic p.count z.B (sizes p z.q))
      (weave p z.s z.q A C) = true) :
    accept z.B.b (deg z.s) m (z.g.eval j 0) = true := by
  have h1 := sizes_spec hp hm hr.2.1
  rw [hz.norm] at h1
  have h2 := short_ok hm.lt h1 hr.1 hz.small
  have hu := hz.unit
  have hf := hz.fits
  rw [hz.prim.axis hz.hj] at hu
  have h3 := weave_axis hp hm hr.2.2.1 hu z.q A C
  have hv : unitValue (z.s.a.eval x y) := by
    rw [Form.eval_first] at hu
    cases e : z.s.cubic <;> simpa [Sheet.eval,e,Form.first] using hu
  have hh : |z.s.a.eval x y| < bias := by rcases hv with e|e <;> rw [e] <;> decide
  have h4 : flag i (weave p z.s z.q A C).a = true := by
    change flag i (paint p z.s.a) = true
    rw [flag_digit,Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_true_eq]
    have := (paint_spec hp hm hr.2.2.1.1 hh).exact'
    unfold bias at this
    unfold unitValue at hv
    omega
  have h5 := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h2,h3⟩,h4⟩
  rw [← flag_and,← flag_and] at h5
  rw [axisCheck,Bool.or_eq_true,Nat.beq_eq] at hc
  rcases hc with he|he
  · rw [he,flag_zero] at h5; contradiction
  have ht := recheck_ok h5 he
  have heval : z.g.eval j 0 = z.g.a := by rw [hz.prim.axis hz.hj];simp [Quad.eval]
  rw [heval] at hf ⊢
  simpa only [axisTest,hm.lookup.1,hm.lookup.2,hz.norm,Int.toNat_natCast,ite_eq_left hf] using ht

lemma Pin.block (hz : Pin z x y j k m) (hm : Member p i x y) (depth : ℕ) :
    (z.block p depth).Detects z.s.cubic
      (accept z.B.b (deg z.s) m (z.g.eval j k) = true) := by
  intro hn hh
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hp,hr⟩ := of_decide_eq_true hv
  rcases eq_or_lt_of_le hz.hk with e|e
  · subst k
    exact (hn (hz.axis hm hp hr hc)).elim
  refine ⟨i,hm.lt,hz.member hm hp hr e,?_⟩
  intro a ha ht
  apply hn
  have h := recheck_ok (test:=extra p z.B.b z.q z.g z.s depth) (n:=p.count) ha ht
  have he : (z.q.eval x y).toNat = m := by rw [hz.norm,Int.toNat_natCast]
  have hu := extra_ok hm hz.primitive hz.pos hz.hj hz.hk hz.prim (by rw [he];exact hz.fits) hz.unit h
  rwa [he] at hu

end BealWork.Packed
end

/- Tile.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

structure Plan where
  limit : ℕ
  pack : ℕ
  depth : ℕ
  forks : ℕ
  schedule : List (List ℕ)

def Plan.solver (t : Plan) (d : Bool) := settle d t.schedule t.forks
theorem Plan.sound (t : Plan) (d : Bool) : Sound (OpenLane d) (t.solver d) :=
  sound_settle _ _ _

def Plan.combine (t : Plan) (d : Bool) (a b : Batch) :=
  if t.pack = 0 then a.cat b else (a.cat b).cap t.pack (t.solver d)

variable {d : Bool} {a b : Batch} {P : Prop}
lemma combine_first (t : Plan) (h : a.Detects d P) (b : Batch) : (t.combine d a b).Detects d P :=
  by unfold Plan.combine; split; exact h.head b; exact (h.head b).cap t.pack (t.sound d)

lemma combine_last (t : Plan) (h : b.Detects d P) (a : Batch) : (t.combine d a b).Detects d P :=
  by unfold Plan.combine; split; exact h.tail a; exact (h.tail a).cap t.pack (t.sound d)

def pieces (z : Panel) (t : Plan) : ℕ → Patch → Batch
  | 0,p => z.block p t.depth
  | f+1,p =>
    if p.count = 0 ∨ (z.B.m:ℤ) < p.low z.q then Batch.finished true
    else if p.count ≤ t.limit then z.block p t.depth
    else t.combine z.s.cubic (pieces z t f p.first) (pieces z t f p.last)

variable {z : Panel} {p : Patch} {x y j k : ℤ} {m : ℕ}

def PinGoal (z : Panel) (j k : ℤ) (m : ℕ) :=
  accept z.B.b (deg z.s) m (z.g.eval j k) = true

lemma Pin.pieces (hz : Pin z x y j k m) (hq : z.q.Positive)
    (t : Plan) (h : Included p x y) (f : ℕ) :
    (Packed.pieces z t f p).Detects z.s.cubic (PinGoal z j k m) := by
  induction f generalizing p with
  | zero => exact hz.block h.choose_spec _
  | succ f ih =>
    have hc := h.choose_spec.lt
    have hl := h.low_le hq
    rw [hz.norm] at hl
    have ht := hz.small.top
    rw [Packed.pieces,ite_eq_right (by omega : ¬ (p.count=0 ∨ (z.B.m:ℤ)<p.low z.q))]
    split
    · exact hz.block h.choose_spec _
    rcases h.split with e|e
    · exact combine_first t (ih e) _
    exact combine_last t (ih e) _


 
def parityTile (z : Panel) (t : Plan) (u v r s : ℕ) : Batch :=
  if (z.q.eval r s) % 2 = 1 then
    pieces z t 18 ⟨seg u r 2,seg v s 2⟩
  else Batch.finished true

def parquet (z : Panel) (t : Plan) (u v : ℕ) : Batch :=
  let one := parityTile z t u v
  t.combine z.s.cubic (t.combine z.s.cubic (one 1 2) (one 1 1))
    (t.combine z.s.cubic (one 2 1) (parityTile z t 1 0 1 0))

lemma parity_mod (q : Quad) {r s : ℕ} (hx : x % 2 = (r:ℤ) % 2) (hy : y % 2 = (s:ℤ) % 2) :
    q.eval x y % 2 = q.eval r s % 2 := by
  change x ≡ (r:ℤ) [ZMOD 2] at hx
  change y ≡ (s:ℤ) [ZMOD 2] at hy
  exact ((((hx.pow 2).mul_left q.a).add ((hx.mul_left (2*q.b)).mul hy)).add
    ((hy.pow 2).mul_left q.c))

lemma Pin.odd (h : Pin z x y j k m) : z.q.eval x y % 2 = 1 := by
  rw [h.norm]
  have hp := h.small.two
  unfold Parity at hp
  split at hp <;> omega

lemma Pin.parquet (hz : Pin z x y j k m) (hq : z.q.Positive)
    (t : Plan) {u v : ℕ} (hx : 0<x) (hy : 0≤y) (hu : x≤u) (hv : y≤v) :
    (Packed.parquet z t u v).Detects z.s.cubic (PinGoal z j k m) := by
  have tile (r s : ℕ) (h1 : (r:ℤ)≤x) (h2 : (s:ℤ)≤y) (h3 : x % 2 = (r:ℤ) % 2)
      (h4 : y % 2 = (s:ℤ) % 2) :
      (parityTile z t u v r s).Detects z.s.cubic (PinGoal z j k m) := by
    rw [parityTile,← parity_mod z.q h3 h4,ite_eq_left hz.odd]
    apply hz.pieces hq
    apply included_iff.mpr
    have h5 := seg_hit (x:=x.toNat) (by decide : 0<2) (by omega : r≤x.toNat)
      (by omega : x.toNat≤u) (by omega)
    have h6 := seg_hit (x:=y.toNat) (by decide : 0<2) (by omega : s≤y.toNat)
      (by omega : y.toNat≤v) (by omega)
    rw [Int.toNat_of_nonneg hx.le] at h5
    rw [Int.toNat_of_nonneg hy] at h6
    exact ⟨h5,h6⟩
  unfold Packed.parquet
  dsimp only
  by_cases h0 : y = 0
  · subst y
    have hx1 := hz.primitive.axis hx
    subst x
    have he := hz.odd
    apply combine_last
    apply combine_last
    rw [parityTile,ite_eq_left (by simpa using he)]
    apply hz.pieces hq
    exact ⟨0,⟨⟨0,0,by decide,by decide,rfl,rfl,rfl⟩⟩⟩
  by_cases e : x % 2=1
  · apply combine_first
    by_cases f : y % 2=1
    · exact combine_last t (tile 1 1 (by omega) (by omega) (by omega) (by omega)) _
    exact combine_first t (tile 1 2 (by omega) (by omega) (by omega) (by omega)) _
  have ey : y % 2=1 := by
    by_contra h
    have h0 := parity_mod z.q (by omega : x % 2=((0:ℕ):ℤ) % 2)
      (by omega : y % 2=((0:ℕ):ℤ) % 2)
    rw [hz.odd] at h0
    simp [Quad.eval] at h0
  exact combine_last t (combine_first t (tile 2 1 (by omega) (by omega) (by omega) (by omega)) _) _

end BealWork.Packed
end

/- Plane.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def extent (m : ℕ) (a : ℤ) := guessRoot (m / a.toNat) 2

def encloses (m : ℕ) (a : ℤ) : Prop := (m:ℤ) < a*((extent m a : ℤ)+1)^2
instance (m : ℕ) (a : ℤ) : Decidable (encloses m a) := by unfold encloses;infer_instance

def Panel.job (z : Panel) (t : Plan) :=
  let m := z.B.m
  Batch.gateBy (decide (encloses m z.q.a ∧ encloses m z.q.c))
    (parquet z t (extent m z.q.a) (extent m z.q.c))

lemma extent_bound {a x : ℤ} {m : ℕ} (ha : 0<a) (he : encloses m a)
    (hl : a*x^2 ≤ m) : x ≤ extent m a := by
  by_contra! h
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : (0:ℤ) ≤ (extent m a:ℤ)+1) (show (extent m a:ℤ)+1≤x by omega) 2) ha.le
  exact he.not_ge (hu.trans hl)

lemma Pin.job {z : Panel} {x y j k : ℤ} {m : ℕ}
    (hz : Pin z x y j k m) (hq : z.q.Positive)
    (t : Plan) (hx : 0<x) (hy : 0≤y) :
    (z.job t).Detects z.s.cubic (PinGoal z j k m) := by
  apply Batch.Detects.guard
  intro h
  rw [decide_eq_true_eq] at h
  have hh := hz.norm.trans_le (show (m:ℤ) ≤ z.B.m by exact_mod_cast hz.small.top)
  have h1 := hq.first
  have h2 := hq.middle
  have h3 := hq.last
  apply hz.parquet hq t hx hy
  · exact extent_bound h1 h.1 ((Quad.le_first hq hx hy).trans hh)
  apply extent_bound h3 h.2
  unfold Quad.eval at hh
  exact le_trans (le_add_of_nonneg_left (by positivity)) hh

end BealWork.Packed
end

/- LatticeJob.lean -/
section
namespace BealWork.Packed
open BealWork.Cone BealWork.Lattice

def heightCap (b : ℕ) : ℕ :=
  (if 3 ∣ b ∧ 6 ≤ b then 2^98 else if ¬2 ∣ b then 2^107 else 2^108)/b^3+1
def estimate (b : ℕ) : Bounds :=
  ⟨b,guessRoot (heightCap b) 5 + 1,
    guessRoot (2^99/b^3+1) 5 + 1,guessRoot (2^90/b^3+1) 5 + 1⟩
def sufficient (B : Bounds) : Prop :=
  heightCap B.b ≤ B.m^5 ∧ 2^99/B.b^3+1 ≤ B.small^5 ∧ 2^90/B.b^3+1 ≤ B.tiny^5
instance (B : Bounds) : Decidable (sufficient B) := by unfold sufficient;infer_instance

variable {b a x c : ℤ} {e : ℕ} {p u v : O b}
def twoPanel (a : ℤ) (B : Bounds) (u v l r : O b) : Panel :=
  ⟨B,normForm a 2 u v,normForm a 3 l r,twoSheet a u v l r⟩
def threePanel (a : ℤ) (B : Bounds) (u v l r : O b) : Panel :=
  ⟨B,normForm a 3 u v,normForm a 2 l r,threeSheet a u v l r⟩

def around (d : Bool) (t : Plan) (f : O b → O b → Batch) (u v : O b) :=
  t.combine d (t.combine d (f u (u+v)) (f (u+v) v)) (f v (-u))

theorem around_detects {d : Bool} {t : Plan} {f : O b → O b → Batch} {P : Prop}
    (s : Shape b a x c) (g : Fan a x e u v)
    (hp : p ∈ J b a x ^ e) (pr : Primitive (J b a x ^ e) p)
    (hn : p ≠ 0)
    (h : ∀ l r : O b, Adjacent a x e l r → Represents p l r → (f l r).Detects d P) :
    (around d t f u v).Detects d P := by
  obtain ⟨A,B,C⟩ := g.neighbors
  rcases g.cover s hp pr hn with he|he|he
  · exact combine_first t (combine_first t (h _ _ A he) _) _
  · exact combine_first t (combine_last t (h _ _ B he) _) _
  · exact combine_last t (h _ _ C he) _

def allPanels (t : Plan) (d : Bool) (a : ℤ) (B : Bounds)
    (w z : Cone.Pair b) :=
  let con := if d then threePanel (b:=b) a B else twoPanel a B
  around d t (fun u v => around d t (fun l r => (con u v l r).job t) z.u z.v) w.u w.v

def latticeJob (t : Plan) (d : Bool) (b : ℕ) (a x : ℤ) :=
  let w := gauss 64 (genThree b a x)
  let z := gauss 64 (genTwo b a x)
  let B := estimate b
  let ok := checkFan a 3 w && checkFan a 2 z && decide (sufficient B)
  Batch.gateBy ok (if d then allPanels t true a B w z else allPanels t false a B z w)

def inspect (t : Plan) (d : Bool) (b a x : ℕ) :=
  (latticeJob t d b a x).check (t.solver d)

def flight : List ℕ := [1,1,1,1,8,1,1,1,1,64]
def normalPlan : Plan :=
  ⟨8192,16384,40000,4,[flight++flight,flight++flight,flight++flight++flight,
    flight++flight++flight++flight]⟩

end BealWork.Packed
end

/- Groups.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def shapeIndex (a x c : ℕ) := a*c-x^2

def major (t : Plan) (d : Bool) (a x c : ℕ) :=
  let b := shapeIndex a x c
  if good b a x c then latticeJob t d b a x else Batch.finished true

def gather (t : Plan) (d : Bool) (f : ℕ → Batch) : ℕ → ℕ → ℕ → Batch
  | 0,_,_ => Batch.finished false
  | j+1,l,r =>
    if r ≤ l then Batch.finished true
    else if r = l+1 then f l
    else t.combine d (gather t d f j l ((l+r)/2)) (gather t d f j ((l+r)/2) r)

def Done (d : Bool) (a x c : ℕ) : Prop :=
  ∀ P : Prop, (∀ t, (latticeJob t d (shapeIndex a x c) a x).Detects d P) → P

def Column (d : Bool) (a x l r : ℕ) :=
  ∀ c, l ≤ c → c < r → good (shapeIndex a x c) a x c → Done d a x c

variable {d : Bool} {a x l m r c i : ℕ} {P : Prop} {f : ℕ → Batch}

lemma Column.join (h : Column d a x l m) (g : Column d a x m r) : Column d a x l r := by
  intro c hc hc'
  rcases lt_or_ge c m with e|e
  · exact h c hc e
  exact g c e hc'

lemma Column.one (h : Done d a x c) : Column d a x c (c+1) := by
  intro j hj hj' _
  rwa [show j=c by omega]

lemma gather_detect (t : Plan) (h1 : l ≤ i) (h2 : i < r) (h : (f i).Detects d P) (j : ℕ) :
    (gather t d f j l r).Detects d P := by
  induction j generalizing l r with
  | zero => exact Batch.done (by intro e; contradiction)
  | succ j ih =>
    rw [gather,ite_eq_right (by omega : ¬r ≤ l)]
    split
    · rwa [show l = i by omega]
    rcases lt_or_ge i ((l+r)/2) with e|e
    · exact combine_first t (ih h1 e) _
    exact combine_last t (ih e h2) _

def survey (t : Plan) (d : Bool) (a x l r : ℕ) :=
  (gather t d (major t d a x) 14 l r).check (t.solver d)

theorem column_pass (t : Plan) (h : survey t d a x l r = true) : Column d a x l r := by
  intro i h1 h2 hg P hp
  have he : (major t d a x i).Detects d P := by
    rw [major,ite_eq_left hg]
    exact hp t
  exact (gather_detect t h1 h2 he 14).conclude (t.sound d) h

def ceilC (cap a x : ℕ) := (cap-1+x^2)/a+1

def Bank (d : Bool) (cap : ℕ) (a : ℕ) :=
  ∀ x : ℕ, 2*x ≤ a → Column d a x a (ceilC cap a x)

def Table (cap : ℕ) := ∀ d : Bool, ∀ a : ℕ, 1 ≤ a → a ≤ 45 → Bank d cap a

end BealWork.Packed
end
