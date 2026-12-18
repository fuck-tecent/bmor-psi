import Conjectures.Erdos.P364.Geometry
import Conjectures.Erdos.P364.Lattices
import Conjectures.Erdos.P364.Squares

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Search.lean -/
section
namespace BealWork.Triples
open BealWork.Lattice

def limit (b : ℕ) := 2^114 / b^3 + 1

def center (D E : ℕ) := D^2*E^3 - 1


 
structure Box (b D E : ℕ) (a x c : ℤ) (t v : O (b : ℤ)) : Prop where
  bpos : 0 < b
  btop : b ≤ 2^19
  bfree : Squarefree b
  apos : 1 ≤ a
  atop : a ≤ 1000
  shape : Shape (b : ℤ) a x c
  cube : t ∈ J (b : ℤ) a x ^ 3
  square : v ∈ J (b : ℤ) a x ^ 2
  primT : Primitive (J (b : ℤ) a x ^ 3) t
  primV : Primitive (J (b : ℤ) a x ^ 2) v
  normT : t.norm = a^3*D
  normV : v.norm = a^2*E
  form : (t^2*(star v)^3).re = a^6
  dpos : 0 < D
  epos : 0 < E
  stop : D^2*E^3 ≤ limit b
  short : D^5 ≤ limit b ∨ E^5 ≤ limit b
  copD : D.Coprime (2*b)
  copE : E.Coprime (2*b)
  positive : 0 < center D E
  even : 4 ∣ center D E
  third : b^3 ∣ center D E

def LatticeCover : Prop := ∀ (b D E : ℕ) (a x c : ℤ) (t v : O (b : ℤ)),
    Box b D E a x c t v → center D E ∈ centers

lemma upper_b {A b : ℕ} (hA : 0 < A) (ht : A*b^3 ≤ 2^57) :
    b ≤ 2^19 := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Nat.zero_le _)
  rw [← pow_mul]
  exact le_trans (Nat.le_mul_of_pos_left _ hA) ht

lemma upper_a {b : ℕ} {a x c : ℤ} (h : Shape b a x c) (hb : b ≤ 2^19) :
    a ≤ 1000 := by
  have ht : (b : ℤ) ≤ 524288 := by exact_mod_cast hb
  have := h.reduced_bound
  by_contra! hm
  nlinarith

lemma short_fifth {D E L : ℕ} (h : D^2*E^3 ≤ L) :
    D^5 ≤ L ∨ E^5 ≤ L := by
  rcases le_total D E with hle | hle
  · left
    rw [show 5=2+3 from rfl,pow_add]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)) h
  · right
    rw [show 5=2+3 from rfl,pow_add]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)) h

lemma gcd_filter {n b D E : ℕ} (he : 4 ∣ n) (hb : b^3 ∣ n)
    (h : n+1 = D^2*E^3) : D.Coprime (2*b) ∧ E.Coprime (2*b) := by
  have hco : Nat.Coprime (n+1) n := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hm : 2*b ∣ n^2 := by
    rw [sq]
    exact Nat.mul_dvd_mul ((show 2 ∣ 4 by decide).trans he)
      ((dvd_pow_self b (by decide : 3 ≠ 0)).trans hb)
  have hk := (hco.pow_right 2).of_dvd_right hm
  rw [h] at hk
  exact ⟨hk.of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _),
    hk.of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _)⟩

set_option maxHeartbeats 1000000 in
theorem box_exists {A b D E : ℕ} (hA : 0 < A) (hb : 0 < b) (hd : 0 < D) (he : 0 < E)
    (hf : Squarefree b) (h4 : 4 ∣ A^2*b^3)
    (heq : A^2*b^3+1 = D^2*E^3) (ht : A*b^3 ≤ 2^57) :
    ∃ (a x c : ℤ) (t v : O (b : ℤ)), Box b D E a x c t v := by
  let n := A^2*b^3
  let h := (A : ℤ)*b
  have hpos : 0 < n := by dsimp [n]; positivity
  have hb3 : b^3 ∣ n := dvd_mul_left _ _
  have hc : center D E = n := by rw [center,← heq,Nat.add_sub_cancel]
  have hsize : n*b^3 ≤ 2^114 := by
    calc
      _ = (A*b^3)^2 := by dsimp [n]; ring
      _ ≤ (2^57)^2 := Nat.pow_le_pow_left ht _
      _ = 2^114 := by rw [← pow_mul]
  have hl : D^2*E^3 ≤ limit b := by
    rw [← heq,limit]
    exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le (by positivity)).mpr hsize) 1
  have htop := upper_b hA ht
  have hm : (b : ℤ)*h^2 = n := by dsimp [n,h]; ring
  have h4' : (4 : ℤ) ∣ (b : ℤ)*h^2 := by rw [hm]; exact_mod_cast h4
  have heq' : (1 : ℤ) + b*h^2 = (D : ℤ)^2*E^3 := by
    rw [hm,add_comm]
    exact_mod_cast heq
  obtain ⟨y,a,x,c,_,hs,t,v,hv⟩ := two_lattices (by exact_mod_cast hb)
    (by exact_mod_cast hd) (by exact_mod_cast he) h4' heq'
  obtain ⟨hp,hq⟩ := vectors_primitive hs hv
  obtain ⟨gd,ge⟩ := gcd_filter h4 hb3 heq
  refine ⟨a,x,c,t,v,hb,htop,hf,hs.pos,upper_a hs htop,hs,hv.cube,hv.square,hp,hq,
    hv.nt,hv.nv,hv.real_part,hd,he,hl,short_fifth hl,gd,ge,?_,?_,?_⟩
  · rwa [hc]
  · rw [hc]; exact h4
  · rwa [hc]

theorem equation_of_lattices (hl : LatticeCover) : EquationCover := by
  intro A b D E hA hb hd he hf _ h4 hh ht
  obtain ⟨a,x,c,t,v,box⟩ := box_exists hA hb hd he hf h4 hh ht
  have hc := hl _ _ _ _ _ _ _ _ box
  rwa [center,← hh,Nat.add_sub_cancel] at hc

theorem viaLattices (hi : StepOneEstimate) (hl : LatticeCover) :
    ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2) :=
  viaRange (height_of_estimate hi) (cover_of_equation (equation_of_lattices hl))

end BealWork.Triples
end

/- Enumerate.lean -/
section
namespace BealWork.Cone

open BealWork.Lattice BealWork.Triples

variable {b a x c : ℤ} {e : ℕ} {p u v : O b}

def allThree (test : O b → O b → Bool) (u v : O b) :=
  test u (u+v) && test (u+v) v && test v (-u)

theorem allThree_sound {test : O b → O b → Bool}
    (s : Shape b a x c) (f : Fan a x e u v)
    (hp : p ∈ J b a x ^ e) (pr : Primitive (J b a x ^ e) p)
    (hn : p ≠ 0) (pass : allThree test u v = true) :
    ∃ l r, Adjacent a x e l r ∧ Represents p l r ∧ test l r = true := by
  simp only [allThree,Bool.and_eq_true] at pass
  obtain ⟨A,B,C⟩ := f.neighbors
  rcases f.cover s hp pr hn with left|mid|right
  · exact ⟨_,_,A,left,pass.1.1⟩
  · exact ⟨_,_,B,mid,pass.1.2⟩
  exact ⟨_,_,C,right,pass.2⟩

def product (d m : ℕ) (z : ℤ) : ℕ := m^(5-d)*z.toNat^d

def fits (b d m : ℕ) (z : ℤ) : Bool := decide (product d m z ≤ limit b)

lemma fits_down (n d m : ℕ) : Downward (fits n d m) := by
  intro i j _ hij h
  unfold fits product at h ⊢
  apply decide_eq_true
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Int.toNat_le_toNat hij) d))
    (of_decide_eq_true h)

def accept (b d m : ℕ) (z : ℤ) : Bool :=
  let N := product d m z - 1
  if 0 < N ∧ 4 ∣ N ∧ b^3 ∣ N then decide (N ∈ centers) else true

def longTest (a : ℤ) (n d e m fuel : ℕ) (F : O b → O b → Form) (u v : O b) :=
  ray (fits n d m) (accept n d m) fuel (normForm a e u v) (F u v)

theorem long_sound {F : O b → O b → Form} {n d m fuel r : ℕ}
    (s : Shape b a x c) (f : Fan a x e u v)
    (hp : p ∈ J b a x ^ e) (pr : Primitive (J b a x ^ e) p)
    (hn : p.norm = a^e*r) (hr : 0 < r)
    (pass : allThree (longTest a n d e m fuel F) u v = true)
    (he : ∀ l r : O b, Adjacent a x e l r → ∀ j k : ℤ,
      Signed p (lin l r j k) → unitValue ((F l r).eval j k))
    (hlim : m^(5-d)*r^d ≤ limit n) : accept n d m r = true := by
  have ha : 0 < a := s.pos
  have hnz : p ≠ 0 := by
    intro hz
    have hpos : 0 < p.norm := by rw [hn]; positivity
    simp [hz] at hpos
  obtain ⟨l,r',h,⟨j,k,hj,hk,prim,hs⟩,hok⟩ := allThree_sound s f hp pr hnz pass
  have hv := norm_eval_rep s h hs hn
  have hm : fits n d m ((normForm a e l r').eval j k) = true := by
    simpa only [fits,product,hv,Int.toNat_natCast,decide_eq_true_eq] using hlim
  have h' := ray_sound (fits_down n d m) (h.positive s) hok hj hk prim hm (he l r' h j k hs)
  rwa [hv] at h'

def shortTest (a : ℤ) (n e rowFuel : ℕ) (go : O b → ℕ → Bool) (u v : O b) : Bool :=
  let q := normForm a e u v
  shortRows q (limit n)
    (fun j k =>
      let m := (q.eval j k).toNat
      if m.gcd (2*n) = 1 then go (lin u v j k) m else true) rowFuel rowFuel 1

theorem short_sound {go : O b → ℕ → Bool} {n rowFuel m : ℕ}
    (s : Shape b a x c) (f : Fan a x e u v)
    (hp : p ∈ J b a x ^ e) (pr : Primitive (J b a x ^ e) p)
    (hn : p.norm = a^e*m) (hm : 0 < m) (hc : m.Coprime (2*n))
    (pass : allThree (shortTest a n e rowFuel go) u v = true)
    (hlim : m^5 ≤ limit n) :
    ∃ w, Signed p w ∧ w ∈ J b a x ^ e ∧ go w m = true := by
  have ha : 0 < a := s.pos
  have hnz : p ≠ 0 := by
    intro hz
    have hpos : 0 < p.norm := by rw [hn]; positivity
    simp [hz] at hpos
  obtain ⟨l,r,h,⟨j,k,hj,hk,prim,hs⟩,hok⟩ := allThree_sound s f hp pr hnz pass
  have hv := norm_eval_rep s h hs hn
  have hb : ((normForm a e l r).eval j k)^5 ≤ limit n := by
    rw [hv]
    exact_mod_cast hlim
  refine ⟨_,hs,lin_mem h.hu h.hv j k,?_⟩
  have hh := shortRows_sound (h.positive s) hok (by decide) (by omega : 1 ≤ j) hk prim hb
  simpa only [hv,Int.toNat_natCast,hc.gcd_eq_one,ite_true] using hh

structure Fuel where
  row : ℕ
  depth : ℕ
  deriving Repr, DecidableEq

def testPair (n : ℕ) (a : ℤ) (fuel : Fuel) (t₁ t₂ v₁ v₂ : O b) : Bool :=
  allThree (shortTest a n 3 fuel.row (fun t m =>
    allThree (longTest a n 3 2 m fuel.depth (third a t)) v₁ v₂)) t₁ t₂ &&
  allThree (shortTest a n 2 fuel.row (fun v m =>
    allThree (longTest a n 2 3 m fuel.depth (second a v)) t₁ t₂)) v₁ v₂

theorem testPair_sound {n D E : ℕ} {t s t₁ t₂ v₁ v₂ : O (n : ℤ)} {fuel : Fuel}
    (h : Box n D E a x c t s) (ft : Fan a x 3 t₁ t₂) (fv : Fan a x 2 v₁ v₂)
    (pass : testPair n a fuel t₁ t₂ v₁ v₂ = true) : center D E ∈ centers := by
  obtain ⟨pt,pv⟩ := Bool.and_eq_true _ _ |>.mp pass
  have hcen : 0 < center D E ∧ 4 ∣ center D E ∧ n^3 ∣ center D E := ⟨h.positive,h.even,h.third⟩
  rcases h.short with hd|he
  · obtain ⟨w,hs,hw,hpass⟩ := short_sound h.shape ft h.cube h.primT
      h.normT h.dpos h.copD pt hd
    have hy := long_sound h.shape fv h.square h.primV h.normV h.epos hpass
      (fun _ _ hc j k hp => signed_unit h.apos hs hp h.form (third_eval h.shape hw hc j k))
      h.stop
    have hz : product 3 D E - 1 = center D E := by simp [product,center]
    simpa only [accept,hz,ite_eq_left hcen,decide_eq_true_eq] using hy
  · obtain ⟨w,hs,hw,hpass⟩ := short_sound h.shape fv h.square h.primV
      h.normV h.epos h.copE pv he
    have hy := long_sound h.shape ft h.cube h.primT h.normT h.dpos hpass
      (fun _ _ hc j k hp => signed_unit h.apos hp hs h.form (second_eval h.shape hw hc j k))
      (by rw [mul_comm]; exact h.stop)
    have hz : product 2 E D - 1 = center D E := by simp [product,center,mul_comm]
    simpa only [accept,hz,ite_eq_left hcen,decide_eq_true_eq] using hy

end BealWork.Cone
end

/- Generate.lean -/
section
namespace BealWork.Cone
open BealWork.Lattice BealWork.Triples

variable {b a x : ℤ} {e : ℕ} {I : Ideal (O b)}

structure Pair (b : ℤ) where
  u : O b
  v : O b

def Pair.Inside (g : Pair b) (I : Ideal (O b)) := g.u ∈ I ∧ g.v ∈ I

def adjoin (g : Pair b) (z : O b) : Pair b :=
  let y := g.v.im
  let w := z.im
  let d : ℤ := Int.gcd y w
  let v := lin g.v z (Int.gcdA y w) (Int.gcdB y w)
  let h := lin g.v z (w/d) (-(y/d))
  let u := lin g.u h (Int.gcdA g.u.re h.re) (Int.gcdB g.u.re h.re)
  ⟨u, lin v u 1 (-(v.re / u.re))⟩

theorem adjoin_inside {g : Pair b} {z : O b} (ig : g.Inside I) (iz : z ∈ I) :
    (adjoin g z).Inside I := by
  exact ⟨lin_mem ig.1 (lin_mem ig.2 iz _ _) _ _,
    lin_mem (lin_mem ig.2 iz _ _) (lin_mem ig.1 (lin_mem ig.2 iz _ _) _ _) _ _⟩

def genTwo (b a x : ℤ) : Pair b :=
  let z := edge b x
  adjoin ⟨(a : O b)^2, (a : O b)*z⟩ (z^2)

def genThree (b a x : ℤ) : Pair b :=
  let z := edge b x
  adjoin (adjoin ⟨(a : O b)^3, (a : O b)^2*z⟩ ((a : O b)*z^2)) (z^3)

lemma genTwo_inside (b a x : ℤ) : (genTwo b a x).Inside (J b a x ^ 2) := by
  have ha : (a : O b) ∈ J b a x := Ideal.subset_span (by simp)
  have hz : edge b x ∈ J b a x := Ideal.subset_span (by simp)
  exact adjoin_inside ⟨Ideal.pow_mem_pow ha 2,by
    rw [sq]; exact Ideal.mul_mem_mul ha hz⟩ (Ideal.pow_mem_pow hz 2)

lemma genThree_inside (b a x : ℤ) : (genThree b a x).Inside (J b a x ^ 3) := by
  have ha : (a : O b) ∈ J b a x := Ideal.subset_span (by simp)
  have hz : edge b x ∈ J b a x := Ideal.subset_span (by simp)
  refine adjoin_inside (adjoin_inside ⟨Ideal.pow_mem_pow ha 3,?_⟩ ?_) (Ideal.pow_mem_pow hz 3)
  · rw [show 3 = 2+1 from rfl,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha 2) hz
  · rw [show 3 = 2+1 from rfl,pow_succ']
    exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow hz 2)

def orderPair (g : Pair b) : Pair b :=
  let t := if g.u.norm ≤ g.v.norm then g else (⟨g.v,g.u⟩ : Pair b)
  if dot t.u t.v ≤ 0 then t else ⟨t.u,-t.v⟩

theorem order_inside {g : Pair b} (h : g.Inside I) : (orderPair g).Inside I := by
  have hz (t : Pair b) (ht : t.Inside I) :
      (if dot t.u t.v ≤ 0 then t else (⟨t.u,-t.v⟩ : Pair b)).Inside I := by
    split
    · exact ht
    · exact ⟨ht.1,I.neg_mem ht.2⟩
  apply hz (if g.u.norm ≤ g.v.norm then g else ⟨g.v,g.u⟩)
  split
  · exact h
  · exact ⟨h.2,h.1⟩

def advance (g : Pair b) : Pair b :=
  let d := g.u.norm
  let p := -dot g.u g.v
  ⟨g.u,lin g.v g.u 1 ((p + d/2) / d)⟩

def gauss : ℕ → Pair b → Pair b
  | 0, g => g
  | r+1, g =>
    let t := orderPair g
    if -2*dot t.u t.v ≤ t.u.norm then t else gauss r (advance t)

lemma gauss_inside (r : ℕ) {g : Pair b} (h : g.Inside I) : (gauss r g).Inside I := by
  induction r generalizing g with
  | zero => exact h
  | succ r ih =>
    have ho := order_inside h
    rw [gauss]
    split
    · exact ho
    · exact ih ⟨ho.1,lin_mem ho.2 ho.1 _ _⟩

def checkFan (a : ℤ) (e : ℕ) (g : Pair b) : Bool :=
  decide ((det g.u g.v = a^e ∨ det g.u g.v = -(a^e)) ∧ 0 < g.u.norm ∧
    g.u.norm ≤ g.v.norm ∧ dot g.u g.v ≤ 0 ∧ -2*dot g.u g.v ≤ g.u.norm)

theorem checked_fan {g : Pair b} (hi : g.Inside (J b a x ^ e))
    (hc : checkFan a e g = true) : Fan a x e g.u g.v := by
  unfold checkFan at hc
  obtain ⟨ha,hp,hw,ht,hs⟩ := of_decide_eq_true hc
  exact ⟨hi.1,hi.2,ha,hp,hw,ht,hs⟩

def checkShape (fuel : Fuel) (n : ℕ) (a x : ℤ) : Bool :=
  let t := gauss 64 (genThree n a x)
  let v := gauss 64 (genTwo n a x)
  checkFan a 3 t && checkFan a 2 v && testPair n a fuel t.u t.v v.u v.v

theorem checkShape_sound {fuel : Fuel} {n D E : ℕ} {c : ℤ} {t s : O (n : ℤ)}
    (h : Box n D E a x c t s) (pass : checkShape fuel n a x = true) :
    center D E ∈ centers := by
  simp only [checkShape,Bool.and_eq_true] at pass
  exact testPair_sound h (checked_fan (gauss_inside 64 (genThree_inside n a x)) pass.1.1)
    (checked_fan (gauss_inside 64 (genTwo_inside n a x)) pass.1.2) pass.2

end BealWork.Cone
end

/- Range.lean -/
section
namespace BealWork.Cone
open BealWork.Lattice BealWork.Triples

 
def sieve : ℕ :=
  9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824298784530

def good (b a x c : ℕ) : Prop :=
  Nat.gcd (Nat.gcd a (2*x)) c = 1 ∧ Nat.gcd (b / Nat.gcd b sieve) sieve = 1

instance (b a x c : ℕ) : Decidable (good b a x c) := by unfold good; infer_instance

lemma good_of_shape {b a x c : ℕ} (hb : Squarefree b)
    (s : Shape b a x c) : good b a x c := by
  have ha := (Nat.gcd_dvd_left (Nat.gcd a (2*x)) c).trans (Nat.gcd_dvd_left a (2*x))
  have hx := (Nat.gcd_dvd_left (Nat.gcd a (2*x)) c).trans (Nat.gcd_dvd_right a (2*x))
  have hc := Nat.gcd_dvd_right (Nat.gcd a (2*x)) c
  constructor
  · have h := s.prim (Nat.gcd (Nat.gcd a (2*x)) c) (by exact_mod_cast ha)
      (by exact_mod_cast hx) (by exact_mod_cast hc)
    exact Nat.dvd_one.mp (by exact_mod_cast h)
  · exact (Nat.coprime_div_gcd_of_squarefree hb).gcd_eq_one

def walk (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, lo => test lo && walk test len (lo+1)

lemma walk_sound {test : ℕ → Bool} {len lo i : ℕ} (h : walk test len lo = true)
    (hl : lo ≤ i) (hr : i < lo+len) : test i = true := by
  induction len generalizing lo with
  | zero => omega
  | succ r ih =>
    rw [walk,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with he|he
    · exact he ▸ h.1
    exact ih h.2 (by omega) (by omega)

def checkC (f : Fuel) (a x c : ℕ) : Bool :=
  let b := a*c-x^2
  if good b a x c then checkShape f b a x else true

def lastC (a x : ℕ) := (2^19+x^2)/a

def checkX (f : Fuel) (a x : ℕ) : Bool :=
  walk (checkC f a x) (lastC a x + 1 - a) a

def checkA (f : Fuel) (a : ℕ) : Bool :=
  walk (checkX f a) (a/2+1) 0

def complete (f : Fuel) := walk (checkA f) 1000 1

theorem checkA_sound_nat {f : Fuel} {b D E a x c : ℕ}
    (p : checkA f a = true) {t v : O (b : ℤ)} (h : Box b D E a x c t v) :
    center D E ∈ centers := by
  have ha : 1 ≤ a := by exact_mod_cast h.apos
  have hxa : 2*x ≤ a := by exact_mod_cast h.shape.right
  have hc : a ≤ c := by exact_mod_cast h.shape.ordered
  have hd : a*c = b+x^2 := by
    have hk := sub_eq_iff_eq_add.mp h.shape.discr
    exact_mod_cast hk
  have hlast : c ≤ lastC a x := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [mul_comm,hd]
    exact Nat.add_le_add_right h.btop _
  have q := walk_sound (test := checkX f a) (len := a/2+1) (lo := 0) (i := x) p
    (by omega) (by omega)
  have r := walk_sound (test := checkC f a x) (len := lastC a x + 1 - a) (lo := a)
    q hc (by omega)
  apply checkShape_sound h
  simpa only [checkC,hd,Nat.add_sub_cancel,ite_eq_left (good_of_shape h.bfree h.shape)] using r


 
theorem checkA_sound (pass : ∀ i : ℕ, 1 ≤ i → i ≤ 836 → ∃ f, checkA f i = true) :
    LatticeCover := by
  intro b D E a x c t v h
  have h1 := h.apos
  have h2 := h.shape.left
  have h3 := h.shape.ordered
  obtain ⟨a',ha⟩ : ∃ n : ℕ, a = ↑n := ⟨a.toNat,by omega⟩
  obtain ⟨x',hx⟩ : ∃ n : ℕ, x = ↑n := ⟨x.toNat,by omega⟩
  obtain ⟨c',hc⟩ : ∃ n : ℕ, c = ↑n := ⟨c.toNat,by omega⟩
  subst a x c
  have bound := h.shape.reduced_bound
  have lim : (b : ℤ) ≤ 524288 := by exact_mod_cast h.btop
  have ha' : (a' : ℤ) ≤ 836 := by by_contra! he; nlinarith
  obtain ⟨f,p⟩ := pass a' (by omega) (by omega)
  exact checkA_sound_nat p h

theorem complete_sound {f : Fuel} (pass : complete f = true) : LatticeCover := by
  apply checkA_sound
  intro i hi hi'
  exact ⟨f,walk_sound (len := 1000) (lo := 1) pass hi (by omega)⟩

theorem eliminate {f : Fuel} (hi : StepOneEstimate) (pass : complete f = true) :
    ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2) :=
  viaLattices hi (complete_sound pass)

end BealWork.Cone
end

/- EdgeCases.lean -/
section
namespace BealWork.Cone

def searchFuel : Fuel := ⟨4096,4096⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem check_first_lattice_large_b :
    checkShape searchFuel 524287 1 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem check_large_a :
    walk (checkA searchFuel) 6 831 = true := by decide +kernel

theorem remaining_sound
    (p : ∀ i : ℕ, 1 ≤ i → i ≤ 830 → ∃ f, checkA f i = true) :
    BealWork.Triples.LatticeCover := by
  apply checkA_sound
  intro i hi hu
  by_cases h : i ≤ 830
  · exact p i hi h
  exact ⟨_,walk_sound check_large_a (by omega) (by omega)⟩

end BealWork.Cone
end
