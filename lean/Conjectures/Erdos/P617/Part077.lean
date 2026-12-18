import Mathlib
import Conjectures.Erdos.P617.Part076
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/

/-! Discrete reductions for the remaining seven values. -/

namespace Bounty

/- XIII. The estimates for r from 17 to 23 -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Cutset
variable {u v z p q r a b c : ℝ}
section
variable {s t : ℝ}

structure Gauge (r p : ℝ) : Prop where
  np : 0 ≤ p
  top : r ≤ 1/4
  last : 2*r*(1+2*p)^2 ≤ (4*p)^2
  cubic : ∃ w : ℝ, 0 ≤ w ∧ r*(1+p) ≤ 3*w^2 ∧ 2*w^3 ≤ p*r

lemma Gauge.first (g : Gauge r p) (nv : 0 ≤ v) : 0 ≤ v^3-r*(1+p)*v+p*r := by
  obtain ⟨w,nw,lo,hi⟩ := g.cubic
  linarith only [mul_nonneg (sq_nonneg (v-w)) (add_nonneg nv (by linarith only [nw] : 0 ≤ 2*w)),
    mul_le_mul_of_nonneg_right lo nv,hi]

lemma Gauge.second (g : Gauge r p) (nv : 0 < v) (nz : 0 < z)
    (h : z^2+v^2 ≤ r) : z*v ≤ p*(z+v-2*z*v) := by
  have np := g.np
  have b : (z+v)^2 ≤ 2*r := by linarith only [h,sq_nonneg (v-z)]
  have u : (z+v)*(1+2*p) ≤ 4*p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans g.last
  linarith only [mul_le_mul_of_nonneg_left u (add_nonneg nz.le nv.le),
    mul_nonneg (sq_nonneg (v-z)) (by positivity : 0 ≤ 1+2*p)]

lemma Gauge.localBound (g : Gauge r p) (pu : 0 < u) (pv : 0 < v)
    (va : v ≤ a) (au : a+u ≤ 1)
    (h : u*(1-a)+v^2 ≤ r) : u*v ≤ p*(a*v+u*(1-v)) := by
  have np := g.np
  have pa := pv.trans_le va
  have l : u ≤ 1-a := by linarith only [au]
  have k := mul_le_mul_of_nonneg_left l pu.le
  have vu : v ≤ 1/2 := by nlinarith only [h,k,g.top,sq_nonneg u]
  rcases le_or_gt (a+v) 1 with av|av
  · have q : 0 < r-v^2 := by linarith only [h,mul_pos pu (pu.trans_le l)]
    have j : u*(v*(1-v)) ≤ a*(r-v^2) := by
      linarith only [mul_le_mul_of_nonneg_left h pa.le,mul_nonneg pu.le
        (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr av))]
    apply le_of_mul_le_mul_left _ q
    linarith only [mul_le_mul_of_nonneg_left j (mul_nonneg np pv.le),
      mul_nonneg pu.le (g.first pv.le)]
  let y := Real.sqrt (u*(1-a))
  have e : y^2 = u*(1-a) := Real.sq_sqrt (mul_nonneg pu.le (pu.le.trans l))
  have ny : 0 ≤ y := Real.sqrt_nonneg _
  have uy : u ≤ y := le_of_sq_le_sq (by linarith only [k,e]) ny
  have yb : y ≤ 1-a := le_of_sq_le_sq (by
    linarith only [e,mul_le_mul_of_nonneg_right l (pu.le.trans l)]) (pu.le.trans l)
  have ym : 0 ≤ a*y-u+u*y := by
    linarith only [mul_nonneg (sub_nonneg.mpr uy)
      (show 0 ≤ a-y by linarith only [yb,vu,av]),e]
  have d := g.second pv (pu.trans_le uy) (by linarith only [e,h])
  apply le_of_mul_le_mul_left _ (pu.trans_le uy)
  linarith only [mul_le_mul_of_nonneg_left d pu.le,mul_nonneg (mul_nonneg np pv.le) ym]


lemma Gauge.ordered (g : Gauge r p) (pu : 0 < u) (pv : 0 < v)
    (uv : u ≤ v) (us : u+s ≤ 1) (vt : v+t ≤ 1)
    (st : 1 ≤ s+t) (h : u*(1-s)+v*(1-t) ≤ r) :
    u*v ≤ p*(s*v+t*u) := by
  let a := s-(1-v-t)*(u/v)
  have e : a*v = s*v-(1-v-t)*u := by unfold a; field_simp
  have t1 : 0 ≤ 1-v-t := by linarith only [vt]
  have sa : a ≤ s := sub_le_self _ (mul_nonneg t1 (div_nonneg pu.le pv.le))
  have va : v ≤ a := by
    apply le_of_mul_le_mul_right _ pv
    linarith only [e,mul_nonneg t1 (sub_nonneg.mpr uv),mul_le_mul_of_nonneg_right st pv.le]
  have h₁ : u*(1-a)+v^2 ≤ r := by
    linarith only [h, mul_le_mul_of_nonneg_left (sub_nonneg.mpr uv) (sub_nonneg.mpr sa), e,mul_nonneg t1 (sub_nonneg.mpr uv)]
  have i := g.localBound pu pv va (by linarith only [sa,us]) h₁
  rw [show a*v+u*(1-v) = s*v+t*u by linarith only [e]] at i
  exact i

lemma Gauge.pair (g : Gauge r p) (pb : 0 < b) (pu : 0 < u) (pv : 0 < v)
    (us : u+s ≤ b) (vt : v+t ≤ b) (st : b ≤ s+t)
    (h : u*(b-s)+v*(b-t) ≤ r*b^2) :
    u*v ≤ p*(s*v+t*u) := by
  have u₀ : u/b+s/b ≤ 1 := by rw [← add_div]; exact (div_le_one pb).mpr us
  have v₀ : v/b+t/b ≤ 1 := by rw [← add_div]; exact (div_le_one pb).mpr vt
  have q₀ : 1 ≤ s/b+t/b := by rw [← add_div]; exact (one_le_div pb).mpr st
  have h₀ : u/b*(1-s/b)+v/b*(1-t/b) ≤ r := by
    field_simp
    linarith only [h]
  have k : u/b*(v/b) ≤ p*(s/b*(v/b)+t/b*(u/b)) := by
    rcases le_total (u/b) (v/b) with m|m
    · exact g.ordered (div_pos pu pb) (div_pos pv pb) m u₀ v₀ q₀ h₀
    rw [mul_comm (u/b),add_comm]
    exact g.ordered (div_pos pv pb) (div_pos pu pb) m v₀ u₀
      (by rw [add_comm];exact q₀) (by rw [add_comm];exact h₀)
  field_simp at k
  linarith only [k]

end
variable {x y i j : V}

def gap (G : Web V) (A B : Finset V) (w : V → ℝ) := ∑ i ∈ A, w i * holes G B w i

lemma gap_id (G : Web V) (A B : Finset V) (w : V → ℝ) :
    gap G A B w + rect G A B w w = (∑ i ∈ A,w i)*(∑ j ∈ B,w j) := by
  rw [gap,rect_load,← sum_add_distrib,sum_mul]
  exact sum_congr rfl fun i _ => by rw [← mul_add,holes_add]

lemma gap_sym (G : Web V) (A B : Finset V) (w : V → ℝ) :
    gap G A B w = gap G B A w := by
  have u := gap_id G A B w
  rw [rect_sym,mul_comm] at u
  exact add_right_cancel (u.trans (gap_id G B A w).symm)

lemma gap_full (h : Full G A) (s : B ⊆ A) (t : C ⊆ A) : gap G B C w = 0 := by
  unfold gap
  exact sum_eq_zero fun i hi => by
    rw [holes,show missed G C i = ∅ from eq_empty_of_forall_notMem fun j hj =>
      (mem_filter.mp hj).2 (h _ (s hi) _ (t (mem_filter.mp hj).1)),sum_empty,mul_zero]

lemma miss_full (h : Cap G X 2) (hx : x ∈ X) (s : A ⊆ X) :
    Full G (missed G A x) := by
  intro i hi j hj
  obtain ⟨ai,ni⟩ := mem_filter.mp hi
  obtain ⟨aj,nj⟩ := mem_filter.mp hj
  by_contra n
  have xi : x ≠ i := fun f => ni (f ▸ G.diag _)
  have xj : x ≠ j := fun f => nj (f ▸ G.diag _)
  have ij : i ≠ j := fun f => n (f ▸ G.diag _)
  have b := h {x,i,j} (by
    intro p hp; simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl;exact hx;exact s ai;exact s aj)
    (by
      simp only [mem_insert,mem_singleton]
      rintro p (rfl|rfl|rfl) q (rfl|rfl|rfl) ne link
      all_goals first | exact ne rfl | exact ni link | exact nj link | exact n link |
        exact ni (G.sym link) | exact nj (G.sym link) | exact n (G.sym link))
  simp [xi,xj,ij] at b

lemma miss_sub (m : A ⊆ X) : missed G A x ⊆ missed G X x := by
  intro i hi
  exact mem_filter.mpr ⟨m (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

lemma hole_nn (n : Nonneg A w) (x : V) : 0 ≤ holes G A w x :=
  sum_nonneg (n.mono (filter_subset ..))

lemma miss_pos (pw : Positive A w) (hj : j ∈ A) (n : ¬G.link i j) : 0 < holes G A w i :=
  sum_pos (pw.mono (filter_subset ..)) ⟨_,mem_filter.mpr ⟨hj,n⟩⟩

lemma load_nn (n : Nonneg A w) (i : V) : 0 ≤ load G A w i :=
  sum_nonneg fun j hj => mul_nonneg (n j hj) (G.nn _ _)

lemma hole_sum (h : Cap G X 2) (hi : i ∈ X) (hj : j ∈ X)
    (s : A ⊆ X) (n : ¬G.link i j) :
    Disjoint (missed G A i) (missed G A j) := by
  refine disjoint_left.mpr fun k hk h' => n ?_
  exact miss_full h (s (mem_filter.mp hk).1) Subset.rfl _ (mem_filter.mpr
    ⟨hi,fun e => (mem_filter.mp hk).2 (G.sym e)⟩) _ (mem_filter.mpr
      ⟨hj,fun e => (mem_filter.mp h').2 (G.sym e)⟩)

lemma hole_joint (h : Cap G X 2) (hi : i ∈ X) (hj : j ∈ X)
    (s : A ⊆ X) (n : ¬G.link i j) {f : V → ℝ} (nf : Nonneg A f) :
    (∑ a ∈ missed G A i, f a) + (∑ a ∈ missed G A j, f a) ≤ ∑ a ∈ A,f a := by
  rw [← sum_union (hole_sum h hi hj s n)]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset ..) (filter_subset ..))
    fun _ h _ => nf _ h


structure Split (X A B : Finset V) : Prop where
  join : A ∪ B = X
  sep : Disjoint A B

namespace Split
variable (d : Split X A B)
include d
lemma flip : Split X B A := ⟨(union_comm ..).trans d.join,d.sep.symm⟩
lemma left : A ⊆ X := d.join ▸ subset_union_left
lemma right : B ⊆ X := d.flip.left

lemma sum (f : V → ℝ) : (∑ i ∈ A,f i)+(∑ i ∈ B,f i) = ∑ i ∈ X,f i := by
  rw [← sum_union d.sep,d.join]

lemma rest : B = X\A := by
  rw [← d.join]
  ext i
  have n : i ∈ A → i ∈ B → False := fun h g => disjoint_left.mp d.sep h g
  simp only [mem_sdiff,mem_union]
  tauto

lemma move (hi : i ∈ A) : Split X (A.erase i) (insert i B) := by
  constructor
  · rw [← d.join]
    ext j
    simp only [mem_union,mem_insert,mem_erase]
    by_cases e : j = i
    · simp [e,hi]
    simp [e]
  exact disjoint_left.mpr fun j hj hk => (mem_insert.mp hk).elim
    (mem_erase.mp hj).1 (disjoint_left.mp d.sep (mem_erase.mp hj).2)

lemma gap_sum (G : Web V) (w : V → ℝ) :
    gap G X X w = gap G A A w + gap G B B w + 2*gap G A B w := by
  have k : gap G X X w = gap G A X w + gap G B X w := (d.sum _).symm
  have m (S : Finset V) : gap G X S w = gap G A S w + gap G B S w := (d.sum _).symm
  rw [k,gap_sym G A X,gap_sym G B X,m,m,gap_sym G B A]
  ring

lemma sq (G : Web V) (w : V → ℝ) :
    Packet617.sq G X w = Packet617.sq G B w + 2*rect G A B w w + Packet617.sq G A w := by
  rw [d.rest]
  exact sq_split G d.left w

end Split

lemma division (h : A ⊆ X) : Split X A (X\A) := by
  refine ⟨?_,disjoint_sdiff_self_right⟩
  ext i
  have : i ∈ A → i ∈ X := @h i
  simp only [mem_union,mem_sdiff]
  tauto

structure Best (G : Web V) (X A B : Finset V) (w : V → ℝ) : Prop extends Split X A B where
  top : ∀ {S T : Finset V}, Split X S T → gap G S T w ≤ gap G A B w
  pw : Positive X w
  cap : Cap G X 2

lemma choose (p : Positive X w) (h : Cap G X 2) :
    ∃ A B, Best G X A B w := by
  obtain ⟨A,hA,hm⟩ := exists_max_image X.powerset (fun S => gap G S (X\S) w)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨_,_,division (mem_powerset.mp hA),?_,p,h⟩
  intro S T spl
  rw [spl.rest]
  exact hm S (mem_powerset.mpr spl.left)

namespace Best
variable (d : Best G X A B w)
include d

lemma flip : Best G X B A w := ⟨d.toSplit.flip,fun e => (d.top e).trans_eq (gap_sym ..),d.pw,d.cap⟩

lemma swap (hi : i ∈ A) : holes G A w i ≤ holes G B w i := by
  have n := disjoint_left.mp d.sep hi
  have t := d.top (d.move hi)
  have u : gap G (A.erase i) (insert i B) w = w i * holes G (A.erase i) w i +
      gap G (A.erase i) B w := by
    rw [gap_sym,gap_sym G (A.erase i) B,gap,sum_insert n]
    rfl
  have v : gap G A B w = w i * holes G B w i+gap G (A.erase i) B w :=
    (add_sum_erase _ _ hi).symm
  have m : missed G (A.erase i) i = missed G A i := by
    ext x
    simp only [missed,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => h.2 (e ▸ G.diag _),h.1⟩,h.2⟩⟩
  rw [u,v,holes,m] at t
  exact le_of_mul_le_mul_left (le_of_add_le_add_right t) (d.pw i (d.left hi))

end Best

def pairSum (G : Web V) (A : Finset V) (w : V → ℝ) (F : V → V → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ missed G A i, w i * w j * F i j

lemma swapSum (G : Web V) (A : Finset V) (w : V → ℝ) (F : V → V → ℝ) :
    pairSum G A w F = pairSum G A w (fun i j => F j i) := by
  simp only [pairSum,missed,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [mul_comm (w j),show G.link j i ↔ G.link i j from ⟨G.sym,G.sym⟩]

lemma sumPair_left (G : Web V) (A : Finset V) (w f : V → ℝ) :
    pairSum G A w (fun i _ => f i) = ∑ i ∈ A,w i * (holes G A w i * f i) := by
  simp only [pairSum,holes,sum_mul,mul_sum,mul_assoc]

lemma pairSum_of_gap (G : Web V) (A : Finset V) (w u : V → ℝ) (p : ℝ) :
    pairSum G A w (fun i j => u i * u j+p) =
      gap G A A (fun i => w i * u i) + p * gap G A A w := by
  simp only [pairSum,gap,holes,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma pair_bound (pw : Positive A w) {f : V → ℝ} {F : V → V → ℝ}
    (nf : Nonneg A f)
    (p : ∀ i ∈ A, ∀ j ∈ A, ¬G.link i j →
      2 * F i j ≤ f i / holes G A w i + f j / holes G A w j) :
    pairSum G A w F ≤ ∑ i ∈ A,w i*f i := by
  let z := fun i => f i / holes G A w i
  have h : 2*pairSum G A w F ≤ pairSum G A w (fun i _ => z i) + pairSum G A w (fun _ j => z j) := by
    simp only [pairSum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    obtain ⟨hj,n⟩ := mem_filter.mp hj
    unfold z
    linarith only [mul_le_mul_of_nonneg_left (p i hi j hj n) (mul_nonneg (pw.nn _ hi) (pw.nn _ hj))]
  rw [swapSum G A w (fun _ j => z j),sumPair_left] at h
  have t : (∑ i ∈ A,w i*(holes G A w i*z i)) ≤ ∑ i ∈ A,w i*f i := by
    apply sum_le_sum
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (pw.nn _ hi)
    unfold z
    by_cases e : holes G A w i = 0
    · simpa only [e,zero_mul] using nf i hi
    exact (mul_div_cancel₀ _ e).le
  linarith only [h,t]

namespace Best
variable (d : Best G X A B w)
include d

lemma simple (hi : i ∈ X) :
    (∑ j ∈ missed G X i,w j * holes G X w j) ≤ gap G A B w := by
  have h : missed G X i ⊆ X := filter_subset ..
  have a := d.top (division h)
  have id : gap G (missed G X i) X w = gap G (missed G X i) (missed G X i) w +
      gap G (missed G X i) (X\missed G X i) w := by
    rw [gap_sym G _ X,gap_sym G _ (X\_)]
    exact ((division h).sum _).symm
  rw [gap_full (miss_full d.cap hi Subset.rfl) Subset.rfl Subset.rfl,zero_add] at id
  exact id.le.trans a

lemma average : gap G X X w ^ 2 ≤ gap G A B w * (∑ i ∈ X,w i)^2 := by
  let m := ∑ i ∈ X,w i
  let h := holes G X w
  have u : (∑ i ∈ X,w i * (h i*h i)) ≤ gap G A B w * m := by
    rw [← sumPair_left,swapSum]
    unfold m
    rw [mul_comm,sum_mul]
    apply sum_le_sum
    intro i hi
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (d.simple hi) (d.pw.nn _ hi)
  rcases X.eq_empty_or_nonempty with e|ne
  · simp [e,gap]
  have p := sum_pos d.pw ne
  have v := (div_le_iff₀ p).mp (sq_sum_div_le_sum_sq_div X (fun i => w i*h i) d.pw)
  have k : (∑ i ∈ X,(w i*h i)^2/w i) = ∑ i ∈ X,w i * (h i*h i) := by
    exact sum_congr rfl fun i hi => by have := d.pw i hi; field_simp
  rw [k] at v
  exact v.trans ((mul_le_mul_of_nonneg_right u p.le).trans_eq (by unfold m;ring))

end Best

namespace Best
variable (d : Best G X A B w)
include d

lemma joint (hi : i ∈ A) (hj : j ∈ A) (n : ¬G.link i j) :
    (∑ k ∈ B, w k) ≤ load G B w i + load G B w j := by
  have u : holes G B w i + holes G B w j ≤ ∑ k ∈ B,w k :=
    hole_joint d.cap (d.left hi) (d.left hj) d.right n (d.pw.nn.mono d.right)
  linarith only [holes_add G B w i, holes_add G B w j,u]

lemma block (hi : i ∈ A) {k : V} (hk : k ∈ missed G A i) :
    holes G B w i ≤ load G B w k := by
  linarith only [d.joint hi (mem_filter.mp hk).1 (mem_filter.mp hk).2,holes_add G B w i]

lemma block_sum (hi : i ∈ A) (p : ℝ) :
    holes G A w i * (holes G B w i-p) ≤
      ∑ k ∈ missed G A i, w k * (load G B w k-p) := by
  rw [holes,sum_mul]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (sub_le_sub (d.block hi hk) (le_refl p))
    (d.pw.nn _ (d.left (mem_filter.mp hk).1))

lemma nn (i : V) : 0 ≤ load G B w i := load_nn (d.pw.nn.mono d.right) i

lemma size (hi : i ∈ A) :
    (holes G A w i)^2 ≤ rect G A B w w := by
  have h := d.block_sum hi 0
  simp only [sub_zero] at h
  rw [rect_load]
  exact (show (holes G A w i)^2 ≤ holes G A w i*holes G B w i by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (d.swap hi) (hole_nn (d.pw.nn.mono d.left) _)).trans
      (h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        fun k hk _ => mul_nonneg (d.pw.nn _ (d.left hk)) (d.nn k)))

lemma deduct (hi : i ∈ A) (hj : j ∈ A) (n : ¬G.link i j)
    (price : ∀ k ∈ A, p ≤ load G B w k) :
    holes G A w i * holes G B w i + holes G A w j * holes G B w j +
      ((∑ k ∈ A,w k)-holes G A w i-holes G A w j)*p ≤ rect G A B w w := by
  have u := hole_joint d.cap (d.left hi) (d.left hj) d.left n
    (f:=fun k => w k*(load G B w k-p))
    (fun k hk => mul_nonneg (d.pw.nn _ (d.left hk)) (sub_nonneg.mpr (price k hk)))
  have v := (add_le_add (d.block_sum hi p) (d.block_sum hj p)).trans u
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at v
  rw [rect_load]
  linarith only [v]

lemma crude (hi : i ∈ A) (hj : j ∈ A) (n : ¬G.link i j) :
    holes G A w i * holes G B w i + holes G A w j * holes G B w j ≤ rect G A B w w := by
  simpa using d.deduct hi hj n (p:=0) fun k _ => d.nn k

end Best

lemma pair_one (G : Web V) (A : Finset V) (w : V → ℝ) :
    pairSum G A w (fun _ _ => 1) = gap G A A w := by
  simp only [pairSum,gap,holes,mul_sum,mul_one]

def Local (G : Web V) (A B : Finset V) (w : V → ℝ) (p : ℝ) :=
  ∀ i ∈ A, ∀ j ∈ A, ¬G.link i j →
    holes G A w i*holes G B w i + holes G A w j*holes G B w j ≤ p

namespace Best
variable (d : Best G X A B w)
include d

lemma cover (hi : i ∈ A) (nu : 0 ≤ u) (lim : ∀ j ∈ B, holes G B w j ≤ u) :
    gap G B B w ≤ 2*u*load G B w i := by
  have s : 2*u*load G B w i = ∑ j ∈ B,w j*(2*u*G.hit i j) := by
    rw [load,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← pair_one,s]
  have b (j : V) (hj : j ∈ B) (h : 0 < holes G B w j) : 2*G.hit i j ≤ 2*u*G.hit i j/holes G B w j :=
    (le_div_iff₀ h).mpr (by linarith only [mul_le_mul_of_nonneg_right (lim j hj) (G.nn i j)])
  apply pair_bound (d.pw.mono d.right) (fun j _ => mul_nonneg (mul_nonneg (by norm_num) nu) (G.nn i j))
  intro j hj k hk n
  have l : 1 ≤ G.hit i j+G.hit i k := by
    by_cases a : G.link i j
    · rw [G.on a]
      exact le_add_of_nonneg_right (G.nn _ _)
    have m : G.link i k := by
      by_contra v
      exact n (miss_full d.cap (d.left hi) d.right j (mem_filter.mpr ⟨hj,a⟩) k (mem_filter.mpr ⟨hk,v⟩))
    rw [G.on m]
    exact le_add_of_nonneg_left (G.nn _ _)
  have h := d.pw.mono d.right
  linarith only [l,b j hj (miss_pos h hk n),b k hk (miss_pos h hj (fun e => n (G.sym e)))]

lemma local_cut (pa : 0 < a) (wt : ∑ k ∈ A,w k = a)
    (lo : rect G A B w w ≤ 0.168*a^2) :
    Local G A B w (rect G A B w w - gap G B B w/2) := by
  have lim (j : V) (hj : j ∈ B) : holes G B w j ≤ 0.41*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rect_sym] at lo
    linarith only [d.flip.size hj,lo,sq_nonneg a]
  let p := gap G B B w / (2*(0.41*a))
  have price (k : V) (hk : k ∈ A) : p ≤ load G B w k :=
    (div_le_iff₀' (by positivity : 0 < 2*(0.41*a))).mpr (d.cover hk (by positivity) lim)
  have np : 0 ≤ p := div_nonneg
    (sum_nonneg fun k hk => mul_nonneg (d.pw.nn _ (d.right hk))
      (hole_nn (d.pw.nn.mono d.right) k)) (by positivity)
  have eq : 2*(0.41*a)*p = gap G B B w := mul_div_cancel₀ _ (by positivity)
  intro i hi j hj n
  have r (i : V) (hi : i ∈ A) := mul_le_mul_of_nonneg_left (d.swap hi)
    (hole_nn (G:=G) (d.pw.nn.mono d.left) i)
  have q : holes G A w i + holes G A w j ≤ 0.59*a := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [d.crude hi hj n,lo,r i hi,r j hj,sq_nonneg (holes G A w i-holes G A w j),sq_nonneg a]
  have h := d.deduct hi hj n price
  rw [wt] at h
  linarith only [h,eq,mul_le_mul_of_nonneg_right q np]

lemma upper (g : Gauge r p) (pb : 0 < b) (wB : (∑ k ∈ B,w k)=b)
    (h : Local G A B w (r*b^2)) :
    gap G A A w ≤ 2*p*rect G A B w w := by
  rw [← pair_one,rect_load,mul_sum]
  simp_rw [mul_left_comm (2*p)]
  apply pair_bound (d.pw.mono d.left) (f:=fun i => 2*p*load G B w i) (fun i _ => mul_nonneg (mul_nonneg (by norm_num) g.np) (d.nn i))
  intro i hi j hj n
  have pi := miss_pos (d.pw.mono d.left) hj n
  have pj := miss_pos (d.pw.mono d.left) hi (fun e => n (G.sym e))
  have ei := holes_add G B w i
  have ej := holes_add G B w j
  rw [wB] at ei ej
  have joint := d.joint hi hj n
  rw [wB] at joint
  have l := g.pair pb pi pj (s:=load G B w i) (t:=load G B w j)
    (by linarith only [ei,d.swap hi]) (by linarith only [ej,d.swap hj]) joint
    (by rw [← eq_sub_of_add_eq ei,← eq_sub_of_add_eq ej]; exact h _ hi _ hj n)
  field_simp
  linarith only [l]

end Best

variable {M T Q m : ℝ}

end Cutset
end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Cutset
open Sharp (Gap)
variable {T U Q M E b a m j n K τ : ℝ}

def psi (δ T : ℝ) := (2+1.04*δ+T)*T
def rate (δ : ℝ) := δ/(1-δ)
def cut (E : ℝ) := min E 12
def part (δ E : ℝ) := 1-rate δ*cut E
def rebate (δ E : ℝ) := (1-δ)*(rate δ)^2*(2*cut E*E-(cut E)^2-E)

def down (w l : V → ℝ) (δ : ℝ) (i : V) := w i * part δ (l i-1)

structure Span (δ : ℝ) : Prop where
  ld : 0.04347 ≤ δ
  ud : δ ≤ 0.05883

namespace Span
variable (s : Span δ)
include s

lemma pd : 0 < δ := by linarith only [s.ld]
lemma md : 0 < 1-δ := by linarith only [s.ud]
lemma ps : 0 < 1-2*δ := by linarith only [s.ud]
lemma pn : 0 < rate δ := div_pos s.pd s.md
lemma rs : rate δ * (1-δ) = δ := div_mul_cancel₀ _ s.md.ne'
lemma ur : rate δ ≤ 0.06251 := (div_le_iff₀ s.md).mpr (by linarith only [s.ud])
lemma low (E : ℝ) : 0 ≤ part δ E := by
  unfold part cut
  linarith only [s.ur,mul_le_mul_of_nonneg_left (min_le_right E 12) s.pn.le]

lemma rich (g : E = 0 ∨ 1 ≤ E) : 0 ≤ rebate δ E := by
  apply mul_nonneg (mul_nonneg s.md.le (sq_nonneg _))
  unfold cut
  rcases g with rfl|g
  · norm_num
  rcases le_total E 12 with e|e
  · rw [min_eq_left e]
    nlinarith only [g]
  rw [min_eq_right e]
  linarith only [e]

lemma coefficient : 2*rate δ-rate δ^2 ≤ δ*(2+1.04*δ) := by
  unfold rate
  have := s.md
  field_simp
  linarith only [sq_nonneg δ,sq_nonneg (δ^2),sq_nonneg (δ*(1-δ))]

lemma cap (nj : 0 ≤ j) (uj : j ≤ (1-rate δ)*T) :
    (rate δ+(rate δ)^2)*j^2 ≤ δ*T^2 := by
  have nt : 0 ≤ T := nonneg_of_mul_nonneg_right (nj.trans uj) (by linarith only [s.ur])
  have e : δ ≤ rate δ := by linarith only [s.rs,mul_pos s.pn s.pd]
  have h : j ≤ (1-δ)*T := by linarith only [uj,mul_le_mul_of_nonneg_right e nt]
  have hh := pow_le_pow_left₀ nj h 2
  unfold rate
  have := s.md
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh s.pd.le,hh]

end Span


def excess (G : Web V) (A : Finset V) (w l v : V → ℝ) (δ : ℝ) :=
  sq G A v - (1-δ)*normCost A w v - δ*(∑ i ∈ A,l i*v i)^2

def discount (A : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∑ i ∈ A, w i * rebate δ (l i-1)

lemma length_eq (A : Finset V) (w l : V → ℝ) :
    (∑ i ∈ A,l i*w i) = (∑ i ∈ A,w i)+lengthCost A w l := by
  rw [lengthCost,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

structure Side (A : Finset V) (w l : V → ℝ) (δ a T : ℝ) : Prop where
  span : Span δ
  pw : Positive A w
  space : Gap A l
  mass : (∑ i ∈ A,w i) = a
  len : lengthCost A w l = T

namespace Side
variable (s : Side A w l δ a T)
include s

lemma nt : 0 ≤ T := s.len ▸ len_nonneg s.pw.nn s.space.lower
lemma na : 0 ≤ a := s.mass ▸ sum_nonneg s.pw.nn
lemma ne {i : V} (hi : i ∈ A) : 0 ≤ l i-1 := sub_nonneg.mpr (s.space.lower _ hi)
lemma height {i : V} (hi : i ∈ A) : l i-1 = 0 ∨ 1 ≤ l i-1 := by
  rcases s.space i hi with h|h <;> [left;right] <;> linarith only [h]

lemma dn : Nonneg A (down w l δ) := fun i hi => mul_nonneg (s.pw.nn _ hi) (s.span.low _)

lemma du {i : V} (hi : i ∈ A) : down w l δ i ≤ w i := by
  exact mul_le_of_le_one_right (s.pw.nn i hi)
    (sub_le_self _ (mul_nonneg s.span.pn.le (le_min (s.ne hi) (by norm_num))))

lemma un : 0 ≤ discount A w l δ := sum_nonneg fun _ hi =>
  mul_nonneg (s.pw.nn _ hi) (s.span.rich (s.height hi))

lemma cheap : lengthCost A (down w l δ) l ≤ (1-rate δ)*T := by
  rw [← s.len,lengthCost,lengthCost,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rcases s.height hi with e|e
  · rw [e,mul_zero,mul_zero,mul_zero]
  have c : 1 ≤ cut (l i-1) := le_min e (by norm_num)
  unfold down part
  linarith only [mul_le_mul_of_nonneg_right c
    (mul_nonneg (mul_nonneg (s.pw.nn _ hi) s.span.pn.le) (s.ne hi))]

lemma length :
    (∑ i ∈ A,l i*down w l δ i) ≤ a+(1-rate δ)*T := by
  rw [length_eq,← s.mass]
  exact add_le_add (sum_le_sum fun _ hi => s.du hi) s.cheap

lemma correction :
    (1-δ)*(2*(∑ i ∈ A,down w l δ i)-normCost A w (down w l δ)-
      2*rate δ*lengthCost A (down w l δ) l) =
      (1-δ)*(a-(2*rate δ-rate δ^2)*T) + discount A w l δ := by
  rw [← s.mass,← s.len]
  simp only [normCost,lengthCost,discount,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have wi := s.pw i hi
  unfold down part rebate
  field_simp
  ring

lemma own (G : Web V) :
    (1-δ)*(a-1-δ*psi δ T)+discount A w l δ ≤
      excess G A w l (down w l δ) δ + gap G A A (down w l δ) := by
  let v := down w l δ
  let j := lengthCost A v l
  let m := ∑ i ∈ A,v i
  have h : gap G A A v + sq G A v = m*m := gap_id G A A v
  have k := s.span.cap (len_nonneg s.dn s.space.lower) s.cheap
  have p := mul_le_mul_of_nonneg_right s.span.coefficient s.nt
  have md := s.span.md.le
  unfold excess psi
  rw [length_eq]
  dsimp only [m,v] at h
  linarith only [s.correction,h,
    mul_le_mul_of_nonneg_left k md,mul_le_mul_of_nonneg_left p md,
    mul_nonneg md (sq_nonneg (m-1-rate δ*j)),
    congrArg (fun k => k*(2*m*j+j^2)) s.span.rs]

end Side

lemma Split.pay {u : V → ℝ} (d : Split X A B) (pal : Pal G X w l δ)
    (nv : Nonneg A v) (nu : Nonneg B u) :
    excess G A w l v δ + excess G B w l u δ +
      2*(rect G A B v u-δ*(∑ i ∈ A,l i*v i)*(∑ i ∈ B,l i*u i)) ≤ 0 := by
  let f := fun i => if i ∈ A then v i else u i
  have a : ∀ i ∈ A,f i = v i := fun _ hi => ite_eq_left hi
  have b : ∀ i ∈ B,f i = u i := fun _ hi => ite_eq_right (disjoint_left.mp d.sep.symm hi)
  have h := pal f (by
    intro i hi
    rw [← d.join] at hi
    rcases mem_union.mp hi with e|e
    · rw [a _ e];exact nv _ e
    rw [b _ e];exact nu _ e)
  have n : normCost X w f = normCost A w v+normCost B w u := by
    rw [normCost,← d.sum]
    exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [a _ hi])
      (sum_congr rfl fun i hi => by rw [b _ hi])
  have e : (∑ i ∈ X,l i*f i) = (∑ i ∈ A,l i*v i)+(∑ i ∈ B,l i*u i) := by
    rw [← d.sum]
    exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [a _ hi])
      (sum_congr rfl fun i hi => by rw [b _ hi])
  rw [d.sq,Packet617.sq,Packet617.sq,Arcs.rect_eq_of_agree G b b,
    Arcs.rect_eq_of_agree G a b,Arcs.rect_eq_of_agree G a a,n,e] at h
  unfold excess Packet617.sq
  linarith only [h]

lemma average_sq (n : Nonneg A v) (f : V → ℝ) :
    (∑ i ∈ A,v i*f i)^2 ≤ (∑ i ∈ A,v i)*(∑ i ∈ A,v i*(f i)^2) := by
  have h : 2*(∑ i ∈ A,v i*f i)*(∑ j ∈ A,v j*f j) ≤
      (∑ i ∈ A,v i*(f i)^2)*(∑ j ∈ A,v j) + (∑ i ∈ A,v i)*(∑ j ∈ A,v j*(f j)^2) := by
    rw [mul_sum _ _ (2:ℝ),sum_mul,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j hj => by
      linarith only [mul_nonneg (mul_nonneg (n _ hi) (n _ hj)) (sq_nonneg (f i-f j))]
  linarith only [h]

def loadFee (δ T E : ℝ) := 1-δ+δ/(1-2*δ)*T*E

def byRate (w f : V → ℝ) (i : V) := w i * f i

lemma Side.cauchy (s : Side A w l δ a T) (f : V → ℝ) :
    lengthCost A (byRate w f) l ^ 2 ≤ T*(∑ i ∈ A,w i*(l i-1)*(f i)^2) := by
  have g := average_sq (v:=fun i => w i*(l i-1)) (A:=A)
    (fun _ hi => mul_nonneg (s.pw.nn _ hi) (s.ne hi)) f
  rw [← s.len]
  refine le_trans (le_of_eq ?_) g
  congr 1
  exact sum_congr rfl fun i _ => by unfold byRate;ring

lemma Side.outside (s : Side A w l δ a T) (cp : Cap G A 2) (nf : Nonneg A f) :
    -(∑ i ∈ A,w i*(loadFee δ T (l i-1)*(f i)^2)) ≤ excess G A w l (byRate w f) δ := by
  let v := byRate w f
  let m := ∑ i ∈ A,v i
  let u := lengthCost A v l
  have hv : Nonneg A v := fun _ hi => mul_nonneg (s.pw.nn _ hi) (nf _ hi)
  have c := cp.lower hv
  norm_num at c
  have r : normCost A w v = ∑ i ∈ A,w i*(f i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    have := s.pw i hi
    unfold v byRate
    field_simp
  have x : δ*(m+u)^2 ≤ m^2/2+δ/(1-2*δ)*u^2 := by
    have p := s.span.ps
    apply le_of_mul_le_mul_left _ p
    rw [mul_add (1-2*δ),← mul_assoc (1-2*δ) (δ/(1-2*δ)),mul_div_cancel₀ _ p.ne']
    linarith only [sq_nonneg ((1-2*δ)*m-2*δ*u)]
  have y : (∑ i ∈ A,w i*(loadFee δ T (l i-1)*(f i)^2)) =
      (1-δ)*(∑ i ∈ A,w i*(f i)^2)+δ/(1-2*δ)*(T*∑ i ∈ A,w i*(l i-1)*(f i)^2) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold loadFee;ring
  unfold excess
  rw [length_eq A _ l]
  linarith only [c,x,r,y,mul_le_mul_of_nonneg_left (s.cauchy f) (div_nonneg s.span.pd.le s.span.ps.le),
    congrArg (fun x => (1-δ)*x) r]


def offer (δ b U E y : ℝ) :=
  y - rate δ * U - δ*(b+(1-rate δ)*U)*(1+E)

def price (δ b T U E y : ℝ) := max 0 (offer δ b U E y) / loadFee δ T E

def gain (δ b T U E y : ℝ) := (max 0 (offer δ b U E y))^2 / loadFee δ T E

lemma Span.pos (s : Span δ) (n : 0 ≤ T) (p : 0 ≤ E) : 0 < loadFee δ T E :=
  (add_pos_of_pos_of_nonneg) s.md (mul_nonneg
    (mul_nonneg (div_nonneg s.pd.le s.ps.le) n) p)

lemma gain_id (s : Span δ) (n : 0 ≤ T) (p : 0 ≤ E) (y : ℝ) :
    let z := price δ b T U E y
    gain δ b T U E y = 2*z*offer δ b U E y-loadFee δ T E*z^2 := by
  dsimp only [price,gain]
  rcases le_total 0 (offer δ b U E y) with l|l
  · rw [max_eq_right l]
    have h := s.pos n p
    field_simp
    ring
  rw [max_eq_left l]
  simp

lemma Side.drop (s : Side B w l δ b U) (G : Web V) (i : V) :
    load G B w i - rate δ*U ≤ load G B (down w l δ) i := by
  rw [← s.len,lengthCost,load,load,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have k : 0 ≤ cut (l j-1) := le_min (s.ne hj) (by norm_num)
  have t : cut (l j-1)*G.hit i j ≤ l j-1 :=
    (mul_le_of_le_one_right k (G.ub i j)).trans (min_le_left ..)
  unfold down part
  linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg (s.pw.nn _ hj) s.span.pn.le)]

def reward (G : Web V) (A B : Finset V) (w l : V → ℝ) (δ b T U : ℝ) :=
  ∑ i ∈ A, w i*gain δ b T U (l i-1) (load G B w i)

lemma Side.award (d : Split X A B) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (cp : Cap G A 2) (pal : Pal G X w l δ) :
    (1-δ)*(b-1-δ*psi δ U)+discount B w l δ+reward G A B w l δ b T U ≤
      gap G B B (down w l δ) := by
  let f := fun i => price δ b T U (l i-1) (load G B w i)
  let h := down w l δ
  have n : Nonneg A f := fun i hi => div_nonneg (le_max_left ..)
    (s.span.pos s.nt (s.ne hi)).le
  have u : reward G A B w l δ b T U =
      2*(∑ i ∈ A,byRate w f i * offer δ b U (l i-1) (load G B w i)) -
        ∑ i ∈ A,w i*(loadFee δ T (l i-1)*(f i)^2) := by
    rw [reward,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [gain_id s.span s.nt (s.ne hi)]
    dsimp only [byRate,f]
    ring
  have y : (∑ i ∈ A,byRate w f i * offer δ b U (l i-1) (load G B w i)) ≤
      rect G A B (byRate w f) h-δ*(∑ i ∈ A,l i*byRate w f i)*(∑ i ∈ B,l i*h i) := by
    rw [rect_load,mul_sum _ _ δ,sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [show δ*(l i*byRate w f i)*(∑ j ∈ B,l j*h j) =
        byRate w f i*(δ*(∑ j ∈ B,l j*h j)*l i) by ring,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (s.pw.nn _ hi) (n _ hi))
    unfold offer h
    linarith only [t.drop G i,mul_le_mul_of_nonneg_right t.length
      (mul_nonneg s.span.pd.le (zero_le_one.trans (s.space.lower i hi)))]
  have z := d.pay pal (v:=byRate w f) (fun i hi => mul_nonneg (s.pw.nn _ hi) (n _ hi)) t.dn
  linarith only [s.outside cp n,z,u,y,t.own G]

lemma reward_nn (s : Side A w l δ a T) (G : Web V) (B : Finset V) (b U : ℝ) :
    0 ≤ reward G A B w l δ b T U :=
  sum_nonneg fun _ hi => mul_nonneg (s.pw.nn _ hi)
    (div_nonneg (sq_nonneg _) (s.span.pos s.nt (s.ne hi)).le)

lemma Side.downGap (s : Side A w l δ a T) (G : Web V) :
    gap G A A (down w l δ) ≤ gap G A A w := by
  refine sum_le_sum fun i hi => mul_le_mul (s.du hi) ?_ (hole_nn s.dn i) (s.pw.nn _ hi)
  exact sum_le_sum fun j hj => s.du (mem_filter.mp hj).1

end Cutset
end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Cutset
variable {u v z p q r a b c : ℝ}

namespace Best
variable (d : Best G X A B w)
include d

lemma firm_cut (pa : 0 < a) (wt : ∑ k ∈ A,w k = a)
    (lo : rect G A B w w ≤ 0.136*a^2) :
    Local G A B w (rect G A B w w - 0.64*gap G B B w) := by
  have lim (j : V) (hj : j ∈ B) : holes G B w j ≤ 0.37*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rect_sym] at lo
    linarith only [d.flip.size hj,lo,sq_nonneg a]
  let p := gap G B B w / (2*(0.37*a))
  have price (k : V) (hk : k ∈ A) : p ≤ load G B w k :=
    (div_le_iff₀' (by positivity : 0 < 2*(0.37*a))).mpr (d.cover hk (by positivity) lim)
  have np : 0 ≤ p := div_nonneg
    (sum_nonneg fun k hk => mul_nonneg (d.pw.nn _ (d.right hk))
      (hole_nn (d.pw.nn.mono d.right) k)) (by positivity)
  have eq : 2*(0.37*a)*p = gap G B B w := mul_div_cancel₀ _ (by positivity)
  intro i hi j hj n
  have r (i : V) (hi : i ∈ A) := mul_le_mul_of_nonneg_left (d.swap hi)
    (hole_nn (G:=G) (d.pw.nn.mono d.left) i)
  have q : holes G A w i + holes G A w j ≤ 0.522*a := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [d.crude hi hj n,lo,r i hi,r j hj,sq_nonneg (holes G A w i-holes G A w j),sq_nonneg a]
  have h := d.deduct hi hj n price
  rw [wt] at h
  linarith only [h,eq,mul_nonneg pa.le np,mul_le_mul_of_nonneg_right q np]

end Best

namespace Sage
variable {M T Q m : ℝ}

def phi (δ T Q : ℝ) := (2+1.04*δ+T)*T + 0.8*Q

structure Envelope (δ M T Q : ℝ) : Prop where
  ld : 0.04347 ≤ δ
  ud : δ ≤ 0.05883
  nm : 0 ≤ M
  nt : 0 ≤ T
  ut : T ≤ 0.67
  top : Q+1.53*T ≤ 1.026
  pal : Q ≤ δ*((2+M+T)^2-(2+M))
  bad : δ*phi δ T Q ≤ M

def wall (M : ℝ) := 0.164+1.164*M+0.541*M^2

def lbs (δ M T : ℝ) := wall M - δ*((2+M+T)^2-(2+M)) +
  0.062*(wall M-1.026+1.53*T)+1.161*(δ*phi δ T (wall M)-M)

lemma lbs_pos (M T : ℝ) : 0 < lbs 0.05883 M T := by
  unfold lbs wall phi
  linarith only [
    sq_nonneg (2*0.545272945464*M-2*0.05883*T-0.037719522144),
    sq_nonneg (2*(0.545272945464*0.00947163-0.05883^2)*T-
      (0.05883*0.037719522144-0.545272945464*0.000322172288616))]

def wall2 (M : ℝ) := 0.1532+1.1532*M+0.5383*M^2

def lbs2 (δ M T : ℝ) := wall2 M - δ*((2+M+T)^2-(2+M)) +
  0.058*(wall2 M-1.026+1.53*T)+1.149*(δ*phi δ T (wall2 M)-M)

lemma lbs2_pos (M T : ℝ) : 0 < lbs2 0.054 M T := by
  unfold lbs2 wall2 phi
  linarith only [
    sq_nonneg (2*0.54224088944*M-2*0.054*T-0.03367324224),
    sq_nonneg (2*(0.54224088944*0.008046-0.054^2)*T-
      (0.054*0.03367324224-0.54224088944*0.00031650336))]

namespace Envelope
variable (s : Envelope δ M T Q)
include s

lemma pd : 0 < δ := by linarith only [s.ld]

lemma bound : Q ≤ wall M := by
  have h : 0 ≤ (2+M+T)^2-(2+M) -
      1.161*((2+1.04*(0.05883+δ)+T)*T+0.8*wall M) := by
    unfold wall
    linarith only [s.nm,s.nt,sq_nonneg M,mul_nonneg s.nm s.nt,mul_le_mul_of_nonneg_right s.ud s.nt,
      mul_le_mul_of_nonneg_right s.ut s.nt]
  have w : 0 < lbs δ M T := by
    apply (lbs_pos M T).trans_le
    unfold lbs phi
    linarith only [mul_nonneg (sub_nonneg.mpr s.ud) h]
  by_contra! g
  have t := mul_le_mul_of_nonneg_left g.le s.pd.le
  have u := s.bad
  unfold lbs phi at w
  unfold phi at u
  linarith only [s.top,s.pal,u,t,g,w]

lemma lower : 0.459*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  have l := s.bound
  unfold wall at l
  linarith only [l]

lemma bound2 (d : δ ≤ 0.054) : Q ≤ wall2 M := by
  have h : 0 ≤ (2+M+T)^2-(2+M) -
      1.149*((2+1.04*(0.054+δ)+T)*T+0.8*wall2 M) := by
    unfold wall2
    linarith only [s.nm,s.nt,sq_nonneg M,mul_nonneg s.nm s.nt,mul_le_mul_of_nonneg_right d s.nt,
      mul_le_mul_of_nonneg_right s.ut s.nt]
  have w : 0 < lbs2 δ M T := by
    apply (lbs2_pos M T).trans_le
    unfold lbs2 phi
    linarith only [mul_nonneg (sub_nonneg.mpr d) h]
  by_contra! g
  have t := mul_le_mul_of_nonneg_left g.le s.pd.le
  have u := s.bad
  unfold lbs2 phi at w
  unfold phi at u
  linarith only [s.top,s.pal,u,t,g,w]

lemma low (d : δ ≤ 0.054) : 0.4617*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  have l := s.bound2 d
  unfold wall2 at l
  linarith only [l]

lemma high (h : 0.536 ≤ T) : 0.468*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  by_contra! g
  have u : 0 ≤ Q := by linarith only [g,s.nm,sq_nonneg M]
  have c := s.bad
  unfold phi at c
  linarith only [c,g,s.nm,sq_nonneg (M-0.067),s.top,h,mul_le_mul_of_nonneg_right s.ld u,
    mul_le_mul_of_nonneg_right s.ld s.nt, mul_le_mul_of_nonneg_right s.ld (sq_nonneg T),
    mul_le_mul_of_nonneg_right (show 0.04347^2 ≤ δ^2 by nlinarith only [s.ld]) s.nt,
    mul_le_mul_of_nonneg_right h s.nt]

lemma mid (d : 0.054 ≤ δ) (h : 0.51 ≤ T) : 0.4627*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  by_contra! g
  have u : 0 ≤ Q := by linarith only [g,s.nm,sq_nonneg M]
  have c := s.bad
  unfold phi at c
  linarith only [c,g,s.nm,sq_nonneg (M-0.081),s.top,h,mul_le_mul_of_nonneg_right d u,
    mul_le_mul_of_nonneg_right d s.nt, mul_le_mul_of_nonneg_right d (sq_nonneg T),
    mul_le_mul_of_nonneg_right (show 0.054^2 ≤ δ^2 by nlinarith only [d]) s.nt,
    mul_le_mul_of_nonneg_right h s.nt]

end Envelope

structure Frame (G : Web V) (X A B : Finset V) (w : V → ℝ) : Prop extends Best G X A B w where
  pm : 0 < ∑ i ∈ X,w i
  dense : 0.459*(∑ i ∈ X,w i)^2 ≤ gap G X X w

lemma top0 : Gauge 0.187 0.226 :=
  ⟨by norm_num,by norm_num,by norm_num,0.27645,by norm_num,by norm_num,by norm_num⟩

lemma top1 : Gauge 0.1631 0.206 :=
  ⟨by norm_num,by norm_num,by norm_num,0.25608,by norm_num,by norm_num,by norm_num⟩

lemma top2 : Gauge 0.121 0.17 :=
  ⟨by norm_num,by norm_num,by norm_num,0.2173,by norm_num,by norm_num,by norm_num⟩

lemma top3 : Gauge 0.1124 0.162 :=
  ⟨by norm_num,by norm_num,by norm_num,0.2087,by norm_num,by norm_num,by norm_num⟩

lemma top4 : Gauge 0.1067 0.157 :=
  ⟨by norm_num,by norm_num,by norm_num,0.20296,by norm_num,by norm_num,by norm_num⟩

namespace Frame
variable (d : Frame G X A B w)
include d

lemma flip : Frame G X B A w := ⟨d.toBest.flip,d.pm,d.dense⟩

lemma cut : 0.210681*(∑ i ∈ X,w i)^2 ≤ gap G A B w := by
  apply le_of_mul_le_mul_right _ (pow_pos d.pm 2)
  linarith only [d.average,pow_le_pow_left₀ (show 0 ≤ 0.459*(∑ i ∈ X,w i)^2 by positivity) d.dense 2]

lemma cross_nn : 0 ≤ rect G A B w w := rect_nn G (d.pw.nn.mono d.left) (d.pw.nn.mono d.right)

lemma pos : 0 < ∑ i ∈ B,w i := by
  have h : 0 < (∑ i ∈ A,w i)*(∑ i ∈ B,w i) := by
    rw [← gap_id G A B]
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos d.pm 2)) d.cut) d.cross_nn
  exact pos_of_mul_pos_right h (sum_nonneg (d.pw.nn.mono d.left))

lemma small : rect G A B w w ≤ 0.187*(∑ i ∈ B,w i)^2 := by
  have c := d.sum w
  have v := congrArg (fun k => k * (∑ i ∈ B,w i)) c
  linarith only [v,gap_id G A B w,d.cut,sq_nonneg
    (0.421362*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma budget : rect G A B w w - (gap G A A w+gap G B B w)/2 ≤
    0.08933*(∑ i ∈ B,w i)^2 := by
  have v := congrArg (fun k => k * (∑ i ∈ B,w i)) (d.sum w)
  linarith only [v,gap_id G A B w,d.gap_sum G w,d.dense,sq_nonneg
    (0.459*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma coarse (g : Gauge r p) (h : rect G A B w w ≤ r*(∑ i ∈ B,w i)^2) :
    gap G A A w ≤ 2*p*rect G A B w w :=
  d.upper g d.pos rfl fun _ hi _ hj n => (d.crude hi hj n).trans h

lemma first : gap G A A w ≤ 2*0.226*rect G A B w w := d.coarse top0 d.small

lemma narrow : rect G A B w w ≤ 0.1631*(∑ i ∈ B,w i)^2 := by
  have k := d.flip.first
  rw [rect_sym] at k
  linarith only [d.first,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]

lemma refineCut : Local G A B w (rect G A B w w - gap G B B w/2) := by
  apply d.local_cut d.flip.pos rfl
  rw [rect_sym]
  linarith only [d.flip.narrow,sq_nonneg (∑ i ∈ A,w i)]

lemma better (g : Gauge r p) (h : rect G A B w w - gap G B B w/2 ≤ r*(∑ i ∈ B,w i)^2) :
    gap G A A w ≤ 2*p*rect G A B w w :=
  d.upper g d.pos rfl fun _ hi _ hj n => (d.refineCut _ hi _ hj n).trans h

lemma sec : gap G A A w ≤ 2*0.206*rect G A B w w := d.coarse top1 d.narrow

lemma third : gap G A A w ≤ 2*0.17*rect G A B w w := by
  have k := d.flip.sec
  rw [rect_sym] at k
  apply d.better top2
  linarith only [d.sec,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]

lemma fourth : gap G A A w ≤ 2*0.162*rect G A B w w := by
  have k := d.flip.third
  rw [rect_sym] at k
  apply d.better top3
  linarith only [d.third,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]

lemma strong : Local G A B w (rect G A B w w - 0.64*gap G B B w) := by
  apply d.firm_cut d.flip.pos rfl
  have k := d.fourth
  rw [rect_sym]
  rw [rect_sym] at k
  linarith only [d.flip.fourth,k,d.flip.budget,sq_nonneg (∑ i ∈ A,w i)]

lemma nnB : 0 ≤ gap G B B w :=
  sum_nonneg fun i hi => mul_nonneg (d.pw.nn _ (d.right hi)) (hole_nn (d.pw.nn.mono d.right) i)

lemma final : gap G A A w ≤ 2*0.157*rect G A B w w := by
  apply d.upper top4 d.pos rfl
  intro i hi j hj n
  linarith only [d.strong _ hi _ hj n,d.fourth,d.budget,d.nnB,sq_nonneg (∑ i ∈ B,w i)]

lemma internal : gap G A A w ≤ 0.041*(∑ i ∈ B,w i)^2 := by
  have k := d.flip.final
  rw [rect_sym] at k
  linarith only [d.final,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]

lemma shield (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ A) (n : ¬G.link i j) :
    0.843*(holes G A w i*holes G B w i + holes G A w j*holes G B w j) ≤
      (∑ i ∈ X,w i)*(∑ i ∈ B,w i) - (∑ i ∈ B,w i)^2 - gap G X X w/2 := by
  have v := congrArg (fun k => k * (∑ i ∈ B,w i)) (d.sum w)
  linarith only [v,gap_id G A B w,d.gap_sum G w,d.strong i hi j hj n,d.final,d.nnB]

lemma plain : Local G A B w (0.106*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.strong _ hi _ hj n,d.final,d.budget,d.nnB,sq_nonneg (∑ i ∈ B,w i)]

lemma high (h : 0.468*(∑ i ∈ X,w i)^2 ≤ gap G X X w) :
    Local G A B w (0.082*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,h,sq_nonneg
    (0.468*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma low (h : 0.4617*(∑ i ∈ X,w i)^2 ≤ gap G X X w) :
    Local G A B w (0.0986*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,h,sq_nonneg
    (0.4617*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma mid (h : 0.4627*(∑ i ∈ X,w i)^2 ≤ gap G X X w) :
    Local G A B w (0.096*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,h,sq_nonneg
    (0.4627*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma large (h : 1.01 ≤ ∑ i ∈ B,w i) (m : (∑ i ∈ X,w i) ≤ 2.117) :
    Local G A B w (0.1042*(∑ i ∈ B,w i)^2) := by
  have e : 0.0376*(∑ i ∈ B,w i) ≤ (∑ i ∈ B,w i)-0.459*(∑ i ∈ X,w i) := by
    linarith only [h,m]
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,d.dense,pow_le_pow_left₀
    (mul_nonneg (by norm_num) d.pos.le) e 2,sq_nonneg (∑ i ∈ B,w i)]

lemma huge (h : 1.019 ≤ ∑ i ∈ B,w i) (m : (∑ i ∈ X,w i) ≤ 2.117) :
    Local G A B w (0.1033*(∑ i ∈ B,w i)^2) := by
  have e : 0.046*(∑ i ∈ B,w i) ≤ (∑ i ∈ B,w i)-0.459*(∑ i ∈ X,w i) := by
    linarith only [h,m]
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,d.dense,pow_le_pow_left₀
    (mul_nonneg (by norm_num) d.pos.le) e 2,sq_nonneg (∑ i ∈ B,w i)]

end Frame

variable {U : ℝ}

lemma Frame.minimum (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q) :
    0.95+0.09*U ≤ b := by
  have o := t.award d.toSplit.flip s (d.cap.mono d.right) pal
  have j := d.internal
  rw [t.mass] at j
  have l := (o.trans (s.downGap G)).trans j
  have u : (1-δ)*(a-1-δ*psi δ T) ≤ 0.041*b^2 :=
    le_trans (le_add_of_nonneg_right s.un)
      ((le_add_of_nonneg_right (reward_nn t G A a T)).trans l)
  by_contra! no
  have ut : U ≤ 0.67 := by linarith only [s.nt,e.ut]
  have b0 : b ≤ 1.011 := by linarith only [ut,no]
  have bg : (1-δ)*0.046 ≤ (1-δ)*(a-1-δ*psi δ T) := by
    apply mul_le_mul_of_nonneg_left _ s.span.md.le
    have h := e.bad
    unfold phi at h
    unfold psi
    linarith only [no,h,mul_nonneg e.pd.le nq,mul_le_mul_of_nonneg_right e.ld t.nt,
      mul_nonneg e.pd.le (sq_nonneg U),mul_nonneg (sq_nonneg δ) t.nt,ut,
      mul_nonneg (mul_nonneg e.pd.le s.nt) t.nt]
  linarith only [bg,u,pow_le_pow_left₀ t.na b0 2,e.ud]

lemma Frame.grow (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q)
    (ld : 0.054 ≤ δ) :
    1+0.054*(2.045+U)*U ≤ b+0.0436*b^2 := by
  have o := t.award d.toSplit.flip s (d.cap.mono d.right) pal
  have j := d.internal
  rw [t.mass] at j
  have l := (o.trans (s.downGap G)).trans j
  have u : (1-δ)*(a-1-δ*psi δ T) ≤ 0.041*b^2 :=
    le_trans (le_add_of_nonneg_right s.un)
      ((le_add_of_nonneg_right (reward_nn t G A a T)).trans l)
  have k : a-1-δ*psi δ T ≤ 0.0436*b^2 := by
    apply le_of_mul_le_mul_left _ s.span.md
    linarith only [u,mul_le_mul_of_nonneg_right e.ud (sq_nonneg b),sq_nonneg b]
  have v := e.bad
  unfold phi at v
  unfold psi at k
  linarith only [k,v,mul_nonneg e.pd.le nq,mul_le_mul_of_nonneg_right ld t.nt,
    mul_le_mul_of_nonneg_right ld (sq_nonneg U),t.nt,
    mul_le_mul_of_nonneg_right (show 0.054^2 ≤ δ^2 by nlinarith only [ld]) t.nt,
    mul_nonneg (mul_nonneg e.pd.le s.nt) t.nt]

lemma floor1 (p : 0 < b) (k : 1+0.054*(2.045+U)*U ≤ b+0.0436*b^2)
    (u : 0.3 ≤ U/b) : 0.994 ≤ b := by
  by_contra! v
  have a := (le_div_iff₀ p).mp u
  linarith only [k,v,a,pow_le_pow_left₀ (mul_nonneg (by norm_num) p.le) a 2,
    pow_le_pow_left₀ p.le v.le 2]

lemma floor2 (p : 0 < b) (k : 1+0.054*(2.045+U)*U ≤ b+0.0436*b^2)
    (u : 0.41 ≤ U/b) : 1.01 ≤ b := by
  by_contra! v
  have a := (le_div_iff₀ p).mp u
  linarith only [k,v,a,pow_le_pow_left₀ (mul_nonneg (by norm_num) p.le) a 2,
    pow_le_pow_left₀ p.le v.le 2]

lemma floor3 (p : 0 < b) (k : 1+0.054*(2.045+U)*U ≤ b+0.0436*b^2)
    (u : 0.465 ≤ U/b) : 1.019 ≤ b := by
  by_contra! v
  have a := (le_div_iff₀ p).mp u
  linarith only [k,v,a,pow_le_pow_left₀ (mul_nonneg (by norm_num) p.le) a 2,
    pow_le_pow_left₀ p.le v.le 2]

end Sage
end Cutset

end
end Packet617

/- Estimates for weights at a vertex of a maximum cut. -/

namespace Packet617
namespace Cutset.Sage
open Bits
open scoped Classical
noncomputable section

structure Setting where
  r : ℝ
  top : ℝ
  high : ℝ
  low : ℝ
  dmin : ℝ
  dmax : ℝ
  base : ℝ
  k : ℝ
  c : ℝ
  a : ℝ
  b : ℝ

def field0 : Setting := ⟨0.082,0.67,0.664,0,0.04347,0.05883,0.95,13,0.533,1.8,12.05⟩
def field1 : Setting := ⟨0.106,0.536,0.3,0,0.04347,0.05883,0.95,9,0.477,1.284,14.52⟩
def field2 : Setting := ⟨0.0986,0.536,0.537,0.3,0.04347,0.054,0.975,10.5,0.51765,1.451,15.26⟩
def field3 : Setting := ⟨0.096,0.536,0.537,0.3,0.054,0.05883,0.994,10.5,0.504,1.581,14.1⟩
def field4 : Setting := ⟨0.106,0.51,0.41,0.3,0.054,0.05883,0.994,9.5,0.5035,1.362,15.67⟩
def field5 : Setting := ⟨0.1042,0.51,0.465,0.41,0.054,0.05883,1.01,9.5,0.49495,1.452,15.17⟩
def field6 : Setting := ⟨0.1033,0.51,0.501,0.465,0.054,0.05883,1.019,9.5,0.490675,1.516,14.76⟩

namespace Setting

def bend (p : Setting) (s : ℝ) :=
  p.c + p.a*(s-0.5) + p.b*((s-0.5)*(s-0.5)*(s-0.5))

def poly (p : Setting) (d h E s x : ℝ) :=
  (1-d)*(1-d)*(0.79*d*s+0.94*d*h*E+0.79*d*d*(1.7+h)*E+p.k*(1-s)*x*x-
    x*(0.79*d+p.c+p.a*(s-0.5)+p.b*((s-0.5)*(s-0.5)*(s-0.5))))+
    0.85*(1-d)*d*d*(E*E-E)-x*((1-d-d*E)*(1-d-d*E))

def test (d h E s : ℝ) := (1-d)*(s-d*(1+E))-d*h-d*(1-2*d)*h*(1+E)

def den (p : Setting) (d h E : ℝ) := (1-2*d)*(1-d)+d*(p.top-p.base*h)*E

def yes (p : Setting) (d h E s x : ℝ) :=
   0 ≤ p.poly d h E s x ∨ (0 ≤ test d h E s ∧
     0 ≤ p.den d h E * p.poly d h E s x +
         p.base*(1-2*d)*test d h E s*test d h E s)

def Good (p : Setting) :=
  0 < p.k ∧ 0 < p.a ∧ 0 < p.b ∧ 2*p.c=p.k*p.r ∧ p.r ≥ 0 ∧
    0 < p.top-0.95*p.high ∧
    ∀ (d h E s x : ℝ), p.dmin ≤ d → d ≤ p.dmax → p.low ≤ h → h ≤ p.high → 0 ≤ s → s ≤ 1 →
      0 ≤ x → x ≤ 1-s →
       ((E=0 ∨ 1 ≤ E) → E ≤ 12 → p.yes d h E s x) ∧ 0 ≤ p.poly d h 12 s x


def berry00 (B : Block 5) : Bool :=
  let b := 165
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 13
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 1000)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 533
  let a51 := a50.times (IntWord.const 0x2710)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 9
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.bump b 1
  let a61 := a59.times (IntWord.const 20)
  let a62 := a61.bump b 15
  let a63 := a60.plus a62
  let a64 := IntWord.const 241
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x77359400)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 20)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0x2540be400)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0x1e8480)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116

lemma berry00_ok : Proves 5 0x186a0 berry00 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+13*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.533+1.8*(u 4-0.5)+12.05*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 165
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 13 1 13 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 1000
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 533 1000 0.533 (by norm_num)
  have p51 := p50.scale 0x2710
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.lift 4
  have p61 := p59.scale 20
  have p62 := p61.lift 2
  have p63 := p60.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 241 20 12.05 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x77359400
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 20
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0x2540be400
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0x1e8480
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry01 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry01_ok : Proves 5 0x186a0 berry01 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry02 (B : Block 5) : Bool :=
  let b := 235
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 19
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x4e20)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x1e8480)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 13
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 1000)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 533
  let a68 := a67.times (IntWord.const 0x2710)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 9
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.bump b 1
  let a78 := a76.times (IntWord.const 20)
  let a79 := a78.bump b 20
  let a80 := a77.plus a79
  let a81 := IntWord.const 241
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x77359400)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 20)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0x2540be400)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0x1e8480)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0x1e8480)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167

lemma berry02_ok : Proves 5 0x186a0 berry02 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.67-0.95*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+13*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.533+1.8*(u 4-0.5)+12.05*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.95*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 235
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 100 0.67 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x4e20
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x1e8480
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 13 1 13 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 1000
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 533 1000 0.533 (by norm_num)
  have p68 := p67.scale 0x2710
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.lift 4
  have p78 := p76.scale 20
  have p79 := p78.lift 2
  have p80 := p77.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 241 20 12.05 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x77359400
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 20
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0x2540be400
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0x1e8480
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0x1e8480
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check0 (B : Block 5) (n : ℕ) :=
  if n=0 then berry00 B else berry01 B && berry02 B

lemma sound0 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check0 B n = true) : yes field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check0 at ok
  split at ok
  · exact Or.inl (berry00_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry01_ok u B h a,berry02_ok u B h b⟩

def tree00 : Tree 5 :=
  (Bits.readTree 16 0x4210800028030d40801b0061a80803380927c2c2108420000a00dbbaa006c00f424b000050013fb380002800c350c20000a0030d42006c010360402560124f8a02b80061a82031a00c35030840001400493c610000500124f10036005573584000140155cd400d80055ece0000a01c5e8500005000c35184000140030d4400d8030a20806f80061a86100005000c35180061a8800e801e84ac20000a00186a3000c351001d003d095007f00157b384000140030d4400d8030a20806300061a8406e00124f96108000280061a8c20000a00186a2006c018510508000280061a8c20000a00186a2006c0185104013000927ca02b80030d42031a0027f6708420000a00186a308000280061a8801b0009fd9c00014010360803240124f9403e80061a8404ac0206c0a00186a3000c351001d00c288280061a8c0030d440074030a2080198004fecc03e00061a84000200493eb000c35180061a8800e8009fd9c000140103608025c0061a84000200493ea01e00103604000100186a5029a0030d4509a90030d4109d50061a810a010061a850beb00c35010c1700c3505)

lemma checked00 : tree00.run check0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree01 : Tree 5 :=
  (.fork 4 0xc350
    (.fork 0 0xc350
      (.fork 3 0x9eb10
        (.fork 4 0x61a8
          (.fork 0 0x61a8
            (.fork 3 0x5b8d8
              (.fork 0 0x30d4
                (.fork 4 0x30d4
                  (.fork 1 0x81b0
                    (.fork 3 0x39fbc (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0))
                    (.leaf 0))
                  (.fork 1 0x81b0
                    (.fork 3 0x39fbc
                      (.fork 2 0x13fb
                        (.fork 4 0x493e
                          (.fork 0 0x186a
                            (.fork 1 0x40d8
                              (.fork 3 0x2932e (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                              (.leaf 0))
                            (.leaf 0))
                          (.fork 1 0x40d8
                            (.fork 3 0x2932e
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 2 0x127b
                                (.fork 4 0x5573
                                  (.fork 0 0x186a (.fork 1 0x206c (.leaf 1) (.leaf 0)) (.leaf 0))
                                  (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                                (.fork 0 0x186a (.fork 4 0x5573 (.leaf 0) (.leaf 1)) (.leaf 0))))
                            (.fork 0 0x186a
                              (.fork 3 0x2932e (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0))
                              (.leaf 0))))
                        (.fork 4 0x493e
                          (.fork 0 0x186a
                            (.fork 1 0x40d8
                              (.fork 3 0x2932e (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                              (.leaf 0))
                            (.leaf 0))
                          (.fork 1 0x40d8
                            (.fork 3 0x2932e
                              (.fork 2 0x157b
                                (.fork 0 0x186a (.leaf 1) (.leaf 1))
                                (.fork 4 0x5573
                                  (.fork 0 0x186a (.fork 1 0x206c (.leaf 1) (.leaf 0)) (.leaf 0))
                                  (.fork 0 0x186a (.leaf 1) (.leaf 1))))
                              (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0)))))
                      (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                    (.fork 3 0x39fbc (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0))))
                (.leaf 0))
              (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
            (.leaf 0))
          (.fork 3 0x5b8d8
            (.fork 4 0x927c
              (.fork 0 0x61a8
                (.fork 1 0x81b0
                  (.fork 3 0x39fbc
                    (.fork 2 0x13fb
                      (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.leaf 1))
                      (.fork 4 0x7a12
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.leaf 1))
                          (.fork 0 0x30d4
                            (.fork 4 0x6ddd
                              (.fork 3 0x2932e (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                              (.leaf 1))
                            (.leaf 0)))
                        (.fork 0 0x30d4 (.leaf 1) (.leaf 1))))
                    (.fork 2 0x13fb
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4
                          (.fork 1 0x40d8
                            (.fork 3 0x4ac4a (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                          (.leaf 0))
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4 (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)) (.leaf 0))))
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0))
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4
                            (.fork 3 0x4ac4a (.leaf 1) (.leaf 0))
                            (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                          (.fork 0 0x30d4 (.leaf 0) (.leaf 0))))))
                  (.fork 3 0x39fbc
                    (.fork 2 0x13fb
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4
                          (.fork 1 0xc288
                            (.fork 4 0x6ddd
                              (.fork 0 0x186a (.leaf 0) (.fork 3 0x2932e (.leaf 1) (.leaf 0)))
                              (.leaf 1))
                            (.fork 3 0x2932e (.fork 2 0x127b (.leaf 1) (.fork 0 0x186a (.leaf 0) (.leaf 0))) (.leaf 0)))
                          (.leaf 0))
                        (.fork 1 0xc288
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0)))))
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4
                          (.fork 3 0x2932e
                            (.fork 0 0x186a (.leaf 0) (.fork 1 0xc288 (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0)))
                            (.leaf 0))
                          (.leaf 0))
                        (.fork 1 0xc288
                          (.fork 0 0x30d4
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0)))
                          (.fork 0 0x30d4
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))))))
                    (.fork 0 0x30d4 (.leaf 0) (.leaf 0))))
                (.leaf 0))
              (.fork 1 0x81b0
                (.fork 0 0x61a8
                  (.fork 4 0xaae6
                    (.fork 3 0x39fbc
                      (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                      (.fork 2 0x13fb
                        (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4 (.leaf 0) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0))))))
                    (.leaf 1))
                  (.fork 3 0x39fbc (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.fork 4 0xaae6 (.leaf 0) (.leaf 1)))))
                (.fork 0 0x61a8
                  (.fork 3 0x39fbc
                    (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                    (.fork 0 0x30d4 (.leaf 0) (.fork 2 0x13fb (.fork 4 0xaae6 (.leaf 0) (.leaf 1)) (.leaf 0))))
                  (.fork 3 0x39fbc (.leaf 1) (.fork 2 0x13fb (.fork 4 0xaae6 (.leaf 0) (.leaf 1)) (.leaf 0))))))
            (.fork 4 0x927c
              (.fork 0 0x61a8 (.fork 0 0x30d4 (.leaf 0) (.leaf 0)) (.leaf 0))
              (.fork 1 0x81b0
                (.fork 0 0x61a8
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.fork 4 0xaae6
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                        (.leaf 1))
                      (.fork 1 0x40d8
                        (.fork 4 0xaae6 (.fork 0 0x30d4 (.leaf 0) (.leaf 0)) (.leaf 1))
                        (.leaf 0)))
                    (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                  (.fork 3 0x7d1f4 (.fork 2 0x13fb (.fork 4 0xaae6 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0)))
                (.fork 0 0x61a8 (.leaf 0) (.leaf 0))))))
        (.fork 0 0x61a8 (.leaf 0) (.leaf 0)))
      (.leaf 0))
    (.fork 3 0x9eb10
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 3 0x5b8d8
            (.fork 0 0x61a8 (.leaf 1) (.leaf 1))
            (.fork 4 0xf424
              (.fork 1 0x81b0
                (.fork 0 0x61a8
                  (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)))
                  (.fork 3 0x7d1f4
                    (.leaf 1)
                    (.fork 2 0x13fb
                      (.fork 4 0xdbba (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 1))
                      (.fork 4 0xdbba (.leaf 0) (.fork 1 0x40d8 (.leaf 1) (.leaf 0))))))
                (.fork 0 0x61a8
                  (.leaf 0)
                  (.fork 3 0x7d1f4 (.fork 2 0x13fb (.fork 4 0xdbba (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))))
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 0 0x61a8
                  (.fork 3 0x7d1f4 (.fork 2 0x13fb (.leaf 1) (.leaf 0)) (.leaf 0))
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1)))
                    (.fork 2 0x13fb (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 0)))))))
          (.fork 3 0x5b8d8
            (.leaf 1)
            (.fork 4 0xf424
              (.fork 0 0x124f8
                (.fork 4 0xdbba
                  (.leaf 0)
                  (.fork 1 0x81b0
                    (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0)))
                    (.fork 3 0x7d1f4 (.fork 2 0x13fb (.leaf 1) (.leaf 0)) (.leaf 0))))
                (.leaf 0))
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 0 0x124f8
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.fork 1 0xc288 (.leaf 1) (.fork 3 0x6c566 (.leaf 1) (.leaf 0)))
                        (.leaf 1)))
                    (.fork 2 0x13fb
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1))
                      (.fork 4 0x10c8e (.leaf 0) (.fork 1 0xc288 (.leaf 1) (.leaf 0)))))
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1)))
                    (.fork 2 0x13fb
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1))
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0xc288
                          (.leaf 1)
                          (.fork 0 0x155cc
                            (.leaf 0)
                            (.fork 3 0x8de82 (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0))))))))))))
        (.fork 4 0x155cc
          (.fork 0 0xc350
            (.fork 3 0x5b8d8
              (.leaf 1)
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0)))))
            (.fork 3 0x5b8d8
              (.fork 0 0x124f8
                (.leaf 1)
                (.fork 4 0x13d62 (.fork 3 0x39fbc (.leaf 1) (.leaf 1)) (.leaf 1)))
              (.fork 4 0x13d62
                (.fork 3 0x7d1f4
                  (.leaf 1)
                  (.fork 1 0x81b0
                    (.leaf 1)
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 1 0xc288
                        (.leaf 1)
                        (.fork 3 0x8de82 (.leaf 1) (.fork 0 0x124f8 (.leaf 0) (.fork 2 0x157b (.leaf 1) (.leaf 0))))))))
                (.leaf 1))))
          (.leaf 1)))
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 1 0x81b0
              (.fork 0 0x61a8
                (.leaf 0)
                (.fork 4 0xf424
                  (.fork 0 0x927c (.leaf 0) (.leaf 0))
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb (.leaf 1) (.fork 1 0x40d8 (.leaf 1) (.leaf 0)))
                    (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)))))
              (.leaf 0))
            (.leaf 0))
          (.fork 4 0xf424
            (.leaf 0)
            (.fork 3 0xe1d48
              (.fork 1 0x81b0
                (.fork 0 0x124f8
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0x40d8 (.leaf 1) (.fork 3 0xaf79e (.leaf 1) (.leaf 0)))))
                    (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)))
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0x40d8 (.leaf 1) (.fork 3 0xaf79e (.leaf 1) (.leaf 0)))))
                    (.fork 4 0x10c8e
                      (.leaf 0)
                      (.fork 2 0x13fb
                        (.fork 1 0x40d8 (.leaf 1) (.fork 3 0xd10ba (.leaf 1) (.leaf 0)))
                        (.fork 0 0x155cc (.leaf 0) (.leaf 0))))))
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.fork 4 0x10c8e
                      (.leaf 0)
                      (.fork 1 0xc288 (.fork 3 0xaf79e (.leaf 1) (.leaf 0)) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0)))
              (.fork 1 0x81b0
                (.fork 0 0x124f8
                  (.leaf 0)
                  (.fork 3 0x103664
                    (.fork 2 0x13fb
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0x40d8 (.fork 3 0xf29d6 (.leaf 1) (.leaf 0)) (.leaf 0)))
                      (.leaf 0))
                    (.leaf 0)))
                (.leaf 0)))))
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 1 0x81b0
              (.fork 4 0x155cc
                (.fork 0 0x61a8
                  (.leaf 0)
                  (.fork 3 0xc042c (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0))))
                (.leaf 1))
              (.leaf 0))
            (.leaf 0))
          (.fork 3 0xe1d48
            (.fork 4 0x155cc
              (.fork 1 0x81b0
                (.fork 4 0x13d62
                  (.fork 3 0xc042c
                    (.leaf 1)
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 1 0x40d8
                        (.leaf 1)
                        (.fork 0 0x124f8
                          (.leaf 0)
                          (.fork 0 0x155cc
                            (.leaf 0)
                            (.fork 3 0xd10ba (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0)))))))
                  (.leaf 1))
                (.fork 0 0x124f8
                  (.fork 3 0xc042c (.fork 2 0x13fb (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb
                      (.fork 4 0x13d62
                        (.fork 1 0xc288
                          (.leaf 1)
                          (.fork 3 0xaf79e (.leaf 1) (.fork 2 0x127b (.leaf 1) (.leaf 0))))
                        (.leaf 1))
                      (.fork 1 0xc288 (.fork 3 0xaf79e (.leaf 1) (.leaf 0)) (.leaf 0)))
                    (.fork 2 0x13fb (.fork 1 0xc288 (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)))))
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 4 0x16e36
                  (.fork 0 0x124f8
                    (.fork 3 0xc042c (.fork 2 0x13fb (.leaf 1) (.leaf 0)) (.leaf 0))
                    (.fork 3 0xc042c
                      (.fork 2 0x13fb (.leaf 1) (.fork 1 0xc288 (.leaf 1) (.leaf 0)))
                      (.fork 2 0x13fb (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 0))))
                  (.leaf 0))))
            (.fork 1 0x81b0
              (.fork 4 0x155cc
                (.fork 0 0x124f8
                  (.fork 3 0x103664 (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                  (.fork 3 0x103664
                    (.fork 2 0x13fb
                      (.fork 4 0x13d62 (.fork 1 0x40d8 (.leaf 1) (.fork 2 0x127b (.leaf 1) (.leaf 0))) (.leaf 1))
                      (.fork 4 0x13d62 (.leaf 0) (.fork 1 0x40d8 (.leaf 1) (.leaf 0))))
                    (.fork 2 0x13fb (.fork 1 0x40d8 (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))))
                (.fork 2 0x13fb
                  (.fork 3 0x103664 (.leaf 1) (.fork 1 0x40d8 (.leaf 1) (.leaf 0)))
                  (.leaf 0)))
              (.leaf 0)))))))

lemma checked01 : tree01.run check0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree02 : Tree 5 :=
  (Bits.readTree 3 0x4055731400020249f0a000100c3505)

lemma checked02 : tree02.run (fun B _ => berry00 B) ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good0 : Good field0 := by
  refine ⟨by norm_num [field0],by norm_num [field0],by norm_num [field0],by norm_num [field0],
    by norm_num [field0],by norm_num [field0],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field0] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      simpa using Tree.good (P:=fun u => yes field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound0 _ ok checked00
    have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    simpa using Tree.good (P:=fun u => yes field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound0 _ ok checked01
  have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  simpa using Tree.good (P:=fun u => 0 ≤ poly field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry00 B) (fun u B _ h => berry00_ok u B h) _ ok checked02


def berry10 (B : Block 5) : Bool :=
  let b := 166
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 9
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 1000)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 477
  let a51 := a50.times (IntWord.const 0x2710)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 321
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.times (IntWord.const 2)
  let a63 := a62.bump b 15
  let a64 := a61.plus a63
  let a65 := IntWord.const 363
  let a66 := a58.times a58
  let a67 := a66.times a58
  let a68 := a65.times a67
  let a69 := a64.times (IntWord.const 0x1dcd6500)
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a68.bump b 15
  let a73 := a71.plus a72
  let a74 := a37.times a73
  let a75 := a49.times (IntWord.const 25)
  let a76 := a75.bump b 1
  let a77 := a74.bump b 150
  let a78 := a77.bump b 75
  let a79 := a78.bump b 15
  let a80 := a79.bump b 5
  let a81 := a76.minus a80
  let a82 := a5.times a81
  let a83 := IntWord.const 17
  let a84 := a83.times a4
  let a85 := a84.times a1
  let a86 := a85.times a1
  let a87 := a14.times a14
  let a88 := a14.times (IntWord.const 0x186a0)
  let a89 := a88.bump b 5
  let a90 := a87.minus a89
  let a91 := a86.times a90
  let a92 := a82.bump b 5
  let a93 := a91.times (IntWord.const 0x2e90edd00)
  let a94 := a93.bump b 150
  let a95 := a94.bump b 150
  let a96 := a95.bump b 75
  let a97 := a96.bump b 15
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a92.plus a101
  let a103 := a1.times a14
  let a104 := a4.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a105.minus a103
  let a107 := a106.times a106
  let a108 := a37.times a107
  let a109 := a108.times (IntWord.const 0x2625a0)
  let a110 := a109.bump b 150
  let a111 := a110.bump b 75
  let a112 := a111.bump b 15
  let a113 := a112.bump b 15
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a102.minus a116
  IntWord.pass b 450 a117

lemma berry10_ok : Proves 5 0x186a0 berry10 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.477+1.284*(u 4-0.5)+14.52*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 166
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 9 1 9 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 1000
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 477 1000 0.477 (by norm_num)
  have p51 := p50.scale 0x2710
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 321 250 1.284 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.scale 2
  have p63 := p62.lift 2
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 363 25 14.52 (by norm_num)
  have p66 := p58.mul p58
  have p67 := p66.mul p58
  have p68 := p65.mul p67
  have p69 := p64.scale 0x1dcd6500
  have p70 := p69.lift 4
  have p71 := p70.lift 4
  have p72 := p68.lift 2
  have p73 := p71.add p72 (by decide +kernel)
  have p74 := p37.mul p73
  have p75 := p49.scale 25
  have p76 := p75.lift 4
  have p77 := p74.lift 0
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.lift 3
  have p81 := p76.sub p80 (by decide +kernel)
  have p82 := p5.mul p81
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p84 := p83.mul p4
  have p85 := p84.mul p1
  have p86 := p85.mul p1
  have p87 := p14.mul p14
  have p88 := p14.scale 0x186a0
  have p89 := p88.lift 3
  have p90 := p87.sub p89 (by decide +kernel)
  have p91 := p86.mul p90
  have p92 := p82.lift 3
  have p93 := p91.scale 0x2e90edd00
  have p94 := p93.lift 0
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p100.lift 4
  have p102 := p92.add p101 (by decide +kernel)
  have p103 := p1.mul p14
  have p104 := p4.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p106.mul p106
  have p108 := p37.mul p107
  have p109 := p108.scale 0x2625a0
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p102.sub p116 (by decide +kernel)
  refine p117.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry11 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry11_ok : Proves 5 0x186a0 berry11 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry12 (B : Block 5) : Bool :=
  let b := 235
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 19
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x3e80)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x1e8480)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 9
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 1000)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 477
  let a68 := a67.times (IntWord.const 0x2710)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 321
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.times (IntWord.const 2)
  let a80 := a79.bump b 20
  let a81 := a78.plus a80
  let a82 := IntWord.const 363
  let a83 := a75.times a75
  let a84 := a83.times a75
  let a85 := a82.times a84
  let a86 := a81.times (IntWord.const 0x1dcd6500)
  let a87 := a86.bump b 1
  let a88 := a87.bump b 1
  let a89 := a85.bump b 20
  let a90 := a88.plus a89
  let a91 := a54.times a90
  let a92 := a66.times (IntWord.const 25)
  let a93 := a92.bump b 1
  let a94 := a91.bump b 420
  let a95 := a94.bump b 140
  let a96 := a95.bump b 20
  let a97 := a96.bump b 5
  let a98 := a93.minus a97
  let a99 := a24.times a98
  let a100 := IntWord.const 17
  let a101 := a100.times a7
  let a102 := a101.times a2
  let a103 := a102.times a2
  let a104 := a17.times a17
  let a105 := a17.times (IntWord.const 0x186a0)
  let a106 := a105.bump b 5
  let a107 := a104.minus a106
  let a108 := a103.times a107
  let a109 := a99.bump b 5
  let a110 := a108.times (IntWord.const 0x2e90edd00)
  let a111 := a110.bump b 420
  let a112 := a111.bump b 420
  let a113 := a112.bump b 140
  let a114 := a113.bump b 20
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.bump b 1
  let a119 := a109.plus a118
  let a120 := a2.times a17
  let a121 := a7.times (IntWord.const 0x186a0)
  let a122 := a121.bump b 5
  let a123 := a122.minus a120
  let a124 := a123.times a123
  let a125 := a54.times a124
  let a126 := a125.times (IntWord.const 0x2625a0)
  let a127 := a126.bump b 420
  let a128 := a127.bump b 140
  let a129 := a128.bump b 20
  let a130 := a129.bump b 20
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a132.bump b 1
  let a134 := a119.minus a133
  let a135 := a23.times a134
  let a136 := a10.times a6
  let a137 := a4.bump b 5
  let a138 := a137.plus a17
  let a139 := a2.times a138
  let a140 := a27.times (IntWord.const 0x186a0)
  let a141 := a140.bump b 20
  let a142 := a141.bump b 5
  let a143 := a139.bump b 1
  let a144 := a142.minus a143
  let a145 := a7.times a144
  let a146 := a2.times a11
  let a147 := a145.bump b 140
  let a148 := a146.times (IntWord.const 0x186a0)
  let a149 := a148.bump b 20
  let a150 := a149.bump b 5
  let a151 := a150.bump b 1
  let a152 := a147.minus a151
  let a153 := a2.times a6
  let a154 := a153.times a11
  let a155 := a154.times a138
  let a156 := a152.times (IntWord.const 0x186a0)
  let a157 := a155.bump b 1
  let a158 := a156.minus a157
  let a159 := a136.times a158
  let a160 := a159.times a158
  let a161 := a160.times (IntWord.const 0x2625a0)
  let a162 := a161.bump b 420
  let a163 := a162.bump b 420
  let a164 := a163.bump b 20
  let a165 := a164.bump b 5
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a135.plus a167
  IntWord.pass b 0x4ec a168

lemma berry12_ok : Proves 5 0x186a0 berry12 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.536-0.95*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.477+1.284*(u 4-0.5)+14.52*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.95*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 235
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 125 0.536 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x3e80
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x1e8480
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 9 1 9 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 1000
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 477 1000 0.477 (by norm_num)
  have p68 := p67.scale 0x2710
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 321 250 1.284 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.scale 2
  have p80 := p79.lift 2
  have p81 := p78.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 363 25 14.52 (by norm_num)
  have p83 := p75.mul p75
  have p84 := p83.mul p75
  have p85 := p82.mul p84
  have p86 := p81.scale 0x1dcd6500
  have p87 := p86.lift 4
  have p88 := p87.lift 4
  have p89 := p85.lift 2
  have p90 := p88.add p89 (by decide +kernel)
  have p91 := p54.mul p90
  have p92 := p66.scale 25
  have p93 := p92.lift 4
  have p94 := p91.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p93.sub p97 (by decide +kernel)
  have p99 := p24.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p101 := p100.mul p7
  have p102 := p101.mul p2
  have p103 := p102.mul p2
  have p104 := p17.mul p17
  have p105 := p17.scale 0x186a0
  have p106 := p105.lift 3
  have p107 := p104.sub p106 (by decide +kernel)
  have p108 := p103.mul p107
  have p109 := p99.lift 3
  have p110 := p108.scale 0x2e90edd00
  have p111 := p110.lift 0
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 2
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p117.lift 4
  have p119 := p109.add p118 (by decide +kernel)
  have p120 := p2.mul p17
  have p121 := p7.scale 0x186a0
  have p122 := p121.lift 3
  have p123 := p122.sub p120 (by decide +kernel)
  have p124 := p123.mul p123
  have p125 := p54.mul p124
  have p126 := p125.scale 0x2625a0
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.lift 2
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p132.lift 4
  have p134 := p119.sub p133 (by decide +kernel)
  have p135 := p23.mul p134
  have p136 := p10.mul p6
  have p137 := p4.lift 3
  have p138 := p137.add p17 (by decide +kernel)
  have p139 := p2.mul p138
  have p140 := p27.scale 0x186a0
  have p141 := p140.lift 2
  have p142 := p141.lift 3
  have p143 := p139.lift 4
  have p144 := p142.sub p143 (by decide +kernel)
  have p145 := p7.mul p144
  have p146 := p2.mul p11
  have p147 := p145.lift 1
  have p148 := p146.scale 0x186a0
  have p149 := p148.lift 2
  have p150 := p149.lift 3
  have p151 := p150.lift 4
  have p152 := p147.sub p151 (by decide +kernel)
  have p153 := p2.mul p6
  have p154 := p153.mul p11
  have p155 := p154.mul p138
  have p156 := p152.scale 0x186a0
  have p157 := p155.lift 4
  have p158 := p156.sub p157 (by decide +kernel)
  have p159 := p136.mul p158
  have p160 := p159.mul p158
  have p161 := p160.scale 0x2625a0
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 2
  have p165 := p164.lift 3
  have p166 := p165.lift 4
  have p167 := p166.lift 4
  have p168 := p135.add p167 (by decide +kernel)
  refine p168.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check1 (B : Block 5) (n : ℕ) :=
  if n=0 then berry10 B else berry11 B && berry12 B

lemma sound1 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check1 B n = true) : yes field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check1 at ok
  split at ok
  · exact Or.inl (berry10_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry11_ok u B h a,berry12_ok u B h b⟩

def tree10 : Tree 5 :=
  (Bits.readTree 16 0x4210800028030d40801b0061a80803380927c2c2108000280186a0c20000a0061a830840001400927c60000a00753050000500186a100980030d4100c9007a125842108000280124f8c0001400ea60a0000a0030d42013000dbbaa019200f424a01f40061a8202560027f6605040124f8a05c800c3502062a0186a0308420000a003d083080002800f420801b002ab9ac00014019a28a0000a00afc850000500157b3012b00249f180002801d4c14000140061a86108000280061a8c20000a007a12a006c007530401300030d42019200927cb08000280124f8c0001400ea60a0000a0030d43084000140030d460000a007530400ce0030d42013000927ca02b80027f6608760061a83000c35180061a8800e8009fd9c0001400ea608025c0061a84000200493ea01e00061a82000100186a501490030d4505e10061a81060d00c350106390061a8509ab00c3505)

lemma checked10 : tree10.run check1 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

end Setting
end
end Cutset.Sage
end Packet617
end Bounty
