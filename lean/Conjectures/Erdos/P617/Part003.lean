import Mathlib
import Conjectures.Erdos.P617.Part002
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
variable {L W : Finset V} {u h : ℕ}
lemma short5_again (C : Palette G r) (hr : 15 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r-1) (r+6) 0 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · have z := c.pair_bound (three_short_limit C (by omega) (k.mono sy))
    by_cases f : Few G Y r 3
    · have p := five_low_strong C hr (k.mono sy) f n c low
      omega
    unfold Few at f
    push Not at f
    obtain ⟨A,ha,rA,bad⟩ := f
    have i : IndepCap G (Y \ A) 4 := by
      intro I hi ind
      by_contra! big
      have sub : I ⊆ Y := hi.trans sdiff_subset
      have le := c _ sub ind
      have cov := c.le_of_cover sub ind (by omega : I.card = 5)
        (B := A) (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
      rw [symm_cnt] at cov
      have u := two_gaps_upper C ha rA bad hi
      omega
    have m := card_sdiff_add_card_eq_card ha
    have t := two_cost (k.mono sy) (by omega) z ha rA
      (fun v hv => by have := low _ (ha hv); omega)
    have w : (r-1)*A.card + A.card = r*A.card := by
      rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    have p := congrArg (fun x => r*x) m
    rw [mul_add] at p
    have r1 := short4_again C (by omega) k _ (sdiff_subset.trans sy) (by omega) i
    omega
  obtain ⟨x,hx,mn⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  have h : deg G Y x < r := by
    by_contra! u
    exact low (fun _ hv => u.trans (mn _ hv))
  have u (v : V) (hv : v ∈ Y) : r-2 ≤ deg G Y v := by
    have b := C.limit_four (by omega) X _ (sdiff_subset.trans sy) (c.delete_block hv)
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have a0 := block_subset G hx
  have m0 := card_sdiff_add_card_eq_card a0
  have z0 := block_card G Y x
  have p0 := congrArg (fun x => r*x) m0
  rw [mul_add] at p0
  by_cases d : deg G Y x = r-2
  · have w := four_exact_gain C (by omega) k _ (sdiff_subset.trans sy)
      (by omega) (c.delete_block hx)
    have f := complete_floor G (deg G Y x) a0 z0 (fun v hv => mn v (a0 hv))
    rw [← z0] at f
    have e := congrArg (fun z => z*(block G Y x).card) (show deg G Y x+2 = r by omega)
    linarith only [w,f,e,p0,show (block G Y x).card+1=r by omega,hr]
  have eq : (block G Y x).card = r := by have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (three_short_limit C (by omega) (k.mono sy)))
    a eq (fun v hv => by have := mn _ (a hv); omega)
  have r1 := short4_again C (by omega) k _ sub (by omega) (c.delete_block hx)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega



lemma exact6_again (C : Palette G r) (hr : 15 ≤ r) (k : CliqueCap G X (r-1))
    (j : Limit G X 5 (5*r)) : At G r X 6 (6*r) (5*r) 6 :=
  at_exact C (by omega) j (C.limit_four (by omega) X) k
    (sharp5 C (by omega) k) (short5_again C hr k)
    (by omega) (by omega) (by omega)

lemma no_seven_15 (M : Core G 15 X 7) : False := by
  have n := M.n
  have pay := M.pay
  have lo (x : V) (hx : x ∈ X) : 16 ≤ deg G X x := by
    by_contra! h
    have l := M.mindeg hx
    have m := card_sdiff_add_card_eq_card (block_subset G hx)
    have sz : (block G X x).card = 16 := by rw [block_card]; omega
    have tail : (X \ block G X x).card = 6*15 := by omega
    have f := four_cost M.pal (by decide) M.cl
      (M.cap.pair_bound (M.strict (b:=5) (by omega)))
      (block_subset G hx) sz (fun _ hv => M.mindeg (block_subset G hx hv))
    have t := exact6_again M.pal (by decide) M.cl (M.strict (by decide)) _
      sdiff_subset tail (M.cap.delete_block hx)
    omega
  have f := few_near_regular M rfl lo (by omega)
  obtain ⟨I,sz,B,u⟩ := cheap_base M 16 lo (by omega)
  have b := price_bound M.pal (by decide) M.cl f B (fun _ => 0) (by simp) u
  simp [n,sz] at b

lemma Core.six_15 {a : ℕ} (M : Core G 15 X a) : a=6 := by
  have lo := M.lo
  have pay := M.pay
  have n := M.n
  by_cases u : a=5
  · subst a; exact (no_five_core M (by decide)).elim
  by_cases v : a=7
  · subst a; exact (no_seven_15 M).elim
  by_contra h
  have min : ∃ x ∈ X, deg G X x = 15 := by
    by_contra! high
    have w : X.card*16 ≤ mass G X := cnt_sum G X X 16 (fun x hx => by
      have := high x hx; have := M.mindeg hx; omega)
    omega
  have := M.not_first (by decide) (by omega) min
  omega

/-- A small set supporting *all* the missing pairs must contain at
least twice as many vertices as the surplus above the clique bound. -/
lemma concentrated (C : Palette G r) (k : CliqueCap G Y (r-1))
    (sub : B ⊆ Y) (support : ∀ x ∈ Y, ∀ y ∈ Y, Gᶜ.Adj x y → x ∈ B)
    (little : 2*Y.card+2 < 3*r) : 2*Y.card ≤ 2*(r-1)+B.card := by
  by_contra! bad
  have l : r ≤ Y.card := by omega
  obtain ⟨x,hx,y,hy,ne,no⟩ := has_gap k Subset.rfl (by omega)
  have pos : 2 ≤ B.card := by
    have h : ({x,y}:Finset V) ⊆ B := insert_subset_iff.mpr
      ⟨support x hx y hy ⟨ne,no⟩,singleton_subset_iff.mpr
        (support y hy x hx ⟨ne.symm,fun u => no u.symm⟩)⟩
    simpa [ne] using card_le_card h
  have eq : mass Gᶜ Y = mass Gᶜ B := by
    have z : cnt Gᶜ (Y \ B) Y = 0 := by
      rw [cnt_eq]
      apply sum_eq_zero
      intro v hv
      apply sum_eq_zero
      intro u hu
      exact ite_eq_right (fun e => (mem_sdiff.mp hv).2 (support v (mem_sdiff.mp hv).1 u hu e))
    have q := cnt_sdiff (G:=Gᶜ) sub Y
    have t := cnt_sdiff (G:=Gᶜ) sub B
    have z' := cnt_right (G:=Gᶜ) sub (Y \ B)
    rw [symm_cnt Gᶜ Y B] at t
    unfold mass
    omega
  have p := C.small_mass Y
  rw [eq] at p
  have rel : B.card ≤ 2*(Y.card-r)+1 := by omega
  have lt : 2*(Y.card-r)+1 < r-1 := by omega
  have m := mass_upper Gᶜ B
  have prod := Nat.mul_lt_mul_of_pos_left lt (show 0 < 2*(Y.card-r) by omega)
  have n : r+(Y.card-r) = Y.card := by omega
  nlinarith only [p,m,rel,prod,pos,Nat.mul_le_mul rel (show B.card-1 ≤ 2*(Y.card-r) by omega),
    congrArg (fun v => (r-1)*v) n,congrArg (fun u => u*B.card)
      (show B.card-1+1=B.card by omega)]

lemma reflected_size (C : Palette G r) (k : CliqueCap G Y (r-1))
    (w : V → ℕ) (q p : ℕ)
    (bound : ∀ x ∈ Y, ∀ y ∈ Y, Gᶜ.Adj x y → p+q+1 ≤ w x + w y)
    (le : p ≤ q) (little : 2*Y.card+2 < 3*r) :
    2*Y.card ≤ 2*(r-1)+(Y.filter fun x => p < w x).card+(Y.filter fun x => q < w x).card := by
  let P := Y.filter fun x => p < w x
  let Q := Y.filter fun x => q < w x
  have sub : Q ⊆ Y := filter_subset ..
  have inc : Q ⊆ P := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,le.trans_lt b⟩
  have size := card_sdiff_add_card_eq_card sub
  have num := card_sdiff_add_card_eq_card inc
  have c := concentrated C (k.mono sdiff_subset)
    (sdiff_subset_sdiff_left Q (show P ⊆ Y from filter_subset ..)) (by
      intro x hx y hy e
      obtain ⟨sx,ox⟩ := mem_sdiff.mp hx
      obtain ⟨sy,oy⟩ := mem_sdiff.mp hy
      have f : w y ≤ q := le_of_not_gt fun lt => oy (mem_filter.mpr ⟨sy,lt⟩)
      have b := bound _ sx _ sy e
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sx,by omega⟩,ox⟩) (by omega)
  change 2*Y.card ≤ 2*(r-1)+P.card+Q.card
  omega

/-- Fractional vertex cover of the graph of missing pairs. The palette
gives the full integral clique deficit as a lower bound for small sets. -/
lemma palette_cover (C : Palette G r) (k : CliqueCap G Y (r-1))
    (w : V → ℕ) (d : ℕ)
    (bound : ∀ x ∈ Y, ∀ y ∈ Y, Gᶜ.Adj x y → d ≤ w x + w y)
    (little : 2*Y.card+2 < 3*r) :
    Y.card*d ≤ (r-1)*d+∑ x ∈ Y, w x := by
  let f (p : ℕ) := (Y.filter fun x => p < w x).card
  have h (p : ℕ) (hp : p ∈ range d) :
      2*Y.card ≤ 2*(r-1) + f p + f (d-1-p) := by
    have u := mem_range.mp hp
    rcases le_total p (d-1-p) with e|e
    · exact reflected_size C k w _ _ (fun x hx y hy a => by
        have := bound x hx y hy a; omega) e little
    rw [add_right_comm]
    exact reflected_size C k w _ _ (fun x hx y hy a => by
      have := bound x hx y hy a; omega) e little
  have z := sum_le_sum h
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,
    card_range,smul_eq_mul,sum_range_reflect f] at z
  have b : (∑ p ∈ range d, f p) ≤ ∑ x ∈ Y, w x := by
    have e : ∀ p, f p = ∑ v ∈ Y, if p < w v then 1 else 0 := fun _ => by
      simp only [f,sum_boole,Nat.cast_id]
    simp_rw [e]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    rw [sum_boole,Nat.cast_id]
    exact (card_le_card (show (range d).filter (fun p => p < w x) ⊆ range (w x)
      from fun _ hv => mem_range.mpr (mem_filter.mp hv).2)).trans (card_range _).le
  linarith only [b,z]

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

open Davis617
variable {u v w p q h : ℕ} {J L W : Finset V}

structure Economy (G : SimpleGraph V) (X I : Finset V) (d u : ℕ) : Prop
    extends Base G X I where
  low : ∀ x ∈ X, d ≤ deg G X x
  cheap : ∀ i ∈ I, sur G X d i ≤ u
  best : ∀ i ∈ I, ∀ x ∈ row G X I i, sur G X d i ≤ sur G X d x

/-- Minimize total excess among independent bases in a degree window.
Replacing one vertex by any of its private neighbours is allowed. -/
lemma economic (low : ∀ x ∈ X, d ≤ deg G X x) (c : IndepCap G X s)
    (ok : ∃ I ⊆ X, G.IsIndepSet (I:Set V) ∧ I.card = s ∧ ∀ i ∈ I, sur G X d i ≤ u) :
    ∃ I : Finset V, I.card = s ∧ Economy G X I d u := by
  let z := sur G X d
  let S := X.powerset.filter fun (I : Finset V) => G.IsIndepSet (I:Set V) ∧ I.card = s ∧ ∀ i ∈ I, z i ≤ u
  have ne : S.Nonempty := by
    obtain ⟨I,hI,e⟩ := ok
    exact ⟨I,mem_filter.mpr ⟨mem_powerset.mpr hI,e⟩⟩
  obtain ⟨I,hi,best⟩ := S.exists_min_image (fun I => ∑ i ∈ I, z i) ne
  obtain ⟨sub,ind,n,t⟩ := mem_filter.mp hi
  have sb := mem_powerset.mp sub
  refine ⟨I,n,⟨⟨sb,ind,by rwa [n]⟩,low,t,?_⟩⟩
  intro i hi x hx
  change z i ≤ z x
  by_contra! cheaper
  obtain ⟨hX,sup⟩ := mem_filter.mp hx
  have out : x ∉ I := by
    intro h
    have eq := (support_pivot ind h).symm.trans sup
    obtain rfl := singleton_inj.mp eq
    exact lt_irrefl _ cheaper
  have m : x ∉ I.erase i := fun h => out (mem_of_mem_erase h)
  have h : insert x (I.erase i) ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
      ⟨hX,(erase_subset ..).trans sb⟩),indep_insert
        (fun _ hy _ hw => ind (mem_of_mem_erase hy) (mem_of_mem_erase hw)) ?_,?_,?_⟩
    · intro y hy e
      have f : y ∈ Davis617.support G I x :=
        mem_filter.mpr ⟨mem_of_mem_erase hy,.inr e.symm⟩
      rw [sup] at f
      exact (mem_erase.mp hy).1 (mem_singleton.mp f)
    · rw [card_insert_of_notMem m,card_erase_add_one hi,n]
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact cheaper.le.trans (t _ hi)
      exact t _ (mem_of_mem_erase hy)
  have b := best _ h
  simp only [sum_insert m] at b
  have e := sum_erase_add I z hi
  omega

lemma econ_exists (low : ∀ x ∈ X, d ≤ deg G X x) (c : IndepCap G X (s+1))
    (avail : ¬IndepCap G (X.filter fun x => deg G X x ≤ d+u) s) :
    ∃ I : Finset V, I.card = s+1 ∧ Economy G X I d u := by
  apply economic low c
  unfold IndepCap at avail
  push Not at avail
  obtain ⟨I,h,ind,z⟩ := avail
  have sub := h.trans (filter_subset ..)
  have b := c _ sub ind
  exact ⟨I,sub,ind,by omega,fun i hi => by
    have := (mem_filter.mp (h hi)).2
    unfold sur; omega⟩

/-- Three lists of equal size without an independent transversal
must have at least the square of the list size in cross edges. -/
lemma triangle_bill (G : SimpleGraph V) (na : A.card=t) (nb : B.card=t) (nc : J.card=t)
    (cover : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ J, G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) :
    t^2 ≤ cnt G A B+cnt G A J+cnt G B J := by
  by_cases pos : t = 0
  · simp [pos]
  have localBound (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
      t ≤ (if G.Adj x y then t else 0) + deg G J x + deg G J y := by
    by_cases adj : G.Adj x y
    · simp only [adj,↓reduceIte]; omega
    have sj : J ⊆ nbrs G J x ∪ nbrs G J y := by
      intro z hz
      rcases (cover x hx y hy z hz).resolve_left adj with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
    have h : J.card ≤ deg G J x + deg G J y := (card_le_card sj).trans (card_union_le ..)
    omega
  have w := sum_le_sum (s:=A) (fun x hx => sum_le_sum (localBound x hx))
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,na,nb,
    ← mul_sum,← sum_mul] at w
  change t*(t*t) ≤ cnt G A B * t + t*cnt G A J + t*cnt G B J at w
  apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero pos)
  linarith only [w]

lemma row_pair_budget (C : Palette G r) (dis : Disjoint A B) (ca : G.IsClique (A:Set V))
    (cb : G.IsClique (B:Set V)) (p : A.card+a = r-1) (q : B.card+b = r-1) :
    cnt G A B ≤ r-1+a*b := by
  have bill := C.small_mass (A ∪ B)
  rw [card_union_of_disjoint dis] at bill
  have m := mass_compl G (A ∪ B)
  rw [mass_union G dis,card_union_of_disjoint dis,symm_cnt] at m
  have e : r-1+1=r := by have := C.hr; omega
  linarith only [bill,m,clique_mass ca,clique_mass cb,
    congrArg (fun z => z*(r-1)) e,congrArg (fun z => z*(r-1)) p,
    congrArg (fun z => z*B.card) p,congrArg (fun z => z*a) q]

lemma two_obstruct (cap : IndepCap G Y 2) (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  by_contra! no
  have p := cap {x,y,z} (by simp only [insert_subset_iff,singleton_subset_iff,hx,hy,hz,and_self])
    (indep_insert (indep_insert (by simp) (by simpa using no.2.2))
      (by simpa using And.intro no.1 no.2.1))
  simp [xy,xz,yz] at p

def rowMiss (G : SimpleGraph V) (X I : Finset V) (x i : V) :=
  deg Gᶜ (row G X I i) x

lemma Base.triple (C : Palette G r) (k : CliqueCap G X (r-1))
    (B : Base G X I) (hx : x ∈ X) (n : (Davis617.support G I x).card = 3)
    (sm : ∀ i ∈ Davis617.support G I x, t ≤ rowMiss G X I x i) :
    3*t^2 ≤ 9*(r-1)+(∑ i ∈ I, deficit G X I r i)^2 := by
  let S := Davis617.support G I x
  let R := restrictRows G X I S
  let Y := R \ block G R x
  have sub : S ⊆ I := filter_subset ..
  have h : IndepCap G R 3 := by rw [← n]; exact B.induced sub
  have cap : IndepCap G Y 2 := h.delete_block (mem_filter.mpr ⟨hx,Subset.rfl⟩)
  have lists (i : V) (hi : i ∈ S) :
      ∃ A ⊆ row G X I i, A.card=t ∧ A ⊆ Y := by
    have p : t ≤ (nbrs Gᶜ (row G X I i) x).card := sm _ hi
    obtain ⟨A,sa,sz⟩ := exists_subset_card_eq p
    refine ⟨A,sa.trans (nbrs_sub ..),sz,?_⟩
    intro v hv
    have hv' := sa hv
    obtain ⟨e,s⟩ := mem_filter.mp (show v ∈ row G X I i from nbrs_sub _ _ _ hv')
    obtain ⟨ne,o⟩ := nbrs_adj hv'
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨e,s.subset.trans (singleton_subset_iff.mpr hi)⟩,?_⟩
    intro b
    exact (mem_insert.mp b).elim ne.symm (fun u => o (mem_filter.mp u).2)
  obtain ⟨u,v,w,uv,uw,vw,eq⟩ := card_eq_three.mp n
  have lu : u ∈ S := by unfold S; rw [eq]; simp
  have lv : v ∈ S := by unfold S; rw [eq]; simp
  have lw : w ∈ S := by unfold S; rw [eq]; simp
  obtain ⟨A,sa,na,ya⟩ := lists u lu
  obtain ⟨D,sd,nd,yd⟩ := lists v lv
  obtain ⟨E,se,ne,ye⟩ := lists w lw
  have z := triangle_bill G na nd ne (fun _ ha _ hd _ he =>
    two_obstruct cap (ya ha) (yd hd) (ye he)
      (fun r => Finset.disjoint_left.mp (row_disjoint _ _ _ uv) (sa ha) (r.symm ▸ sd hd))
      (fun r => Finset.disjoint_left.mp (row_disjoint _ _ _ uw) (sa ha) (r.symm ▸ se he))
      (fun r => Finset.disjoint_left.mp (row_disjoint _ _ _ vw) (sd hd) (r.symm ▸ se he)))
  let b := deficit G X I r
  have cost (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) (n : i ≠ j) :
      cnt G (row G X I i) (row G X I j) ≤ r-1+b i*b j :=
    row_pair_budget C (row_disjoint _ _ _ n) (B.row_cl (sub hi)) (B.row_cl (sub hj))
      (deficit_eq k B (sub hi)) (deficit_eq k B (sub hj))
  have a := (cnt_mono G sa sd).trans (cost _ lu _ lv uv)
  have d := (cnt_mono G sa se).trans (cost _ lu _ lw uw)
  have e := (cnt_mono G sd se).trans (cost _ lv _ lw vw)
  have l := sum_le_sum_of_subset (f:=b) sub
  unfold S at l
  rw [eq,sum_insert (by simp [uv,uw]),sum_pair vw] at l
  change 3*t^2 ≤ 9*(r-1)+(∑ i ∈ I, b i)^2
  nlinarith only [Nat.mul_self_le_mul_self l,z,a,d,e,
    sq_nonneg ((b u:ℤ)-b v),sq_nonneg ((b u:ℤ)-b w),sq_nonneg ((b v:ℤ)-b w)]

def posPart (b : ℕ) : ℕ := if b = 0 then 0 else 1
def twoLimit (b B p : ℕ) :=
  if B ≤ b then 1 else 1 + Nat.sqrt (1 + b*(B-b-(p-2)))
def threeLimit (r B : ℕ) := Nat.sqrt ((9*(r-1)+B^2)/3)

lemma pos_part_le (b : ℕ) : posPart b ≤ b := by unfold posPart; split <;> omega

lemma two_limit_one (b B p : ℕ) : 1 ≤ twoLimit b B p := by
  unfold twoLimit; split <;> omega

lemma pair_limit {a b f g B p : ℕ} (bill : f*g ≤ a*b+f+g)
    (sm : f ≤ g) (size : a+b ≤ B) (ex : a+b+p ≤ B+2)
    (big : a = 0 ∨ b = 0 → 3 ≤ g) :
    f ≤ twoLimit a B p ∧ (a = 0 ∨ b = 0 → f ≤ 1) := by
  have flat (zero : a=0 ∨ b=0) : f ≤ 1 := by
    by_contra! l
    have z : a*b=0 := by rcases zero with h|h <;> simp [h]
    have d : 3 ≤ g := big zero
    nlinarith only [z,bill,l,d]
  refine ⟨?_,flat⟩
  unfold twoLimit
  split
  · exact flat (.inr (by omega))
  by_cases l : f ≤ 1
  · omega
  have e : b ≤ B-a-(p-2) := by omega
  have w : (f-1)*(f-1) ≤ 1+a*(B-a-(p-2)) := by
    nlinarith only [bill,Nat.mul_le_mul_left a e,Nat.mul_le_mul_left (f-1) sm,
      congrArg (fun t => t*g) (show f-1+1=f by omega),
      congrArg (fun t => t*(f-1)) (show f-1+1=f by omega),show f-1+1=f by omega]
  have := Nat.le_sqrt.mpr w
  omega

lemma few_hit (f : Few G X r 3) (sa : A ⊆ X) (cl : G.IsClique (A:Set V))
    (n : A.card+1 = r) (hx : x ∈ X) (out : x ∉ A) :
    3 ≤ deg Gᶜ A x := by
  have h := f (insert x A) (insert_subset_iff.mpr ⟨hx,sa⟩) (by
    rwa [card_insert_of_notMem out])
  have m : mass Gᶜ A = 0 := indep_mass (by simpa)
  rw [mass_insert Gᶜ out,m] at h
  omega

def zeroHits (b : V → ℕ) (J : Finset V) := ∑ i ∈ J, if b i = 0 then 1 else 0

lemma double_limit (C : Palette G r) (k : CliqueCap G X (r-1)) (f : Few G X r 3)
    (B : Base G X I) (hx : x ∈ X) (n : (Davis617.support G I x).card=2)
    (hi : i ∈ Davis617.support G I x)
    (minim : ∀ j ∈ Davis617.support G I x, rowMiss G X I x i ≤ rowMiss G X I x j)
    (b : V → ℕ) (eqb : b = deficit G X I r) :
    rowMiss G X I x i ≤ twoLimit (b i) (∑ v ∈ I, b v) (∑ v ∈ I, posPart (b v)) ∧
    zeroHits b (Davis617.support G I x) ≤ if rowMiss G X I x i ≤ 1 then 1 else 0 := by
  have two : ∃ j, i ≠ j ∧ Davis617.support G I x = {i,j} := by
    obtain ⟨a,j,ne,eq⟩ := card_eq_two.mp n
    rw [eq] at hi
    rcases mem_insert.mp hi with rfl|h
    · exact ⟨j,ne,eq⟩
    obtain rfl := mem_singleton.mp h
    exact ⟨a,ne.symm,eq.trans (pair_comm ..)⟩
  obtain ⟨j,ne,eq⟩ := two
  obtain ⟨si,sj,oi,oj,_,_⟩ := B.double_out ne eq
  have p : (row G X I i).card + b i = r-1 := by rw [eqb]; exact deficit_eq k B si
  have q : (row G X I j).card + b j = r-1 := by rw [eqb]; exact deficit_eq k B sj
  have prod := double_budget C (row_disjoint _ _ _ ne) (B.row_cl si) (B.row_cl sj) oi oj
    p q (B.two_cap hx ne eq)
  have mi := minim j (by rw [eq]; simp)
  have sub : ({i,j}:Finset V) ⊆ I := by rw [← eq]; exact filter_subset ..
  have sz := sum_le_sum_of_subset (f:=fun v => b v) sub
  rw [sum_pair ne] at sz
  have ex := sum_le_sum_of_subset (f:=fun i => b i - posPart (b i)) sub
  rw [sum_pair ne] at ex
  have le := sum_congr (s₁:=I) rfl (fun i _ => Nat.sub_add_cancel (pos_part_le (b i)))
  rw [sum_add_distrib] at le
  change _ + _ = ∑ i ∈ I, b i at le
  have zi (z : b i=0) : 3 ≤ rowMiss G X I x i :=
    few_hit f (row_sub ..) (B.row_cl si) (by have := C.hr; omega) hx oi
  have zj (z : b j=0) : 3 ≤ rowMiss G X I x j :=
    few_hit f (row_sub ..) (B.row_cl sj) (by have := C.hr; omega) hx oj
  have w := pair_limit prod mi sz
    (p:=∑ v ∈ I, posPart (b v)) (by
      have ai : posPart (b i) ≤ 1 := by unfold posPart; split <;> omega
      have aj : posPart (b j) ≤ 1 := by unfold posPart; split <;> omega
      omega)
    (fun z => z.elim (fun e => (zi e).trans mi) zj)
  refine ⟨w.1,?_⟩
  unfold zeroHits
  rw [eq,sum_pair ne]
  have v : b i = 0 ∨ b j = 0 → rowMiss G X I x i ≤ 1 := w.2
  split_ifs <;> omega

def exterior (G : SimpleGraph V) (X I : Finset V) : Finset V :=
  X.filter fun x => 2 ≤ (Davis617.support G I x).card

def labels (G : SimpleGraph V) (X I : Finset V) (i : V) : Finset V :=
  (exterior G X I).filter fun x => i ∈ Davis617.support G I x

def allot (G : SimpleGraph V) (X I : Finset V) (F : V → V) (i : V) : Finset V :=
  (exterior G X I).filter fun x => (Davis617.support G I x).card ≤ 3 ∧ F x = i

def tier (G : SimpleGraph V) (A Y : Finset V) (t : ℕ) : Finset V :=
  Y.filter fun x => deg Gᶜ A x ≤ t

structure Picks (G : SimpleGraph V) (X I : Finset V) (F : V → V) : Prop where
  chooses : ∀ x ∈ X, F x ∈ Davis617.support G I x
  best : ∀ x ∈ X, ∀ i ∈ Davis617.support G I x, rowMiss G X I x (F x) ≤ rowMiss G X I x i

lemma pick_rows (B : Base G X I) : ∃ F : V → V, Picks G X I F := by
  have ex (x : V) : ∃ j, x ∈ X → j ∈ Davis617.support G I x ∧
      ∀ i ∈ Davis617.support G I x, rowMiss G X I x j ≤ rowMiss G X I x i := by
    by_cases hx : x ∈ X
    · obtain ⟨j,hj,u⟩ := (Davis617.support G I x).exists_min_image (rowMiss G X I x)
        (card_pos.mp (B.nbr hx))
      exact ⟨j,fun _ => ⟨hj,u⟩⟩
    exact ⟨x,fun h => absurd h hx⟩
  choose F h using ex
  exact ⟨F,fun _ hx => (h _ hx).1,fun _ hx => (h _ hx).2⟩

lemma outside_sub (G : SimpleGraph V) (X I : Finset V) : exterior G X I ⊆ X := filter_subset ..

lemma outside_disj (G : SimpleGraph V) (X I : Finset V) (i : V) :
    Disjoint (row G X I i) (exterior G X I) := by
  refine disjoint_left.mpr ?_
  intro v hv he
  have e := (mem_filter.mp he).2
  rw [(mem_filter.mp hv).2,card_singleton] at e
  omega

lemma label_bound (B : Base G X I) (hi : i ∈ I) :
    (labels G X I i).card+(row G X I i).card = deg G X i + 1 := by
  have b : labels G X I i ∪ row G X I i = block G X i := by
    ext x
    have t : x ∈ block G X i ↔ x ∈ X ∧ i ∈ Davis617.support G I x := by
      simp only [block,mem_insert,mem_filter,Davis617.support,touch]
      grind [B.sub hi]
    rw [t]
    simp only [labels,exterior,row,mem_union,mem_filter]
    constructor
    · rintro (⟨⟨a,_⟩,z⟩ | ⟨a,z⟩)
      · exact ⟨a,z⟩
      exact ⟨a,by rw [z]; simp⟩
    · rintro ⟨a,z⟩
      by_cases o : 2 ≤ (Davis617.support G I x).card
      · exact .inl ⟨⟨a,o⟩,z⟩
      have l := B.nbr a
      exact .inr ⟨a,eq_singleton_iff_unique_mem.mpr
        ⟨z,fun y hy => card_le_one.mp (show (Davis617.support G I x).card ≤ 1 by omega) y hy i z⟩⟩
  rw [← card_union_of_disjoint (Disjoint.mono_left
    (show labels G X I i ⊆ exterior G X I from filter_subset ..) (outside_disj _ _ _ _).symm),
    b,block_card]

lemma Base.row_partition (B : Base G X I) (w : V → ℕ) :
    (∑ i ∈ I, ∑ x ∈ row G X I i, w x) + (∑ x ∈ exterior G X I, w x) =
      ∑ x ∈ X, w x := by
  have eq : I.biUnion (row G X I) = X \ exterior G X I := by
    ext x
    rw [mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨i,_,h⟩
      exact ⟨(mem_filter.mp h).1,disjoint_left.mp (outside_disj ..) h⟩
    · rintro ⟨hx,ne⟩
      have c := B.nbr hx
      have u : ¬ 2 ≤ (Davis617.support G I x).card :=
        fun z => ne (mem_filter.mpr ⟨hx,z⟩)
      obtain ⟨i,t⟩ := card_eq_one.mp (show (Davis617.support G I x).card=1 by omega)
      have hi := (mem_filter.mp (show i ∈ Davis617.support G I x by rw [t]; simp)).1
      exact ⟨i,hi,mem_filter.mpr ⟨hx,t⟩⟩
  have d : (I:Set V).PairwiseDisjoint (row G X I) :=
    fun _ _ _ _ ne => row_disjoint _ _ _ ne
  rw [← sum_biUnion d,eq,sum_sdiff (outside_sub ..)]

variable {F : V → V}

lemma Picks.allot_sub (P : Picks G X I F) (i : V) : allot G X I F i ⊆ labels G X I i := by
  intro x hx
  obtain ⟨h,_,rfl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,P.chooses x (outside_sub _ _ _ h)⟩

lemma label_sub (G : SimpleGraph V) (X I : Finset V) (i : V) :
    labels G X I i ⊆ exterior G X I := filter_subset ..

lemma Picks.spending (P : Picks G X I F) (w : V → ℕ) :
    (∑ i ∈ I, ∑ x ∈ allot G X I F i, w x) ≤ ∑ x ∈ exterior G X I, w x := by
  have d : (I:Set V).PairwiseDisjoint (allot G X I F) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun x hx hy =>
      ne ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2)
  rw [← sum_biUnion d]
  exact sum_le_sum_of_subset (biUnion_subset.mpr fun i _ =>
    (P.allot_sub i).trans (label_sub ..))

lemma labels_incidence (G : SimpleGraph V) (X I : Finset V) (w : V → ℕ) :
    (∑ i ∈ I, (labels G X I i).card * w i) =
      ∑ x ∈ exterior G X I, ∑ i ∈ Davis617.support G I x, w i := by
  have a (i : V) : (labels G X I i).card*w i =
      ∑ x ∈ exterior G X I, if i ∈ Davis617.support G I x then w i else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  simp_rw [a]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show Davis617.support G I x ⊆ I from filter_subset ..)]

lemma allot_incidence (G : SimpleGraph V) (X I : Finset V) (F : V → V) (T : V → ℕ) :
    (∑ i ∈ I, (tier G (row G X I i) (allot G X I F i) (T i)).card) =
      ∑ x ∈ exterior G X I, ∑ i ∈ I, if x ∈ allot G X I F i ∧ rowMiss G X I x i ≤ T i
        then 1 else 0 := by
  rw [sum_comm (s:=exterior G X I)]
  apply sum_congr rfl
  intro i _
  rw [sum_boole,Nat.cast_id]
  congr 1
  ext x
  simp only [tier,allot,rowMiss,mem_filter]
  tauto

lemma Picks.triple_bound (P : Picks G X I F) (C : Palette G r) (k : CliqueCap G X (r-1))
    (B : Base G X I) (hx : x ∈ X) (n : (Davis617.support G I x).card=3) :
    rowMiss G X I x (F x) ≤ threeLimit r (∑ i ∈ I, deficit G X I r i) := by
  unfold threeLimit
  rw [Nat.le_sqrt',Nat.le_div_iff_mul_le (by decide : 0<3),mul_comm]
  exact B.triple C k hx n (P.best x hx)

lemma two_vs_three (hr : 4 ≤ r) (b q p : ℕ) :
    twoLimit b q p ≤ threeLimit r q := by
  unfold twoLimit threeLimit
  rw [Nat.le_sqrt',Nat.le_div_iff_mul_le (by decide : 0<3)]
  split
  · nlinarith [show 3 ≤ r-1 by omega]
  let x := Nat.sqrt (1+b*(q-b-(p-2)))
  have a : 4*(x*x) ≤ 4+q^2 := by
    have z : x*x ≤ 1+b*(q-b-(p-2)) := Nat.sqrt_le _
    nlinarith only [z,Nat.mul_le_mul_left b (show q-b-(p-2)+b ≤ q by omega),
      sq_nonneg ((q:ℤ)-2*b)]
  change (1+x)^2*3 ≤ _
  nlinarith only [a,show 3 ≤ r-1 by omega,sq_nonneg ((x:ℤ)-3)]

structure Selection (G : SimpleGraph V) (X I : Finset V) (F : V → V) (r : ℕ) : Prop where
  base : Base G X I
  pick : Picks G X I F
  pal : Palette G r
  cl : CliqueCap G X (r-1)
  few : Few G X r 3
  hr : 4 ≤ r

def totalDef (G : SimpleGraph V) (X I : Finset V) (r : ℕ) :=
  ∑ i ∈ I, deficit G X I r i

def posDef (G : SimpleGraph V) (X I : Finset V) (r : ℕ) :=
  ∑ i ∈ I, posPart (deficit G X I r i)

def threshold (G : SimpleGraph V) (X I : Finset V) (r : ℕ) (i : V) :=
  twoLimit (deficit G X I r i) (totalDef G X I r) (posDef G X I r)

def countAt (G : SimpleGraph V) (X I : Finset V) (F : V → V) (T : V → ℕ) :=
  ∑ i ∈ I, (tier G (row G X I i) (allot G X I F i) (T i)).card

def atPoint (G : SimpleGraph V) (X I : Finset V) (F : V → V) (T : V → ℕ) (x : V) :=
  ∑ i ∈ I, if x ∈ allot G X I F i ∧ rowMiss G X I x i ≤ T i then 1 else 0

lemma Picks.hits (P : Picks G X I F) (hx : x ∈ exterior G X I)
    (n : (Davis617.support G I x).card ≤ 3) (T : V → ℕ)
    (le : rowMiss G X I x (F x) ≤ T (F x)) : 1 ≤ atPoint G X I F T x := by
  have mem := P.chooses x (outside_sub _ _ _ hx)
  have a : x ∈ allot G X I F (F x) := mem_filter.mpr ⟨hx,n,rfl⟩
  have h := single_le_sum (s:=I)
    (f:=fun i => if x ∈ allot G X I F i ∧ rowMiss G X I x i ≤ T i then 1 else (0:ℕ))
    (fun _ _ => Nat.zero_le _) (mem_filter.mp mem).1
  simpa only [atPoint,a,le,and_self,↓reduceIte] using h

lemma Selection.both (S : Selection G X I F r) (hx : x ∈ X)
    (n : (Davis617.support G I x).card=2) :
    rowMiss G X I x (F x) ≤ threshold G X I r (F x) ∧
    zeroHits (deficit G X I r) (Davis617.support G I x) ≤
      if rowMiss G X I x (F x) ≤ 1 then 1 else 0 :=
  double_limit S.pal S.cl S.few S.base hx n (S.pick.chooses x hx) (S.pick.best _ hx) _ rfl

lemma Selection.threshold_max (S : Selection G X I F r) (hi : x ∈ allot G X I F i) :
    rowMiss G X I x i ≤ threeLimit r (totalDef G X I r) := by
  obtain ⟨hx,n,rfl⟩ := mem_filter.mp hi
  have v := (mem_filter.mp hx).2
  have a := outside_sub _ _ _ hx
  rcases (show (Davis617.support G I x).card = 2 ∨
    (Davis617.support G I x).card=3 by omega) with l|l
  · exact (S.both a l).1.trans (two_vs_three S.hr _ _ _)
  exact S.pick.triple_bound S.pal S.cl S.base a l

lemma Selection.point (S : Selection G X I F r) (hx : x ∈ exterior G X I) :
    let j := (Davis617.support G I x).card
    let k := zeroHits (deficit G X I r) (Davis617.support G I x)
    2 ≤ j ∧ k+3 ≤ 2*j ∧
      k+6 ≤ atPoint G X I F (fun _ => 1) x + 3*j ∧
      4 ≤ atPoint G X I F (threshold G X I r) x +
        (if (Davis617.support G I x).card ≤ 3 then 1 else 0) + j := by
  dsimp only
  have v := (mem_filter.mp hx).2
  have a := outside_sub _ _ _ hx
  by_cases two : (Davis617.support G I x).card = 2
  · obtain ⟨l,h⟩ := S.both a two
    have p := S.pick.hits hx (by omega) _ l
    split at h
    · rename_i e
      have q := S.pick.hits hx (by omega) (fun _ => 1) e
      split <;> omega
    split <;> omega
  have e : zeroHits (deficit G X I r) (Davis617.support G I x) ≤
      (Davis617.support G I x).card := by
    rw [zeroHits,sum_boole,Nat.cast_id]
    exact card_filter_le ..
  split <;> omega

def numSlots (G : SimpleGraph V) (X I : Finset V) (F : V → V) :=
  ∑ i ∈ I, (allot G X I F i).card

def numInc (G : SimpleGraph V) (X I : Finset V) :=
  ∑ i ∈ I, (labels G X I i).card

def zeroInc (G : SimpleGraph V) (X I : Finset V) (r : ℕ) :=
  ∑ i ∈ I, if deficit G X I r i = 0 then (labels G X I i).card else 0

lemma allot_total (P : Picks G X I F) :
    numSlots G X I F = ∑ x ∈ exterior G X I,
      if (Davis617.support G I x).card ≤ 3 then 1 else 0 := by
  have a (i : V) : (allot G X I F i).card =
      ∑ x ∈ exterior G X I, if (Davis617.support G I x).card ≤ 3 ∧ F x = i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]; rfl
  unfold numSlots
  simp_rw [a]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have h := (mem_filter.mp (P.chooses x (outside_sub _ _ _ hx))).1
  by_cases sm : (Davis617.support G I x).card ≤ 3 <;> simp [sm,h]

lemma Selection.bounds (S : Selection G X I F r) :
    let M := (exterior G X I).card
    let K := zeroInc G X I r
    let T := numInc G X I
    let W := numSlots G X I F
    let H := countAt G X I F (fun _ => 1)
    let D := countAt G X I F (threshold G X I r)
    2*M ≤ T ∧ K+3*M ≤ 2*T ∧ K+6*M ≤ H+3*T ∧ 4*M ≤ D+W+T ∧ W ≤ M := by
  have inc : numInc G X I = ∑ x ∈ exterior G X I, (Davis617.support G I x).card := by
    simpa [numInc] using labels_incidence G X I (fun _ => 1)
  have zero : zeroInc G X I r = ∑ x ∈ exterior G X I,
      zeroHits (deficit G X I r) (Davis617.support G I x) := by
    simpa only [zeroInc,zeroHits,mul_ite,mul_one,mul_zero] using
      labels_incidence G X I (fun v => if deficit G X I r v = 0 then 1 else 0)
  have z := sum_le_sum (s:=exterior G X I) (fun _ hx => (S.point hx).1)
  have a := sum_le_sum (s:=exterior G X I) (fun _ hx => (S.point hx).2.1)
  have b := sum_le_sum (s:=exterior G X I) (fun _ hx => (S.point hx).2.2.1)
  have c := sum_le_sum (s:=exterior G X I) (fun _ hx => (S.point hx).2.2.2)
  have d := S.pick.spending (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at d
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,
    ← inc,← zero,← allot_total S.pick] at z a b c
  have h (T : V → ℕ) : (∑ x ∈ exterior G X I, atPoint G X I F T x) =
      countAt G X I F T := (allot_incidence ..).symm
  rw [h] at b c
  dsimp only
  change numSlots G X I F ≤ _ at d
  omega

/-- A single row and a set of visitors chosen for that row. All numerical
bounds in this structure are local except the bound on joint neighbourhoods. -/
structure Strip (G : SimpleGraph V) (X A Y : Finset V)
    (r d t w b e : ℕ) : Prop where
  pal : Palette G r
  cl : CliqueCap G X (r-1)
  few : Few G X r 3
  sa : A ⊆ X
  sy : Y ⊆ X
  dis : Disjoint A Y
  complete : G.IsClique (A:Set V)
  deficit_eq : A.card+b = r-1
  low : ∀ x ∈ X, d ≤ deg G X x
  floor : ∀ x ∈ A, e ≤ sur G X d x
  pair : PairBound G X t
  overlap : w + t + 2*(d+1) ≤ X.card+(r-1)
  small : 2*(A.card+Y.card)+2 < 3*r

variable {e k m : ℕ}

def billWeight (G : SimpleGraph V) (X A : Finset V) (d e : ℕ) (v : V) :=
  sur G X d v - if v ∈ A then e else 0

def billCost (G : SimpleGraph V) (X A Y : Finset V) (d e : ℕ) :=
  ∑ x ∈ A ∪ Y, billWeight G X A d e x

lemma Strip.weight (S : Strip G X A Y r d t w b e) (hx : x ∈ A) :
    billWeight G X A d e x + e + d = deg G X x := by
  rw [billWeight,ite_eq_left hx,Nat.sub_add_cancel (S.floor x hx)]
  exact Nat.sub_add_cancel (S.low x (S.sa hx))

lemma Strip.visit (S : Strip G X A Y r d t w b e) (hx : x ∈ Y) :
    billWeight G X A d e x + d = deg G X x := by
  rw [billWeight,ite_eq_right (disjoint_right.mp S.dis hx),Nat.sub_zero]
  exact Nat.sub_add_cancel (S.low x (S.sy hx))

lemma Strip.cost (S : Strip G X A Y r d t w b e) :
    billCost G X A Y d e + A.card*e =
    (∑ x ∈ A, sur G X d x)+(∑ x ∈ Y, sur G X d x) := by
  have a := sum_congr (s₁:=A) rfl (fun x hx =>
    show billWeight G X A d e x + e = sur G X d x by
      rw [billWeight,ite_eq_left hx,Nat.sub_add_cancel (S.floor _ hx)])
  have u := sum_congr (s₁:=Y) rfl (fun x hx =>
    show billWeight G X A d e x = sur G X d x by
      rw [billWeight,ite_eq_right (disjoint_right.mp S.dis hx),Nat.sub_zero])
  rw [billCost,sum_union S.dis,u]
  rw [sum_add_distrib,sum_const,smul_eq_mul] at a
  rw [← a,add_right_comm]

lemma Strip.missed (S : Strip G X A Y r d t w b e) (hx : x ∈ Y) (hy : y ∈ A)
    (no : ¬ G.Adj x y) :
    w-b ≤ deg Gᶜ A x + e + billWeight G X A d e x + billWeight G X A d e y := by
  have out := disjoint_right.mp S.dis hx
  have h := sparse_contacts S.pair S.sa S.complete (S.sy hx) hy out no
  have m := deg_compl G out
  have z := S.weight hy
  have q := S.visit hx
  have n := S.deficit_eq
  have j := S.overlap
  omega

lemma Strip.both (S : Strip G X A Y r d t w b e) (hx : x ∈ Y) (hy : y ∈ Y) (no : Gᶜ.Adj x y) :
    w-b ≤ deg Gᶜ A x + deg Gᶜ A y + billWeight G X A d e x + billWeight G X A d e y := by
  have u := deg_compl G (disjoint_right.mp S.dis hx)
  have v := deg_compl G (disjoint_right.mp S.dis hy)
  have h := common_overlap S.pair (S.sy hx) (S.sy hy) no.ne (compl_adj .. |>.mp no).2
    (A := nbrs G A x ∩ nbrs G A y)
    (inter_subset_left.trans ((nbrs_sub ..).trans S.sa))
    (fun _ ha => nbrs_adj (mem_inter.mp ha).1)
    (fun _ ha => nbrs_adj (mem_inter.mp ha).2)
  have l : (nbrs G A x ∪ nbrs G A y).card ≤ A.card :=
    card_le_card (union_subset (nbrs_sub ..) (nbrs_sub ..))
  have m := card_union_add_card_inter (nbrs G A x) (nbrs G A y)
  change _ + _ = deg G A x + deg G A y at m
  have z := S.visit hx
  have q := S.visit hy
  have n := S.deficit_eq
  have j := S.overlap
  omega

def crowdPrice (K e b t m : ℕ) := (m-b)*(K-t-max t e)

lemma Strip.crowd (S : Strip G X A Y r d t w b e) (su : U ⊆ Y)
    (lim : ∀ x ∈ U, deg Gᶜ A x ≤ v) :
    crowdPrice (w-b) e b v U.card ≤ billCost G X A Y d e := by
  let W := billWeight G X A d e
  let L := w-b-v-max v e
  have cover (x : V) (hx : x ∈ A ∪ U) (y : V) (hy : y ∈ A ∪ U) (no : Gᶜ.Adj x y) :
      L ≤ W x + W y := by
    unfold L W
    rcases mem_union.mp hx with ax|ux <;> rcases mem_union.mp hy with ay|uy
    · exact ((compl_adj .. |>.mp no).2 (S.complete ax ay no.ne)).elim
    · have := S.missed (su uy) ax (compl_adj .. |>.mp no.symm).2
      have := lim _ uy
      omega
    · have := S.missed (su ux) ay (compl_adj .. |>.mp no).2
      have := lim _ ux
      omega
    · have := S.both (su ux) (su uy) no
      have := lim _ ux
      have := lim _ uy
      omega
  have dis := Disjoint.mono_right su S.dis
  have sub := union_subset S.sa (su.trans S.sy)
  have a := palette_cover S.pal (S.cl.mono sub) W L cover (by
    rw [card_union_of_disjoint dis]; have := card_le_card su; have := S.small; omega)
  have z := sum_le_sum_of_subset (f:=W) (union_subset_union (Subset.refl A) su)
  rw [card_union_of_disjoint dis,add_mul,← S.deficit_eq,add_mul] at a
  change (U.card-b)*L ≤ ∑ x ∈ A ∪ Y, W x
  rw [Nat.sub_mul]
  omega

def bandPrice (K e a t n : ℕ) :=
  min (n*(K-e-t)) (min (a*(K-e-a)) (t*(K-e-t)))

lemma band_price_le {K f u v : ℕ} (lo : a ≤ f) (hi : f ≤ t)
    (h : K ≤ f+e+u+v) : bandPrice K e a t m ≤ m*u+f*v := by
  unfold bandPrice
  by_cases sm : K ≤ e+t
  · rw [show K-e-t=0 by omega,mul_zero,min_eq_left (Nat.zero_le _)]
    omega
  have mf : K-e-t+t = K-e := by omega
  have af : K-e-a+a = K-e := by omega
  have ff : K-e-f+f = K-e := by omega
  have z : K-e-f ≤ u+v := by omega
  rcases le_total m f with s|s
  · have l := Nat.mul_le_mul_left m (show K-e-t ≤ u+v by omega)
    exact le_trans (min_le_left ..) (by linarith only [l,Nat.mul_le_mul_right v s])
  have z' : f*(K-e-f) ≤ m*u+f*v := by
    linarith only [Nat.mul_le_mul_left f z,Nat.mul_le_mul_right u s]
  apply le_trans _ z'
  apply le_trans (min_le_right ..)
  rcases le_total (a+f) (K-e) with q|q
  · apply le_trans (min_le_left ..)
    linarith only [congrArg (fun z => a*z) af,congrArg (fun z => f*z) ff,
      Nat.mul_le_mul (show a ≤ f from lo) (show a+f ≤ K-e from q),
      Nat.mul_le_mul_left (f-a) q,congrArg (fun v => v*(a+f)) (Nat.sub_add_cancel lo),
      congrArg (fun v => v*(K-e)) (Nat.sub_add_cancel lo)]
  · apply le_trans (min_le_right ..)
    have l := Nat.mul_le_mul_left (t-f) (show K-e ≤ t+f by omega)
    linarith only [congrArg (fun z => t*z) mf,congrArg (fun z => f*z) ff,l,
      congrArg (fun v => v*(t+f)) (Nat.sub_add_cancel hi),
      congrArg (fun v => v*(K-e)) (Nat.sub_add_cancel hi)]

lemma Strip.band (S : Strip G X A Y r d t w b e) (su : U ⊆ Y)
    (pos : 1 ≤ a) (lim : ∀ x ∈ U, a ≤ deg Gᶜ A x ∧ deg Gᶜ A x ≤ v) :
    bandPrice (w-b) e a v U.card ≤ billCost G X A Y d e := by
  by_cases h : U.card = 0
  · simp [bandPrice,h]
  let W := billWeight G X A d e
  obtain ⟨x,hx,xmin⟩ := U.exists_min_image W (card_pos.mp (Nat.pos_of_ne_zero h))
  obtain ⟨l,u⟩ := lim x hx
  let J := nbrs Gᶜ A x
  have n : J.card = deg Gᶜ A x := rfl
  have sj : J ⊆ A := nbrs_sub ..
  obtain ⟨y,hy,ymin⟩ := J.exists_min_image W (card_pos.mp (by omega))
  have p := S.missed (su hx) (sj hy) ((compl_adj ..).mp (nbrs_adj hy)).2
  have z := band_price_le (m:=U.card) l u p
  have a1 := sum_le_sum xmin
  have a2 := sum_le_sum ymin
  rw [sum_const,smul_eq_mul] at a1
  rw [sum_const,smul_eq_mul,n] at a2
  have i := sum_le_sum_of_subset (f:=W) (union_subset_union sj su)
  rw [sum_union (S.dis.mono sj su)] at i
  exact z.trans ((add_le_add a1 a2).trans ((add_comm _ _).le.trans i))

abbrev fitsPrefix (r b m f : ℕ) : Prop :=
  2*(r-1)*m + m ≤ 2*(r-1)*(b+1)+m^2+2*f ∧
    (m=b+1 → 6+m ≤ m^2+2*f)

lemma Strip.bill (S : Strip G X A Y r d t w b e) (su : U ⊆ Y) (le : cnt Gᶜ U A ≤ m) :
    fitsPrefix r b U.card m := by
  have dis := Disjoint.mono_right su S.dis
  have p := small_bill S.pal S.complete dis S.deficit_eq
  constructor
  · omega
  intro eq
  have h := S.few (A ∪ U) (union_subset S.sa (su.trans S.sy)) (by
    rw [card_union_of_disjoint dis]
    have := S.deficit_eq
    have := S.pal.hr
    omega)
  have z : mass Gᶜ A = 0 := indep_mass (by simpa using S.complete)
  rw [mass_union Gᶜ dis,z] at h
  have := mass_upper Gᶜ U
  omega

/-- The counts record degree excess, private deficit, and the numbers of
visitors missing zero, at most one, at most the double threshold, and any
allowed number of row members. -/
structure Entry where
  e : ℕ
  b : ℕ
  z : ℕ
  h : ℕ
  m : ℕ
  k : ℕ

abbrev Entry.legal (R : Entry) (r T U : ℕ) : Prop :=
  R.z ≤ R.h ∧ R.h ≤ R.m ∧ R.m ≤ R.k ∧
  (R.b=0 → R.m=0) ∧ (T=1 → R.m=R.h) ∧
  fitsPrefix r R.b R.z 0 ∧ fitsPrefix r R.b R.h (R.h-R.z) ∧
  fitsPrefix r R.b R.m (R.h-R.z+(R.m-R.h)*T) ∧
  fitsPrefix r R.b R.k (R.h-R.z+(R.m-R.h)*T+(R.k-R.m)*U)

def Entry.floor (R : Entry) (w T U : ℕ) : ℕ :=
  let K := w-R.b
  let C := crowdPrice K R.e R.b
  let P := bandPrice K R.e
  max (max (C 0 R.z) (max (C 1 R.h) (C T R.m)))
    (max (P 1 1 (R.h-R.z)) (max (P 2 T (R.m-R.h)) (P (T+1) U (R.k-R.m))))

lemma tier_le (G : SimpleGraph V) (A Y : Finset V) (le : t ≤ u) :
    tier G A Y t ⊆ tier G A Y u :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 le⟩

lemma tier_cnt (G : SimpleGraph V) (A Y : Finset V) (sub : U ⊆ Y)
    (ub : ∀ x ∈ Y, deg Gᶜ A x ≤ t) :
    cnt Gᶜ Y A ≤ cnt Gᶜ U A + (Y.card-U.card)*t := by
  have p := cnt_sdiff (G:=Gᶜ) sub A
  have c := cnt_ub Gᶜ (Y \ U) A t (fun _ hx => ub _ (mem_sdiff.mp hx).1)
  rw [card_sdiff_of_subset sub] at c
  omega

def entryOf (G : SimpleGraph V) (A Y : Finset V) (e b T : ℕ) : Entry :=
  ⟨e,b,(tier G A Y 0).card,(tier G A Y 1).card,(tier G A Y T).card,Y.card⟩

lemma Strip.legal (S : Strip G X A Y r d t w b e) (T U : ℕ) (lo : 1 ≤ T)
    (zero : b=0 → T ≤ 2) (all : ∀ x ∈ Y, deg Gᶜ A x ≤ U) :
    (entryOf G A Y e b T).legal r T U := by
  let Z := tier G A Y 0
  let H := tier G A Y 1
  let M := tier G A Y T
  have zh : Z ⊆ H := tier_le _ _ _ (by decide)
  have hm : H ⊆ M := tier_le _ _ _ lo
  have my : M ⊆ Y := filter_subset ..
  have none (hb : b=0) : M.card=0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro x hx
    have p := few_hit S.few S.sa S.complete (by
      have := S.deficit_eq; have := S.pal.hr; omega)
      (S.sy (my hx)) (disjoint_right.mp S.dis (my hx))
    have l : deg Gᶜ A x ≤ T := (mem_filter.mp hx).2
    have := zero hb
    omega
  have z : cnt Gᶜ Z A ≤ 0 := by
    simpa using cnt_ub Gᶜ Z A 0 (fun _ hx => (mem_filter.mp hx).2)
  have h : cnt Gᶜ H A ≤ H.card-Z.card := by
    have a := tier_cnt G A H zh (t:=1) (fun _ hx => (mem_filter.mp hx).2)
    omega
  have m : cnt Gᶜ M A ≤ H.card-Z.card+(M.card-H.card)*T :=
    (tier_cnt G A M hm (t:=T) (fun _ hx => (mem_filter.mp hx).2)).trans
      (Nat.add_le_add_right h _)
  have y := (tier_cnt G A Y my all).trans (Nat.add_le_add_right m _)
  exact ⟨card_le_card zh,card_le_card hm,card_le_card my,none,by rintro rfl; rfl,
    S.bill (zh.trans (hm.trans my)) z,S.bill (hm.trans my) h,S.bill my m,S.bill Subset.rfl y⟩

lemma Strip.tier_bound (S : Strip G X A Y r d t w b e) (l v : ℕ)
    (su : U ⊆ Y) (sub : tier G A Y l ⊆ U) (all : ∀ x ∈ U, deg Gᶜ A x ≤ v) :
    bandPrice (w-b) e (l+1) v (U.card-(tier G A Y l).card) ≤ billCost G X A Y d e := by
  rw [← card_sdiff_of_subset sub]
  apply S.band (sdiff_subset.trans su) (by omega)
  intro x hx
  obtain ⟨a,n⟩ := mem_sdiff.mp hx
  exact ⟨Nat.lt_of_not_ge (fun f => n (mem_filter.mpr ⟨su a,f⟩)),all x a⟩

lemma Strip.lower (S : Strip G X A Y r d t w b e) (T U : ℕ) (lo : 1 ≤ T)
    (all : ∀ x ∈ Y, deg Gᶜ A x ≤ U) :
    (entryOf G A Y e b T).floor w T U ≤ billCost G X A Y d e := by
  have pr (v : ℕ) : ∀ x ∈ tier G A Y v, deg Gᶜ A x ≤ v :=
    fun _ hx => (mem_filter.mp hx).2
  have c (v : ℕ) := S.crowd (filter_subset ..) (pr v)
  exact max_le (max_le (c 0) (max_le (c 1) (c T))) (max_le
    (S.tier_bound 0 1 (filter_subset ..) (tier_le _ _ _ (by decide)) (pr 1))
    (max_le (S.tier_bound 1 T (filter_subset ..) (tier_le _ _ _ lo) (pr T))
      (S.tier_bound T U Subset.rfl (filter_subset ..) all)))

/-- A numerical instance for the private-row inequality. Here c is the
minimum degree plus two minus r, h is the order minus s*(r-1), w is the
constant in the pair bound, and S bounds total excess over minimum degree.
The last parameter bounds the number of roots of minimum degree. -/
structure Window where
  r : ℕ
  s : ℕ
  c : ℕ
  u : ℕ
  w : ℕ
  h : ℕ
  S : ℕ
  low : ℕ

def incident (D : Window) (b e : ℕ) := D.c+b+e
def prepaid (D : Window) (b e : ℕ) := (D.r-1-b)*e
def zeron (e : ℕ) : ℕ := if e = 0 then 1 else 0
def zerosAt (D : Window) (b e : ℕ) : ℕ := if b = 0 then incident D b e else 0

def Entry.need (R : Entry) (D : Window) (B p : ℕ) :=
  R.floor D.w (twoLimit R.b B p) (threeLimit D.r B)

structure Feasible (D : Window) (I : Finset V) (R : V → Entry) (B p : ℕ) : Prop where
  size : I.card = D.s
  total : (∑ i ∈ I, (R i).b) = B
  pos : (∑ i ∈ I, posPart (R i).b) = p
  minCount : (∑ i ∈ I, zeron (R i).e) ≤ D.low
  valid : ∀ i ∈ I, (R i).legal D.r (twoLimit (R i).b B p) (threeLimit D.r B)
  rangeE : ∀ i ∈ I, (R i).e ≤ D.u
  rangeB : ∀ i ∈ I, (R i).b ≤ D.r-1
  slots : ∀ i ∈ I, (R i).k ≤ incident D (R i).b (R i).e
  rangeN : ∀ i ∈ I, incident D (R i).b (R i).e ≤ D.h+B
  cost : (∑ i ∈ I, (prepaid D (R i).b (R i).e + (R i).need D B p)) ≤ D.S
  counts :
    let M := D.h+B
    let T := ∑ i ∈ I, incident D (R i).b (R i).e
    let K := ∑ i ∈ I, zerosAt D (R i).b (R i).e
    let L := ∑ i ∈ I, (R i).k
    2*M ≤ T ∧ K+3*M ≤ 2*T ∧ K+6*M ≤ (∑ i ∈ I, (R i).h)+3*T ∧
      4*M ≤ (∑ i ∈ I, (R i).m)+L+T ∧ L ≤ M

def tabulate (G : SimpleGraph V) (X I : Finset V) (F : V → V) (r d : ℕ) (i : V) :=
  entryOf G (row G X I i) (allot G X I F i)
    (sur G X d i) (deficit G X I r i) (threshold G X I r i)

variable {D : Window}

structure Realizes (D : Window) (G : SimpleGraph V) (X I : Finset V)
    (F : V → V) (d t : ℕ) : Prop where
  sel : Selection G X I F D.r
  ec : Economy G X I d D.u
  pair : PairBound G X t
  offset : d+2 = D.r+D.c
  joint : D.w+t+2*(d+1) ≤ X.card+(D.r-1)
  small : 2*(d+D.u+1)+2 < 3*D.r
  cap : I.card = D.s
  minCount : (∑ i ∈ I, zeron (sur G X d i)) ≤ D.low
  size : X.card = D.s*(D.r-1)+D.h
  cost : mass G X ≤ d*X.card+D.S

lemma Realizes.ext_size (H : Realizes D G X I F d t) :
    (exterior G X I).card = D.h + totalDef G X I D.r := by
  have a := H.sel.base.row_partition (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at a
  have e := sum_congr (s₁:=I) rfl (fun _ hi => deficit_eq H.sel.cl H.sel.base hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul,H.cap] at e
  unfold totalDef
  have := H.size
  omega

lemma Realizes.label_size (H : Realizes D G X I F d t) (hi : i ∈ I) :
    (labels G X I i).card =
      incident D (deficit G X I D.r i) (sur G X d i) := by
  have n := label_bound H.sel.base hi
  have b := deficit_eq H.sel.cl H.sel.base hi
  have l := H.ec.low _ (H.sel.base.sub hi)
  have := H.offset
  have := H.sel.hr
  unfold incident sur
  omega

lemma Realizes.strip (H : Realizes D G X I F d t) (hi : i ∈ I) :
    Strip G X (row G X I i) (allot G X I F i) D.r d t D.w
      (deficit G X I D.r i) (sur G X d i) := by
  have sub := H.sel.pick.allot_sub i
  have sm := sub.trans (label_sub ..)
  refine ⟨H.sel.pal,H.sel.cl,H.sel.few,row_sub ..,sm.trans (outside_sub ..),
    Disjoint.mono_right sm (outside_disj ..),H.sel.base.row_cl hi,
    deficit_eq H.sel.cl H.sel.base hi,H.ec.low,H.ec.best _ hi,H.pair,H.joint,?_⟩
  have := label_bound H.sel.base hi
  have := card_le_card sub
  have := H.small
  have z := H.ec.cheap _ hi
  unfold sur at z
  omega

lemma zero_threshold (B p : ℕ) : twoLimit 0 B p ≤ 2 := by
  unfold twoLimit
  split
  · decide
  simp

lemma Realizes.cost_bound (H : Realizes D G X I F d t) :
    let R := tabulate G X I F D.r d
    let B := totalDef G X I D.r
    let p := posDef G X I D.r
    (∑ i ∈ I, (prepaid D (R i).b (R i).e + (R i).need D B p)) ≤ D.S := by
  intro R B p
  let s := sur G X d
  have each (i : V) (hi : i ∈ I) :
      prepaid D (R i).b (R i).e + (R i).need D B p ≤
        (∑ x ∈ row G X I i, s x) + ∑ x ∈ allot G X I F i, s x := by
    have h := H.strip hi
    have low := h.lower (threshold G X I D.r i) (threeLimit D.r B)
      (two_limit_one ..) (fun _ hx => H.sel.threshold_max hx)
    have c : prepaid D (R i).b (R i).e = (row G X I i).card*s i := by
      change (D.r-1-deficit G X I D.r i)*s i = _
      rw [← h.deficit_eq,Nat.add_sub_cancel]
    rw [c]
    exact (Nat.add_le_add_left low _).trans ((add_comm ..).le.trans h.cost.le)
  have a := sum_le_sum each
  rw [sum_add_distrib (f := fun i => ∑ x ∈ row G X I i, s x)] at a
  have l := H.sel.base.row_partition s
  have u := H.sel.pick.spending s
  have h : (∑ x ∈ X, s x) + d * X.card = mass G X := sur_sum H.ec.low
  have := H.cost
  omega

lemma Realizes.feasible (H : Realizes D G X I F d t) :
    Feasible D I (tabulate G X I F D.r d) (totalDef G X I D.r) (posDef G X I D.r) := by
  refine ⟨H.cap,rfl,rfl,H.minCount,?_,H.ec.cheap,?_,?_,?_,H.cost_bound,?_⟩
  · intro i hi
    have a := H.strip hi
    exact a.legal (threshold G X I D.r i) (threeLimit D.r (totalDef G X I D.r))
      (two_limit_one ..) (fun zero => by rw [threshold,zero]; exact zero_threshold ..)
      (fun _ hx => H.sel.threshold_max hx)
  · intro i hi
    exact Nat.sub_le _ _
  · intro i hi
    exact (card_le_card (H.sel.pick.allot_sub i)).trans (H.label_size hi).le
  · intro i hi
    exact (H.label_size hi).symm.le.trans ((card_le_card (label_sub ..)).trans H.ext_size.le)
  · have l : numInc G X I = ∑ i ∈ I, incident D (deficit G X I D.r i) (sur G X d i) :=
      sum_congr rfl fun _ hi => H.label_size hi
    have z : zeroInc G X I D.r = ∑ i ∈ I, zerosAt D (deficit G X I D.r i) (sur G X d i) :=
      sum_congr rfl fun _ hi => by rw [zerosAt,H.label_size hi]
    have a := H.sel.bounds
    dsimp only at a
    rw [H.ext_size,l,z] at a
    exact a

lemma minCount_simple (I : Finset V) (f : V → ℕ) :
    (∑ x ∈ I, zeron (f x)) ≤ I.card := by
  rw [show (∑ x ∈ I, zeron (f x)) = (I.filter (fun x => f x = 0)).card by
    simp only [zeron,sum_boole,Nat.cast_id]]
  exact card_filter_le ..

lemma Economy.min_one (C : Economy G X I d u) (p : PairBound G X t)
    (large : 2*(d+1)+t < X.card) : (∑ x ∈ I, zeron (sur G X d x)) ≤ 1 := by
  unfold zeron
  rw [sum_boole,Nat.cast_id]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨ix,ex⟩ := mem_filter.mp hx
  obtain ⟨iy,ey⟩ := mem_filter.mp hy
  by_contra ne
  have z := pair_overlap p (C.sub ix) (C.sub iy) ne (C.ind ix iy ne)
  unfold sur at ex ey
  omega

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {I : Finset V}

namespace Certificate

variable {D : Window} {R : V → Entry} {p n u w k m b e T U : ℕ}

/-- Multipliers of the visitor count, small-miss count, number of slots,
and excess degree budget. Only nonnegative integer multipliers are needed. -/
structure Rate where
  gain : ℕ
  small : ℕ
  slots : ℕ
  cost : ℕ

def profit (D : Window) (L : Rate) (v : Entry) (T U : ℕ) : ℕ :=
  L.gain*(v.m+v.k)+L.small*v.h - (L.slots*v.k+L.cost*v.floor D.w T U)

def every (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun j ok => f j && ok) n

lemma every_spec {f : ℕ → Bool} (h : every n f = true) (le : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change f n && every n f = true at h
    obtain ⟨e,v⟩ := Bool.and_eq_true_iff.mp h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ le) with u|u
    · exact ih v u
    rwa [u]

def checkLine (D : Window) (L : Rate) (b e T U cap : ℕ) : Bool :=
  every (incident D b e + 1) fun k =>
  every (k+1) fun m =>
  every (m+1) fun h =>
  every (h+1) fun z =>
    let v : Entry := ⟨e,b,z,h,m,k⟩
    if v.legal D.r T U then decide (profit D L v T U ≤ cap) else true

lemma checkLine_ok {L : Rate} (v : Entry) (ok : checkLine D L v.b v.e T U n = true)
    (legal : v.legal D.r T U) (limit : v.k ≤ incident D v.b v.e) :
    profit D L v T U ≤ n := by
  have pk := every_spec ok (Nat.lt_succ_of_le limit)
  have pm := every_spec pk (Nat.lt_succ_of_le legal.2.2.1)
  have ph := every_spec pm (Nat.lt_succ_of_le legal.2.1)
  have pz := every_spec ph (Nat.lt_succ_of_le legal.1)
  change (if v.legal D.r T U then decide (profit D L v T U ≤ n) else true) = true at pz
  rw [ite_eq_left legal] at pz
  exact of_decide_eq_true pz

def plain (D : Window) (L : Rate) (b e : ℕ) :=
  (2*L.gain+L.small)*(incident D b e)

lemma plain_ok {L : Rate} (v : Entry) (legal : v.legal D.r T U)
    (limit : v.k ≤ incident D v.b v.e) :
    profit D L v T U ≤ plain D L v.b v.e := by
  have h := legal.2.1.trans legal.2.2.1
  unfold profit plain
  apply Nat.sub_le_of_le_add
  linarith only [Nat.mul_le_mul_left L.gain (legal.2.2.1.trans limit),
    Nat.mul_le_mul_left L.gain limit, Nat.mul_le_mul_left L.small (h.trans limit),
    Nat.zero_le (L.slots*v.k+L.cost*v.floor D.w T U)]

structure Grid where
  bmax : ℕ
  tmax : ℕ
  ustart : ℕ
  ulen : ℕ

structure Chart where
  L : Rate
  data : ℕ

def index (D : Window) (g : Grid) (b e T U : ℕ) :=
  (((U-g.ustart)*g.tmax+(T-1))*(g.bmax+1)+b)*(D.u+1)+e

def rawValue (D : Window) (g : Grid) (c : Chart) (b e T U : ℕ) :=
  (c.data >>> (10*index D g b e T U)) % 1024

def value (D : Window) (g : Grid) (c : Chart) (b e T U : ℕ) :=
  if b ≤ g.bmax ∧ e ≤ D.u ∧ 1 ≤ T ∧ T ≤ g.tmax ∧ g.ustart ≤ U ∧ U < g.ustart+g.ulen then
    let n := rawValue D g c b e T U
    if n = 0 then plain D c.L b e else n-1
  else plain D c.L b e

def checkChart (D : Window) (g : Grid) (c : Chart) : Bool :=
  every (g.bmax+1) fun b =>
  every (D.u+1) fun e =>
  every g.tmax fun x =>
  every g.ulen fun y =>
    let T := 1+x
    let U := g.ustart+y
    let n := rawValue D g c b e T U
    if n = 0 then true else checkLine D c.L b e T U (n-1)

variable {g : Grid} {c : Chart}

theorem chart_ok (v : Entry) (ok : checkChart D g c = true)
    (legal : v.legal D.r T U) (limit : v.k ≤ incident D v.b v.e) :
    profit D c.L v T U ≤ value D g c v.b v.e T U := by
  have trivial := plain_ok (L:=c.L) v legal limit
  unfold value
  split
  · rename_i inside
    obtain ⟨hb,he,ht,ht',hu,hu'⟩ := inside
    have d := every_spec ok (Nat.lt_succ_of_le hb)
    have z := every_spec d (Nat.lt_succ_of_le he)
    have a := every_spec z (show T-1 < g.tmax by omega)
    have y := every_spec a (show U-g.ustart < g.ulen by omega)
    dsimp only at y ⊢
    rw [show 1+(T-1)=T by omega,show g.ustart+(U-g.ustart)=U by omega] at y
    split
    · exact trivial
    rename_i ne
    rw [ite_eq_right ne] at y
    exact checkLine_ok v y legal limit
  exact trivial

abbrev Rows := List (ℕ × ℕ)

def gather (l : Rows) (f : ℕ → ℕ → ℕ) : ℕ :=
  (l.map fun x => f x.1 x.2).sum

def Represents (l : Rows) (I : Finset V) (R : V → Entry) : Prop :=
  ∀ f : ℕ → ℕ → ℕ, gather l f = ∑ i ∈ I, f (R i).b (R i).e

def bsum (l : Rows) := gather l (fun b _ => b)
def psum (l : Rows) := gather l (fun b _ => posPart b)
def aboveLimit (D : Window) (M b e : ℕ) := if incident D b e ≤ M then 0 else 1

def wins (D : Window) (g : Grid) (l : Rows) (c : Chart) : Bool :=
  let B := bsum l
  let p := psum l
  let M := D.h+B
  let T := gather l (incident D)
  let K := gather l (zerosAt D)
  let rest := D.S-gather l (prepaid D)
  let val := gather l (fun b e => value D g c b e (twoLimit b B p) (threeLimit D.r B))
  decide (val + c.L.slots*M + c.L.cost*rest <
    c.L.gain*(4*M-T)+c.L.small*(K+6*M-3*T))

def checkProfile (D : Window) (g : Grid) (charts : List Chart) (l : Rows) : Bool :=
  let M := D.h+bsum l
  let T := gather l (incident D)
  let K := gather l (zerosAt D)
  if 2*M ≤ T ∧ K+3*M ≤ 2*T ∧ gather l (prepaid D) ≤ D.S ∧
      gather l (fun _ e => zeron e) ≤ D.low ∧ gather l (aboveLimit D M) = 0 then
    charts.any (wins D g l)
  else true

variable {B : ℕ} {l : Rows} {charts : List Chart}

lemma Feasible_sums (H : Feasible D I R B p) (rep : Represents l I R) :
    let M := D.h+bsum l
    let T := gather l (incident D)
    let K := gather l (zerosAt D)
    2*M ≤ T ∧ K+3*M ≤ 2*T ∧ gather l (prepaid D) ≤ D.S ∧
      gather l (fun _ e => zeron e) ≤ D.low ∧ gather l (aboveLimit D M) = 0 := by
  have q := H.counts
  dsimp only at q ⊢
  unfold bsum
  rw [rep,H.total,rep,rep,rep,rep,rep]
  have a := H.cost
  rw [sum_add_distrib] at a
  exact ⟨q.1,q.2.1,by omega,H.minCount,sum_eq_zero (fun i hi => ite_eq_left (H.rangeN i hi))⟩

lemma aggregate (H : Feasible D I R B p) (ok : checkChart D g c = true) :
    c.L.gain * ((∑ i ∈ I, (R i).m)+(∑ i ∈ I, (R i).k)) +
      c.L.small * (∑ i ∈ I, (R i).h) ≤
    (∑ i ∈ I, value D g c (R i).b (R i).e (twoLimit (R i).b B p) (threeLimit D.r B)) +
      c.L.slots * (∑ i ∈ I, (R i).k) + c.L.cost * (∑ i ∈ I, (R i).need D B p) := by
  have w := sum_le_sum (s:=I) (fun i hi =>
    Nat.sub_le_iff_le_add.mp (chart_ok (R i) ok (H.valid i hi) (H.slots i hi)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at w
  simp only [sum_add_distrib,← mul_sum] at w
  unfold Entry.need
  linarith only [w]

lemma wins_false (H : Feasible D I R B p) (rep : Represents l I R)
    (ok : checkChart D g c = true) (win : wins D g l c = true) : False := by
  unfold wins bsum psum at win
  dsimp only at win
  rw [rep (fun b _ => b),H.total,rep (fun b _ => posPart b),H.pos,
    rep (incident D),rep (zerosAt D),rep (prepaid D),rep] at win
  have z := of_decide_eq_true win
  obtain ⟨_,_,h,m,k⟩ := H.counts
  have cst := H.cost
  rw [sum_add_distrib] at cst
  have a := Nat.mul_le_mul_left c.L.gain (Nat.sub_le_iff_le_add.mpr m)
  have b := Nat.mul_le_mul_left c.L.small (Nat.sub_le_iff_le_add.mpr h)
  have d := Nat.mul_le_mul_left c.L.cost (show (∑ i ∈ I, (R i).need D B p) ≤
    D.S - ∑ i ∈ I, prepaid D (R i).b (R i).e by omega)
  linarith only [a,b,z,d,Nat.mul_le_mul_left c.L.slots k,aggregate H ok]

lemma checkProfile_false (H : Feasible D I R B p) (rep : Represents l I R)
    (checked : charts.all (checkChart D g) = true)
    (test : checkProfile D g charts l = true) : False := by
  unfold checkProfile at test
  dsimp only at test
  rw [ite_eq_left (Feasible_sums H rep)] at test
  obtain ⟨c,hc,w⟩ := List.any_eq_true.mp test
  exact wins_false H rep (List.all_eq_true.mp checked _ hc) w

def eBudget (D : Window) : ℕ :=
  (D.S + D.u*(D.s*D.c) - D.u*(2*D.h))/(D.r-1-D.u)

def bBudget (D : Window) : ℕ := D.s*D.c + eBudget D - 2*D.h

lemma bounds (H : Feasible D I R B p) (valid : D.u < D.r-1) :
    (∑ i ∈ I, (R i).b) ≤ bBudget D ∧ (∑ i ∈ I, (R i).e) ≤ eBudget D := by
  let E := ∑ i ∈ I, (R i).e
  have h : B+2*D.h ≤ D.s*D.c+E := by
    have d := H.counts.1
    unfold incident at d
    rw [sum_add_distrib,sum_add_distrib,H.total,sum_const,smul_eq_mul,H.size] at d
    unfold E
    omega
  have a := sum_le_sum (s:=I) (fun i hi =>
    show (D.r-1)*(R i).e ≤ prepaid D (R i).b (R i).e + D.u*(R i).b by
      rw [prepaid]
      linarith only [Nat.mul_le_mul_right (R i).b (H.rangeE i hi),congrArg
        (fun t => t*(R i).e) (Nat.sub_add_cancel (H.rangeB i hi))])
  rw [sum_add_distrib,← mul_sum,← mul_sum,H.total] at a
  have z := H.cost
  rw [sum_add_distrib] at z
  have y : (D.r-1)*E ≤ D.S + D.u*B := by unfold E; omega
  have b : E ≤ eBudget D := by
    rw [eBudget,Nat.le_div_iff_mul_le (by omega)]
    have m : E*(D.r-1-D.u) + D.u*(2*D.h) ≤ D.S+D.u*(D.s*D.c) := by
      linarith only [y,Nat.mul_le_mul_left D.u h,
        congrArg (fun v => v*E) (Nat.sub_add_cancel valid.le)]
    omega
  rw [H.total,bBudget]
  exact ⟨by omega,b⟩

def code (D : Window) (b e : ℕ) := b*(D.u+1)+e

/-- Enumerate the profile in nondecreasing order of the pair code.
The first two running budgets count remaining deficits and degree excess. -/
def walk (D : Window) (g : Grid) (charts : List Chart) :
    ℕ → ℕ → ℕ → ℕ → Rows → Bool
  | 0, _, _, _, entries => checkProfile D g charts entries
  | n+1, B, E, lo, entries =>
    every (B+1) fun b =>
    every (min D.u E+1) fun e =>
      if lo ≤ code D b e then
        walk D g charts n (B-b) (E-e) (code D b e) ((b,e)::entries)
      else true

lemma walk_false (H : Feasible D I R B p) (checked : charts.all (checkChart D g) = true)
    (J : Finset V) (sub : J ⊆ I) {bmax emax lo : ℕ}
    (size : J.card=n)
    (bs : (∑ i ∈ J, (R i).b) ≤ bmax) (es : (∑ i ∈ J, (R i).e) ≤ emax)
    (low : ∀ i ∈ J, lo ≤ code D (R i).b (R i).e)
    (spent : ∀ f : ℕ → ℕ → ℕ,
      gather l f + (∑ i ∈ J, f (R i).b (R i).e) = ∑ i ∈ I, f (R i).b (R i).e)
    (ok : walk D g charts n bmax emax lo l = true) : False := by
  induction n generalizing J bmax emax lo l with
  | zero =>
    have emp := card_eq_zero.mp size
    subst J
    exact checkProfile_false H (l:=l) (fun f => by simpa using spent f) checked ok
  | succ n ih =>
    obtain ⟨i,hi,best⟩ := J.exists_min_image (fun v => code D (R v).b (R v).e)
      (card_pos.mp (by omega))
    have b := sum_erase_add J (fun v => (R v).b) hi
    have e := sum_erase_add J (fun v => (R v).e) hi
    have top := H.rangeE i (sub hi)
    rw [walk] at ok
    have h := every_spec ok (show (R i).b < bmax+1 by omega)
    have y := every_spec h (show (R i).e < min D.u emax+1 by omega)
    rw [ite_eq_left (low i hi)] at y
    refine ih (J.erase i) ((erase_subset ..).trans sub)
      (by have := card_erase_add_one hi; omega) (by omega) (by omega)
      (fun _ hv => best _ (mem_of_mem_erase hv)) ?_ y
    intro f
    have a := spent f
    rw [← sum_erase_add J _ hi] at a
    simp only [gather,List.map_cons,List.sum_cons] at *
    omega

def allProfiles (D : Window) (g : Grid) (charts : List Chart) :=
  walk D g charts D.s (bBudget D) (eBudget D) 0 []

theorem eliminate (valid : D.u < D.r-1)
    (checked : charts.all (checkChart D g) = true)
    (test : allProfiles D g charts = true)
    (H : Feasible D I R B p) : False :=
  walk_false H checked I Subset.rfl H.size (bounds H valid).1 (bounds H valid).2
    (fun _ _ => Nat.zero_le _) (fun f => by simp [gather]) test

/- These hexadecimal tables contain proposed bounds in ten-bit fields.
The kernel checks all the nonzero fields via checkLine. A zero field
requests the universal trivial bound. -/
def dsix : Window := ⟨15,6,3,2,11,7,44,6⟩
def gsix : Grid := ⟨7,5,6,2⟩
def csix_0 : Chart := ⟨⟨12,9,5,3⟩, 0x3b000000d02dc000008c00000000000000000000000000000000117000003b0d6300cd2d0a1228801d85c1384b00000000000000050800001173d4e23b0d3300bb2b89e228801d85c12444094210780000000000000000000000000000000000000000000005c124440942107803004010000000117000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8791d84a11c44090210780000000000000000000000000000000000000000000004a11c4409021078010040100000000000000000000000a6264001f8741a84a11c44090210780100401⟩
def csix_1 : Chart := ⟨⟨1,3,1,2⟩, 0x68000001600000034000000000000000000000000000000000000000000000000001100000034000000900009000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def csix_2 : Chart := ⟨⟨1,1,1,0⟩, 0xf00000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def sixPrices : List Chart := [csix_0, csix_1, csix_2]

def dfive : Window := ⟨15,5,3,0,11,5,8,5⟩
def gfive : Grid := ⟨4,3,6,2⟩
def cfive_0 : Chart := ⟨⟨2,0,0,1⟩, 0x5c100240500000000090140100000000000000004009014000000002405004000380901401⟩
def fivePrices : List Chart := [cfive_0]

def dfour : Window := ⟨15,4,2,3,14,4,68,4⟩
def gfour : Grid := ⟨5,4,6,2⟩
def cfour_0 : Chart := ⟨⟨7,1,4,1⟩, 0x12846100390d8330c02d0801e0741b0400f0380d000000000000000000000000000000000000000007c1e0741a0380d0300c00401004010004c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4330c02d07c1d0701b03c0e0340c00000000000000000000000000000000000000000741c06c1a0380d0300c004010040100000000000003b0d8000002d0a8000001c06c1a0000d0300c0000000000⟩
def cfour_1 : Chart := ⟨⟨12,5,8,1⟩, 0x17c00000000000000000000000800000000000000000000000000000000000000000000000000000000210801f00001004010000000000000000000000000000000003b0000000021080000000100401⟩
def cfour_2 : Chart := ⟨⟨4,0,4,1⟩, 0x6c00000000480000000024090000000000000000000000000068000000004400000000000000000000000000001405014000000000000000000000000000000000000000000000000000000000000000000100401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000⟩
def fourPrices : List Chart := [cfour_0, cfour_1, cfour_2]

def dshort : Window := ⟨15,4,1,3,15,3,90,1⟩
def gshort : Grid := ⟨5,3,6,2⟩
def cshort_0 : Chart := ⟨⟨7,0,4,1⟩, 0xf438000000bc2b09c000701b064150380d0300b00000000000000000000000000000000000000000701b060000300b02c0b00401004010003c0000000000000000000000000000000000000000000000000000000000000000000000000000bc2b09c200701a064150340c02c0b000000000000000000000000000000000000000006819060150300b02c0b00401004010000000000000310000000026088000001805c150000b02c0b0000000000⟩
def cshort_1 : Chart := ⟨⟨10,1,1,1⟩, 0xf43c0000007c1e0741c0100300801000000000000000000000005a000000003c0ec000001e0741c0000300801⟩
def cshort_2 : Chart := ⟨⟨6,0,6,1⟩, 0x74000000004c0000000034000000001c000000000000000000000000000000000000000000000000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000004c000000000000000000000701c070000000000000000000000000000000000000000000000000000000000000000100401000000000000000000000000000000000000000000000000000000000000⟩
def shortPrices : List Chart := [cshort_0, cshort_1, cshort_2]

theorem sixCheck : sixPrices.all (checkChart dsix gsix) = true := by decide +kernel

theorem sixRows : allProfiles dsix gsix sixPrices = true := by decide +kernel

theorem sixElim (H : Feasible dsix I R B p) : False :=
  eliminate (by decide) sixCheck sixRows H

theorem fiveCheck : fivePrices.all (checkChart dfive gfive) = true := by decide +kernel

theorem fiveRows : allProfiles dfive gfive fivePrices = true := by decide +kernel

theorem fiveElim (H : Feasible dfive I R B p) : False :=
  eliminate (by decide) fiveCheck fiveRows H

theorem fourCheck : fourPrices.all (checkChart dfour gfour) = true := by decide +kernel

theorem fourRows : allProfiles dfour gfour fourPrices = true := by decide +kernel

theorem fourElim (H : Feasible dfour I R B p) : False :=
  eliminate (by decide) fourCheck fourRows H

theorem shortCheck : shortPrices.all (checkChart dshort gshort) = true := by decide +kernel

theorem shortRows : allProfiles dshort gshort shortPrices = true := by decide +kernel

theorem shortElim (H : Feasible dshort I R B p) : False :=
  eliminate (by decide) shortCheck shortRows H

end Certificate

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

variable {u v w h : ℕ} {D : Window}

lemma realize_rows (D : Window) (C : Palette G D.r) (k : CliqueCap G X (D.r-1))
    (f : Few G X D.r 3) (hr : 4 ≤ D.r) (low : ∀ v ∈ X, d ≤ deg G X v)
    (i : IndepCap G X (s+1)) (pair : PairBound G X t)
    (size : X.card = D.s*(D.r-1)+D.h) (cost : mass G X ≤ d*X.card+D.S)
    (degeq : d+2 = D.r+D.c) (joint : D.w+t+2*(d+1) ≤ X.card+(D.r-1))
    (small : 2*(d+D.u+1)+2 < 3*D.r)
    (cap : s+1=D.s)
    (minCase : D.s ≤ D.low ∨ 2*(d+1)+t < X.card ∧ 1 ≤ D.low)
    (avail : ¬IndepCap G (X.filter fun x => deg G X x ≤ d+D.u) s) :
    ∃ (I : Finset V) (R : V → Entry) (B p : ℕ), Feasible D I R B p := by
  obtain ⟨I,n,ec⟩ := econ_exists low i avail
  obtain ⟨F,pick⟩ := pick_rows ec.toBase
  have sel : Selection G X I F D.r := ⟨ec.toBase,pick,C,k,f,hr⟩
  have H : Realizes D G X I F d t := by
    refine ⟨sel,ec,pair,degeq,joint,small,n.trans cap,?_,size,cost⟩
    rcases minCase with e|⟨j,l⟩
    · exact (minCount_simple ..).trans ((n.trans cap).le.trans e)
    exact (ec.min_one pair j).trans l
  exact ⟨_,_,_,_,H.feasible⟩

lemma layers (lo : ∀ x ∈ X, d ≤ deg G X x) (u : ℕ) :
    (u+1)*(X \ X.filter (fun x => deg G X x ≤ d+u)).card + d*X.card ≤ mass G X := by
  let L := X.filter (fun x => deg G X x ≤ d+u)
  have l := sum_le_sum (s:=X \ L) (fun x hx => show u+1 ≤ sur G X d x by
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    have z : ¬ deg G X x ≤ d+u := fun z => b (mem_filter.mpr ⟨a,z⟩)
    unfold sur; omega)
  have e := sur_sum lo
  have m := sum_le_sum_of_subset (f:=sur G X d) (show X \ L ⊆ X from sdiff_subset)
  rw [sum_const,smul_eq_mul,mul_comm] at l
  exact (Nat.add_le_add_right (l.trans m) _).trans e.le

lemma upper_remove (L : Finset V) (sub : L ⊆ X)
    (high : ∀ x ∈ X \ L, d ≤ deg G X x) :
    mass G L + (2*d+1)*(X \ L).card ≤ mass G X + (X \ L).card^2 := by
  have a := part_cnt G (show X \ L ⊆ X from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self sub] at a
  have m := mass_upper G (X \ L)
  have c := cnt_sum G (X \ L) X d high
  linarith only [m,c,a]

lemma low_clique_of_joint (p : PairBound G X t) (large : 2*(d+1)+t < X.card) :
    G.IsClique (↑(X.filter fun x => deg G X x ≤ d):Set V) := by
  intro x hx y hy ne
  obtain ⟨sx,ux⟩ := mem_filter.mp hx
  obtain ⟨sy,uy⟩ := mem_filter.mp hy
  by_contra no
  have := pair_overlap p sx sy ne no
  omega

lemma lower_from_cap (i : IndepCap G Y (s+1)) (L : Limit G X s u) (sub : Y ⊆ X)
    (n : u+d+1 ≤ Y.card) (x : V) (hx : x ∈ Y) : d ≤ deg G Y x := by
  have a := L _ (sdiff_subset.trans sub) (i.delete_block hx)
  have c := card_sdiff_add_card_eq_card (block_subset G hx)
  rw [block_card] at c
  omega

lemma no_low_three (Y : Finset V) (sub : Y ⊆ X)
    (L : Limit G X 2 28) (high : ∀ x ∈ X \ Y, d ≤ deg G X x)
    (h : mass G X + (X \ Y).card^2 < (2*d+1)*(X \ Y).card + Y.card*(Y.card-29)) :
    ¬IndepCap G Y 3 := by
  intro i
  have lo (v : V) (hv : v ∈ Y) : Y.card-29 ≤ deg G Y v := by
    have a := L _ (sdiff_subset.trans sub) (i.delete_block hv)
    have c := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at c
    omega
  have c : Y.card*(Y.card-29) ≤ mass G Y := cnt_sum G Y Y _ lo
  have := upper_remove Y sub high
  omega

lemma short_list (lo : ∀ x ∈ X, 14 ≤ deg G X x) (k : CliqueCap G X 14)
    (p : PairBound G X 28) (n : X.card=59) (cost : mass G X ≤ 15*X.card+31) :
    (X \ X.filter (fun v => deg G X v ≤ 17)).card ≤ 15 := by
  let L := X.filter (fun v => deg G X v ≤ 17)
  let A := X.filter (fun v => deg G X v ≤ 14)
  have sa : A ⊆ X := filter_subset ..
  have sl : L ⊆ X := filter_subset ..
  have cl := low_clique_of_joint (d:=14) p (by omega)
  have r : A.card ≤ 14 := k A sa cl
  have u (x : V) (hx : x ∈ X) :
      15 + (if x ∈ X \ L then 3 else 0) ≤ deg G X x + if x ∈ A then 1 else 0 := by
    have := lo _ hx
    simp only [mem_sdiff,A,L,mem_filter,hx,true_and]
    split_ifs <;> omega
  have a := sum_le_sum u
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr sa,inter_eq_right.mpr sdiff_subset,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at a
  change (X \ L).card ≤ _
  unfold mass cnt at cost
  omega


lemma four_avail (L : Limit G X 2 28) (L3 : Limit G X 3 44)
    (lo : ∀ x ∈ X, 15 ≤ deg G X x) (n : X.card=60)
    (cost : mass G X ≤ 15*X.card+68) :
    ¬IndepCap G (X.filter fun x => deg G X x ≤ 18) 3 := by
  let W := X.filter fun x => deg G X x ≤ 18
  have sub : W ⊆ X := filter_subset ..
  have hi (x : V) (hx : x ∈ X \ W) : 19 ≤ deg G X x := by
    obtain ⟨sx,no⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge (fun l => no (mem_filter.mpr ⟨sx,l⟩))
  intro i
  have m := card_sdiff_add_card_eq_card sub
  have l : 4*(X \ W).card+15*X.card ≤ mass G X := layers lo 3
  have y : W.card ≤ 44 := L3 W sub i
  refine no_low_three W sub L hi ?_ i
  have a : (X \ W).card = 16 ∨ (X \ W).card = 17 := by omega
  rcases a with p|p
  · rw [p,show W.card=44 by omega]; omega
  · rw [p,show W.card=43 by omega]; omega

lemma short_avail (L : Limit G X 2 28) (L3 : Limit G X 3 44)
    (lo : ∀ x ∈ X, 14 ≤ deg G X x) (k : CliqueCap G X 14)
    (p : PairBound G X 28) (n : X.card=59) (cost : mass G X ≤ 15*X.card+31) :
    ¬IndepCap G (X.filter fun x => deg G X x ≤ 17) 3 := by
  let W := X.filter fun x => deg G X x ≤ 17
  have sub : W ⊆ X := filter_subset ..
  have hi (x : V) (hx : x ∈ X \ W) : 18 ≤ deg G X x := by
    obtain ⟨sx,no⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge (fun l => no (mem_filter.mpr ⟨sx,l⟩))
  intro i
  have m := card_sdiff_add_card_eq_card sub
  have l : (X \ W).card ≤ 15 := short_list lo k p n cost
  have y : W.card ≤ 44 := L3 W sub i
  refine no_low_three W sub L hi ?_ i
  rw [show (X \ W).card=15 by omega,show W.card=44 by omega]; omega

def EmptyWindow (V : Type) (D : Window) : Prop :=
  ∀ (I : Finset V) (R : V → Entry) (B p : ℕ), ¬Feasible D I R B p

lemma EmptyWindow.refute {D : Window} (h : EmptyWindow V D)
    (ex : ∃ (I : Finset V) (R : V → Entry) (B p : ℕ), Feasible D I R B p) : False := by
  obtain ⟨I,R,B,p,f⟩ := ex
  exact h _ _ _ _ f

lemma four_15 (C : Palette G 15) (k : CliqueCap G X 14)
    (f : Few G X 15 3)
    (s : EmptyWindow V ⟨15,4,2,3,14,4,68,4⟩)
    (q : EmptyWindow V ⟨15,4,1,3,15,3,90,1⟩) :
    At G 15 X 4 60 69 0 ∧ At G 15 X 4 59 32 0 := by
  have L : Limit G X 2 28 := limit_two_few C (by decide) k f
  have T : Limit G X 3 44 := three_short_limit C (by decide) k
  constructor
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=15) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    have av := four_avail (L.mono sy) (T.mono sy) lo n (by omega)
    apply s.refute
    exact realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
      n (by exact (show mass G Y ≤ 15*Y.card+68 by omega)) (by decide)
      (by simp [n]) (by decide) rfl (Or.inl (by decide)) av
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=14) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    have av := short_avail (L.mono sy) (T.mono sy) lo (k.mono sy) p n (by omega)
    apply q.refute
    exact realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
      n (by exact (show mass G Y ≤ 14*Y.card+90 by omega)) (by decide)
      (by simp [n]) (by decide) rfl (Or.inr ⟨by omega,by decide⟩) av

lemma five_15 (C : Palette G 15) (k : CliqueCap G X 14)
    (f : Few G X 15 3)
    (base : At G 15 X 4 60 69 0) (off : At G 15 X 4 59 32 0)
    (j : EmptyWindow V ⟨15,5,3,0,11,5,8,5⟩) : At G 15 X 5 75 84 0 := by
  intro Y sy n i
  by_contra! cheap
  have l := C.limit_four (by decide) X
  have r := three_short_limit C (by decide) k
  have p : PairBound G Y 44 := i.pair_bound (r.mono sy)
  have lo (x : V) (hx : x ∈ Y) : 16 ≤ deg G Y x := by
    obtain ⟨v,hv,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
    have a := block_subset G hv
    have sub := (sdiff_subset (t:=block G Y v)).trans sy
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G Y v
    have c := i.delete_block hv
    have g := lower_from_cap (d:=14) i l sy (by omega) v hv
    have y := low _ hx
    by_contra! small
    rcases (show deg G Y v=14 ∨ deg G Y v=15 by omega) with e|e
    · have cost := two_cost (r:=15) (k.mono sy) (by decide) p a (by omega)
        (fun v' hv' => by have := low _ (a hv'); omega)
      have t := base _ sub (by omega) c
      omega
    have cost := four_cost C (by decide) (k.mono sy) p a (by omega)
      (fun v' hv' => by have := low _ (a hv'); omega)
    have t := off _ sub (by omega) c
    omega
  apply j.refute
  refine realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
    n (by exact (show mass G Y ≤ 16*Y.card+8 by omega)) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide)) ?_
  intro cap
  have q := l _ ((filter_subset ..).trans sy) cap
  have y := layers lo 0
  rw [card_sdiff_of_subset (filter_subset ..)] at y
  change (Y.filter fun x => deg G Y x ≤ 16+0).card ≤ 60 at q
  omega

lemma six_15 (M : Core G 15 X 6) (f : Few G X 15 3)
    (base : At G 15 X 5 75 84 0)
    (j : EmptyWindow V ⟨15,6,3,2,11,7,44,6⟩) : False := by
  have n : X.card=91 := M.n
  have pay := M.pay
  have p : PairBound G X 60 := M.cap.pair_bound (M.strict (b:=4) (by decide))
  have lo (x : V) (hx : x ∈ X) : 16 ≤ deg G X x := by
    by_contra! small
    have g := M.mindeg hx
    have a := block_subset G hx
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G X x
    have c := M.cap.delete_block hx
    have cost := four_cost M.pal (by decide) M.cl p a (by omega)
      (fun _ hv => M.mindeg (a hv))
    have t := base _ sdiff_subset (by omega) c
    omega
  apply j.refute
  refine realize_rows _ M.pal M.cl f (by decide) lo M.cap p
    n (by exact (show mass G X ≤ 16*X.card+44 by omega)) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide)) ?_
  intro cap
  have q := M.strict (b:=5) (by decide) _ (filter_subset ..) cap
  have y := layers lo 2
  rw [card_sdiff_of_subset (filter_subset ..)] at y
  change (X.filter fun x => deg G X x ≤ 16+2).card ≤ 75 at q
  omega
open Certificate

lemma no_core_15 (M : Core G 15 X a) : False := by
  have e := M.six_15
  subst a
  have f := M.three_missing (by decide)
  obtain ⟨p,q⟩ := four_15 M.pal M.cl f
    (fun _ _ _ _ h => fourElim h) (fun _ _ _ _ h => shortElim h)
  have b := five_15 M.pal M.cl f p q (fun _ _ _ _ h => fiveElim h)
  exact six_15 M f b (fun _ _ _ _ h => sixElim h)

theorem through_fifteen (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 15) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  by_cases six : r ≤ 6
  · exact through_six r hr six hn coloring
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨_,_,_,M⟩ := get_core (by omega) hn _ no
  have := M.above_fourteen
  have eq : r=15 := by omega
  subst r
  exact no_core_15 M

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Certificate
variable {R : V → Entry} {B p : ℕ}

def dtail16 : Window := ⟨16,6,2,1,12,5,20,6⟩
def gtail16 : Grid := ⟨2,2,6,1⟩
def ctail16_0 : Chart := ⟨⟨1,0,0,0⟩, 0x20080140500802000000140000000⟩
def tail16Prices : List Chart := [ctail16_0]

theorem tail16Check : tail16Prices.all (checkChart dtail16 gtail16) = true := by decide +kernel

theorem tail16Rows : allProfiles dtail16 gtail16 tail16Prices = true := by decide +kernel

theorem tail16Elim (H : Feasible dtail16 I R B p) : False :=
  eliminate (by decide) tail16Check tail16Rows H

def dseven16 : Window := ⟨16,7,3,1,12,8,31,7⟩
def gseven16 : Grid := ⟨6,4,6,2⟩
def cseven16_0 : Chart := ⟨⟨3,0,0,1⟩, 0xc4000a02307c1a0481000000000000dc000bc2909c21074190440f01c0700000000000000000000000000440e01c0700401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380d01c0700401000000000000000060000380d01c0700000⟩
def seven16Prices : List Chart := [cseven16_0]

theorem seven16Check : seven16Prices.all (checkChart dseven16 gseven16) = true := by decide +kernel

theorem seven16Rows : allProfiles dseven16 gseven16 seven16Prices = true := by decide +kernel

theorem seven16Elim (H : Feasible dseven16 I R B p) : False :=
  eliminate (by decide) seven16Check seven16Rows H

def doff16 : Window := ⟨16,5,2,2,13,4,37,5⟩
def goff16 : Grid := ⟨5,3,6,2⟩
def coff16_0 : Chart := ⟨⟨5,0,0,1⟩, 0x45000000d82f0a8210741c0440e030000000000000000000000000000000210701b03c0d02c030040111c000003d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c06c1a0340c02c01004010000000000000000b02b0001c06c1a0340b02c0100401⟩
def off16Prices : List Chart := [coff16_0]

theorem off16Check : off16Prices.all (checkChart doff16 goff16) = true := by decide +kernel

theorem off16Rows : allProfiles doff16 goff16 off16Prices = true := by decide +kernel

theorem off16Elim (H : Feasible doff16 I R B p) : False :=
  eliminate (by decide) off16Check off16Rows H

def dfull16 : Window := ⟨16,4,2,4,15,4,67,4⟩
def gfull16 : Grid := ⟨5,3,6,2⟩
def cfull16_0 : Chart := ⟨⟨8,1,4,1⟩, 0x1545012c001183f0ec380d425090230882104c120441003c000000000000000000000000000000000000000000000000002408c2208420048110400f038010040100401000001680000000000470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c2208420048110400f0380100401004010000000000000000000000000000000d033000000002208420000000400f038000000100401⟩
def full16Prices : List Chart := [cfull16_0]

theorem full16Check : full16Prices.all (checkChart dfull16 gfull16) = true := by decide +kernel

theorem full16Rows : allProfiles dfull16 gfull16 full16Prices = true := by decide +kernel

theorem full16Elim (H : Feasible dfull16 I R B p) : False :=
  eliminate (by decide) full16Check full16Rows H

def dthin16 : Window := ⟨16,4,1,3,16,3,86,1⟩
def gthin16 : Grid := ⟨4,3,6,2⟩
def cthin16_0 : Chart := ⟨⟨6,1,0,1⟩, 0xf8380cc000942408c1c0441003c0e000000000000000000000000000000090230881b0400f0380e0040100401000450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090230881b0400f0380e00401004010000000000000370000000023088000000f0380e0000100401⟩
def thin16Prices : List Chart := [cthin16_0]

theorem thin16Check : thin16Prices.all (checkChart dthin16 gthin16) = true := by decide +kernel

theorem thin16Rows : allProfiles dthin16 gthin16 thin16Prices = true := by decide +kernel

theorem thin16Elim (H : Feasible dthin16 I R B p) : False :=
  eliminate (by decide) thin16Check thin16Rows H
end Certificate

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

lemma layers_avail {u n : ℕ} (lo : ∀ x ∈ X, d ≤ deg G X x) (L : Limit G X s n)
    (slack : mass G X + (u+1)*n < (d+u+1)*X.card) :
    ¬IndepCap G (X.filter fun v => deg G X v ≤ d+u) s := by
  intro c
  have j := layers lo u
  have m := card_sdiff_add_card_eq_card (filter_subset (fun v => deg G X v ≤ d+u) X)
  have h := L _ (filter_subset ..) c
  have := Nat.mul_le_mul_left (u+1) h
  linarith only [this,j,slack,congrArg (fun z => (u+1)*z) m]

lemma short6_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (L : Limit G X 5 80) (j : EmptyWindow V ⟨16,6,2,1,12,5,20,6⟩) :
    At G 16 X 6 95 21 0 := by
  intro Y sy n i
  by_contra! cheap
  have p : PairBound G Y 64 := i.pair_bound ((C.limit_four (by decide) X).mono sy)
  have base := sharp5 C (by decide) k
  have off := short5_again C (by decide) k
  have lo (x : V) (hx : x ∈ Y) : 16 ≤ deg G Y x := by
    obtain ⟨v,hv,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
    have a := block_subset G hv
    have sub := (sdiff_subset (t:=block G Y v)).trans sy
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G Y v
    have c := i.delete_block hv
    have g := lower_from_cap (d:=14) i L sy (by omega) v hv
    have y := low _ hx
    by_contra! small
    rcases (show deg G Y v=14 ∨ deg G Y v=15 by omega) with e|e
    · have cost := complete_floor G (deg G Y v) a b (fun v' hv' => low _ (a hv'))
      rw [e] at cost
      have t := base _ sub (by omega) c
      omega
    have cost := two_cost (r:=16) (k.mono sy) (by decide) p a (by omega)
      (fun v' hv' => by have := low _ (a hv'); omega)
    have t := off _ sub (by omega) c
    omega
  have f : Few G Y 16 3 := by
    intro A ha rA
    by_contra! bad
    have c : IndepCap G (Y \ A) 5 := by
      intro I hi ind
      by_contra! big
      have sub : I ⊆ Y := hi.trans sdiff_subset
      have le := i _ sub ind
      have cov := i.le_of_cover sub ind (by omega : I.card = 6)
        (B := A) (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
      rw [symm_cnt] at cov
      have u := two_gaps_upper C ha rA bad hi
      omega
    have m := card_sdiff_add_card_eq_card ha
    have t := two_cost (r:=16) (k.mono sy) (by decide) p ha rA
      (fun v hv => by have := lo _ (ha hv); omega)
    have w := off _ (sdiff_subset.trans sy) (by omega) c
    omega
  apply j.refute
  exact realize_rows _ C (k.mono sy) f (by decide) lo i p
    n (show mass G Y ≤ 16*Y.card+20 by omega) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide))
    (layers_avail (u:=1) lo (L.mono sy) (by omega))

lemma thin_list16 (lo : ∀ x ∈ X, 15 ≤ deg G X x) (k : CliqueCap G X 15)
    (p : PairBound G X 30) (n : X.card=63) (cost : mass G X ≤ 16*X.card+23) :
    (X \ X.filter (fun v => deg G X v ≤ 18)).card ≤ 15 := by
  let L := X.filter (fun v => deg G X v ≤ 18)
  let A := X.filter (fun v => deg G X v ≤ 15)
  have sa : A ⊆ X := filter_subset ..
  have sl : L ⊆ X := filter_subset ..
  have cl := low_clique_of_joint (d:=15) p (by omega)
  have r : A.card ≤ 15 := k A sa cl
  have u (x : V) (hx : x ∈ X) :
      16 + (if x ∈ X \ L then 3 else 0) ≤ deg G X x + if x ∈ A then 1 else 0 := by
    have := lo _ hx
    simp only [mem_sdiff,A,L,mem_filter,hx,true_and]
    split_ifs <;> omega
  have a := sum_le_sum u
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr sa,inter_eq_right.mpr sdiff_subset,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at a
  change (X \ L).card ≤ _
  unfold mass cnt at cost
  omega


lemma four_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 3)
    (s : EmptyWindow V ⟨16,4,2,4,15,4,67,4⟩)
    (q : EmptyWindow V ⟨16,4,1,3,16,3,86,1⟩) :
    At G 16 X 4 64 68 0 ∧ At G 16 X 4 63 24 0 := by
  have L : Limit G X 2 30 := limit_two_few C (by decide) k f
  have T : Limit G X 3 47 := three_short_limit C (by decide) k
  constructor
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=16) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    apply s.refute
    exact realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
      n (show mass G Y ≤ 16*Y.card+67 by omega) (by decide)
      (by simp [n]) (by decide) rfl (Or.inl (by decide))
      (layers_avail (u:=4) lo (T.mono sy) (by omega))
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=15) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    apply q.refute
    refine realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
      n (show mass G Y ≤ 15*Y.card+86 by omega) (by decide)
      (by simp [n]) (by decide) rfl (Or.inr ⟨by omega,by decide⟩) ?_
    intro h
    have t := T _ ((filter_subset ..).trans sy) h
    change (Y.filter fun v => deg G Y v ≤ 18).card ≤ 47 at t
    have o := thin_list16 lo (k.mono sy) p n (by omega)
    rw [card_sdiff_of_subset (filter_subset ..)] at o
    omega

lemma short5_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 3)
    (base : At G 16 X 4 64 68 0) (off : At G 16 X 4 63 24 0)
    (j : EmptyWindow V ⟨16,5,2,2,13,4,37,5⟩) :
    At G 16 X 5 79 38 0 := by
  intro Y sy n i
  by_contra! cheap
  have L : Limit G X 4 64 := C.limit_four (by decide) X
  have p : PairBound G Y 47 := i.pair_bound ((three_short_limit C (by decide) k).mono sy)
  have lo (x : V) (hx : x ∈ Y) : 16 ≤ deg G Y x := by
    obtain ⟨v,hv,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
    have a := block_subset G hv
    have sub := (sdiff_subset (t:=block G Y v)).trans sy
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G Y v
    have c := i.delete_block hv
    have g := lower_from_cap (d:=14) i L sy (by omega) v hv
    have y := low _ hx
    by_contra! small
    rcases (show deg G Y v=14 ∨ deg G Y v=15 by omega) with e|e
    · have cost := complete_floor G (deg G Y v) a b (fun v' hv' => low _ (a hv'))
      rw [e] at cost
      have t := base _ sub (by omega) c
      omega
    have cost := two_cost (r:=16) (k.mono sy) (by decide) p a (by omega)
      (fun v' hv' => by have := low _ (a hv'); omega)
    have t := off _ sub (by omega) c
    omega
  apply j.refute
  exact realize_rows _ C (k.mono sy) (f.mono sy) (by decide) lo i p
    n (show mass G Y ≤ 16*Y.card+37 by omega) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide))
    (layers_avail (u:=2) lo (L.mono sy) (by omega))


lemma seven_16 (M : Core G 16 X 7)
    (j : EmptyWindow V ⟨16,7,3,1,12,8,31,7⟩)
    (s : EmptyWindow V ⟨16,4,2,4,15,4,67,4⟩)
    (q : EmptyWindow V ⟨16,4,1,3,16,3,86,1⟩)
    (z : EmptyWindow V ⟨16,5,2,2,13,4,37,5⟩) : False := by
  have n : X.card=113 := M.n
  have pay := M.pay
  have f := M.three_missing (by decide)
  obtain ⟨b,o⟩ := four_16 M.pal M.cl f s q
  have w := short5_16 M.pal M.cl f b o z
  have base : At G 16 X 5 80 80 0 :=
    at_exact_plus M.pal (by decide) (M.pal.limit_four (by decide) X)
      (three_short_limit M.pal (by decide) M.cl) M.cl b o (by decide) (by decide) (by decide)
  have h : At G 16 X 6 96 90 0 :=
    at_exact M.pal (by decide) (M.strict (by decide)) (M.strict (by decide)) M.cl
      base w (by decide) (by decide) (by decide)
  have p : PairBound G X 80 := M.cap.pair_bound (M.strict (b:=5) (by decide))
  have lo (x : V) (hx : x ∈ X) : 17 ≤ deg G X x := by
    by_contra! small
    have g := M.mindeg hx
    have a := block_subset G hx
    have m := card_sdiff_add_card_eq_card a
    have k := block_card G X x
    have c := M.cap.delete_block hx
    have cost := four_cost M.pal (by decide) M.cl p a (by omega)
      (fun _ hv => M.mindeg (a hv))
    have t := h _ sdiff_subset (by omega) c
    omega
  apply j.refute
  exact realize_rows _ M.pal M.cl f (by decide) lo M.cap p
    n (show mass G X ≤ 17*X.card+31 by omega) (by decide)
    (by simp [n]) (by decide) rfl (Or.inl (by decide))
    (layers_avail (u:=1) lo (M.strict (by decide)) (by omega))

lemma eight_16 (M : Core G 16 X 8)
    (j : EmptyWindow V ⟨16,6,2,1,12,5,20,6⟩) : False := by
  have n : X.card=129 := M.n
  have pay := M.pay
  have off := short6_16 M.pal M.cl (M.strict (by decide)) j
  have base := exact6_again M.pal (by decide) M.cl (M.strict (by decide))
  have h : At G 16 X 7 112 73 0 :=
    at_exact M.pal (by decide) (M.strict (by decide)) (M.strict (by decide)) M.cl
      base off (by decide) (by decide) (by decide)
  have lo (x : V) (hx : x ∈ X) : 17 ≤ deg G X x := by
    by_contra! small
    have g := M.mindeg hx
    have a := block_subset G hx
    have m := card_sdiff_add_card_eq_card a
    have k := block_card G X x
    have c := M.cap.delete_block hx
    have cost := four_cost M.pal (by decide) M.cl
      (M.cap.pair_bound (M.strict (b:=6) (by decide))) a (by omega)
      (fun _ hv => M.mindeg (a hv))
    have t := h _ sdiff_subset (by omega) c
    omega
  have z : X.card*17 ≤ mass G X := cnt_sum G _ _ _ lo
  omega

lemma force_six_16 (M : Core G 16 X a)
    (h : EmptyWindow V ⟨16,6,2,1,12,5,20,6⟩)
    (j : EmptyWindow V ⟨16,7,3,1,12,8,31,7⟩)
    (s : EmptyWindow V ⟨16,4,2,4,15,4,67,4⟩)
    (q : EmptyWindow V ⟨16,4,1,3,16,3,86,1⟩)
    (z : EmptyWindow V ⟨16,5,2,2,13,4,37,5⟩) : a=6 := by
  have lo := M.lo
  have pay := M.pay
  have n := M.n
  by_cases u : a=5
  · subst a; exact (no_five_core M (by decide)).elim
  by_cases v : a=7
  · subst a; exact (seven_16 M j s q z).elim
  by_cases w : a=8
  · subst a; exact (eight_16 M h).elim
  by_contra eq
  have min : ∃ x ∈ X, deg G X x = 16 := by
    by_contra! high
    have b : X.card*17 ≤ mass G X := cnt_sum G X X 17 (fun x hx => by
      have := high x hx; have := M.mindeg hx; omega)
    omega
  have := M.not_first (by decide) (by omega) min
  omega

open Certificate

lemma Core.six_16 (M : Core G 16 X a) : a=6 :=
  force_six_16 M (fun _ _ _ _ h => tail16Elim h) (fun _ _ _ _ h => seven16Elim h)
    (fun _ _ _ _ h => full16Elim h) (fun _ _ _ _ h => thin16Elim h)
    (fun _ _ _ _ h => off16Elim h)


end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

lemma tight_other {color : {e : Sym2 V // ¬e.IsDiag} → Fin r}
    {c k : Fin r} (no : ¬Witness color) (hr : 3 ≤ r)
    (other : k ≠ c) (n : Y.card = r+t)
    (bound : mass (targetGraph color c)ᶜ Y < 2*(r-1)*t+2) :
    mass (targetGraph color k) Y = 2*t := by
  have lo (j : Fin r) (_ : j ∈ univ.erase c) :
      t ≤ ((targetGraph color j).induce (Y:Set V)).edgeFinset.card := by
    have h := caps_of_no_witness color j (by omega) no
    have z := floor_mass (G:=targetGraph color j) (X:=Y) (t:=r) (fun I _ => h.1 I) 1
    rw [mass_eq] at z
    omega
  have eq : 2 * ((targetGraph color c)ᶜ.induce (Y:Set V)).edgeFinset.card =
      mass (targetGraph color c)ᶜ Y := by
    rw [mass_eq]
    congr 2
    ext e
    simp
  have z := sum_le_sum lo
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,
    sum_other_colors] at z
  have lm : (r-1)*t = ((targetGraph color c)ᶜ.induce (Y:Set V)).edgeFinset.card := by
    rw [mul_assoc] at bound
    omega
  have q := sum_eq_sum_iff_of_le lo |>.mp (by
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,
      sum_other_colors,lm])
  rw [mass_eq,q k (mem_erase.mpr ⟨other,mem_univ _⟩)]

lemma deg_step (G : SimpleGraph V) (out : y ∉ Y) (x : V) :
    deg G (insert y Y) x = deg G Y x + if G.Adj x y then 1 else 0 := by
  unfold deg
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => out (mem_filter.mp h).1)]
  simp


lemma hit_exact {color : {e : Sym2 V // ¬e.IsDiag} → Fin r}
    {c k : Fin r} (no : ¬Witness color) (hr : 3 ≤ r)
    (other : k ≠ c) (gg : G=targetGraph color c)
    (n : A.card=r) (h : mass Gᶜ A < 8)
    (u : x ∉ A) (v : y ∉ A) (w : z ∉ A)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a1 : 3 ≤ deg G A x) (a2 : 3 ≤ deg G A y) (a3 : 3 ≤ deg G A z) :
    deg (targetGraph color k) A x + (if (targetGraph color k).Adj x y then 1 else 0)
      + (if (targetGraph color k).Adj x z then 1 else 0) = 1 := by
  subst G
  have e1 : z ∉ insert y A := by simp [yz.symm,w]
  have e2 : x ∉ insert z (insert y A) := by simp [xy,xz,u]
  have p := deg_compl (targetGraph color c) u
  have q := deg_compl (targetGraph color c) v
  have t := deg_compl (targetGraph color c) w
  have two : mass (targetGraph color c)ᶜ (insert z (insert y A)) < 2*(r-1)*2+2 := by
    rw [mass_insert _ e1,mass_insert _ v,deg_step _ v]
    split <;> omega
  have three : mass (targetGraph color c)ᶜ (insert x (insert z (insert y A))) < 2*(r-1)*3+2 := by
    rw [mass_insert _ e2,deg_step _ e1,deg_step _ v]
    split_ifs <;> omega
  have m := tight_other no hr other (by
    rw [card_insert_of_notMem e1,card_insert_of_notMem v,n]) two
  have l := tight_other no hr other (by
    rw [card_insert_of_notMem e2,card_insert_of_notMem e1,card_insert_of_notMem v,n]) three
  rw [mass_insert _ e2,m,deg_step _ e1,deg_step _ v] at l
  omega


lemma four_shared {w : V} (C : Palette G r) (n : A.card=r) (h : mass Gᶜ A < 8)
    (u : x ∉ A) (v : y ∉ A) (s : z ∉ A) (t : w ∉ A)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (a1 : 3 ≤ deg G A x) (a2 : 3 ≤ deg G A y) (a3 : 3 ≤ deg G A z) (a4 : 3 ≤ deg G A w)
    (ne : ¬G.Adj x y) : False := by
  obtain ⟨color,c,no,gg⟩ := C.realized
  let k := color ⟨s(x,y),fun d => xy (Sym2.mk_isDiag_iff.mp d)⟩
  have other : k ≠ c := fun e => ne (gg.symm ▸ (show (targetGraph color c).Adj x y from ⟨xy,e⟩))
  have adj : (targetGraph color k).Adj x y := ⟨xy,rfl⟩
  have p := hit_exact no C.hr other gg n h u v s xy xz yz a1 a2 a3
  have q := hit_exact no C.hr other gg n h u v t xy xw yw a1 a2 a4
  have l := hit_exact no C.hr other gg n h u s t xz xw zw a1 a3 a4
  rw [ite_eq_left adj] at p q
  omega


lemma Core.four_missing (M : Core G r X a) (h : 2*a+3 < r) : Few G X r 4 := by
  intro A ha n
  by_contra! bad
  obtain ⟨I,hi,z,b⟩ := M.avoid ha n.le
  have pair (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ I) (ne : x ≠ y) :
      deg G A x + deg G A y ≤ 6 := by
    have d : Disjoint A ({x,y}:Finset V) := by
      apply Finset.disjoint_right.mpr
      intro w hw
      rcases mem_insert.mp hw with rfl|m
      · exact (mem_sdiff.mp (hi hx)).2
      obtain rfl := mem_singleton.mp m
      exact (mem_sdiff.mp (hi hy)).2
    have v := M.pal.contacts d (d := 0) (by omega)
    simp only [cnt,sum_pair ne,card_insert_of_notMem (show x ∉ ({y}:Finset V) by simp [ne]),
      card_singleton,mul_zero] at v
    omega
  have each (x : V) (hx : x ∈ I) : deg G A x ≤ 4 := by
    have out := (mem_sdiff.mp (hi hx)).2
    have v := M.pal.small_mass (insert x A)
    rw [mass_insert _ out,card_insert_of_notMem out,n] at v
    have q := deg_compl G out
    rw [n] at q
    have hr := M.hr
    linarith only [bad,v,q,show r-1+1=r by omega]
  have cntI := M.cap.le_of_cover b.sub b.ind z
    (B := A) (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at cntI
  by_cases lo : ∀ v ∈ I, deg G A v ≤ 3
  · let L := I.filter fun v => 3 ≤ deg G A v
    have big : 3 < L.card := by
      have m := card_sdiff_add_card_eq_card (show L ⊆ I from filter_subset ..)
      have p := cnt_ub G L A 3 (fun v hv => lo _ (mem_filter.mp hv).1)
      have q := cnt_ub G (I \ L) A 2 (fun v hv => by
        obtain ⟨si,sl⟩ := mem_sdiff.mp hv
        exact Nat.le_of_not_gt fun e => sl (mem_filter.mpr ⟨si,e⟩))
      have e := cnt_sdiff (G:=G) (show L ⊆ I from filter_subset ..) A
      omega
    obtain ⟨x,hx,y,hy,z,hz,w,hw,xy,xz,xw,yz,yw,zw⟩ := three_lt_card.mp big
    obtain ⟨xi,px⟩ := mem_filter.mp hx
    obtain ⟨yi,py⟩ := mem_filter.mp hy
    obtain ⟨zi,pz⟩ := mem_filter.mp hz
    obtain ⟨wi,pw⟩ := mem_filter.mp hw
    exact four_shared M.pal n bad (mem_sdiff.mp (hi xi)).2 (mem_sdiff.mp (hi yi)).2
      (mem_sdiff.mp (hi zi)).2 (mem_sdiff.mp (hi wi)).2 xy xz xw yz yw zw
      px py pz pw (b.ind xi yi xy)
  push Not at lo
  obtain ⟨x,hx,g⟩ := lo
  have lim := cnt_ub G (I.erase x) A 2 (by
    intro y hy
    obtain ⟨ne,u⟩ := mem_erase.mp hy
    have := pair y u x hx ne
    omega)
  have e := cnt_erase G A hx
  have f := each x hx
  have q := card_erase_add_one hx
  omega


open Davis617
variable {J L W : Finset V} {u v w c : ℕ}

lemma touch_of_count (eq : 0 < cnt G A B) : ∃ x ∈ A, 0 < deg G B x := by
  by_contra! none
  have h := cnt_ub G A B 0 none
  omega

lemma triangle_exact (G : SimpleGraph V)
    (cover : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ J, G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) :
    A.card * (B.card * J.card) ≤ cnt G A B * J.card + cnt G A J * B.card + A.card * cnt G B J ∧
    (0 < cnt G A B → 0 < cnt G A J → 0 < cnt G B J →
      A.card * (B.card * J.card) < cnt G A B * J.card + cnt G A J * B.card + A.card * cnt G B J) := by
  have localBound (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
      J.card ≤ (if G.Adj x y then J.card else 0) + deg G J x + deg G J y := by
    by_cases adj : G.Adj x y
    · simp only [adj,↓reduceIte]; omega
    have sj : J ⊆ nbrs G J x ∪ nbrs G J y := by
      intro z hz
      rcases (cover x hx y hy z hz).resolve_left adj with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
    have h : J.card ≤ deg G J x + deg G J y := (card_le_card sj).trans (card_union_le ..)
    omega
  have w := sum_le_sum (s:=A) (fun x hx => sum_le_sum (localBound x hx))
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    ← mul_sum,← sum_mul] at w
  constructor
  · rw [mul_comm (cnt G A J)]; exact w
  intro e f g
  by_contra! bad
  have rows := sum_eq_sum_iff_of_le (s:=A) (fun x hx => sum_le_sum (localBound x hx)) |>.mp (by
    apply le_antisymm (sum_le_sum (fun x hx => sum_le_sum (localBound x hx)))
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,← mul_sum,← sum_mul]
    rw [mul_comm (cnt G A J)] at bad
    exact bad)
  have eq (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :=
    sum_eq_sum_iff_of_le (localBound x hx) |>.mp (rows x hx) y hy
  obtain ⟨x,hx,hit⟩ := touch_of_count e
  obtain ⟨y,hy⟩ := card_pos.mp hit
  obtain ⟨yb,xy⟩ := mem_filter.mp hy
  have p := eq x hx y yb
  rw [ite_eq_left xy] at p
  obtain ⟨u,hu,gu⟩ := touch_of_count f
  obtain ⟨v,hv,gv⟩ := touch_of_count g
  have q := eq u hu y yb
  have z := eq u hu v hv
  split_ifs at q z <;> omega

lemma pair_cross (C : Palette G r) (dis : Disjoint A B) (ca : G.IsClique (A:Set V))
    (cb : G.IsClique (B:Set V)) (oa : x ∉ A) (ob : x ∉ B)
    (p : A.card + a = r-1) (q : B.card + b = r-1)
    (prod : a*b=0) :
    cnt G A B ≤ deg Gᶜ A x + deg Gᶜ B x := by
  have bill := C.small_mass (insert x (A ∪ B))
  have out : x ∉ A ∪ B := fun h => (mem_union.mp h).elim oa ob
  rw [card_insert_of_notMem out,mass_insert _ out,deg_union _ dis,card_union_of_disjoint dis] at bill
  have m := mass_compl G (A ∪ B)
  rw [mass_union G dis,card_union_of_disjoint dis,symm_cnt] at m
  have e : r-1+1=r := by have := C.hr; omega
  linarith only [bill,m,prod,clique_mass ca,clique_mass cb,
    congrArg (fun z => z*(r-1)) e,congrArg (fun z => z*(r-1)) p,
    congrArg (fun z => z*B.card) p,congrArg (fun z => z*a) q]


structure Tri (a b c u v w : ℕ) : Prop where
  ab : u ≤ a+b
  ac : v ≤ a+c
  bc : w ≤ b+c
  cover : a*b*c ≤ u*c+v*b+w*a
  strict : 0<u → 0<v → 0<w → a*b*c < u*c+v*b+w*a

lemma tri_of_lists (cap : IndepCap G Y 2)
    (sa : nbrs Gᶜ A x ⊆ Y) (sb : nbrs Gᶜ B x ⊆ Y) (sc : nbrs Gᶜ J x ⊆ Y)
    (ab : Disjoint A B) (ac : Disjoint A J) (bc : Disjoint B J)
    (u : cnt G A B ≤ deg Gᶜ A x + deg Gᶜ B x)
    (v : cnt G A J ≤ deg Gᶜ A x + deg Gᶜ J x)
    (w : cnt G B J ≤ deg Gᶜ B x + deg Gᶜ J x) :
    Tri (deg Gᶜ A x) (deg Gᶜ B x) (deg Gᶜ J x) (cnt G A B) (cnt G A J) (cnt G B J) := by
  let T := nbrs Gᶜ A x
  let U := nbrs Gᶜ B x
  let W := nbrs Gᶜ J x
  have st : T ⊆ A := nbrs_sub ..
  have su : U ⊆ B := nbrs_sub ..
  have sw : W ⊆ J := nbrs_sub ..
  obtain ⟨e,f⟩ := triangle_exact G (A:=T) (B:=U) (J:=W) (fun _ ha _ hb _ hc =>
    two_obstruct cap (sa ha) (sb hb) (sc hc)
      (fun r => disjoint_left.mp ab (st ha) (r.symm ▸ su hb))
      (fun r => disjoint_left.mp ac (st ha) (r.symm ▸ sw hc))
      (fun r => disjoint_left.mp bc (su hb) (r.symm ▸ sw hc)))
  have h₁ := cnt_mono G st su
  have h₂ := cnt_mono G st sw
  have h₃ := cnt_mono G su sw
  rw [← mul_assoc,mul_comm T.card (cnt G U W)] at e
  have l := Nat.mul_le_mul_right W.card h₁
  have m := Nat.mul_le_mul_right U.card h₂
  have n := Nat.mul_le_mul_right T.card h₃
  refine ⟨u,v,w,e.trans (add_le_add (add_le_add l m) n),?_⟩
  change 0 < cnt G A B → 0 < cnt G A J → 0 < cnt G B J →
    T.card*U.card*W.card < cnt G A B*W.card + cnt G A J*U.card + cnt G B J*T.card
  intro h i j
  by_contra! le
  have sz : 0 < T.card*U.card*W.card := by
    by_contra! zero
    change cnt G A B ≤ T.card+U.card at u
    have ht : T.card = 0 := by
      by_contra! ne
      have := Nat.mul_pos j (Nat.pos_of_ne_zero ne)
      omega
    have := Nat.mul_pos i (show 0 < U.card by omega)
    omega
  have a : 0 < cnt G T U := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at e
    have pos := Nat.mul_pos h (Nat.pos_of_mul_pos_left sz)
    omega
  have b : 0 < cnt G T W := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at e
    have pos := Nat.mul_pos i (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right sz))
    omega
  have c : 0 < cnt G U W := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at e
    have pos := Nat.mul_pos j (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right sz))
    omega
  have p := f a b c
  rw [← mul_assoc,mul_comm T.card (cnt G U W)] at p
  omega

lemma Tri.not_large (t : Tri a b c u v w) (x : 6 ≤ a) (y : 6 ≤ b) (z : 6 ≤ c) :
    False := by
  have estimate (i j k h : ℕ) (l : 6 ≤ i) (m : 6 ≤ j) (n : h ≤ i+j) :
      3*(h*k) ≤ i*j*k := by
    have r : 3*h ≤ i*j := by
      nlinarith only [n,Nat.mul_le_mul_left i m,Nat.mul_le_mul_left j l]
    linarith only [Nat.mul_le_mul_right k r]
  have i := estimate a b c u x y t.ab
  have j : 3*(v*b) ≤ a*b*c := by
    rw [mul_right_comm a b c]; exact estimate _ _ _ _ x z t.ac
  have k : 3*(w*a) ≤ a*b*c := by
    rw [mul_comm a b, mul_right_comm]; exact estimate _ _ _ _ y z t.bc
  have p : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h := t.cover
  apply (t.strict ?_ ?_ ?_).not_ge <;> first | omega | (by_contra! eq; rw [Nat.eq_zero_of_le_zero eq, zero_mul] at h; omega)

lemma Tri.flip (t : Tri a b c u v w) : Tri b a c u w v := by
  refine ⟨by rw [add_comm]; exact t.ab,t.bc,t.ac,?_,?_⟩
  · linarith only [t.cover]
  intro i j k
  linarith only [t.strict i k j]

lemma Tri.back (t : Tri a b c u v w) : Tri a c b v u w := by
  refine ⟨t.ac,t.ab,by rw [add_comm]; exact t.bc,?_,?_⟩
  · linarith only [t.cover]
  intro i j k
  linarith only [t.strict j i k]

lemma Tri.sorted (t : Tri a b c u v w) (x : 4 ≤ a) (y : a ≤ b) (z : b ≤ c) :
    2*(a+b+c) ≤ u+v+w+8 := by
  have f : 3*b+a ≤ a*b := by
    nlinarith only [x,y,Nat.mul_le_mul_right b x]
  have g : 2*a+4*b ≤ a*b+8 := by
    nlinarith only [Nat.mul_le_mul (show 2 ≤ b by omega) x,x,y,
      Nat.mul_le_mul_left (b-2) x,congrArg (fun z => z*a) (show b-2+2=b by omega)]
  apply le_of_mul_le_mul_left _ (show 0<b by omega)
  linarith only [t.cover,Nat.mul_le_mul_left w y,Nat.mul_le_mul_left (c-b) t.ab,
    Nat.mul_le_mul_left (c-b) f, Nat.mul_le_mul_left b g,
    congrArg (fun z => z*u) (Nat.sub_add_cancel z),
    congrArg (fun z => z*a*b) (Nat.sub_add_cancel z),
    congrArg (fun z => z*b) (Nat.sub_add_cancel z),
    congrArg (fun z => z*a) (Nat.sub_add_cancel z)]

lemma Tri.cross (t : Tri a b c u v w) (x : 4 ≤ a) (y : 4 ≤ b) (z : 4 ≤ c) :
    2*(a+b+c) ≤ u+v+w+8 := by
  rcases le_total a b with h|h
  · rcases le_total b c with e|e
    · exact t.sorted x h e
    rcases le_total a c with g|g
    · have := t.back.sorted x g e; omega
    have := t.back.flip.sorted z g h; omega
  rcases le_total a c with e|e
  · have := t.flip.sorted y h e; omega
  rcases le_total b c with g|g
  · have := t.flip.back.sorted y g e; omega
  have := t.flip.back.flip.sorted z g h; omega


lemma tri_cap (cap : IndepCap G Y 3) (hx : x ∈ Y)
    (sa : A ⊆ Y) (sb : B ⊆ Y) (sc : J ⊆ Y)
    (ab : Disjoint A B) (ac : Disjoint A J) (bc : Disjoint B J)
    (u : cnt G A B ≤ deg Gᶜ A x + deg Gᶜ B x)
    (v : cnt G A J ≤ deg Gᶜ A x + deg Gᶜ J x)
    (w : cnt G B J ≤ deg Gᶜ B x + deg Gᶜ J x) :
    Tri (deg Gᶜ A x) (deg Gᶜ B x) (deg Gᶜ J x) (cnt G A B) (cnt G A J) (cnt G B J) := by
  have f (L : Finset V) (l : L ⊆ Y) : nbrs Gᶜ L x ⊆ Y \ block G Y x := by
    intro z hz
    obtain ⟨ne,o⟩ := nbrs_adj hz
    exact mem_sdiff.mpr ⟨l (nbrs_sub _ _ _ hz),fun b =>
      (mem_insert.mp b).elim ne.symm (fun h => o (mem_filter.mp h).2)⟩
  exact tri_of_lists (cap.delete_block hx) (f _ sa) (f _ sb) (f _ sc) ab ac bc u v w

lemma Base.tri {k : V} (C : Palette G r) (cl : CliqueCap G X (r-1)) (H : Base G X I)
    (hx : x ∈ exterior G X I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (p : Davis617.support G I x = {i,j,k}) (small : totalDef G X I r ≤ 1) :
    Tri (rowMiss G X I x i) (rowMiss G X I x j) (rowMiss G X I x k)
      (cnt G (row G X I i) (row G X I j))
      (cnt G (row G X I i) (row G X I k))
      (cnt G (row G X I j) (row G X I k)) := by
  let S := Davis617.support G I x
  let Y := restrictRows G X I S
  have sub : S ⊆ I := filter_subset ..
  have cap : IndepCap G Y 3 := by
    have u := H.induced sub
    rwa [show S.card=3 by unfold S; rw [p]; simp [ij,ik,jk]] at u
  have h (v : V) (hv : v ∈ S) : row G X I v ⊆ Y := by
    intro y hy
    obtain ⟨f,g⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨f,g.subset.trans (singleton_subset_iff.mpr hv)⟩
  have li : i ∈ S := by unfold S; rw [p]; simp
  have lj : j ∈ S := by unfold S; rw [p]; simp
  have lk : k ∈ S := by unfold S; rw [p]; simp
  have bill (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) (n : u ≠ v) :
      cnt G (row G X I u) (row G X I v) ≤ rowMiss G X I x u + rowMiss G X I x v := by
    apply pair_cross C (row_disjoint _ _ _ n) (H.row_cl (sub hu)) (H.row_cl (sub hv))
      (disjoint_right.mp (outside_disj ..) hx) (disjoint_right.mp (outside_disj ..) hx)
      (deficit_eq cl H (sub hu)) (deficit_eq cl H (sub hv))
    have l := sum_le_sum_of_subset (f:=deficit G X I r) (show ({u,v}:Finset V) ⊆ I by
      exact insert_subset_iff.mpr ⟨sub hu,singleton_subset_iff.mpr (sub hv)⟩)
    rw [sum_pair n] at l
    unfold totalDef at small
    rw [Nat.mul_eq_zero]
    omega
  exact tri_cap cap (mem_filter.mpr ⟨outside_sub _ _ _ hx,Subset.rfl⟩)
    (h _ li) (h _ lj) (h _ lk) (row_disjoint _ _ _ ij) (row_disjoint _ _ _ ik)
      (row_disjoint _ _ _ jk) (bill _ li _ lj ij) (bill _ li _ lk ik) (bill _ lj _ lk jk)

def third (r B : ℕ) := if B ≤ 1 then 5 else threeLimit r B

lemma Selection.sharp {F : V → V} (S : Selection G X I F r)
    (hi : x ∈ allot G X I F i) : rowMiss G X I x i ≤ third r (totalDef G X I r) := by
  unfold third
  split
  · rename_i small
    obtain ⟨hx,n,rfl⟩ := mem_filter.mp hi
    have a := outside_sub _ _ _ hx
    have m := (mem_filter.mp hx).2
    by_cases w : (Davis617.support G I x).card=2
    · have b := (S.both a w).1
      unfold threshold twoLimit at b
      split at b
      · omega
      rename_i e
      have l : deficit G X I r (F x) = 0 := by omega
      simp [l] at b
      omega
    obtain ⟨u,v,k,uv,uk,vk,p⟩ := card_eq_three.mp (show (Davis617.support G I x).card = 3 by omega)
    have t := S.base.tri S.pal S.cl hx uv uk vk p small
    by_contra! no
    refine t.not_large (no.trans_le (S.pick.best x a u ?_))
      (no.trans_le (S.pick.best x a v ?_)) (no.trans_le (S.pick.best x a k ?_)) <;> rw [p] <;> simp
  exact S.threshold_max hi


end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

def quota (r b n : ℕ) := max (if n=b+1 then 4 else 0) ((r-1)*(n-(b+1)))

abbrev prefixOK (r b n F : ℕ) : Prop :=
  n+2*quota r b n+2*(n-6) ≤ n^2+2*F

def gapFee (r K b n F : ℕ) :=
  ((quota r b n-F)*K+(n-2))/(n-1)-F

abbrev Entry.exactFit (v : Entry) (D : Window) (T U : ℕ) : Prop :=
  v.legal D.r T U ∧
  (D.s=3 → v.b=1 → T=1 → v.z=0) ∧
  prefixOK D.r v.b v.z 0 ∧
  prefixOK D.r v.b v.h (v.h-v.z) ∧
  prefixOK D.r v.b v.m (v.h-v.z+(v.m-v.h)*T) ∧
  prefixOK D.r v.b v.k (v.h-v.z+(v.m-v.h)*T+(v.k-v.m)*U)

def Entry.gap (v : Entry) (r w T U : ℕ) :=
  let C := gapFee r (w-v.b) v.b
  let h := v.h-v.z
  let m := h+(v.m-v.h)*T
  max (max (C v.z 0) (C v.h h)) (max (C v.m m) (C v.k (m+(v.k-v.m)*U)))

def visitFee (q D a t : ℕ) := min (q-a-D/a) (q-t-D/t)

def Entry.hit (v : Entry) (w T U D : ℕ) :=
  let f := visitFee (w-v.b-v.e) D
  (v.h-v.z)*f 1 1 + (v.m-v.h)*f 2 T + (v.k-v.m)*f (T+1) U

def cheapest (n z : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec z (fun j recVal => min recVal (f j)) n

lemma cheapest_le {n i z : ℕ} {f : ℕ → ℕ} (h : i < n) :
    cheapest n z f ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change min (cheapest n z f) (f n) ≤ _
    by_cases eq : i=n
    · rw [eq]; exact min_le_right ..
    exact le_trans (min_le_left ..) (ih (by omega))

lemma cheapest_cap {n z : ℕ} {f : ℕ → ℕ} : cheapest n z f ≤ z := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (min_le_left ..) ih

def Entry.fee (v : Entry) (D : Window) (T U : ℕ) :=
  let Z := v.gap D.r D.w T U
  max (v.floor D.w T U)
    (cheapest 16 (16+Z) fun d => d+max Z (v.hit D.w T U d))

def Entry.price (v : Entry) (D : Window) (B p : ℕ) :=
  v.fee D (twoLimit v.b B p) (third D.r B)

structure Hard (D : Window) (I : Finset V) (R : V → Entry) (B p : ℕ) : Prop extends
    Feasible D I R B p where
  fit : ∀ i ∈ I, (R i).exactFit D (twoLimit (R i).b B p) (third D.r B)
  amount : (∑ i ∈ I, (prepaid D (R i).b (R i).e + (R i).price D B p)) ≤ D.S
  thick : D.h+1=D.s → 0<B

namespace Advanced
open Certificate
variable {D : Window} {R : V → Entry} {p n u w k m b e T U : ℕ}

def profit (D : Window) (L : Rate) (v : Entry) (T U : ℕ) : ℕ :=
  L.gain*(v.m+v.k)+L.small*v.h - (L.slots*v.k+L.cost*v.fee D T U)

lemma cheaper (D : Window) (v : Entry) (L : Rate) (T U : ℕ) :
    profit D L v T U ≤ Certificate.profit D L v T U := by
  unfold profit Certificate.profit
  exact Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.mul_le_mul_left L.cost
    (show v.floor D.w T U ≤ v.fee D T U from le_max_left _ _)) _) _

def checkLine (D : Window) (L : Rate) (b e T U cap : ℕ) : Bool :=
  every (incident D b e + 1) fun k =>
  every (k+1) fun m =>
  every (m+1) fun h =>
  every (h+1) fun z =>
    let v : Entry := ⟨e,b,z,h,m,k⟩
    if v.exactFit D T U then
      if Certificate.profit D L v T U ≤ cap then true else decide (profit D L v T U ≤ cap)
    else true

lemma checkLine_ok {L : Rate} (v : Entry) (ok : checkLine D L v.b v.e T U n = true)
    (legal : v.exactFit D T U) (limit : v.k ≤ incident D v.b v.e) :
    profit D L v T U ≤ n := by
  have pk := every_spec ok (Nat.lt_succ_of_le limit)
  have pm := every_spec pk (Nat.lt_succ_of_le legal.1.2.2.1)
  have ph := every_spec pm (Nat.lt_succ_of_le legal.1.2.1)
  have pz := every_spec ph (Nat.lt_succ_of_le legal.1.1)
  change (if v.exactFit D T U then
    if Certificate.profit D L v T U ≤ n then true else decide (profit D L v T U ≤ n)
    else true) = true at pz
  rw [ite_eq_left legal] at pz
  split at pz
  · exact (cheaper ..).trans (by assumption)
  exact of_decide_eq_true pz

def checkChart (D : Window) (g : Grid) (c : Chart) : Bool :=
  every (g.bmax+1) fun b =>
  every (D.u+1) fun e =>
  every g.tmax fun x =>
  every g.ulen fun y =>
    let T := 1+x
    let U := g.ustart+y
    let n := rawValue D g c b e T U
    if n = 0 then true else checkLine D c.L b e T U (n-1)

variable {g : Grid} {c : Chart}

theorem chart_ok (v : Entry) (ok : checkChart D g c = true)
    (legal : v.exactFit D T U) (limit : v.k ≤ incident D v.b v.e) :
    profit D c.L v T U ≤ value D g c v.b v.e T U := by
  have trivial := (cheaper D v c.L T U).trans (plain_ok v legal.1 limit)
  unfold value
  split
  · rename_i inside
    obtain ⟨hb,he,ht,ht',hu,hu'⟩ := inside
    have d := every_spec ok (Nat.lt_succ_of_le hb)
    have z := every_spec d (Nat.lt_succ_of_le he)
    have a := every_spec z (show T-1 < g.tmax by omega)
    have y := every_spec a (show U-g.ustart < g.ulen by omega)
    dsimp only at y ⊢
    rw [show 1+(T-1)=T by omega,show g.ustart+(U-g.ustart)=U by omega] at y
    split
    · exact trivial
    rename_i ne
    rw [ite_eq_right ne] at y
    exact checkLine_ok v y legal limit
  exact trivial

def wins (D : Window) (g : Grid) (l : Rows) (c : Chart) : Bool :=
  let B := bsum l
  let p := psum l
  let M := D.h+B
  let T := gather l (incident D)
  let K := gather l (zerosAt D)
  let rest := D.S-gather l (prepaid D)
  let val := gather l (fun b e => value D g c b e (twoLimit b B p) (third D.r B))
  decide (val + c.L.slots*M + c.L.cost*rest <
    c.L.gain*(4*M-T)+c.L.small*(K+6*M-3*T))

def checkProfile (D : Window) (g : Grid) (charts : List Chart) (l : Rows) : Bool :=
  let M := D.h+bsum l
  let T := gather l (incident D)
  let K := gather l (zerosAt D)
  if (D.h+1=D.s → 0<bsum l) ∧ 2*M ≤ T ∧ K+3*M ≤ 2*T ∧ gather l (prepaid D) ≤ D.S ∧
      gather l (fun _ e => zeron e) ≤ D.low ∧ gather l (aboveLimit D M) = 0 then
    charts.any (wins D g l)
  else true

variable {B : ℕ} {l : Rows} {charts : List Chart}

lemma aggregate (H : Hard D I R B p) (ok : checkChart D g c = true) :
    c.L.gain * ((∑ i ∈ I, (R i).m)+(∑ i ∈ I, (R i).k)) +
      c.L.small * (∑ i ∈ I, (R i).h) ≤
    (∑ i ∈ I, value D g c (R i).b (R i).e (twoLimit (R i).b B p) (third D.r B)) +
      c.L.slots * (∑ i ∈ I, (R i).k) + c.L.cost * (∑ i ∈ I, (R i).price D B p) := by
  have w := sum_le_sum (s:=I) (fun i hi =>
    Nat.sub_le_iff_le_add.mp (chart_ok (R i) ok (H.fit i hi) (H.slots i hi)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at w
  simp only [sum_add_distrib,← mul_sum] at w
  unfold Entry.price
  linarith only [w]

lemma wins_false (H : Hard D I R B p) (rep : Represents l I R)
    (ok : checkChart D g c = true) (win : wins D g l c = true) : False := by
  unfold wins bsum psum at win
  dsimp only at win
  rw [rep (fun b _ => b),H.total,rep (fun b _ => posPart b),H.pos,
    rep (incident D),rep (zerosAt D),rep (prepaid D),rep] at win
  have z := of_decide_eq_true win
  obtain ⟨_,_,h,m,k⟩ := H.counts
  have cst := H.amount
  rw [sum_add_distrib] at cst
  have a := Nat.mul_le_mul_left c.L.gain (Nat.sub_le_iff_le_add.mpr m)
  have b := Nat.mul_le_mul_left c.L.small (Nat.sub_le_iff_le_add.mpr h)
  have d := Nat.mul_le_mul_left c.L.cost (show (∑ i ∈ I, (R i).price D B p) ≤
    D.S - ∑ i ∈ I, prepaid D (R i).b (R i).e by omega)
  linarith only [a,b,z,d,Nat.mul_le_mul_left c.L.slots k,aggregate H ok]

lemma checkProfile_false (H : Hard D I R B p) (rep : Represents l I R)
    (checked : charts.all (checkChart D g) = true)
    (test : checkProfile D g charts l = true) : False := by
  unfold checkProfile at test
  dsimp only at test
  have pos : D.h+1=D.s → 0<bsum l := by
    unfold bsum
    rw [rep,H.total]
    exact H.thick
  rw [ite_eq_left (And.intro pos (Feasible_sums H.toFeasible rep))] at test
  obtain ⟨c,hc,w⟩ := List.any_eq_true.mp test
  exact wins_false H rep (List.all_eq_true.mp checked _ hc) w

def walk (D : Window) (g : Grid) (charts : List Chart) :
    ℕ → ℕ → ℕ → ℕ → Rows → Bool
  | 0, _, _, _, entries => checkProfile D g charts entries
  | n+1, B, E, lo, entries =>
    every (B+1) fun b =>
    every (min D.u E+1) fun e =>
      if lo ≤ code D b e then
        walk D g charts n (B-b) (E-e) (code D b e) ((b,e)::entries)
      else true

lemma walk_false (H : Hard D I R B p) (checked : charts.all (checkChart D g) = true)
    (J : Finset V) (sub : J ⊆ I) {bmax emax lo : ℕ}
    (size : J.card=n)
    (bs : (∑ i ∈ J, (R i).b) ≤ bmax) (es : (∑ i ∈ J, (R i).e) ≤ emax)
    (low : ∀ i ∈ J, lo ≤ code D (R i).b (R i).e)
    (spent : ∀ f : ℕ → ℕ → ℕ,
      gather l f + (∑ i ∈ J, f (R i).b (R i).e) = ∑ i ∈ I, f (R i).b (R i).e)
    (ok : walk D g charts n bmax emax lo l = true) : False := by
  induction n generalizing J bmax emax lo l with
  | zero =>
    have emp := card_eq_zero.mp size
    subst J
    exact checkProfile_false H (l:=l) (fun f => by simpa using spent f) checked ok
  | succ n ih =>
    obtain ⟨i,hi,best⟩ := J.exists_min_image (fun v => code D (R v).b (R v).e)
      (card_pos.mp (by omega))
    have b := sum_erase_add J (fun v => (R v).b) hi
    have e := sum_erase_add J (fun v => (R v).e) hi
    have top := H.rangeE i (sub hi)
    rw [walk] at ok
    have h := every_spec ok (show (R i).b < bmax+1 by omega)
    have y := every_spec h (show (R i).e < min D.u emax+1 by omega)
    rw [ite_eq_left (low i hi)] at y
    refine ih (J.erase i) ((erase_subset ..).trans sub)
      (by have := card_erase_add_one hi; omega) (by omega) (by omega)
      (fun _ hv => best _ (mem_of_mem_erase hv)) ?_ y
    intro f
    have a := spent f
    rw [← sum_erase_add J _ hi] at a
    simp only [gather,List.map_cons,List.sum_cons] at *
    omega

def allProfiles (D : Window) (g : Grid) (charts : List Chart) (E : ℕ) :=
  walk D g charts D.s (D.s*D.c+E-2*D.h) E 0 []

theorem eliminate {E : ℕ} (checked : charts.all (checkChart D g) = true)
    (test : allProfiles D g charts E = true)
    (H : Hard D I R B p) (es : (∑ i ∈ I, (R i).e) ≤ E) : False := by
  have bs : (∑ i ∈ I, (R i).b) ≤ D.s*D.c+E-2*D.h := by
    have d := H.counts.1
    unfold incident at d
    rw [sum_add_distrib,sum_add_distrib,H.total,sum_const,smul_eq_mul,H.size] at d
    rw [H.total]
    omega
  exact walk_false H checked I Subset.rfl H.size bs es
    (fun _ _ => Nat.zero_le _) (fun f => by simp [gather]) test

theorem automatic (valid : D.u < D.r-1) (checked : charts.all (checkChart D g) = true)
    (test : allProfiles D g charts (eBudget D) = true)
    (H : Hard D I R B p) : False :=
  eliminate checked test H (bounds H.toFeasible valid).2


open Certificate (eBudget Grid Chart)

def dtightThree : Window := ⟨16,3,2,1,13,2,30,3⟩
def gtightThree : Grid := ⟨4,3,5,3⟩
def ctightThree_0 : Chart := ⟨⟨11,2,5,1⟩, 0x4c0d433070000000000000000000c4310601600c000006100000000000000000000000000000000000000000000000000000000bc2f058140040100000000470002e0000000000000000000000000000000000000000000000000000000004010000000000000000000a00000⟩
def ctightThree_1 : Chart := ⟨⟨2,0,0,1⟩, 0x340002400014050000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def tightThreePrices : List Chart := [ctightThree_0, ctightThree_1]

theorem tightThreeCheck : tightThreePrices.all (checkChart dtightThree gtightThree) = true := by decide +kernel

theorem tightThreeRows : allProfiles dtightThree gtightThree tightThreePrices (eBudget dtightThree) = true := by decide +kernel

theorem tightThreeElim (H : Hard dtightThree I R B p) : False :=
  automatic (by decide) tightThreeCheck tightThreeRows H

def dtightOff : Window := ⟨16,4,2,2,14,3,49,4⟩
def gtightOff : Grid := ⟨5,4,5,3⟩
def ctightOff_0 : Chart := ⟨⟨8,2,2,1⟩, 0x15c501103e0ec2b0a427054150540000000000000000000000000000002a09c26054130440300401000690000014c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260942504c1104401004010000000000000000003a0e40009424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100401000000000000000000000000000000000110440000000⟩
def ctightOff_1 : Chart := ⟨⟨12,0,3,1⟩, 0x781c0680000c0200000000000000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003008010000000000000000000000000000000001805c0000000⟩
def ctightOff_2 : Chart := ⟨⟨11,2,8,2⟩, 0x5b000000fc0000023000000000000000000001ac000004e000000cc000002108400044110440000000000000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def ctightOff_3 : Chart := ⟨⟨9,2,7,1⟩, 0xb80000000000000000003c0000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def tightOffPrices : List Chart := [ctightOff_0, ctightOff_1, ctightOff_2, ctightOff_3]

theorem tightOffCheck : tightOffPrices.all (checkChart dtightOff gtightOff) = true := by decide +kernel

theorem tightOffRows : allProfiles dtightOff gtightOff tightOffPrices (eBudget dtightOff) = true := by decide +kernel

theorem tightOffElim (H : Hard dtightOff I R B p) : False :=
  automatic (by decide) tightOffCheck tightOffRows H

def dtightFour : Window := ⟨16,4,3,1,13,4,25,4⟩
def gtightFour : Grid := ⟨6,4,5,3⟩
def ctightFour_0 : Chart := ⟨⟨7,4,1,1⟩, 0x19400134000b8000000000000000001e8001845911c420b02a0581600000000000000000000000000b0290581400c01254001e40018459000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a42805012004010000000000000001003f0a428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000481200401⟩
def ctightFour_1 : Chart := ⟨⟨7,0,0,1⟩, 0x1⟩
def tightFourPrices : List Chart := [ctightFour_0, ctightFour_1]

theorem tightFourCheck : tightFourPrices.all (checkChart dtightFour gtightFour) = true := by decide +kernel

theorem tightFourRows : allProfiles dtightFour gtightFour tightFourPrices (eBudget dtightFour) = true := by decide +kernel

theorem tightFourElim (H : Hard dtightFour I R B p) : False :=
  automatic (by decide) tightFourCheck tightFourRows H

def dtightFive : Window := ⟨16,5,3,1,12,5,24,5⟩
def gtightFive : Grid := ⟨6,4,5,3⟩
def ctightFive_0 : Chart := ⟨⟨5,2,0,1⟩, 0x1740012c430ec320942000000000001ac001645111c400d42f0881f0440f00000000000000000000000000881f0440f00c011a0001540011840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000741b03c0d004010000000000000000b82c0741b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000340d00401⟩
def tightFivePrices : List Chart := [ctightFive_0]

theorem tightFiveCheck : tightFivePrices.all (checkChart dtightFive gtightFive) = true := by decide +kernel

theorem tightFiveRows : allProfiles dtightFive gtightFive tightFivePrices (eBudget dtightFive) = true := by decide +kernel

theorem tightFiveElim (H : Hard dtightFive I R B p) : False :=
  automatic (by decide) tightFiveCheck tightFiveRows H

end Advanced
end
end Local617
end Bounty
