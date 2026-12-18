import Mathlib
import Conjectures.Erdos.P617.Part001
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d : ℕ} {x y : V}
open Davis617
variable {a b : ℕ} {i j z x : V}
lemma visit_bill (C : Palette G r) (X : Finset V) (i : V)
    (cl : G.IsClique (A:Set V)) (p : A.card + b = r-1) (t u : ℕ) (h : t ≤ u) :
    let k := (visits G X A i t).card
    let m := (visits G X A i u).card
    2*(r-1)*m + m + 2*k*u ≤ 2*(r-1)*(b+1) + m^2 + 2*m*u + 2*k*t := by
  let K := visits G X A i t
  let M := visits G X A i u
  have d : Disjoint A M := Finset.disjoint_right.mpr fun _ hz =>
    (mem_sdiff.mp (mem_filter.mp hz).1).2
  have l : K ⊆ M := visits_mono _ _ _ _ h
  have b1 := small_bill C cl d p
  have b2 := cnt_ub Gᶜ K A t fun _ hv => (mem_filter.mp hv).2.2
  have b3 := cnt_ub Gᶜ (M \ K) A u fun _ hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.2
  have b4 := cnt_sdiff (G := Gᶜ) l A
  have b5 := card_sdiff_add_card_eq_card l
  dsimp only
  change 2*(r-1)*M.card + M.card + 2*K.card*u ≤
    2*(r-1)*(b+1) + M.card^2 + 2*M.card*u + 2*K.card*t
  linarith only [b1,b2,b3,b4,congrArg (fun z => z*u) b5]

lemma visit_arithmetic {m k : ℕ} (hr : 11 ≤ r) (h : k ≤ m) (l : m ≤ b+3)
    (z : b=0 → k=0)
    (bill : 2*(r-1)*m + m + 2*k*4 ≤ 2*(r-1)*(b+1) + m^2 + 2*m*4 + 2*k*1) :
    k+m ≤ 4*b+1 := by
  by_contra! bad
  have hb : b ≤ 2 := by omega
  have hm : b+1 ≤ m := by omega
  have pull : 20*m + m + 8*k ≤ 20*(b+1) + m^2+8*m+2*k := by
    have w := Nat.mul_le_mul_left (r-1-10) hm
    have e : r-1-10+10=r-1 := by omega
    linarith only [w, bill, congrArg (fun a => a*m) e, congrArg (fun a => a*(b+1)) e]
  have d : m ≤ 5 := by omega
  interval_cases m <;> omega

lemma row_charges (M : Core G r X a) (hr : 11 ≤ r) (ha : 2*a < r)
    (sub : A ⊆ X) (hi : i ∈ A) (cl : G.IsClique (A:Set V)) (di : deg G X i ≤ r+1) :
    4*A.card+(visits G X A i 1).card+(visits G X A i 4).card ≤ 4*(r-1)+1 := by
  have q := M.cl A sub cl
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le q
  have l := visit_bound sub hi cl 4
  have z (zero : b=0) : (visits G X A i 1).card = 0 := by
    by_contra h
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨m,_,one⟩ := mem_filter.mp hx
    obtain ⟨u,p⟩ := mem_sdiff.mp m
    have e := M.minor_free ha (insert_subset_iff.mpr ⟨u,sub⟩) (by
      rw [card_insert_of_notMem p]; omega)
    have g : mass Gᶜ A = 0 := indep_mass (by simpa)
    rw [mass_insert Gᶜ p,g] at e
    omega
  have b1 := visit_arithmetic hr (card_le_card (visits_mono G X A i (by decide : 1 ≤ 4)))
    (by omega : (visits G X A i 4).card ≤ b+3) z
    (visit_bill M.pal X i cl hb.symm 1 4 (by decide))
  omega

def solo (G : SimpleGraph V) (X I : Finset V) (x : V) : ℕ :=
  ∑ i ∈ I, if x ∈ row G X I i then 1 else 0

def charge (G : SimpleGraph V) (X I : Finset V) (x i : V) (t : ℕ) : ℕ :=
  if x ∈ visits G X (row G X I i) i t then 1 else 0

def fee (G : SimpleGraph V) (X I : Finset V) (x i : V) : ℕ :=
  charge G X I x i 1 + charge G X I x i 4

lemma solo_total (G : SimpleGraph V) (X I : Finset V) :
    ∑ x ∈ X, solo G X I x = ∑ i ∈ I, (row G X I i).card := by
  unfold solo
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp only [sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr (row_sub G X I i)]

lemma support_total (G : SimpleGraph V) (X I : Finset V) (sub : I ⊆ X) :
    ∑ x ∈ X, (Davis617.support G I x).card = ∑ i ∈ I, (deg G X i + 1) := by
  have eq (x : V) : (Davis617.support G I x).card =
      ∑ i ∈ I, if touch G i x then 1 else 0 := by simp [Davis617.support]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have n : X.filter (touch G i) = block G X i := by
    ext x
    simp only [mem_filter,touch,block,mem_insert]
    by_cases e : i = x
    · subst x; simp [sub hi]
    · simp [e,Ne.symm e]
  rw [sum_boole,n,block_card,Nat.cast_id]

lemma charges_total (G : SimpleGraph V) (X I : Finset V) :
    ∑ x ∈ X, ∑ i ∈ I, fee G X I x i =
      ∑ i ∈ I, ((visits G X (row G X I i) i 1).card+(visits G X (row G X I i) i 4).card) := by
  have eq (i : V) (t : ℕ) :
      ∑ x ∈ X, charge G X I x i t = (visits G X (row G X I i) i t).card := by
    have sub : visits G X (row G X I i) i t ⊆ X := (filter_subset ..).trans sdiff_subset
    simp only [charge,sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr sub]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp only [fee,sum_add_distrib,eq]

lemma Base.solo_pos (_B : Base G X I) (hx : x ∈ X)
    (one : (Davis617.support G I x).card = 1) : 1 ≤ solo G X I x := by
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have mem : i ∈ I := (mem_filter.mp
    (show i ∈ Davis617.support G I x by rw [hi]; simp)).1
  have solo' : x ∈ row G X I i := mem_filter.mpr ⟨hx,hi⟩
  have bound := single_le_sum (s := I)
    (f := fun j => if x ∈ row G X I j then 1 else (0:ℕ)) (fun _ _ => Nat.zero_le _) mem
  simpa [solo,solo'] using bound

lemma row_total (B : Base G X I) :
    2*X.card ≤ (∑ i ∈ I, (row G X I i).card) + (∑ i ∈ I, (deg G X i+1)) := by
  have l (x : V) (hx : x ∈ X) : 2 ≤ solo G X I x + (Davis617.support G I x).card := by
    have u := B.nbr hx
    have v := B.solo_pos hx
    by_cases h : (Davis617.support G I x).card = 1
    · have := v h; omega
    omega
  have b := sum_le_sum l
  rw [sum_add_distrib,solo_total,support_total _ _ _ B.sub,sum_const,smul_eq_mul] at b
  rwa [mul_comm]

lemma double_deficit (M : Core G r X a) (B : Base G X I) (sz : I.card = a)
    (u : ∀ i ∈ I, deg G X i ≤ r+1) (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {d e : ℕ} (p : (row G X I i).card+d = r-1) (q : (row G X I j).card+e = r-1) :
    d+e+2 ≤ a := by
  have l := row_total B
  have r1 := sum_le_sum (s := I) (fun i h => show deg G X i+1 ≤ r+2 by have := u _ h; omega)
  rw [sum_const,smul_eq_mul,sz] at r1
  have z : ∑ i ∈ I, (row G X I i).card ≤
      (a-2)*(r-1) + (row G X I i).card + (row G X I j).card := by
    have d' := mem_erase.mpr ⟨ne,hi⟩
    have w := sum_le_sum (s := (I.erase j).erase i)
      (fun v hv => M.cl _ (row_sub G X I v)
        (B.row_cl (mem_of_mem_erase (mem_of_mem_erase hv))))
    rw [sum_const,smul_eq_mul,card_erase_of_mem d',card_erase_of_mem hj,sz] at w
    rw [← sum_erase_add I _ hj,← sum_erase_add (I.erase j) _ d']
    exact Nat.add_le_add_right (Nat.add_le_add_right w _) _
  have h := M.lo
  have hr := M.hr
  rw [M.n] at l
  have a' : a-2+2=a := by omega
  have r' : r-1+1=r := by omega
  linarith only [p,q,l,z,r1,congrArg (fun w => w*(r-1)) a',congrArg (fun w => a*w) r',r']

lemma Base.double_out (B : Base G X I) (ne : i ≠ j) (h : Davis617.support G I x = {i,j}) :
    i ∈ I ∧ j ∈ I ∧ x ∉ row G X I i ∧ x ∉ row G X I j ∧ G.Adj i x ∧ G.Adj j x := by
  have hi : i ∈ Davis617.support G I x := by rw [h]; simp
  have hj : j ∈ Davis617.support G I x := by rw [h]; simp
  obtain ⟨u,p⟩ := mem_filter.mp hi
  obtain ⟨v,q⟩ := mem_filter.mp hj
  have two : (Davis617.support G I x).card = 2 := by rw [h]; simp [ne]
  have out (y : V) : x ∉ row G X I y := by
    intro e
    rw [(mem_filter.mp e).2,card_singleton] at two
    omega
  have no : x ∉ I := by
    intro e
    rw [support_pivot B.ind e,card_singleton] at two
    omega
  exact ⟨u,v,out _,out _,p.resolve_left (fun h => no (h ▸ u)),q.resolve_left (fun h => no (h ▸ v))⟩

lemma flat_miss {d f g e : ℕ} (h : d+e ≤ 3) (p : f*g ≤ d*e+f+g) :
    f ≤ 1 ∨ g ≤ 1 ∨ f ≤ 4 ∧ g ≤ 4 := by
  have b : d*e ≤ 2 := by
    have := Nat.mul_self_le_mul_self h
    nlinarith [sq_nonneg ((d:ℤ)-e)]
  by_contra! bad
  rcases bad with ⟨x,y,z⟩
  by_cases hf : f ≤ 4
  · have := z hf
    nlinarith only [p,b,x,this]
  · nlinarith only [p,b,hf,y]

lemma double_covers (M : Core G r X 5) (B : Base G X I) (sz : I.card = 5)
    (u : ∀ i ∈ I, deg G X i ≤ r+1)
    (hx : x ∈ X) (h : (Davis617.support G I x).card = 2) :
    2 ≤ ∑ i ∈ I, fee G X I x i := by
  obtain ⟨i,j,ne,w⟩ := card_eq_two.mp h
  obtain ⟨hi,hj,oi,oj,ai,aj⟩ := B.double_out ne w
  have ci := B.row_cl hi
  have cj := B.row_cl hj
  obtain ⟨d,p⟩ := Nat.exists_eq_add_of_le (M.cl _ (row_sub _ _ _ _) ci)
  obtain ⟨e,q⟩ := Nat.exists_eq_add_of_le (M.cl _ (row_sub _ _ _ _) cj)
  have z := double_deficit M B sz u hi hj ne p.symm q.symm
  have prod := double_budget M.pal (row_disjoint _ _ _ ne) ci cj oi oj p.symm q.symm (B.two_cap hx ne w)
  have sub : ({i,j}:Finset V) ⊆ I := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  apply le_trans _ (sum_le_sum_of_subset (f := fee G X I x) sub)
  rw [sum_pair ne]
  have eq (v : V) (t : ℕ) (o : x ∉ row G X I v) (ed : G.Adj v x) :
      charge G X I x v t = if deg Gᶜ (row G X I v) x ≤ t then 1 else 0 := by
    simp [charge,visits,ed,hx,o]
  have p' := flat_miss (by omega : d+e ≤ 3) prod
  simp only [fee,fun t => eq i t oi ai,fun t => eq j t oj aj]
  split_ifs <;> omega

lemma five_not_flat (M : Core G r X 5) (hr : 11 ≤ r) (B : Base G X I) (sz : I.card = 5)
    (u : ∀ i ∈ I, deg G X i ≤ r+1) : False := by
  have cover (x : V) (hx : x ∈ X) :
      6 ≤ 2*(Davis617.support G I x).card + 4*solo G X I x + ∑ i ∈ I, fee G X I x i := by
    have h := B.nbr hx
    by_cases one : (Davis617.support G I x).card = 1
    · have := B.solo_pos hx one; omega
    by_cases two : (Davis617.support G I x).card = 2
    · have := double_covers M B sz u hx two; omega
    omega
  have total := sum_le_sum cover
  rw [sum_const,smul_eq_mul,M.n,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    support_total G X I B.sub,solo_total,charges_total] at total
  have each (i : V) (hi : i ∈ I) :
      2*(deg G X i+1) + 4*(row G X I i).card +
      ((visits G X (row G X I i) i 1).card + (visits G X (row G X I i) i 4).card) ≤ 6*r+1 := by
    have := row_charges M hr (by omega) (row_sub ..) (B.row_mem hi) (B.row_cl hi) (u i hi)
    have := u i hi
    omega
  have f := sum_le_sum each
  rw [sum_const,smul_eq_mul,sz,sum_add_distrib,sum_add_distrib,
    ← mul_sum (a := 2), ← mul_sum (a := 4)] at f
  omega

lemma Core.avoid (M : Core G r X a) (sub : A ⊆ X) (small : A.card ≤ r) :
    ∃ I : Finset V, I ⊆ X \ A ∧ I.card = a ∧ Base G X I := by
  have ok : ¬IndepCap G (X \ A) (a-1) := by
    intro c
    have h := M.lo
    have u := M.limit (b := a-1) (by omega) (by omega) _ sdiff_subset c
    have e := card_sdiff_add_card_eq_card sub
    have n := M.n
    have p : (a-1)*r+r = a*r := by rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    omega
  unfold IndepCap at ok
  push Not at ok
  obtain ⟨I,si,ind,b⟩ := ok
  have side : I ⊆ X := si.trans sdiff_subset
  have l := M.cap I side ind
  have e : I.card = a := by omega
  exact ⟨I,si,e,side,ind,by rw [e]; exact M.cap⟩

lemma cheap_base (M : Core G r X a) (d : ℕ) (low : ∀ x ∈ X, d ≤ deg G X x)
    (cheap : mass G X ≤ d*X.card + r) :
    ∃ I : Finset V, I.card = a ∧ Base G X I ∧ ∀ i ∈ I, deg G X i ≤ d := by
  let A := X.filter fun x => d < deg G X x
  have sub := show A ⊆ X from filter_subset ..
  have s : A.card ≤ r := by
    have u := cnt_sum G A X (d+1) fun x hx => (mem_filter.mp hx).2
    have v := cnt_sum G (X \ A) X d fun x hx => low _ (mem_sdiff.mp hx).1
    have e := cnt_sdiff (G := G) sub X
    have n := card_sdiff_add_card_eq_card sub
    unfold mass at cheap
    linarith only [u,v,e,cheap,congrArg (fun z => z*d) n]
  obtain ⟨I,si,sz,b⟩ := M.avoid sub s
  exact ⟨I,sz,b,fun i hi => le_of_not_gt fun h =>
    (mem_sdiff.mp (si hi)).2 (mem_filter.mpr ⟨b.sub hi,h⟩)⟩

lemma three_sharp (C : Palette G r) (hr : 6 ≤ r) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (n : X.card = 3*r) : r*X.card+3*r ≤ mass G X + 10 := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := limit_two_short C hr k _ sdiff_subset p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j : PairBound G X (r-1) := c.pair_bound (fun Y hy i => k Y hy i.one_clique)
  by_cases d : deg G X x = r
  · have f := four_cost C (by omega) k j a (by omega) (fun v hv => d ▸ hmin v (a hv))
    have b := product_two_short (by omega) p (k.mono sdiff_subset) (by omega)
    have y : (X \ block G X x).card+1 = 2*r := by omega
    linarith only [f,b,y,congrArg (fun w => r*w) m,show r-1+1=r by omega]
  · have u : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ fun _ hv =>
      le_trans (by omega : r+1 ≤ deg G X x) (hmin _ hv)
    linarith only [u,n]

lemma four_sharp (C : Palette G r) (hr : 6 ≤ r) (c : IndepCap G X 4)
    (k : CliqueCap G X (r-1)) (n : X.card = 4*r) : r*X.card+4*r ≤ mass G X + 12 := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := C.cap_three (by omega) p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j := c.pair_bound (limit_two_short C hr k)
  rcases lt_trichotomy (deg G X x) r with hi|hi|hi
  · have e : deg G X x = r-1 := by omega
    have f := two_cost k (by omega) j a (by omega) (fun v hv => e ▸ hmin v (a hv))
    have b := three_sharp C hr p (k.mono sdiff_subset) (by omega)
    have z : (r-1)*(block G X x).card + (block G X x).card = r*(block G X x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have y : (X \ block G X x).card = 3*r := by omega
    have h : (block G X x).card = r := by omega
    linarith only [f,b,z,y,h,congrArg (fun w => r*w) m,show 2*r-1+1=2*r by omega]
  · have f := four_cost C (by omega) k j a (by omega) (fun v hv => hi ▸ hmin v (a hv))
    have b := short_three_lower C hr p (k.mono sdiff_subset) (by omega)
    have y : (X \ block G X x).card+1 = 3*r := by omega
    linarith only [f,b,y,congrArg (fun w => r*w) m,show 2*r-1+1=2*r by omega]
  · have u : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ fun _ hv => hi.trans_le (hmin _ hv)
    linarith only [u,n]

lemma five_sharp (M : Core G r X 5) (hr : 11 ≤ r) :
    r*X.card + min (6*r+2) (8*r-20) ≤ mass G X := by
  by_cases low : ∀ x ∈ X, r+1 ≤ deg G X x
  · have l : (r+1)*X.card+r < mass G X := by
      by_contra! e
      obtain ⟨I,sz,B,u⟩ := cheap_base M (r+1) low e
      exact five_not_flat M hr B sz u
    have n := M.n
    rw [add_mul,one_mul] at l
    omega
  push Not at low
  obtain ⟨x,hx,p⟩ := low
  have d : deg G X x = r := by have := M.mindeg hx; omega
  have f := four_cost M.pal (by omega) M.cl (M.cap.pair_bound
    (M.pal.limit_three (by omega) X)) (block_subset G hx)
    (by rw [block_card,d]) (fun _ hy => M.mindeg (block_subset G hx hy))
  have k := M.cl.mono (sdiff_subset (t := block G X x))
  have q := M.cap.delete_block hx
  have m := card_sdiff_add_card_eq_card (block_subset G hx)
  have n : (X \ block G X x).card = 4*r := by
    have := M.n
    rw [block_card,d] at m
    omega
  have b := four_sharp M.pal (by omega) q k n
  have z := congrArg (fun w => r*w) m
  rw [mul_add] at z
  omega

lemma akp_short {s : ℕ} (hr : 2 ≤ r) (i : IndepCap G X s) (c : CliqueCap G X (r-1))
    (n : X.card+1 = s*r) : r*X.card < mass G X+2*r := by
  have b := akp hr i c
  by_contra! le
  have w := congrArg (fun a => a*X.card) n
  linarith only [b,w,n,Nat.mul_le_mul_left s le]

lemma six_exact (C : Palette G r) (hr : 7 ≤ r) (c : IndepCap G X 6)
    (k : CliqueCap G X (r-1)) (n : X.card = 6*r)
    (lim : Limit G X 5 (5*r)) : r*X.card+2*r < mass G X + 12 := by
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
  have a := block_subset G hx
  have p := c.delete_block hx
  have q := lim _ sdiff_subset p
  have m := card_sdiff_add_card_eq_card a
  have l := block_card G X x
  have j := c.pair_bound (C.limit_four hr X)
  rcases lt_trichotomy (deg G X x) r with hi|hi|hi
  · have e : deg G X x = r-1 := by omega
    have f := two_cost k (by omega) j a (by omega) (fun v hv => e ▸ hmin v (a hv))
    have b := five_exact C hr p (k.mono sdiff_subset) (by omega)
    have z : (r-1)*(block G X x).card + (block G X x).card = r*(block G X x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have y : (X \ block G X x).card = 5*r := by omega
    have h : (block G X x).card = r := by omega
    linarith only [f,b,z,y,h,hr,congrArg (fun w => r*w) m]
  · have f := four_cost C (by omega) k j a (by omega) (fun v hv => hi ▸ hmin v (a hv))
    have b := akp_short (by omega) p (k.mono sdiff_subset) (by omega)
    have y : (X \ block G X x).card+1 = 5*r := by omega
    linarith only [f,b,y,congrArg (fun w => r*w) m]
  · have u : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ fun _ hv => hi.trans_le (hmin _ hv)
    linarith only [u,n,hr]

lemma Core.above_eleven (M : Core G r X a) : 11 < r := by
  have h := M.above_ten
  by_contra! top
  have e : r=11 := by omega
  subst r
  have lo := M.lo
  have hi := M.hi
  have pay := M.pay
  by_cases u : a = 5
  · subst a
    have b := five_sharp M (by decide)
    omega
  have n := M.n
  obtain ⟨Y,sub,m,i,b⟩ := M.step (by omega)
  have k := M.cl.mono sub
  have h₀ : 6 ≤ a := by omega
  have h₁ : a ≤ 8 := by omega
  clear lo
  interval_cases a
  · have := five_exact M.pal (by decide) i k m
    omega
  · have := six_exact M.pal (by decide) i k m
      ((M.limit (b := 5) (by decide) (by decide)).mono sub)
    omega
  · have := akp_at (by decide) i k m
    omega

theorem through_eleven (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 11) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  by_cases six : r ≤ 6
  · exact through_six r hr six hn coloring
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨_,_,_,M⟩ := get_core (by omega) hn _ no
  exact M.above_eleven.not_ge le

end
end Local617

/- Contact estimates for large cliques. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d : ℕ} {x y : V}

variable {a b : ℕ} {z : V}

lemma cnt_compl (G : SimpleGraph V) (dis : Disjoint A B) :
    cnt G B A + cnt Gᶜ B A = B.card*A.card := by
  have eq := sum_congr (s₁ := B) (s₂ := B) rfl fun v hv =>
    deg_compl G (Finset.disjoint_right.mp dis hv)
  simpa [cnt,sum_add_distrib] using eq

lemma Palette.contacts (C : Palette G r) (dis : Disjoint A B)
    (p : A.card + d = r) :
    2*cnt G B A + B.card + 2*B.card*d ≤
      2*(r-1)*d + mass Gᶜ A + B.card^2 + 2*B.card := by
  have u := C.small_mass (A ∪ B)
  rw [card_union_of_disjoint dis, mass_union _ dis] at u
  have h : r-1+1=r := by have := C.hr; omega
  linarith only [u,cnt_compl G dis,mass_upper Gᶜ B,congrArg (fun w => w*(r-1)) p,
    congrArg (fun w => w*B.card) p,congrArg (fun w => w*B.card) h]

def Few (G : SimpleGraph V) (X : Finset V) (r t : ℕ) :=
  ∀ A ⊆ X, A.card = r → 2*t ≤ mass Gᶜ A

lemma Few.mono (h : Few G X r t) (sub : A ⊆ X) : Few G A r t :=
  fun _ ha => h _ (ha.trans sub)

lemma Core.three_missing (M : Core G r X a) (h : 2*a+1 < r) : Few G X r 3 := by
  intro A ha n
  by_contra! bad
  obtain ⟨I,hi,z,b⟩ := M.avoid ha n.le
  have pair (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ I) (ne : x ≠ y) :
      deg G A x + deg G A y ≤ 5 := by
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
  have each (x : V) (hx : x ∈ I) : deg G A x ≤ 3 := by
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
  by_cases lo : ∀ v ∈ I, deg G A v ≤ 2
  · have := cnt_ub G I A 2 lo
    omega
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

lemma pair_overlap (c : PairBound G X t) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (h : ¬G.Adj x y) :
    X.card + (block G X x ∩ block G X y).card ≤ t + (deg G X x+1) + (deg G X y+1) := by
  have f : (X \ (block G X x ∪ block G X y)).card ≤ t := by
    apply c x hx y hy ne h _ sdiff_subset
    intro z hz
    obtain ⟨u,w⟩ := mem_sdiff.mp hz
    have a := block_free G (show z ∈ X \ block G X x from
      mem_sdiff.mpr ⟨u,fun e => w (mem_union_left _ e)⟩)
    have b := block_free G (show z ∈ X \ block G X y from
      mem_sdiff.mpr ⟨u,fun e => w (mem_union_right _ e)⟩)
    exact ⟨a.1,b.1,a.2,b.2⟩
  have e := card_sdiff_add_card_eq_card (union_subset (block_subset G hx) (block_subset G hy))
  have q := card_union_add_card_inter (block G X x) (block G X y)
  rw [block_card,block_card] at q
  omega

lemma common_overlap (c : PairBound G X t) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (h : ¬G.Adj x y)
    (sub : A ⊆ X) (p : ∀ z ∈ A, G.Adj x z) (q : ∀ z ∈ A, G.Adj y z) :
    X.card + A.card ≤ t + (deg G X x+1) + (deg G X y+1) := by
  have l := pair_overlap c hx hy ne h
  have s : A ⊆ block G X x ∩ block G X y := fun z hz =>
    mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨sub hz,p z hz⟩),
      mem_insert_of_mem (mem_filter.mpr ⟨sub hz,q z hz⟩)⟩
  have := card_le_card s
  omega

lemma extend_clique (k : CliqueCap G X t) (sub : A ⊆ X)
    (n : A.card=t) (cl : G.IsClique (A:Set V)) (hx : x ∈ X \ A) :
    ∃ y ∈ A, ¬G.Adj x y := by
  obtain ⟨m,o⟩ := mem_sdiff.mp hx
  by_contra! all
  have b := k (insert x A) (insert_subset_iff.mpr ⟨m,sub⟩)
    (by rw [coe_insert]; exact cl.insert (fun _ hy _ => all _ hy))
  rw [card_insert_of_notMem o] at b
  omega

lemma max_clique (G : SimpleGraph V) (X : Finset V) :
    ∃ A ⊆ X, G.IsClique (A:Set V) ∧ CliqueCap G X A.card := by
  let P := X.powerset.filter fun (s : Finset V) => G.IsClique (s:Set V)
  have h : P.Nonempty := ⟨∅,by simp [P]⟩
  obtain ⟨A,hA,m⟩ := P.exists_max_image Finset.card h
  obtain ⟨u,v⟩ := mem_filter.mp hA
  exact ⟨A,mem_powerset.mp u,v,fun J sub cl => m _ (mem_filter.mpr ⟨mem_powerset.mpr sub,cl⟩)⟩

lemma maximum_contact (c : PairBound G X t) (ha : A ⊆ X) (cl : G.IsClique (A:Set V))
    (k : CliqueCap G X A.card) (hx : x ∈ X \ A) :
    ∃ y ∈ A, X.card + deg G A x ≤ t + (deg G X x+1) + (deg G X y+1) := by
  obtain ⟨y,hy,h⟩ := extend_clique k ha rfl cl hx
  have ne : x ≠ y := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hy)
  refine ⟨y,hy,common_overlap c (mem_sdiff.mp hx).1 (ha hy) ne h
    ((nbrs_sub G A x).trans ha) (fun _ e => nbrs_adj e) ?_⟩
  intro z hz
  exact cl hy (nbrs_sub G A x hz) (fun e => h (e.symm ▸ nbrs_adj hz))

lemma two_clique (C : Palette G r) (hr : 4 ≤ r) (i : IndepCap G X 2)
    (k : CliqueCap G X (r-1)) (n : X.card+1=2*r) :
    ∃ A ⊆ X, A.card=r-1 ∧ G.IsClique (A:Set V) := by
  obtain ⟨A,ha,cl,b⟩ := max_clique G X
  refine ⟨A,ha,?_,cl⟩
  have cap := k A ha cl
  by_contra bad
  have low : X.card*r ≤ mass G X := cnt_sum G _ _ _ fun x hx => by
    have := cap2_deg i b hx
    omega
  have bill := C.pay X 1
  have e : r-1+1=r := by omega
  linarith only [low,bill,e,n,congrArg (fun z => z*X.card) n,
    congrArg (fun z => z*r) n,congrArg (fun z => z*(r-1)) n,
    congrArg (fun z => z*r) e,hr]

lemma contact_pair (i : IndepCap G X 2) (ha : A ⊆ X)
    (hx : x ∈ X \ A) (hy : y ∈ X \ A) (ne : x ≠ y) (ed : ¬G.Adj x y) :
    A.card ≤ deg G A x + deg G A y := by
  have h := deg_paired i sdiff_subset hx hy ne ed
  have e : X \ (X \ A) = A := by
    ext z
    simp only [mem_sdiff]
    exact ⟨fun h => by_contra fun o => h.2 ⟨h.1,o⟩,fun h => ⟨ha h,fun w => w.2 h⟩⟩
  rwa [e] at h

lemma contacts_three (C : Palette G r) (hr : 8 ≤ r) (i : IndepCap G X 2)
    (h : Few G X r 3) (ha : A ⊆ X) (n : A.card=r-1) (cl : G.IsClique (A:Set V))
    (hx : x ∈ X \ A) (hy : y ∈ X \ A) (hz : z ∈ X \ A)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z)
    (a : ¬G.Adj x y) (b : ¬G.Adj x z) : False := by
  have xy := contact_pair i ha hx hy nxy a
  have xz := contact_pair i ha hx hz nxz b
  have yz := unique_triangle i (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 nxy a
    (mem_sdiff.mp hz).1 nxz.symm nyz.symm
  have e := yz.resolve_left b
  have mx := h (insert x A) (insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1,ha⟩)
    (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2]; omega)
  have zero : mass Gᶜ A = 0 := indep_mass (by simpa)
  rw [mass_insert _ (mem_sdiff.mp hx).2,zero] at mx
  have dm := deg_compl G (mem_sdiff.mp hx).2
  have dis : Disjoint A ({x,y,z}:Finset V) := by
    apply Finset.disjoint_right.mpr
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (mem_sdiff.mp hx).2
    · exact (mem_sdiff.mp hy).2
    · exact (mem_sdiff.mp hz).2
  have f := C.small_mass (A ∪ {x,y,z})
  have o : x ∉ ({y,z}:Finset V) := by simp [nxy,nxz]
  have mm : mass Gᶜ {y,z} = 0 := by
    apply indep_mass
    exact indep_insert (by simp) (by simp [e])
  have d := deg_bound Gᶜ {y,z} x
  have sum := cnt_compl G dis
  have v : cnt G {x,y,z} A = deg G A x + (deg G A y + deg G A z) := by
    rw [cnt_insert G o,cnt,sum_pair nyz]
  rw [mass_union Gᶜ dis,card_union_of_disjoint dis,mass_insert Gᶜ o,zero,mm] at f
  rw [v] at sum
  have three : ({x,y,z}:Finset V).card = 3 := by simp [nxy,nxz,nyz]
  rw [three] at f sum
  rw [show ({y,z}:Finset V).card = 2 by simp [nyz]] at d
  linarith only [f,sum,d,xy,xz,dm,mx,n,congrArg (fun a => (r-1)*a)
    (show A.card+1=r by omega)]

lemma deg_mono (G : SimpleGraph V) (sub : A ⊆ X) (x : V) : deg G A x ≤ deg G X x :=
  card_le_card (filter_subset_filter _ sub)

lemma disjoint_sides (h : B ⊆ X \ A) : Disjoint A B :=
  Finset.disjoint_right.mpr fun _ hb => (mem_sdiff.mp (h hb)).2

lemma limit_two_few (C : Palette G r) (hr : 8 ≤ r) (k : CliqueCap G X (r-1))
    (h : Few G X r 3) : Limit G X 2 (2*r-2) := by
  intro Y hy c
  by_contra! big
  have b := limit_two_short C (by omega) k Y hy c
  have n : Y.card+1=2*r := by omega
  obtain ⟨A,sa,sz,cl⟩ := two_clique C (by omega) c (k.mono hy) n
  let T := Y \ A
  have nt : T.card=r := by
    have := card_sdiff_add_card_eq_card sa; unfold T; omega
  have st : T ⊆ Y := sdiff_subset
  have adj (x : V) (hx : x ∈ T) : deg Gᶜ T x ≤ 1 := by
    apply card_le_one.mpr
    intro y hy' z hz'
    have e := nbrs_adj (show y ∈ nbrs Gᶜ T x from hy')
    have f := nbrs_adj (show z ∈ nbrs Gᶜ T x from hz')
    exact by_contra fun ne => contacts_three C hr c (h.mono hy) sa sz cl hx
      (nbrs_sub Gᶜ T x hy') (nbrs_sub Gᶜ T x hz') e.ne f.ne ne
      ((compl_adj ..).mp e).2 ((compl_adj ..).mp f).2
  obtain ⟨x,hx,y,hy',ne,u⟩ := has_gap (k.mono hy) st (by omega)
  have y' := mem_erase.mpr ⟨ne.symm,hy'⟩
  let R := (T.erase x).erase y
  have sr : R ⊆ T := (erase_subset ..).trans (erase_subset ..)
  have l : ¬G.IsClique (R:Set V) := by
    intro cl'
    have z : mass Gᶜ R = 0 := indep_mass (by simpa)
    have f := h T (st.trans hy) nt
    rw [mass_erase _ hx,mass_erase _ y',z] at f
    have p := adj x hx
    have q := adj y hy'
    have m : deg Gᶜ (T.erase x) y ≤ deg Gᶜ T y :=
      deg_mono _ (erase_subset ..) _
    omega
  have r : ∃ z ∈ R, ∃ w ∈ R, z ≠ w ∧ ¬G.Adj z w := by
    by_contra! no
    exact l (fun _ hx _ hy ne => no _ hx _ hy ne)
  obtain ⟨z,hz,w,hw,nz,uz⟩ := r
  have a := contact_pair c sa hx hy' ne u
  have a' := contact_pair c sa (sr hz) (sr hw) nz uz
  have d : Disjoint ({z,w}:Finset V) {x,y} := by
    obtain ⟨zy,mz⟩ := mem_erase.mp hz
    obtain ⟨wy,mw⟩ := mem_erase.mp hw
    have zx := (mem_erase.mp mz).1
    have wx := (mem_erase.mp mw).1
    simp [zx.symm,wx.symm,zy.symm,wy.symm]
  have s : ({z,w}:Finset V) ∪ {x,y} ⊆ T := union_subset
    (insert_subset_iff.mpr ⟨sr hz,singleton_subset_iff.mpr (sr hw)⟩)
    (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy'⟩)
  have p := C.contacts (disjoint_sides s) (d := 1) (by omega)
  rw [card_union_of_disjoint d, cnt,sum_union d,sum_pair nz,sum_pair ne] at p
  have zero : mass Gᶜ A = 0 := indep_mass (by simpa)
  simp only [card_insert_of_notMem (show z ∉ ({w}:Finset V) by simp [nz]),
    card_insert_of_notMem (show x ∉ ({y}:Finset V) by simp [ne]),card_singleton,zero] at p
  omega

lemma three_irregular (C : Palette G r) (hr : 11 ≤ r) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (n : 3*r ≤ X.card+1)
    (upper : ∀ x ∈ X, 2*deg G X x + 3*r ≤ X.card + 2*(r+1)) : False := by
  obtain ⟨A,ha,cl,top⟩ := max_clique G X
  have cap := k _ ha cl
  have ell := card_sdiff_add_card_eq_card ha
  have no : ¬IndepCap G (X \ A) 2 := by
    intro i
    have := limit_two_short C (by omega) k _ sdiff_subset i
    omega
  unfold IndepCap at no
  push Not at no
  obtain ⟨I,hi,ind,z⟩ := no
  have size := c I (hi.trans sdiff_subset) ind
  have sz : I.card = 3 := by omega
  have low := c.le_of_cover (hi.trans sdiff_subset) ind sz (B := A)
    (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at low
  have p : PairBound G X A.card := c.pair_bound fun _ hy i => top _ hy i.one_clique
  have l (x : V) (hx : x ∈ I) : 3*r + deg G A x ≤ A.card+2*(r+2) := by
    obtain ⟨y,hy,e⟩ := maximum_contact p ha cl top (hi hx)
    have u := upper y (ha hy)
    have v := upper x (mem_sdiff.mp (hi hx)).1
    omega
  have b := sum_le_sum l
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,sz] at b
  change 3*(3*r) + cnt G I A ≤ _ at b
  omega

lemma constant_degree (low : ∀ x ∈ X, d ≤ deg G X x) (pay : mass G X ≤ X.card*d) :
    ∀ x ∈ X, d = deg G X x := by
  apply (sum_eq_sum_iff_of_le low).mp
  exact le_antisymm (sum_le_sum low) (by simpa [mass,cnt] using pay)

lemma limit_three_few (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1))
    (h : Few G X r 3) : Limit G X 3 (3*r-1) := by
  intro Y hy c
  by_contra! large
  have u := C.cap_three (by omega) c
  have n : Y.card = 3*r := by omega
  have low (v : V) (hv : v ∈ Y) : r+1 ≤ deg G Y v := by
    have p := limit_two_few C (by omega) k h _ (sdiff_subset.trans hy) (c.delete_block hv)
    have l := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at l
    omega
  have pay : mass G Y ≤ Y.card*(r+1) := by
    have e := C.pay Y 3
    rw [n] at e ⊢
    linarith only [e,congrArg (fun a => r*a) (show r-1+1=r by omega)]
  exact three_irregular C hr c (k.mono hy) (by omega)
    fun v hv => by have := constant_degree low pay v hv; omega

lemma three_few_mass (C : Palette G r) (hr : 11 ≤ r) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (h : Few G X r 3) (n : X.card+1=3*r) :
    r*X.card < mass G X := by
  by_contra! pay
  rw [mul_comm] at pay
  have low (v : V) (hv : v ∈ X) : r ≤ deg G X v := by
    have p := limit_two_few C (by omega) k h _ sdiff_subset (c.delete_block hv)
    have l := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at l
    omega
  exact three_irregular C hr c k n.ge fun v hv => by have := constant_degree low pay v hv; omega

lemma four_few_mass (C : Palette G r) (hr : 11 ≤ r) (c : IndepCap G X 4)
    (k : CliqueCap G X (r-1)) (h : Few G X r 3) (n : X.card=4*r) :
    r*X.card + 4*r < mass G X + 4 := by
  by_cases low : ∀ x ∈ X, r+1 ≤ deg G X x
  · have b : X.card*(r+1) ≤ mass G X := cnt_sum G X X _ low
    linarith only [b,n]
  push Not at low
  obtain ⟨x,hx,l⟩ := low
  have p := c.delete_block hx
  have m := card_sdiff_add_card_eq_card (block_subset G hx)
  have d := block_card G X x
  have high (v : V) (hv : v ∈ X) : r ≤ deg G X v := by
    have q := limit_three_few C hr k h _ sdiff_subset (c.delete_block hv)
    have e := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at e
    omega
  have e : deg G X x = r := le_antisymm (by omega) (high _ hx)
  have u := four_cost C (by omega) k (c.pair_bound (limit_two_few C (by omega) k h))
    (block_subset G hx) (by omega) (fun _ hv => high _ (block_subset G hx hv))
  have q : (X \ block G X x).card+1 = 3*r := by omega
  have b := three_few_mass C hr p (k.mono sdiff_subset) (h.mono sdiff_subset) q
  linarith only [u,b,q,congrArg (fun w => r*w) m,show 2*r-2+2=2*r by omega]

lemma five_low_few (M : Core G r X 5) (hr : 12 ≤ r) (hx : x ∈ X)
    (d : deg G X x = r) : r*X.card+8*r < mass G X+8 := by
  have h := M.three_missing (by omega)
  have c := M.cap
  have C := M.pal
  have k := M.cl
  have p := c.delete_block hx
  have m := card_sdiff_add_card_eq_card (block_subset G hx)
  have u := four_cost C (by omega) k (c.pair_bound (limit_three_few C (by omega) k h))
    (block_subset G hx) (by rw [block_card,d]) (fun _ hv => M.mindeg (block_subset G hx hv))
  have n : (X \ block G X x).card = 4*r := by
    rw [block_card,d] at m
    have := M.n
    omega
  have b := four_few_mass C (by omega) p (k.mono sdiff_subset) (h.mono sdiff_subset) n
  linarith only [u,b,n,congrArg (fun w => r*w) m,show 3*r-1+1=3*r by omega]

open Davis617
variable {i j : V} {L W : Finset V}

def Augment (G : SimpleGraph V) (L W : Finset V) (a : ℕ) :=
  ∃ I ⊆ L, I.card = a ∧ G.IsIndepSet (I:Set V) ∧
    ∃ y ∈ W, ∀ i ∈ I, ¬touch G i y

lemma no_augment (low : L ⊆ W) (h : ¬Augment G L W a) :
    IndepCap G L a := by
  intro I hi ind
  by_contra! large
  obtain ⟨J,sub,sz⟩ := I.exists_subset_card_eq (show a ≤ I.card by omega)
  obtain ⟨y,hy,o⟩ := exists_mem_notMem_of_card_lt_card (show J.card < I.card by omega)
  apply h
  refine ⟨J,sub.trans hi,sz,fun _ hx _ hy => ind (sub hx) (sub hy),y,low (hi hy),?_⟩
  intro i hv e
  have ne : i ≠ y := fun eq => o (eq ▸ hv)
  exact ind (sub hv) hy ne (e.resolve_left ne)

lemma augment_rows (h : ¬Augment G L W a) (B : Base G L I) (sz : I.card = a)
    (hi : i ∈ I) (hx : x ∈ row G L I i) (hy : y ∈ row G W I i) (ne : x ≠ y) :
    G.Adj x y := by
  by_contra missing
  have dis (v : V) (hv : v ∈ I.erase i) (A : Finset V)
      (z : V) (hz : z ∈ row G A I i) : ¬touch G v z := by
    intro p
    have e : v ∈ Davis617.support G I z :=
      mem_filter.mpr ⟨(mem_of_mem_erase hv),p⟩
    rw [(mem_filter.mp hz).2,mem_singleton] at e
    exact (mem_erase.mp hv).1 e
  have out : x ∉ I.erase i := fun h => dis x h L x hx (.inl rfl)
  apply h
  refine ⟨insert x (I.erase i),
    insert_subset_iff.mpr ⟨row_sub _ _ _ _ hx,(erase_subset _ _).trans B.sub⟩,
    by rw [card_insert_of_notMem out,card_erase_add_one hi,sz],
    indep_insert (fun _ hu _ hv => B.ind (mem_of_mem_erase hu) (mem_of_mem_erase hv)) ?_,
    y,row_sub _ _ _ _ hy,?_⟩
  · intro z hz e
    exact dis z hz L x hx (.inr e.symm)
  · intro z hz e
    rcases mem_insert.mp hz with rfl|m
    · exact missing (e.resolve_left ne)
    exact dis _ m W y hy e

lemma solo_lower (I X : Finset V) (G : SimpleGraph V)
    (dom : ∀ x ∈ X, 1 ≤ (Davis617.support G I x).card) :
    2*X.card ≤ (∑ i ∈ I, (row G X I i).card) + (∑ x ∈ X, (Davis617.support G I x).card) := by
  have lo (x : V) (hx : x ∈ X) :
      2 ≤ solo G X I x + (Davis617.support G I x).card := by
    have n := dom x hx
    by_cases eq : (Davis617.support G I x).card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp eq
      have mem : i ∈ I := (mem_filter.mp
        (show i ∈ Davis617.support G I x by rw [hi]; simp)).1
      have solo' : x ∈ row G X I i := mem_filter.mpr ⟨hx,hi⟩
      have bound := single_le_sum (s := I)
        (f := fun j => if x ∈ row G X I j then 1 else (0:ℕ)) (fun _ _ => Nat.zero_le _) mem
      rw [ite_eq_left solo'] at bound
      unfold solo
      omega
    omega
  have u := sum_le_sum lo
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,solo_total] at u
  exact u

lemma find_indep_max (G : SimpleGraph V) (X : Finset V) :
    ∃ I, Base G X I := by
  let allowed := X.powerset.filter fun (I : Finset V) => G.IsIndepSet (I:Set V)
  have h : allowed.Nonempty := ⟨∅,by simp [allowed]⟩
  obtain ⟨I,hi,b⟩ := allowed.exists_max_image Finset.card h
  obtain ⟨u,w⟩ := mem_filter.mp hi
  exact ⟨I,mem_powerset.mp u,w,fun J sj ind =>
    b _ (mem_filter.mpr ⟨mem_powerset.mpr sj,ind⟩)⟩

lemma augment_four (M : Core G r X 5) (hr : 11 ≤ r) (low : L ⊆ W) (sub : W ⊆ X)
    (l : ∀ x ∈ L, deg G X x ≤ r+1) (w : ∀ x ∈ W, deg G X x ≤ r+2)
    (size : 8*r+3 ≤ L.card+W.card) : Augment G L W 4 := by
  by_contra no
  have cap := no_augment low no
  have ll := M.pal.cap_four (by omega) cap
  have wl : W.card ≤ 5*r+1 := (card_le_card sub).trans M.n.le
  have ls : L ⊆ X := low.trans sub
  obtain ⟨I,B⟩ := find_indep_max G L
  have sz : I.card = 4 := by
    have m := cap _ B.sub B.ind
    by_contra e
    have i : IndepCap G L 3 := by
      intro J sj ij
      have := B.cap _ sj ij
      omega
    have u := akp (by omega) i (M.cl.mono ls)
    have t : mass G L ≤ L.card*(r+1) := cnt_ub G L L _ fun _ hx =>
      (deg_mono G ls _).trans (l _ hx)
    have pos : 0 < L.card := by omega
    have big := Nat.mul_lt_mul_of_pos_left (show 3*(r+r+1)<2*L.card by omega) pos
    linarith only [u,t,big]
  have dom (x : V) (hx : x ∈ W) : 1 ≤ (Davis617.support G I x).card := by
    by_contra! h
    apply no
    refine ⟨I,B.sub,sz,B.ind,x,hx,?_⟩
    intro v hv e
    exact h.not_ge (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩)
  let f := fun x => (Davis617.support G I x).card
  have cost : (∑ x ∈ W, f x) ≤ 4*(r+2) := by
    unfold f
    rw [Local617.support_total G W I (B.sub.trans low)]
    have e := sum_le_sum (s := I) (fun i hi => show deg G W i + 1 ≤ r+2 by
      have p := l i (B.sub hi)
      have q := deg_mono G sub i
      omega)
    rw [sum_const,smul_eq_mul,sz] at e
    exact e
  have a := solo_lower I L G (fun x hx => dom x (low hx))
  have b := solo_lower I W G dom
  have c : (W \ L).card ≤ ∑ x ∈ W \ L, f x := by
    simpa using sum_le_sum (s := W \ L) fun x hx => dom x (mem_sdiff.mp hx).1
  have s := sum_sdiff (f := f) low
  have d := card_sdiff_add_card_eq_card low
  have rowcount (i : V) (hi : i ∈ I) : r-2 ≤ (row G L I i).card := by
    let g := fun i => (row G L I i).card
    have t := sum_le_sum (s := I.erase i)
      (fun j hj => M.cl _ ((row_sub G L I j).trans ls) (B.row_cl (mem_of_mem_erase hj)))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi,sz] at t
    have z := sum_erase_add I g hi
    unfold g at z
    unfold f at cost c s
    omega
  have pair : PairBound G X (3*r) := M.cap.pair_bound (M.pal.limit_three (by omega) X)
  have cl (i : V) (hi : i ∈ I) : G.IsClique (row G W I i:Set V) := by
    intro x hx y hy ne
    by_contra miss
    have sx := row_sub G W I i hx
    have sy := row_sub G W I i hy
    have ox : x ∉ row G L I i := fun h => miss (augment_rows no B sz hi h hy ne)
    have oy : y ∉ row G L I i := fun h => miss (augment_rows no B sz hi h hx ne.symm).symm
    have t := common_overlap pair (sub sx) (sub sy) ne miss ((row_sub G L I i).trans ls)
      (fun z hz => (augment_rows no B sz hi hz hx (fun e => ox (e ▸ hz))).symm)
      (fun z hz => (augment_rows no B sz hi hz hy (fun e => oy (e ▸ hz))).symm)
    have p := w x sx
    have q := w y sy
    rw [M.n] at t
    have := rowcount i hi
    omega
  have t := sum_le_sum (s := I) fun i hi => M.cl _ ((row_sub G W I i).trans sub) (cl i hi)
  rw [sum_const,smul_eq_mul,sz] at t
  unfold f at cost
  omega

lemma five_augment (M : Core G r X 5) (hr : 12 ≤ r) (low : ∀ x ∈ X, r+1 ≤ deg G X x)
    (cheap : mass G X ≤ r*X.card+7*r) :
    ∃ (I : Finset V) (v : V), I.card = 5 ∧ Base G X I ∧ v ∈ I ∧
      ∀ i ∈ I, deg G X i ≤ r+1+(if i=v then 1 else 0) := by
  let L := X.filter fun x => deg G X x ≤ r+1
  let W := X.filter fun x => deg G X x ≤ r+2
  have sub : W ⊆ X := filter_subset ..
  have ls : L ⊆ X := filter_subset ..
  have l (x : V) (hx : x ∈ L) : deg G X x ≤ r+1 := (mem_filter.mp hx).2
  have w (x : V) (hx : x ∈ W) : deg G X x ≤ r+2 := (mem_filter.mp hx).2
  have sw : L ⊆ W := fun x hx => mem_filter.mpr ⟨ls hx,(l x hx).trans (by omega)⟩
  have size : 8*r+3 ≤ L.card+W.card := by
    have point (x : V) (hx : x ∈ X) :
        r+3 ≤ deg G X x + (if x ∈ L then 1 else 0) + (if x ∈ W then 1 else 0) := by
      have := low x hx
      simp only [L,W,mem_filter,hx,true_and]
      split_ifs <;> omega
    have p := sum_le_sum point
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,filter_mem_eq_inter,
      inter_eq_right.mpr sub,inter_eq_right.mpr ls,Nat.cast_id] at p
    have n := M.n
    unfold mass cnt at cheap
    linarith only [n,p,cheap]
  obtain ⟨J,hj,cj,ind,v,hv,out⟩ := augment_four M (by omega) sw sub l w size
  have o : v ∉ J := fun h => out _ h (.inl rfl)
  have n : (insert v J).card = 5 := by rw [card_insert_of_notMem o,cj]
  refine ⟨insert v J,v,n,⟨insert_subset_iff.mpr ⟨sub hv,hj.trans ls⟩,
    indep_insert ind (fun i hi e => out i hi (.inr e.symm)),by rw [n]; exact M.cap⟩,
    mem_insert_self ..,?_⟩
  intro i hi
  rcases mem_insert.mp hi with eq|e
  · subst i; simpa using w v hv
  · have := l _ (hj e)
    omega

def major (b : ℕ) := max 2 b
def minor (b : ℕ) := max 2 (b+1)

lemma split_misses {f g : ℕ} (ineq : f*g ≤ a*b + f + g) (p : major a < f)
    (q : major b < g) : f ≤ minor a ∧ g ≤ minor b := by
  unfold major at p q
  unfold minor
  have l : f ≤ a+1 := by
    by_contra! h
    have h' : (a+2)*(g-1) ≤ f*(g-1) := Nat.mul_le_mul_right _ h
    have eq : g-1+1=g := by omega
    have m : a*b ≤ a*(g-1) := Nat.mul_le_mul_left _ (by omega)
    linarith only [ineq,h',eq,m,congrArg (fun w => f*w) eq,show 3 ≤ g by omega]
  have m : g ≤ b+1 := by
    by_contra! h
    have h' : (b+2)*(f-1) ≤ g*(f-1) := Nat.mul_le_mul_right _ h
    have eq : f-1+1=f := by omega
    have m : a*b ≤ b*(f-1) := by rw [mul_comm a]; exact Nat.mul_le_mul_left _ (by omega)
    linarith only [ineq,h',eq,m,congrArg (fun w => g*w) eq,show 3 ≤ f by omega]
  omega

lemma price_arith {m k e : ℕ} (hr : 12 ≤ r) (he : e ≤ 1) (h : k ≤ m)
    (l : m ≤ b+3+e) (z : b=0 → m=0)
    (bill : 2*(r-1)*m + m + 2*k*minor b ≤
      2*(r-1)*(b+1) + m^2 + 2*m*minor b + 2*k*major b) :
    k+m ≤ 4*b+2*e := by
  by_contra! bad
  have hb : b ≤ 2 := by omega
  have hm : b+1 ≤ m := by omega
  have pull : 22*m + m + 2*k*minor b ≤
      22*(b+1) + m^2 + 2*m*minor b + 2*k*major b := by
    have w := Nat.mul_le_mul_left (r-1-11) hm
    have q : r-1-11+11=r-1 := by omega
    linarith only [w,bill, congrArg (fun a => a*m) q, congrArg (fun a => a*(b+1)) q]
  have d : m ≤ 6 := by omega
  have e : 1 ≤ b := by omega
  interval_cases b <;> norm_num [minor,major] at pull <;> interval_cases m <;> omega

lemma price_local (C : Palette G r) (hr : 12 ≤ r) (_k : CliqueCap G X (r-1))
    (h : Few G X r 3) (sub : A ⊆ X) (hi : i ∈ A) (cl : G.IsClique (A:Set V))
    {e : ℕ} (he : e ≤ 1) (di : deg G X i ≤ r+1+e) (p : A.card+b=r-1) :
    4*A.card+(visits G X A i (major b)).card+(visits G X A i (minor b)).card ≤
      4*(r-1)+2*e := by
  have le : major b ≤ minor b := by unfold major minor; omega
  have l := visit_bound sub hi cl (minor b)
  have z (zero : b=0) : (visits G X A i (minor b)).card = 0 := by
    by_contra no
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
    obtain ⟨m,_,one⟩ := mem_filter.mp hx
    obtain ⟨u,out⟩ := mem_sdiff.mp m
    have w := h (insert x A) (insert_subset_iff.mpr ⟨u,sub⟩) (by
      rw [card_insert_of_notMem out]; omega)
    have g : mass Gᶜ A = 0 := indep_mass (by simpa)
    rw [mass_insert Gᶜ out,g] at w
    unfold minor at one
    omega
  have q := price_arith hr he (card_le_card (visits_mono G X A i le))
    (by omega : (visits G X A i (minor b)).card ≤ b+3+e) z
    (visit_bill C X i cl p _ _ le)
  omega

def deficit (G : SimpleGraph V) (X I : Finset V) (r : ℕ) (i : V) :=
  r-1-(row G X I i).card

def price (G : SimpleGraph V) (X I : Finset V) (r : ℕ) (x i : V) : ℕ :=
  charge G X I x i (major (deficit G X I r i)) +
  charge G X I x i (minor (deficit G X I r i))

lemma deficit_eq (k : CliqueCap G X (r-1)) (B : Base G X I) (hi : i ∈ I) :
    (row G X I i).card + deficit G X I r i = r-1 :=
  Nat.add_sub_of_le (k _ (row_sub ..) (B.row_cl hi))

lemma price_double (C : Palette G r) (k : CliqueCap G X (r-1)) (B : Base G X I)
    (hx : x ∈ X) (h : (Davis617.support G I x).card = 2) :
    2 ≤ ∑ i ∈ I, price G X I r x i := by
  obtain ⟨i,j,ne,w⟩ := card_eq_two.mp h
  obtain ⟨hi,hj,oi,oj,ai,aj⟩ := B.double_out ne w
  have prod := double_budget C (row_disjoint _ _ _ ne) (B.row_cl hi) (B.row_cl hj) oi oj
    (deficit_eq k B hi) (deficit_eq k B hj) (B.two_cap hx ne w)
  have sub : ({i,j}:Finset V) ⊆ I := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  apply le_trans _ (sum_le_sum_of_subset (f := price G X I r x) sub)
  rw [sum_pair ne]
  have eq (v : V) (t : ℕ) (o : x ∉ row G X I v) (ed : G.Adj v x) :
      charge G X I x v t = if deg Gᶜ (row G X I v) x ≤ t then 1 else 0 := by
    simp [charge,visits,ed,hx,o]
  have alt := split_misses prod
  have l (a : ℕ) : major a ≤ minor a := by unfold major minor; omega
  have p := l (deficit G X I r i)
  have q := l (deficit G X I r j)
  simp only [price,fun t => eq i t oi ai,fun t => eq j t oj aj]
  split_ifs <;> omega

lemma price_sum (G : SimpleGraph V) (X I : Finset V) (i : V) (r : ℕ) :
    ∑ x ∈ X, price G X I r x i =
      (visits G X (row G X I i) i (major (deficit G X I r i))).card +
      (visits G X (row G X I i) i (minor (deficit G X I r i))).card := by
  have eq (t : ℕ) :
      ∑ x ∈ X, charge G X I x i t = (visits G X (row G X I i) i t).card := by
    have sub : visits G X (row G X I i) i t ⊆ X := (filter_subset ..).trans sdiff_subset
    simp only [charge,sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp only [price,sum_add_distrib,eq]

lemma price_bound (C : Palette G r) (hr : 12 ≤ r) (k : CliqueCap G X (r-1)) (h : Few G X r 3)
    (B : Base G X I) (e : V → ℕ) (small : ∀ i ∈ I, e i ≤ 1)
    (low : ∀ i ∈ I, deg G X i ≤ r+1+e i) :
    6*X.card ≤ I.card*(6*r)+4*∑ i ∈ I, e i := by
  have cover (x : V) (hx : x ∈ X) :
      6 ≤ 2*(Davis617.support G I x).card + 4*solo G X I x + ∑ i ∈ I, price G X I r x i := by
    have u := B.nbr hx
    by_cases one : (Davis617.support G I x).card = 1
    · have := B.solo_pos hx one; omega
    by_cases two : (Davis617.support G I x).card = 2
    · have := price_double C k B hx two; omega
    omega
  have total := sum_le_sum cover
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    Local617.support_total G X I B.sub,solo_total,sum_comm (s := X) (t := I)] at total
  have each (i : V) (hi : i ∈ I) :
      2*(deg G X i+1) + 4*(row G X I i).card + (∑ x ∈ X, price G X I r x i) ≤
        6*r+4*e i := by
    have q := price_local C hr k h (row_sub ..) (B.row_mem hi) (B.row_cl hi)
      (small i hi) (low i hi) (deficit_eq k B hi)
    rw [price_sum]
    have := low i hi
    omega
  have f := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum (a := 2), ← mul_sum (a := 4), ← mul_sum (a := 4)] at f
  rw [mul_comm X.card] at total
  exact total.trans f

lemma five_new (M : Core G r X 5) (hr : 12 ≤ r) :
    r*X.card+7*r < mass G X := by
  by_contra! cheap
  have low (x : V) (hx : x ∈ X) : r+1 ≤ deg G X x := by
    by_contra! h
    have := five_low_few M hr hx (le_antisymm (by omega) (M.mindeg hx))
    omega
  obtain ⟨I,v,n,b,hv,u⟩ := five_augment M hr low cheap
  have p := price_bound M.pal hr M.cl (M.three_missing (by omega)) b
    (fun i => if i=v then 1 else 0) (fun _ _ => by split <;> omega) u
  simp [hv,n,M.n] at p
  omega

/-- A lower bound for mass relative to r times the order. The last two
parameters allow signed constants using natural number arithmetic. -/
def At (G : SimpleGraph V) (r : ℕ) (X : Finset V) (s n p q : ℕ) : Prop :=
  ∀ Y ⊆ X, Y.card=n → IndepCap G Y s → r*Y.card+p ≤ mass G Y+q

lemma At.mono {n p q : ℕ} (h : At G r X s n p q) (sub : Y ⊆ X) :
    At G r Y s n p q := fun _ z => h _ (z.trans sub)

lemma at_short {p q u v : ℕ} (hr : 11 ≤ r)
    (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r))
    (k : CliqueCap G X (r-1))
    (base : At G r X (s+1) ((s+1)*r) p q)
    (off : At G r X (s+1) ((s+1)*r-1) u v)
    (p1 : 2*r+q ≤ p+2) (p2 : 4+v ≤ r+u) :
    At G r X (s+2) ((s+2)*r-1) 0 0 := by
  intro Y sy n c
  have n' : Y.card+1=s*r+2*r := by
    rw [add_mul] at n; omega
  obtain ⟨x,hx,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  by_cases d : r ≤ deg G Y x
  · have b : Y.card*r ≤ mass G Y := cnt_sum G _ _ _ (fun _ hv => d.trans (low _ hv))
    simpa [mul_comm] using b
  have a := block_subset G hx
  have sub := (sdiff_subset (t := block G Y x)).trans sy
  have i := c.delete_block hx
  have cap := l _ sub i
  have m := card_sdiff_add_card_eq_card a
  have z := block_card G Y x
  rw [Nat.succ_mul] at cap
  have E := congrArg (fun w => r*w) m
  rw [mul_add] at E
  rcases (show deg G Y x = r-2 ∨ deg G Y x = r-1 by omega) with e|e
  · have b := base _ sub (by rw [Nat.succ_mul]; omega) i
    have f := complete_floor G (deg G Y x) a z (fun v hv => low v (a hv))
    rw [← z] at f
    have w := congrArg (fun u => u*(block G Y x).card)
      (show deg G Y x + 2 = r by omega)
    linarith only [f,b,w,E,p1,show (block G Y x).card+1=r by omega]
  · have b := off _ sub (by rw [Nat.succ_mul]; omega) i
    have f := two_cost (k.mono sy) (by omega) (c.pair_bound (j.mono sy)) a
      (by omega) (fun v hv => e ▸ low v (a hv))
    have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
      rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    have y : (Y \ block G Y x).card+1=s*r+r := by omega
    linarith only [b,f,E,p2,y,w,show (block G Y x).card=r by omega]

lemma at_exact {p q u v w z : ℕ} (C : Palette G r) (hr : 11 ≤ r)
    (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r))
    (k : CliqueCap G X (r-1))
    (base : At G r X (s+1) ((s+1)*r) p q)
    (off : At G r X (s+1) ((s+1)*r-1) u v)
    (p1 : w+2+q ≤ r+p+z) (p2 : w+12+v ≤ 4*r+u+z) (p3 : w ≤ (s+2)*r+z) :
    At G r X (s+2) ((s+2)*r) w z := by
  intro Y sy n c
  have n' : Y.card=s*r+2*r := by rw [n,add_mul]
  obtain ⟨x,hx,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  have a := block_subset G hx
  have sub := (sdiff_subset (t := block G Y x)).trans sy
  have i := c.delete_block hx
  have cap := l _ sub i
  have m := card_sdiff_add_card_eq_card a
  have ht := block_card G Y x
  rw [Nat.succ_mul] at cap
  have E := congrArg (fun a => r*a) m
  rw [mul_add] at E
  rcases lt_trichotomy (deg G Y x) r with hi|hi|hi
  · have e : deg G Y x = r-1 := by omega
    have f := two_cost (k.mono sy) (by omega) (c.pair_bound (j.mono sy)) a
      (by omega) (fun v hv => e ▸ low v (a hv))
    have b := base _ sub (by rw [Nat.succ_mul]; omega) i
    have y : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  · have f := four_cost C (by omega) (k.mono sy) (c.pair_bound (j.mono sy))
      a (by omega) (fun v hv => hi ▸ low v (a hv))
    have b := off _ sub (by rw [Nat.succ_mul]; omega) i
    omega
  · have b : Y.card*(r+1) ≤ mass G Y := cnt_sum G _ _ _ (fun _ hv => hi.trans_le (low _ hv))
    linarith only [b,n,p3]

lemma short4 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 4 (4*r-1) 0 0 := by
  exact at_short hr (C.limit_three (by omega) X) (C.limit_two X) k
    (p := 3*r) (q := 10) (u := 0) (v := 4)
    (fun _ hy e i => three_sharp C (by omega) i (k.mono hy) e)
    (fun _ hy e i => by
      rw [add_zero]
      exact short_three_lower C (by omega) i (k.mono hy) (by omega))
    (by omega) (by omega)

lemma short5 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r-1) 0 0 := by
  exact at_short hr (C.limit_four (by omega) X) (C.limit_three (by omega) X) k
    (p := 4*r) (q := 12)
    (fun _ hy e i => four_sharp C (by omega) i (k.mono hy) e) (short4 C hr k)
    (by omega) (by omega)

lemma exact5 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r) (4*r) 12 := by
  exact at_exact C hr (C.limit_four (by omega) X) (C.limit_three (by omega) X) k
    (p := 4*r) (q := 12)
    (fun _ hy e i => four_sharp C (by omega) i (k.mono hy) e) (short4 C hr k)
    (by omega) (by omega) (by omega)

lemma exact6 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1))
    (l : Limit G X 5 (5*r)) : At G r X 6 (6*r) (4*r) 12 :=
  at_exact C hr l (C.limit_four (by omega) X) k
    (exact5 C hr k) (short5 C hr k) (by omega) (by omega) (by omega)

lemma exact7 (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1))
    (l : Limit G X 6 (6*r)) (j : Limit G X 5 (5*r)) :
    At G r X 7 (7*r) (2*r) 12 := by
  exact at_exact C hr l j k (exact6 C hr k j) (u := 0) (v := 2*r)
    (fun _ hy e i => by
      rw [add_zero]
      exact (akp_short (by omega) i (k.mono hy) (by omega)).le)
    (by omega) (by omega) (by omega)

lemma Core.above_twelve (M : Core G r X a) : 12 < r := by
  have h := M.above_eleven
  by_contra! top
  have e : r=12 := by omega
  subst r
  have lo := M.lo
  have hi := M.hi
  have pay := M.pay
  by_cases u : a = 5
  · subst a
    have b := five_new M (by decide)
    omega
  have n := M.n
  obtain ⟨Y,sub,m,i,b⟩ := M.step (by omega)
  have k := M.cl
  have h₀ : 6 ≤ a := by omega
  have h₁ : a ≤ 9 := by omega
  clear lo
  interval_cases a
  · have := exact5 M.pal (by decide) k _ sub m i
    omega
  · have := exact6 M.pal (by decide) k
      (M.limit (b := 5) (by decide) (by decide)) _ sub m i
    omega
  · have := exact7 M.pal (by decide) k (M.limit (b := 6) (by decide) (by decide))
      (M.limit (b := 5) (by decide) (by decide)) _ sub m i
    omega
  · have := akp_at (by decide) i (k.mono sub) m
    omega

theorem through_twelve (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 12) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  by_cases six : r ≤ 6
  · exact through_six r hr six hn coloring
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨_,_,_,M⟩ := get_core (by omega) hn _ no
  exact M.above_twelve.not_ge le

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

lemma clique_of_max_mass (e : X.card^2 ≤ mass G X + X.card) :
    G.IsClique (X:Set V) := by
  intro x hx y hy ne
  by_contra no
  have a : Gᶜ.Adj x y := ⟨ne,no⟩
  have u := deg_le_of_mem a (show y ∈ X from hy)
  have l : deg Gᶜ X x ≤ mass Gᶜ X :=
    single_le_sum (f := deg Gᶜ X) (fun v _ => Nat.zero_le _) hx
  have := mass_compl G X
  omega

/-- Equality forces disjoint maximum cliques down to a residual cap of two.
A weight function avoids naming the family of cliques. -/
lemma tight_weight (hs : 2 ≤ s) (ht : 2 ≤ t) (i : IndepCap G X s) (c : CliqueCap G X t)
    (n : X.card = s*t+1) (eq : mass G X + 2 ≤ s*t*(t-1)+4*t)
    (w : V → ℕ) (p : ℕ)
    (h : ∀ A ⊆ X, A.card = t → G.IsClique (A:Set V) → p ≤ ∑ v ∈ A, w v) :
    (s-2)*p ≤ ∑ v ∈ X, w v := by
  induction s,hs using Nat.le_induction generalizing X with
  | base => simp
  | succ s hs ih =>
    obtain ⟨u,hu,low⟩ := X.exists_min_image (deg G X) (card_pos.mp (by omega))
    have t1 : t-1+1=t := by omega
    have hmin : deg G X u < t := by
      by_contra! z
      have m : X.card*t ≤ mass G X := cnt_sum G X X _ fun v hv => z.trans (low v hv)
      rw [n] at m
      nlinarith only [m,eq,Nat.mul_le_mul_right t hs,
        congrArg (fun z => (s+1)*t*z) t1]
    have sub := block_subset G hu
    have b := card_sdiff_add_card_eq_card sub
    rw [block_card,n,Nat.succ_mul] at b
    have step := i.delete_block hu
    have sz : (block G X u).card = t := by
      rw [block_card]
      by_contra no
      obtain ⟨Y,sy,ny,m⟩ := trim_cap (t := t) (by omega) step (by omega)
      have l := product_floor hs ht (step.mono sy) (c.mono (sy.trans sdiff_subset)) ny
      have a := complete_floor G (deg G X u) sub (block_card ..) (fun x hx => low x (sub hx))
      let k := (X \ block G X u).card - (s*t+1)
      have e : k + deg G X u + 1 = t := by unfold k; omega
      change mass G Y + 2*t*k ≤ _ at m
      have gain : t*(t-1) < (deg G X u)*(deg G X u+1)+2*t*k := by
        have e' : k + deg G X u = t-1 := by omega
        have : 1 ≤ k := by omega
        rw [← e',← e]
        nlinarith
      linarith only [gain,l,m,a,eq]
    have card := block_card G X u
    have nn : (X \ block G X u).card = s*t+1 := by omega
    have l := product_floor hs ht step (c.mono sdiff_subset) nn
    have a := cnt_sum G (block G X u) X (t-1) (fun x hx => by
      have := low x (sub hx)
      omega)
    have z := part_cnt G sub
    have y := mass_compl G (block G X u)
    rw [sz] at a y
    have e : mass G (X \ block G X u) + 2 ≤ s*t*(t-1)+4*t := by
      linarith only [z,a,y,eq,congrArg (fun x => t*x) t1,Nat.zero_le (mass Gᶜ (block G X u))]
    have cl : G.IsClique ((block G X u):Set V) := by
      apply clique_of_max_mass
      rw [sz]
      linarith only [l,z,a,eq,congrArg (fun x => t*x) t1]
    have rest := ih step (c.mono sdiff_subset) nn e
      (fun A ha => h _ (ha.trans sdiff_subset))
    rw [show s+1-2=s-2+1 by omega,add_one_mul,← sum_sdiff (f := w) sub]
    exact Nat.add_le_add rest (h _ sub sz cl)

lemma many_fives (M : Core G r X 5) (hr : 13 ≤ r)
    (w : V → ℕ) (price : ∀ I ⊆ X, I.card = 5 → G.IsIndepSet (I:Set V) →
      3 ≤ ∑ x ∈ I, w x) : (r-2)*3 ≤ ∑ x ∈ X, w x := by
  have c := M.pal
  have n := M.n
  have l := five_new M (by omega)
  obtain ⟨color,j,no,rfl⟩ := c.realized
  by_contra! small
  have lower (k : Fin r) (hk : k ∈ univ.erase j) :
      r*5*4+19 ≤ 2*((targetGraph color k).induce (X:Set V)).edgeFinset.card := by
    rw [← mass_eq]
    by_contra! bad
    have co (A : Finset V) (cl : (targetGraph color k).IsClique (A:Set V)) :
        (targetGraph color j).IsIndepSet (A:Set V) := by
      intro x hx y hy ne a
      obtain ⟨_,p⟩ := cl hx hy ne
      obtain ⟨_,q⟩ := a
      exact (mem_erase.mp hk).1 (p.symm.trans q)
    exact small.not_ge (tight_weight (s:=r) (t:=5) (by omega) (by decide)
      ((palette_of_no color k c.hr no).cap X)
      (fun A ha cl => M.cap _ ha (co _ cl)) (by omega) (by omega)
      w 3 fun A ha sz cl => price A ha sz (co _ cl))
  have bill := sum_le_sum lower
  rw [sum_const, ← mul_sum (a := 2), sum_other_colors,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at bill
  simp only [smul_eq_mul] at bill
  have eq : 2*((targetGraph color j)ᶜ.induce (X:Set V)).edgeFinset.card =
      mass (targetGraph color j)ᶜ X := by
    rw [mass_eq]
    congr 2
    ext e
    simp
  rw [eq] at bill
  have part := mass_compl (targetGraph color j) X
  rw [n] at part l
  nlinarith [show r-1+1=r by omega]

lemma five_surplus (M : Core G r X 5) (hr : 13 ≤ r) :
    mass G X ≤ r*X.card + 6*r+18 := by
  have bill := M.pal.other_budget (by omega) M.cap M.n
  rw [M.n] at bill ⊢
  have q : r-1+1=r := by omega
  nlinarith only [bill,q,congrArg (fun a => r*a) q]

lemma five_degree (M : Core G r X 5) (hr : 13 ≤ r) (hx : x ∈ X) : r+1 ≤ deg G X x := by
  by_contra! h
  have low := five_low_few M (by omega) hx (le_antisymm (by omega) (M.mindeg hx))
  have high := five_surplus M hr
  omega

def extra (G : SimpleGraph V) (X : Finset V) (r : ℕ) (x : V) := deg G X x - (r+1)

lemma five_affordable (M : Core G r X 5) (hr : 13 ≤ r) :
    ∃ I : Finset V, I.card = 5 ∧ Base G X I ∧ ∑ i ∈ I, extra G X r i ≤ 2 := by
  by_contra! no
  have l := many_fives M hr (extra G X r) (fun I sub sz ind =>
    no I sz ⟨sub,ind,by rw [sz]; exact M.cap⟩)
  have e : ∑ i ∈ X, (extra G X r i + (r+1)) = mass G X :=
    sum_congr rfl fun i hi => Nat.sub_add_cancel (five_degree M hr hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at e
  have h := five_surplus M hr
  rw [M.n] at h e
  nlinarith [show r-2+2=r by omega]

/-- Two thresholds on the numbers missed in each private clique. -/
def strong5 (z : Bool) (b : ℕ) := if z = true ∧ b=4 then 1 else 2
def weak5 (z : Bool) (b : ℕ) :=
  if b=0 then 2 else if z=true ∧ b=4 then 3 else if z=true ∧ b=1 then 6 else 4

lemma split5 {f g : ℕ} (z : Bool) (size : a+b ≤ 5)
    (bill : f*g ≤ a*b+f+g) (p : strong5 z a < f) (q : strong5 z b < g) :
    f ≤ weak5 z a := by
  have bad (u v d : ℕ) (hu : u ≤ f) (hv : v ≤ g) (hd : a*b ≤ d)
      (hu' : 1 ≤ u) (hv' : 1 ≤ v) (lt : d+u+v < u*v) : False := by
    nlinarith [Nat.mul_le_mul hu hv,Nat.mul_le_mul hu' (show g-v ≤ g-v from le_rfl),
      Nat.mul_le_mul hv' (show f-u ≤ f-u from le_rfl)]
  have d : a*b ≤ 6 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  unfold strong5 at p q
  unfold weak5
  by_contra! no
  by_cases l : z=true ∧ b=4
  · have : a*b ≤ 4 := by obtain ⟨_,rfl⟩ := l; omega
    by_cases aa : a = 0
    · exact bad 3 2 0 (by split_ifs at p <;> omega) (by split_ifs at q; omega)
        (by simp [aa]) (by decide) (by decide) (by decide)
    obtain ⟨rfl,b4⟩ := l
    have : a=1 := by omega
    exact bad 7 2 4 (by simp [this] at no; omega) (by split_ifs at q <;> omega)
      (by rw [this,b4]) (by decide) (by decide) (by decide)
  have v : 3 ≤ g := by rw [ite_eq_right l] at q; omega
  by_cases t : a=0 ∨ z=true ∧ a=4
  · have e : a*b ≤ 4 := by rcases t with u|⟨_,u⟩ <;> rw [u] <;> omega
    by_cases u : a=0
    · exact bad 3 3 0 (by simp [u] at no; omega) v (by simp [u])
        (by decide) (by decide) (by decide)
    have m : f ≤ 3 := by
      by_contra! h
      exact bad 4 3 4 h v e (by decide) (by decide) (by decide)
    split_ifs at no <;> omega
  rw [ite_eq_right (fun u => t (.inl u)), ite_eq_right (fun u => t (.inr u))] at no
  exact bad 5 3 6 (by split_ifs at no <;> omega) v d (by decide) (by decide) (by decide)

lemma super_bill (C : Palette G r) (cl : G.IsClique (A:Set V))
    (d : Disjoint A B) (p : A.card + b = r-1) :
    2*(r-1)*B.card + B.card + mass G B ≤
      2*(r-1)*(b+1) + B.card^2 + 2*cnt Gᶜ B A := by
  have f := C.small_mass (A ∪ B)
  have e : mass Gᶜ A = 0 := indep_mass (by simpa)
  rw [card_union_of_disjoint d, mass_union Gᶜ d, e] at f
  have h : A.card + (b+1)=r := by have := C.hr; omega
  linarith only [f, mass_compl G B,congrArg (fun u => u*(r-1)) h]

lemma super_visit (C : Palette G r) (c : IndepCap G X 5) (i : V)
    (cl : G.IsClique (A:Set V)) (p : A.card + b = r-1) (t u : ℕ) (h : t ≤ u) :
    let k := (visits G X A i t).card
    let m := (visits G X A i u).card
    2*(r-1)*m + 3*m + 2*k*u ≤ 10 + 2*(r-1)*(b+1) + m^2 + 2*m*u + 2*k*t := by
  let K := visits G X A i t
  let M := visits G X A i u
  have d : Disjoint A M := Finset.disjoint_right.mpr fun _ hz =>
    (mem_sdiff.mp (mem_filter.mp hz).1).2
  have l : K ⊆ M := visits_mono _ _ _ _ h
  have b1 := super_bill C cl d p
  have b2 := cnt_ub Gᶜ K A t fun _ hv => (mem_filter.mp hv).2.2
  have b3 := cnt_ub Gᶜ (M \ K) A u fun _ hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.2
  have b4 := cnt_sdiff (G := Gᶜ) l A
  have b5 := card_sdiff_add_card_eq_card l
  dsimp only
  change 2*(r-1)*M.card + 3*M.card + 2*K.card*u ≤ 10 +
    2*(r-1)*(b+1) + M.card^2 + 2*M.card*u + 2*K.card*t
  have lo := floor_mass (c.mono (show M ⊆ X from (filter_subset ..).trans sdiff_subset)) 1
  linarith only [lo,b1,b2,b3,b4,congrArg (fun z => z*u) b5]


def premium (z : Bool) (b : ℕ) := if z=true ∧ b=1 then 1 else 0

lemma super_arith {m k e : ℕ} (hr : 13 ≤ r) (z : Bool) (he : e ≤ 2) (h : k ≤ m)
    (l : m ≤ b+3+e) (zero : b=0 → m=0)
    (tie : b=4 → e=2 → z=true) (one : z=true → b=1 → e=0)
    (bill : 2*(r-1)*m + m + 2*k*weak5 z b ≤
      2*(r-1)*(b+1) + m^2 + 2*m*weak5 z b + 2*k*strong5 z b)
    (sup : 2*(r-1)*m + 3*m + 2*k*weak5 z b ≤ 10+
      2*(r-1)*(b+1) + m^2 + 2*m*weak5 z b + 2*k*strong5 z b) :
    k+m ≤ 4*b+premium z b := by
  by_contra! bad
  have hb : b ≤ 4 := by omega
  have lb : 1 ≤ b := by omega
  have hm : b+1 ≤ m := by omega
  have pull : 24*m + m + 2*k*weak5 z b ≤
      24*(b+1) + m^2 + 2*m*weak5 z b + 2*k*strong5 z b := by
    have w := Nat.mul_le_mul_left (r-1-12) hm
    have q : r-1-12+12=r-1 := by omega
    linarith only [w,bill,congrArg (fun a => a*m) q,congrArg (fun a => a*(b+1)) q]
  have pull' : 24*m + 3*m + 2*k*weak5 z b ≤ 10+
      24*(b+1) + m^2 + 2*m*weak5 z b + 2*k*strong5 z b := by
    have w := Nat.mul_le_mul_left (r-1-12) hm
    have q : r-1-12+12=r-1 := by omega
    linarith only [w,sup,congrArg (fun a => a*m) q,congrArg (fun a => a*(b+1)) q]
  have mm : m ≤ 9 := by omega
  clear bill sup
  cases z <;> interval_cases b <;>
    norm_num [weak5,strong5,premium] at tie one pull pull' bad <;>
    first | omega | (interval_cases m <;> omega)

lemma super_local (C : Palette G r) (hr : 13 ≤ r) (c : IndepCap G X 5) (flag : Bool)
    (h : Few G X r 3) (sub : A ⊆ X) (hi : i ∈ A) (cl : G.IsClique (A:Set V))
    {e : ℕ} (he : e ≤ 2) (tie : b=4 → e=2 → flag=true)
    (one : flag=true → b=1 → e=0) (di : deg G X i ≤ r+1+e) (p : A.card+b=r-1) :
    4*A.card+(visits G X A i (strong5 flag b)).card+(visits G X A i (weak5 flag b)).card ≤
      4*(r-1)+premium flag b := by
  have le : strong5 flag b ≤ weak5 flag b := by unfold strong5 weak5; split_ifs <;> omega
  have l := visit_bound sub hi cl (weak5 flag b)
  have z (zero : b=0) : (visits G X A i (weak5 flag b)).card = 0 := by
    by_contra no
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
    obtain ⟨m,_,one⟩ := mem_filter.mp hx
    obtain ⟨u,out⟩ := mem_sdiff.mp m
    have w := h (insert x A) (insert_subset_iff.mpr ⟨u,sub⟩) (by
      rw [card_insert_of_notMem out]; omega)
    have g : mass Gᶜ A = 0 := indep_mass (by simpa)
    rw [mass_insert Gᶜ out,g] at w
    simp [weak5,zero] at one
    omega
  have q := super_arith hr flag he (card_le_card (visits_mono G X A i le))
    (by omega : (visits G X A i (weak5 flag b)).card ≤ b+3+e) z tie one
    (visit_bill C X i cl p _ _ le) (super_visit C c i cl p _ _ le)
  omega

def price5 (flag : Bool) (G : SimpleGraph V) (X I : Finset V) (r : ℕ) (x i : V) : ℕ :=
  charge G X I x i (strong5 flag (deficit G X I r i)) +
  charge G X I x i (weak5 flag (deficit G X I r i))

lemma price5_double (flag : Bool) (C : Palette G r) (k : CliqueCap G X (r-1)) (B : Base G X I)
    (small : (∑ i ∈ I, deficit G X I r i) ≤ 5) (hx : x ∈ X) (h : (Davis617.support G I x).card = 2) :
    2 ≤ ∑ i ∈ I, price5 flag G X I r x i := by
  obtain ⟨i,j,ne,w⟩ := card_eq_two.mp h
  obtain ⟨hi,hj,oi,oj,ai,aj⟩ := B.double_out ne w
  have prod := double_budget C (row_disjoint _ _ _ ne) (B.row_cl hi) (B.row_cl hj) oi oj
    (deficit_eq k B hi) (deficit_eq k B hj) (B.two_cap hx ne w)
  have sub : ({i,j}:Finset V) ⊆ I := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  apply le_trans _ (sum_le_sum_of_subset (f := price5 flag G X I r x) sub)
  rw [sum_pair ne]
  have eq (v : V) (t : ℕ) (o : x ∉ row G X I v) (ed : G.Adj v x) :
      charge G X I x v t = if deg Gᶜ (row G X I v) x ≤ t then 1 else 0 := by
    simp [charge,visits,ed,hx,o]
  have du := (sum_le_sum_of_subset (f := deficit G X I r) sub).trans small
  rw [sum_pair ne] at du
  have alt := split5 flag du prod
  rw [add_comm] at du
  rw [mul_comm,mul_comm (deficit G X I r i),add_right_comm] at prod
  have rev := split5 flag du prod
  have l (a : ℕ) : strong5 flag a ≤ weak5 flag a := by unfold strong5 weak5; split_ifs <;> omega
  have p := l (deficit G X I r i)
  have q := l (deficit G X I r j)
  simp only [price5,fun t => eq i t oi ai,fun t => eq j t oj aj]
  split_ifs <;> omega

lemma price5_sum (flag : Bool) (G : SimpleGraph V) (X I : Finset V) (i : V) (r : ℕ) :
    ∑ x ∈ X, price5 flag G X I r x i =
      (visits G X (row G X I i) i (strong5 flag (deficit G X I r i))).card +
      (visits G X (row G X I i) i (weak5 flag (deficit G X I r i))).card := by
  have eq (t : ℕ) :
      ∑ x ∈ X, charge G X I x i t = (visits G X (row G X I i) i t).card := by
    have sub : visits G X (row G X I i) i t ⊆ X := (filter_subset ..).trans sdiff_subset
    simp only [charge,sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp only [price5,sum_add_distrib,eq]


lemma sum_deficit (M : Core G r X a) (B : Base G X I) (sz : I.card = a) :
    (∑ i ∈ I, deficit G X I r i) + 2 ≤ a + ∑ i ∈ I, extra G X r i := by
  have l := row_total B
  have u := sum_le_sum (s:=I) (fun i (_ : i ∈ I) =>
    show deg G X i + 1 ≤ r+2 + extra G X r i by unfold extra; omega)
  have e := sum_congr (s₁:=I) rfl (fun i hi => deficit_eq M.cl B hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at e
  rw [sum_add_distrib (s := I) (f := fun _ => r+2),sum_const,smul_eq_mul,sz] at u
  rw [M.n] at l
  linarith only [l,u,e,congrArg (fun b => a*b) (show r-1+1=r by have := M.hr; omega)]

lemma choose_flag (I : Finset V) (b e : V → ℕ) (sb : (∑ i ∈ I, b i) ≤ 5)
    (se : (∑ i ∈ I, e i) ≤ 2) :
    ∃ flag : Bool, (∀ i ∈ I, b i = 4 → e i = 2 → flag=true) ∧
      (∀ i ∈ I, flag=true → b i = 1 → e i = 0) ∧
      (∑ i ∈ I, premium flag (b i)) ≤ 1 := by
  by_cases h : ∃ i ∈ I, b i = 4 ∧ e i = 2
  · obtain ⟨i,hi,p,q⟩ := h
    refine ⟨true,fun _ _ _ _ => rfl,?_,?_⟩
    · intro j hj _ d
      have t := sum_erase_add I e hi
      have l : e j ≤ ∑ k ∈ I.erase i, e k :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨by rintro rfl; omega,hj⟩)
      omega
    · rw [← sum_erase_add I _ hi]
      have l := sum_le_sum (s:=I.erase i)
        (fun j _ => show premium true (b j) ≤ b j by unfold premium; split <;> omega)
      have t := sum_erase_add I b hi
      rw [p]
      rw [show premium true 4 = 0 by decide]
      omega
  push Not at h
  refine ⟨false,fun i hi p q => False.elim (h _ hi p q),by simp,?_⟩
  simp [premium]

lemma no_five_core (M : Core G r X 5) (hr : 13 ≤ r) : False := by
  obtain ⟨I,sz,B,cheap⟩ := five_affordable M hr
  have small : (∑ i ∈ I, deficit G X I r i) ≤ 5 := by have := sum_deficit M B sz; omega
  obtain ⟨flag,tie,one,prem⟩ := choose_flag I _ _ small cheap
  have cover (x : V) (hx : x ∈ X) :
      6 ≤ 2*(Davis617.support G I x).card + 4*solo G X I x + ∑ i ∈ I, price5 flag G X I r x i := by
    have u := B.nbr hx
    by_cases one : (Davis617.support G I x).card = 1
    · have := B.solo_pos hx one; omega
    by_cases two : (Davis617.support G I x).card = 2
    · have := price5_double flag M.pal M.cl B small hx two; omega
    omega
  have total := sum_le_sum cover
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    Local617.support_total G X I B.sub,solo_total,sum_comm (s := X) (t := I)] at total
  have each (i : V) (hi : i ∈ I) :
      2*(deg G X i+1) + 4*(row G X I i).card + (∑ x ∈ X, price5 flag G X I r x i) ≤
        6*r + 2*extra G X r i + premium flag (deficit G X I r i) := by
    have q := super_local M.pal hr M.cap flag (M.three_missing (by omega)) (row_sub ..)
      (B.row_mem hi) (B.row_cl hi) ((single_le_sum (fun _ _ => Nat.zero_le _) hi).trans cheap)
      (tie i hi) (one i hi) (by unfold extra; omega) (deficit_eq M.cl B hi)
    rw [price5_sum]
    have u : deg G X i ≤ r+1+extra G X r i := by unfold extra; omega
    omega
  have f := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum (a := 2), ← mul_sum (a := 4), ← mul_sum (a := 2)] at f
  rw [mul_comm X.card] at total
  have t := total.trans f
  rw [M.n,sz] at t
  omega


lemma two_gaps_upper (C : Palette G r) (_ha : A ⊆ X) (n : A.card=r) (bad : mass Gᶜ A < 6)
    (hi : I ⊆ X \ A) : cnt G I A ≤ 2*I.card + 1 := by
  have pair (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ I) (ne : x ≠ y) :
      deg G A x + deg G A y ≤ 5 := by
    have d : Disjoint A ({x,y}:Finset V) := by
      apply Finset.disjoint_right.mpr
      intro w hw
      rcases mem_insert.mp hw with rfl|m
      · exact (mem_sdiff.mp (hi hx)).2
      obtain rfl := mem_singleton.mp m
      exact (mem_sdiff.mp (hi hy)).2
    have v := C.contacts d (d := 0) (by omega)
    simp only [cnt,sum_pair ne,card_insert_of_notMem (show x ∉ ({y}:Finset V) by simp [ne]),
      card_singleton,mul_zero] at v
    omega
  have each (x : V) (hx : x ∈ I) : deg G A x ≤ 3 := by
    have out := (mem_sdiff.mp (hi hx)).2
    have v := C.small_mass (insert x A)
    rw [mass_insert _ out,card_insert_of_notMem out,n] at v
    have q := deg_compl G out
    rw [n] at q
    have hr := C.hr
    linarith only [bad,v,q,show r-1+1=r by omega]
  by_cases lo : ∀ v ∈ I, deg G A v ≤ 2
  · have := cnt_ub G I A 2 lo
    omega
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

lemma prevent_few (C : Palette G r) (c : IndepCap G X a)
    (a0 : 1 ≤ a) (h : 2*a+1 < r) (l : Limit G X (a-1) t)
    (big : t+r < X.card) : Few G X r 3 := by
  intro A ha n
  by_contra! bad
  have no : ¬IndepCap G (X \ A) (a-1) := by
    intro u
    have := l _ sdiff_subset u
    have e := card_sdiff_add_card_eq_card ha
    omega
  unfold IndepCap at no
  push Not at no
  obtain ⟨I,hi,ind,sz⟩ := no
  have sub : I ⊆ X := hi.trans sdiff_subset
  have cap := c I sub ind
  have cov := c.le_of_cover sub ind (by omega : I.card = a)
    (B := A) (fun _ hv => mem_sdiff.mpr ⟨ha hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at cov
  have u := two_gaps_upper C ha n bad hi
  omega

lemma three_short_limit (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    Limit G X 3 (3*r-1) := by
  intro Y sub c
  by_contra! big
  have f := prevent_few C c (by decide) (by omega) (limit_two_short C (by omega) (k.mono sub))
    (by omega)
  exact big.not_ge (limit_three_few C hr (k.mono sub) f Y Subset.rfl c)

lemma four_exact_gain (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 4 (4*r) (4*r) 3 := by
  intro Y sub n c
  have f := prevent_few C c (by decide) (by omega) (three_short_limit C hr (k.mono sub))
    (by omega)
  have := four_few_mass C hr c (k.mono sub) f n
  omega

lemma cnt_clique_contact (C : Palette G r) (d : Disjoint A B) (n : A.card=r)
    (f : mass Gᶜ A < 6) (cl : G.IsClique (B:Set V)) :
    cnt G B A ≤ B.card+2 := by
  have u := C.small_mass (A ∪ B)
  have b : mass Gᶜ B = 0 := indep_mass (by simpa)
  rw [card_union_of_disjoint d,mass_union _ d,b,n] at u
  have t := cnt_compl G d
  rw [n] at t
  have e : r-1+1=r := by have := C.hr; omega
  linarith only [u,t,f,congrArg (fun a => a*B.card) e]

lemma row_disjoint_low (M : Core G r X a) (ha : A ⊆ X) (n : A.card=r)
    (bad : mass Gᶜ A < 6) (B : Base G X I) (sz : I.card = a) (sub : I ⊆ X \ A)
    (eq : r = 2*a+1) (hi : i ∈ I) : (row G X I i).card ≤ 5 := by
  let R := row G X I i
  have cl : G.IsClique (R:Set V) := B.row_cl hi
  have sr : R ⊆ X := row_sub ..
  have low : 2 ≤ (A ∩ R).card := by
    have l := two_gaps_upper M.pal ha n bad ((erase_subset i I).trans sub)
    have c : (A \ R).card ≤ cnt G (A \ R) (I.erase i) := by
      have l' := cnt_sum G (A \ R) (I.erase i) 1 fun x hx => by
        obtain ⟨hx',out⟩ := mem_sdiff.mp hx
        have u : x ∉ I := fun e => (mem_sdiff.mp (sub e)).2 hx'
        have v := B.nbr (ha hx')
        by_contra! poor
        apply out
        refine mem_filter.mpr ⟨ha hx',?_⟩
        apply eq_singleton_iff_unique_mem.mpr
        have h (y : V) (hy : y ∈ Davis617.support G I x) : y = i := by
          obtain ⟨a,b⟩ := mem_filter.mp hy
          by_contra ne
          have e := b.resolve_left (fun p => u (p ▸ a))
          exact poor.not_ge (deg_le_of_mem e.symm (mem_erase.mpr ⟨ne,a⟩))
        obtain ⟨y,hy⟩ := card_pos.mp v
        exact ⟨h y hy ▸ hy,h⟩
      simpa using l'
    rw [symm_cnt] at c
    have m := cnt_mono G (show I.erase i ⊆ I.erase i from Subset.rfl)
      (sdiff_subset (s:=A) (t:=R))
    have b := card_sdiff_add_card_inter A R
    have f := card_erase_add_one hi
    omega
  have d : Disjoint A (R \ A) := disjoint_sides (show R \ A ⊆ R \ A from Subset.rfl)
  have x : cnt G (R \ A) A ≤ (R \ A).card+2 :=
    cnt_clique_contact M.pal d n bad
      (fun _ hx _ hy => cl (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)
  have y := cnt_sum G (R \ A) A 2 fun v hv => by
    apply low.trans
    apply card_le_card
    intro w hw
    obtain ⟨ma,mr⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨ma,cl (mem_sdiff.mp hv).1 mr
      (fun p => (mem_sdiff.mp hv).2 (p ▸ ma))⟩
  have u : (R ∩ A).card ≤ 3 := by
    have q := M.pal.small_mass (insert i A)
    have out := (mem_sdiff.mp (sub hi)).2
    rw [mass_insert _ out,card_insert_of_notMem out,n] at q
    have v := deg_compl G out
    rw [n] at v
    have ro := B.row_mem hi
    have le : (R ∩ A).card ≤ deg G A i := by
      apply card_le_card
      intro j hj
      obtain ⟨a,b⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨b,cl ro a (fun p => out (p ▸ b))⟩
    linarith only [q,v,bad,le,show r-1+1=r by have := M.hr; omega]
  have := card_sdiff_add_card_inter R A
  change R.card ≤ 5
  omega

lemma few_near_regular (M : Core G r X a) (eq : r=2*a+1)
    (lo : ∀ x ∈ X, d ≤ deg G X x)
    (pay : mass G X + a*(d+6) < d*X.card + 2*X.card) : Few G X r 3 := by
  intro A ha n
  by_contra! bad
  obtain ⟨I,sub,sz,B⟩ := M.avoid ha n.le
  have p := row_total B
  have l := sum_le_sum (s:=I) (fun i hi => row_disjoint_low M ha n bad B sz sub eq hi)
  rw [sum_const,smul_eq_mul,sz] at l
  rw [sum_add_distrib (s:=I) (f:=deg G X),sum_const,smul_eq_mul,sz] at p
  have s := cnt_sdiff (G:=G) B.sub X
  have w := cnt_sum G (X \ I) X d (fun v hv => lo v (mem_sdiff.mp hv).1)
  have c := card_sdiff_add_card_eq_card B.sub
  rw [sz] at c
  unfold mass cnt at *
  linarith only [p,l,s,w,pay,congrArg (fun a => a*d) c]

lemma few_six (M : Core G 13 X 6) (lo : ∀ x ∈ X, 14 ≤ deg G X x) : False := by
  have n := M.n
  have pay := M.pay
  have f := few_near_regular M rfl lo (by omega)
  obtain ⟨I,sz,B,u⟩ := cheap_base M 14 lo (by omega)
  have b := price_bound M.pal (by decide) M.cl f B (fun _ => 0) (by simp) u
  simp [n,sz] at b

def sur (G : SimpleGraph V) (X : Finset V) (d : ℕ) (x : V) := deg G X x - d

lemma sur_sum (lo : ∀ x ∈ X, d ≤ deg G X x) :
    (∑ x ∈ X, sur G X d x) + d*X.card = mass G X := by
  have l : ∑ x ∈ X, (sur G X d x + d) = mass G X :=
    sum_congr rfl fun x hx => Nat.sub_add_cancel (lo x hx)
  rwa [sum_add_distrib,sum_const,smul_eq_mul,mul_comm X.card] at l

lemma contact_max_low (c : PairBound G X t) (ha : A ⊆ X) (cl : G.IsClique (A:Set V))
    (k : CliqueCap G X A.card) (hx : x ∈ X \ A)
    (surp : (∑ v ∈ X, sur G X d v) ≤ b)
    (wide : t + 2*(d+1) + 3*b < X.card + A.card) :
    X.card + deg G A x ≤ t + deg G X x + d + 2 := by
  have u (v : V) (hv : v ∈ X) : deg G X v ≤ d+b := by
    have l := (single_le_sum (f:=sur G X d) (fun _ _ => Nat.zero_le _) hv).trans surp
    unfold sur at l
    omega
  obtain ⟨v,hv,hi⟩ := maximum_contact c ha cl k hx
  have upper : deg G A x + b < A.card := by
    have l := u _ (ha hv)
    have p := u _ (mem_sdiff.mp hx).1
    omega
  have n := card_sdiff_add_card_eq_card (nbrs_sub G A x)
  have ex : ∃ v ∈ A \ nbrs G A x, deg G X v ≤ d := by
    by_contra! bad
    have sub : A \ nbrs G A x ⊆ X := sdiff_subset.trans ha
    have m := (sum_le_sum_of_subset (f:=sur G X d) sub).trans surp
    have a := sum_le_sum (s:=A \ nbrs G A x)
      (fun v hv => show 1 ≤ sur G X d v by have := bad _ hv; unfold sur; omega)
    rw [sum_const,smul_eq_mul] at a
    change (A \ nbrs G A x).card + deg G A x = A.card at n
    omega
  obtain ⟨y,hy,le⟩ := ex
  have sy := (mem_sdiff.mp hy).1
  have ne : x ≠ y := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ sy)
  have h : ¬G.Adj x y := fun e => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨sy,e⟩)
  have l := common_overlap c (mem_sdiff.mp hx).1 (ha sy) ne h
    ((nbrs_sub G A x).trans ha) (fun _ e => nbrs_adj e)
    (fun z hz => cl sy (nbrs_sub G A x hz) (fun e => h (e.symm ▸ nbrs_adj hz)))
  change X.card + deg G A x ≤ _ at l
  omega

lemma four_slight (C : Palette G r) (hr : 13 ≤ r) (c : IndepCap G X 4)
    (k : CliqueCap G X (r-1)) (n : X.card + 1 = 4*r) (low : ∀ x ∈ X, r ≤ deg G X x) :
    r*X.card+4 ≤ mass G X := by
  by_contra! cheap
  have extra : ∑ v ∈ X, sur G X r v ≤ 3 := by have := sur_sum low; omega
  obtain ⟨A,sa,cl,top⟩ := max_clique G X
  have card : A.card = r-1 := by
    have h := k A sa cl
    by_contra no
    have b := akp (r:=r-1) (by omega) c (fun Y sy a => (top _ sy a).trans (by omega))
    linarith only [b,cheap,n,hr,congrArg (fun a => a*X.card) n,
      congrArg (fun a => a*X.card) (show r-1+1=r by omega)]
  have no : ¬IndepCap G (X \ A) 3 := by
    intro i
    have u := three_short_limit C (by omega) k _ sdiff_subset i
    have w := card_sdiff_add_card_eq_card sa
    omega
  unfold IndepCap at no
  push Not at no
  obtain ⟨I,hi,ind,z⟩ := no
  have s := c I (hi.trans sdiff_subset) ind
  have sz : I.card = 4 := by omega
  have cov := c.le_of_cover (hi.trans sdiff_subset) ind sz (B:=A)
    (fun _ hv => mem_sdiff.mpr ⟨sa hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at cov
  have bound := c.pair_bound (limit_two_short C (by omega) k)
  have m := (sum_le_sum_of_subset (f:=sur G X r) (hi.trans sdiff_subset)).trans extra
  have l (x : V) (hx : x ∈ I) : deg G A x ≤ 2 + sur G X r x := by
    have a := contact_max_low bound sa cl top (hi hx) extra (by omega)
    unfold sur
    omega
  have t := sum_le_sum l
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at t
  unfold cnt at cov
  omega

lemma short4_plus (C : Palette G r) (hr : 13 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 4 (4*r-1) 4 0 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · rw [add_zero]
    exact four_slight C hr c (k.mono sy) (by omega) low
  push Not at low
  obtain ⟨x,hx,h⟩ := low
  have u (v : V) (hv : v ∈ Y) : r-1 ≤ deg G Y v := by
    have b := three_short_limit C (by omega) k _ (sdiff_subset.trans sy) (c.delete_block hv)
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have eq : (block G Y x).card = r := by rw [block_card]; have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (limit_two_short C (by omega) (k.mono sy)))
    a eq (fun v hv => u _ (a hv))
  have r1 := short_three_lower C (by omega) (c.delete_block hx) (k.mono sub) (by omega)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega

lemma at_exact_plus {p q u v w z : ℕ} (C : Palette G r) (hr : 11 ≤ r)
    (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r-1))
    (k : CliqueCap G X (r-1))
    (base : At G r X (s+1) ((s+1)*r) p q)
    (off : At G r X (s+1) ((s+1)*r-1) u v)
    (p1 : w+q ≤ r+p+z) (p2 : w+8+v ≤ 4*r+u+z) (p3 : w ≤ (s+2)*r+z) :
    At G r X (s+2) ((s+2)*r) w z := by
  intro Y sy n c
  have n' : Y.card=s*r+2*r := by rw [n,add_mul]
  obtain ⟨x,hx,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  have a := block_subset G hx
  have sub := (sdiff_subset (t := block G Y x)).trans sy
  have i := c.delete_block hx
  have cap := l _ sub i
  have m := card_sdiff_add_card_eq_card a
  have ht := block_card G Y x
  rw [Nat.succ_mul] at cap
  have ts : 1 ≤ s := by
    by_contra! zero
    have eq0 : s = 0 := by omega
    subst s
    simp only [zero_mul] at n'
    have := limit_two_short C (by omega) k Y sy c
    omega
  have pos : 0 < s*r := Nat.mul_pos ts (by omega)
  have E := congrArg (fun a => r*a) m
  rw [mul_add] at E
  rcases lt_trichotomy (deg G Y x) r with hi|hi|hi
  · have e : deg G Y x = r-1 := by omega
    have f := two_cost (k.mono sy) (by omega) (c.pair_bound (j.mono sy)) a
      (by omega) (fun v hv => e ▸ low v (a hv))
    have b := base _ sub (by rw [Nat.succ_mul]; omega) i
    have y : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  · have f := four_cost C (by omega) (k.mono sy) (c.pair_bound (j.mono sy))
      a (by omega) (fun v hv => hi ▸ low v (a hv))
    have b := off _ sub (by rw [Nat.succ_mul]; omega) i
    omega
  · have b : Y.card*(r+1) ≤ mass G Y := cnt_sum G _ _ _ (fun _ hv => hi.trans_le (low _ hv))
    linarith only [b,n,p3]


lemma sharp5 (C : Palette G r) (hr : 13 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r) (4*r) 4 := by
  exact at_exact_plus C (by omega) (C.limit_four (by omega) X) (three_short_limit C (by omega) k) k
    (four_exact_gain C (by omega) k) (short4_plus C hr k)
    (by omega) (by omega) (by omega)

lemma sharp6 (C : Palette G r) (hr : 13 ≤ r) (k : CliqueCap G X (r-1))
    (l : Limit G X 5 (5*r)) : At G r X 6 (6*r) (4*r) 12 :=
  exact6 C (by omega) k l

lemma nice7 (C : Palette G r) (hr : 13 ≤ r) (k : CliqueCap G X (r-1))
    (l : Limit G X 6 (6*r)) (j : Limit G X 5 (5*r)) :
    At G r X 7 (7*r) (4*r) 12 := by
  have ss : At G r X 6 (6*r-1) 0 0 := at_short (by omega) j (C.limit_four (by omega) X)
    k (sharp5 C hr k) (short5 C (by omega) k) (by omega) (by omega)
  exact at_exact C (by omega) l j k (exact6 C (by omega) k j) ss
    (by omega) (by omega) (by omega)

lemma exact_gain (C : Palette G r) (hr : 11 ≤ r) (k : CliqueCap G X (r-1))
    (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r)) :
    At G r X (s+2) ((s+2)*r) r 2 := by
  exact at_exact C hr l j k (p:=0) (q:=0) (u:=0) (v:=2*r)
    (fun _ hy e i => by simpa using akp_at (by omega) i (k.mono hy) e)
    (fun _ hy e i => by rw [add_zero]; exact (akp_short (by omega) i (k.mono hy) (by rw [Nat.succ_mul] at *; omega)).le)
    (by omega) (by omega) (by rw [add_mul]; omega)

lemma Core.above_thirteen (M : Core G r X a) : 13 < r := by
  have h := M.above_twelve
  by_contra! top
  have e : r=13 := by omega
  subst r
  have lo := M.lo
  have hi := M.hi
  have pay := M.pay
  have n := M.n
  have k := M.cl
  have small : mass G X < 13*X.card+X.card := by
    by_contra! big
    rcases (show a = 5 ∨ a = 6 by omega) with u|u
    · subst a
      exact no_five_core M (by decide)
    · subst a
      have low : ∀ x ∈ X, 14 ≤ deg G X x := by
        intro x hx
        by_contra! bad
        have m := card_sdiff_add_card_eq_card (block_subset G hx)
        have sz : (block G X x).card = 14 := by rw [block_card]; have := M.mindeg hx; omega
        have base := sharp5 M.pal (by decide) k _ sdiff_subset (by omega) (M.cap.delete_block hx)
        have f := four_cost M.pal (by decide) k (M.cap.pair_bound (M.pal.limit_four (by decide) X))
          (block_subset G hx) sz (fun v hv => M.mindeg (block_subset G hx hv))
        omega
      exact few_six M low
  obtain ⟨Y,sub,m,i,b⟩ := M.step small
  have h₀ : 5 ≤ a := by omega
  have h₁ : a ≤ 10 := by omega
  interval_cases a
  · exact no_five_core M (by decide)
  · have := sharp5 M.pal (by decide) k _ sub m i
    omega
  · have := exact6 M.pal (by decide) k
      (M.limit (b := 5) (by decide) (by decide)) _ sub m i
    omega
  · have := nice7 M.pal (by decide) k (M.limit (b := 6) (by decide) (by decide))
      (M.limit (b := 5) (by decide) (by decide)) _ sub m i
    omega
  · have := exact_gain (s:=6) M.pal (by decide) k (M.limit (by decide) (by decide))
      (M.limit (by decide) (by decide)) _ sub m i
    omega
  · have := akp_at (by decide) i (k.mono sub) m
    omega

theorem through_thirteen (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 13) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  by_cases six : r ≤ 6
  · exact through_six r hr six hn coloring
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨_,_,_,M⟩ := get_core (by omega) hn _ no
  exact M.above_thirteen.not_ge le

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

/-- Every induced subgraph has surplus no larger than the original. -/
lemma sparse_sub (lo : ∀ v ∈ X, r ≤ deg G X v) (sy : Y ⊆ X) :
    mass G Y + r*X.card ≤ mass G X + r*Y.card := by
  have a := cnt_sum G (X \ Y) X r (fun _ hv => lo _ (mem_sdiff.mp hv).1)
  have b := cnt_sdiff (G:=G) sy X
  have c := cnt_right G sy Y
  have n := card_sdiff_add_card_eq_card sy
  unfold mass
  linarith only [a,b,c,Nat.zero_le (cnt G Y (X \ Y)),congrArg (fun x => r*x) n]

lemma Core.strict (M : Core G r X a) (lt : b<a) : Limit G X b (b*r) := by
  intro Y sub c
  by_contra! bigger
  obtain ⟨Z,sz,nz⟩ := Y.exists_subset_card_eq (show b*r+1 ≤ Y.card from bigger)
  have lo := sparse_sub (fun _ hx => M.mindeg hx) (sz.trans sub)
  apply M.best b lt Z
  exact ⟨nz,c.mono sz,by linarith only [lo,M.pay,Nat.mul_le_mul_left r lt.le]⟩

lemma low_price (C : Palette G r) (hr : 12 ≤ r) (k : CliqueCap G X (r-1)) (h : Few G X r 3)
    (B : Base G X I) (low : ∀ i ∈ I, deg G X i ≤ r) :
    6*X.card ≤ I.card*(6*r-2) := by
  have cover (x : V) (hx : x ∈ X) :
      6 ≤ 2*(Davis617.support G I x).card + 4*solo G X I x + ∑ i ∈ I, price G X I r x i := by
    have u := B.nbr hx
    by_cases one : (Davis617.support G I x).card = 1
    · have := B.solo_pos hx one; omega
    by_cases two : (Davis617.support G I x).card = 2
    · have := price_double C k B hx two; omega
    omega
  have total := sum_le_sum cover
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    Local617.support_total G X I B.sub,solo_total,sum_comm (s := X) (t := I)] at total
  have each (i : V) (hi : i ∈ I) :
      2*(deg G X i+1) + 4*(row G X I i).card + (∑ x ∈ X, price G X I r x i) ≤
        6*r-2 := by
    have q := price_local C hr k h (row_sub ..) (B.row_mem hi) (B.row_cl hi)
      (e:=0) (by decide) (by have := low i hi; omega) (deficit_eq k B hi)
    rw [price_sum]
    have := low i hi
    omega
  have f := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum (a := 2), ← mul_sum (a := 4)] at f
  rw [mul_comm X.card] at total
  exact total.trans f


lemma deg_self_compl (G : SimpleGraph V) (hx : x ∈ A) :
    deg G A x + deg Gᶜ A x + 1 = A.card := by
  have h := deg_compl G (notMem_erase x A)
  rw [deg_nonadj_erase G.irrefl,deg_nonadj_erase Gᶜ.irrefl] at h
  rw [h,card_erase_add_one hx]

lemma deg_erase_loss (G : SimpleGraph V) (A : Finset V) (x y : V) :
    deg G A y ≤ deg G (A.erase x) y + 1 := by
    refine (deg_to_subset G A (insert x (nbrs G (A.erase x) y)) y ?_).trans (card_insert_le ..)
    intro v hv e
    by_cases l : v = x
    · exact mem_insert.mpr (.inl l)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨l,hv⟩,e⟩)

lemma cheap_few (hr : 1 ≤ r) (k : CliqueCap G X (r-1))
    (c : PairBound G X t) (lo : ∀ x ∈ X, d ≤ deg G X x)
    (pay : mass G X + t + 2*d + 5 < d*X.card + X.card + r) : Few G X r 3 := by
  intro A ha n
  by_contra! bad
  obtain ⟨x,hx,y,hy,ne,o⟩ := has_gap k ha (by omega)
  have out := c.outside ha hx hy ne o
  have ys : y ∈ A.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  rw [mass_erase Gᶜ hx,mass_erase Gᶜ ys] at bad
  have small : deg Gᶜ A y ≤ deg Gᶜ (A.erase x) y + 1 := by
    exact deg_erase_loss Gᶜ A x y
  have dx := deg_self_compl G hx
  have dy := deg_self_compl G hy
  have sum := sur_sum lo
  have sub : ({x,y}:Finset V) ⊆ X :=
    insert_subset_iff.mpr ⟨ha hx,singleton_subset_iff.mpr (ha hy)⟩
  have tot := sum_le_sum_of_subset (f := sur G X d) sub
  rw [sum_pair ne] at tot
  unfold sur at sum tot
  have q := card_sdiff_add_card_eq_card ha
  have ex := deg_split G ha x
  have ey := deg_split G ha y
  omega

lemma low_subset_cap (C : Palette G r) (hr : 12 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) (c : IndepCap G X (s+1)) (big : (s+1)*(6*r-2) < 6*X.card) :
    IndepCap G (X.filter fun x => deg G X x ≤ r) s := by
  intro I sub ind
  have su : I ⊆ X := sub.trans (filter_subset ..)
  have z := c _ su ind
  by_contra! larger
  have sz : I.card=s+1 := by omega
  have h := low_price C hr k f (I:=I) ⟨su,ind,by rw [sz]; exact c⟩
    (fun _ hv => (mem_filter.mp (sub hv)).2)
  rw [sz] at h
  omega

lemma low_count (lo : ∀ x ∈ X, r ≤ deg G X x) :
    X.card + r*X.card ≤ mass G X + (X.filter fun x => deg G X x ≤ r).card := by
  have b := sum_le_sum (s:=X) (fun x hx =>
    show r+1 ≤ deg G X x + if deg G X x ≤ r then 1 else 0 by have := lo _ hx; split <;> omega)
  rw [sum_const,sum_add_distrib,sum_boole,smul_eq_mul,Nat.cast_id] at b
  unfold mass cnt
  linarith only [b]

lemma five_short_strong (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 5 (5*r-1) r 6 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · by_contra! cheap
    have z := c.pair_bound (C.limit_three (by omega) Y)
    have f := cheap_few (by omega) (k.mono sy) z low (by omega)
    have sc := low_subset_cap (s:=4) C (by omega) (k.mono sy) f c (by omega)
    have l := C.cap_four (by omega) sc
    have t := low_count low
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
  have r1 := short4_plus C (by omega) k _ sub (by omega) (c.delete_block hx)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega

lemma sparse_contacts (c : PairBound G X t) (sa : A ⊆ X) (cl : G.IsClique (A:Set V))
    (hx : x ∈ X) (hy : y ∈ A) (out : x ∉ A) (no : ¬G.Adj x y) :
    X.card + deg G A x ≤ t + (deg G X x+1) + (deg G X y+1) :=
  common_overlap c hx (sa hy) (fun e => out (e.symm ▸ hy)) no
    ((nbrs_sub G A x).trans sa) (fun _ h => nbrs_adj h)
    (fun _ h => cl hy (nbrs_sub G A x h) (fun e => no (e.symm ▸ nbrs_adj h)))

lemma reduce_sparse_clique (c : PairBound G X t) (sub : Y ⊆ X)
    (lo : ∀ v ∈ Y, deg G X v ≤ d)
    (sa : A ⊆ Y) (cl : G.IsClique (A:Set V)) (top : CliqueCap G Y A.card)
    (i : IndepCap G Y (s+1)) (lim : t+2*(d+1) ≤ X.card + a)
    (large : (s+1)*a < A.card) : IndepCap G (Y \ A) s := by
  intro I si ind
  have v := i I (si.trans sdiff_subset) ind
  by_contra! m
  have z : I.card = s+1 := by omega
  have n := i.le_of_cover (si.trans sdiff_subset) ind z (B:=A)
    (fun _ hv => mem_sdiff.mpr ⟨sa hv,fun e => (mem_sdiff.mp (si e)).2 hv⟩)
  rw [symm_cnt] at n
  have l := cnt_ub G I A a (fun x hx => by
    obtain ⟨y,hy,e⟩ := extend_clique top sa rfl cl (si hx)
    have px := (mem_sdiff.mp (si hx))
    have h := sparse_contacts c (sa.trans sub) cl (sub px.1) hy px.2 e
    have u := lo _ px.1
    have w := lo _ (sa hy)
    omega)
  rw [z] at l
  omega

lemma low_clique_size (hr : 5 ≤ r) (i : IndepCap G Y (s+1)) (k : CliqueCap G Y b)
    (n : (s+1)*(r-1) ≤ Y.card) (lo : ∀ x ∈ Y, deg G Y x ≤ r) :
    r-3 ≤ b := by
  by_contra! small
  have z := akp (r:=r-3) (by omega) i
    (fun A sa a => (k A sa a).trans (by omega))
  have b : mass G Y ≤ Y.card*r := cnt_ub G Y Y _ lo
  have q : (s+1)*(r-3+r) < 2*Y.card := by
    nlinarith only [n,congrArg (fun w => (s+1)*w) (show r-3+2+1=r by omega),
      congrArg (fun w => (s+1)*w) (show r-1+1=r by omega), Nat.zero_le s]
  have pos : 0 < Y.card := (Nat.mul_pos (Nat.succ_pos s) (show 0 < r-1 by omega)).trans_le n
  linarith only [z,Nat.mul_le_mul_left (s+1) b,Nat.mul_lt_mul_of_pos_left q pos]

lemma low_packing (c : PairBound G X t) (hr : 5 ≤ r) (k : CliqueCap G X (r-1))
    (sub : Y ⊆ X) (lo : ∀ v ∈ Y, deg G X v ≤ r) (i : IndepCap G Y s)
    (lim : t+2*(r+1) ≤ X.card + a) (small : s*a < r-3) :
    Y.card ≤ s*(r-1) := by
  induction s generalizing Y with
  | zero =>
    by_contra! h
    rw [zero_mul] at h
    obtain ⟨x,hx⟩ := card_pos.mp h
    have b := i {x} (singleton_subset_iff.mpr hx) (by simp)
    simp at b
  | succ s ih =>
    by_contra! h
    obtain ⟨A,sa,cl,top⟩ := max_clique G Y
    have b := low_clique_size hr i top h.le
      (fun v hv => (deg_mono G sub v).trans (lo v hv))
    have step := reduce_sparse_clique c sub lo sa cl top i lim (small.trans_le b)
    have m := ih (sdiff_subset.trans sub) (fun _ hv => lo _ (mem_sdiff.mp hv).1) step
      (by rw [Nat.succ_mul] at small; omega)
    have cap := k _ (sa.trans sub) cl
    have cnt := card_sdiff_add_card_eq_card sa
    rw [Nat.succ_mul] at h
    omega

lemma low_maximum (c : PairBound G X t) (hr : 5 ≤ r) (k : CliqueCap G X (r-1))
    (sub : Y ⊆ X) (lo : ∀ v ∈ Y, deg G X v ≤ r) (i : IndepCap G Y (s+1))
    (lim : t+2*(r+1) ≤ X.card + a) (small : (s+1)*a < r-3)
    (n : (s+1)*(r-1) ≤ Y.card) :
    ∃ A ⊆ Y, G.IsClique (A:Set V) ∧ A.card=r-1 := by
  obtain ⟨A,sa,cl,top⟩ := max_clique G Y
  have b := low_clique_size hr i top n
    (fun v hv => (deg_mono G sub v).trans (lo v hv))
  have step := reduce_sparse_clique c sub lo sa cl top i lim (small.trans_le b)
  have m := low_packing c hr k (sdiff_subset.trans sub) (fun _ hv => lo _ (mem_sdiff.mp hv).1)
    step lim (by rw [Nat.succ_mul] at small; omega)
  have cap := k _ (sa.trans sub) cl
  have cnt := card_sdiff_add_card_eq_card sa
  rw [Nat.succ_mul] at n
  exact ⟨A,sa,cl,by omega⟩

lemma single_extra (low : ∀ x ∈ X, r ≤ deg G X x)
    (p : mass G X + (X.filter fun x => deg G X x ≤ r).card ≤ X.card + r*X.card) :
    ∀ x ∈ X, deg G X x ≤ r+1 := by
  have point := fun x (hx : x ∈ X) =>
    show r+1 ≤ deg G X x + if deg G X x ≤ r then 1 else 0 by have := low _ hx; split <;> omega
  have l := (sum_eq_sum_iff_of_le point).mp (le_antisymm (sum_le_sum point) (by
    rw [sum_add_distrib,sum_const,sum_boole,smul_eq_mul,Nat.cast_id]
    unfold mass cnt at p
    linarith only [p]))
  intro x hx
  have := l _ hx
  omega

lemma four_low_gain (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) (n : X.card+1=4*r) (i : IndepCap G X 4)
    (low : ∀ v ∈ X, r ≤ deg G X v) :
    r*X.card+r+3 ≤ mass G X := by
  by_contra! cheap
  let L := X.filter (fun v => deg G X v ≤ r)
  have sub : L ⊆ X := filter_subset ..
  have lo : ∀ v ∈ L, deg G X v ≤ r := fun _ hv => (mem_filter.mp hv).2
  have c := i.pair_bound (limit_two_few C (by omega) k f)
  have cap : IndepCap G L 3 := low_subset_cap C (by omega) k f i (by omega)
  have l := low_packing (a:=1) c (by omega) k sub lo cap (by omega) (by omega)
  have e : X.card + r*X.card ≤ mass G X + L.card := low_count low
  have high := single_extra low (by change mass G X + L.card ≤ _; omega)
  obtain ⟨A,ha,cl,eq⟩ := low_maximum (a:=1) (s:=2) c (by omega) k sub lo cap
    (by omega) (by omega) (by omega)
  have top : CliqueCap G X A.card := by rw [eq]; exact k
  have red := reduce_sparse_clique (s:=3) (a:=3) c Subset.rfl high (ha.trans sub) cl top i
    (by omega) (by omega)
  have lim := three_short_limit C (by omega) k _ sdiff_subset red
  have u := card_sdiff_add_card_eq_card (ha.trans sub)
  omega

lemma three_low_gain (C : Palette G r) (hr : 13 ≤ r) (f : Few G X r 3) (c : IndepCap G X 3)
    (k : CliqueCap G X (r-1)) (n : X.card + 1 = 3*r) (low : ∀ x ∈ X, r ≤ deg G X x) :
    r*X.card+3 ≤ mass G X := by
  by_contra! cheap
  have extra : ∑ v ∈ X, sur G X r v ≤ 2 := by have := sur_sum low; omega
  obtain ⟨A,sa,cl,top⟩ := max_clique G X
  have card : A.card = r-1 := by
    have h := k A sa cl
    by_contra no
    have b := akp (r:=r-1) (by omega) c (fun Y sy a => (top _ sy a).trans (by omega))
    linarith only [b,cheap,n,hr,congrArg (fun a => a*X.card) n,
      congrArg (fun a => a*X.card) (show r-1+1=r by omega)]
  have no : ¬IndepCap G (X \ A) 2 := by
    intro i
    have u := limit_two_few C (by omega) k f _ sdiff_subset i
    have w := card_sdiff_add_card_eq_card sa
    omega
  unfold IndepCap at no
  push Not at no
  obtain ⟨I,hi,ind,z⟩ := no
  have s := c I (hi.trans sdiff_subset) ind
  have sz : I.card = 3 := by omega
  have cov := c.le_of_cover (hi.trans sdiff_subset) ind sz (B:=A)
    (fun _ hv => mem_sdiff.mpr ⟨sa hv,fun e => (mem_sdiff.mp (hi e)).2 hv⟩)
  rw [symm_cnt] at cov
  have bound := c.pair_bound (s:=1) (t:=r-1) (fun _ sy ci => k _ sy ci.one_clique)
  have m := (sum_le_sum_of_subset (f:=sur G X r) (hi.trans sdiff_subset)).trans extra
  have l (x : V) (hx : x ∈ I) : deg G A x ≤ 2 + sur G X r x := by
    have a := contact_max_low bound sa cl top (hi hx) extra (by omega)
    unfold sur
    omega
  have t := sum_le_sum l
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at t
  unfold cnt at cov
  omega

lemma short4_strong (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) :
    At G r X 4 (4*r-1) (r+3) 0 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · have w := four_low_gain C hr (k.mono sy) (f.mono sy) (by omega) c low
    omega
  push Not at low
  obtain ⟨x,hx,h⟩ := low
  have u (v : V) (hv : v ∈ Y) : r-1 ≤ deg G Y v := by
    have b := three_short_limit C (by omega) k _ (sdiff_subset.trans sy) (c.delete_block hv)
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have eq : (block G Y x).card = r := by rw [block_card]; have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (limit_two_few C (by omega) (k.mono sy) (f.mono sy)))
    a eq (fun v hv => u _ (a hv))
  have lo (v : V) (hv : v ∈ Y \ block G Y x) : r ≤ deg G (Y \ block G Y x) v := by
    have b := limit_two_few C (by omega) k f _ (sdiff_subset.trans sub)
      ((c.delete_block hx).delete_block hv)
    have d := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at d
    omega
  have r1 := three_low_gain C (by omega) (f.mono sub) (c.delete_block hx) (k.mono sub)
    (by omega) lo
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega


lemma exact5_strong (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) : At G r X 5 (5*r) (5*r) 5 :=
  at_exact_plus C (by omega) (C.limit_four (by omega) X) (three_short_limit C (by omega) k) k
    (four_exact_gain C (by omega) k) (short4_strong C hr k f)
    (by omega) (by omega) (by omega)

lemma at_short_gain (C : Palette G r) (hr : 14 ≤ r) (k : CliqueCap G X (r-1))
    (s3 : 3 ≤ s) (l : Limit G X (s+1) ((s+1)*r)) (j : Limit G X s (s*r))
    (base : At G r X (s+1) ((s+1)*r) (4*r) 12)
    (off : At G r X (s+1) ((s+1)*r-1) 0 0) :
    At G r X (s+2) ((s+2)*r-1) r 6 := by
  intro Y sy n c
  have n' : Y.card+1=s*r+2*r := by rw [add_mul] at n; omega
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · by_contra! cheap
    have z := c.pair_bound (j.mono sy)
    have f := cheap_few (by omega) (k.mono sy) z low (by omega)
    have sc := low_subset_cap (s:=s+1) C (by omega) (k.mono sy) f c (by
      linarith only [n',s3,congrArg (fun w => (s+2)*w) (show 6*r-2+2=6*r by omega)])
    have l := l _ ((filter_subset ..).trans sy) sc
    rw [Nat.succ_mul] at l
    have t := low_count low
    omega
  obtain ⟨x,hx,mn⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
  have h : deg G Y x < r := by
    by_contra! u
    exact low (fun _ hv => u.trans (mn _ hv))
  have u (v : V) (hv : v ∈ Y) : r-2 ≤ deg G Y v := by
    have b := l _ (sdiff_subset.trans sy) (c.delete_block hv)
    rw [Nat.succ_mul] at b
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have a0 := block_subset G hx
  have m0 := card_sdiff_add_card_eq_card a0
  have z0 := block_card G Y x
  have p0 := congrArg (fun x => r*x) m0
  rw [mul_add] at p0
  by_cases d : deg G Y x = r-2
  · have w := base _ (sdiff_subset.trans sy)
      (by rw [Nat.succ_mul]; omega) (c.delete_block hx)
    have f := complete_floor G (deg G Y x) a0 z0 (fun v hv => mn v (a0 hv))
    rw [← z0] at f
    have e := congrArg (fun z => z*(block G Y x).card) (show deg G Y x+2 = r by omega)
    linarith only [w,f,e,p0,show (block G Y x).card+1=r by omega,hr]
  have eq : (block G Y x).card = r := by have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (j.mono sy))
    a eq (fun v hv => by have := mn _ (a hv); omega)
  have r1 := off _ sub (by rw [Nat.succ_mul]; omega) (c.delete_block hx)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega


lemma Core.series (M : Core G r X a) (hr : 14 ≤ r) (hs : 5 ≤ s) (h : s < a) :
    At G r X s (s*r) (4*r) 4 ∧ At G r X s (s*r-1) r 6 := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨sharp5 M.pal (by omega) M.cl,five_short_strong M.pal hr M.cl⟩
  | succ s hs ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have l := M.strict (b:=s) (by omega)
    have j := M.strict (b:=s-1) (by omega)
    have z : s = s-1+1 := by omega
    have u : At G r X s (s*r) (4*r) 12 := by
      intro Y sy n i; have := p _ sy n i; omega
    have v : At G r X s (s*r-1) 0 0 := by
      intro Y sy n i; have := q _ sy n i; omega
    generalize s-1=t at j z
    subst s
    exact ⟨at_exact M.pal (by omega) l j M.cl p q (by omega) (by omega)
      (by rw [add_mul]; nlinarith),
      at_short_gain M.pal hr M.cl (by omega) l j u v⟩

lemma Core.tail (M : Core G r X a) (hr : 14 ≤ r) (hs : 6 ≤ s) (h : s < a) :
    At G r X s (s*r) (5*r) 18 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
  rw [add_comm 2] at hs h ⊢
  obtain ⟨p,q⟩ := M.series (s:=t+1) hr (by omega) (by omega)
  exact at_exact M.pal (by omega) (M.strict (by omega)) (M.strict (by omega)) M.cl p q
    (by omega) (by omega) (by rw [add_mul]; nlinarith)

lemma Core.not_first (M : Core G r X a) (hr : 14 ≤ r) (hs : 7 ≤ a)
    (low : ∃ x ∈ X, deg G X x = r) : 9*r ≤ r*(r-a)+26 := by
  obtain ⟨x,hx,e⟩ := low
  have sub := block_subset G hx
  have c : IndepCap G X (a-2+2) := by rw [Nat.sub_add_cancel (by omega)]; exact M.cap
  have p := c.delete_block hx
  have sz := card_sdiff_add_card_eq_card sub
  have n := M.n
  have b := block_card G X x
  have m : (X \ block G X x).card = (a-2+1)*r := by
    have w : (a-2+1)*r+r = a*r := by rw [← add_one_mul,show a-2+1+1=a by omega]
    omega
  have bill := four_cost M.pal (by omega) M.cl (c.pair_bound (M.strict (by omega))) sub
    (by omega) (fun _ hv => M.mindeg (sub hv))
  have f := M.tail hr (by omega) (by omega) _ sdiff_subset m p
  have sl : (a-2)*r+r = (a-2+1)*r := by ring
  have t : r*(r-a) + r*a = r^2 := by
    rw [← mul_add, Nat.sub_add_cancel (by have := M.hi; omega), sq]
  have h := M.pay
  have u := congrArg (fun a => r*a) sz
  rw [mul_add] at u
  omega

lemma augment5 {L W : Finset V} (M : Core G r X 6) (hr : 14 ≤ r) (low : L ⊆ W) (sub : W ⊆ X)
    (l : ∀ x ∈ L, deg G X x ≤ r+1) (w : ∀ x ∈ W, deg G X x ≤ r+2)
    (size : 10*r+3 ≤ L.card+W.card) : Augment G L W 5 := by
  by_contra no
  have cap := no_augment low no
  have ll := M.strict (b:=5) (by omega) _ (low.trans sub) cap
  have wl : W.card ≤ 6*r+1 := (card_le_card sub).trans M.n.le
  have ls : L ⊆ X := low.trans sub
  obtain ⟨I,B⟩ := find_indep_max G L
  have sz : I.card = 5 := by
    have m := cap _ B.sub B.ind
    by_contra e
    have i : IndepCap G L 4 := by
      intro J sj ij
      have := B.cap _ sj ij
      omega
    have := M.pal.cap_four (by omega) i
    omega
  have dom (x : V) (hx : x ∈ W) : 1 ≤ (Davis617.support G I x).card := by
    by_contra! h
    apply no
    refine ⟨I,B.sub,sz,B.ind,x,hx,?_⟩
    intro v hv e
    exact h.not_ge (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩)
  let f := fun x => (Davis617.support G I x).card
  have cost : (∑ x ∈ W, f x) ≤ 5*(r+2) := by
    unfold f
    rw [Local617.support_total G W I (B.sub.trans low)]
    have e := sum_le_sum (s := I) (fun i hi => show deg G W i + 1 ≤ r+2 by
      have p := l i (B.sub hi)
      have q := deg_mono G sub i
      omega)
    rw [sum_const,smul_eq_mul,sz] at e
    exact e
  have a := solo_lower I L G (fun x hx => dom x (low hx))
  have b := solo_lower I W G dom
  have c : (W \ L).card ≤ ∑ x ∈ W \ L, f x := by
    simpa using sum_le_sum (s := W \ L) fun x hx => dom x (mem_sdiff.mp hx).1
  have s := sum_sdiff (f := f) low
  have d := card_sdiff_add_card_eq_card low
  have rowcount (i : V) (hi : i ∈ I) : r-3 ≤ (row G L I i).card := by
    let g := fun i => (row G L I i).card
    have t := sum_le_sum (s := I.erase i)
      (fun j hj => M.cl _ ((row_sub G L I j).trans ls) (B.row_cl (mem_of_mem_erase hj)))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi,sz] at t
    have z := sum_erase_add I g hi
    unfold g at z
    unfold f at cost c s
    omega
  have pair : PairBound G X (4*r) := M.cap.pair_bound (M.strict (by omega))
  have cl (i : V) (hi : i ∈ I) : G.IsClique (row G W I i:Set V) := by
    intro x hx y hy ne
    by_contra miss
    have sx := row_sub G W I i hx
    have sy := row_sub G W I i hy
    have ox : x ∉ row G L I i := fun h => miss (augment_rows no B sz hi h hy ne)
    have oy : y ∉ row G L I i := fun h => miss (augment_rows no B sz hi h hx ne.symm).symm
    have t := common_overlap pair (sub sx) (sub sy) ne miss ((row_sub G L I i).trans ls)
      (fun z hz => (augment_rows no B sz hi hz hx (fun e => ox (e ▸ hz))).symm)
      (fun z hz => (augment_rows no B sz hi hz hy (fun e => oy (e ▸ hz))).symm)
    have p := w x sx
    have q := w y sy
    rw [M.n] at t
    have := rowcount i hi
    omega
  have t := sum_le_sum (s := I) fun i hi => M.cl _ ((row_sub G W I i).trans sub) (cl i hi)
  rw [sum_const,smul_eq_mul,sz] at t
  unfold f at cost
  omega

lemma six_augment (M : Core G r X 6) (hr : 14 ≤ r) (low : ∀ x ∈ X, r+1 ≤ deg G X x)
    (cheap : mass G X ≤ r*X.card+8*r) :
    ∃ (I : Finset V) (v : V), I.card = 6 ∧ Base G X I ∧ v ∈ I ∧
      ∀ i ∈ I, deg G X i ≤ r+1+(if i=v then 1 else 0) := by
  let L := X.filter fun x => deg G X x ≤ r+1
  let W := X.filter fun x => deg G X x ≤ r+2
  have sub : W ⊆ X := filter_subset ..
  have ls : L ⊆ X := filter_subset ..
  have l (x : V) (hx : x ∈ L) : deg G X x ≤ r+1 := (mem_filter.mp hx).2
  have w (x : V) (hx : x ∈ W) : deg G X x ≤ r+2 := (mem_filter.mp hx).2
  have sw : L ⊆ W := fun x hx => mem_filter.mpr ⟨ls hx,(l x hx).trans (by omega)⟩
  have size : 10*r+3 ≤ L.card+W.card := by
    have point (x : V) (hx : x ∈ X) :
        r+3 ≤ deg G X x + (if x ∈ L then 1 else 0) + (if x ∈ W then 1 else 0) := by
      have := low x hx
      simp only [L,W,mem_filter,hx,true_and]
      split_ifs <;> omega
    have p := sum_le_sum point
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,filter_mem_eq_inter,
      inter_eq_right.mpr sub,inter_eq_right.mpr ls,Nat.cast_id] at p
    have n := M.n
    unfold mass cnt at cheap
    linarith only [n,p,cheap]
  obtain ⟨J,hj,cj,ind,v,hv,out⟩ := augment5 M (by omega) sw sub l w size
  have o : v ∉ J := fun h => out _ h (.inl rfl)
  have n : (insert v J).card = 6 := by rw [card_insert_of_notMem o,cj]
  refine ⟨insert v J,v,n,⟨insert_subset_iff.mpr ⟨sub hv,hj.trans ls⟩,
    indep_insert ind (fun i hi e => out i hi (.inr e.symm)),by rw [n]; exact M.cap⟩,
    mem_insert_self ..,?_⟩
  intro i hi
  rcases mem_insert.mp hi with eq|e
  · subst i; simpa using w v hv
  · have := l _ (hj e)
    omega


lemma six_gain (M : Core G r X 6) (hr : 14 ≤ r) :
    r*X.card+8*r < mass G X := by
  by_contra! cheap
  have low (x : V) (hx : x ∈ X) : r+1 ≤ deg G X x := by
    by_contra! h
    have l := M.mindeg hx
    have m := card_sdiff_add_card_eq_card (block_subset G hx)
    have sz : (block G X x).card = r+1 := by rw [block_card]; omega
    have tail : (X \ block G X x).card = 5*r := by have := M.n; omega
    have f := four_cost M.pal (by omega) M.cl (M.cap.pair_bound (M.pal.limit_four (by omega) X))
      (block_subset G hx) sz (fun _ hv => M.mindeg (block_subset G hx hv))
    have t := exact5_strong M.pal hr M.cl (M.three_missing (by omega)) _
      sdiff_subset tail (M.cap.delete_block hx)
    have e := congrArg (fun a => r*a) m
    rw [mul_add] at e
    omega
  obtain ⟨I,v,n,b,hv,u⟩ := six_augment M hr low cheap
  have p := price_bound M.pal (by omega) M.cl (M.three_missing (by omega)) b
    (fun i => if i=v then 1 else 0) (fun _ _ => by split <;> omega) u
  simp [hv,n,M.n] at p
  omega

lemma Core.above_fourteen (M : Core G r X a) : 14 < r := by
  have h := M.above_thirteen
  by_contra! top
  have e : r=14 := by omega
  subst r
  have lo := M.lo
  have pay := M.pay
  have n := M.n
  by_cases u : a=5
  · subst a; exact no_five_core M (by decide)
  by_cases v : a=6
  · subst a; have := six_gain M (by decide); omega
  have min : ∃ x ∈ X, deg G X x = 14 := by
    by_contra! high
    have h : X.card*15 ≤ mass G X := cnt_sum G X X 15 (fun x hx => by
      have := high x hx; have := M.mindeg hx; omega)
    omega
  have := M.not_first (by decide) (by omega) min
  omega

theorem through_fourteen (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 14) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  by_cases six : r ≤ 6
  · exact through_six r hr six hn coloring
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨_,_,_,M⟩ := get_core (by omega) hn _ no
  exact M.above_fourteen.not_ge le

end
end Local617

/- Refined counts for fifteen and sixteen -/

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

/-- Sparse intersections let a clique bound control a whole low-degree set. -/
lemma packing_general (c : PairBound G X t)
    (sub : Y ⊆ X) (lo : ∀ v ∈ Y, deg G X v ≤ d)
    (i : IndepCap G Y s) (k : CliqueCap G Y b)
    (lim : t+2*(d+1) ≤ X.card+a) (big : d+1+s*a ≤ 2*b) :
    Y.card ≤ s*b := by
  induction s generalizing Y with
  | zero =>
    by_contra! h
    rw [zero_mul] at h
    obtain ⟨x,hx⟩ := card_pos.mp h
    have u := i {x} (singleton_subset_iff.mpr hx) (by simp)
    simp at u
  | succ s ih =>
    by_contra! h
    obtain ⟨A,sa,cl,top⟩ := max_clique G Y
    have w : (s+1)*a < A.card := by
      by_contra! small
      have u := akp (r:=(s+1)*a+1) (by
        have : 0 < A.card := by
          obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by omega)
          have e := top {x} (singleton_subset_iff.mpr hx) (by simp)
          simpa using e
        omega) i (fun B sb cb => by simpa using (top B sb cb).trans small)
      have m : mass G Y ≤ Y.card*d := cnt_ub G Y Y _
        (fun v hv => (deg_mono G sub v).trans (lo v hv))
      have u' : (s+1)*((s+1)*a+1+d) < 2*Y.card := by
        linarith only [h,Nat.mul_le_mul_left (s+1) big]
      linarith only [u,Nat.mul_le_mul_left (s+1) m,
        Nat.mul_lt_mul_of_pos_left u' (show 0 < Y.card by omega)]
    have step := reduce_sparse_clique c sub lo sa cl top i lim w
    have m := ih (sdiff_subset.trans sub) (fun _ hv => lo _ (mem_sdiff.mp hv).1)
      step (k.mono sdiff_subset) (by rw [Nat.succ_mul] at big; omega)
    have cap := k _ sa cl
    have cnt := card_sdiff_add_card_eq_card sa
    rw [Nat.succ_mul] at h
    omega

variable {L W : Finset V} {u h : ℕ}

/-- Complete one low-degree clique inside a slightly wider degree window. -/
lemma clique_close (c : PairBound G X t)
    (sub : W ⊆ X) (lo : ∀ v ∈ W, deg G X v ≤ d)
    (sa : A ⊆ W) (cl : G.IsClique (A:Set V))
    (big : t+2*(d+1) < X.card+A.card) :
    ∃ B ⊆ W, A ⊆ B ∧ G.IsClique (B:Set V) ∧
      ∀ x ∈ W \ B, ∃ y ∈ A, ¬ G.Adj x y := by
  let B := W.filter fun x => ∀ y ∈ A, x=y ∨ G.Adj x y
  have inc : A ⊆ B := fun x hx => mem_filter.mpr ⟨sa hx,
    fun y hy => or_iff_not_imp_left.mpr fun ne => cl hx hy ne⟩
  refine ⟨B,filter_subset ..,inc,?_,?_⟩
  · intro x hx y hy ne
    obtain ⟨sx,px⟩ := mem_filter.mp (show x ∈ B from hx)
    obtain ⟨sy,py⟩ := mem_filter.mp (show y ∈ B from hy)
    by_contra no
    have xA : x ∉ A := fun e => (py _ e).elim (Ne.symm ne) (fun h => no h.symm)
    have yA : y ∉ A := fun e => (px _ e).elim ne no
    have z := common_overlap c (sub sx) (sub sy) ne no (sa.trans sub)
      (fun v hv => (px v hv).resolve_left (by rintro rfl; exact xA hv))
      (fun v hv => (py v hv).resolve_left (by rintro rfl; exact yA hv))
    have := lo _ sx
    have := lo _ sy
    omega
  · intro x hx
    obtain ⟨sx,ex⟩ := mem_sdiff.mp hx
    by_contra! all
    exact ex (mem_filter.mpr ⟨sx,fun y hy => Or.inr (all y hy)⟩)

/-- Independence bound, restricted to sets using at most h vertices outside L. -/
def MixedCap (G : SimpleGraph V) (L W : Finset V) (h t : ℕ) : Prop :=
  ∀ I ⊆ W, G.IsIndepSet (I : Set V) → (I \ L).card ≤ h → I.card ≤ t

lemma mixed_peel (c : PairBound G X t) (lim : t+2*(d+1) ≤ X.card+a)
    (sl : L ⊆ W) (sub : W ⊆ X) (lo : ∀ v ∈ L, deg G X v ≤ d)
    (wide : ∀ v ∈ W, deg G X v ≤ d+u)
    (sa : A ⊆ L) (cl : G.IsClique (A:Set V)) (inc : A ⊆ B)
    (clos : ∀ x ∈ W \ B, ∃ y ∈ A, ¬ G.Adj x y)
    (m : MixedCap G L W h (s+1)) (size : (s+1)*a+h*u < A.card) :
    MixedCap G (L \ B) (W \ B) h s := by
  intro I hi ind le
  have out : (I \ L).card ≤ h :=
    (card_le_card (sdiff_subset_sdiff_right I sdiff_subset)).trans le
  have sb : I ⊆ W := hi.trans sdiff_subset
  have p := m I sb ind out
  by_contra! large
  have cover (y : V) (hy : y ∈ A) : 1 ≤ deg G I y := by
    have e : y ∉ I := fun q => (mem_sdiff.mp (hi q)).2 (inc hy)
    have ex : ∃ z ∈ I, G.Adj y z := by
      by_contra! no
      have eq : insert y I \ L = I \ L := by
        ext v
        simp only [mem_sdiff,mem_insert]
        exact ⟨fun z => ⟨z.1.resolve_left (by rintro rfl; exact z.2 (sa hy)),z.2⟩,
          fun z => ⟨Or.inr z.1,z.2⟩⟩
      have w := m _ (insert_subset_iff.mpr ⟨sl (sa hy),sb⟩) (indep_insert ind no)
        (by rw [eq]; exact out)
      rw [card_insert_of_notMem e] at w
      omega
    obtain ⟨z,hz,v⟩ := ex
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,v⟩⟩
  have bound (x : V) (hx : x ∈ I) :
      deg G A x ≤ a + if x ∈ I \ L then u else 0 := by
    obtain ⟨y,hy,no⟩ := clos x (hi hx)
    have q := sparse_contacts c (sa.trans (sl.trans sub)) cl (sub (sb hx)) hy
      (fun v => (mem_sdiff.mp (hi hx)).2 (inc v)) no
    have j := lo y (sa hy)
    have w := wide x (sb hx)
    simp only [mem_sdiff,hx,true_and]
    split
    · omega
    · rename_i l
      have := lo x (by simpa using l)
      omega
  have e : A.card ≤ cnt G A I := by simpa using cnt_sum G A I 1 cover
  rw [symm_cnt] at e
  have z := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sdiff_subset,sum_const,smul_eq_mul] at z
  unfold cnt at e
  rw [show I.card=s+1 by omega] at z
  have := Nat.mul_le_mul_right u out
  omega

/-- A two-threshold packing bound. Peel cliques from the narrower degree
window. At each step their closure costs at most one clique in the larger
window, and a bound on independent sets with few exceptions is preserved. -/
lemma mixed_packing {q z v : ℕ} (c : PairBound G X t)
    (lim : t+2*(d+1) ≤ X.card+a) (k : CliqueCap G X b)
    (tail : Limit G X q v)
    (sl : L ⊆ W) (sub : W ⊆ X) (lo : ∀ x ∈ L, deg G X x ≤ d)
    (wide : ∀ x ∈ W, deg G X x ≤ d+u)
    (sc : IndepCap G L s) (m : MixedCap G L W (q+1) (s+q))
    (n : s*b ≤ L.card+z)
    (arith : ∀ j : ℕ, 1 ≤ j → j ≤ s → ∃ e : ℕ,
      d+1+j*a ≤ 2*e ∧ a+2*u ≤ e ∧ (j+q)*a+(q+1)*u ≤ e ∧ j*e+z < j*b) :
    W.card ≤ s*b+v := by
  induction s generalizing L W with
  | zero =>
    simp only [zero_mul,zero_add] at m ⊢
    apply tail W sub
    intro I hi ind
    by_contra! big
    obtain ⟨J,hj,sj⟩ := I.exists_subset_card_eq (show q+1 ≤ I.card from big)
    have l := m _ (hj.trans hi) (fun x hx y hy ne => ind (hj hx) (hj hy) ne)
      ((card_le_card sdiff_subset).trans sj.le)
    omega
  | succ s ih =>
    obtain ⟨e,cap,size,large,z1⟩ := arith (s+1) (by omega) le_rfl
    obtain ⟨A,sa,cl,top⟩ := max_clique G L
    have big : e < A.card := by
      by_contra! small
      have h := packing_general c (sl.trans sub) lo sc
        (fun B sb cb => (top B sb cb).trans small) lim cap
      omega
    obtain ⟨B,sb,inc,cls,clos⟩ :=
      clique_close c sub wide (sa.trans sl) cl (by omega)
    have le := k B (sb.trans sub) cls
    have bnd : (s+1)*a < A.card := by
      rw [add_mul (s+1)] at large
      omega
    have next := (reduce_sparse_clique c (sl.trans sub) lo sa cl top sc lim bnd).mono
      (sdiff_subset_sdiff_right L inc)
    rw [show s+1+q=s+q+1 by omega] at m large
    have mc := mixed_peel c lim sl sub lo wide sa cl inc clos m (large.trans_lt big)
    have card : L.card ≤ (L \ B).card+B.card := card_le_card_sdiff_add_card
    rw [Nat.succ_mul] at n ⊢
    have res := ih (sdiff_subset_sdiff_left B sl) (sdiff_subset.trans sub)
      (fun _ hx => lo _ (mem_sdiff.mp hx).1)
      (fun _ hx => wide _ (mem_sdiff.mp hx).1) next mc (by omega)
      (fun j hj lt => arith j hj (by omega))
    have eq := card_sdiff_add_card_eq_card sb
    omega

lemma short4_again (C : Palette G r) (hr : 15 ≤ r) (k : CliqueCap G X (r-1)) :
    At G r X 4 (4*r-1) r 6 := by
  intro Y sy n c
  by_cases low : ∀ v ∈ Y, r ≤ deg G Y v
  · by_contra! cheap
    have f := cheap_few (by omega) (k.mono sy)
      (c.pair_bound (limit_two_short C (by omega) (k.mono sy))) low (by omega)
    have q := four_low_gain C (by omega) (k.mono sy) f (by omega) c low
    omega
  push Not at low
  obtain ⟨x,hx,h⟩ := low
  have u (v : V) (hv : v ∈ Y) : r-1 ≤ deg G Y v := by
    have b := three_short_limit C (by omega) k _ (sdiff_subset.trans sy) (c.delete_block hv)
    have m := card_sdiff_add_card_eq_card (block_subset G hv)
    rw [block_card] at m
    omega
  have eq : (block G Y x).card = r := by rw [block_card]; have := u _ hx; omega
  have a := block_subset G hx
  have sub := (sdiff_subset (t:=block G Y x)).trans sy
  have s := card_sdiff_add_card_eq_card a
  have t := two_cost (k.mono sy) (by omega) (c.pair_bound (limit_two_short C (by omega) (k.mono sy)))
    a eq (fun v hv => u _ (a hv))
  have r1 := short_three_lower C (by omega) (c.delete_block hx) (k.mono sub) (by omega)
  have w : (r-1)*(block G Y x).card + (block G Y x).card = r*(block G Y x).card := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have p := congrArg (fun x => r*x) s
  rw [mul_add] at p
  omega


lemma layer_count (lo : ∀ x ∈ X, d ≤ deg G X x) :
    (d+2)*X.card ≤ mass G X + (X.filter fun x => deg G X x ≤ d).card +
      (X.filter fun x => deg G X x ≤ d+1).card := by
  have point := sum_le_sum (s:=X) (fun x hx => show d+2 ≤ deg G X x +
      (if deg G X x ≤ d then 1 else 0) + if deg G X x ≤ d+1 then 1 else 0 by
    have := lo x hx; split_ifs <;> omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,
    Nat.cast_id,Nat.cast_id,mul_comm] at point
  exact point

lemma five_low_strong (C : Palette G r) (hr : 15 ≤ r) (k : CliqueCap G X (r-1))
    (f : Few G X r 3) (n : X.card=5*r-1) (c : IndepCap G X 5)
    (low : ∀ x ∈ X, r ≤ deg G X x) :
    r*X.card+r+6 ≤ mass G X := by
  by_contra! cheap
  let L := X.filter (fun v => deg G X v ≤ r)
  let W := X.filter (fun v => deg G X v ≤ r+1)
  have sub : W ⊆ X := filter_subset ..
  have lo : ∀ v ∈ L, deg G X v ≤ r := fun _ hv => (mem_filter.mp hv).2
  have hi : ∀ v ∈ W, deg G X v ≤ r+1 := fun _ hv => (mem_filter.mp hv).2
  have sl : L ⊆ W := fun v hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1,(lo v hv).trans (by omega)⟩
  have z := c.pair_bound (three_short_limit C (by omega) k)
  have sc : IndepCap G L 4 := low_subset_cap (s:=4) C (by omega) k f c (by omega)
  have l := low_packing (a:=2) z (by omega) k (sl.trans sub) lo sc (by omega) (by omega)
  have t : X.card+r*X.card ≤ mass G X + L.card := low_count low
  have p : (r+2)*X.card ≤ mass G X+L.card+W.card := layer_count low
  rw [add_mul] at p
  have tail : Limit G X 1 (r-1) := fun A ha i => k _ ha i.one_clique
  have w := mixed_packing (a:=2) (z:=2) z (by omega) k tail sl sub lo hi sc
    (fun _ s i _ => c _ (s.trans sub) i) (by omega) (by
      intro j sj lj
      interval_cases j
      · exact ⟨r-4,by omega⟩
      all_goals exact ⟨r-3,by omega⟩)
  omega

end
end Local617
end Bounty
