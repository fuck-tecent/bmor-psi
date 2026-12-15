import Conjectures.Erdos.P556.LevelsGraph
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NearComplete
section
namespace Erdos556.Levels
open Finset SimpleGraph Six

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {a : V → Nat} {p : Nat → Nat} {l : Nat}

structure Shape (G : SimpleGraph V) (U : Finset V) (a : V → Nat) : Prop where
  two : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y → a x = 2
  zero : ∀ x ∈ level U a 1, ∀ y ∈ U, G.Adj x y → a y = 0
  sep : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y →
    ∀ z ∈ U, G.Adj x z → G.Adj y z → False

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem one_heavy (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) (cnt : #(level U a 1) = 1) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U := by
  obtain ⟨x,hx⟩ := card_eq_one.mp cnt
  have hx' : x ∈ level U a 1 := by simp [hx]
  have xu : x ∈ U := (mem_filter.mp hx').1
  have B : ({x} : Finset V) ⊆ U := singleton_subset_iff.mpr xu
  have E := split_edges G B
  have E0 : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using bound_edges G {x})
  rw [E0,sum_singleton] at E
  have R := ih (U \ {x}) sdiff_subset
  rw [card_sdiff_of_subset B,card_singleton] at R
  have cost : ∑ y ∈ U \ {x}, (a y + if G.Adj x y then 1 else 0) ≤
      ∑ _ ∈ U \ {x}, 1 := by
    refine sum_le_sum fun y hy => ?_
    have yu := (mem_sdiff.mp hy).1
    split
    next e => rw [cho.zero x hx' y yu e]
    next _ =>
      have hle : ¬ 1 < a y := fun h =>
        (mem_sdiff.mp hy).2 (hx ▸ (mem_filter.mpr ⟨yu,h⟩ : y ∈ level U a 1))
      omega
  rw [sum_add_distrib,← sum_filter] at cost
  simp only [sum_const,smul_eq_mul,mul_one, card_sdiff_of_subset B,card_singleton] at cost
  have eq := sum_sdiff B (f:=a)
  rw [sum_singleton] at eq
  have := cap _ xu
  have : 0 < #U := card_pos.mpr ⟨_,xu⟩
  change (∑ y ∈ U \ {x}, a y) + d G (U \ {x}) x ≤ #U - 1 at cost
  omega

def isolated (U : Finset V) (a : V → Nat) :=
  (level U a 1).filter fun x => d G U x = 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem isolate_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    {I : Finset V} (hi : I ⊆ U) (hz : ∀ x ∈ I, d G U x = 0) :
    edges G U ≤ p (#U-#I) := by
  have e : (∑ x ∈ I, d G U x) = 0 := sum_eq_zero hz
  have split : (∑ x ∈ I, d G U x) =
      ∑ x ∈ I, (d G I x + d G (U \ I) x) :=
    sum_congr rfl fun x _ => split_d G hi x
  rw [sum_add_distrib,hand] at split
  have h := ih _ (sdiff_subset (s:=U) (t:=I))
  rw [card_sdiff_of_subset hi] at h
  rw [split_edges G hi]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem distinct_zeros (cho : Shape G U a) :
    #(level U a 1) ≤ #(U \ level U a 0) + #(isolated G U a) := by
  let D := level U a 1
  let I := isolated G U a
  have hI : I ⊆ D := filter_subset ..
  have sub : (D \ I).biUnion (N G U) ⊆ U \ level U a 0 := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp hz
    obtain ⟨zu,xz⟩ := mem_filter.mp hzx
    have h := cho.zero x (mem_sdiff.mp hx).1 z zu xz
    exact mem_sdiff.mpr ⟨zu,by simp [level,h]⟩
  have disj : (↑(D \ I) : Set V).PairwiseDisjoint (N G U) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hz hz' =>
      cho.sep x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy z
        (mem_filter.mp hz).1 (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have b := card_le_card sub
  rw [card_biUnion disj] at b
  have c : (∑ _ ∈ D \ I, 1) ≤ ∑ x ∈ D \ I, #(N G U x) := by
    refine sum_le_sum fun x hx => ?_
    have e : d G U x ≠ 0 := fun e =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
    exact Nat.one_le_iff_ne_zero.mpr e
  simp only [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset hI] at c
  change #D ≤ _ + #I
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem near_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U ∨
    ∃ u ≤ #U, edges G U + (∑ x ∈ U, a x) + u ≤ p u + 2*#U := by
  by_cases cnt : #(level U a 1) = 1
  · exact Or.inl (one_heavy G ih cho cap cnt)
  have card : ∀ x ∈ U, a x ≤ 2 := by
    intro x hx
    by_contra h
    have h1 : x ∈ level U a 1 := mem_filter.mpr ⟨hx,by omega⟩
    have pos := card_pos.mpr ⟨x,h1⟩
    obtain ⟨y,hy,hne⟩ := exists_mem_ne (s := level U a 1) (by omega) x
    exact h (cho.two x h1 y hy hne.symm).le
  have A := level_area (by decide : 1 ≤ 2) card
  simp only [Nat.reduceSub,prefixSum,Nat.zero_add] at A
  have zeros := distinct_zeros G cho
  have h0 : level U a 0 ⊆ U := filter_subset ..
  rw [card_sdiff_of_subset h0] at zeros
  have := card_le_card h0
  have sub : isolated G U a ⊆ U :=
    Subset.trans (filter_subset ..) (filter_subset ..)
  have cardI := card_le_card sub
  have E := isolate_delete G ih sub (fun _ hx => (mem_filter.mp hx).2)
  exact Or.inr ⟨#U-#(isolated G U a),Nat.sub_le _ _,by omega⟩

end Erdos556.Levels
end

-- OddEarlyPathFinite
section
namespace Erdos556.OddEarly.Account
open Levels

def top (k L : Nat) :=
  if 8 ≤ k ∧ 8 ≤ L then 8*k else if k=9 then (if 6 ≤ L then 66 else 64) else 8*k-7

def ceiling (w q : Nat) := if w ≤ 2*q then q*(w-q) else w*w/4

def need (k X d F : Nat) := (k*X-F + (X-d-1))/(X-d)

def cutoff (k H M T X Y t : Nat) :=
  H*M + (k+1)*(X+Y) - ((k+1)*T+t*X)

def test (k L X Y : Nat) : Bool :=
  let h := L/2
  let t := L % 2
  let r := k+1-h-t
  let s := k+1-h
  let M := top k L-L
  let H := (L-1)/2
  let T := k*L+1-L*L/4
  if r ≤ X ∧ X ≤ 4*k-h-t ∧ s ≤ Y ∧ Y ≤ 4*k-h ∧ X+Y ≤ M then
    if H*M+(k+1)*(X+Y) < (k+1)*T+t*X then true else
    let R := cutoff k H M T X Y t
    let E := min (X*(Y-s)) (Y*(X-r))
    let F := min R ((R+(r-1)*E)/r)
    let dx := min r (X-1)
    let dy := min s (Y-1)
    let u := need k Y dy F
    let v := need k X dx F
    let q := max (u+(X-dx)) (v+(Y-dy))
    let z := M-dx-dy
    decide (X+u>4*k-h-t ∨ Y+v>4*k-h ∨ X+Y+u+v>M ∨
      (F < k*(X+Y) ∧ F+ceiling z q < k*M+(X-dx)*(Y-dy)))
  else true

def row (k L : Nat) : Bool :=
  if 4 ≤ L ∧ L+2 ≤ 2*k then
    allTo (fun X => allTo (test k L X) (4*k-L/2)) (4*k-L/2)
  else true

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem table5 : allTo (row 5) 8 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem table6 : allTo (row 6) 10 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem table7 : allTo (row 7) 12 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem table8 : allTo (row 8) 14 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem table9 : allTo (row 9) 16 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem checked {k L X Y : Nat} (lo : 5≤k) (hi : k≤9)
    (low : 4≤L) (high : L+2≤2*k) (x : X≤4*k-L/2) (y : Y≤4*k-L/2) :
    test k L X Y = true := by
  have line : allTo (row k) (2*k-2) = true := by
    rcases (show k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact table5
    · exact table6
    · exact table7
    · exact table8
    exact table9
  have s := extract line (show L≤2*k-2 by omega)
  rw [row,if_pos ⟨low,high⟩] at s
  have a := extract s x; exact extract a y

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sq (i j : Nat) : 4*(i*j) ≤ (i+j)*(i+j) := by
  rcases Nat.le_total i j with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w i]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w j]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ceiling_bound {i j q : Nat} (low : q ≤ max i j) :
    i*j ≤ ceiling (i+j) q := by
  unfold ceiling
  split
  · rcases le_max_iff.mp low with left|right
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le left
      have u := Nat.mul_le_mul_left r (show j ≤ q by omega)
      rw [show q+r+j-q=r+j by omega,Nat.add_mul,Nat.mul_add,Nat.mul_comm q r];omega
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le right
      have u := Nat.mul_le_mul_right r (show i ≤ q by omega)
      rw [show i+(q+r)-q=i+r by omega,Nat.mul_add,Nat.mul_add,Nat.mul_comm q i];omega
  have := sq i j;omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem reserve {k X D F v : Nat} (low : D < X)
    (pay : k*X ≤ F+v*(X-D)) : need k X D F ≤ v := by
  have pos : 0 < X-D := by omega
  have b : k*X-F+(X-D-1) < (v+1)*(X-D) := by rw [Nat.succ_mul];omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr b)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pad {M k a b p u v q F X Y : Nat}
    (len : p+u+v ≤ M)
    (cap : k*(p+u+v) ≤ F+u*v+u*b+a*v)
    (low : q ≤ max (u+a) (v+b))
    (x : a ≤ X) (y : b ≤ Y) (small : p = X+Y)
    (under : F < k*p) :
    k*M+a*b ≤ F+ceiling (M-(X-a)-(Y-b)) q := by
  let i := u+a
  let j := v+b
  let w := M-(p+u+v)
  have z : M-(X-a)-(Y-b) = i+j+w := by unfold i j w;omega
  have eq : M=p+u+v+w := by unfold w;omega
  have charge : k*(p+u+v)+a*b ≤ F+i*j := by
    unfold i j;rw [Nat.add_mul,Nat.mul_add u,Nat.mul_add a];omega
  have big : k ≤ i ∨ k ≤ j := by
    by_contra e
    have l : i < k := by omega
    have r : j < k := by omega
    have t := Nat.mul_le_mul_left u r.le
    have t' := Nat.mul_le_mul_right v l.le
    unfold i j at *
    rw [Nat.mul_add] at t
    rw [Nat.add_mul] at t'
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm k u] at cap
    omega
  rw [z,eq,Nat.mul_add k (p+u+v)]
  rcases big with left|right
  · have t := ceiling_bound (i:=i) (j:=j+w) (q:=q) (by omega)
    rw [Nat.mul_add,←Nat.add_assoc] at t
    have := Nat.mul_le_mul_right w left
    omega
  · have t := ceiling_bound (i:=i+w) (j:=j) (q:=q) (by omega)
    rw [Nat.add_mul,show i+w+j=i+j+w by omega,Nat.mul_comm w j] at t
    have := Nat.mul_le_mul_right w right
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem impossible {k L X Y u v E D W : Nat} (lo : 5 ≤ k) (hi : k ≤ 9)
    (low : 4 ≤ L) (high : L+2 ≤ 2*k)
    (xl : k+1-L/2-L % 2 ≤ X) (yl : k+1-L/2 ≤ Y)
    (xu : X+u ≤ 4*k-L/2-L % 2) (yu : Y+v ≤ 4*k-L/2)
    (size : X+Y+u+v ≤ top k L-L)
    (hot : E ≤ min (X*(Y-(k+1-L/2))) (Y*(X-(k+1-L/2-L % 2))))
    (price : (k+1)*(k*L+1-L*L/4)+L % 2*X+E+(k+1-L/2-L % 2)*D+(k+1)*W ≤
      (L-1)/2*(X+Y+u+v)+(k+1)*(X+Y))
    (left : k*X ≤ E+D+W+v*(X-min (k+1-L/2-L % 2) (X-1)))
    (right : k*Y ≤ E+D+W+u*(Y-min (k+1-L/2) (Y-1)))
    (both : k*(X+Y+u+v) ≤ E+D+W+u*v+u*(Y-min (k+1-L/2) (Y-1))+
      (X-min (k+1-L/2-L % 2) (X-1))*v) : False := by
  let h := L/2
  let t := L % 2
  let r := k+1-h-t
  let s := k+1-h
  let M := top k L-L
  let H := (L-1)/2
  let T := k*L+1-L*L/4
  let dx := min r (X-1)
  let dy := min s (Y-1)
  let R := cutoff k H M T X Y t
  let e := min (X*(Y-s)) (Y*(X-r))
  let F := min R ((R+(r-1)*e)/r)
  let m := X+Y+u+v
  have hr : 1 ≤ r ∧ r ≤ k+1 := by unfold r h t;omega
  have ax : dx < X := by unfold dx r h t;omega
  have ay : dy < Y := by unfold dy s h;omega
  have ht : H*m ≤ H*M := Nat.mul_le_mul_left H size
  change (k+1)*T+t*X+E+r*D+(k+1)*W ≤ H*m+(k+1)*(X+Y) at price
  have le : (k+1)*T+t*X ≤ H*M+(k+1)*(X+Y) := by omega
  have paid : E+r*D+(k+1)*W ≤ R := by unfold R cutoff;omega
  have full : E+D+W ≤ F := by
    have dd := Nat.mul_le_mul_right D hr.1
    rw [Nat.one_mul] at dd
    have ww := Nat.mul_le_mul_right W hr.1
    rw [Nat.one_mul] at ww
    have ww' := Nat.mul_le_mul_right W hr.2
    apply le_min (by omega)
    apply (Nat.le_div_iff_mul_le hr.1).mpr
    have ed := Nat.mul_le_mul_left (r-1) (show E ≤ e from hot)
    rw [Nat.sub_mul,Nat.one_mul] at ed
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_add]
    omega
  have a : need k Y dy F ≤ u := reserve ay (right.trans (Nat.add_le_add_right full _))
  have b : need k X dx F ≤ v := reserve ax (left.trans (Nat.add_le_add_right full _))
  have out := checked (X:=X) (Y:=Y) lo hi low high (by omega) (by omega)
  unfold test at out
  change (if r ≤ X ∧ X ≤ 4*k-h-t ∧ s ≤ Y ∧ Y ≤ 4*k-h ∧ X+Y ≤ M then
    if H*M+(k+1)*(X+Y)<(k+1)*T+t*X then true else _ else true) = true at out
  rw [if_pos ⟨xl,by unfold h t;omega,yl,by unfold h;omega,by unfold M;omega⟩,
    if_neg (Nat.not_lt.mpr le),decide_eq_true_eq] at out
  change X+need k Y dy F > 4*k-L/2-L % 2 ∨ Y+need k X dx F > 4*k-L/2 ∨
    X+Y+need k Y dy F+need k X dx F > top k L-L ∨ (F < k*(X+Y) ∧
      F+ceiling (M-dx-dy) (max (need k Y dy F+(X-dx)) (need k X dx F+(Y-dy))) <
        k*M+(X-dx)*(Y-dy)) at out
  rcases out with bad|bad|bad|⟨under,bad⟩
  · omega
  · omega
  · omega
  have q := pad (a:=X-dx) (b:=Y-dy) (X:=X) (Y:=Y) (F:=F) size
    (both.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right full _) _) _))
    (q:=max (need k Y dy F+(X-dx)) (need k X dx F+(Y-dy))) (by omega)
    (by omega) (by omega) rfl under
  rw [show X-(X-dx)=dx by omega,show Y-(Y-dy)=dy by omega] at q
  exact (Nat.not_lt.mpr q) bad

end Erdos556.OddEarly.Account
end
