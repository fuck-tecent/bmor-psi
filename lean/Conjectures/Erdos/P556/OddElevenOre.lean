import Conjectures.Erdos.P556.OddPaths
import Conjectures.Erdos.P556.OddSmallCaps
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- OddFinite
section
namespace Erdos556.OddFinite
open Finset SimpleGraph Six Levels EvenCore OddGeneral
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {l s k t : ℕ}

section Ring
variable [NeZero l] {f : Fin l → V}

private def posns (f : Fin l → V) (x : V) (a : Fin l) :=
  (range l).filter fun i => G.Adj x (f (a + Fin.ofNat l i))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pos_count (hC : #C = l)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (x : V) (a : Fin l) : #(posns G f x a) = d G C x := by
  let v := fun i => f (a + Fin.ofNat l i)
  have inj : Set.InjOn v (range l) := by
    intro i hi j hj e
    have h := congrArg Fin.val (add_left_cancel (fi e))
    change i % l = j % l at h
    simpa only [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] using h
  have eq : C = (range l).image v := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact fm _
    · rw [card_image_of_injOn inj,card_range,hC]
  unfold d N
  rw [eq,filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
  rfl

omit [DecidableRel G.Adj] [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem flow (hl : 2 ≤ l)
    (fe : ∀ i, G.Adj (f i) (f (next i))) (a : Fin l) (j : ℕ) :
    G.Adj (f (a + Fin.ofNat l j)) (f (a + Fin.ofNat l (j+1))) := by
  rw [ofSucc hl,← add_assoc,← next_eq_add_one hl]
  exact fe _

omit [DecidableRel G.Adj] [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem chord (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {a : Fin l} {j : ℕ} (hj : j < l)
    (e : G.Adj (f a) (f (a + Fin.ofNat l j))) : Occurs G S (j+1) := by
  refine occurs_nat G (w:=fun i => f (a + Fin.ofNat l i))
    (fun _ _ => sub (fm _)) ?_ (fun i _ => flow G hl fe a i) ?_
  · intro i q hi hq eq
    have h := congrArg Fin.val (add_left_cancel (fi eq))
    change i % l = q % l at h
    simpa only [Nat.mod_eq_of_lt (show i < l by omega), Nat.mod_eq_of_lt (show q < l by omega)] using h
  · simpa using e.symm

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem through (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {a : Fin l} {j : ℕ} (hj : j < l)
    {x : V} (hx : x ∈ S \ C) (e : G.Adj x (f a))
    (z : G.Adj x (f (a + Fin.ofNat l j))) : Occurs G S (j+2) := by
  let w := fun i : ℕ => if i = j+1 then x else f (a + Fin.ofNat l i)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi
    unfold w; split
    · exact (mem_sdiff.mp hx).1
    · exact sub (fm _)
  · intro i q hi hq eq
    have sep (t : Fin l) : x ≠ f t := fun h => (mem_sdiff.mp hx).2 (h.symm ▸ fm _)
    unfold w at eq
    split_ifs at eq
    · omega
    · exact False.elim (sep _ eq)
    · exact False.elim (sep _ eq.symm)
    · have h := congrArg Fin.val (add_left_cancel (fi eq))
      change i % l = q % l at h
      simpa only [Nat.mod_eq_of_lt (show i < l by omega), Nat.mod_eq_of_lt (show q < l by omega)] using h
  · intro i hi
    by_cases h : i = j
    · subst i; simpa [w] using z.symm
    · simpa [w,h,show i ≠ j+1 by omega] using flow G hl fe a i
  · simp [w,e]

omit [DecidableRel G.Adj] [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem wrap (a : Fin l) {i : ℕ} (h : i ≤ l) :
    a + Fin.ofNat l i + Fin.ofNat l (l-i) = a := by
  rw [add_assoc,← ofAdd,Nat.add_sub_of_le h]
  simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem chordBound (hs : 5 ≤ s) (so : s % 2 = 1) (hl : s ≤ l) (lo : l % 2 = 1)
    (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ j, s ≤ j → j < l → j % 2 = 1 → ¬ Occurs G S j)
    (a : Fin l) : d G C (f a) ≤ s-1 := by
  let L := (range ((s-1)/2)).image fun j => if j = 0 then l-1 else 2*j
  let R := L.image fun j => l-j
  have lc : #L ≤ (s-1)/2 := card_image_le.trans (by rw [card_range])
  have rc : #R ≤ #L := card_image_le
  have cap (b : Fin l) (j : ℕ) (hj : j < l) (even : j % 2 = 0)
      (e : G.Adj (f b) (f (b + Fin.ofNat l j))) : j ∈ L := by
    by_cases edge : j = l-1
    · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [edge]⟩
    have small : j+1 < s := by
      by_contra! bad
      exact minimal (j+1) bad (by omega) (by omega) (chord G (by omega) sub fi fm fe hj e)
    have pos : j ≠ 0 := by intro eq; subst j; simp at e
    exact mem_image.mpr ⟨j/2,mem_range.mpr (by omega),by split <;> omega⟩
  rw [← pos_count G hC fi fm _ a]
  have le : posns G f (f a) a ⊆ L ∪ R := by
    intro j hj
    obtain ⟨h,e⟩ := mem_filter.mp hj
    have small := mem_range.mp h
    have pos : j ≠ 0 := by intro eq; subst j; simp at e
    by_cases ev : j % 2 = 0
    · exact mem_union_left _ (cap a j small ev e)
    · apply mem_union_right
      refine mem_image.mpr ⟨l-j,cap (a + Fin.ofNat l j) _ (by omega) (by omega) ?_,by omega⟩
      rw [wrap a small.le]
      exact e.symm
  exact (card_le_card le).trans ((card_union_le L R).trans (by omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem spacing (hs : 5 ≤ s) (hl : s ≤ l) (lo : l % 2 = 1)
    (sub : C ⊆ S) (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ j, s ≤ j → j < l → j % 2 = 1 → ¬ Occurs G S j)
    {x : V} (hx : x ∈ S \ C) {a : Fin l} {i j : ℕ}
    (hi : i ∈ posns G f x a) (hj : j ∈ posns G f x a) (lt : i < j) :
    ((j-i) % 2 = 0 → j-i < 4 ∨ l+2-s < j-i) ∧
    ((l-(j-i)) % 2 = 0 → l-(j-i) < 4 ∨ l+2-s < l-(j-i)) := by
  obtain ⟨pi,ei⟩ := mem_filter.mp hi
  obtain ⟨pj,ej⟩ := mem_filter.mp hj
  have lim := mem_range.mp pj
  have sum : a + Fin.ofNat l i + Fin.ofNat l (j-i) = a + Fin.ofNat l j := by
    rw [add_assoc,← ofAdd, Nat.add_sub_of_le lt.le]
  constructor
  · intro ev
    by_contra! bad
    apply minimal (l-(j-i)+2) (by omega) (by omega) (by omega)
    apply through G (by omega) sub fi fm fe (by omega) hx ej
    rw [← sum,wrap _ (by omega)]
    exact ei
  · intro ev
    by_contra! bad
    apply minimal (j-i+2) (by omega) (by omega) (by omega)
    apply through G (by omega) sub fi fm fe (by omega) hx ei
    rw [sum]
    exact ej

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem outsideFour (hs : 9 ≤ s) (so : s % 2 = 1) (hl : 3*s ≤ l+10) (lo : l % 2 = 1)
    (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ j, s ≤ j → j < l → j % 2 = 1 → ¬ Occurs G S j)
    {x : V} (hx : x ∈ S \ C) : d G C x ≤ 4 := by
  by_cases h : ∃ i, G.Adj x (f i)
  case neg =>
    rw [← pos_count G hC fi fm x 0]
    have e : posns G f x 0 = ∅ := eq_empty_of_forall_notMem
      fun _ hm => h ⟨_,(mem_filter.mp hm).2⟩
    simp [e]
  obtain ⟨i,e⟩ := h
  let a := i - Fin.ofNat l (s-4)
  let P := posns G f x a
  have center : s-4 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [a] using e⟩
  have gap {p q : ℕ} := spacing G (by omega) (by omega) lo sub fi fm fe minimal hx (a:=a) (i:=p) (j:=q)
  have window (j : ℕ) (hj : j ∈ P) : j ≤ 2*(s-4) := by
    have jl := mem_range.mp (mem_filter.mp hj).1
    by_contra! bad
    have ci : s-4 < j := by omega
    obtain ⟨p,q⟩ := gap center hj ci
    have a1 : s-3 ≤ j-(s-4) := by omega
    have a2 : s-3 ≤ l-(j-(s-4)) := by omega
    by_cases ev : (j-(s-4)) % 2 = 0
    · have := p ev; omega
    have := q (by omega)
    omega
  have parity (r : ℕ) : #(P.filter fun j => j % 2 = r) ≤ 2 := by
    let Q := P.filter fun j => j % 2 = r
    by_cases q : Q.Nonempty
    · obtain ⟨v,hv,low⟩ := exists_min_image Q id q
      obtain ⟨vp,vr⟩ := mem_filter.mp hv
      have subq : Q ⊆ {v,v+2} := by
        intro j hj
        have vj : v ≤ j := low j hj
        obtain ⟨jp,jr⟩ := mem_filter.mp hj
        by_cases eq : v = j
        · simp [eq]
        have bound := window j jp
        have := gap vp jp (by omega)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card subq).trans (by simp)
    · change #Q ≤ 2; simp [not_nonempty_iff_eq_empty.mp q]
  rw [← pos_count G hC fi fm x a]
  have split : P ⊆ (P.filter fun j => j % 2 = 0) ∪ (P.filter fun j => j % 2 = 1) := by
    intro j hj
    simp [hj]; omega
  exact (card_le_card split).trans ((card_union_le _ _).trans (by
    have := parity 0
    have := parity 1
    omega))
end Ring

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem seedBudget (hs : 9 ≤ s) (so : s % 2 = 1) (hl : 3*s ≤ l+10)
    (lo : l % 2 = 1) (ht : t < l) (block : blockStrict G k t S)
    (cycle : Occurs G S l)
    (minimal : ∀ j, s ≤ j → j < l → j % 2 = 1 → ¬ Occurs G S j) :
    2*(k*l) < l*(s-1) + 8*(#S-l) + 2*(k*t) := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
  have e : 2 * edges G C ≤ l * (s-1) := by
    rw [← hand]
    calc
      _ ≤ ∑ _ ∈ C, (s-1) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact chordBound G (by omega) so (by omega) lo hC sub fi inn fe minimal i
      _ = _ := by rw [sum_const,hC,smul_eq_mul]
  have a : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*4 := by
    unfold OddGeneral.contacts
    calc
      _ ≤ ∑ _ ∈ S \ C, 4 := sum_le_sum fun _ hx =>
        outsideFour G hs so hl lo hC sub fi inn fe minimal hx
      _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
  have h := (demands G block sub (by omega)).1
  rw [hC] at h
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem seed17 (hk : 20 ≤ k) (sz : #S ≤ 8*k+1) (ht : t ≤ 1)
    (block : blockStrict G k t S)
    (long : ∃ j, 17 ≤ j ∧ j % 2 = 1 ∧ Occurs G S j)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, 17 ≤ l ∧ l+2 ≤ 2*k+1 ∧ l % 2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  let P := fun j => 17 ≤ j ∧ j % 2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from long)
  have p : P l := Nat.find_spec long
  obtain ⟨large,odd,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have len : 2*k+3 ≤ l := by omega
    have minimal (j : ℕ) (hj : 17 ≤ j) (small : j < l) (o : j % 2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    have bad := seedBudget G (s:=17) (by decide) (by decide) (by omega) odd
      (by omega) block cycle minimal
    have ex := Nat.mul_le_mul_left k ht
    have prod := Nat.mul_le_mul_right (l-43) hk
    have back := congrArg (fun x => k*x) (Nat.sub_add_cancel (by omega : 43 ≤ l))
    rw [Nat.mul_add] at back
    omega
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  exact ⟨j,by omega,b,by omega,d,e⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem norm {m t : ℕ} (hm : m + l + k*t ≤ 8*k+1)
    (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hk : 53 ≤ k) :
    l*m + k*m + k*(l-(k+1)) + (k+1)*(k*t) + (k+1)*19 ≤
      k*k + (k+1)*(18*k) ∧
    l*m + k*m + k*(l-(k+1)) + (k+1)*(k*t) ≤
      k*k + (k+1)*(7*k+8*l) := by
  have H := Nat.mul_le_mul_left (l+k) hm
  have I := Nat.mul_le_mul_right (k*t) (show k+1 ≤ l+k by omega)
  have K := Nat.mul_le_mul_left k (show l-(k+1) ≤ k-2 by omega)
  have B := congrArg (fun t => k*t) (Nat.sub_add_cancel (show 2 ≤ k by omega))
  have P : 7*k*l + l + k + 2 ≤ l*l + 10*k*k := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hu
    have x := Nat.mul_le_mul_left a (show l ≤ 5*k+2 by omega)
    have y := congrArg (fun t => t*l) ha
    have z := congrArg (fun t => t*k) ha
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,Nat.mul_comm l k] at y z x ⊢
    rw [Nat.mul_comm a l] at y
    rw [Nat.mul_comm a k] at z
    rw [Nat.mul_comm a l,Nat.mul_left_comm a 5 k,Nat.mul_comm a k] at x
    omega
  have Q := Nat.mul_le_mul_left k (show l-(k+1) ≤ l by omega)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,Nat.one_mul,
    Nat.mul_left_comm l 8,Nat.mul_left_comm k 8,Nat.mul_left_comm k 18,
    Nat.mul_left_comm k 7,Nat.mul_comm l k] at H I P B ⊢
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem deficit53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    k*l+19 < edges G C + 18*k ∧ k*l < edges G C + 7*k + 8*l ∧
    (#(S \ C) ≤ 2*k → k*l < edges G C + 8*k) := by
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have m := (demands G h sub (by omega)).1
  rw [hC] at m
  have demand := Nat.mul_lt_mul_of_pos_left m (show 0 < k+1 by omega)
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have counts_le : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    · rw [Finset.disjoint_left]
      intro x p q
      have v := (mem_filter.mp p).2
      have w := (mem_filter.mp q).2
      omega
  let M := max #U (2*k)
  have w := Nat.mul_le_mul_left k ht
  have um : #U ≤ M := le_max_left _ _
  have j := singleton (k:=k) (show 2*k ≤ M from le_max_right _ _) (counts_le.trans um)
  have ml := Nat.mul_le_mul_left l um
  have bound : M+l+k*t ≤ 8*k+1 := by unfold M; omega
  obtain ⟨e,f⟩ := norm (m:=M) (t:=t) bound hl hu hk
  refine ⟨?_,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=k+1)
    simp only [Nat.mul_add] at demand ⊢
    unfold U at *
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=k+1)
    rw [Nat.mul_add (k+1) (edges G C + 7*k),Nat.mul_add (k+1) (edges G C)]
    rw [Nat.mul_add (k+1) (7*k)] at f
    rw [Nat.mul_add (k+1) (k*l),Nat.mul_add (k+1) (_ + _) (k*t),
      Nat.mul_add (k+1) (edges G C)] at demand
    unfold U at *
    omega
  · intro su
    have len : M = 2*k := max_eq_right su
    rw [len] at ml j
    have ll := Nat.mul_le_mul_right (2*k) hu
    have ex := Nat.mul_le_mul_left k (show l-(k+1) ≤ k by omega)
    have paid := Nat.mul_le_mul_left (k+1) w
    apply Nat.lt_of_mul_lt_mul_left (a:=k+1)
    rw [Nat.mul_add (k+1) (edges G C)]
    rw [Nat.mul_add (k+1) (k*l),Nat.mul_add (k+1) (_ + _) (k*t),
      Nat.mul_add (k+1) (edges G C)] at demand
    rw [Nat.mul_one] at paid
    rw [Nat.add_mul k 1 k,Nat.one_mul] at paid
    rw [Nat.add_mul k 1 (8*k),Nat.one_mul,Nat.mul_left_comm k 8]
    simp only [Nat.add_mul, Nat.mul_assoc,Nat.one_mul,Nat.mul_left_comm k 2,
      Nat.mul_left_comm l 2] at ll ml j
    unfold U at *
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shortNumeric {e : ℕ} (hk : 53 ≤ k) (hl : 17 ≤ l)
    (half : 2*e + l ≤ l*l) (a : k*l+19 < e + 18*k)
    (b : k*l < e + 7*k + 8*l) : 2*k ≤ l+20 := by
  by_contra! bad
  by_cases h : l ≤ k
  · have x := Nat.mul_le_mul_left (l-17) h
    have p := congrArg (fun z => z*l) (Nat.sub_add_cancel hl)
    have q := congrArg (fun z => z*k) (Nat.sub_add_cancel hl)
    have w := Nat.mul_le_mul_right (l-17) hk
    rw [Nat.add_mul] at p q
    rw [Nat.mul_comm l k] at q
    rw [Nat.mul_comm k] at w
    omega
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show l+21 ≤ 2*k by omega)
    have gap := Nat.mul_le_mul_right r (show 22 ≤ l by omega)
    have eq := congrArg (fun z => z*l) hr
    rw [Nat.mul_comm l r] at gap
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at eq
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem edgePair (C : Finset V) : 2*edges G C + #C ≤ #C * #C := by
  have bd := bound_edges G C
  unfold pairs at bd
  rw [Nat.mul_sub,Nat.mul_one] at bd
  by_cases p : 0 < #C
  · have := Nat.mul_le_mul_left #C p
    rw [Nat.mul_one] at this
    omega
  · simp [show #C = 0 by omega] at bd ⊢
    exact bd

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem dense53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, 2*k ≤ #D+20 ∧ (∀ x ∈ D, k < d G D x) := by
  obtain ⟨a,b,g⟩ := deficit53 G hk ht cap h hl hu hC sub cycle avoid
  have p := edgePair G C
  rw [hC] at p
  have len := shortNumeric hk hl p a b
  suffices ∀ W : Finset V, 2*k ≤ #W+20 → k * #W + 19 < edges G W + 18*k →
      ∃ D ⊆ W, 2*k ≤ #D+20 ∧ (∀ x ∈ D, k < d G D x) from
    this C (by omega) (by rw [hC]; exact a)
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro w e
    by_cases good : ∀ x ∈ W, k < d G W x
    · exact ⟨W,Subset.rfl,w,good⟩
    push Not at good
    obtain ⟨x,hx,low⟩ := good
    have pe := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at pe
    have card := card_erase_add_one hx
    rw [← card, Nat.mul_add, Nat.mul_one] at e
    have len' : 2*k ≤ #(W.erase x)+20 := by
      by_contra! bad
      have eq : #(W.erase x)+21 = 2*k := by omega
      have q := congrArg (fun z => z * #(W.erase x)) eq
      rw [Nat.add_mul,Nat.mul_assoc 2] at q
      have d := edgePair G (W.erase x)
      omega
    obtain ⟨D,s,r,t⟩ := ih _ (erase_ssubset hx) len' (by omega)
    exact ⟨D,s.trans (erase_subset ..),r,t⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem denseSmall53 (small : #(S \ C) ≤ 2*k) (hk : 53 ≤ k) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, 2*k ≤ #D+7 ∧ (∀ x ∈ D, k < d G D x) := by
  obtain ⟨a,b,g⟩ := deficit53 G hk ht cap h hl hu hC sub cycle avoid
  have p := edgePair G C
  rw [hC] at p
  have len : 2*k ≤ l+7 := by
    by_contra! bad
    have sp := g small
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show l+8 ≤ 2*k by omega)
    have gap := Nat.mul_le_mul_right r (show 9 ≤ l by omega)
    have eq := congrArg (fun z => z*l) hr
    rw [Nat.mul_comm l r] at gap
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at eq
    omega
  suffices ∀ W : Finset V, 2*k ≤ #W+7 → k * #W + 0 < edges G W + 8*k →
      ∃ D ⊆ W, 2*k ≤ #D+7 ∧ (∀ x ∈ D, k < d G D x) from
    this C (by omega) (by rw [hC]; exact g small)
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro w e
    by_cases good : ∀ x ∈ W, k < d G W x
    · exact ⟨W,Subset.rfl,w,good⟩
    push Not at good
    obtain ⟨x,hx,low⟩ := good
    have pe := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at pe
    have card := card_erase_add_one hx
    rw [← card, Nat.mul_add, Nat.mul_one] at e
    have len' : 2*k ≤ #(W.erase x)+7 := by
      by_contra! bad
      have eq : #(W.erase x)+8 = 2*k := by omega
      have q := congrArg (fun z => z * #(W.erase x)) eq
      rw [Nat.add_mul,Nat.mul_assoc 2] at q
      have d := edgePair G (W.erase x)
      omega
    obtain ⟨D,s,r,t⟩ := ih _ (erase_ssubset hx) len' (by omega)
    exact ⟨D,s.trans (erase_subset ..),r,t⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem lowPay {a b r : ℕ} (hk : 53 ≤ k) (hu : l+1 ≤ 2*k)
    (small : a ≤ (l+2)/3) (ret : 2 ≤ a → b = r) :
    (k+5)*a ≤ (k+5)*(1 + if a+b ≤ k then k else 0) + 3*(a*(r+1)) := by
  by_cases weak : a+b ≤ k
  · rw [if_pos weak]
    have := Nat.mul_le_mul_left (k+5) (show a ≤ 1+k by omega)
    omega
  rw [if_neg weak,add_zero,mul_one]
  by_cases light : a ≤ 1
  · have := Nat.mul_le_mul_left (k+5) light
    omega
  have le := Nat.mul_le_mul_right a (show k+5 ≤ 3*(r+1) by have := ret (by omega); omega)
  rw [Nat.mul_assoc, Nat.mul_comm (r+1)] at le
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lows53 (hk : 53 ≤ k) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    {L : Finset V} (ls : L ⊆ S \ C) (low : ∀ x ∈ L, d G C x ≤ (l+2)/3) :
    2 * OddGeneral.contacts G C L ≤ 2*(#L + k) + (min k 54-42)*#(S \ C) := by
  let U := S \ C
  let R := retained G (d G C)
  have law (x : V) (hx : x ∈ L) :
      (k+5)*d G C x ≤ (k+5)*(1 + if d G S x ≤ k then k else 0) +
        3*(d G C x*(d R U x + 1)) := by
    rw [split_d G sub x]
    apply lowPay hk hu (low x hx)
    intro h
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have a := sum_le_sum law
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const, smul_eq_mul,mul_one] at a
  have wt : #(L.filter fun x => d G S x ≤ k) ≤ 1 :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have wx := Nat.mul_le_mul_right k wt
  have raw : (∑ x ∈ L, d G C x * (d R U x + 1)) ≤ l * #U :=
    (sum_le_sum_of_subset_of_nonneg ls (fun _ _ _ => Nat.zero_le _)).trans
      (chargeAll G (by omega) hC sub cycle avoid)
  have factor : 6*l ≤ (k+5)*(min k 54-42) := by
    by_cases e : k ≤ 54
    · rw [min_eq_left e]
      have h := Nat.mul_le_mul_left (k-42) (show 58 ≤ k+5 by omega)
      rw [Nat.mul_comm (k-42) (k+5)] at h
      omega
    · rw [min_eq_right (by omega),show 54-42 = (12 : ℕ) by decide]
      omega
  have fac := Nat.mul_le_mul_right #U factor
  rw [Nat.mul_assoc,Nat.mul_assoc] at fac
  have cash := Nat.mul_le_mul_left (k+5)
    (Nat.add_le_add_left (show #(L.filter fun x => d G S x ≤ k) * k ≤ k by omega) #L)
  apply Nat.le_of_mul_le_mul_left (c:=k+5) _ (by omega)
  rw [Nat.mul_add, Nat.mul_left_comm (k+5) 2, Nat.mul_left_comm (k+5) 2]
  unfold OddGeneral.contacts
  change 2 * ((k+5) * ∑ x ∈ L, d G C x) ≤
    2 * ((k+5)*(#L+k)) + (k+5)*((min k 54-42)*#U)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem highs53 (hl : 17 ≤ l) (odd : l % 2 = 1)
    (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    {H : Finset V} (hs : H ⊆ S \ C) (high : ∀ x ∈ H, (l+2)/3 < d G C x) :
    2 * #H ≤ #(S \ C) + 4 ∧ OddGeneral.contacts G C H ≤ k * #H + k ∧
    edges G (S \ C) ≤ edges G ((S \ C) \ H) + #(S \ C) := by
  let X := H.filter fun x => k < d G C x
  let Y := S.filter fun x => d G S x ≤ k
  let Q := H \ (X ∪ Y)
  have small : #X ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨p,a⟩ := mem_filter.mp hx
    obtain ⟨q,b⟩ := mem_filter.mp hy
    by_contra ne
    have := pair_cap G (by omega) hC sub cycle avoid x (hs p) y (hs q) ne
    omega
  have qs : Q ⊆ S \ C := sdiff_subset.trans hs
  have bound (x : V) (hx : x ∈ Q) : d G C x ≤ k ∧ k < d G S x := by
    obtain ⟨p,a⟩ := mem_sdiff.mp hx
    have s := (mem_sdiff.mp (hs p)).1
    simp [X,Y,p,s] at a
    exact a
  have half := halfCount G (by omega) odd hu hC sub cycle avoid qs
    (fun x hx => high x (mem_sdiff.mp hx).1) (fun x hx => (bound x hx).1)
    (fun x hx => (bound x hx).2)
  have cover : H ⊆ Q ∪ (X ∪ Y) := by
    intro x hx; by_cases m : x ∈ X ∪ Y
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,m⟩)
  have z := (card_le_card cover).trans (card_union_le _ _)
  have u := card_union_le X Y
  change #Y ≤ 1 at weak
  have total : OddGeneral.contacts G C H ≤ k * #H + k := by
    have pay (x : V) (_ : x ∈ H) : d G C x ≤ k + if k < d G C x then k else 0 := by
      have le : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
      split <;> omega
    have val := sum_le_sum pay
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      Nat.mul_comm #H k] at val
    have m := Nat.mul_le_mul_right k small
    change OddGeneral.contacts G C H ≤ k * #H + #X*k at val
    omega
  exact ⟨by omega,total,(EvenCore.peel G hs).trans
    (Nat.add_le_add_left (highDegreeSum G (by omega) hC sub cycle avoid hs high) _)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sumPair {U : Finset V} (um : 2 ≤ #U)
    (cap : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → d G C x + d G C y ≤ 2*k) :
    OddGeneral.contacts G C U ≤ k * #U := by
  by_cases h : ∃ x ∈ U, k < d G C x
  · obtain ⟨x,hx,big⟩ := h
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(U.erase x) by rw [card_erase_of_mem hx]; omega)
    obtain ⟨yx,yu⟩ := mem_erase.mp hy
    have both := cap x hx y yu yx.symm
    have p : (∑ z ∈ (U.erase x).erase y, d G C z) ≤ k * #((U.erase x).erase y) := by
      calc
        _ ≤ ∑ _ ∈ (U.erase x).erase y, k := by
          apply sum_le_sum
          intro z hz
          obtain ⟨ne,zu⟩ := mem_erase.mp (mem_of_mem_erase hz)
          have := cap x hx z zu ne.symm
          omega
        _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    unfold OddGeneral.contacts
    rw [← add_sum_erase _ _ hx,← add_sum_erase _ _ hy,
      ← card_erase_add_one hx,← card_erase_add_one hy,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  push Not at h
  exact (sum_le_sum h).trans (by rw [sum_const,smul_eq_mul,Nat.mul_comm])

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cycleDeficit (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l) :
    edges G C + 2*k ≤ k*l+1 := by
  have h := edgePair G C
  rw [hC] at h
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hu
  have gap := Nat.mul_le_mul_right r (show 2 ≤ l by omega)
  have eq := congrArg (fun z => z*l) hr
  rw [Nat.mul_comm l r] at gap
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at eq
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem minExterior53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (h : blockStrict G k t S)
    (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) : 10 ≤ #(S \ C) := by
  by_contra! bad
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have all := (demands G h sub (by omega)).2
  have le : OddGeneral.contacts G C U ≤ k * #U := by
    refine sumPair G (by omega) ?_
    intro x hx y hy ne
    exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
  have ec := cycleDeficit G hl hu hC
  have eu := edgePair G U
  have sq := Nat.mul_le_mul (show #U ≤ 9 by exact Nat.le_of_lt_succ bad) (show #U ≤ 9 by exact Nat.le_of_lt_succ bad)
  have wt := Nat.mul_le_mul_left k ht
  rw [← card, Nat.mul_add] at all
  unfold U at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem margin {m a h q : ℕ} (hk : 53 ≤ k) (split : a+h = m)
    (ma : 10 ≤ m) (half : 2*h ≤ m+4)
    (choice : q = 11 ∨ (q = 37 ∧ 2*k ≤ m)) :
    (min k 54-42)*m + 2*(a+k) + 2*(k*h+k) + 2*(q*a+m) ≤ 2*(k*m) + 2*k - 2 := by
  have eq := congrArg (fun x => k*x) split
  rw [Nat.mul_add] at eq
  by_cases lo : k = 53
  · subst k
    rw [show min 53 54-42 = (11 : ℕ) by decide]
    rcases choice with rfl|⟨rfl,_⟩ <;> omega
  have big := Nat.mul_le_mul_left (a-1) (show 54 ≤ k by omega)
  rw [Nat.mul_comm (a-1) k,Nat.mul_sub,Nat.mul_one] at big
  rw [min_eq_right (by omega),show 54-42 = (12 : ℕ) by decide]
  have ma' := Nat.mul_le_mul_left k (show 1 ≤ a by omega)
  rw [Nat.mul_one] at ma'
  rcases choice with rfl|⟨rfl,_⟩ <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exterior53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (h : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l % 2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {q : ℕ} (choice : q = 11 ∨ (q = 37 ∧ 2*k ≤ #(S \ C))) :
    ∃ L ⊆ S \ C, q * #L < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have m : 10 ≤ #U := minExterior53 G hk ht size h hl hu hC sub cycle avoid
  obtain ⟨a,b,c⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := lows53 G hk hl hu hC sub cycle avoid weak ls (by
    intro x hx
    obtain ⟨p,o⟩ := mem_sdiff.mp hx
    exact Nat.le_of_not_gt (fun e => o (mem_filter.mpr ⟨p,e⟩)))
  have num := margin hk parts m a choice
  have e : OddGeneral.contacts G C L + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  have ec := cycleDeficit G hl hu hC
  have all := (demands G h sub (by omega)).2
  have wt := Nat.mul_le_mul_left k ht
  rw [← card,Nat.mul_add] at all
  refine ⟨L,ls,?_⟩
  by_contra! low
  change edges G U ≤ edges G L + #U at c
  unfold U at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem maximalPath {L : Finset V} {q : ℕ}
    (degree : ∀ y ∈ L, q < d G L y)
    (x : V) (xs : List V) (inside : ∀ y ∈ x::xs, y ∈ L)
    (nd : (x::xs).Nodup) (chain : (x::xs).IsChain G.Adj) :
    ∃ n, q+2 ≤ n ∧ Occurs G L n := by
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card
    (s:=(xs.take q).toFinset) (t:=N G L x) (by
      rw [List.toFinset_card_of_nodup (show (xs.take q).Nodup from (List.nodup_cons.mp nd).2.take),List.length_take]
      exact lt_of_le_of_lt (min_le_left _ _) (degree x (inside _ (by simp))))
  obtain ⟨yl,adj⟩ := mem_filter.mp hy
  by_cases p : y ∈ xs
  · obtain ⟨i,hi,yi⟩ := List.getElem_of_mem p
    have le : q ≤ i := by
      by_contra! small
      have ex : i < (xs.take q).length := by rw [List.length_take]; omega
      apply out
      rw [List.mem_toFinset,← yi,← List.getElem_take (h:=ex)]
      exact List.getElem_mem _
    let w := fun i : ℕ => (x::xs)[i]?.getD x
    have get (j : ℕ) (hj : j < (x::xs).length) : w j = (x::xs)[j] := by
      simp [w,List.getElem?_eq_getElem hj]
    have len : (x::xs).length = xs.length+1 := rfl
    refine ⟨i+2,by omega,occurs_nat G (w:=w) ?_ ?_ ?_ ?_⟩
    · intro j hj
      rw [get _ (by omega)]
      exact inside _ (List.getElem_mem _)
    · intro j t hj ht eq
      rw [get _ (by omega),get _ (by omega)] at eq
      exact nd.getElem_inj_iff.mp eq
    · intro j hj
      rw [get _ (by omega),get _ (by omega)]
      exact chain.getElem j (by omega)
    · rw [show i+2-1 = i+1 by omega,get _ (by omega),get _ (by omega)]
      simpa [yi] using adj.symm
  have dist : y ∉ x::xs := by simp [p,adj.ne.symm]
  have sub : (y::x::xs).toFinset ⊆ L := by
    intro v hv
    rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl|m
    · exact yl
    exact inside v m
  have nd' := List.nodup_cons.mpr ⟨dist,nd⟩
  exact maximalPath degree y (x::xs) (fun v hv => sub (List.mem_toFinset.mpr hv))
    nd' (List.isChain_cons_cons.mpr ⟨adj.symm,chain⟩)
termination_by #L - (x::xs).length
decreasing_by
  have m := card_le_card sub
  rw [List.toFinset_card_of_nodup nd',List.length_cons] at m
  rw [List.length_cons]; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cycleFromDensity {L : Finset V} {q : ℕ} (h : q * #L < edges G L) :
    ∃ n, q+2 ≤ n ∧ Occurs G L n := by
  obtain ⟨T,s,t,e⟩ := optimize G L q
  have ne : T.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no] at e
    simp [edges] at e
    unfold edges at h
    omega
  obtain ⟨x,hx⟩ := ne
  obtain ⟨n,lo,f,fi,fm,fe⟩ := maximalPath G (strict_degree G t)
    x [] (by simpa) (by simp) (by simp)
  exact ⟨n,lo,f,fi,fun i => s (fm i),fe⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem denseAndCycle53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (long : ∃ j, 17 ≤ j ∧ j % 2 = 1 ∧ Occurs G S j)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ D ⊆ S, ∃ r, #D+r = 2*k+1 ∧ 2 ≤ r ∧ r ≤ 21 ∧
      (∀ x ∈ D, k < d G D x) ∧ ∃ n, 13 ≤ n ∧ 2*r ≤ n+3 ∧ Occurs G (S \ D) n := by
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  have split : ∃ q : ℕ, (q = 11 ∨ q = 37 ∧ 2*k ≤ #(S \ C)) ∧
      ∃ D ⊆ C, 2*k ≤ #D+20 ∧ 2*(2*k+1) ≤ 2*#D+q+5 ∧ (∀ x ∈ D, k < d G D x) := by
    by_cases small : #(S \ C) ≤ 2*k
    · obtain ⟨D,s,m,a⟩ := denseSmall53 G small hk ht cap h hl hu hC sub cycle missing
      exact ⟨11,.inl rfl,D,s,by omega,by omega,a⟩
    obtain ⟨D,s,m,a⟩ := dense53 G hk ht cap h hl hu hC sub cycle missing
    exact ⟨37,.inr ⟨rfl,by omega⟩,D,s,m,by omega,a⟩
  obtain ⟨q,choice,D,s,m,b,a⟩ := split
  obtain ⟨L,ls,d⟩ := exterior53 G hk ht size h weak hl odd hu hC sub cycle missing choice
  obtain ⟨n,lo,g,gi,gm,ge⟩ := cycleFromDensity G d
  have small := card_le_card s
  refine ⟨D,s.trans sub,2*k+1-#D,by omega,by omega,by omega,a,n,by omega,by omega,g,gi,?_,ge⟩
  intro i
  obtain ⟨is,ic⟩ := mem_sdiff.mp (ls (gm i))
  exact mem_sdiff.mpr ⟨is,fun e => ic (s e)⟩

end Erdos556.OddFinite
end

-- NineEar
section
namespace Erdos556.Nine.Ear

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R X Y Z P : Mask 33}
variable {x y a d : Vertex 33}

private def tour (u : Fin 4) (i : Fin 9) : Fin 9 :=
  if i.val = 0 then 8 else
    ⟨(u.val + (if i.val % 2 = 1 then i.val/2 else 8-i.val/2)) % 8,by omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem tourInj : ∀ u : Fin 4, ∀ i j : Fin 9, tour u i = tour u j → i = j := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem separateTours : ∀ u v : Fin 4, u ≠ v → ∀ i j : Fin 9,
    ¬ ((tour u i = tour v j ∧ tour u (next i) = tour v (next j)) ∨
       (tour u i = tour v (next j) ∧ tour u (next i) = tour v j)) := by
  decide +kernel

private def mono (g : Color) : Coloring 33 := ⟨fun _ _ => g,fun _ _ => rfl⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem nineCap (avoid : ¬ HasMonoCycle c 9) (g : Color)
    (sz : size X = 9) : e c g X ≤ 32 := by
  have len : (verts X).length = 9 := (verts_length _).trans sz
  let f := fun i : Fin 9 => (verts X)[i.val]'(by omega)
  have inj : Function.Injective f := fun _ _ h => Fin.ext ((List.getElem_inj (distinctVerts X)).mp h)
  have mem : ∀ i, X (f i) = true := fun i => mem_verts.mp (List.getElem_mem _)
  have fail : ∀ u, ∃ i, c.color (f (tour u i)) (f (tour u (next i))) ≠ g := by
    intro u
    by_contra! h
    exact avoid ⟨fun i => f (tour u i),g,fun i j e => tourInj _ i j (inj e),h⟩
  choose w bad using fail
  let s := fun u => f (tour u (w u))
  let t := fun u => f (tour u (next (w u)))
  let edge := fun u => if s u < t u then (s u,t u) else (t u,s u)
  have ne : ∀ u, s u ≠ t u :=
    fun u h => next_ne_self (by decide : 2 ≤ 9) _ (tourInj u _ _ (inj h)).symm
  have ie : Function.Injective edge := by
    intro u v eq
    by_contra h
    apply separateTours u v h (w u) (w v)
    unfold edge at eq
    split_ifs at eq <;> obtain ⟨p,q⟩ := Prod.mk.inj eq
    · exact .inl ⟨inj p,inj q⟩
    · exact .inr ⟨inj p,inj q⟩
    · exact .inr ⟨inj q,inj p⟩
    · exact .inl ⟨inj q,inj p⟩
  let U := (edges (mono g) g).filter (inside X)
  let p := fun ij : Vertex 33 × Vertex 33 => decide (c.color ij.1 ij.2 = g)
  have sub : (List.finRange 4).map edge ⊆ U.filter (fun ij => !p ij) := by
    intro ij hij
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hij
    have hu : c.color (s u) (t u) ≠ g := bad u
    have ht : c.color (t u) (s u) ≠ g := by rw [c.symmetric]; exact hu
    have ms : X (s u) = true := mem _
    have mt : X (t u) = true := mem _
    have facts (v z : Vertex 33) (le : v < z) (n : c.color v z ≠ g)
        (mv : X v = true) (mz : X z = true) :
        (v,z) ∈ U.filter (fun ij => !p ij) := by
      have m : (v,z) ∈ List.finRange 33 ×ˢ List.finRange 33 :=
        List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨m,decide_eq_true ⟨le,rfl⟩⟩,by simp [inside,mv,mz]⟩,by simp [p,n]⟩
    unfold edge
    split
    · exact facts _ _ (by assumption) hu ms mt
    · exact facts (t u) (s u) (lt_of_le_of_ne (not_lt.mp (by assumption)) (ne u).symm) ht mt ms
  have bd := ((List.nodup_finRange _).map ie).length_le_of_subset sub
  rw [List.length_map,List.length_finRange] at bd
  have count : (U.filter p).length = e c g X := by
    unfold U e edges
    rw [List.countP_eq_length_filter,List.filter_filter,List.filter_filter,List.filter_filter]
    congr 2
    funext q
    simp [p,mono,Bool.and_left_comm,Bool.and_comm]
  have all : U.length = e (mono g) g X := List.countP_eq_length_filter.symm
  have eq := (List.filter_append_perm p U).length_eq
  rw [List.length_append,count,all] at eq
  change 4 ≤ (U.filter (fun x => !p x)).length at bd
  have h := completeCap (mono g) g X
  rw [sz] at h
  omega

def f (s : Nat) := s*s/4 - 4*s
def h₀ (s p : Nat) : Nat :=
  if p = 5 then s+6 else if p = 6 then 10 else if p = 7 then 1 else 0
def chords (p : Nat) := 2*(p-1) + (p-1)/2
def allowance (p : Nat) : Nat := if p = 5 then 3 else 2
def pairs (r : Nat) := r*(r-1)/2
def charge (r l : Nat) := min (pairs r - pairs (r-l)) (4*(r-1))
def ceilingH (s : Nat) := if s = 23 then 41 else if s = 22 then 38 else
  if s = 21 then 36 else if s = 20 then 36 else if s = 19 then 37 else
  if s = 18 then 40 else 42

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem residualRange {s p r : Nat} (lo : 17 ≤ s) (hi : s ≤ 23)
    (ear : 5 ≤ p) (order : s+p+r ≤ 33) (gap : h₀ s p < f s) : r ≤ 9 := by
  by_contra! h
  have a : s = 17 ∨ s = 18 := by omega
  have b : p = 5 ∨ p = 6 := by omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> revert gap <;> decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem residualCap {s p : Nat} (avoid : ¬HasMonoCycle c 9) (g : Color)
    (lo : 17 ≤ s) (hi : s ≤ 23) (ear : 5 ≤ p)
    (order : s+p+size X ≤ 33) (gap : h₀ s p < f s) :
    e c g X ≤ 4*(size X - 1) := by
  have r := residualRange lo hi ear order gap
  by_cases h : size X = 9
  · simpa [h] using nineCap avoid g h
  have edge := completeCap c g X
  have t : size X = 0 ∨ size X = 1 ∨ size X = 2 ∨ size X = 3 ∨ size X = 4 ∨
      size X = 5 ∨ size X = 6 ∨ size X = 7 ∨ size X = 8 := by omega
  rcases t with t|t|t|t|t|t|t|t|t <;> rw [t] at edge ⊢ <;> omega

private def table (s : Nat) : Prop :=
  ∀ p : Fin 17, 5 ≤ p.val → h₀ s p < f s →
    ∀ r : Fin 10, s + p.val + r.val ≤ 33 →
    ∀ l : Fin 10, l.val ≤ r.val →
    f s + chords p + 8 + allowance p * (r.val - l.val) + l.val + charge r l ≤
      ceilingH s + h₀ s p + 4*p.val

private instance tableDec (s : Nat) : Decidable (table s) := by
  unfold table
  infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem checked (s : Nat) (lo : 17 ≤ s) (hi : s ≤ 23) : table s := by
  have e : s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem arithmetic {s p r l : Nat} (lo : 17 ≤ s) (hi : s ≤ 23)
    (ear : 5 ≤ p) (order : s+p+r ≤ 33) (gap : h₀ s p < f s) (low : l ≤ r) :
    f s + chords p + 8 + allowance p*(r-l) + l + charge r l ≤
      42 + h₀ s p + 4*p := by
  have range := residualRange lo hi ear order gap
  have bound : ceilingH s ≤ 42 := by unfold ceilingH; split_ifs <;> omega
  have e := checked s lo hi ⟨p,by omega⟩ ear gap ⟨r,by omega⟩ order ⟨l,by omega⟩ low
  change f s + chords p + 8 + allowance p*(r-l) + l + charge r l ≤
    ceilingH s + h₀ s p + 4*p at e
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem swapCut (c : Coloring 33) (g : Color) (A D : Mask 33) :
    cut c g A D = cut c g D A := by
  apply List.countP_congr
  intro i _
  simp [across,Bool.or_comm]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem swap (a : Apart X B) : Apart B X := by
  intro i hi
  by_cases t : X i = true
  · exact False.elim (Bool.false_ne_true ((a i t).symm.trans hi))
  · exact Bool.eq_false_iff.mpr t

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sumCap (c : Coloring 33) (g : Color) (ap : Apart X B)
    {q : Nat} (h : ∀ i ∈ verts X, contacts c i g (verts B) ≤ q) :
    cut c g X B ≤ q*size X := by
  rw [cutSum c g ap,← verts_length]
  generalize verts X = T at *
  induction T with
  | nil => simp
  | cons i T ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cutAdd (c : Coloring 33) (g : Color)
    (ap : Apart X Y) (sep : Apart (join X Y) B) :
    cut c g (join X Y) B = cut c g X B + cut c g Y B := by
  have xb : Apart X B := fun i hi => sep i (by simp [join,hi])
  have yb : Apart Y B := fun i hi => sep i (by simp [join,hi])
  rw [cutSum c g sep,cutSum c g xb,cutSum c g yb,
    ((verts_join ap).map _).sum_eq,List.map_append,List.sum_append]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem manyFree (avoid : ¬HasMonoCycle c 9)
    (union : join L R = B) (ap : Apart L R)
    (fr : Free c g (verts R)) (left : Same c g B L)
    (sep : Apart X B) (miss : ∀ i ∈ verts X, Miss c g i R)
    (high : ∀ i ∈ verts X, 2 ≤ contacts c i g (verts B)) :
    Free c g (verts (join X R)) := by
  have sr : Apart X R := by
    intro i hi
    have h := sep i hi
    rw [←union] at h
    simp [join] at h
    exact h.2
  have fm : Free c g (verts X ++ verts R) := by
    refine freeMany avoid left (fun i hi => .inr (miss i hi)) fr
      (fun i hi => sep i (mem_verts.mp hi)) ?_
    intro i hi
    have u := high i hi
    have no : contacts c i g (verts R) = 0 :=
      List.countP_eq_zero.mpr (fun j hj t => miss _ hi _ hj (of_decide_eq_true t))
    have p : (verts B).Perm (verts L ++ verts R) := union ▸ verts_join ap
    unfold contacts at u no ⊢
    rw [p.countP_eq,List.countP_append,no,Nat.add_zero] at u
    exact u
  exact fun i hi j hj => fm i ((verts_join sr).mem_iff.mp hi)
    j ((verts_join sr).mem_iff.mp hj)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem simultaneous (h : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (opp : Opposite c g B L R) (left : Same c g B L) (right : Same c g B R)
    (sep : Apart X B) (high : ∀ i ∈ verts X, 2 ≤ contacts c i g (verts B)) :
    e c g X + cut c g X B ≤ 4*size X := by
  classical
  let D : Mask 33 := fun i => X i && decide (Miss c g i R)
  let F : Mask 33 := fun i => X i && !decide (Miss c g i R)
  have dm : ∀ i ∈ verts D, i ∈ verts X ∧ Miss c g i R := by simp [D]
  have fm : ∀ i ∈ verts F, i ∈ verts X ∧ ¬Miss c g i R := by simp [F]
  have sd : Apart D B := fun i hi =>
    sep i (mem_verts.mp (dm i (mem_verts.mpr hi)).1)
  have sf : Apart F B := fun i hi =>
    sep i (mem_verts.mp (fm i (mem_verts.mpr hi)).1)
  have freeD := manyFree avoid h.union h.ap h.fr left sd (fun i hi => (dm i hi).2)
    (fun i hi => high i (dm i hi).1)
  have rev : join R L = B := by
    rw [←h.union]
    funext i
    simp [join,Bool.or_comm]
  have freeF := manyFree avoid rev (swap h.ap) h.fl right sf
    (fun i hi => (oneSide avoid opp (sf i (mem_verts.mp hi))).resolve_right (fm i hi).2)
    (fun i hi => high i (fm i hi).1)
  have eq : join (join D R) (join F L) = join B X := by
    funext i
    rw [←h.union]
    by_cases t : Miss c g i R <;> cases l : L i <;> cases r : R i <;>
      simp [join,D,F,t,l,r]
  have bip : Bip c g (join B X) := eq ▸ bip_of_parts freeD freeF
  rw [swapCut]
  exact extension h.opt (swap sep) bip

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pairArith :
    ∀ x y : Fin 10, x.val + y.val ≤ 9 →
      pairs y + x.val*y.val = pairs (x.val+y.val) - pairs x := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem residualPrice (h : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (opp : Opposite c g B L R) (left : Same c g B L) (right : Same c g B R)
    (lo : 17 ≤ size B) (hi : size B ≤ 23)
    {p : Nat} (ear : 5 ≤ p) (order : size B+p+size Z ≤ 33)
    (gap : h₀ (size B) p < f (size B)) (sep : Apart Z B)
    (ap : Apart X Y) (union : join X Y = Z)
    (high : ∀ i ∈ verts X, 2 ≤ contacts c i g (verts B))
    (low : ∀ i ∈ verts Y, contacts c i g (verts B) ≤ 1) :
    e c g Z + cut c g Z B + 3*size Y ≤ 4*size Z + charge (size Z) (size Y) := by
  have range := residualRange lo hi ear order gap
  have sz := size_join ap
  have edges := e_join c g ap
  rw [union] at sz edges
  have xb : Apart X B := fun i hi => sep i (by rw [←union]; simp [join,hi])
  have yb : Apart Y B := fun i hi => sep i (by rw [←union]; simp [join,hi])
  have s := simultaneous h avoid opp left right xb high
  have capX := sumCap c g xb (q := 4)
    (fun i m => h.price avoid opp (xb i (mem_verts.mp m)))
  have capY := sumCap c g yb low
  have cutZ := cutAdd c g ap (show Apart (join X Y) B from union.symm ▸ sep)
  rw [union] at cutZ
  have er := residualCap avoid g lo hi ear order gap
  have ey : e c g Y ≤ pairs (size Y) := by
    have bd := completeCap c g Y
    unfold pairs
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have xy := cutBound c g ap
  have num : pairs (size Y) + size X * size Y = pairs (size Z) - pairs (size Z - size Y) := by
    rw [sz,Nat.add_sub_cancel]
    exact pairArith ⟨size X,by omega⟩ ⟨size Y,by omega⟩ (by change size X + size Y ≤ 9; omega)
  unfold charge
  omega

structure Charges (c : Coloring 33) (g : Color) (B P Z : Mask 33) : Prop where
  lo : 5 ≤ size P
  missing : e c g B + h₀ (size B) (size P) ≤ size B * size B / 4
  ear : e c g P + cut c g P B ≤ chords (size P) + 8
  high : ∀ i ∈ verts Z, 2 ≤ contacts c i g (verts B) →
    contacts c i g (verts P) ≤ allowance (size P)
  low : ∀ i ∈ verts Z, contacts c i g (verts B) ≤ 1 →
    contacts c i g (verts P) ≤ 4

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem earBudget (h : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (opp : Opposite c g B L R) (left : Same c g B L) (right : Same c g B R)
    (lo : 17 ≤ size B) (hi : size B ≤ 23)
    (pb : Apart P B) (zp : Apart Z (join P B)) (price : Charges c g B P Z) :
    phi c g 4 (join Z (join P B)) ≤ 42 := by
  let X : Mask 33 := fun i => Z i && decide (2 ≤ contacts c i g (verts B))
  let Y : Mask 33 := fun i => Z i && !decide (2 ≤ contacts c i g (verts B))
  have xy : Apart X Y := by
    intro i hi
    simp [X] at hi
    simp [Y,hi]
  have un : join X Y = Z := by
    funext i
    by_cases t : 2 ≤ contacts c i g (verts B) <;> simp [join,X,Y,t]
  have xh : ∀ i ∈ verts X, i ∈ verts Z ∧ 2 ≤ contacts c i g (verts B) := by simp [X]
  have yl : ∀ i ∈ verts Y, i ∈ verts Z ∧ contacts c i g (verts B) ≤ 1 := by
    intro i t
    simp [Y] at t
    exact ⟨mem_verts.mpr t.1,by omega⟩
  have zb : Apart Z B := by
    intro i hi
    have e := zp i hi
    simp [join] at e
    exact e.2
  have zp' : Apart Z P := by
    intro i hi
    have e := zp i hi
    simp [join] at e
    exact e.1
  have len := size_join zp
  rw [size_join pb] at len
  have order : size B + size P + size Z ≤ 33 := by
    have := outside_count (join Z (join P B))
    omega
  have pos := h.strict (by omega)
  have miss := price.missing
  have gap : h₀ (size B) (size P) < f (size B) := by unfold f; omega
  have res := residualPrice h avoid opp left right lo hi price.lo order gap zb xy un
    (fun _ t => (xh _ t).2) (fun _ t => (yl _ t).2)
  have total := size_join xy
  rw [un] at total
  have ar := arithmetic lo hi price.lo order gap (l := size Y) (by omega)
  have xp : Apart X P := fun i t => zp' i (mem_verts.mp (xh i (mem_verts.mpr t)).1)
  have yp : Apart Y P := fun i t => zp' i (mem_verts.mp (yl i (mem_verts.mpr t)).1)
  have capX := sumCap c g xp (q := allowance (size P)) (fun i t =>
    price.high i (xh i t).1 (xh i t).2)
  have capY := sumCap c g yp (q := 4) (fun i t =>
    price.low i (yl i t).1 (yl i t).2)
  have split := cutAdd c g xy (show Apart (join X Y) P from un.symm ▸ zp')
  rw [un] at split
  have cross := cutAdd c g pb (swap zp)
  rw [swapCut c g (join P B) Z,swapCut c g P Z,swapCut c g B Z] at cross
  have capP := price.ear
  have bound : e c g B + h₀ (size B) (size P) ≤ 4*size B + f (size B) := by
    unfold f
    omega
  rw [show size Z - size Y = size X by omega] at ar
  unfold phi
  rw [e_join c g zp,e_join c g pb,len]
  omega

end Erdos556.Nine.Ear
end

-- OddBlock
section
namespace Erdos556.OddBlock
open Finset SimpleGraph Six Levels OddGeneral
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S H A B X : Finset V} {k : Nat} {z w : V}

def OddIn (S : Finset V) := ∃ l : Nat, 3 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l

def Piece (H S : Finset V) (z : V) :=
  S ⊆ H ∧ z ∈ S ∧ ∀ x ∈ S, x ≠ z → ∀ y ∈ H, G.Adj x y → y ∈ S

def NoCut (S : Finset V) :=
  ∀ z ∈ S, ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
    A ∪ B = S.erase z → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem odd_size (occ : OddIn G S) : 3 ≤ #S := by
  obtain ⟨l,hl,_,v,vi,vm,_⟩ := occ
  have sub : univ.image v ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vm _
  have b := card_le_card sub
  rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin] at b
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem triangle {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : OddIn G S := by
  let L := [a,b,c]
  let f := fun i : Fin 3 => L.get ⟨i.val,i.isLt⟩
  have nd : L.Nodup := by simp [L,ab.ne,bc.ne,ca.ne.symm]
  refine ⟨3,by decide,by decide,f,fun _ _ e => Fin.ext
    (congrArg Fin.val (List.nodup_iff_injective_get.mp nd e)),?_,?_⟩
  · intro i;fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i;fin_cases i
    · exact ab
    · exact bc
    · exact ca

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem mantel (no : ¬OddIn G S) : 4 * edges G S ≤ #S * #S := by
  have localSum (x : V) (hx : x ∈ S) :
      (∑ y ∈ N G S x, (d G S x + d G S y)) ≤ ∑ _ ∈ N G S x, #S := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    have sep : Disjoint (N G S x) (N G S y) := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      obtain ⟨hz,xz⟩ := mem_filter.mp hz
      exact no (triangle G hx hy hz xy (mem_filter.mp hz').2 xz.symm)
    unfold d
    rw [← card_union_of_disjoint sep]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have c := sum_le_sum localSum
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at c
  rw [sum_cross_weighted] at c
  change (∑ x ∈ S, d G S x * d G S x) + (∑ x ∈ S, d G S x * d G S x) ≤
      ∑ x ∈ S, d G S x * #S at c
  rw [← sum_mul,hand] at c
  have cs := meanSq (d G S) S
  rw [hand] at cs
  by_cases h : edges G S = 0
  · simp [h]
  have p := Nat.mul_le_mul_left #S c
  rw [Nat.mul_add] at p
  have m := le_trans (Nat.add_le_add cs cs) p
  apply Nat.le_of_mul_le_mul_left (c:=2 * edges G S) (by
    rw [← Nat.mul_add] at m
    rw [show 4*edges G S=2*edges G S+2*edges G S by omega]
    rw [show #S * (2*edges G S * #S) = 2*edges G S * (#S*#S) by
      rw [Nat.mul_left_comm]] at m
    exact m) (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem piece_strict (st : strict G k H) (pc : Piece G H S z)
    {R : Finset V} (rs : R ⊂ S) (zr : z ∈ R) :
    edges G R + k * #S < edges G S + k * #R := by
  let X := S \ R
  have xs : X ⊆ S := sdiff_subset
  have xh : X ⊆ H := xs.trans pc.1
  have xn : 0 < #X := by
    unfold X
    rw [card_sdiff_of_subset rs.1]
    exact Nat.sub_pos_of_lt (card_lt_card rs)
  have sh := card_sdiff_add_card_eq_card xh
  have cut : H \ X ⊂ H :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun h => by rw [h] at sh; omega⟩
  have sc := st _ cut
  have ss : S \ X = R := by
    unfold X;rw [sdiff_sdiff_self_left,inter_eq_right.mpr rs.1]
  have eq : (∑ x ∈ X, d G (H \ X) x) = ∑ x ∈ X, d G R x := by
    apply sum_congr rfl
    intro x hx
    have xz : x ≠ z := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ zr)
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨yh,yn⟩,adj⟩
      exact ⟨ss ▸ (mem_sdiff.mpr ⟨pc.2.2 x (xs hx) xz y yh adj,yn⟩ : y ∈ S \ X),adj⟩
    · rintro ⟨yr,adj⟩
      exact ⟨⟨pc.1 (rs.1 yr),fun h => (mem_sdiff.mp h).2 yr⟩,adj⟩
  rw [split_edges G xh,eq] at sc
  rw [split_edges G xs,ss]
  have eq' := card_sdiff_add_card_eq_card xs
  rw [ss] at eq'
  have k1 := congrArg (fun n => k*n) sh
  have k2 := congrArg (fun n => k*n) eq'
  simp only [Nat.mul_add] at k1 k2
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem transfer (st : strict G k H) (pc : Piece G H S z) : blockStrict G k 1 S := by
  intro R rs r
  have sz := card_insert_le z R
  have ins : insert z R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨insert_subset pc.2.1 rs,fun e => by rw [e] at sz; omega⟩
  have a := piece_strict G st pc ins (mem_insert_self ..)
  have b := Nat.mul_le_mul_left k sz
  rw [Nat.mul_add,Nat.mul_one] at b
  have e := split_edges G (subset_insert z R)
  rw [Nat.mul_one]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem at_most_one (st : strict G k H) (pc : Piece G H S z) :
    #(S.filter fun x => d G S x ≤ k) ≤ 1 := by
  have only (x) (hx : x ∈ S.filter fun x => d G S x ≤ k) : x = z := by
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    by_contra ne
    have sub : N G H x ⊆ N G S x := by
      intro y hy
      obtain ⟨yh,xy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨pc.2.2 _ hx ne _ yh xy,xy⟩
    exact (strict_degree G st x (pc.1 hx)).not_ge ((card_le_card sub).trans e)
  exact card_le_one.mpr fun x hx y hy => (only x hx).trans (only y hy).symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem size_floor (h : blockStrict G k 1 S) (s : 2 ≤ #S) :
    2*k + 1 ≤ #S := by
  have e := h ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have c := bound_edges G S
  unfold pairs at c
  have step : 2*k*(#S-1) < #S*(#S-1) := by
    have a := Nat.mul_le_mul_left k s
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_right step

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem size_avoid (h : blockStrict G k 1 S) (s : 2 ≤ #S) (hk : 4 ≤ k)
    (avoid : ¬Occurs G S (2*k+1)) : 2*k+2 ≤ #S := by
  have f := size_floor G h s
  by_contra ne
  have eq : #S = 2*k+1 := by omega
  have e := h ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one,eq] at e
  have dense : pairs (2*k+1) - (2*k+1-4) < edges G S := by
    unfold pairs
    rw [Nat.add_sub_cancel,Nat.mul_comm,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have h := Nat.mul_le_mul_left k (show 3 ≤ 2*k+1 by omega)
    omega
  apply avoid
  refine close_loose G eq (Subset.refl _) ?_ (by omega) ?_
  · intro a ha b hb nn _
    have := core_sum G (by omega) eq dense a ha b hb nn
    exact Or.inl (by omega)
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #S by omega)
    refine loose_of_prefix G [v] (by simp) (by simp) (by simp) hv hv ?_ eq
    ext x; simp; grind

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem large_or_odd (st : strict G k H) (pc : Piece G H S z) (s : 2 ≤ #S)
    (no : ¬OddIn G S) : 4*k ≤ #S := by
  have e := transfer G st pc ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have c := mantel G no
  by_contra hn
  have e' : k*(#S-1) < edges G S := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left k s
    omega
  have d' := Nat.mul_le_mul_right (#S-1) (show #S+1 ≤ 4*k by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_assoc] at d'
  omega

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem split_odd (occ : OddIn G S) (sep : A ∪ B = S.erase z)
    (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    OddIn G (insert z A) ∨ OddIn G (insert z B) := by
  obtain ⟨l,hl,ho,v,vi,vm,ve⟩ := occ
  have : NeZero l := ⟨by omega⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin l, ∀ j, v j = z → i = j := by
    by_cases ex : ∃ j, v j = z
    · obtain ⟨j,hj⟩ := ex
      exact ⟨j,fun t ht => vi (hj.trans ht.symm)⟩
    exact ⟨0,fun j h => False.elim (ex ⟨j,h⟩)⟩
  let f := fun j : Fin l => v (next i+j)
  have fi : Function.Injective f := fun _ _ h => add_left_cancel (vi h)
  have fe : ∀ j, G.Adj (f j) (f (next j)) := by
    intro j
    have a := ve (next i+j)
    rw [next_eq_add_one (by omega) (next i+j),add_assoc,← next_eq_add_one (by omega)] at a
    exact a
  have belong (j : Fin l) : f j ∈ A ∨ f j ∈ B ∨ f j = z := by
    by_cases h : f j = z
    · exact Or.inr (Or.inr h)
    have u : f j ∈ A ∪ B := sep.symm ▸ (mem_erase.mpr ⟨h,vm _⟩ : f j ∈ S.erase z)
    exact (mem_union.mp u).imp_right Or.inl
  have nz (j : Fin l) (hj : j.val+1 < l) : f j ≠ z := by
    intro e
    have t := hi (next i+j) e
    rw [next_eq_add_one (by omega),add_assoc] at t
    have eq : 1+j = (0:Fin l) := add_left_cancel (a:=i) (t.symm.trans (add_zero _).symm)
    rw [add_comm,← next_eq_add_one (by omega)] at eq
    have n := congrArg Fin.val eq
    rw [next_val_of_lt hj,Fin.val_zero] at n
    omega
  have same (j : Fin l) : f j = z ∨ (f j ∈ A ↔ f 0 ∈ A) ∧ (f j ∈ B ↔ f 0 ∈ B) := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => exact .inr ⟨Iff.rfl,Iff.rfl⟩
    | succ j ih =>
      let u : Fin l := ⟨j,by omega⟩
      let w : Fin l := ⟨j+1,hj⟩
      by_cases e : f w = z
      · exact .inl e
      have hu : f u ≠ z := nz _ hj
      have prev := (ih (by omega)).resolve_left hu
      have a : G.Adj (f u) (f w) := by
        rw [show w = next u by apply Fin.ext; exact (next_val_of_lt (i:=u) hj).symm]
        exact fe u
      have s := belong u
      have t := belong w
      have h1 : f u ∈ A → f w ∈ B → False := fun h k => no _ h _ k a
      have h2 : f w ∈ A → f u ∈ B → False := fun h k => no _ h _ k a.symm
      change (f u ∈ A ↔ f 0 ∈ A) ∧ (f u ∈ B ↔ f 0 ∈ B) at prev
      right
      change (f w ∈ A ↔ f 0 ∈ A) ∧ (f w ∈ B ↔ f 0 ∈ B)
      tauto
  rcases belong 0 with ha | hb | hz
  · left; refine ⟨l,hl,ho,f,fi,fun j => mem_insert.mpr ?_,fe⟩
    exact (same j).imp_right fun h => h.1.mpr ha
  · right; refine ⟨l,hl,ho,f,fi,fun j => mem_insert.mpr ?_,fe⟩
    exact (same j).imp_right fun h => h.2.mpr hb
  · exact False.elim (nz 0 (by simp;omega) hz)

def LeastPiece (H S : Finset V) : Prop :=
  ∀ T z, Piece G H T z → OddIn G T → #S ≤ #T

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem small_piece (global : #H ≤ 8*k+1) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S) (proper : S ≠ H) :
    Finset.card S ≤ 4*k+2 := by
  let T := insert w (H \ S)
  have p : Piece G H T w := by
    refine ⟨insert_subset (pc.1 pc.2.1) sdiff_subset,mem_insert_self ..,?_⟩
    intro x hx xw y hy xy
    have xs := (mem_sdiff.mp ((mem_insert.mp hx).resolve_left xw)).2
    by_cases yw : y = w
    · exact mem_insert.mpr (Or.inl yw)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy,fun h =>
      xs (pc.2.2 y h yw x (mem_sdiff.mp ((mem_insert.mp hx).resolve_left xw)).1 xy.symm)⟩)
  have sz : #T = #H - #S + 1 := by
    unfold T
    rw [card_insert_of_notMem (by simp [pc.2.1]),card_sdiff_of_subset pc.1]
  have shr := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨pc.1,proper⟩)
  by_cases h : OddIn G T
  · have := least T _ p h
    omega
  · have := large_or_odd G st p (by omega) h
    omega

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem subpiece (pc : Piece G H S w) (zs : z ∈ S)
    (cover : A ∪ B = S.erase z) (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (ext : w ∉ A ∨ S = H) : Piece G H (insert z A) z := by
  have sub : A ⊆ S.erase z := by rw [←cover];exact subset_union_left
  refine ⟨insert_subset (pc.1 zs) ((sub.trans (erase_subset ..)).trans pc.1),
    mem_insert_self ..,?_⟩
  intro x hx xz y hy xy
  have xa := (mem_insert.mp hx).resolve_left xz
  have ys : y ∈ S := by
    rcases ext with h|h
    · exact pc.2.2 x (mem_erase.mp (sub xa)).2 (by intro e;subst x;contradiction) y hy xy
    · rwa [h]
  by_cases yz : y = z
  · exact mem_insert.mpr (.inl yz)
  have yu : y ∈ A ∪ B := cover.symm ▸ (mem_erase.mpr ⟨yz,ys⟩ : y ∈ S.erase z)
  exact mem_insert_of_mem ((mem_union.mp yu).resolve_right (fun yb => no x xa y yb xy))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cut_contra (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S)
    (zs : z ∈ S) (bn : B.Nonempty) (dis : Disjoint A B) (cover : A ∪ B = S.erase z)
    (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (oa : OddIn G (insert z A)) : False := by
  have za : z ∉ A := by intro e; have h := mem_union_left B e;rw [cover] at h;simp at h
  have zb : z ∉ B := by intro e; have h := mem_union_right A e;rw [cover] at h;simp at h
  have sa := card_insert_of_notMem za
  have sb := card_insert_of_notMem zb
  have ha := odd_size G oa
  have bh := card_pos.mpr bn
  have sz := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem zs] at sz
  have sn := card_pos.mpr ⟨_,zs⟩
  have bad : ¬(w ∉ A ∨ S = H) := by
    intro e
    have := least _ _ (subpiece G pc zs cover no e) oa
    omega
  have wa : w ∈ A := by by_contra h;exact bad (.inl h)
  have wb : w ∉ B := disjoint_left.mp dis wa
  have hs := small_piece G global st pc least (fun h => bad (.inr h))
  have pb := subpiece G pc zs ((union_comm B A).trans cover)
    (fun b hb a ha h => no a ha b hb h.symm) (Or.inl wb)
  have big := large_or_odd G st pb (by omega) (fun h => by
    have := least _ _ pb h
    omega)
  obtain ⟨x,hx,xw⟩ := exists_mem_ne (s:=A) (by omega) w
  have xs : x ∈ S := by
    have a := mem_union_left B hx
    rw [cover] at a
    exact (mem_erase.mp a).2
  have sub : N G H x ⊆ insert z A := by
    intro y hy
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have ys := pc.2.2 x xs xw y yh xy
    by_cases yz : y = z
    · exact mem_insert.mpr (.inl yz)
    have yu : y ∈ A ∪ B := cover.symm ▸ (mem_erase.mpr ⟨yz,ys⟩ : y ∈ S.erase z)
    exact mem_insert_of_mem ((mem_union.mp yu).resolve_right (fun yb => no x hx y yb xy))
  have a := card_le_card sub
  have b := strict_degree G st x (pc.1 xs)
  unfold d at b
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem no_cut (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S) (occ : OddIn G S) : NoCut G S := by
  intro z zs A B an bn dis cover
  by_contra no
  have n : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb ab => no ⟨a,ha,b,hb,ab⟩
  rcases split_odd G occ cover n with h|h
  · exact cut_contra G global hk st pc least zs bn dis cover n h
  · exact cut_contra G global hk st pc least zs an dis.symm ((union_comm B A).trans cover)
      (fun b hb a ha e => n a ha b hb e.symm) h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extract (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ S : Finset V, ∃ t : Nat, S ⊆ H ∧ 2*k+2 ≤ #S ∧ #S ≤ 8*k+1 ∧
      (t = 1 → #S ≤ 4*k+2) ∧ t ≤ 1 ∧ blockStrict G k t S ∧
      #(S.filter fun x => d G S x ≤ k) ≤ 1 ∧ OddIn G S ∧ NoCut G S := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) hk free
  have low := at_most_one G st pc
  have nc := no_cut G global hk st pc least occ
  by_cases eq : S = H
  · subst S
    exact ⟨H,0,Subset.refl _,lo,global,by simp,by decide,strict_block G st,low,occ,nc⟩
  · exact ⟨S,1,pc.1,lo,(card_le_card pc.1).trans global,fun _ =>
      small_piece G global st pc least eq,le_rfl,bl,low,occ,nc⟩

end Erdos556.OddBlock
end

-- OddElevenOre
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ex11 (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V}
    (n : #U=11) (no : ¬ Occurs G U 11) :
    edges G U ≤ 46 ∧ (edges G U = 46 → ∃ x ∈ U, d G U x = 1 ∧
      ∀ a ∈ U.erase x, ∀ b ∈ U.erase x, a ≠ b → G.Adj a b) := by
  by_cases high : 46 ≤ edges G U
  case neg => omega
  obtain ⟨x,hx,least⟩ := exists_min_image U (d G U) (card_pos.mp (by omega))
  have low : d G U x ≤ 5 := by
    by_contra! big
    have ore : Ore G U U := by
      intro a ha b hb _ _
      have := least a ha
      have := least b hb
      exact Or.inl (by omega)
    apply no
    apply close_loose G n Subset.rfl ore (by decide)
    apply loose_of_prefix G [x] (by simp) (by simp) (by simp) hx hx _ n
    simp [hx]
  let C := U.erase x
  have sz : #C=10 := by unfold C;rw [card_erase_of_mem hx,n]
  have drop : edges G U ≤ edges G C + d G U x := edge_remove G hx
  have small : edges G C ≤ 45 := (bound_edges G C).trans (by rw [sz];decide)
  have endpt : d G U x ≤ 1 := by
    by_contra! large
    have ore : Ore G C U := by
      intro a ha b hb ab _
      have h := core_sum G (by decide : 6 ≤ 10) sz
        (show pairs 10-(10-4) < edges G C by unfold pairs;omega) a ha b hb ab
      exact Or.inl (by omega)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(N G U x) by change 0 < d G U x;omega)
    obtain ⟨b,hb,ba⟩ := exists_mem_ne (s:=N G U x) large a
    obtain ⟨au,xa⟩ := mem_filter.mp ha
    obtain ⟨bu,xb⟩ := mem_filter.mp hb
    have ac : a ∈ C := mem_erase.mpr ⟨xa.ne.symm,au⟩
    have bc : b ∈ C := mem_erase.mpr ⟨xb.ne.symm,bu⟩
    apply no
    apply close_loose G n (erase_subset ..) ore (by decide)
    apply loose_of_prefix G [a,x,b] (by simp [xa.ne.symm,ba.symm,xb.ne]) (by simp)
      (by simp [joins,xa.symm,xb]) ac bc _ n
    ext z
    simp [C]
    grind
  refine ⟨by omega,fun _ => ⟨x,hx,by omega,?_⟩⟩
  intro a ha b hb ab
  change a ∈ C at ha
  change b ∈ C at hb
  have all : N G C a = C.erase a := by
    have s : N G C a ⊆ C.erase a := by
      intro z hz
      obtain ⟨m,e⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨e.ne.symm,m⟩
    have one := edge_remove G ha
    have t := bound_edges G (C.erase a)
    rw [card_erase_of_mem ha,sz] at t
    change edges G (C.erase a) ≤ 36 at t
    apply eq_of_subset_of_card_le s
    rw [card_erase_of_mem ha,sz]
    change 10-1 ≤ d G C a
    omega
  have h : b ∈ N G C a := by rw [all];exact mem_erase.mpr ⟨ab.symm,hb⟩
  exact (mem_filter.mp h).2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem adaptive11 {c : Coloring 41} (avoid : ¬ HasMonoCycle c 11)
    (g : Color) (U : Finset (Vertex 41)) (lo : 11 ≤ #U) :
    edges (c.colourGraph g) U + peelCost 11 ≤ 46 + peelCost #U := by
  let G := c.colourGraph g
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases size : #U = 11
    · have no : ¬ Occurs G U 11 := by
        rintro ⟨f,fi,_,fe⟩
        exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (fe i).2⟩
      rw [size]
      exact Nat.add_le_add_right (ex11 G size no).1 _
    by_cases dense : ∀ z ∈ U, #U+2 ≤ 2*d G U z
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #U by omega)
      have pos : 0 < #(N G U x) := by
        have a := dense x hx
        change 0 < d G U x
        omega
      obtain ⟨y,hy⟩ := card_pos.mp pos
      obtain ⟨ym,adj⟩ := mem_filter.mp hy
      obtain ⟨f,fi,_,fst,lst,con⟩ := OddPaths.williamson G dense hx ym adj.ne
        (show 3 ≤ 11 by decide) lo
      exfalso
      apply avoid
      refine ⟨f,g,fun _ _ h => fi h,fun i => ?_⟩
      by_cases hi : i.val+1 < 11
      · exact (con i (next i) (Nat.mod_eq_of_lt hi).symm).2
      have e : i = ⟨11-1,by decide⟩ := Fin.ext (by simp;omega)
      have a : next i = ⟨0,by decide⟩ := Fin.ext (next_val_of_last (by omega))
      rw [a,e,lst,fst]
      exact adj.symm.2
    push Not at dense
    obtain ⟨x,hx,cheap⟩ := dense
    have card := card_erase_add_one hx
    have b := ih _ (erase_ssubset hx) (by omega)
    have e := edge_remove G hx
    rw [←card,show peelCost (#(U.erase x)+1) = peelCost #(U.erase x) + (#(U.erase x)+2)/2 from rfl]
    unfold G at e cheap
    omega

end Erdos556.OddEarly
end
