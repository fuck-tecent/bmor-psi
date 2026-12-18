import Conjectures.ArxivProblems.DeanGeneral.Reduction

/- Open Math Agents #103669, jeongminl and contributors, Apache 2.0.
   Ported to the finite graph statement. -/

def DeanPorted.OddGoal : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ},
    7 ≤ k → Odd k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → k ≤ G.minDegree → ∃ m ∈ G.cycleLengths, k ∣ m
/-! The odd case of Dean’s conjecture from the rooted path theorem. -/
namespace DeanPolygons
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

def PathIn (G : SimpleGraph V) (S : Set V) (x y : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length = n ∧ ∀ v ∈ p.support, v ∈ S

def JoinAt (S T : Set V) (v : V) : Prop := ∀ z ∈ S, z ∈ T → z = v

theorem edge_path {S : Set V} {x y : V} (h : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
    PathIn G S x y 1 := by
  refine ⟨.cons h .nil, Walk.IsPath.cons Walk.IsPath.nil (by simpa using h.ne), rfl, ?_⟩
  intro v hv
  simp at hv
  rcases hv with rfl | rfl <;> assumption

theorem join_paths {S T : Set V} {x y z : V} {n m : ℕ}
    (p : PathIn G S x y n) (q : PathIn G T y z m) (h : JoinAt S T y) :
    PathIn G (S ∪ T) x z (n+m) := by
  rcases p with ⟨p, hp, rfl, hs⟩
  rcases q with ⟨q, hq, rfl, ht⟩
  refine ⟨p.append q, ?_, Walk.length_append _ _, ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨hp.support_nodup, hq.support_nodup.tail, List.disjoint_left.mpr ?_⟩
    intro v hv hw
    have eq := h v (hs v hv) (ht v (List.mem_of_mem_tail hw))
    subst v
    have head : q.support = y :: q.support.tail := by cases q <;> rfl
    have nd := hq.support_nodup
    rw [head, List.nodup_cons] at nd
    exact nd.1 hw
  · intro v hv
    rw [Walk.support_append, List.mem_append] at hv
    exact hv.elim (fun hv => Or.inl (hs v hv)) (fun hv => Or.inr (ht v (List.mem_of_mem_tail hv)))

inductive Polygon (G : SimpleGraph V) : ℕ → V → V → Set V → ℕ → Prop
  | edge (d) {x y} (adj : G.Adj x y) : Polygon G d x y {x,y} 0
  | triangle {x u y S T s t} (base : G.Adj x y)
      (left : Polygon G 1 x u S s) (right : Polygon G 1 u y T t) (join : JoinAt S T u) :
      Polygon G 1 x y (S ∪ T) (s+t+1)
  | quadrangle {x u v y S T U s t r} (base : G.Adj x y)
      (left : Polygon G 2 x u S s) (middle : Polygon G 2 u v T t)
      (right : Polygon G 2 v y U r) (first : JoinAt S T u) (second : JoinAt (S ∪ T) U v) :
      Polygon G 2 x y ((S ∪ T) ∪ U) (s+t+r+1)

theorem Polygon.ends {d x y S n} (p : Polygon G d x y S n) : x ∈ S ∧ y ∈ S := by
  induction p with
  | edge => simp
  | triangle _ _ _ _ hl hr => exact ⟨Or.inl hl.1, Or.inr hr.2⟩
  | quadrangle _ _ _ _ _ _ hl _ hr => exact ⟨Or.inl (Or.inl hl.1), Or.inr hr.2⟩

theorem split_index {i s t : ℕ} (hi : i ≤ s+t) :
    ∃ a ≤ s, ∃ b ≤ t, i = a+b := by
  refine ⟨min i s, Nat.min_le_right _ _, i-min i s, ?_, ?_⟩ <;> omega

theorem Polygon.paths {d x y S n} (p : Polygon G d x y S n) :
    ∀ i ≤ n, PathIn G S x y (1+d*i) := by
  induction p with
  | edge d h =>
    intro i hi
    have : i = 0 := by omega
    simpa [this] using edge_path h (by simp : _ ∈ ({_,_} : Set V)) (by simp)
  | triangle h l r j il ir =>
    intro i hi
    cases i with
    | zero => simpa using edge_path h (Or.inl l.ends.1) (Or.inr r.ends.2)
    | succ i =>
      obtain ⟨a, ha, b, hb, eq⟩ := split_index (Nat.le_of_succ_le_succ hi)
      convert join_paths (il a ha) (ir b hb) j using 1
      omega
  | quadrangle h l m r j j' il im ir =>
    intro i hi
    cases i with
    | zero => simpa using edge_path h (Or.inl (Or.inl l.ends.1)) (Or.inr r.ends.2)
    | succ i =>
      obtain ⟨w, hw, c, hc, eq⟩ := split_index (Nat.le_of_succ_le_succ hi)
      obtain ⟨a, ha, b, hb, eq'⟩ := split_index hw
      convert join_paths (join_paths (il a ha) (im b hb) j) (ir c hc) j' using 1
      omega

end DeanPolygons

namespace DeanRootCores
open SimpleGraph DeanPolygons Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
theorem edgeIn {a b : V} {U : Set V} (e : G.Adj a b) (ha : a ∈ U) (hb : b ∈ U) :
    PathIn G U a b 1 := by
  refine ⟨e.toWalk,by simp [e.ne], rfl,?_⟩
  intro w hw
  have h : w=a ∨ w=b := by simpa [Adj.toWalk] using hw
  exact h.elim (fun e => e ▸ ha) (fun e => e ▸ hb)

omit [DecidableEq V] in
theorem prepend {a b c : V} {U W : Set V} {n : ℕ} (e : G.Adj a b)
    (p : PathIn G U b c n) (fresh : a ∉ U) (ha : a ∈ W) (sub : U ⊆ W) :
    PathIn G W a c (n+1) := by
  obtain ⟨p,hp,hl,hs⟩ := p
  refine ⟨.cons e p,hp.cons (fun h => fresh (hs _ h)),by simp [hl],?_⟩
  intro w hw
  exact (List.mem_cons.mp hw).elim (fun h => h ▸ ha) (fun h => sub (hs _ h))

theorem clique_chain {a b : V} {T : Finset V} {j : ℕ}
    (hab : a ≠ b) (ha : a ∉ T) (hb : b ∉ T) (cl : G.IsClique (T : Set V))
    (ea : ∀ u ∈ T, G.Adj a u) (eb : ∀ u ∈ T, G.Adj u b)
    (bound : j ≤ T.card) (direct : j=0 → G.Adj a b) :
    PathIn G (↑(insert a (insert b T)) : Set V) a b (j+1) := by
  induction j generalizing a T with
  | zero => exact edgeIn (direct rfl) (by simp) (by simp)
  | succ j ih =>
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < T.card)
    have tail := ih (a := u) (T := T.erase u) (fun h => hb (h ▸ hu)) (notMem_erase _ _)
      (fun h => hb (mem_erase.mp h).2)
      (fun _ hi _ hj h => cl (mem_erase.mp hi).2 (mem_erase.mp hj).2 h)
      (fun v hv => cl hu (mem_erase.mp hv).2 (Ne.symm (mem_erase.mp hv).1))
      (fun v hv => eb v (mem_erase.mp hv).2) (by rw [card_erase_of_mem hu]; omega)
      (fun _ => eb u hu)
    apply prepend (ea u hu) tail
    · simp [show a ≠ u from fun h => ha (h ▸ hu),hab,ha]
    · simp
    · intro v hv
      simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hv ⊢
      exact Or.inr (hv.elim (fun h => Or.inr (h ▸ hu))
        (fun h => h.imp_right (fun w => (mem_erase.mp w).2)))

structure CliqueCore (G : SimpleGraph V) (x : V) (T : Finset V) : Prop where
  fresh : x ∉ T
  clique : G.IsClique (T : Set V)
  edges : ∀ u ∈ T, G.Adj x u

theorem CliqueCore.paths {x t : V} {T : Finset V} (c : CliqueCore G x T) (ht : t ∈ T)
    {i : ℕ} (hi : i < T.card) : PathIn G (↑(insert x T) : Set V) x t (i+1) := by
  have p := clique_chain (T := T.erase t) (fun h => c.fresh (h ▸ ht))
    (a := x) (b := t) (fun h => c.fresh (mem_erase.mp h).2) (notMem_erase _ _)
    (fun _ hu _ hv h => c.clique (mem_erase.mp hu).2 (mem_erase.mp hv).2 h)
    (fun u hu => c.edges u (mem_erase.mp hu).2)
    (fun u hu => c.clique (mem_erase.mp hu).2 ht (mem_erase.mp hu).1)
    (j := i) (by rw [card_erase_of_mem ht]; omega) (fun _ => c.edges t ht)
  simpa [insert_erase ht] using p

structure BicliqueCore (G : SimpleGraph V) (x : V) (S T : Finset V) : Prop where
  freshS : x ∉ S
  freshT : x ∉ T
  disjoint : Disjoint S T
  edges : ∀ a ∈ insert x S, ∀ b ∈ T, G.Adj a b

theorem BicliqueCore.odd_paths {x t : V} {S T : Finset V} (c : BicliqueCore G x S T)
    (ht : t ∈ T) {i : ℕ} (hs : i ≤ S.card) (hi : i < T.card) :
    PathIn G (↑(insert x (S ∪ T)) : Set V) x t (2*i+1) := by
  induction i generalizing x S T with
  | zero => exact edgeIn (c.edges x (mem_insert_self ..) t ht) (by simp) (by simp [ht])
  | succ i ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<S.card)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (T.erase t).card by rw [card_erase_of_mem ht]; omega)
    obtain ⟨hbt,hbT⟩ := mem_erase.mp hb
    have small : BicliqueCore G a (S.erase a) (T.erase b) := by
      refine ⟨notMem_erase _ _,fun h => Finset.disjoint_left.mp c.disjoint ha (mem_erase.mp h).2,
        c.disjoint.mono (erase_subset ..) (erase_subset ..),?_⟩
      intro v hv w hw
      exact c.edges v (mem_insert_of_mem ((mem_insert.mp hv).elim (fun h => h ▸ ha)
        (fun h => (mem_erase.mp h).2))) w (mem_erase.mp hw).2
    have p := ih small (mem_erase.mpr ⟨Ne.symm hbt,ht⟩)
      (by rw [card_erase_of_mem ha]; omega) (by rw [card_erase_of_mem hbT]; omega)
    let U := insert b (insert a ((S.erase a) ∪ (T.erase b)))
    have ba := (c.edges a (mem_insert_of_mem ha) b hbT).symm
    have hba := ba.ne
    have bS := Finset.disjoint_right.mp c.disjoint hbT
    have q := prepend (W := (U : Set V)) ba p (by simp [hba,bS]) (by simp [U])
      (fun _ h => mem_insert_of_mem h)
    have xa : x ≠ a := fun h => c.freshS (h ▸ ha)
    have xb : x ≠ b := fun h => c.freshT (h ▸ hbT)
    have r := prepend (W := (↑(insert x (S ∪ T)) : Set V)) (c.edges x (mem_insert_self ..) b hbT) q
      (by simp [U,xa,xb,c.freshS,c.freshT]) (by simp) (by
        intro v hv
        change v ∈ U at hv
        simp only [U,mem_insert,mem_union,mem_erase] at hv
        exact mem_insert_of_mem (mem_union.mpr (hv.elim (fun h => Or.inr (h ▸ hbT))
          (fun h => h.elim (fun he => Or.inl (he ▸ ha)) (fun w => w.imp And.right And.right)))))
    exact r

theorem BicliqueCore.even_paths {x s : V} {S T : Finset V} (c : BicliqueCore G x S T)
    (hs : s ∈ S) {i : ℕ} (hi : i < S.card) (ht : i < T.card) :
    PathIn G (↑(insert x (S ∪ T)) : Set V) x s (2*i+2) := by
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0<T.card)
  have flip : BicliqueCore G b (T.erase b) S := by
    refine ⟨notMem_erase _ _,Finset.disjoint_right.mp c.disjoint hb,
      c.disjoint.symm.mono (erase_subset ..) (fun _ h => h),?_⟩
    intro u hu v hv
    rw [insert_erase hb] at hu
    exact (c.edges v (mem_insert_of_mem hv) u hu).symm
  have p := flip.odd_paths hs (i := i) (by rw [card_erase_of_mem hb]; omega) hi
  have xb : x ≠ b := fun e => c.freshT (e ▸ hb)
  exact prepend (c.edges x (mem_insert_self ..) b hb) p
    (by simp [xb,c.freshS,c.freshT]) (by simp) (by
      intro w hw
      simp only [coe_insert,Set.mem_insert_iff,coe_union,Set.mem_union,mem_coe] at hw ⊢
      exact Or.inr (hw.elim (fun e => Or.inr (e ▸ hb))
        (fun h => h.elim (fun h => Or.inr (mem_erase.mp h).2) Or.inl)))

end DeanRootCores

namespace DeanProgressions
open SimpleGraph

def Run (S : Set ℕ) (a d n : ℕ) : Prop := ∀ i < n, a + d * i ∈ S

def Admissible (S : Set ℕ) (n : ℕ) : Prop :=
  ∃ a d, (d = 1 ∨ d = 2) ∧ Run S a d n

theorem next_multiple {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∃ i < k, k ∣ a + i := by
  by_cases h : a % k = 0
  · exact ⟨0, hk, by simpa using Nat.dvd_of_mod_eq_zero h⟩
  · have hr := Nat.mod_lt a hk
    refine ⟨k - a % k, by omega, Nat.dvd_of_mod_eq_zero ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show k - a % k < k by omega),
      show a % k + (k - a % k) = k by omega, Nat.mod_self]

theorem divisible_of_consecutive {S : Set ℕ} {a k : ℕ} (hk : 0 < k)
    (h : Run S a 1 k) : ∃ m ∈ S, k ∣ m := by
  obtain ⟨i, hi, hm⟩ := next_multiple hk a
  exact ⟨_, by simpa using h i hi, hm⟩

theorem divisible_of_odd_step_two {S : Set ℕ} {a k : ℕ} (ho : Odd k)
    (h : Run S a 2 k) : ∃ m ∈ S, k ∣ m := by
  obtain ⟨q, hq⟩ := ho
  obtain ⟨i, hi, hm⟩ := next_multiple (show 0 < k by omega) a
  rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨_, h j (by omega), by rw [show a + 2*j = a+i by omega]; exact hm⟩
  · refine ⟨_, h (j + q + 1) (by omega), ?_⟩
    rw [show a + 2 * (j + q + 1) = (a + i) + k by omega]
    exact dvd_add hm (dvd_refl k)

theorem divisible_of_odd_admissible {S : Set ℕ} {k : ℕ} (ho : Odd k)
    (h : Admissible S k) : ∃ m ∈ S, k ∣ m := by
  obtain ⟨a, d, rfl | rfl, h⟩ := h
  · exact divisible_of_consecutive ho.pos h
  · exact divisible_of_odd_step_two ho h

theorem sum_same_step {X Y Z : Set ℕ} {a b d s t : ℕ}
    (hx : Run X a d (s+1)) (hy : Run Y b d (t+1))
    (hs : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ Z) : Run Z (a+b) d (s+t+1) := by
  intro i hi
  let j := min i s
  have hj : j ≤ s := Nat.min_le_right _ _
  have hji : j ≤ i := Nat.min_le_left _ _
  have hl : i-j ≤ t := by dsimp [j]; omega
  have h := hs _ (hx j (by omega)) _ (hy (i-j) (by omega))
  rwa [show a + d*j + (b + d*(i-j)) = a+b+d*i by
    have hsum : j + (i-j) = i := by omega
    linear_combination (norm := ring_nf) d * hsum] at h

theorem sum_mixed_steps {X Y Z : Set ℕ} {a b s t : ℕ}
    (hx : Run X a 2 (s+1)) (hy : Run Y b 1 (t+2))
    (hs : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ Z) : Run Z (a+b) 1 (2*s+t+2) := by
  intro i hi
  let j := min (i/2) s
  have hj : j ≤ s := Nat.min_le_right _ _
  have hj2 : 2*j ≤ i := by dsimp [j]; omega
  have hl : i-2*j < t+2 := by dsimp [j]; omega
  have h := hs _ (hx j (by omega)) _ (hy (i-2*j) hl)
  rwa [show a+2*j+(b+1*(i-2*j)) = a+b+1*i by omega] at h

theorem add_admissible {X Y Z : Set ℕ} {s t : ℕ}
    (hx : Admissible X (s+2)) (hy : Admissible Y (t+2))
    (hs : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ Z) : Admissible Z (s+t+3) := by
  obtain ⟨a, d, rfl | rfl, hx⟩ := hx <;> obtain ⟨b, e, rfl | rfl, hy⟩ := hy
  · exact ⟨_, _, Or.inl rfl, fun i hi =>
      sum_same_step hx hy hs i (by omega)⟩
  · have h := sum_mixed_steps hy hx (Z := Z) (fun y hY x hX => add_comm x y ▸ hs x hX y hY)
    exact ⟨_, _, Or.inl rfl, fun i hi => h i (by omega)⟩
  · exact ⟨_, _, Or.inl rfl, fun i hi => sum_mixed_steps hx hy hs i (by omega)⟩
  · exact ⟨_, _, Or.inr rfl, fun i hi => sum_same_step hx hy hs i (by omega)⟩

def Through {V : Type*} (G : SimpleGraph V) (x y : V) (S : Set V) : Set ℕ :=
  {m | ∃ p : G.Walk x y, p.IsPath ∧ p.length = m ∧
    ∀ v ∈ p.support, v = x ∨ v = y ∨ v ∈ S}

theorem cons_support {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    p.support = x :: p.support.tail := by cases p <;> rfl

theorem sum_through {V : Type*} {G : SimpleGraph V} {x y : V} {S T : Set V}
    (hne : x ≠ y) (hdis : Disjoint S T) {a b : ℕ}
    (ha : a ∈ Through G x y S) (hb : b ∈ Through G x y T) :
    a+b ∈ insert 2 G.cycleLengths := by
  obtain ⟨p, hp, rfl, hs⟩ := ha
  obtain ⟨q, hq, rfl, ht⟩ := hb
  by_cases h : p.length + q.length = 2
  · exact Or.inl h
  apply Or.inr
  have pos {u v : V} (w : G.Walk u v) (huv : u ≠ v) : 0 < w.length := by
    cases w with
    | nil => exact (huv rfl).elim
    | cons => simp
  have hp' := pos p hne
  have hq' := pos q hne
  have htail : p.support.tail.Disjoint q.reverse.support.tail := by
    apply List.disjoint_left.mpr
    intro v hv hw
    have np := hp.support_nodup
    rw [cons_support p, List.nodup_cons] at np
    have nq := hq.reverse.support_nodup
    rw [cons_support q.reverse, List.nodup_cons] at nq
    have nx : v ≠ x := fun he => np.1 (he ▸ hv)
    have ny : v ≠ y := fun he => nq.1 (he ▸ hw)
    have hs' := hs v (List.mem_of_mem_tail hv)
    have ht' := ht v (by simpa using List.mem_of_mem_tail hw)
    exact Set.disjoint_left.mp hdis (hs'.resolve_left nx |>.resolve_left ny)
      (ht'.resolve_left nx |>.resolve_left ny)
  refine ⟨x, p.append q.reverse, hp.isCycle_append hq.reverse htail ?_, by simp⟩
  rw [Walk.length_reverse]
  omega

theorem odd_two_cut {V : Type*} {G : SimpleGraph V} {x y : V} {S T : Set V}
    {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hne : x ≠ y) (hd : Disjoint S T)
    (hs : Admissible (Through G x y S) (k-1)) (ht : Admissible (Through G x y T) (k-1)) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  have eq : k-1 = (k-3)+2 := by omega
  rw [eq] at hs ht
  obtain ⟨a,d,had,hr⟩ := add_admissible hs ht
    (fun _ h1 _ h2 => sum_through hne hd h1 h2)
  obtain ⟨m, hm, hdiv⟩ := divisible_of_odd_admissible ho
    ⟨a,d,had,fun i hi => hr i (by omega)⟩
  rcases hm with he | hm
  · have h2 : k ∣ 2 := he ▸ hdiv
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · exact ⟨m,hm,hdiv⟩

end DeanProgressions

namespace DeanSeparations
open SimpleGraph

def addEdge {W : Type*} (G : SimpleGraph W) (x y : W) : SimpleGraph W where
  Adj a b := G.Adj a b ∨ (x ≠ y ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun a h ↦ by
    rcases h with h | ⟨hne, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
    · exact G.ne_of_adj h rfl
    · exact hne h2
    · exact hne h2.symm⟩

instance instDecidableRelAddEdge {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (x y : W) : DecidableRel (addEdge G x y).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a b ∨ _))

lemma le_addEdge {W : Type*} (G : SimpleGraph W) (x y : W) : G ≤ addEdge G x y :=
  fun _ _ h ↦ Or.inl h

lemma addEdge_adj_self {W : Type*} (G : SimpleGraph W) {x y : W} (hxy : x ≠ y) :
    (addEdge G x y).Adj x y :=
  Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩

theorem connected_of_accessible_projection {A B : Type*} {H : SimpleGraph A} {T : SimpleGraph B}
    (e : B ↪ A) (b : B) (hc : ∀ u v, H.Reachable (e u) (e v))
    (inside : ∀ u v, H.Adj (e u) (e v) → T.Adj u v)
    (cross : ∀ u v, H.Adj (e u) v → v ∉ Set.range e → u = b ∨ T.Adj u b) :
    T.Connected := by
  classical
  let f (v : A) : B := if h : v ∈ Set.range e then h.choose else b
  have retract (u : B) : f (e u) = u := by
    have hu : e u ∈ Set.range e := ⟨u, rfl⟩
    exact (dite_eq_left hu).trans (e.injective hu.choose_spec)
  have bridge {u v : A} (hu : u ∈ Set.range e) (hv : v ∉ Set.range e) (h : H.Adj u v) :
      T.Reachable (f u) (f v) := by
    obtain ⟨t,rfl⟩ := hu
    rw [retract, show f v = b from dite_eq_right hv]
    exact (cross t v h hv).elim (fun he => he ▸ Reachable.refl _) Adj.reachable
  have step {u v : A} (h : H.Adj u v) : T.Reachable (f u) (f v) := by
    by_cases hu : u ∈ Set.range e <;> by_cases hv : v ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hu
      obtain ⟨s,rfl⟩ := hv
      rw [retract,retract]
      exact (inside t s h).reachable
    · exact bridge hu hv h
    · exact (bridge hv hu h.symm).symm
    · simp only [f, dite_eq_right hu, dite_eq_right hv]
      exact Reachable.refl _
  have follows {u v : A} (p : H.Walk u v) : T.Reachable (f u) (f v) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (step h).trans ih
  refine @Connected.mk _ T (fun u v => ?_) ⟨b⟩
  obtain ⟨p⟩ := hc u v
  simpa only [retract] using follows p

theorem connected_projection {A B : Type*} {H : SimpleGraph A} {T : SimpleGraph B}
    (hc : H.Connected) (e : B ↪ A) (b : B)
    (inside : ∀ u v, H.Adj (e u) (e v) → T.Adj u v)
    (cross : ∀ u v, H.Adj (e u) v → v ∉ Set.range e → u = b ∨ T.Adj u b) :
    T.Connected := by
  exact connected_of_accessible_projection e b (fun u v => hc (e u) (e v)) inside cross

def Boundary {V : Type*} (G : SimpleGraph V) (W : Set V) (x y : W) : Prop :=
  ∀ (a : W) (v : V), G.Adj a.val v → v ∉ W → a = x ∨ a = y

theorem rooted_side {V : Type*} {G : SimpleGraph V}
    (hc : G.Connected) (hdel : ∀ r : V, (G.induce {v | v ≠ r}).Connected)
    {W : Set V} {x y : W} (hne : x ≠ y) (hb : Boundary G W x y) :
    let B := addEdge (G.induce W) x y
    B.Connected ∧ ∀ r : W, (B.induce {v | v ≠ r}).Connected := by
  let B := addEdge (G.induce W) x y
  have hxy : B.Adj x y := addEdge_adj_self _ hne
  have clique {a b : W} (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) : a = b ∨ B.Adj a b := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hxy
    · exact Or.inr hxy.symm
    · exact Or.inl rfl
  constructor
  · apply connected_projection hc (Function.Embedding.subtype (· ∈ W)) x (fun _ _ h => Or.inl h)
    intro u v h hv
    exact clique (hb u v h (fun hin => hv ⟨⟨v,hin⟩,rfl⟩)) (Or.inl rfl)
  · intro r
    classical
    have pick : ∃ b : W, (b = x ∨ b = y) ∧ b ≠ r := by
      by_cases h : x = r
      · exact ⟨y, Or.inr rfl, by grind⟩
      · exact ⟨x, Or.inl rfl, h⟩
    obtain ⟨b, hroot, hbr⟩ := pick
    let e : {a : W // a ≠ r} ↪ {v : V // v ≠ r.val} :=
      ⟨fun a => ⟨a.val.val, fun h => a.property (Subtype.ext h)⟩,
       fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t => t.val) h))⟩
    apply connected_projection (hdel r.val) e ⟨b,hbr⟩ (fun _ _ h => Or.inl h)
    intro a v h hv
    have outside : v.val ∉ W := by
      intro hin
      exact hv ⟨⟨⟨v.val,hin⟩, fun eq => v.property (congrArg Subtype.val eq)⟩, rfl⟩
    exact (clique (hb a.val v.val h outside) hroot).imp Subtype.ext id

theorem degree_on_side {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Set V} [DecidablePred (· ∈ W)] {x y : W}
    (hb : Boundary G W x y) (v : W) (hx : v ≠ x) (hy : v ≠ y) :
    (G.induce W).degree v = G.degree v.val := by
  apply degree_induce_of_neighborSet_subset
  intro u hu
  by_contra h
  exact (hb v u hu h).elim hx hy

end DeanSeparations

namespace DeanSeparations
open SimpleGraph DeanProgressions

def RootedPathTheorem (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (x y : V), x ≠ y → 4 ≤ Fintype.card V →
    (addEdge H x y).Connected → (∀ r, ((addEdge H x y).induce {v | v ≠ r}).Connected) →
    (∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k ≤ H.degree u ∨ k ≤ H.degree v) →
    Admissible (Through H x y Set.univ) (k-1)

theorem paths_on_side {k : ℕ} (hpaths : RootedPathTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hdel : ∀ r, (G.induce {v | v ≠ r}).Connected)
    (r : V) (hd : ∀ v ≠ r, k ≤ G.degree v)
    {W : Set V} [DecidablePred (· ∈ W)] (hsize : 4 ≤ Fintype.card W)
    (x y : W) (hne : x ≠ y) (hb : Boundary G W x y) :
    Admissible (Through G x.val y.val (W \ {x.val,y.val})) (k-1) := by
  obtain ⟨hconn,hdelete⟩ := rooted_side hc hdel hne hb
  have degree := fun v hx hy => degree_on_side hb v hx hy
  obtain ⟨a,d,hstep,hprog⟩ := hpaths (G.induce W) x y hne hsize hconn hdelete (by
    intro u v hux huy hvx hvy huv
    rw [degree u hux huy, degree v hvx hvy]
    by_cases hur : u.val = r
    · exact Or.inr (hd _ fun hvr => huv (Subtype.ext (hur.trans hvr.symm)))
    · exact Or.inl (hd _ hur))
  refine ⟨a,d,hstep,?_⟩
  intro i hi
  obtain ⟨p,hp,hpLen,_⟩ := hprog i hi
  let f : G.induce W ↪g G := Embedding.induce W
  have lifted : a+d*i ∈ Through G (f x) (f y) (W \ {x.val,y.val}) := by
    refine ⟨p.map f.toHom, hp.map f.injective, by simpa using hpLen, ?_⟩
    intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨t,_,rfl⟩ := hv
    change t.val = x.val ∨ t.val = y.val ∨ t.val ∈ W \ {x.val,y.val}
    by_cases hx : t.val = x.val
    · exact Or.inl hx
    by_cases hy : t.val = y.val
    · exact Or.inr (Or.inl hy)
    exact Or.inr (Or.inr ⟨t.property, by simp [hx,hy]⟩)
  exact lifted

theorem odd_separator {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hpaths : RootedPathTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hdel : ∀ r, (G.induce {v | v ≠ r}).Connected)
    (r : V) (hd : ∀ v ≠ r, k ≤ G.degree v)
    {S T : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
    (hs : 4 ≤ Fintype.card S) (ht : 4 ≤ Fintype.card T)
    (x y : V) (hne : x ≠ y) (hxS : x ∈ S) (hyS : y ∈ S) (hxT : x ∈ T) (hyT : y ∈ T)
    (bs : Boundary G S ⟨x,hxS⟩ ⟨y,hyS⟩) (bt : Boundary G T ⟨x,hxT⟩ ⟨y,hyT⟩)
    (sep : ∀ v ∈ S, v ∈ T → v = x ∨ v = y) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  have sides : Disjoint (S \ {x,y}) (T \ {x,y}) := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    exact hv.2 (sep v hv.1 hw.1)
  exact odd_two_cut hk ho hne sides
    (paths_on_side hpaths G hc hdel r hd hs _ _ (fun e => hne (congrArg Subtype.val e)) bs)
    (paths_on_side hpaths G hc hdel r hd ht _ _ (fun e => hne (congrArg Subtype.val e)) bt)

end DeanSeparations

namespace DeanBlocks
open SimpleGraph Finset

def IsTwoConn {W : Type*} (G : SimpleGraph W) : Prop :=
  G.Connected ∧ ∀ c : W, (G.induce {v : W | v ≠ c}).Connected

lemma induce_adj_val {W : Type*} {G : SimpleGraph W} {U : Set W}
    {u v : {w : W // w ∈ U}} (h : (G.induce U).Adj u v) : G.Adj u.1 v.1 := h

def liftWalk {W : Type*} {G : SimpleGraph W} {U : Set W} :
    ∀ {a b : {v : W // v ∈ U}}, (G.induce U).Walk a b → G.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons hadj rest => .cons (induce_adj_val hadj) (liftWalk rest)

lemma support_liftWalk_subset {W : Type*} {G : SimpleGraph W} {U : Set W}
    {a b : {v : W // v ∈ U}} (p : (G.induce U).Walk a b) :
    ∀ w ∈ (liftWalk p).support, w ∈ U := by
  induction p with
  | @nil u =>
    intro w hw
    dsimp only [liftWalk] at hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact u.2
  | @cons u _ _ _ rest ih =>
    intro w hw
    dsimp only [liftWalk] at hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact u.2
    · exact ih w hw

def pushWalk {W : Type*} {G : SimpleGraph W} {U : Set W} :
    ∀ {a b : W} (ha : a ∈ U) (hb : b ∈ U) (p : G.Walk a b),
      (∀ w ∈ p.support, w ∈ U) → (G.induce U).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil, _ => .nil
  | _, _, ha, hb, .cons (v := c) hadj rest, hmem =>
    let hc : c ∈ U := hmem c (by simp)
    let hadj' : (G.induce U).Adj ⟨_, ha⟩ ⟨c, hc⟩ := hadj
    .cons hadj' (pushWalk hc hb rest (fun w hw ↦ hmem w (by simp [hw])))

lemma reachable_induce_iff {W : Type*} {G : SimpleGraph W} {U : Set W} {a b : W}
    (ha : a ∈ U) (hb : b ∈ U) :
    (G.induce U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ ↔
      ∃ p : G.Walk a b, ∀ w ∈ p.support, w ∈ U := by
  constructor
  · rintro ⟨p⟩
    exact ⟨liftWalk p, support_liftWalk_subset p⟩
  · rintro ⟨p, hp⟩
    exact ⟨pushWalk ha hb p hp⟩

lemma connected_induce_of_base {W : Type*} {G : SimpleGraph W} {U : Set W} (b : W) (hb : b ∈ U)
    (hreach : ∀ a (ha : a ∈ U), (G.induce U).Reachable ⟨b, hb⟩ ⟨a, ha⟩) :
    (G.induce U).Connected :=
  @Connected.mk _ (G.induce U)
    (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hreach x hx).symm.trans (hreach y hy)) ⟨⟨b, hb⟩⟩

lemma first_exit {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (Q : Finset W) {q z : W} (hq : q ∈ Q) (hz : z ∉ Q) (p : G.Walk q z) :
    ∃ q' ∈ Q, ∃ w ∉ Q, G.Adj q' w ∧ w ∈ p.support ∧
      ∃ r : G.Walk q q', ∀ t ∈ r.support, t ∈ Q ∧ t ∈ p.support := by
  induction p with
  | nil => exact (hz hq).elim
  | @cons a b c hadj rest ih =>
    by_cases hb : b ∈ Q
    · obtain ⟨q', hq'Q, w, hwQ, hadj', hwp, r, hr⟩ := ih hb hz
      refine ⟨q', hq'Q, w, hwQ, hadj', by simp [hwp], .cons hadj r, ?_⟩
      intro t ht
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨hq, by simp⟩
      · exact ⟨(hr t ht).1, by simp [(hr t ht).2]⟩
    · refine ⟨a, hq, b, hb, hadj, by simp, .nil, ?_⟩
      intro t ht
      simp only [Walk.support_nil, List.mem_singleton] at ht
      subst ht
      exact ⟨hq, by simp⟩

noncomputable def compIn {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (U : Finset W) (s : W) : Finset W := by
  classical
  exact U.filter (fun v ↦ ∃ p : G.Walk s v, ∀ w ∈ p.support, w ∈ U)

lemma mem_compIn_iff {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s v : W} :
    v ∈ compIn G U s ↔ v ∈ U ∧ ∃ p : G.Walk s v, ∀ w ∈ p.support, w ∈ U := by
  classical
  simp [compIn]

lemma self_mem_compIn {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s : W} (hs : s ∈ U) : s ∈ compIn G U s := by
  rw [mem_compIn_iff]
  exact ⟨hs, .nil, by simp [hs]⟩

lemma compIn_subset {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s : W} : compIn G U s ⊆ U := by
  intro v hv
  exact (mem_compIn_iff.mp hv).1

lemma compIn_no_edge_out {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s a b : W} (ha : a ∈ compIn G U s) (hbU : b ∈ U) (hbC : b ∉ compIn G U s) :
    ¬ G.Adj a b := by
  intro hadj
  rcases mem_compIn_iff.mp ha with ⟨_, p, hp⟩
  apply hbC
  rw [mem_compIn_iff]
  refine ⟨hbU, p.append (.cons hadj .nil), ?_⟩
  intro w hw
  rw [Walk.support_append] at hw
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
    List.mem_singleton] at hw
  rcases hw with hw | rfl
  · exact hp w hw
  · exact hbU

lemma walk_in_U_stays_in_compIn {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s a b : W} (ha : a ∈ compIn G U s) (p : G.Walk a b)
    (hpU : ∀ w ∈ p.support, w ∈ U) :
    ∀ w ∈ p.support, w ∈ compIn G U s := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    rwa [hw]
  | @cons x y z hadj rest ih =>
    have hyU : y ∈ U := hpU y (by simp)
    have hyC : y ∈ compIn G U s := by
      by_contra hyC
      exact compIn_no_edge_out ha hyU hyC hadj
    intro w hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ha
    · exact ih hyC (fun t ht ↦ hpU t (by simp [ht])) w hw

lemma connected_induce_compIn {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s : W} (hs : s ∈ U) :
    (G.induce (compIn G U s : Set W)).Connected := by
  apply connected_induce_of_base s (self_mem_compIn hs)
  intro a ha
  rcases mem_compIn_iff.mp ha with ⟨_, p, hp⟩
  rw [reachable_induce_iff]
  exact ⟨p, walk_in_U_stays_in_compIn (self_mem_compIn hs) p hp⟩

lemma not_connected_induce_exists_disjoint_compIn {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {U : Finset W} (hU : U.Nonempty)
    (hnc : ¬ (G.induce (U : Set W)).Connected) :
    ∃ u ∈ U, ∃ v ∈ U, Disjoint (compIn G U u) (compIn G U v) := by
  rcases hU with ⟨u, hu⟩
  by_contra hall
  push Not at hall
  apply hnc
  apply connected_induce_of_base u hu
  intro v hv
  obtain ⟨w, hw⟩ := Finset.not_disjoint_iff.mp (hall u hu v hv)
  rcases mem_compIn_iff.mp hw.1 with ⟨_, p1, hp1⟩
  rcases mem_compIn_iff.mp hw.2 with ⟨_, p2, hp2⟩
  rw [reachable_induce_iff]
  refine ⟨p1.append p2.reverse, ?_⟩
  intro t ht
  rw [Walk.support_append] at ht
  rcases List.mem_append.mp ht with ht1 | ht2
  · exact hp1 t ht1
  · have ht2' : t ∈ p2.reverse.support := List.mem_of_mem_tail ht2
    rw [Walk.support_reverse, List.mem_reverse] at ht2'
    exact hp2 t ht2'

lemma degree_induce_compIn_union {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {U X : Finset W} {s a : W} (ha : a ∈ compIn G U s)
    (hX : Finset.univ \ U ⊆ X) :
    (G.induce (((compIn G U s ∪ X) : Finset W) : Set W)).degree
      ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left X ha)⟩ = G.degree a := by
  classical
  set S := compIn G U s ∪ X
  have haS : a ∈ (S : Set W) := Finset.mem_coe.mpr (Finset.mem_union_left X ha)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun (w : {v : W // v ∈ (S : Set W)}) _ ↦ w.1)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [SimpleGraph.mem_neighborFinset]
    exact hw
  · intro w1 _ w2 _ heq
    exact Subtype.ext heq
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwS : w ∈ S := by
      by_cases hwU : w ∈ U
      · apply Finset.mem_union_left
        by_contra hwC
        exact compIn_no_edge_out ha hwU hwC hw
      · exact Finset.mem_union_right _ (hX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩))
    exact ⟨⟨w, Finset.mem_coe.mpr hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩

def HasBlock {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (B : SimpleGraph W) (_ : DecidableRel B.Adj) (r : W),
    Nonempty (B ↪g G) ∧ 3 ≤ Fintype.card W ∧ IsTwoConn B ∧ ∀ v ≠ r, k ≤ B.degree v

def HasEndBlock {V : Type} (G : SimpleGraph V) (k : ℕ) (r : V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (B : SimpleGraph W) (_ : DecidableRel B.Adj) (b : W)
    (f : B ↪g G), 3 ≤ Fintype.card W ∧ IsTwoConn B ∧ (∀ v ≠ b, k ≤ B.degree v) ∧
    (∀ v, f v = r → v=b) ∧ (∀ v w, G.Adj (f v) w → w ∉ Set.range f → v=b)

theorem findBlock {k : ℕ} (hk : 2 ≤ k) :
    ∀ (N : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (r : V), Fintype.card V = N → 3 ≤ Fintype.card V → G.Connected →
      (∀ v ≠ r, k ≤ G.degree v) → HasEndBlock G k r := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro V _ _ G _ r hN hcard3 hG_conn hdeg
    by_contra hno
    have h2G : IsTwoConn G := by
      refine ⟨hG_conn, fun b ↦ ?_⟩
      by_contra hb_cut
      set Ub := Finset.univ.erase b
      have hUb_ne : Ub.Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
        omega
      have hnc_Ub : ¬ (G.induce (Ub : Set V)).Connected := by
        intro hconn
        apply hb_cut
        apply connected_induce_of_base hUb_ne.choose (Finset.mem_erase.mp hUb_ne.choose_spec).1
        intro a ha
        have haUb : a ∈ Ub := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
        obtain ⟨p, hp⟩ := (reachable_induce_iff hUb_ne.choose_spec haUb).mp
          (hconn.preconnected ⟨_, hUb_ne.choose_spec⟩ ⟨a, haUb⟩)
        exact (reachable_induce_iff _ ha).mpr ⟨p, fun w hw ↦ (Finset.mem_erase.mp (hp w hw)).1⟩
      obtain ⟨u1, hu1, u2, hu2, hdisj12⟩ :=
        not_connected_induce_exists_disjoint_compIn hUb_ne hnc_Ub

      have hex_no_r : ∃ u0 ∈ Ub, r ∉ compIn G Ub u0 ∧
          ∃ w_other ∈ Ub, w_other ∉ compIn G Ub u0 := by
        by_cases hr1 : r ∈ compIn G Ub u1
        · refine ⟨u2, hu2, Finset.disjoint_left.mp hdisj12 hr1, u1, hu1, ?_⟩
          exact Finset.disjoint_left.mp hdisj12 (self_mem_compIn hu1)
        · refine ⟨u1, hu1, hr1, u2, hu2, ?_⟩
          exact Finset.disjoint_right.mp hdisj12 (self_mem_compIn hu2)
      rcases hex_no_r with ⟨u0, hu0, hr_not_C0, w_other, hw_other_Ub, hw_not_C0⟩
      set C0 := compIn G Ub u0
      have hu0_C0 : u0 ∈ C0 := self_mem_compIn hu0
      set S0 := C0 ∪ ({b} : Finset V)
      have hb_not_C0 : b ∉ C0 := fun hm ↦ (Finset.mem_erase.mp (compIn_subset hm)).1 rfl
      have hdeg_u0 : k ≤ (G.induce (S0 : Set V)).degree
          ⟨u0, Finset.mem_coe.mpr (Finset.mem_union_left _ hu0_C0)⟩ := by
        rw [degree_induce_compIn_union hu0_C0]
        · exact hdeg u0 (fun h ↦ hr_not_C0 (h ▸ hu0_C0))
        · intro w hw
          simp only [Ub, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
            and_true, true_and, not_not] at hw
          exact Finset.mem_singleton.mpr hw
      have hcard_S0 : 3 ≤ Fintype.card (S0 : Set V) := by
        have hlt := (G.induce (S0 : Set V)).degree_lt_card_verts
          ⟨u0, Finset.mem_coe.mpr (Finset.mem_union_left _ hu0_C0)⟩
        omega
      have hlt_S0 : Fintype.card (S0 : Set V) < N := by
        have hc_eq : Fintype.card (S0 : Set V) = S0.card := by
          exact Fintype.card_coe S0
        have hlt_card : S0.card < Fintype.card V := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          refine ⟨w_other, Finset.mem_univ _, ?_⟩
          simp [S0, hw_not_C0, (Finset.mem_erase.mp hw_other_Ub).1]
        omega

      have hconn_S0 : (G.induce (S0 : Set V)).Connected := by
        obtain ⟨p_ub⟩ := hG_conn u0 b
        obtain ⟨q', hq'C0, w_ex, hw_exC0, hadj_qw, _, _, _⟩ :=
          first_exit C0 hu0_C0 hb_not_C0 p_ub
        have hw_eq_b : w_ex = b := by
          by_contra hneb
          exact compIn_no_edge_out hq'C0 (Finset.mem_erase.mpr ⟨hneb, Finset.mem_univ _⟩)
            hw_exC0 hadj_qw
        rw [hw_eq_b] at hadj_qw
        have hbS0 : b ∈ (S0 : Set V) := by simp [S0]
        apply connected_induce_of_base b hbS0
        intro a haS0
        have ha_cases : a ∈ C0 ∨ a = b := by
          have hm : a ∈ S0 := Finset.mem_coe.mp haS0
          simp only [S0, Finset.mem_union, Finset.mem_singleton] at hm
          exact hm
        rcases ha_cases with haC0 | rfl
        · have hC0_conn := connected_induce_compIn (G := G) hu0
          obtain ⟨p_qa⟩ := hC0_conn.preconnected ⟨q', hq'C0⟩ ⟨a, haC0⟩
          have hq'S0 : q' ∈ (S0 : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left _ hq'C0)
          have hadj_bq : (G.induce (S0 : Set V)).Adj ⟨b, hbS0⟩ ⟨q', hq'S0⟩ := hadj_qw.symm
          have hreach_qa : (G.induce (S0 : Set V)).Reachable ⟨q', hq'S0⟩ ⟨a, haS0⟩ :=
            (reachable_induce_iff hq'S0 haS0).mpr ⟨liftWalk p_qa, fun t ht ↦
              Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_coe.mp (support_liftWalk_subset p_qa t ht)))⟩
          exact hadj_bq.reachable.trans hreach_qa
        · exact Reachable.refl _
      have hdeg_S0 : ∀ v : {w : V // w ∈ (S0 : Set V)},
          v ≠ ⟨b, by simp [S0]⟩ → k ≤ (G.induce (S0 : Set V)).degree v := by
        intro v hvb
        have hvC0 : v.1 ∈ C0 := by
          have hm : v.1 ∈ S0 := v.2
          simp only [S0, Finset.mem_union, Finset.mem_singleton] at hm
          rcases hm with hm | h_eq
          · exact hm
          · exact (hvb (Subtype.ext h_eq)).elim
        have hv_eq : (⟨v.1, Finset.mem_coe.mpr (Finset.mem_union_left _ hvC0)⟩ :
            {w : V // w ∈ (S0 : Set V)}) = v := Subtype.ext rfl
        rw [← hv_eq, degree_induce_compIn_union hvC0]
        · exact hdeg v.1 (fun h ↦ hr_not_C0 (h ▸ hvC0))
        · intro w hw
          simp only [Ub, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
            and_true, true_and, not_not] at hw
          exact Finset.mem_singleton.mpr hw
      have hcyc_S0 := ih _ hlt_S0 (G.induce (S0 : Set V)) ⟨b, by simp [S0]⟩
        rfl (by omega) hconn_S0 hdeg_S0
      obtain ⟨W, inst, B, dec, root, f, hsize, htwo, hd, mark, fringe⟩ := hcyc_S0
      let g : G.induce (S0 : Set V) ↪g G := Embedding.induce _
      refine hno ⟨W,inst,B,dec,root,f.trans g,hsize,htwo,hd,?_,?_⟩
      · intro v he
        change (f v).val=r at he
        apply mark
        apply Subtype.ext
        exact (mem_union.mp (f v).property).elim
          (fun hv => (hr_not_C0 (he ▸ hv)).elim) mem_singleton.mp
      · intro v z e hout
        change G.Adj (f v).val z at e
        by_cases hz : z ∈ S0
        · apply fringe v ⟨z,hz⟩ e
          rintro ⟨a,ha⟩
          exact hout ⟨a,congrArg Subtype.val ha⟩
        · apply mark
          apply Subtype.ext
          apply mem_singleton.mp
          apply (mem_union.mp (f v).property).resolve_left
          intro hv
          have zb : z ≠ b := fun he => hz (mem_union_right _ (mem_singleton.mpr he))
          exact compIn_no_edge_out hv (mem_erase.mpr ⟨zb,mem_univ _⟩)
            (fun hzC => hz (mem_union_left _ hzC)) e
    exact hno ⟨V,inferInstance,G,inferInstance,r,RelEmbedding.refl _,hcard3,h2G,hdeg,
      fun _ h => h,fun _ w _ h => (h ⟨w,rfl⟩).elim⟩

theorem exists_end_block_except {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (r : V) (hn : 3 ≤ Fintype.card V)
    (hc : G.Connected) (hd : ∀ v ≠ r, k ≤ G.degree v) : HasEndBlock G k r :=
  findBlock hk _ G r rfl hn hc hd

theorem exists_block_except {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (r : V) (hn : 3 ≤ Fintype.card V)
    (hc : G.Connected) (hd : ∀ v ≠ r, k ≤ G.degree v) : HasBlock G k := by
  obtain ⟨W,i,B,d,b,f,hs,ht,hv,_⟩ := exists_end_block_except G hk r hn hc hd
  exact ⟨W,i,B,d,b,⟨f⟩,hs,ht,hv⟩

theorem exists_block {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hc : G.Connected) (hd : k ≤ G.minDegree) :
    HasBlock G k := by
  obtain ⟨r⟩ := hc.nonempty
  have hr := hd.trans (G.minDegree_le_degree r)
  have hcard := G.degree_lt_card_verts r
  exact exists_block_except G hk r (by omega) hc fun v _ => hd.trans (G.minDegree_le_degree v)

theorem divisible_of_block {k : ℕ} (hk : 2 ≤ k)
    (solve : ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      [DecidableRel B.Adj] (r : W), 3 ≤ Fintype.card W → IsTwoConn B →
      (∀ v ≠ r, k ≤ B.degree v) → ∃ m ∈ B.cycleLengths, k ∣ m)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : k ≤ G.minDegree) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  obtain ⟨W, inst, B, dec, r, ⟨f⟩, hs, ht, hv⟩ := exists_block G hk hc hd
  obtain ⟨m, ⟨v, w, hw, rfl⟩, hm⟩ := solve B r hs ht hv
  exact ⟨w.length, ⟨f v, w.map f.toHom, hw.map f.injective, by simp⟩, hm⟩

end DeanBlocks

namespace DeanRootCores
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem attach {K : Finset V} {x y u : V} {n m a d : ℕ}
    (tail : PathIn G {v | v=u ∨ v ∉ K} u y m) (step : d=1 ∨ d=2)
    (family : ∀ i<n, PathIn G (K : Set V) x u (a+d*i)) :
    Admissible (Through G x y Set.univ) n := by
  refine ⟨a+m,d,step,fun i hi => ?_⟩
  obtain ⟨p,hp,hl,_⟩ := join_paths (family i hi) tail
    (fun w hw h => h.resolve_right (fun hn => hn hw))
  exact ⟨p,hp,hl.trans (by omega),by simp⟩

end DeanRootCores

namespace DeanPolygons
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def vertexSet (f : ℕ → V) (n : ℕ) : Set V := {v | ∃ i < n, f i = v}

structure BoundaryOrder (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop where
  size : 2 ≤ n
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  step : ∀ i, i+1 < n → G.Adj (f i) (f (i+1))
  close : G.Adj (f (n-1)) (f 0)

theorem PathIn.enlarge {S T : Set V} {a b l} (p : PathIn G S a b l) (sub : S ⊆ T) :
    PathIn G T a b l := by
  obtain ⟨w,hw,hl,hs⟩ := p
  exact ⟨w,hw,hl,fun v hv => sub (hs v hv)⟩

theorem PathIn.rev {S : Set V} {a b l} (p : PathIn G S a b l) : PathIn G S b a l := by
  obtain ⟨w,hw,hl,hs⟩ := p
  exact ⟨w.reverse,hw.reverse,by simpa using hl,fun v hv => hs v (by simpa using hv)⟩

theorem interval_path {f : ℕ → V} {i t : ℕ}
    (inj : ∀ a, i ≤ a → a ≤ i+t → ∀ b, i ≤ b → b ≤ i+t → f a = f b → a = b)
    (step : ∀ a, i ≤ a → a < i+t → G.Adj (f a) (f (a+1))) :
    PathIn G (f '' Set.Icc i (i+t)) (f i) (f (i+t)) t := by
  induction t generalizing i with
  | zero =>
    exact ⟨.nil,Walk.IsPath.nil,rfl,by simp⟩
  | succ t ih =>
    have eq : i + (t+1) = (i+1)+t := by omega
    obtain ⟨w,hw,hl,hs⟩ := ih (i := i+1)
      (fun a ha hb b hc hd he => inj a (by omega) (by omega) b (by omega) (by omega) he)
      (fun a ha hb => step a (by omega) (by omega))
    rw [eq]
    refine ⟨w.cons (step i (by omega) (by omega)), hw.cons ?_, by simp [hl], ?_⟩
    · intro h
      obtain ⟨b,⟨hb,hb'⟩,he⟩ := hs _ h
      have := inj b (by omega) (by omega) i (by omega) (by omega) he
      omega
    · intro v hv
      simp only [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨i,⟨by omega,by omega⟩,rfl⟩
      obtain ⟨b,⟨hb,hb'⟩,he⟩ := hs _ hv
      exact ⟨b,⟨by omega,by omega⟩,he⟩

theorem cyclic_arc {n f} (b : BoundaryOrder G n f) {i t : ℕ} (ht : t < n) :
    PathIn G (vertexSet f n) (f (i % n)) (f ((i+t) % n)) t := by
  have hn := b.size
  let g := fun a => f (a % n)
  apply PathIn.enlarge (interval_path (G := G) (f := g) (i := i) (t := t) ?_ ?_)
  · rintro _ ⟨a,_,rfl⟩
    exact ⟨a % n,Nat.mod_lt _ (by omega),rfl⟩
  · intro a ha ha' c hc hc' h
    have he := b.inj _ (Nat.mod_lt a (by omega)) _ (Nat.mod_lt c (by omega)) h
    have ea := Nat.mod_add_div a n
    have ec := Nat.mod_add_div c n
    by_contra hne
    rcases lt_trichotomy (a/n) (c/n) with hlt | heq | hgt
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      omega
    · rw [heq] at ea
      omega
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at this
      omega
  · intro a _ _
    have hm := Nat.mod_lt a (by omega : 0 < n)
    change G.Adj (f (a % n)) (f ((a+1) % n))
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
    by_cases h : a % n+1 < n
    · rw [Nat.mod_eq_of_lt h]
      exact b.step _ h
    · rw [show a % n+1=n by omega, Nat.mod_self, show a % n=n-1 by omega]
      exact b.close

theorem BoundaryOrder.arcs {n f} (b : BoundaryOrder G n f) {i j : ℕ} (hij : i < j) (hj : j < n) :
    PathIn G (vertexSet f n) (f i) (f j) (j-i) ∧
    PathIn G (vertexSet f n) (f i) (f j) (n-(j-i)) := by
  constructor
  · simpa only [Nat.mod_eq_of_lt (by omega : i < n), show i+(j-i)=j by omega,
      Nat.mod_eq_of_lt hj] using cyclic_arc b (i := i) (t := j-i) (by omega)
  · simpa only [Nat.mod_eq_of_lt hj, show j+(n-(j-i))=i+n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i<n)] using (cyclic_arc b (i := j) (t := n-(j-i)) (by omega)).rev

inductive EarPolygon (G : SimpleGraph V) (d : ℕ) : ℕ → (ℕ → V) → Prop
  | edge {f} (boundary : BoundaryOrder G 2 f) : EarPolygon G d 2 f
  | rotate {n f g} (old : EarPolygon G d n f) (r : ℕ) (hr : r<n)
      (eq : ∀ i<n, g i = f ((i+r) % n)) : EarPolygon G d n g
  | grow {n f g} (old : EarPolygon G d n f) (boundary : BoundaryOrder G (n+d) g)
      (eq : ∀ i<n, f i = g i) : EarPolygon G d (n+d) g

def PairRange (n d gap l : ℕ) : Prop :=
  min gap (n-gap) ≤ l ∧ l ≤ max gap (n-gap) ∧ l % d = gap % d

def PairPaths (G : SimpleGraph V) (n d : ℕ) (f : ℕ → V) : Prop :=
  ∀ i j, i<j → j<n → ∀ l, PairRange n d (j-i) l → PathIn G (vertexSet f n) (f i) (f j) l

theorem extend_one {S : Set V} {a b c : V} {l}
    (p : PathIn G S a b l) (e : G.Adj b c) (fresh : c ∉ S) :
    PathIn G (insert c S) a c (l+1) := by
  obtain ⟨w,hw,hl,hs⟩ := p.rev
  apply PathIn.rev
  refine ⟨w.cons e.symm, hw.cons (fun h => fresh (hs _ h)), by simp [hl], ?_⟩
  intro v hv
  simp only [Walk.support_cons, List.mem_cons] at hv
  exact hv.elim Or.inl (fun h => Or.inr (hs _ h))

theorem inside_shift {n d g e a b l : ℕ} (hd : d=1 ∨ d=2)
    (ha : g+e=a) (hb : b ≤ (n-g)+e) (hb' : (n-g)+e ≤ b+d)
    (lo : min a b ≤ l) (hi : l ≤ max a b) (nb : l≠b)
    (mod : l % d=a % d) (same : a % d=b % d) : PairRange n d g (l-e) ∧ e ≤ l := by
  have step : b<l → b+d ≤ l := by rcases hd with rfl|rfl <;> omega
  have cases : (g+e ≤ l ∧ l ≤ (n-g)+e) ∨ ((n-g)+e ≤ l ∧ l ≤ g+e) := by
    by_cases h : a<b
    · rw [min_eq_left h.le] at lo
      rw [max_eq_right h.le] at hi
      exact Or.inl ⟨by omega,by omega⟩
    · rw [min_eq_right (by omega)] at lo
      rw [max_eq_left (by omega)] at hi
      exact Or.inr ⟨hb'.trans (step (by omega)),by omega⟩
  have enough : e ≤ l := by rcases cases with h|h <;> omega
  refine ⟨⟨?_,?_,?_⟩,enough⟩
  · rcases cases with h|h
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_right _ _).trans (by omega)
  · rcases cases with h|h
    · exact (show l-e ≤ n-g by omega).trans (le_max_right _ _)
    · exact (show l-e ≤ g by omega).trans (le_max_left _ _)
  · rcases hd with rfl|rfl <;> omega

theorem grow_pairs {n d f g} (hd : d=1 ∨ d=2) (hn : 2 ≤ n)
    (par : d=2 → n % 2=0)
    (old : PairPaths G n d f) (b : BoundaryOrder G (n+d) g)
    (eq : ∀ i<n, f i = g i) : PairPaths G (n+d) d g := by
  let S := vertexSet g n
  let T := vertexSet g (n+d)
  have pos : 0<d := by omega
  have incl : vertexSet f n ⊆ S := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,(eq i hi).symm⟩
  have enlarge : S ⊆ T := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,by omega,rfl⟩
  have prior (i j l : ℕ) (hij : i<j) (hj : j<n) (hl : PairRange n d (j-i) l) :
      PathIn G S (g i) (g j) l := by
    rw [← eq i (by omega), ← eq j hj]
    exact (old i j hij hj l hl).enlarge incl
  have mem (i : ℕ) (hi : i<n+d) : g i ∈ T := ⟨i,hi,rfl⟩
  have fresh (i : ℕ) (ha : n ≤ i) (hb : i<n+d) : g i ∉ S := by
    rintro ⟨j,hj,he⟩
    have := b.inj j (by omega) i hb he
    omega
  have leftEdge : G.Adj (g (n-1)) (g n) := by
    convert b.step (n-1) (by omega) using 2; omega
  have lastEdge : G.Adj (g 0) (g (n+d-1)) := b.close.symm
  have extendLast (i j l : ℕ) (hj : n ≤ j) (hj' : j<n+d)
      (p : PathIn G S (g i) (g (n-1)) l) :
      PathIn G T (g i) (g j) (l+(j-(n-1))) := by
    have q := extend_one p leftEdge (fresh n (by omega) (by omega))
    by_cases h : j=n
    · subst j
      simpa only [show n-(n-1)=1 by omega] using q.enlarge (Set.insert_subset (mem _ (by omega)) enlarge)
    have hj1 : j=n+1 := by omega
    subst j
    have ne : g (n+1) ≠ g n := fun e => by
      have := b.inj _ (by omega) _ (by omega) e
      omega
    have q' := extend_one q (b.step n (by omega)) (by
      simpa only [Set.mem_insert_iff,not_or] using And.intro ne (fresh (n+1) (by omega) (by omega)))
    convert q'.enlarge (Set.insert_subset (mem _ (by omega)) (Set.insert_subset (mem _ (by omega)) enlarge)) using 1
    omega
  have extendFirst (i j l : ℕ) (hj : n ≤ j) (hj' : j<n+d)
      (p : PathIn G S (g i) (g 0) l) :
      PathIn G T (g i) (g j) (l+(n+d-j)) := by
    have q := extend_one p lastEdge (fresh (n+d-1) (by omega) (by omega))
    by_cases h : j=n+d-1
    · rw [h,show n+d-(n+d-1)=1 by omega]
      exact q.enlarge (Set.insert_subset (mem _ (by omega)) enlarge)
    have hj1 : j+1=n+d-1 := by omega
    have e := (b.step j (by omega)).symm
    rw [hj1] at e
    have ne : g j ≠ g (n+d-1) := fun he => h (b.inj _ hj' _ (by omega) he)
    have q' := extend_one q e (by
      simpa only [Set.mem_insert_iff,not_or] using And.intro ne (fresh j hj hj'))
    convert q'.enlarge (Set.insert_subset (mem _ hj') (Set.insert_subset (mem _ (by omega)) enlarge)) using 1
    omega
  intro i j hij hj l hl
  obtain ⟨arc,other⟩ := b.arcs hij hj
  by_cases h₁ : l = j-i
  · exact h₁ ▸ arc
  by_cases h₂ : l = n+d-(j-i)
  · exact h₂ ▸ other
  by_cases jo : j<n
  · apply (prior i j l hij jo ?_).enlarge enlarge
    unfold PairRange at *
    rcases hd with rfl|rfl <;> omega
  by_cases io : i<n
  · have hcases :
        (i<n-1 ∧ PairRange n d (n-1-i) (l-(j-(n-1))) ∧ j-(n-1) ≤ l) ∨
        (0 < i ∧ PairRange n d i (l-(n+d-j)) ∧ n+d-j ≤ l) := by
      obtain ⟨low,high,mod⟩ := hl
      have gap : (j-i) % d=(n+d-(j-i)) % d := by
        rcases hd with rfl|rfl
        · omega
        · have := par rfl
          omega
      by_cases hi : i<n-1
      · left
        refine ⟨hi,inside_shift (a := j-i) (b := n+d-(j-i)) hd (by omega)
          (by rcases hd with rfl|rfl <;> omega) (by rcases hd with rfl|rfl <;> omega)
          low high h₂ mod gap⟩
      · right
        refine ⟨by omega,inside_shift (a := n+d-(j-i)) (b := j-i) hd (by omega)
          (by rcases hd with rfl|rfl <;> omega) (by rcases hd with rfl|rfl <;> omega)
          (by omega) (by omega) h₁ (mod.trans gap) gap.symm⟩
    rcases hcases with ⟨hi,hr,hb⟩ | ⟨hi,hr,hb⟩
    · simpa only [Nat.sub_add_cancel hb] using extendLast i j _ (by omega) hj
        (prior _ _ _ hi (by omega) hr)
    · convert extendFirst i j (l-(n+d-j)) (by omega) hj
        (prior 0 i _ hi io (by simpa using hr)).rev using 1; omega
  have htwo : d=2 := by omega
  subst d
  have he := par rfl
  have hiEq : i=n := by omega
  subst i
  obtain rfl : j=n+1 := by omega
  have hr : PairRange n 2 (n-1-0) (l-2) := by unfold PairRange at *; omega
  have q := extend_one (prior 0 (n-1) (l-2) (by omega) (by omega) hr) leftEdge
    (fresh n (by omega) (by omega))
  have e : G.Adj (g 0) (g (n+1)) := by simpa only [show n+2-1=n+1 by omega] using lastEdge
  have ne : g (n+1) ≠ g n := fun h => by
    have := b.inj _ (by omega) _ (by omega) h
    omega
  have q' := extend_one q.rev e (by
    simpa only [Set.mem_insert_iff,not_or] using And.intro ne (fresh (n+1) (by omega) (by omega)))
  convert q'.enlarge (Set.insert_subset (mem _ (by omega)) (Set.insert_subset (mem _ (by omega)) enlarge)) using 1
  unfold PairRange at hl
  omega

theorem rotate_pairs {n d f g} (hd : d=1 ∨ d=2) (par : d=2 → n % 2=0)
    (old : PairPaths G n d f) {r : ℕ} (hr : r<n) (eq : ∀ i<n, g i=f ((i+r) % n)) :
    PairPaths G n d g := by
  have shift (z : ℕ) (hz : z<n) :
      (z+r) % n = if z+r<n then z+r else z+r-n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have incl : vertexSet f n ⊆ vertexSet g n := by
    rintro _ ⟨a,ha,rfl⟩
    by_cases h : r ≤ a
    · refine ⟨a-r,by omega,?_⟩
      rw [eq _ (by omega),show a-r+r=a by omega, Nat.mod_eq_of_lt ha]
    · refine ⟨n-r+a,by omega,?_⟩
      rw [eq _ (by omega),show n-r+a+r=a+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  intro i j hij hj l hl
  have hi : i<n := by omega
  rw [eq i hi, eq j hj,shift i hi,shift j hj]
  split_ifs with h₁ h₂ h₃
  · exact (old _ _ (by omega) (by omega) l (by simpa only [show j+r-(i+r)=j-i by omega] using hl)).enlarge incl
  · apply PathIn.rev
    apply (old _ _ (by omega) (by omega) l ?_).enlarge incl
    unfold PairRange at *
    rcases hd with rfl|rfl <;> omega
  · omega
  · exact (old _ _ (by omega) (by omega) l (by simpa only [show j+r-n-(i+r-n)=j-i by omega] using hl)).enlarge incl

theorem EarPolygon.pair_paths {n d f} (p : EarPolygon G d n f) (hd : d=1 ∨ d=2)
    {i j l : ℕ} (hij : i<j) (hj : j<n) (hl : PairRange n d (j-i) l) :
    PathIn G (vertexSet f n) (f i) (f j) l := by
  suffices 2 ≤ n ∧ (d=2 → n % 2=0) ∧ PairPaths G n d f from this.2.2 i j hij hj l hl
  clear hl hj hij i j l
  induction p with
  | edge b =>
    refine ⟨by omega,fun _ => rfl,?_⟩
    intro i j hij hj l hl
    obtain ⟨arc,_⟩ := b.arcs hij hj
    unfold PairRange at hl
    rwa [show l=j-i by omega]
  | rotate p r hr eq ih => exact ⟨ih.1,ih.2.1,rotate_pairs hd ih.2.1 ih.2.2 hr eq⟩
  | grow p b eq ih =>
    exact ⟨b.size,fun h => by have := ih.2.1 h; omega,grow_pairs hd ih.1 ih.2.1 ih.2.2 b eq⟩

end DeanPolygons

namespace DeanPolygons
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem boundary_of_cycle {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    BoundaryOrder G p.length p.getVert := by
  have hn := hp.three_le_length
  refine ⟨by omega,fun i hi j hj eq => hp.getVert_injOn' (by change i ≤ _; omega)
    (by change j ≤ _; omega) eq,fun i hi => p.adj_getVert_succ (by omega),?_⟩
  simpa only [show p.length-1+1=p.length by omega,Walk.getVert_length,Walk.getVert_zero]
    using p.adj_getVert_succ (i := p.length-1) (by omega)

lemma edge_order {n f} (b : BoundaryOrder G n f) : BoundaryOrder G 2 f := by
  have hn := b.size
  have adj : G.Adj (f 0) (f 1) := b.step 0 (by omega)
  refine ⟨by omega,fun i hi j hj eq => b.inj i (by omega) j (by omega) eq,?_,adj.symm⟩
  intro i hi
  obtain rfl : i=0 := by omega
  exact adj

theorem ear_of_cycle {d : ℕ} (hc : 2+d ∈ G.cycleLengths) :
    ∃ f, EarPolygon G d (2+d) f := by
  obtain ⟨x,p,hp,hl⟩ := hc
  have b := boundary_of_cycle hp
  rw [hl] at b
  exact ⟨p.getVert,.grow (.edge (edge_order b)) b (fun _ _ => rfl)⟩

theorem BoundaryOrder.rotate {n f g} (b : BoundaryOrder G n f) {r} (hr : r<n)
    (eq : ∀ i<n, g i=f ((i+r) % n)) : BoundaryOrder G n g := by
  have hn := b.size
  have shift (z : ℕ) (hz : z<n) :
      (z+r) % n = if z+r<n then z+r else z+r-n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨hn,?_,?_,?_⟩
  · intro i hi j hj h
    rw [eq _ hi,eq _ hj] at h
    have he := b.inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h
    rw [shift i hi,shift j hj] at he
    split_ifs at he <;> omega
  · intro i hi
    rw [eq i (by omega),eq _ hi,shift i (by omega),shift _ hi]
    split_ifs with h h' h''
    · rw [show i+1+r=(i+r)+1 by omega]
      exact b.step _ (by omega)
    · rw [show i+r=n-1 by omega,show i+1+r-n=0 by omega]
      exact b.close
    · omega
    · convert b.step (i+r-n) (by omega) using 2; omega
  · rw [eq _ (by omega), eq 0 (by omega),Nat.zero_add,Nat.mod_eq_of_lt hr,shift _ (by omega)]
    split_ifs with h
    · obtain rfl : r=0 := by omega
      simpa using b.close
    · convert b.step (n-1+r-n) (by omega) using 2; omega

theorem EarPolygon.boundary {n d f} (p : EarPolygon G d n f) : BoundaryOrder G n f := by
  induction p with
  | edge b => exact b
  | rotate _ _ hr eq ih => exact ih.rotate hr eq
  | grow _ b _ _ => exact b

theorem EarPolygon.order_le [Fintype V] {n d f} (p : EarPolygon G d n f) :
    n ≤ Fintype.card V := by
  have := Fintype.card_le_of_injective (fun i : Fin n => f i.val) (fun i j eq =>
    Fin.ext (p.boundary.inj _ i.isLt _ j.isLt eq))
  simpa using this

theorem exists_optimal_ear [Fintype V] {d : ℕ} (hc : 2+d ∈ G.cycleLengths)
    (score : ℕ → (ℕ → V) → ℕ) (limit : ℕ) (bound : ∀ n f, EarPolygon G d n f → score n f ≤ limit) :
    ∃ n f, EarPolygon G d n f ∧ 2+d ≤ n ∧
      (∀ m g, EarPolygon G d m g → m ≤ n) ∧ (∀ g, EarPolygon G d n g → score n g ≤ score n f) := by
  classical
  let P := fun m => ∃ g, EarPolygon G d m g
  obtain ⟨seed,hseed⟩ := ear_of_cycle hc
  let n := Nat.findGreatest P (Fintype.card V)
  have hn : P n := Nat.findGreatest_spec hseed.order_le ⟨seed,hseed⟩
  obtain ⟨g,hg⟩ := hn
  let Q := fun s => ∃ f, EarPolygon G d n f ∧ score n f=s
  have hQ : Q (Nat.findGreatest Q limit) :=
    Nat.findGreatest_spec (bound n g hg) ⟨g,hg,rfl⟩
  obtain ⟨f,hf,eq⟩ := hQ
  exact ⟨n,f,hf,Nat.le_findGreatest hseed.order_le ⟨seed,hseed⟩,
    fun _ g h => Nat.le_findGreatest h.order_le ⟨g,h⟩,
    fun g h => eq ▸ Nat.le_findGreatest (P := Q) (bound n g h) ⟨g,h,rfl⟩⟩

theorem EarPolygon.contains_cycle {n d f} (p : EarPolygon G d n f) (hd : d=1 ∨ d=2)
    {m : ℕ} (hm : 3 ≤ m) (hn : m ≤ n) (step : (m-1) % d=1 % d) : m ∈ G.cycleLengths := by
  have hsize := p.boundary.size
  have hr : PairRange n d (1-0) (m-1) := by unfold PairRange; simp only [Nat.sub_zero]; omega
  obtain ⟨w,hw,hl,_⟩ := p.pair_paths hd (i := 0) (j := 1) (by omega) (by omega) hr
  let c := w.cons (p.boundary.step 0 (by omega)).symm
  exact ⟨_,c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [c] using hw,by simp [c,hl]; omega⟩,by simp [c,hl]; omega⟩

theorem trigonal_core_of_no_divisible [Fintype V] {k : ℕ} (hk : 3 ≤ k)
    (htri : 3 ∈ G.cycleLengths) (hno : ¬ ∃ m ∈ G.cycleLengths, k ∣ m) :
    ∃ n f, EarPolygon G 1 n f ∧ 3 ≤ n ∧ n < k ∧
      ∀ m g, EarPolygon G 1 m g → m ≤ n := by
  obtain ⟨n,f,p,hn,hm,_⟩ := exists_optimal_ear (d := 1) htri (fun _ _ => 0) 0 (by simp)
  refine ⟨n,f,p,hn,?_,hm⟩
  by_contra! h
  exact hno ⟨k,p.contains_cycle (Or.inl rfl) hk h (by omega),dvd_refl k⟩

end DeanPolygons

namespace DeanShortest
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

theorem complementary_arcs {o x y : V} (c : G.Walk o o) (hc : c.IsCycle)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hne : x ≠ y) :
    ∃ p q : G.Walk x y, p.IsPath ∧ q.IsPath ∧ p.length + q.length = c.length ∧
      p.support ⊆ c.support ∧ q.support ⊆ c.support := by
  classical
  let w := c.rotate x hx
  have hw : w.IsCycle := hc.rotate hx
  have hy' : y ∈ w.support := (c.mem_support_rotate_iff x hx).mpr hy
  let a := w.takeUntil y hy'
  let b := w.dropUntil y hy'
  have eq : a.append b = w := w.take_spec hy'
  have hlen : a.length + b.length = c.length := by
    rw [← Walk.length_append, eq, Walk.length_rotate]
  have ha : a.IsPath := hw.isPath_takeUntil hy'
  have hb : b.IsPath := (eq.symm ▸ hw).isPath_of_append_right (Walk.not_nil_of_ne hne)
  have sub : w.support ⊆ c.support := fun _ h => (c.mem_support_rotate_iff x hx).mp h
  refine ⟨a,b.reverse,ha,hb.reverse,by simpa using hlen,?_,?_⟩
  · exact fun _ h => sub ((w.support_takeUntil_prefix_support hy').sublist.subset h)
  · intro v hv
    have hvb : v ∈ b.support := by simpa using hv
    exact sub ((w.support_dropUntil_suffix_support hy').sublist.subset hvb)

theorem short_arc {o x y : V} (c : G.Walk o o) (hc : c.IsCycle)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hne : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ 2*p.length ≤ c.length ∧ p.support ⊆ c.support := by
  obtain ⟨p,q,hp,hq,hs,sp,sq⟩ := complementary_arcs c hc hx hy hne
  by_cases h : p.length ≤ q.length
  · exact ⟨p,hp,by omega,sp⟩
  · exact ⟨q,hq,by omega,sq⟩

theorem positive_length {a b : V} (w : G.Walk a b) (hne : a ≠ b) : 0 < w.length := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons => simp

theorem close_via_outside {x y z : V} {p : G.Walk x y} (hp : p.IsPath)
    (hne : x ≠ y) (hz : z ∉ p.support) (h1 : G.Adj z x) (h2 : G.Adj z y) :
    p.length+2 ∈ G.cycleLengths := by
  let q := p.reverse.cons h2
  have hq : q.IsPath := hp.reverse.cons (by simpa using hz)
  let small := q.cons h1.symm
  have hpos := positive_length p hne
  have hsmall : small.IsCycle := isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [small] using hq, by simp [small,q]; omega⟩
  exact ⟨_,small,hsmall,by simp [small,q]⟩

theorem unique_neighbor {o z x y : V} (c : G.Walk o o) (hc : c.IsCycle)
    (hmin : ∀ m ∈ G.cycleLengths, c.length ≤ m) (hfive : 5 ≤ c.length)
    (hz : z ∉ c.support) (hx : x ∈ c.support) (hy : y ∈ c.support)
    (h1 : G.Adj z x) (h2 : G.Adj z y) : x = y := by
  by_contra hne
  obtain ⟨p,hp,hlen,hs⟩ := short_arc c hc hx hy hne
  have hle := hmin _ (close_via_outside hp hne (fun h => hz (hs h)) h1 h2)
  omega

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks Finset

theorem mem_indexed_cycle {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u u)
    (hp : p.IsCycle) : v ∈ p.support ↔ ∃ i < p.length, p.getVert i=v := by
  constructor
  · intro h
    obtain ⟨i,hi,hle⟩ := Walk.mem_support_iff_exists_getVert.mp h
    by_cases hn : i=p.length
    · exact ⟨0,by have := hp.three_le_length; omega,by simpa [hn] using hi⟩
    · exact ⟨i,by omega,hi⟩
  · rintro ⟨i,hi,rfl⟩
    exact p.getVert_mem_support i

theorem neighbor_index_gap {V : Type*} {G : SimpleGraph V} {u z : V} (p : G.Walk u u)
    (hp : p.IsCycle) (ho : Odd p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m) (hz : z ∉ p.support)
    {i j : ℕ} (hij : i<j) (hj : j<p.length) (ha : G.Adj z (p.getVert i))
    (hb : G.Adj z (p.getVert j)) : j-i=2 ∨ j-i=p.length-2 := by
  have b := boundary_of_cycle hp
  have ne : p.getVert i ≠ p.getVert j := fun he => by
    have := b.inj i (by omega) j hj he
    omega
  have out : z ∉ vertexSet p.getVert p.length := fun h => hz ((mem_indexed_cycle p hp).mpr h)
  obtain ⟨⟨w,hw,hl,hs⟩,⟨w',hw',hl',hs'⟩⟩ := b.arcs hij hj
  have h := close_via_outside hw ne (fun h => out (hs _ h)) ha hb
  have h' := close_via_outside hw' ne (fun h => out (hs' _ h)) ha hb
  have par := Nat.odd_iff.mp ho
  by_cases oddgap : (j-i) % 2=1
  · have := small _ h (Nat.odd_iff.mpr (by omega))
    omega
  · have := small _ h' (Nat.odd_iff.mpr (by omega))
    omega

theorem odd_cycle_neighbor_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u z : V} (p : G.Walk u u) (hp : p.IsCycle)
    (ho : Odd p.length) (hf : 5 ≤ p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m) (hz : z ∉ p.support) :
    ((G.neighborFinset z) ∩ p.support.toFinset).card ≤ 2 := by
  classical
  let N := G.neighborFinset z ∩ p.support.toFinset
  have idx (x : V) (hx : x ∈ N) : ∃ i < p.length, p.getVert i=x :=
    (mem_indexed_cycle p hp).mp (List.mem_toFinset.mp (mem_inter.mp hx).2)
  have edge (x : V) (hx : x ∈ N) : G.Adj z x := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  change N.card ≤ 2
  by_contra! many
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<N.card)
  have cx := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(N.erase x).card)
  have cy := card_erase_of_mem hy
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0<((N.erase x).erase y).card)
  obtain ⟨hyx,hNy⟩ := mem_erase.mp hy
  obtain ⟨hvy,hv₁⟩ := mem_erase.mp hv
  obtain ⟨hvx,hNv⟩ := mem_erase.mp hv₁
  obtain ⟨i,hi,rfl⟩ := idx x hx
  obtain ⟨j,hj,rfl⟩ := idx y hNy
  obtain ⟨l,hl,rfl⟩ := idx v hNv
  have gap (a b : ℕ) (ha : a<p.length) (hb : b<p.length) (hne : a≠b)
      (h₁ : G.Adj z (p.getVert a)) (h₂ : G.Adj z (p.getVert b)) :
      b-a=2 ∨ b-a=p.length-2 ∨ a-b=2 ∨ a-b=p.length-2 := by
    rcases lt_or_gt_of_ne hne with hab|hab
    · exact (neighbor_index_gap p hp ho small hz hab hb h₁ h₂).imp_right Or.inl
    · exact Or.inr (Or.inr (neighbor_index_gap p hp ho small hz hab ha h₂ h₁))
  have g₁ := gap j i hj hi (fun h => hyx (congrArg _ h)) (edge _ hNy) (edge _ hx)
  have g₂ := gap l i hl hi (fun h => hvx (congrArg _ h)) (edge _ hNv) (edge _ hx)
  have g₃ := gap l j hl hj (fun h => hvy (congrArg _ h)) (edge _ hNv) (edge _ hNy)
  have := Nat.odd_iff.mp ho
  omega

end DeanShortest

namespace DeanSeparations
open SimpleGraph DeanBlocks DeanProgressions DeanPolygons

theorem paths_from_end_block {V W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {B : SimpleGraph W} [DecidableRel B.Adj] {k : ℕ}
    (paths : RootedPathTheorem k) (hc : G.Connected) (f : B ↪g G) (b : W)
    (hs : 4 ≤ Fintype.card W) (ht : IsTwoConn B) (hd : ∀ v ≠ b, k ≤ B.degree v)
    (boundary : ∀ v w, G.Adj (f v) w → w ∉ Set.range f → v=b)
    (u : W) (hub : u ≠ b) (v : V) (hne : f u ≠ v) :
    Admissible (Through G (f u) v Set.univ) (k-1) := by
  classical
  let S := Set.range f
  have family (t : W) (hut : u ≠ t) :
      ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<k-1, PathIn G S (f u) (f t) (a+d*i) := by
    have aug : B ≤ addEdge B u t := le_addEdge _ _ _
    obtain ⟨a,d,step,run⟩ := paths B u t hut hs (ht.1.mono aug)
      (fun r => (ht.2 r).mono (fun _ _ h => Or.inl h)) (by
        intro v w _ _ _ _ h
        by_cases eq : v=b
        · exact Or.inr (hd w (fun he => h (eq.trans he.symm)))
        · exact Or.inl (hd v eq))
    refine ⟨a,d,step,fun i hi => ?_⟩
    obtain ⟨w,hw,hl,_⟩ := run i hi
    refine ⟨w.map f.toHom,hw.map f.injective,by simpa using hl,?_⟩
    intro z hz
    rw [Walk.support_map,List.mem_map] at hz
    obtain ⟨w,_,rfl⟩ := hz
    exact ⟨w,rfl⟩
  by_cases hv : v ∈ S
  · obtain ⟨t,rfl⟩ := hv
    obtain ⟨a,d,step,h⟩ := family t (fun e => hne (congrArg f e))
    refine ⟨a,d,step,fun i hi => ?_⟩
    obtain ⟨p,hp,hl,_⟩ := h i hi
    exact ⟨p,hp,hl,by simp⟩
  let T := {w : V | w=f b ∨ w ∉ S}
  let C : T := ⟨f b,Or.inl rfl⟩
  let Y : T := ⟨v,Or.inr hv⟩
  let incl := Function.Embedding.subtype (· ∈ T)
  have htconn : (G.induce T).Connected := by
    apply connected_of_accessible_projection incl C (fun a b => hc (incl a) (incl b))
      (fun _ _ h => h)
    intro a w h hw
    have hout : w ∉ T := fun hin => hw ⟨⟨w,hin⟩,rfl⟩
    have win : w ∈ S := by by_contra miss; exact hout (Or.inr miss)
    obtain ⟨z,rfl⟩ := win
    left
    apply Subtype.ext
    exact a.property.resolve_right (fun ha => hout (Or.inl (congrArg f (boundary z a.val h.symm ha))))
  obtain ⟨q⟩ := htconn C Y
  let p := q.toPath
  let e : G.induce T ↪g G := Embedding.induce T
  have tail : PathIn G T (e C) (e Y) p.val.length := by
    refine ⟨p.val.map e.toHom,p.property.map e.injective,by simp,?_⟩
    intro w hw
    rw [Walk.support_map,List.mem_map] at hw
    obtain ⟨t,_,rfl⟩ := hw
    exact t.property
  obtain ⟨a,d,step,run⟩ := family b hub
  refine ⟨a+p.val.length,d,step,fun i hi => ?_⟩
  obtain ⟨w,hw,hl,_⟩ := join_paths (run i hi) tail (fun _ hin ht => ht.resolve_right (fun h => h hin))
  exact ⟨w,hw,hl.trans (by omega),by simp⟩

end DeanSeparations
