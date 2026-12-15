import Conjectures.Erdos.P556.GraphBridge
import Conjectures.Erdos.P556.OddCoreBridge
import Conjectures.Erdos.P556.OddFamilies
import Conjectures.Erdos.P556.OddParitySeed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- EightSeed
section
namespace Erdos556.Eight
open SimpleGraph Finset Six
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem peel {S : Finset V} {x : V} (hx : x ∈ S) {k : ℕ}
    (low : 2*d G S x ≤ k) (ih : (∑ y ∈ S.erase x, d G (S.erase x) y) ≤ k*#(S.erase x)) :
    (∑ y ∈ S, d G S y) ≤ k*#S := by
  have h := degrees_cut G S {x} (singleton_subset_iff.mpr hx)
  have e : d G {x} x = 0 := by simp [d,N]
  simp only [sdiff_singleton_eq_erase,sum_singleton,e] at h
  have m : d G (S.erase x) x ≤ d G S x :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [← card_erase_add_one hx,Nat.mul_add,Nat.mul_one]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sparse_four (S : Finset V)
    (free : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, [a,b,c,e].Nodup →
      G.Adj a b → G.Adj b c → G.Adj c e → False) :
    (∑ x ∈ S, d G S x) ≤ 2*#S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ x ∈ S, d G S x ≤ 1
    · obtain ⟨x,hx,lo⟩ := h
      apply peel hx (by omega)
      apply ih _ (erase_ssubset hx)
      exact fun a ha b hb c hc e he => free a (mem_of_mem_erase ha)
        b (mem_of_mem_erase hb) c (mem_of_mem_erase hc) e (mem_of_mem_erase he)
    apply le_trans _ (show (∑ _ ∈ S, 2 : ℕ) ≤ 2*#S by simp [Nat.mul_comm])
    apply sum_le_sum
    intro x hx
    by_contra! big
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G S x) from lt_trans (by decide) big)
    obtain ⟨bs,xb⟩ := mem_filter.mp hb
    have lb : 1 < #(N G S b) := Nat.lt_of_not_ge (fun e => h ⟨b,bs,e⟩)
    obtain ⟨a,ha,ax⟩ := exists_mem_notMem_of_card_lt_card
      (show #({x} : Finset V) < #(N G S b) by simpa)
    obtain ⟨as',ba⟩ := mem_filter.mp ha
    obtain ⟨c,hc,cn⟩ := exists_mem_notMem_of_card_lt_card
      (show #({a,b} : Finset V) < #(N G S x) from
        lt_of_le_of_lt (by simpa using card_insert_le a ({b} : Finset V)) big)
    obtain ⟨cs,xc⟩ := mem_filter.mp hc
    have := xb.ne
    have := ba.ne
    have := xc.ne
    exact free a as' b bs x hx c cs (by simp at ax cn ⊢; grind) ba.symm xb.symm xc

def marked (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ 3 ≤ #(common G B a b)
  symm := ⟨fun a b h => ⟨Ne.symm h.1, by
    rw [show common G B b a = common G B a b by ext z; simp [common,and_comm]]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (B : Finset V) : DecidableRel (marked G B).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ 3 ≤ #(common G B a b)))

def light (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (a b : V) :=
  a ≠ b ∧ #(common G B a b) ≤ 2

instance (B : Finset V) : DecidableRel (light G B) := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ #(common G B a b) ≤ 2))

def lightCount (G : SimpleGraph V) [DecidableRel G.Adj] (B S : Finset V) :=
  ∑ a ∈ S, #(S.filter (light G B a))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem splitPairs (B S : Finset V) :
    Finset.card S * #S = #S + (∑ a ∈ S, d (marked G B) S a) + lightCount G B S := by
  unfold lightCount
  have h : ∀ a ∈ S, #S = 1 + d (marked G B) S a + #(S.filter (light G B a)) := by
    intro a ha
    have part : (S.erase a) =
        N (marked G B) S a ∪ S.filter (light G B a) := by
      ext b
      simp only [N,mem_erase,mem_union,mem_filter,light,marked]
      grind
    have dj : Disjoint (N (marked G B) S a) (S.filter (light G B a)) := by
      rw [Finset.disjoint_left]
      intro b hb he
      have h1 := (mem_filter.mp hb).2.2
      have h2 := (mem_filter.mp he).2.2
      omega
    have t := card_erase_add_one ha
    rw [part,card_union_of_disjoint dj] at t
    unfold d
    omega
  have e := sum_congr (s₁:=S) (s₂:=S) rfl h
  simpa only [sum_const_nat,sum_add_distrib,Nat.mul_one] using e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lightTotal (A B : Finset V) :
    (∑ y ∈ B, lightCount G B (N G A y)) ≤ #A * (#A-1) * 2 := by
  have reorder : (∑ y ∈ B, lightCount G B (N G A y)) =
      ∑ a ∈ A, ∑ b ∈ A.filter (light G B a), #(common G B a b) := by
    simp only [lightCount, N, common, card_filter, sum_filter]
    simp only [ite_sum_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro y _
    have ay := G.adj_comm (v:=a) (u:=y)
    have by' := G.adj_comm (v:=b) (u:=y)
    split_ifs <;> grind
  rw [reorder]
  have aux (a : V) (ha : a ∈ A) :
      (∑ b ∈ A.filter (light G B a), #(common G B a b)) ≤ (#A-1)*2 := by
    have sub : A.filter (light G B a) ⊆ A.erase a := fun b hb =>
      mem_erase.mpr ⟨Ne.symm (mem_filter.mp hb).2.1, (mem_filter.mp hb).1⟩
    have le := card_le_card sub
    rw [card_erase_of_mem ha] at le
    exact le_trans (sum_le_sum (fun _ hb => (mem_filter.mp hb).2.2))
      (by simpa using Nat.mul_le_mul_right 2 le)
  exact le_trans (sum_le_sum aux) (by simp [Nat.mul_assoc])

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem squareMean (S : Finset V) (f : V → ℕ) :
    (∑ x ∈ S, f x)*(∑ x ∈ S, f x) ≤ #S*(∑ x ∈ S, f x*f x) := by
  have sq (a b : ℕ) : 2*(a*b) ≤ a*a + b*b := by
    have h := mul_self_nonneg ((a : ℤ) - b)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (b : ℤ) a] at h
    simp only [← Int.natCast_mul] at h
    omega
  have h : (∑ x ∈ S, ∑ y ∈ S, 2*(f x*f y)) ≤
      ∑ x ∈ S, ∑ y ∈ S, (f x*f x + f y*f y) :=
    sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => sq _ _))
  simp only [sum_add_distrib, sum_const_nat] at h
  simp only [← mul_sum] at h
  rw [← sum_mul] at h
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem marked_multiplicity {v : V} {A B : Finset V}
    (free : ¬ cycleGraph 8 ⊑ G) (star : ∀ a ∈ A, G.Adj v a)
    (sep : Disjoint A B) (out : v ∉ B) :
    (∑ y ∈ B, d G A y) * (∑ y ∈ B, d G A y) ≤
      Finset.card B * (3*(∑ y ∈ B, d G A y) + #A * (#A-1) * 2) := by
  have each (y : V) (_ : y ∈ B) : d G A y*d G A y ≤
      3*d G A y + lightCount G B (N G A y) := by
    let S := N G A y
    have sub : S ⊆ A := filter_subset _ _
    have h : (∑ x ∈ S, d (marked G B) S x) ≤ 2*#S := by
      apply sparse_four
      intro a ha b hb c hc e he nd ab bc ce
      exact marked_no_path free star sep out (sub ha) (sub hb) (sub hc) (sub he)
        nd ab.2 bc.2 ce.2
    change #S * #S ≤ 3*#S + lightCount G B S
    have := splitPairs (G:=G) B S
    omega
  apply le_trans (squareMean B (d G A))
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum each)
  rw [sum_add_distrib,← mul_sum]
  exact Nat.add_le_add_left (lightTotal A B) _

private def join (G : SimpleGraph V) (p q : List V) : Prop :=
  ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, G.Adj x y

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hxy => hxy.symm)

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem close {l : List V} {a b u w : V} {p q : List V}
    (h : l.IsChain G.Adj) (ha : l.head? = some a) (hb : l.getLast? = some b)
    (cut : l = p ++ u :: w :: q) (aw : G.Adj a w) (bu : G.Adj b u) :
    ∃ r : List V, r.Perm l ∧ r.IsChain G.Adj ∧ join G r r := by
  subst l
  obtain ⟨hp,_,hq⟩ := List.isChain_append_cons_cons.mp h
  have lhd : (p ++ [u]).head? = some a := by
    cases p <;> simpa using ha
  have rlast : (w :: q).getLast? = some b := by
    simpa [List.getLast?_append] using hb
  refine ⟨(p ++ [u]) ++ (w :: q).reverse, ?_, ?_, ?_⟩
  · simpa using (List.Perm.refl (p ++ [u])).append (List.reverse_perm (w :: q))
  · apply List.isChain_append.mpr
    refine ⟨hp,rev hq,?_⟩
    rw [List.head?_reverse,rlast,List.getLast?_append]
    simpa using bu.symm
  · unfold join
    rw [List.getLast?_append,List.getLast?_reverse,List.head?_append,lhd]
    simpa using aw.symm

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rotate_high {l : List V} {x : V} (hx : x ∈ l)
    (h : l.IsChain G.Adj) (j : join G l l) :
    ∃ r : List V, r.Perm l ∧ r.IsChain G.Adj ∧ r.head? = some x := by
  obtain ⟨p,q,eq⟩ := List.mem_iff_append.mp hx
  subst l
  refine ⟨(x :: q) ++ p,List.perm_append_comm,?_,by simp⟩
  obtain ⟨hp,hq,_⟩ := List.isChain_append.mp h
  refine List.isChain_append.mpr ⟨hq,hp,?_⟩
  cases p with
  | nil => simp
  | cons a p =>
    unfold join at j
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at j
    simpa using j

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem noCross {a b : V} {l : List V}
    (hl : l.IsChain (fun u w => ¬ (G.Adj a w ∧ G.Adj b u))) {f t : V}
    (hf : l.head? = some f) (ht : l.getLast? = some t) :
    (l.map (fun x => if G.Adj a x then 1 else 0 : V → ℕ)).sum +
      (l.map (fun x => if G.Adj b x then 1 else 0 : V → ℕ)).sum + 1 ≤
      l.length + (if G.Adj a f then 1 else 0) + (if G.Adj b t then 1 else 0) := by
  induction l generalizing f with
  | nil => simp at hf
  | cons x xs ih =>
    simp at hf; subst f
    cases xs with
    | nil => simp at ht; subst t; simp [Nat.add_comm,Nat.add_assoc]
    | cons y ys =>
      obtain ⟨pair,rest⟩ := List.isChain_cons_cons.mp hl
      have aux := ih rest (f:=y) rfl (by simpa using ht)
      simp only [List.map_cons,List.sum_cons,List.length_cons] at aux ⊢
      by_cases ay : G.Adj a y
      · have bx : ¬ G.Adj b x := fun e => pair ⟨ay,e⟩
        simp only [if_pos ay,if_neg bx] at aux ⊢
        omega
      · simp only [if_neg ay] at aux ⊢
        split_ifs at * <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem grow {S : Finset V} {x : V} {l : List V} {k : ℕ}
    (md : ∀ a ∈ S, k ≤ d G S a) (big : l.length ≤ 2*k) (large : l.length ≤ d G S x)
    (hx : x ∈ l) (sub : ∀ t ∈ l, t ∈ S) (nd : l.Nodup) (ch : l.IsChain G.Adj) :
    ∃ r : List V, r.length = l.length + 1 ∧ x ∈ r ∧ (∀ t ∈ r, t ∈ S) ∧ r.Nodup ∧
      r.IsChain G.Adj := by
  by_contra missing
  have contain {r : List V} {a : V} (perm : r.Perm l) (chain : r.IsChain G.Adj)
      (start : r.head? = some a) : N G S a ⊆ l.toFinset := by
    intro y hy
    obtain ⟨ys,ay⟩ := mem_filter.mp hy
    by_contra absent
    have yn : y ∉ r := fun yr => absent (List.mem_toFinset.mpr (perm.mem_iff.mp yr))
    apply missing
    refine ⟨y :: r,by simp [perm.length_eq], List.mem_cons_of_mem _ (perm.mem_iff.mpr hx),
      ?_,List.nodup_cons.mpr ⟨yn,perm.nodup_iff.mpr nd⟩,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ys
      · exact sub _ (perm.mem_iff.mp h)
    · change ([y] ++ r).IsChain G.Adj
      rw [List.isChain_append,start]
      simpa [chain] using ay.symm
  have close_bad : ∀ r : List V, r.Perm l → r.IsChain G.Adj → join G r r → False := by
    intro r rp rc rj
    obtain ⟨u,up,uc,uh⟩ := rotate_high (rp.mem_iff.mpr hx) rc rj
    have t := contain (up.trans rp) uc uh
    have u' : N G S x ⊆ l.toFinset.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨Ne.symm (mem_filter.mp hy).2.ne,t hy⟩
    have h := card_le_card u'
    have e := card_erase_add_one (List.mem_toFinset.mpr hx)
    rw [List.toFinset_card_of_nodup nd] at e
    unfold d at large
    omega
  have ne : l ≠ [] := List.ne_nil_of_mem hx
  let a := l.head ne
  let b := l.getLast ne
  have ha : l.head? = some a := List.head?_eq_some_head ne
  have hb : l.getLast? = some b := List.getLast?_eq_some_getLast ne
  have m (z : V) (hz : z ∈ l) (adj : N G S z ⊆ l.toFinset) :
      k ≤ (l.map (fun t => if G.Adj z t then 1 else 0 : V → ℕ)).sum := by
    rw [← List.sum_toFinset _ nd,← card_filter]
    have ss : N G S z ⊆ l.toFinset.filter (G.Adj z) := fun y hy =>
      mem_filter.mpr ⟨adj hy,(mem_filter.mp hy).2⟩
    exact (md _ (sub z hz)).trans (card_le_card ss)
  have ma := m a (List.head_mem ne) (contain (List.Perm.refl l) ch ha)
  have mb := m b (List.getLast_mem ne)
    (contain (List.reverse_perm l) (rev ch) (by rw [List.head?_reverse,hb]))
  have ux : l.IsChain (fun u w => ¬ (G.Adj a w ∧ G.Adj b u)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    rintro u w p q cut ⟨aw,bu⟩
    obtain ⟨r,pr,chain,j⟩ := close ch ha hb cut aw bu
    exact close_bad r pr chain j
  have z := noCross ux ha hb
  simp at z
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem long_path {S : Finset V} {x : V} {k : ℕ} (hx : x ∈ S)
    (md : ∀ a ∈ S, k ≤ d G S a) (high : 2*k ≤ d G S x) (n : ℕ) (hn : n ≤ 2*k) :
    ∃ l : List V, l.length = n+1 ∧ x ∈ l ∧ (∀ t ∈ l, t ∈ S) ∧ l.Nodup ∧
      l.IsChain G.Adj := by
  induction n with
  | zero => exact ⟨[x],by simp [hx]⟩
  | succ n ih =>
    obtain ⟨l,hl,xl,sub,nd,ch⟩ := ih (by omega)
    obtain ⟨r,hr,rest⟩ := grow md (by omega : l.length ≤ 2*k) (by omega) xl sub nd ch
    exact ⟨r,by omega,rest⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem path_bound (S : Finset V) (k : ℕ) (pos : 0 < k)
    (h : ∀ l : List V, l.length = 2*k+1 → (∀ t ∈ l, t ∈ S) →
      l.Nodup → l.IsChain G.Adj → False) :
    (∑ x ∈ S, d G S x) ≤ (2*k-1)*#S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases low : ∃ x ∈ S, d G S x < k
    · obtain ⟨x,hx,lo⟩ := low
      apply peel hx (by omega)
      apply ih _ (erase_ssubset hx)
      exact fun l hl sub => h l hl (fun t ht => mem_of_mem_erase (sub _ ht))
    push Not at low
    apply le_trans _ (show (∑ _ ∈ S, (2*k-1)) ≤ (2*k-1)*#S by simp [Nat.mul_comm])
    apply sum_le_sum
    intro x hx
    by_contra! big
    obtain ⟨l,hl,_,sub,nd,ch⟩ := long_path hx low (by omega) (2*k) le_rfl
    exact h l hl sub nd ch

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem no_seven {A : Finset V} {v : V}
    (free : ¬ cycleGraph 8 ⊑ G) (star : ∀ x ∈ A, G.Adj v x)
    (l : List V) (len : l.length = 7) (sub : ∀ t ∈ l, t ∈ A)
    (nd : l.Nodup) (ch : l.IsChain G.Adj) : False := by
  have vn : v ∉ l := fun h => (star _ (sub _ h)).ne rfl
  have nd' := List.nodup_cons.mpr ⟨vn,nd⟩
  rcases l with _ | ⟨a,l⟩
  · simp at len
  rcases l with _ | ⟨b,l⟩
  · simp at len
  rcases l with _ | ⟨c,l⟩
  · simp at len
  rcases l with _ | ⟨e,l⟩
  · simp at len
  rcases l with _ | ⟨f,l⟩
  · simp at len
  rcases l with _ | ⟨g,l⟩
  · simp at len
  rcases l with _ | ⟨i,l⟩
  · simp at len
  simp at len
  subst l
  simp only [List.isChain_cons_cons] at ch
  obtain ⟨ab,bc,ce,ef,fg,gi,_⟩ := ch
  exact free (cycle_eight nd' (star a (sub a (by simp))) ab bc ce ef fg gi
    (star i (sub i (by simp))).symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem arith {D b E : ℕ} (lo : 33 ≤ D) (sz : b < 5*D)
    (he : D*D ≤ 6*D + E) (hc : E*E ≤ b*(3*E + D*(D-1)*2)) : False := by
  have dd : D ≤ D*D := by
    simpa using Nat.mul_le_mul_left D (show 1 ≤ D by omega)
  have zz : D*(D-1) + D = D*D := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hc' : E*E + b*(D*2) ≤ b*(3*E + D*D*2) := by
    rw [show 3*E + D*D*2 = 3*E + D*(D-1)*2 + D*2 by omega,Nat.mul_add]
    exact Nat.add_le_add_right hc _
  have h1 := (Rat.natCast_le_natCast).mpr lo
  have h2 := (Rat.natCast_lt_natCast).mpr sz
  have h3 := (Rat.natCast_le_natCast).mpr he
  have h4 := (Rat.natCast_le_natCast).mpr hc'
  simp only [Rat.natCast_mul, Rat.natCast_add] at h1 h2 h3 h4
  apply EvenLarge.marked_contradiction D b E
  · exact h1
  · exact h2
  · change (D : Rat)*D ≤ 6*D+E at h3
    grind
  · change (E : Rat)*E + b*(D*2) ≤ b*(3*E+D*D*2) at h4
    grind

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem seed {S : Finset V} {v : V} (hv : v ∈ S) (lo : 33 ≤ d G S v)
    (md : ∀ x ∈ S, d G S v ≤ d G S x) (sz : #S ≤ 6*d G S v) :
    cycleGraph 8 ⊑ G := by
  by_contra free
  let A := N G S v
  let B := S  \ insert v A
  have sub : A ⊆ S := filter_subset _ _
  have star : ∀ a ∈ A, G.Adj v a := fun a ha => (mem_filter.mp ha).2
  have vn : v ∉ A := fun h => (star _ h).ne rfl
  have sj : insert v A ⊆ S := insert_subset hv sub
  have dj : Disjoint (insert v A) B := disjoint_sdiff
  have ss : Disjoint A B := dj.mono_left (subset_insert ..)
  have out : v ∉ B := Finset.disjoint_left.mp dj (mem_insert_self ..)
  have m := marked_multiplicity free star ss out
  have b : #B < 5*#A := by
    have zz : #B + #(insert v A) = #S := card_sdiff_add_card_eq_card sj
    rw [card_insert_of_notMem vn] at zz
    change #S ≤ 6*#A at sz
    omega
  apply arith lo b _ m
  have pa : (∑ x ∈ A, d G A x) ≤ 5*#A :=
    path_bound A 3 (by decide) (no_seven free star)
  have eq (x : V) (hx : x ∈ A) : d G S x = 1 + d G A x + d G B x := by
    have un : insert v A ∪ B = S := union_sdiff_of_subset sj
    conv => lhs; rw [← un]
    unfold d N
    rw [filter_union,card_union_of_disjoint (dj.mono (filter_subset ..) (filter_subset ..))]
    rw [filter_insert]
    have nv : v ∉ A.filter (G.Adj x) := fun h => vn (mem_filter.mp h).1
    simp [nv,(star _ hx).symm,Nat.add_comm]
  have tot := sum_le_sum (s:=A) (fun x hx => md x (sub hx))
  have cross : (∑ x ∈ A, d G B x) = ∑ y ∈ B, d G A y := by
    simpa only [Six.d,Finset.sum_const_nat,Nat.mul_one] using
      Six.sum_cross_weighted G A B (fun _ => 1)
  rw [sum_const_nat (m:=d G S v) (by intros; rfl),sum_congr rfl eq,
    sum_add_distrib,sum_add_distrib,cross] at tot
  change #A * #A ≤ (∑ _ ∈ A, 1) + _ + _ at tot
  change #A * #A ≤ 6*#A + _
  simp only [sum_const_nat,Nat.mul_one] at tot
  omega

end Erdos556.Eight
end

-- SixLocal
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U A B T : Finset V} {v : V}

namespace Around
variable (s : Around G U A B T v)
include s

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sparseB {u : V} (hu : u ∈ B) : d G (H G A B) u ≤ 1 := by
  apply card_le_one.mpr
  intro r hr q hq
  by_contra rq
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨hq,uq⟩ := mem_filter.mp hq
  obtain ⟨rb,r2⟩ := mem_filter.mp hr
  obtain ⟨qb,q2⟩ := mem_filter.mp hq
  obtain ⟨x,hx,_⟩ := exists_mem_ne (s := N G A r) r2 v
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (s := N G A q) q2 x
  obtain ⟨xa,rx⟩ := mem_filter.mp hx
  obtain ⟨ya,qy⟩ := mem_filter.mp hy
  obtain ⟨xu,vx⟩ := mem_filter.mp (s.near ▸ xa : x ∈ N G U v)
  obtain ⟨yu,vy⟩ := mem_filter.mp (s.near ▸ ya : y ∈ N G U v)
  have diff : ∀ z ∈ B, z ≠ v ∧ z ≠ x ∧ z ≠ y := by
    intro z hz
    have nh := (mem_sdiff.mp (s.far ▸ hz : z ∈ U \ insert v A)).2
    exact ⟨fun e => nh (mem_insert.mpr (.inl e)), fun e => nh (mem_insert.mpr (.inr (e ▸ xa))),
      fun e => nh (mem_insert.mpr (.inr (e ▸ ya)))⟩
  have sub : B ⊆ U := s.far ▸ sdiff_subset
  obtain ⟨rv,_,ry⟩ := diff r rb
  obtain ⟨qv,qx,_⟩ := diff q qb
  obtain ⟨uv,ux,uy⟩ := diff u hu
  refine s.free v s.center x xu r (sub rb) u (sub hu) q (sub qb) y yu ?_
    vx rx.symm ur.symm uq qy vy.symm
  simp [vx.ne,rv.symm,uv.symm,qv.symm,vy.ne,rx.ne.symm,ux.symm,qx.symm,yx.symm,
    ur.ne.symm,rq,ry,uq.ne,uy,qy.ne]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem heavy (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x) :
    k * (H G A B).card ≤ B.card + excess G A B := by
  have budget : ∑ r ∈ H G A B, d G B r ≤ B.card := by
    rw [sum_cross, ← mul_one B.card, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hu => s.sparseB hu
  have h : k * (H G A B).card ≤ ∑ r ∈ H G A B, (d G B r + (d G A r - 2)) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r hr
    obtain ⟨ru,rn⟩ := mem_sdiff.mp (s.far ▸ (mem_filter.mp hr).1 : r ∈ U \ insert v A)
    have rv : ¬ G.Adj r v := fun e => rn (mem_insert.mpr (.inr
      (s.near.symm ▸ (mem_filter.mpr ⟨ru,e.symm⟩ : r ∈ N G U v))))
    have kk := lo r ru
    rw [← s.part.2.2.2, d_union _ _ _ _ s.part.2.2.1] at kk
    have eq : d G (insert v A) r = d G A r := by simp [d,N,filter_insert,rv]
    omega
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_right budget _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem localBudget :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + B.card + (H G A B).card + A.card ∧
    ((H G A B).card ≤ 1 ∨
      (excess G A B = 0 ∧ 2 + T.card ≤ A.card) ∨ 4 + excess G A B + T.card ≤ A.card) := by
  have le := s.cost
  have t := card_le_card s.guard.1
  rcases Nat.eq_zero_or_pos (H G A B).card with z|pos
  · have eq : excess G A B = 0 := by simp [excess,card_eq_zero.mp z]
    omega
  by_cases one : (H G A B).card = 1
  · have := s.oneCap one
    omega
  by_cases zero : excess G A B = 0
  · obtain ⟨r,hr⟩ := card_pos.mp pos
    have h : 2 ≤ (A \ T).card := (mem_filter.mp hr).2.trans (card_le_card (s.avoid hr))
    have := card_sdiff_add_card_eq_card s.guard.1
    omega
  have := s.manyCap (by omega) (by omega)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem balance (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 2 * (∑ x ∈ A, d G U x) + 21 * A.card ≤ 2 * (A.card * A.card) + 137) ∧
    (k = 3 → 3 * (∑ x ∈ A, d G U x) + 31 * A.card ≤ 3 * (A.card * A.card) + 200) := by
  have eq := card_sdiff_add_card_eq_card s.part.1
  rw [← s.far, card_insert_of_notMem s.part.2.1] at eq
  have h := s.heavy k lo
  have le := s.cost
  obtain ⟨basic,alt⟩ := s.localBudget
  have tan (a m : ℕ) : (2 * m + 1) * a ≤ a * a + m * (m + 1) := by
    rcases le_or_gt a m with p|p
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le p
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b a]
      omega
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ a from p)
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b m]
      omega
  have six := tan A.card 6
  have seven := tan A.card 7
  rcases regime with ⟨r,n⟩|⟨r,n⟩ <;> subst k <;> omega

end Around
end Erdos556.Six
end

-- Nine
section
namespace Erdos556.Nine

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem smallSide (a d : Nat) (pos : 4*(a+d) < a*d)
    : 17 ≤ a+d ∧ 5 ≤ a ∧ 5 ≤ d := by
  by_contra! h
  have low : a+d ≤ 16 ∨ a ≤ 4 ∨ d ≤ 4 := by omega
  rcases low with e|e|e
  · have sq : 4*(a*d) ≤ (a+d)*(a+d) := by
      rcases Nat.le_total a d with t|t
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
        omega
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w d]
        omega
    have bd := Nat.mul_le_mul_left (a+d) e
    omega
  · have bd := Nat.mul_le_mul_right d e
    omega
  · have bd := Nat.mul_le_mul_left a e
    omega

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
variable {x y a d : Vertex 33}

def outside (B : Mask 33) : Mask 33 := fun i => !B i

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem outside_count (B : Mask 33) : size B + size (outside B) = 33 := by
  have ap : Apart B (outside B) := by intro i h; simp [outside,h]
  have e : join B (outside B) = whole 33 := by
    funext i
    cases h : B i <;> simp [join,whole,outside,h]
  rw [← size_join ap,e]
  unfold whole size
  rw [List.countP_true,List.length_finRange]

structure Setup (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop where
  dense : 176 ≤ e c g (whole 33)
  target : 44 ≤ phi c g 4 (whole 33)
  opt : Optimal c g 4 (Bip c g) B
  ap : Apart L R
  union : join L R = B
  fl : Free c g (verts L)
  fr : Free c g (verts R)
  el : e c g B = cut c g L R
  split : size B = size L + size R
  bound : e c g B ≤ size L * size R
  strict : 0 < size B → 4 * size B < e c g B
  degree : ∀ i ∈ verts B, 5 ≤ contacts c i g (verts (dropOne B i))
  range : size B = 0 ∨ (17 ≤ size B ∧ 5 ≤ size L ∧ 5 ≤ size R)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem setup (c : Coloring 33) : ∃ g B L R, Setup c g B L R := by
  obtain ⟨g,B,de,t,opt,pos⟩ := Core.nine c
  obtain ⟨L,R,ap,u,fl,fr,el,s,bd⟩ := shores opt.ok
  refine ⟨g,B,L,R,de,t,opt,ap,u,fl,fr,el,s,bd,pos,
    fun _ hi => insidePrice opt (mem_verts.mp hi),?_⟩
  by_cases empty : size B = 0
  · exact .inl empty
  · have pr := pos (by omega)
    rw [s] at pr ⊢
    exact .inr (smallSide _ _ (lt_of_lt_of_le pr bd))

def Even14 (c : Coloring 33) (g : Color) : Prop :=
  ∀ U : List (Vertex 33), U.Nodup → Free c g U → U.length = 14 → EvenSideCycle c g 4 U

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Setup.sizeBounds (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) : size L ≤ 16 ∧ size R ≤ 16 ∧ size B ≤ 32 := by
  have law := sideLawOfEven (by decide : 3 ≤ 4) avoid even
  have l := (sideBound (by decide) avoid law (distinctVerts L) h.fl).1
  have r := (sideBound (by decide) avoid law (distinctVerts R) h.fr).1
  rw [verts_length] at l r
  have sum := h.split
  omega

def PathOn (c : Coloring 33) (g : Color) (B : Mask 33) (a d : Vertex 33)
    (q : Nat) : Prop :=
  ∃ P : List (Vertex 33), P.Nodup ∧ P ⊆ verts B ∧ P.length = q ∧
    P.head? = some a ∧ P.getLast? = some d ∧ P.IsChain (fun i j => c.color i j = g)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem closeEar {q : Nat} (path : PathOn c g B a d q)
    {W : List (Vertex 33)} (nd : W.Nodup) (out : ∀ i ∈ W, B i = false)
    (len : q + W.length = 9) (fst : W.head? = some x) (lst : W.getLast? = some y)
    (inside : W.IsChain (fun i j => c.color i j = g))
    (cx : c.color d x = g) (cy : c.color y a = g) : HasMonoCycle c 9 := by
  obtain ⟨P,np,s,lp,hp,tp,cp⟩ := path
  have sep : ∀ i ∈ P, ∀ j ∈ W, i ≠ j := by
    intro i hi j hj e
    subst j
    exact Bool.false_ne_true ((out i hj).symm.trans (mem_verts.mp (s hi)))
  have du := List.nodup_append.mpr ⟨np,nd,sep⟩
  have le : (P ++ W).length = 9 := by rw [List.length_append,lp,len]
  have chain : (P ++ W).IsChain (fun i j => c.color i j = g) :=
    List.isChain_append.mpr ⟨cp,inside,by simpa [tp,fst] using cx⟩
  have pn : P ≠ [] := by intro e; simp [e] at hp
  have wn : W ≠ [] := by intro e; simp [e] at fst
  have cl : Clique c g [y,a] := by
    intro i hi j hj ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · contradiction
    · exact cy
    · exact (c.symmetric _ _).trans cy
    · contradiction
  rw [List.head?_eq_some_head pn,Option.some.injEq] at hp
  rw [List.getLast?_eq_some_getLast wn,Option.some.injEq] at lst
  rw [←le]
  exact closeChunk cl du (by omega)
    ⟨by simp [pn],by rw [List.head_append_of_ne_nil pn,hp]; simp,
      by rw [List.getLast_append_of_ne_nil _ wn,lst]; simp,chain⟩

def Opposite (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop :=
  ∀ a ∈ verts L, ∀ d ∈ verts R, PathOn c g B a d 8

def Same (c : Coloring 33) (g : Color) (B L : Mask 33) : Prop :=
  ∀ a ∈ verts L, ∀ d ∈ verts L, a ≠ d → PathOn c g B a d 7

def Miss (c : Coloring 33) (g : Color) (x : Vertex 33) (L : Mask 33) : Prop :=
  ∀ a ∈ verts L, c.color x a ≠ g

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem oneSide (avoid : ¬ HasMonoCycle c 9) (opp : Opposite c g B L R)
    (out : B x = false) : Miss c g x L ∨ Miss c g x R := by
  by_contra! bad
  unfold Miss at bad
  push Not at bad
  obtain ⟨⟨a,ha,e⟩,⟨d,hd,t⟩⟩ := bad
  exact avoid (closeEar (W := [x]) (opp a ha d hd) (by simp)
    (by simpa) rfl rfl rfl (by simp) ((c.symmetric _ _).trans t) e)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Setup.price (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (opp : Opposite c g B L R) (out : B x = false) : contacts c x g (verts B) ≤ 4 := by
  rcases oneSide avoid opp out with miss|miss
  · have swap : join R L = B := by
      rw [←h.union]
      funext i
      simp [join,Bool.or_comm]
    rw [←swap] at out ⊢
    exact missedShorePrice (swap.symm ▸ h.opt) h.fr h.fl out miss
  · rw [←h.union] at out ⊢
    exact missedShorePrice (h.union.symm ▸ h.opt) h.fl h.fr out miss

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem separated (avoid : ¬ HasMonoCycle c 9) (same : Same c g B L)
    (ox : B x = false) (oy : B y = false) (xy : x ≠ y)
    (ha : a ∈ verts L) (hd : d ∈ verts L) (ad : a ≠ d)
    (xa : c.color x a = g) (yd : c.color y d = g) : c.color x y ≠ g := by
  intro eq
  apply avoid
  refine closeEar (W := [y,x]) (x := y) (y := x) (same a ha d hd ad) (by simp [xy.symm])
    ?_ rfl rfl rfl ?_ ((c.symmetric _ _).trans yd) xa
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> assumption
  · simp [List.isChain_cons_cons,(c.symmetric y x).trans eq]

variable {X T : List (Vertex 33)}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem two {x : Vertex 33} (big : 2 ≤ contacts c x g (verts L)) (a : Vertex 33) :
    ∃ d ∈ verts L, a ≠ d ∧ c.color x d = g := by
  let p := fun i => decide (c.color x i = g)
  by_contra! bad
  have sub : (verts L).filter p ⊆ [a] := by
    intro i hi
    obtain ⟨t,e⟩ := List.mem_filter.mp hi
    have eq : a = i := by
      by_contra n
      exact bad i t n (of_decide_eq_true e)
    simp [eq]
  have h := ((distinctVerts L).filter p).length_le_of_subset sub
  simp only [List.length_singleton] at h
  rw [contacts,List.countP_eq_length_filter] at big
  change 2 ≤ (List.filter p (verts L)).length at big
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem freeMany (avoid : ¬ HasMonoCycle c 9) (same : Same c g B L)
    (single : ∀ x ∈ X, Miss c g x L ∨ Miss c g x R)
    (fr : Free c g (verts R))
    (outs : ∀ x ∈ X, B x = false)
    (many : ∀ x ∈ X, 2 ≤ contacts c x g (verts L)) :
    Free c g (X ++ verts R) := by
  have sees : ∀ x ∈ X, ∃ a ∈ verts L, c.color x a = g := by
    intro x hx
    have h := many x hx
    obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp
      (show 0 < contacts c x g (verts L) by omega)
    exact ⟨a,ha,of_decide_eq_true e⟩
  have miss : ∀ x ∈ X, Miss c g x R := by
    intro x hx
    obtain ⟨a,ha,e⟩ := sees x hx
    exact (single _ hx).resolve_left (fun t => t _ ha e)
  intro x hx y hy ne
  rcases List.mem_append.mp hx with xx|xr <;> rcases List.mem_append.mp hy with yx|yr
  · obtain ⟨a,ha,e⟩ := sees x xx
    obtain ⟨d,hd,n,t⟩ := two (many y yx) a
    exact separated avoid same (outs _ xx) (outs _ yx) ne ha hd n e t
  · exact miss x xx y yr
  · rw [c.symmetric]; exact miss y yx x xr
  · exact fr x xr y yr ne

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem limit (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (nd : X.Nodup) (free : Free c g X) : X.length ≤ 16 :=
  (sideBound (by decide) avoid law nd free).1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extendedTest (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (same : Same c g B L) (fr : Free c g (verts R))
    (single : ∀ x ∈ X, Miss c g x L ∨ Miss c g x R)
    (outs : ∀ x ∈ X, B x = false)
    (nr : (X ++ verts R).Nodup)
    (nt : (X ++ T).Nodup) (ft : Free c g T)
    (large : 14 ≤ T.length) (total : T.length + X.length + size R = 33)
    (loss : ∀ x ∈ X, contacts c x g T ≤ contacts c x g (verts L) + 1) :
    False := by
  have maxT := limit avoid law (List.nodup_append.mp nt).2.1 ft
  have structOn := (sideBound (by decide) avoid law (List.nodup_append.mp nt).2.1 ft).2
  have cap := sideCapacity (by decide : 2 ≤ 4) avoid nt structOn
  let p := demand c g 4 T
  let U := X.filter (fun x => !p x)
  have sub : U ⊆ X := fun _ h => (List.mem_filter.mp h).1
  have many : ∀ x ∈ U, 2 ≤ contacts c x g (verts L) := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    have e := loss x (sub hx)
    simp [p,demand] at h
    omega
  have free := freeMany avoid same (fun x hx => single x (sub hx)) fr
    (fun x hx => outs x (sub hx)) many
  obtain ⟨nx,dr,sep⟩ := List.nodup_append.mp nr
  have nd : (U ++ verts R).Nodup := List.nodup_append.mpr
    ⟨nx.filter _,dr,fun x hx => sep x (sub hx)⟩
  have bound := limit avoid law nd free
  have part : X.countP p + U.length = X.length := by
    rw [List.countP_eq_length_filter]
    simpa only [List.length_append] using (List.filter_append_perm p X).length_eq
  rw [List.length_append,verts_length] at bound
  change X.countP p ≤ 4*4 - T.length at cap
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem outsideDisjoint (sub : ∀ i, L i = true → B i = true) :
    (verts (outside B) ++ verts L).Nodup := by
  refine List.nodup_append.mpr ⟨distinctVerts _,distinctVerts _,?_⟩
  intro i hi j hj e
  subst j
  simp [outside,sub i (mem_verts.mp hj)] at hi

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem bound13 (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (same : Same c g B L) (fl : Free c g (verts L)) (fr : Free c g (verts R))
    (sl : ∀ i, L i = true → B i = true) (sr : ∀ i, R i = true → B i = true)
    (sum : size B = size L + size R)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R) :
    size L ≤ 13 ∧ (size L = 13 → ∀ x, B x = false → ¬Miss c g x L) := by
  let O := verts (outside B)
  have out : ∀ i ∈ O, B i = false := by simp [O,outside]
  have nr := outsideDisjoint sr
  have nl := outsideDisjoint sl
  have len : O.length + size B = 33 := by
    rw [show O.length = size (outside B) from verts_length _]
    have := outside_count B
    omega
  constructor
  · by_contra! h
    exact extendedTest avoid law same fr (fun i hi => single i (out i hi)) out nr nl fl
      (by rw [verts_length]; omega) (by rw [verts_length]; change size L + O.length + _ = _; omega)
      (by intros; omega)
  · intro h x hx miss
    have mx : x ∈ O := by simp [O,outside,hx]
    have p := List.perm_cons_erase mx
    let X := O.erase x
    have nd : (X ++ (x :: verts L)).Nodup := by
      have t : (x :: (X ++ verts L)).Nodup := (p.append_right (verts L)).nodup nl
      exact List.perm_middle.symm.nodup t
    have sub : X ⊆ O := List.erase_subset
    obtain ⟨no,dr,sep⟩ := List.nodup_append.mp nr
    have nR : (X ++ verts R).Nodup := List.nodup_append.mpr
      ⟨no.erase x,dr,fun i hi => sep i (sub hi)⟩
    have free : Free c g (x :: verts L) := by
      intro a ha d hd ne
      rcases List.mem_cons.mp ha with e|ha' <;> rcases List.mem_cons.mp hd with t|hd'
      · exact False.elim (ne (e.trans t.symm))
      · rw [e]; exact miss _ hd'
      · rw [t,c.symmetric]; exact miss _ ha'
      · exact fl _ ha' _ hd' ne
    refine extendedTest avoid law same fr (fun i hi => single i (out i (sub hi)))
      (fun i hi => out i (sub hi)) nR nd free (by simp [h]) ?_ ?_
    · simp only [List.length_cons,verts_length,X,List.length_erase_of_mem mx]
      have := List.length_pos_of_mem mx
      omega
    · intro i _
      unfold contacts
      rw [List.countP_cons]
      split <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cliqueOfMiss (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12)
    (nd : (X ++ verts R).Nodup) (sz : X.length = 8)
    (miss : ∀ x ∈ X, Miss c g x R) : Clique c g X := by
  intro x hx y hy ne
  by_contra bad
  have hy' : y ∈ X.erase x := (List.mem_erase_of_ne ne.symm).mpr hy
  let U := (X.erase x).erase y
  let W := x :: y :: verts R
  have sub : U ⊆ X := fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have p : X.Perm (x :: y :: U) :=
    (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)
  have n : (U ++ W).Nodup := by
    have t : (x :: y :: (U ++ verts R)).Nodup := (p.append_right _).nodup nd
    exact List.perm_middle.symm.nodup ((List.perm_middle.symm.cons x).nodup t)
  have free : Free c g W := by
    intro i hi j hj e
    simp only [W,List.mem_cons] at hi hj
    rcases hi with rfl|rfl|hi' <;> rcases hj with rfl|rfl|hj'
    · contradiction
    · exact bad
    · exact miss _ hx _ hj'
    · rw [c.symmetric]; exact bad
    · contradiction
    · exact miss _ hy _ hj'
    · rw [c.symmetric]; exact miss _ hx _ hi'
    · rw [c.symmetric]; exact miss _ hy _ hi'
    · exact fr _ hi' _ hj' e
  have size : W.length = 14 := by simp [W,r]
  have cap := sideCapacity (by decide : 2 ≤ 4) avoid n
    (sideBound (by decide) avoid law (List.nodup_append.mp n).2.1 free).2
  have all : U.countP (demand c g 4 W) = U.length := by
    apply List.countP_eq_length.mpr
    intro i hi
    have z : contacts c i g (verts R) = 0 :=
      List.countP_eq_zero.mpr (fun a ha e => miss i (sub hi) a ha (of_decide_eq_true e))
    have low : contacts c i g W ≤ 2 := by
      unfold contacts at z
      simp only [W,contacts,List.countP_cons,z]
      split_ifs <;> omega
    simp only [demand,decide_eq_true_eq,size]
    omega
  have lu := p.length_eq
  rw [List.length_cons,List.length_cons] at lu
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem impossiblePair (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (same : Same c g B L) (fr : Free c g (verts R)) (r : size R = 12)
    (sl : ∀ i, L i = true → B i = true) (sr : ∀ i, R i = true → B i = true)
    (count : size B = 25)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R)
    (all : ∀ x, B x = false → ¬Miss c g x L) : False := by
  let X := verts (outside B)
  have out : ∀ i ∈ X, B i = false := by simp [X,outside]
  have len : X.length = 8 := by
    rw [show X.length = size (outside B) from verts_length _]
    have := outside_count B
    omega
  have hit : ∀ i ∈ X, ∃ a ∈ verts L, c.color i a = g := by
    intro i hi
    have h := all i (out i hi)
    unfold Miss at h
    push Not at h
    exact h
  have cl := cliqueOfMiss avoid law fr r (outsideDisjoint sr) len
    (fun i hi => (single i (out i hi)).resolve_left (all i (out i hi)))
  let x := X[0]'(by omega)
  have mx : x ∈ X := List.getElem_mem _
  obtain ⟨a,ha,e⟩ := hit x mx
  have common : ∀ y ∈ X, c.color y a = g := by
    intro y hy
    by_cases t : x = y
    · exact t ▸ e
    obtain ⟨d,hd,j⟩ := hit y hy
    by_cases u : a = d
    · exact u.symm ▸ j
    exact False.elim (separated avoid same (out x mx) (out y hy)
      t ha hd u e j (cl x mx y hy t))
  have no : a ∉ X := fun h => Bool.false_ne_true
    ((out a h).symm.trans (sl a (mem_verts.mp ha)))
  have ca : Clique c g (a :: X) := by
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · contradiction
    · rw [c.symmetric]; exact common _ hj'
    · exact common _ hi'
    · exact cl _ hi' _ hj' ne
  exact avoid (cliqueCycle ca (List.nodup_cons.mpr ⟨no,distinctVerts _⟩)
    (by decide) (by rw [List.length_cons,len]))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Setup.enhanced (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) :
    size B ≤ 24 ∧ size L ≤ 13 ∧ size R ≤ 13 ∧
      (size L = 13 → ∀ x, B x = false → ¬Miss c g x L) ∧
      (size R = 13 → ∀ x, B x = false → ¬Miss c g x R) := by
  have law := sideLawOfEven (by decide : 3 ≤ 4) avoid even
  have sl : ∀ i, L i = true → B i = true := by
    intro i hi
    rw [←h.union]
    simp [join,hi]
  have sr : ∀ i, R i = true → B i = true := by
    intro i hi
    rw [←h.union]
    simp [join,hi]
  have single := fun x hx => oneSide (x := x) avoid opp hx
  have flip := fun x hx => (single x hx).symm
  have sum := h.split
  obtain ⟨l,hl⟩ := bound13 avoid law left h.fl h.fr sl sr sum single
  obtain ⟨r,hr⟩ := bound13 avoid law right h.fr h.fl sr sl (by omega) flip
  refine ⟨?_,l,r,hl,hr⟩
  by_contra! bad
  have both : ¬ (size L = 13 ∧ size R = 13) := by
    intro e
    have len := outside_count B
    have pos : 0 < (verts (outside B)).length := by rw [verts_length]; omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos pos
    have out : B x = false := by simpa [outside] using hx
    exact (single x out).elim (hl e.1 x out) (hr e.2 x out)
  by_cases e : size L = 13
  · exact impossiblePair avoid law left h.fr (by omega) sl sr (by omega) single (hl e)
  · exact impossiblePair avoid law right h.fl (by omega) sr sl (by omega) flip (hr (by omega))

end Erdos556.Nine
end
