import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra

/- Vizing, the diameter-two order bound. We use the task's incidence idea,
but count closed neighborhoods against the entire exterior in one pass.
For order at most eleven, all nontrivial incidence counts must be three.
A second count between two complementary triples rules this out. -/
namespace FourFloor
open SimpleGraph Finset

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def Dom (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ univ → ∃ u ∈ S, u = v ∨ G.Adj u v

def Meet (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ z : V, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)

def Four (G : SimpleGraph V) : Prop := ∀ S, Dom G S → 4 ≤ S.card

variable [DecidableEq V] [DecidableRel G.Adj]

def N (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  univ.filter (fun u => u = x ∨ G.Adj u x)

lemma memN {x u : V} : u ∈ N G x ↔ u = x ∨ G.Adj u x := by
  simp [N]

lemma selfN (x : V) : x ∈ N G x := memN.mpr (Or.inl rfl)

lemma swap {x u : V} : u ∈ N G x ↔ x ∈ N G u := by
  rw [memN,memN,eq_comm,adj_comm]

omit [DecidableEq V] in
lemma open_dom (h : Four G) (hm : Meet G) (x : V) :
    Dom G (univ.filter (G.Adj x)) ∧ 4 ≤ (univ.filter (G.Adj x)).card := by
  have hx : ∃ y, G.Adj x y := by
    by_contra! hn
    have hd : Dom G {x} := by
      intro y _
      obtain ⟨z,hz,hy⟩ := hm x y
      have he := hz.resolve_right (hn z)
      subst z
      exact ⟨x,mem_singleton_self _,(hy.imp Eq.symm Adj.symm)⟩
    have hh := h _ hd
    rw [card_singleton] at hh
    omega
  have hd : Dom G (univ.filter (G.Adj x)) := by
    intro y _
    obtain ⟨z,hz,hy⟩ := hm x y
    rcases hz with rfl|ha
    · rcases hy with rfl|hb
      · obtain ⟨u,hu⟩ := hx
        exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,Or.inr hu.symm⟩
      · exact ⟨y,mem_filter.mpr ⟨mem_univ _,hb.symm⟩,Or.inl rfl⟩
    · exact ⟨z,mem_filter.mpr ⟨mem_univ _,ha⟩,hy.imp Eq.symm Adj.symm⟩
  exact ⟨hd,h _ hd⟩

lemma five (h : Four G) (hm : Meet G) (x : V) : 5 ≤ (N G x).card := by
  have he : N G x = insert x (univ.filter (G.Adj x)) := by
    ext u
    simp only [memN,mem_insert,mem_filter,mem_univ,true_and,adj_comm (u := u) (v := x)]
  have hn : x ∉ univ.filter (G.Adj x) := fun hx => G.loopless.irrefl x (mem_filter.mp hx).2
  rw [he,card_insert_of_notMem hn]
  exact Nat.succ_le_succ (open_dom h hm x).2

lemma outside (h : Four G) (x y z : V) : ∃ t, t ∉ N G x ∧ t ∉ N G y ∧ t ∉ N G z := by
  by_contra! ha
  have hd : Dom G {x,y,z} := by
    intro t _
    by_cases hx : t ∈ N G x
    · exact ⟨x,by simp,memN.mp (swap.mp hx)⟩
    by_cases hy : t ∈ N G y
    · exact ⟨y,by simp,memN.mp (swap.mp hy)⟩
    exact ⟨z,by simp,memN.mp (swap.mp (ha t hx hy))⟩
  have := (h _ hd).trans card_le_three
  omega

lemma remThree (h : Four G) (hm : Meet G) (x y : V) :
    3 ≤ ((univ \ N G x) \ N G y).card := by
  let S := (univ \ N G x) \ N G y
  have hmiss : ∀ z, ∃ t ∈ S, t ∉ N G z := by
    intro z
    obtain ⟨t,h1,h2,h3⟩ := outside h x y z
    exact ⟨t,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h1⟩,h2⟩,h3⟩
  obtain ⟨a,ha,_⟩ := hmiss x
  obtain ⟨b,hb,hba⟩ := hmiss a
  have hab : a ≠ b := fun he => hba (he ▸ selfN a)
  obtain ⟨z,hz1,hz2⟩ := hm a b
  obtain ⟨c,hc,hcz⟩ := hmiss z
  exact two_lt_card_iff.mpr ⟨a,b,c,ha,hb,hc,hab,
    fun he => hcz (he ▸ memN.mpr hz1),fun he => hcz (he ▸ memN.mpr hz2)⟩

lemma double_count (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ t ∈ T, (S ∩ N G t).card = ∑ s ∈ S, (T ∩ N G s).card := by
  have hh : ∀ (U : Finset V) (u : V),
      (U ∩ N G u).card = ∑ w ∈ U, if w ∈ N G u then 1 else 0 := by
    intro U u
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 1
  simp_rw [hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  simp only [swap (x := t) (u := s)]

lemma six (h : Four G) (hm : Meet G) (x : V) :
    5 * (univ \ N G x).card ≤
      (Fintype.card V - 1) * ((univ \ N G x).card - 3) ∧
    (Fintype.card V ≤ 11 → (univ \ N G x).card = 6 ∧
      ∀ z, z ≠ x → ((univ \ N G x) ∩ N G z).card = 3) := by
  let S := univ \ N G x
  let T := univ.erase x
  have ht : T.card = Fintype.card V - 1 := by
    rw [show T = univ.erase x from rfl,card_erase_of_mem (mem_univ _),card_univ]
  have hlo : 5 * S.card ≤ ∑ t ∈ T, (S ∩ N G t).card := by
    rw [double_count,mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro s hs
    have hn : x ∉ N G s := fun hxs => (mem_sdiff.mp hs).2 (swap.mp hxs)
    have hs' : N G s ⊆ T := by
      intro v hv
      exact mem_erase.mpr ⟨fun he => hn (he ▸ hv),mem_univ _⟩
    rw [inter_eq_right.mpr hs']
    exact five h hm s
  have hup : ∀ z ∈ T, (S ∩ N G z).card ≤ S.card - 3 := by
    intro z _
    have h1 : 3 ≤ (S \ N G z).card := remThree h hm x z
    have h2 := card_sdiff_add_card_inter S (N G z)
    omega
  have hsum := sum_le_sum hup
  rw [sum_const,nsmul_eq_mul,ht] at hsum
  refine ⟨hlo.trans hsum,?_⟩
  intro hn
  have hu := Nat.mul_le_mul_right (S.card - 3)
    (show Fintype.card V - 1 ≤ 10 from by omega)
  have hh0 := hsum.trans hu
  have h3 : 3 ≤ S.card := (remThree h hm x x).trans (card_le_card sdiff_subset)
  have hcard : S.card = 6 := by
    have hh : S.card + (N G x).card = Fintype.card V := by
      rw [← card_univ,card_sdiff_add_card_eq_card (subset_univ _)]
    have := five h hm x
    omega
  refine ⟨hcard,?_⟩
  intro z hzx
  have hz : z ∈ T := mem_erase.mpr ⟨hzx,mem_univ _⟩
  have hze := hup z hz
  change (S ∩ N G z).card = 3
  by_contra hne
  have hs := sum_lt_sum hup ⟨z,hz,by omega⟩
  rw [sum_const,nsmul_eq_mul,ht] at hs
  have hi := hs.trans_le hu
  omega

lemma outside_five (h : Four G) (hm : Meet G) (x : V) : 5 ≤ (univ \ N G x).card := by
  let S := univ \ N G x
  have h3 : 3 ≤ S.card := (remThree h hm x x).trans (card_le_card sdiff_subset)
  obtain ⟨a,b,_,ha,hb,_,hab,_,_⟩ := two_lt_card_iff.mp h3
  obtain ⟨z,hza,hzb⟩ := hm a b
  have h2 : 2 ≤ (S ∩ N G z).card := by
    have hsub : ({a,b} : Finset V) ⊆ S ∩ N G z :=
      insert_subset (mem_inter.mpr ⟨ha,memN.mpr hza⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb,memN.mpr hzb⟩))
    have hl := card_le_card hsub
    rwa [card_pair hab] at hl
  have ht : 3 ≤ (S \ N G z).card := remThree h hm x z
  have hs := card_sdiff_add_card_inter S (N G z)
  change 5 ≤ S.card
  omega

lemma order_floor (h : Four G) (hm : Meet G) (x : V) : 12 ≤ Fintype.card V := by
  by_contra! hsmall
  let S := univ \ N G x
  obtain ⟨hc,ht⟩ := (six h hm x).2 (by omega)
  change S.card = 6 at hc
  have hall : ∀ w ∈ S, (S ∩ N G w).card = 3 := by
    intro w hw
    exact ht w (fun he => (mem_sdiff.mp hw).2 (he.symm ▸ selfN x))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
  let F := S ∩ N G y
  let K := S \ N G y
  have hf : F.card = 3 := hall y hy
  have hk : K.card = 3 := by
    have hs : K.card + F.card = S.card := card_sdiff_add_card_inter _ _
    omega
  have hyf : y ∈ F := mem_inter.mpr ⟨hy,selfN _⟩
  have splitCount (z : V) : (K ∩ N G z).card + (F ∩ N G z).card = (S ∩ N G z).card := by
    have h1 : K ∪ F = S := sdiff_union_inter _ _
    have h2 : Disjoint K F := disjoint_sdiff_inter _ _
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left h2),
      ← union_inter_distrib_right,h1]
  have low : ∀ z ∈ K, 1 ≤ (F ∩ N G z).card := by
    intro z hz
    obtain ⟨t,htx,hty,htz⟩ := outside h x y z
    have htk : t ∈ K := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,htx⟩,hty⟩
    have hsub : K ∩ N G z ⊂ K :=
      ⟨inter_subset_left,fun hsub => htz (mem_inter.mp (hsub htk)).2⟩
    have hl := card_lt_card hsub
    have h1 := splitCount z
    have h2 := hall z (mem_sdiff.mp hz).1
    omega
  have he : (K ∩ N G y).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht'
    exact (mem_sdiff.mp (mem_inter.mp ht').1).2 (mem_inter.mp ht').2
  have high : ∀ w ∈ F, (K ∩ N G w).card ≤ 1 := by
    intro w hw
    by_cases hwy : w = y
    · rw [hwy,he]
      omega
    have hsub : ({w,y} : Finset V) ⊆ F ∩ N G w :=
      insert_subset (mem_inter.mpr ⟨hw,selfN _⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyf,swap.mp (mem_inter.mp hw).2⟩))
    have hl := card_le_card hsub
    rw [card_pair hwy] at hl
    have h1 := splitCount w
    have h2 := hall w (mem_inter.mp hw).1
    omega
  have hl := sum_le_sum low
  have hu := sum_lt_sum high ⟨y,hyf,by omega⟩
  rw [sum_const,nsmul_eq_mul,double_count,hk] at hl
  rw [sum_const,nsmul_eq_mul,hf] at hu
  omega

end FourFloor

theorem Conjectures.Vizing.DiameterTwoDominationFourOrderFloor : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let cov : SimpleGraph V → Finset V → Finset V → Prop :=
      fun K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : SimpleGraph V → Finset V → ℕ → Prop :=
      fun K T k => IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ cov K S T} k
    let N : SimpleGraph V → V → Finset V :=
      fun K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
    minD G Finset.univ 4 →
    (∀ u v : V, ∃ z : V, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)) →
    (∀ u : V, cov G (Finset.univ.filter (G.Adj u)) Finset.univ ∧
      4 ≤ (Finset.univ.filter (G.Adj u)).card) ∧
    (∀ u : V, 5 ≤ (Finset.univ \ N G u).card) ∧
    (∀ u w : V, 3 ≤ (Finset.univ \ (N G u ∪ N G w)).card) ∧
    12 ≤ Fintype.card V) := by
  classical
  intro V fV G cov minD N h hm
  have h4 : FourFloor.Four G := fun S hs => h.2 ⟨S,rfl,hs⟩
  refine ⟨FourFloor.open_dom h4 hm, FourFloor.outside_five h4 hm, ?_, ?_⟩
  · intro u w
    have he : Finset.univ \ (N G u ∪ N G w) = (Finset.univ \ N G u) \ N G w := by
      rw [Finset.sdiff_union_distrib,Finset.sdiff_sdiff_left']
    rw [he]
    exact FourFloor.remThree h4 hm u w
  · obtain ⟨S,hS,_⟩ := h.1
    obtain ⟨u,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact FourFloor.order_floor h4 hm u
