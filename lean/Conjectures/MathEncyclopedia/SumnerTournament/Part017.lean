import Conjectures.MathEncyclopedia.SumnerTournament.Part016

section
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}

omit [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cross_reach {x b t : W} (ori : Arcs T D) (cut : Branches T B)
    (d : D x b) (no : t ∉ B x b) (h : b ∈ reach D S t) : x ∈ reach D S t := by
  suffices e : b ∈ B x b → x ∈ reach D S t from e (cut (ori.edge d)).inside
  apply reach_induction (P := fun z => z ∈ B x b → x ∈ reach D S t)
    (fun j => (no j).elim) _ h
  intro i j hi _ ij ih m
  by_cases l : i ∈ B x b
  · exact ih l
  exact ((cut (ori.edge d)).cross m l (ori.edge ij).symm).2 ▸ hi

omit [Fintype W] [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem miss_iff {b : W} : b ∈ missed D S top ↔ b ∈ S ∧ b ∉ reach D S top ∧ b ∉ reach (flip D) S top := by
  simp only [missed,mem_sdiff,mem_union,not_or]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def negativeLeaves (D : W → W → Prop) (S : Finset W) (v : W) :=
  (neg D S v).filter fun x => ∃ y ∈ S, D x y

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem count_inward (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    {X K : Finset W} {r t : W} (rx : r ∈ X) (sub : X ⊆ C) (nt : top ∉ X ∨ top = r)
    (closed : ∀ z ∈ X, z ≠ r → ∀ b ∈ C, T.Adj z b → b ∈ X)
    (km : K ⊆ missed D X r)
    (avoid : ∀ z ∈ reach (flip D) X r, z ≠ t → ∀ b ∈ K, D z b → False) :
    (outLeaves (flip D) (reach (flip D) X r)).card + K.card ≤
      (negativeLeaves D C top).card + (missed D X r).card + 1 + (if t=r then 0 else 1) := by
  classical
  let I := reach (flip D) X r
  let L := outLeaves (flip D) I
  let J := negativeLeaves D C top
  let M := missed D X r
  let F := L \ insert r (insert t J)
  have orient : ∀ ⦃x y⦄, flip D x y → T.Adj x y ∧ ¬flip D y x :=
    fun _ _ a => ⟨ori.reverse.edge a,ori.reverse.no a⟩
  obtain ⟨par,rank,_,arc⟩ := Outward.parent tree orient (reach_outward (D:=flip D) rx)
  have extra : ∀ z ∈ F, ∃ b ∈ M \ K, D z b := by
    intro z hz
    obtain ⟨l,no⟩ := mem_sdiff.mp hz
    simp only [mem_insert, not_or] at no
    obtain ⟨nr,nt',nj⟩ := no
    have zi : z ∈ I := outLeaves_subset l
    have zx := reach_subset zi
    have src := (outLeaves_reach zi).mp l
    obtain ⟨b,bx,zb,bi⟩ : ∃ b ∈ X, D z b ∧ b ∉ I := by
      by_contra! all
      apply nj
      obtain ⟨y,yi,d⟩ := (reach_outward (D:=flip D) rx).incoming z zi nr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨sub zx,?_,?_,?_⟩,y,sub (reach_subset yi),d⟩
      · intro e
        exact nt.elim (fun h => h (e ▸ zx)) (fun h => nr (e.trans h))
      · rintro ⟨b,hb,db⟩
        exact src ⟨b,closed z zx nr b hb (ori.edge db).symm,db⟩
      · intro a ha b hb da db
        have ai := all a (closed z zx nr a ha (ori.edge da)) da
        have bi := all b (closed z zx nr b hb (ori.edge db)) db
        exact ((arc a ai z zi).mp da).2.symm.trans ((arc b bi z zi).mp db).2
    have av : Disjoint I (B z b) := reach_away cut ori.reverse zb zi bi
    have bo : b ∉ reach D X r := by
      intro h
      have zo := cross_reach ori cut zb (disjoint_left.mp av (reach_root rx)) h
      have m := mem_inter.mpr ⟨zo,zi⟩
      rw [reaches_meet tree cut ori rx,mem_singleton] at m
      exact nr m
    have bm : b ∈ M := miss_iff.mpr ⟨bx,bo,bi⟩
    exact ⟨b,mem_sdiff.mpr ⟨bm,fun bk => avoid z zi nt' b bk zb⟩,zb⟩
  have bound : F.card ≤ (M \ K).card := by
    let _ : Nonempty W := ⟨r⟩
    choose! f fm fd using extra
    have inj : Set.InjOn f (↑F : Set W) := by
      intro x hx y hy eq
      have xi : x ∈ I := outLeaves_subset (mem_sdiff.mp hx).1
      have yi : y ∈ I := outLeaves_subset (mem_sdiff.mp hy).1
      have no : f x ∉ I := (miss_iff.mp (show f x ∈ M from (mem_sdiff.mp (fm x hx)).1)).2.2
      have av : Disjoint I (B x (f x)) := reach_away cut ori.reverse (fd x hx) xi no
      have d := fd y hy
      rw [←eq] at d
      have c := cut (ori.edge (fd x hx))
      exact (c.cross c.inside (disjoint_left.mp av yi) (ori.edge d).symm).2.symm
    have eq := card_image_of_injOn inj
    rw [←eq]
    exact card_le_card (image_subset_iff.mpr fm)
  have m : K ⊆ M := km
  rw [card_sdiff_of_subset m] at bound
  have s := card_le_card m
  have h := le_card_sdiff (insert r (insert t J)) L
  have j := card_insert_le r (insert t J)
  have k := card_insert_le t J
  change L.card + K.card ≤ J.card + M.card + 1 + (if t=r then 0 else 1)
  unfold F at bound
  split
  · next e =>
      subst t
      rw [insert_idem] at h bound
      omega
  · omega
end SumnerCut
end
