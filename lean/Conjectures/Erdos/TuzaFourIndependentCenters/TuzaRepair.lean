import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaBase
import Conjectures.Erdos.TuzaReleaseCoverPrice
namespace Four
open Finset
open scoped Classical
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {E P : Finset (Finset V)} {L : V → Finset C} {p : Finset V → C}
def Zone (W : Set V) (E P : Finset (Finset V)) (L : V → Finset C) (p : Finset V → C) : Prop :=
  ∀ e ∈ E, ∀ v ∈ e, v ∈ W →
    (e ∈ P ∧ (common (Z P L p) e ∨ (common (R P L p) e ∧ ∀ u ∈ e, u ∈ W))) ∨
    ∃ u ∈ e, u ∉ W ∧ R P L p u = ∅
def Cover (E : Finset (Finset V)) (L : V → Finset C)
    (Y : Finset (Finset V)) (B : Finset (V × C)) : Prop :=
  ∀ e ∈ E, ∀ j : C, (∀ u ∈ e, j ∈ L u) → e ∈ Y ∨ ∃ u ∈ e, (u,j) ∈ B

theorem repair (h : Release E P L p) (W S : Set V)
    (ws : W ⊆ S)
    (hit : ∀ e ∈ bad P L p, (∀ v ∈ e, v ∈ S) → ∃ v ∈ e, v ∈ W)
    (le : (P.filter (fun e => (∀ u ∈ e, u ∉ S) ∧ common (Z P L p) e)).card ≤
      (P.filter (fun e => ∀ u ∈ e, u ∈ S ∧ p e ∈ R P L p u)).card)
    (hw : Zone W E P L p) :
    ∃ (Y : Finset (Finset V)) (B : Finset (V × C)), Cover E L Y B ∧
      B.card + Y.card ≤ 2 * P.card := by
  classical
  let A := P.filter (fun e => (∀ u ∈ e, u ∉ S) ∧ common (Z P L p) e)
  let D := P.filter (fun e => ∀ u ∈ e, u ∈ S ∧ p e ∈ R P L p u)
  let F := P.filter (fun e => (∀ u ∈ e, u ∈ S ∧ p e ∉ R P L p u) ∧ common (R P L p) e)
  let Q := fun u => if u ∈ S then R P L p u else Z P L p u
  let Y := E.filter (common Q)
  let B := (E.biUnion id).biUnion (fun u => (L u \ Q u).image (fun j => (u,j)))
  obtain ⟨_, cov, eq⟩ := Conjectures.Erdos.TuzaReleaseCoverPrice E P L (R P L p) p S
    h.he h.hp h.hok.1 h.hok.2 h.sub h.meet h.rel
  change Cover E L Y B at cov
  change B.card + Y.card + D.card = 2 * P.card + A.card + F.card at eq
  change A.card ≤ D.card at le
  have mem (e : Finset V) (he : e ∈ E) (u : V) (hu : u ∈ e)
      (j : C) (hj : j ∈ L u) (hj' : j ∉ Q u) : (u,j) ∈ B :=
    mem_biUnion.mpr ⟨u,mem_biUnion.mpr ⟨e,he,hu⟩,
      mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,hj'⟩,rfl⟩⟩
  have sub (u : V) : Z P L p u ⊆ Q u ∧ Q u ⊆ R P L p u := by
    dsimp [Q]
    split
    · exact ⟨(h.sub u).1,Subset.rfl⟩
    · exact ⟨Subset.rfl,(h.sub u).1⟩
  refine ⟨Y,B.filter (fun x => x.1 ∉ W),?_,?_⟩
  · intro e he j hj
    by_cases has : ∃ v ∈ e, v ∈ W
    · obtain ⟨v,hv,vw⟩ := has
      rcases hw e he v hv vw with ⟨_,hz | ⟨⟨z,hz⟩,all⟩⟩ | ⟨u,hu,uw,empty⟩
      · obtain ⟨z,hz⟩ := hz
        exact Or.inl (mem_filter.mpr ⟨he,z,fun u hu => (sub u).1 (hz u hu)⟩)
      · exact Or.inl (mem_filter.mpr ⟨he,z,fun u hu => by
          simpa [Q,ws (all u hu)] using hz u hu⟩)
      · exact Or.inr ⟨u,hu,mem_filter.mpr ⟨mem e he u hu j (hj u hu)
          (fun hh => by simpa [empty] using (sub u).2 hh),uw⟩⟩
    · rcases cov e he j hj with hy|⟨u,hu,hb⟩
      · exact Or.inl hy
      · exact Or.inr ⟨u,hu,mem_filter.mpr ⟨hb,fun hw' => has ⟨u,hu,hw'⟩⟩⟩
  · have sel : ∀ e ∈ F, ∃ v ∈ e, v ∈ W := by
      intro e he
      obtain ⟨hp,he',hc⟩ := mem_filter.mp he
      exact hit e (mem_filter.mpr ⟨hp,(fun u hu => (he' u hu).2),hc⟩) (fun u hu => (he' u hu).1)
    by_cases nv : Nonempty V
    case neg =>
      have emp : F = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => nv ⟨(sel e he).choose⟩
      have cc := card_filter_le B (fun x => x.1 ∉ W)
      rw [emp,card_empty] at eq
      omega
    choose! v hv vw using sel
    have cost : F.card ≤ (B.filter (fun x => x.1 ∈ W)).card := by
      refine card_le_card_of_injOn (fun e => (v e,p e)) ?_ ?_
      · intro e he
        obtain ⟨hp,he',_⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem e (h.hp hp) (v e) (hv e he) _ (h.hok.1 e hp _ (hv e he))
          (fun hh => (he' _ (hv e he)).2 ((sub _).2 hh)),vw e he⟩
      · intro e he f hf eq'
        obtain ⟨hvf,hpf⟩ := Prod.mk.inj eq'
        exact h.hok.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1 (v e)
          (hv e he) (hvf.symm ▸ hv f hf) hpf
    have card := card_filter_add_card_filter_not (s:=B) (fun x => x.1 ∈ W)
    omega
end Four
