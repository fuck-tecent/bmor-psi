import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs

theorem Conjectures.ListEdgeColouring.SimpleDegreeFiveConditionalEliminator : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Simple : SetE → Prop := fun S => ∀ e ∈ S, (Par S e).card = 1
    (Loop →
      (∀ (S : SetE) (L : Lists), Simple S → DegBound S 5 → Exact S 6 L → Sol S L) →
      (∀ (S : SetE) (k : ℕ) (L : Lists), Simple S → DegBound S 5 → 6 ≤ k → Exact S k L → Sol S L) ∧
      (∀ (S : SetE) (L : Lists), Simple S → DegBound S 6 → Plain S 6 → Exact S 8 L → Sol S L))) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Star DegBound Par Simple _ hsix
  have shrink (S : SetE) (L : Lists) (hs : Simple S) (hd : DegBound S 5)
      (hl : ∀ e ∈ S, 6 ≤ (L e).card) : Sol S L := by
    have q : ∀ e : E, ∃ D : Finset ℕ, e ∈ S → D ⊆ L e ∧ D.card = 6 := by
      intro e
      by_cases he : e ∈ S
      · obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq (hl e he)
        exact ⟨D, fun _ => ⟨hD, hc⟩⟩
      · exact ⟨∅, fun h => (he h).elim⟩
    obtain ⟨Q,hQ⟩ := Classical.axiomOfChoice q
    obtain ⟨c, hp, hc⟩ := hsix S Q hs hd (fun e he => (hQ e he).2)
    exact ⟨c, hp, fun e he => (hQ e he).1 (hc e he)⟩
  constructor
  · intro S k L hs hd hk hex
    exact shrink S L hs hd (fun e he => (hex e he).symm ▸ hk)
  intro S L hs _ hp hL
  obtain ⟨c, hc, hn⟩ := hp
  rcases Finset.eq_empty_or_nonempty S with hS | ⟨e₀, he₀⟩
  · subst S
    exact ⟨c, hc, fun e he => (Finset.notMem_empty e he).elim⟩
  -- Remove one entire colour class. At each vertex, remaining
  -- incident edges inject into the other five colours.
  let p := c e₀
  let M := S.filter (fun e => c e = p)
  let R := S.filter (fun e => c e ≠ p)
  have hM (e : E) : e ∈ M ↔ e ∈ S ∧ c e = p := Finset.mem_filter
  have hR (e : E) : e ∈ R ↔ e ∈ S ∧ c e ≠ p := Finset.mem_filter
  have inject {e f : E} (he : e ∈ S) (hf : f ∈ S)
      {v : V} (hv : v ∈ ends e) (hw : v ∈ ends f) (h : c e = c f) : e = f := by
    by_contra hne
    exact hc e he f hf ⟨hne, v, hv, hw⟩ h
  have hdeg : DegBound R 5 := by
    intro v
    have hp : p ∈ S.image c := Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩
    apply le_trans (b := ((S.image c).erase p).card)
    · apply Finset.card_le_card_of_injOn c
      · intro e he
        obtain ⟨hS, hne⟩ := (hR e).mp (Finset.mem_filter.mp he).1
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨e,hS,rfl⟩⟩
      · intro e he f hf h
        obtain ⟨he', hv⟩ := Finset.mem_filter.mp he
        obtain ⟨hf', hw⟩ := Finset.mem_filter.mp hf
        exact inject ((hR e).mp he').1 ((hR f).mp hf').1 hv hw h
    · rw [Finset.card_erase_of_mem hp]
      exact Nat.sub_le_sub_right hn 1
  have hsimple : Simple R := by
    intro e he
    apply le_antisymm
    · apply le_trans (b := (Par S e).card)
      · apply Finset.card_le_card
        intro f hf
        obtain ⟨hf', hh⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨((hR f).mp hf').1, hh⟩
      · exact (hs e ((hR e).mp he).1).le
    · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he,rfl⟩⟩
  have matching (v : V) : (Star M v).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨he', hv⟩ := Finset.mem_filter.mp he
    obtain ⟨hf', hw⟩ := Finset.mem_filter.mp hf
    obtain ⟨heS, hep⟩ := (hM e).mp he'
    obtain ⟨hfS, hfp⟩ := (hM f).mp hf'
    exact inject heS hfS hv hw (hep.trans hfp.symm)
  -- Give each matching edge any available colour.
  have pick : ∀ e : E, ∃ i : ℕ, e ∈ M → i ∈ L e := by
    intro e
    by_cases he : e ∈ M
    · have pos : 0 < (L e).card := by rw [hL e ((hM e).mp he).1]; decide
      obtain ⟨i, hi⟩ := Finset.card_pos.mp pos
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (he h).elim⟩
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice pick
  let banned (a : Sym2 V) := (M.filter (fun e => ∃ v, v ∈ a ∧ v ∈ ends e)).image d
  have ban (a : Sym2 V) {f : E} (hf : f ∈ M)
      {v : V} (hv : v ∈ a) (hw : v ∈ ends f) : d f ∈ banned a :=
    Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf,v,hv,hw⟩,rfl⟩
  have small (a : Sym2 V) : (banned a).card ≤ 2 := by
    induction a using Sym2.inductionOn with
    | _ x y =>
      apply le_trans Finset.card_image_le
      apply le_trans (b := (Star M x ∪ Star M y).card)
      · apply Finset.card_le_card
        intro f hf
        obtain ⟨hfm,v,hv,hw⟩ := Finset.mem_filter.mp hf
        apply Finset.mem_union.mpr
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Or.inl (Finset.mem_filter.mpr ⟨hfm,hw⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hfm,hw⟩)
      · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (matching x) (matching y))
  let Q : Lists := fun e => L e \ banned (ends e)
  have hq (e : E) (he : e ∈ R) : 6 ≤ (Q e).card := by
    refine le_trans ?_ (Finset.le_card_sdiff (banned (ends e)) (L e))
    rw [hL e ((hR e).mp he).1]
    exact Nat.sub_le_sub_left (small (ends e)) 8
  obtain ⟨g, hg, hqg⟩ := shrink R Q hsimple hdeg hq
  refine ⟨fun e => if c e = p then d e else g e, ?_, ?_⟩
  · intro e he f hf hadj
    obtain ⟨hne,v,hv,hw⟩ := hadj
    dsimp
    split <;> split
    · rename_i h1 h2
      exact (hne (inject he hf hv hw (h1.trans h2.symm))).elim
    · rename_i h1 h2
      intro h
      have hB := ban (ends f) ((hM e).mpr ⟨he,h1⟩) hw hv
      exact (Finset.mem_sdiff.mp (hqg f ((hR f).mpr ⟨hf,h2⟩))).2 (h ▸ hB)
    · rename_i h1 h2
      intro h
      have hB := ban (ends e) ((hM f).mpr ⟨hf,h2⟩) hv hw
      exact (Finset.mem_sdiff.mp (hqg e ((hR e).mpr ⟨he,h1⟩))).2 (h.symm ▸ hB)
    · rename_i h1 h2
      exact hg e ((hR e).mpr ⟨he,h1⟩) f ((hR f).mpr ⟨hf,h2⟩) ⟨hne,v,hv,hw⟩
  · intro e he
    dsimp
    split
    · rename_i h
      exact hd e ((hM e).mpr ⟨he,h⟩)
    · rename_i h
      exact (Finset.mem_sdiff.mp (hqg e ((hR e).mpr ⟨he,h⟩))).1
