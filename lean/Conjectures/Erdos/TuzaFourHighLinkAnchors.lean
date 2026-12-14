import Mathlib
import Conjectures.Erdos.TuzaAnchorDoubleSubdivision
import Conjectures.Erdos.TuzaSeparatedCycleAnchors
import Conjectures.Erdos.TuzaLowTripleShortcut
import Conjectures.Erdos.TuzaShortForestMatchingCover

open Finset

theorem Conjectures.Erdos.TuzaFourHighLinkAnchors : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)),
    let supp := fun F : Finset (Finset V) => F.biUnion (fun e => e)
    let deg := fun (F : Finset (Finset V)) (x : V) => (F.filter (fun e => x ∈ e)).card
    let high := fun F : Finset (Finset V) => (supp F).filter (fun x => 3 ≤ deg F x)
    let cert := fun (L M : Finset (Finset V)) (C : Finset V) =>
      M.Nonempty ∧ M ⊆ L ∧ C ⊆ supp L ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ L \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty)
    E.Nonempty → (∀ e ∈ E, e.card = 2) → (∀ x ∈ supp E, 2 ≤ deg E x) →
    (high E).card ≤ 4 →
    ∃ (M : Finset (Finset V)) (C : Finset V), cert E M C) := by
  classical
  intro V _ _ E supp deg high cert
  induction E using (measure (fun G : Finset (Finset V) => G.card)).wf.induction with
  | h E ih =>
    intro ne pair mind bound
    -- A subgraph without a leaf gives the cycle certificate directly.
    by_cases forest : ∀ D : Finset (Finset V), D ⊆ E → D.Nonempty →
        (∀ e ∈ D, ¬ e ⊆ high E) → ∃ x ∈ supp D, deg D x = 1
    case neg =>
      push Not at forest
      obtain ⟨D,sub,non,low,noLeaf⟩ := forest
      have two (x) (hx : x ∈ supp D) : 2 ≤ deg D x := by
        obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
        have pos : 0 < deg D x := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hxe⟩⟩
        have := noLeaf x (mem_biUnion.mpr ⟨e,he,hxe⟩)
        omega
      obtain ⟨M,C,ok,_⟩ := Conjectures.Erdos.TuzaSeparatedCycleAnchors E D pair sub non two low
      exact ⟨M,C,ok⟩
    -- A short forest admits the stronger cover of every unmatched edge.
    by_cases short : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
        Disjoint e (high E) → Disjoint f (high E) → Disjoint e f
    · obtain ⟨M,C,hn,hm,hc,sz,mat,cover⟩ :=
        Conjectures.Erdos.TuzaShortForestMatchingCover E ⟨ne,pair,mind,forest⟩ bound short
      exact ⟨M,C,hn,hm,hc,sz,mat,fun e he _ => cover e he⟩
    -- Replace a path by one edge, apply induction, then restore both vertices.
    push Not at short
    obtain ⟨e,he,f,hf,nef,de,df,meet⟩ := short
    obtain ⟨x,a,b,y,distinct,xa,ab,by',_,absent,hF⟩ :=
      Conjectures.Erdos.TuzaLowTripleShortcut E ⟨ne,pair,mind,forest⟩
        ⟨e,he,f,hf,nef,not_disjoint_iff_nonempty_inter.mp meet,de,df⟩
    let path : Finset (Finset V) := {{x,a},{a,b},{b,y}}
    let F : Finset (Finset V) := insert {x,y} (E \ path)
    obtain ⟨⟨fne,fpair,fmind,_⟩,same,smaller,fa,fb⟩ := hF
    have cardF : F.card + 2 = E.card := smaller
    have highF : high F = high E := same
    obtain ⟨M,C,ok⟩ := ih F (show F.card < E.card by omega) fne fpair fmind
      (by rw [highF]; exact bound)
    have restore : F.erase {x,y} ∪ path = E := by
      have hnot : ({x,y} : Finset V) ∉ E \ path := fun hm => absent (mem_sdiff.mp hm).1
      have hp : path ⊆ E :=
        insert_subset xa (insert_subset ab (singleton_subset_iff.mpr by'))
      unfold F
      rw [erase_insert hnot,sdiff_union_of_subset hp]
    have reorder : ({x,y,a,b} : Finset V) = {x,a,b,y} := by
      ext w
      simp only [mem_insert,mem_singleton]
      tauto
    obtain ⟨M',C',lifted,_⟩ :=
      Conjectures.Erdos.TuzaAnchorDoubleSubdivision F M C x y a b
        fpair (mem_insert_self _ _) (by rw [reorder]; exact distinct) fa fb ok
    change cert (F.erase {x,y} ∪ path) M' C' at lifted
    rw [restore] at lifted
    exact ⟨M',C',lifted⟩
