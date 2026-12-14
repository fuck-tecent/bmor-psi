import Mathlib
import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaDegree
import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaGraph
import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaMax
import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaPerm
import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaRelease
import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaRepair
import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaSide


theorem Conjectures.Erdos.TuzaFourIndependentCenters : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (X : Finset V),
    let T := ((Finset.univ : Finset V).powersetCard 3).filter
      (fun t => t.powersetCard 2 ⊆ E)
    (∀ e ∈ E, e.card = 2) →
    X.card ≤ 4 →
    (∀ e ∈ E, ¬ e ⊆ X) →
    (∀ t ∈ T, (t ∩ X).Nonempty) →
    ∃ (P : Finset (Finset V)) (B : Finset (Finset V)),
      P ⊆ T ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B ⊆ E ∧ (∀ t ∈ T, ∃ e ∈ B, e ⊆ t) ∧
      B.card ≤ 2 * P.card) := by
  classical
  apply Four.graph
  intro V C _ _ _ _ _ E L lim he
  obtain ⟨P,p,hp⟩ := Four.getMax E L he
  have h := Four.release hp
  obtain ⟨W,S,core,ws,hit,le⟩ := Four.side h
  obtain ⟨J,info⟩ := Four.degree h lim W core
  have hw : Four.Zone W E P L p := by
    intro e he' v hv wv
    by_cases ep : e ∈ P
    · left
      refine ⟨ep,?_⟩
      rcases (info v wv).2.2.2.2.2 e ep hv with ⟨bad,all⟩|⟨_,z⟩
      · exact Or.inr ⟨(by simp only [Four.bad, Finset.mem_filter] at bad; exact bad.2.2), fun u hu => (all u hu).1⟩
      · exact Or.inl z
    right
    have other : ∃ u ∈ e, v ≠ u := by
      by_contra! hn
      have ss : e ⊆ {v} := fun u hu => Finset.mem_singleton.mpr (hn u hu).symm
      have cc := Finset.card_le_card ss
      rw [he e he', Finset.card_singleton] at cc
      omega
    obtain ⟨u,hu,vu⟩ := other
    let G : Set V := {x | x ∈ W ∧ J x = J v}
    have free : ∀ x ∈ G, J v ∈ Four.R P L p x ∧ ∃ z ∈ Four.Z P L p x, z ≠ J v := by
      intro x hx
      rw [← hx.2]
      exact ⟨(info x hx.1).2.1, (info x hx.1).2.2.1⟩
    have cross : ∀ f ∈ P, ∀ x ∈ f, x ∈ G → p f ≠ J v → ∀ y ∈ f, y ∈ G := by
      intro f hf x hx gx ne y hy
      rcases (info x gx.1).2.2.2.2.2 f hf hx with ⟨_,all⟩|⟨eq,_⟩
      · exact ⟨(all y hy).1,(all y hy).2.trans gx.2⟩
      · exact (ne (eq.trans gx.2)).elim
    have empty := Four.perm h G (J v) (fun x hx => (info x hx.1).1) free cross
      he' ep hv ⟨wv,rfl⟩ hu vu
    refine ⟨u,hu,?_,empty⟩
    intro wu
    have hm := (info u wu).2.1
    rw [empty] at hm
    exact Finset.notMem_empty _ hm
  obtain ⟨Y,B,cov,bnd⟩ := Four.repair h W S ws hit (by convert! le using 3) hw
  exact ⟨P,Y,B,p,h.hp,h.hok.1,h.hok.2,cov,bnd⟩
