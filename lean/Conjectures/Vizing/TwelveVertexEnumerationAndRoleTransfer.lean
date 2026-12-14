import Mathlib
import Conjectures.Vizing.PrefixExtensionWitnessesForCriticalGraphs
import Conjectures.Vizing.FiniteRoleChecksForFourLabels
import Conjectures.Vizing.UniformLabelTablesOnCartesianProducts

/- Import the enumeration and role check results of woainiaki13 and
the product theorem of yiffyi. The new reduction below first enlarges the
graph on a fixed vertex set and only then transports the product set. -/
open Finset
namespace TwelveTransfer

variable {V U W : Type}

def Dom (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ v, ∃ u ∈ X, u = v ∨ G.Adj u v

lemma forward {G : SimpleGraph V} {F : SimpleGraph U} (e : V ≃ U)
    (he : ∀ v w, G.Adj v w → F.Adj (e v) (e w))
    (X : Finset V) [DecidableEq U] (h : Dom G X) :
    Dom F (X.image e) := by
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  obtain ⟨u,hu,hr⟩ := h w
  exact ⟨e u,mem_image_of_mem e hu,hr.imp (congrArg e) (he u w)⟩

/-- A single new edge can repair at most one uncovered endpoint.
If the first endpoint belongs to the set, insert the second one.
Otherwise the only possibly uncovered endpoint is the first one. -/
lemma undo_edge (G : SimpleGraph V) (a b : V) (X : Finset V)
    (hX : Dom (G ⊔ SimpleGraph.edge a b) X) :
    ∃ Y, Dom G Y ∧ Y.card ≤ X.card + 1 := by
  classical
  let c := if a ∈ X then b else a
  refine ⟨insert c X,?_,card_insert_le _ _⟩
  intro w
  obtain ⟨u,hu,h⟩ := hX w
  have regular (h : u = w ∨ G.Adj u w) : ∃ y ∈ insert c X, y = w ∨ G.Adj y w :=
    ⟨u,mem_insert_of_mem hu,h⟩
  have extra (hc : c = w) : ∃ y ∈ insert c X, y = w ∨ G.Adj y w :=
    ⟨c,mem_insert_self _ _,Or.inl hc⟩
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
  rcases h with h|h|⟨h|h,-⟩
  · exact regular (.inl h)
  · exact regular (.inr h)
  · have ha : a ∈ X := h.1 ▸ hu
    exact extra ((ite_eq_left ha).trans h.2.symm)
  · by_cases ha : a ∈ X
    · exact ⟨a,mem_insert_of_mem ha,.inl h.2.symm⟩
    · exact extra ((ite_eq_right ha).trans h.2.symm)

/-- Maximal supergraph with a prescribed lower bound, for any finite
vertex set and every positive domination number. -/
lemma complete [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (hG : IsLeast {k : ℕ | ∃ X, Dom G X ∧ X.card = k} (r+1)) :
    ∃ F : SimpleGraph V, G ≤ F ∧
      IsLeast {k : ℕ | ∃ X, Dom F X ∧ X.card = k} (r+1) ∧
      ∀ u v, u ≠ v → ¬ F.Adj u v →
        ∃ X, X.card = r ∧ Dom (F ⊔ SimpleGraph.edge u v) X := by
  classical
  let family : Set (SimpleGraph V) := {F | G ≤ F ∧ ∀ X, Dom F X → r+1 ≤ X.card}
  have hg : G ∈ family := ⟨le_rfl,fun X hX => hG.2 ⟨X,hX,rfl⟩⟩
  obtain ⟨F,hF,hmax⟩ := family.toFinite.exists_maximal ⟨G,hg⟩
  refine ⟨F,hF.1,⟨?_,?_⟩,?_⟩
  · obtain ⟨X,hX,hc⟩ := hG.1
    refine ⟨X,?_,hc⟩
    intro v
    obtain ⟨u,hu,h⟩ := hX v
    exact ⟨u,hu,h.imp_right (SimpleGraph.le_iff_adj.mp hF.1 u v)⟩
  · rintro _ ⟨X,hX,rfl⟩
    exact hF.2 X hX
  · intro u v huv hnon
    let F' := F ⊔ SimpleGraph.edge u v
    have hle : F ≤ F' := le_sup_left
    have hsmall : ∃ X, Dom F' X ∧ X.card < r+1 := by
      by_contra! h
      have hm : F' ∈ family := ⟨hF.1.trans hle,h⟩
      apply hnon
      apply SimpleGraph.le_iff_adj.mp (hmax hm hle)
      exact (SimpleGraph.sup_adj _ _ _ _).mpr (.inr
        ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,huv⟩))
    obtain ⟨X,hX,hc⟩ := hsmall
    obtain ⟨Y,hY,hYX⟩ := undo_edge F u v X hX
    have hy := hF.2 Y hY
    exact ⟨X,by omega,hX⟩

lemma transfer_product (G : SimpleGraph V) (F : SimpleGraph U)
    (e : V ≃ U) (he : ∀ v w, G.Adj v w → F.Adj (e v) (e w))
    (H : SimpleGraph W) (D : Finset (V × W))
    (hd : Dom (G.boxProd H) D) :
    ∃ D' : Finset (U × W), Dom (F.boxProd H) D' ∧ D'.card ≤ D.card := by
  classical
  let f := e.prodCongr (Equiv.refl W)
  refine ⟨D.image f,forward f ?_ D hd,card_image_le⟩
  intro x y h
  apply SimpleGraph.boxProd_adj.mpr
  rcases SimpleGraph.boxProd_adj.mp h with h | h
  · exact Or.inl ⟨he _ _ h.1,h.2⟩
  · exact Or.inr ⟨h.1,congrArg e h.2⟩

end TwelveTransfer
open TwelveTransfer
open Conjectures.Vizing

set_option maxHeartbeats 2200000 in
theorem Conjectures.Vizing.TwelveVertexEnumerationAndRoleTransfer : (by
  classical
  exact
    let n := 12
    let dom {m : ℕ} (G : SimpleGraph (Fin m)) (X : Finset (Fin m)) :=
      ∀ v, ∃ u ∈ X, u = v ∨ G.Adj u v
    let iso {m : ℕ} (G H : SimpleGraph (Fin m)) :=
      ∃ e : Equiv.Perm (Fin m), ∀ u v, (G.Adj u v ↔ H.Adj (e u) (e v))
    let good {m : ℕ} (G : SimpleGraph (Fin m)) :=
      (∀ v, (Finset.univ.filter (G.Adj v)).card ≤ n-4) ∧
      (∀ X, dom G X → 4 ≤ X.card + (n-m))
    let four (G : SimpleGraph (Fin n)) :=
      IsLeast {k : ℕ | ∃ X, dom G X ∧ X.card = k} 4
    let triple (G : SimpleGraph (Fin n)) (u v : Fin n) :=
      ∃ X : Finset (Fin n), X.card = 3 ∧ dom (G ⊔ SimpleGraph.edge u v) X
    let target (G : SimpleGraph (Fin n)) :=
      four G ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → triple G u v
    let V := Fin n
    let Λ := Fin 4
    let Node := Finset Λ × Finset Λ
    let Row := List V × Finset Λ × List Node × List (Λ × Λ)
    let passed (G : SimpleGraph V) [DecidableRel G.Adj] (T : Λ → Finset V) (raw : List Row) :=
      let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
      let covers (X T : Finset V) := ∀ v ∈ T, covered X v
      let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
      let recv (X T : Finset V) := hit X T ∨ covers X T
      let agrees (R O R' O' : Finset Λ) :=
        (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
        (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
        (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)
      let fee (S : Finset Λ) (B : Finset (Finset Λ × Finset Λ)) :=
        S.card + ∑ b ∈ B, (b.1.card - 1)
      let small := (Finset.univ : Finset (Finset V)).filter fun X => X.card ≤ 3
      let key (r : Row) := r.1.toFinset
      let shape :=
        (∀ i, (T i).Nonempty) ∧ (raw.map key).Nodup ∧ (raw.map key).toFinset = small ∧
        (∀ r ∈ raw, r.1.Nodup ∧ r.2.2.1.Nodup ∧ r.2.2.2.Nodup)
      let matchesRow (X : Finset V) := raw.toFinset.filter fun r => key r = X
      let S (X : Finset V) : Finset Λ :=
        if X ∈ small then (matchesRow X).biUnion fun r => r.2.1 else Finset.univ
      let B (X : Finset V) : Finset Node :=
        if X ∈ small then (matchesRow X).biUnion fun r => r.2.2.1.toFinset else ∅
      let E (X : Finset V) : Finset (Λ × Λ) :=
        if X ∈ small then (matchesRow X).biUnion fun r => r.2.2.2.toFinset.image Prod.swap else ∅
      let mask (X : Finset V) (bad : Finset (Finset V)) :=
        ((Finset.univ.filter fun v => ¬ covered X v) \ bad.biUnion id).Nonempty
      let checkRow (X : Finset V) :=
        (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
          (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
        (∀ e ∈ E X, e.1 ≠ e.2 ∧ e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
        (∀ i, recv X (T i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
        (∀ i, hit X (T i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
        fee (S X) (B X) ≤ X.card ∧
        (∀ b ∈ B X, mask X (small.filter fun Y =>
          ¬ ((∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2))) ∧
        (∀ e ∈ E X, e.1 ∈ S X ∧ mask X (small.filter fun Y =>
          ¬ (e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1))) ∧
        (∀ b ∈ B X, ∃ rank : Λ → Fin 4, ∀ e ∈ small.biUnion E,
          e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2)
      decide (shape ∧ ∀ X ∈ small, checkRow X)
    ∀ (R : (m : ℕ) → Finset (SimpleGraph (Fin m))) (out : List (SimpleGraph (Fin n))),
    (⊥ : SimpleGraph (Fin 0)) ∈ R 0 →
    (∀ m, m < n → ∀ G ∈ R m, ∀ H : SimpleGraph (Fin (m+1)),
      (∀ i j : Fin m, H.Adj i.castSucc j.castSucc ↔ G.Adj i j) →
      good H → ∃ K ∈ R (m+1), iso H K) →
    (∀ i, out.get i ∈ R n ∧ target (out.get i)) →
    (∀ G ∈ R n, target G → ∃ i, iso G (out.get i)) →
    (∀ i, ∃ T raw, passed (out.get i) T raw = true) →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = 12 →
    let minD (F : SimpleGraph V) (T : Finset V) (n : ℕ) :=
      IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ F.Adj u v} n
    minD G Finset.univ 4 →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (D : Finset (V × W)),
    let domH (Q : Finset W) := ∀ y : W, ∃ z ∈ Q, z = y ∨ H.Adj z y
    (∀ z : V × W, ∃ u ∈ D, u = z ∨ (G.boxProd H).Adj u z) →
    ∀ h : ℕ, IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ domH Q} h →
    4 * h ≤ D.card) := by
  classical
  intro n dom iso good four triple target V₀ Λ Node Row passed R out h0 hstep hout hend hcheck
    V _ G hcard minD hmin W _ H D domH hD h hh
  let e : V ≃ Fin 12 := Fintype.equivFinOfCardEq hcard
  let A := G.comap e.symm
  have embed (x y : V) (h : G.Adj x y) : A.Adj (e x) (e y) := by
    exact SimpleGraph.comap_adj.mpr (by simpa using h)
  have ha : IsLeast {k : ℕ | ∃ X, Dom A X ∧ X.card = k} (3+1) := by
    constructor
    · obtain ⟨X,hc,hx⟩ := hmin.1
      exact ⟨X.image e, forward e embed X (fun v => hx v (mem_univ v)),
        (card_image_of_injective X e.injective).trans hc⟩
    · rintro k ⟨X,hx,rfl⟩
      have hs : Dom G (X.image e.symm) :=
        forward e.symm (fun _ _ h => SimpleGraph.comap_adj.mp h) X hx
      exact le_trans (hmin.2 ⟨_,rfl,fun v _ => hs v⟩) card_image_le
  obtain ⟨F,hAF,h4,hcr⟩ := TwelveTransfer.complete A 3 ha
  have all := ((PrefixExtensionWitnessesForCriticalGraphs 12 (by decide)).2
    R out h0 hstep hout hend).1
  obtain ⟨i,a,hadj⟩ := all F ⟨h4,hcr⟩
  obtain ⟨T,raw,hpass⟩ := hcheck i
  have ok := (FiniteRoleChecksForFourLabels 12 (out.get i) T raw).1.mp hpass
  have rel (v w : V) (hv : G.Adj v w) :
      (out.get i).Adj ((e.trans a) v) ((e.trans a) w) :=
    (hadj _ _).mp (SimpleGraph.le_iff_adj.mp hAF _ _ (embed _ _ hv))
  obtain ⟨D',hd',hle⟩ := transfer_product G (out.get i) (e.trans a) rel H D hD
  have bound := (UniformLabelTablesOnCartesianProducts (Fin 12) (out.get i)
    (Fin 4) T 1 _ _ _ (by decide) ok.1.1 ok.2 W H D' hd').2 h hh
  exact le_trans (by simpa only [Fintype.card_fin,one_mul] using bound : 4*h ≤ D'.card) hle
