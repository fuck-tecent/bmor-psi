import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases

open Finset SimpleGraph

namespace Wall399

abbrev V := Fin 13

-- A six-clique, three pairs of outer vertices with private spokes to
-- the clique, and a single leaf at 0.
def adj (x y : V) : Prop :=
  x ≠ y ∧ ((x.val < 6 ∧ y.val < 6) ∨
    (6 ≤ x.val ∧ 6 ≤ y.val ∧ x.val / 2 = y.val / 2) ∨
    (x.val < 6 ∧ y.val = x.val + 6) ∨ (y.val < 6 ∧ x.val = y.val + 6) ∨
    (x = 12 ∧ y = 0) ∨ (y = 12 ∧ x = 0))

def G : SimpleGraph V where
  Adj := adj
  symm := ⟨by
    rintro x y ⟨hne,h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | h | h | h | h
    · exact .inl h.symm
    · exact .inr (.inl ⟨h.2.1,h.1,h.2.2.symm⟩)
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance : DecidableRel G.Adj := fun x y => by change Decidable (adj x y); unfold adj; infer_instance

lemma conn : G.Connected := by
  have paths : ∀ x : V, x = 0 ∨ G.Adj x 0 ∨ ∃ y, G.Adj x y ∧ G.Adj y 0 := by decide +kernel
  have reach (x : V) : G.Reachable x 0 := by
    rcases paths x with rfl | h | ⟨y,h,k⟩
    · exact Reachable.rfl
    · exact h.reachable
    · exact h.reachable.trans k.reachable
  exact (connected_iff G).mpr ⟨fun x y => (reach x).trans (reach y).symm, inferInstance⟩

-- Each spoke is one class. The leaf makes a seventh class.
def label (v : V) : ℕ := if v.val < 6 then v.val else v.val - 6

lemma witnesses : ∀ i : Fin 7, ∃ v u : V, label v = i.val ∧
    ∀ w, G.Adj v w → label w = i.val ∨ w = u := by
  decide +kernel

lemma lower (D : Finset V) (h : ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card) :
    7 ≤ D.card := by
  have hs : range 7 ⊆ D.image label := by
    intro i hi
    obtain ⟨v,u,hv,hu⟩ := witnesses ⟨i,mem_range.mp hi⟩
    by_contra hn
    have hd := h v (fun hv' => hn (mem_image.mpr ⟨v,hv',hv⟩))
    have ht : D.filter (G.Adj v) ⊆ ({u} : Finset V) := by
      intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      rcases hu w he with hlabel | rfl
      · exact (hn (mem_image.mpr ⟨w,hw,hlabel⟩)).elim
      · exact mem_singleton_self _
    have := hd.trans (card_le_card ht)
    simp at this
  exact (show 7 ≤ (D.image label).card by simpa using card_le_card hs).trans card_image_le

lemma spread : ∀ v : V, v ≠ 12 → ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  decide +kernel

lemma local_lower (v : V) (hv : v ≠ 12) : 2 ≤ (G.induce (G.neighborSet v)).indepNum := by
  obtain ⟨a,b,ha,hb,hne,hn⟩ := spread v hv
  let x : G.neighborSet v := ⟨a,ha⟩
  let y : G.neighborSet v := ⟨b,hb⟩
  have hxy : x ≠ y := fun eq => hne (congrArg Subtype.val eq)
  have hna : ¬ (G.induce (G.neighborSet v)).Adj x y := hn
  have hi : (G.induce (G.neighborSet v)).IsIndepSet (↑({x,y} : Finset (G.neighborSet v))) := by
    intro p hp q hq hpq
    simp only [mem_coe, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hpq rfl).elim
    · exact hna
    · exact fun h => hna h.symm
    · exact (hpq rfl).elim
  simpa [hxy] using hi.card_le_indepNum

lemma local_upper : (G.induce (G.neighborSet 12)).indepNum ≤ 1 := by
  obtain ⟨s,hs⟩ := (G.induce (G.neighborSet 12)).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  have unique : ∀ x : V, G.Adj 12 x → x = 0 := by decide +kernel
  exact card_le_one.mpr fun x _ y _ => Subtype.ext ((unique x x.property).trans (unique y y.property).symm)

noncomputable def minimizers {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) : Finset U := by
  classical
  exact univ.filter (fun v => ∀ w, (H.induce (H.neighborSet v)).indepNum ≤
    (H.induce (H.neighborSet w)).indepNum)

lemma min_le {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    {v : U} (hv : v ∈ minimizers H) (w : U) :
    (H.induce (H.neighborSet v)).indepNum ≤ (H.induce (H.neighborSet w)).indepNum :=
  (mem_filter.mp hv).2 w

lemma few : (minimizers G).card ≤ 1 := by
  have sub : minimizers G ⊆ ({12} : Finset V) := by
    intro v hv
    rw [mem_singleton]
    by_contra h
    have hmin := min_le G hv 12
    exact (by decide : ¬ (2 : ℕ) ≤ 1) ((local_lower v h).trans (hmin.trans local_upper))
  simpa using card_le_card sub

def wp {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] : ℕ :=
  (range (Fintype.card U + 1)).sup (fun k =>
    if k ≤ (univ.filter (fun v => k + H.degree v ≤ Fintype.card U)).card then k else 0)

set_option maxHeartbeats 3000000 in
lemma wp_value : wp G = 7 := by decide +kernel

lemma clash (g w m : ℕ) (h : 3*g ≤ 2*w + 6*m) (hl : 7 ≤ g)
    (hw : w = 7) (hm : m ≤ 1) : False := by omega

lemma impossible {U : Type} [Fintype U] [DecidableEq U] (K : SimpleGraph U) [DecidableRel K.Adj]
    (hc : K.Connected) (hn : 2 < Fintype.card U)
    (low : ∀ D : Finset U, (∀ v : U, v ∉ D → 2 ≤ (D.filter (K.Adj v)).card) → 7 ≤ D.card)
    (hw : wp K = 7)
    (hm : (minimizers K).card ≤ 1)
    (H : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V → 
      let γ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
      let h := fun v : V => (G.induce (G.neighborSet v)).indepNum
      let n := Fintype.card V
      let W := (Finset.range (n+1)).sup (fun k =>
        if k ≤ (Finset.univ.filter (fun v => k + G.degree v ≤ n)).card then k else 0)
      let M := Finset.univ.filter (fun v => ∀ w, h v ≤ h w)
      3*γ ≤ 2*W + 6*M.card)) : False := by
  have h := H U K hc hn
  let S := {k : ℕ | ∃ D : Finset U, D.card = k ∧
      ∀ v : U, v ∉ D → 2 ≤ (D.filter (K.Adj v)).card}
  have hS : S.Nonempty := ⟨_,univ,rfl,by simp⟩
  obtain ⟨D,hd,hD⟩ := Nat.sInf_mem hS
  have hlow : 7 ≤ sInf S := (low D hD).trans_eq hd
  exact clash (sInf S) (wp K) (minimizers K).card h hlow hw hm

end Wall399

open Wall399

theorem Conjectures.Cuts.Refute1d27d9e42f55db764cf5c144 : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V → 
      let γ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
      let h := fun v : V => (G.induce (G.neighborSet v)).indepNum
      let n := Fintype.card V
      let W := (Finset.range (n+1)).sup (fun k =>
        if k ≤ (Finset.univ.filter (fun v => k + G.degree v ≤ n)).card then k else 0)
      let M := Finset.univ.filter (fun v => ∀ w, h v ≤ h w)
      3*γ ≤ 2*W + 6*M.card) := by
  intro H
  exact @impossible V _ _ G _ conn (by decide) lower wp_value few H
