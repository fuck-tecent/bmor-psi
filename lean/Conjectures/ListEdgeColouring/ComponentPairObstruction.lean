import Mathlib

theorem Conjectures.ListEdgeColouring.ComponentPairObstruction : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Cut : SetE → ℕ → Lists → Prop := fun S k L => ∀ T ⊆ S, ∀ j, 0 < j → j ≤ k → Plain (S \ T) (k-j) → ∀ c, Fits T L c → j < (T.image c).card
    let Reach : SetE → E → E → Prop := fun T => Relation.ReflTransGen (fun e f => e ∈ T ∧ f ∈ T ∧ Adj e f)
    (∀ S k L, Cut S k L → 2 ≤ k → ∀ T ⊆ S, Plain (S \ T) (k-2) → ∀ c a b, a ≠ b → Proper T c → (∀ e ∈ T, c e = a ∨ c e = b) → ∃ e ∈ T, ∃ f ∈ T, Reach T e f ∧ c e ∉ L e ∧ Equiv.swap a b (c f) ∉ L f)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Plain Cut Reach S k L cut hk T st plain c a b ab prop col
  by_contra hnone
  let flip (y : E) : Prop := ∃ x ∈ T, c x ∉ L x ∧ Reach T x y
  let d (y : E) := if flip y then Equiv.swap a b (c y) else c y
  have fits : Fits T L d := by
    constructor
    · intro x hx y hy hxy
      have hyx : Adj y x := by
        obtain ⟨hn,z,hx',hy'⟩ := hxy
        exact ⟨hn.symm, z, hy', hx'⟩
      have iffxy : flip x ↔ flip y := by
        constructor
        · rintro ⟨u,hu,hc,hr⟩
          exact ⟨u,hu,hc,Relation.ReflTransGen.tail hr ⟨hx,hy,hxy⟩⟩
        · rintro ⟨u,hu,hc,hr⟩
          exact ⟨u,hu,hc,Relation.ReflTransGen.tail hr ⟨hy,hx,hyx⟩⟩
      unfold d
      by_cases hf : flip x
      · rw [ite_eq_left hf, ite_eq_left (iffxy.mp hf)]
        exact (Equiv.swap a b).injective.ne (prop x hx y hy hxy)
      · rw [ite_eq_right hf, ite_eq_right (mt iffxy.mpr hf)]
        exact prop x hx y hy hxy
    · intro x hx
      unfold d
      by_cases hf : flip x
      · rw [ite_eq_left hf]
        obtain ⟨u,hu,hc,hr⟩ := hf
        exact Classical.byContradiction fun hn => hnone ⟨u,hu,x,hx,hr,hc,hn⟩
      · rw [ite_eq_right hf]
        exact Classical.byContradiction fun hn => hf ⟨x,hx,hn,Relation.ReflTransGen.refl⟩
  have sub : T.image d ⊆ {a,b} := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    unfold d
    rcases col x hx with ha | hb
    · rw [ha, Equiv.swap_apply_left]
      split <;> simp
    · rw [hb, Equiv.swap_apply_right]
      split <;> simp
  have gap := cut T st 2 (by decide) hk plain d fits
  exact (Nat.not_le_of_lt gap) (by simpa [ab] using Finset.card_le_card sub)

