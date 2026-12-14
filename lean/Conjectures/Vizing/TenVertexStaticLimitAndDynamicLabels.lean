import Conjectures.Vizing.UniformLabelTablesOnCartesianProducts
import Conjectures.Vizing.TenVertexStaticLimitAndDynamicLabels.Upper
import Conjectures.Vizing.TenVertexStaticLimitAndDynamicLabels.Dynamic
import Conjectures.Vizing.TenVertexStaticLimitAndDynamicLabels.Static

open VizingTen Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1300000 in

theorem Conjectures.Vizing.TenVertexStaticLimitAndDynamicLabels : (by
  classical
  exact
    let V := Fin 10
    let Λ := Fin 4
    let arcs : Finset (V × V) := {(0,1),(1,5),(2,5),(3,6),(4,7),(2,8),(3,8),(4,8),
      (2,9),(3,9),(4,9),(5,6),(5,7),(6,7)}
    ∀ G : SimpleGraph V, (∀ u v, G.Adj u v ↔ (u,v) ∈ arcs ∨ (v,u) ∈ arcs) →
    let T : Λ → Finset V := ![{0},{6,7},{8},{9}]
    let rows : Fin 8 → Finset V := ![{0},{4,5},{3,7},{6,9},{1,2,6},{1,3,8},{1,7,8},{1,4,9}]
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
    let recv (X T : Finset V) := hit X T ∨ covers X T
    let minD (F : SimpleGraph V) (T : Finset V) (n : ℕ) :=
      IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ F.Adj u v} n
    let tests := (Finset.univ : Finset (Finset V)).filter fun T => T.Nonempty
    let feasible (w : Finset V → ℝ) :=
      (∀ T ∈ tests, 0 ≤ w T) ∧ ∀ X : Finset V,
        (∑ T ∈ tests, if recv X T then w T else 0) ≤ (X.card : ℝ)
    let agrees (R O R' O' : Finset Λ) :=
      (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
      (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
      (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)
    let fee (S : Finset Λ) (B : Finset (Finset Λ × Finset Λ)) :=
      S.card + ∑ b ∈ B, (b.1.card - 1)
    let valid (T : Λ → Finset V) (M : ℕ) (S : Finset V → Finset Λ)
        (B : Finset V → Finset (Finset Λ × Finset Λ)) (E : Finset V → Finset (Λ × Λ)) :=
      ∀ X : Finset V,
        (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
          (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
        (∀ e ∈ E X, e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
        fee (S X) (B X) ≤ M * X.card ∧
        (∀ i, recv X (T i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
        (∀ i, hit X (T i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
        (∀ b ∈ B X, ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2) ∧
        (∀ e ∈ E X, e.1 ∈ S X ∧ ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ∧
        (∀ b ∈ B X, ∃ rank : Λ → Fin (Fintype.card Λ),
          ∀ Y : Finset V, ∀ e ∈ E Y, e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2)
    (∀ U ∈ tests, 5 ≤ (Finset.univ.filter fun i => recv (rows i) U).card) ∧
    IsGreatest {r : ℝ | ∃ w, feasible w ∧ (∑ U ∈ tests, w U) = r} (19 / 5) ∧
    (19 / 5 : ℝ) < 4 ∧ minD G Finset.univ 4 ∧
    (∃ (S : Finset V → Finset Λ) (B : Finset V → Finset (Finset Λ × Finset Λ)),
      valid T 1 S B (fun _ => ∅)) ∧
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (D : Finset (V × W)),
    let domH (Q : Finset W) := ∀ y : W, ∃ z ∈ Q, z = y ∨ H.Adj z y
    (∀ z : V × W, ∃ u ∈ D, u = z ∨ (G.boxProd H).Adj u z) →
    ∀ h : ℕ, IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ domH Q} h →
    4 * h ≤ D.card) := by
  classical
  intro V₀ Λ₀ arcs₀ G hG T₀ rows₀ covered₀ covers₀ hit₀ recv₀ minD tests₀ feasible₀
    agrees₀ fee₀ valid₀
  have hc (X : Finset V) (v : V) : covered₀ X v ↔ covered X v := by
    simp only [covered₀,covered,hG,adj,arcs₀]
    rfl
  have hcover (X Y : Finset V) : covers₀ X Y ↔ covers X Y := by
    simp only [covers₀,covers,hc]
    rfl
  have hr (X Y : Finset V) : recv₀ X Y ↔ recv X Y := or_congr Iff.rfl (hcover X Y)
  have hfeas (w : Finset V → ℝ) : feasible₀ w ↔ feasible w := by
    unfold feasible₀ feasible
    apply and_congr Iff.rfl
    apply forall_congr'
    intro X
    have he (U : Finset V) : (if recv₀ X U then w U else 0) =
        (if recv X U then w U else 0) := by
      by_cases h : recv X U
      · rw [ite_eq_left h,ite_eq_left ((hr X U).mpr h)]
      · rw [ite_eq_right h,ite_eq_right (mt (hr X U).mp h)]
    simp only [he,tests₀,tests]
    rfl
  obtain ⟨S,B,hSB⟩ := dynamic
  have hv : valid₀ T₀ 1 S B (fun _ => ∅) := by
    unfold valid₀
    simp only [hr,hc]
    exact hSB
  refine ⟨?_,?_,by norm_num,?_,⟨S,B,hv⟩,?_⟩
  · intro U hU
    have h := row_count U hU
    have he : (univ.filter fun i => recv₀ (rows₀ i) U) =
        (univ.filter fun i => recv (rows i) U) := by
      ext i
      rw [mem_filter,mem_filter]
      exact and_congr Iff.rfl (hr (rows i) U)
    rw [he]
    exact h
  · constructor
    · obtain ⟨w,h,h'⟩ := static_lower
      exact ⟨w,(hfeas w).mpr h,h'⟩
    · rintro _ ⟨w,h,rfl⟩
      exact static_upper ((hfeas w).mp h)
  · change IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ covers₀ X univ} 4
    simp only [hcover]
    exact dom_four
  · intro W _ H D domH hD h hh
    have hT : ∀ i, (T i).Nonempty := by decide +kernel
    have ht := (Conjectures.Vizing.UniformLabelTablesOnCartesianProducts
      V G Λ T 1 S B (fun _ => ∅) (by decide) hT hv W H D hD).2 h hh
    simpa only [Λ,Fintype.card_fin,one_mul] using ht
