import Mathlib
import Conjectures.Erdos.P837.Base
import Conjectures.Erdos.P837.RefineStarHalving
import Conjectures.Erdos.P837.RefineBookInterval
import Conjectures.Erdos.P837.SeedMatching3
import Conjectures.Erdos.P837.SeedSparseHost
import Conjectures.Erdos.P837.SeedIntervalFromSparse
import Conjectures.Erdos.P837.BookCertifiedWindows
import Conjectures.Erdos.P837.BookHalvingFromWindows

section
private abbrev proofMeshRootFrozenContract : Prop :=
  (
    (
    letI := Classical.propDecidable;
    let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
      (H.card : ℝ) / (n.choose r : ℝ);
    let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
      ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
        ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
          (∀ n, ∀ e ∈ G n, e.card = r) →
          (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
            else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
          ∃ S : (n : ℕ) → Finset (Fin (v n)),
            Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
            β < Filter.atTop.liminf
              (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
                ((S n).card.choose r : ℝ));
    ∀ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 →
      (∃ β : ℝ, α < β ∧ jump 3 α β true ∧ ¬ jump 3 α β false) → α < 4 / 9
    )
  )
end


section
namespace ProofMesh.Node_p837_refine_seed_v1
theorem goal : (
  let S : Set ℝ :=
    let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
        (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
      let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
        6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
      { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
          ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
            (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
              p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
            x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
  ;
  Set.Icc (4/9:ℝ) (4/9 + Real.exp (-1000000000)) ⊆ S
) :=
  by
    have p837_seed_matching3_v1 : (
      ∀ (V : Type) [Fintype V] [DecidableEq V]
          (H : Finset (Finset V)) (D : ℝ),
          3 ≤ Fintype.card V →
          Real.exp 1000 * Real.log (2 * (Fintype.card V : ℝ)) ≤ D →
          (∀ e ∈ H, e.card = 3) →
          (∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1) →
          (∀ v : V, (1 - Real.exp (-100)) * D ≤ ((H.filter (fun e => v ∈ e)).card : ℝ) ∧
             ((H.filter (fun e => v ∈ e)).card : ℝ) ≤ (1 + Real.exp (-100)) * D) →
          ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
             ((Finset.univ.filter (fun v => ∀ e ∈ M, v ∉ e)).card : ℝ) ≤
               (1 / 100 : ℝ) * Fintype.card V
    ) := ProofMesh.Node_p837_seed_matching3_v1.goal
    have p837_seed_sparse_host_v1 : (
      (
      ∀ (V : Type) [Fintype V] [DecidableEq V]
          (H : Finset (Finset V)) (D : ℝ),
          3 ≤ Fintype.card V →
          Real.exp 1000 * Real.log (2 * (Fintype.card V : ℝ)) ≤ D →
          (∀ e ∈ H, e.card = 3) →
          (∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1) →
          (∀ v : V, (1 - Real.exp (-100)) * D ≤ ((H.filter (fun e => v ∈ e)).card : ℝ) ∧
             ((H.filter (fun e => v ∈ e)).card : ℝ) ≤ (1 + Real.exp (-100)) * D) →
          ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
             ((Finset.univ.filter (fun v => ∀ e ∈ M, v ∉ e)).card : ℝ) ≤
               (1 / 100 : ℝ) * Fintype.card V
      ) → (
      ∀ (V : Type) [Fintype V] [DecidableEq V],
          (10:ℝ)^8 ≤ Real.log (Fintype.card V:ℝ) →
          ∃ Q : Finset (Finset V),
            (∀ e ∈ Q, e.card = 3) ∧
            (∀ q : Finset V, q.card = 2 → (Q.filter (fun e => q ⊆ e)).card ≤ 2) ∧
            Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
            (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
              (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
            (∀ S : Finset V, 200 < S.card →
              (S.card:ℝ) ≤ (Fintype.card V:ℝ)/
                (100 * (Real.exp 2000 * (Real.log (Fintype.card V:ℝ))^2)) →
              ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13)
      )
    ) := ProofMesh.Node_p837_seed_sparse_host_v1.goal
    have p837_seed_interval_from_sparse_v1 : (
      (
      ∀ (V : Type) [Fintype V] [DecidableEq V],
          (10:ℝ)^8 ≤ Real.log (Fintype.card V:ℝ) →
          ∃ Q : Finset (Finset V),
            (∀ e ∈ Q, e.card = 3) ∧
            (∀ q : Finset V, q.card = 2 → (Q.filter (fun e => q ⊆ e)).card ≤ 2) ∧
            Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
            (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
              (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
            (∀ S : Finset V, 200 < S.card →
              (S.card:ℝ) ≤ (Fintype.card V:ℝ)/
                (100 * (Real.exp 2000 * (Real.log (Fintype.card V:ℝ))^2)) →
              ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13)
      ) → (
      let S : Set ℝ :=
        let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
            (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
          let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
            6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
          { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
              ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
                (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
                  p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
                x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
      ;
      Set.Icc (4/9:ℝ) (4/9 + Real.exp (-1000000000)) ⊆ S
      )
    ) := ProofMesh.Node_p837_seed_interval_from_sparse_v1.goal
    exact
      by
        exact p837_seed_interval_from_sparse_v1 (p837_seed_sparse_host_v1 p837_seed_matching3_v1)

end ProofMesh.Node_p837_refine_seed_v1
end

section
namespace ProofMesh.Node_p837_refine_book_halving_v1
theorem goal : (
  let S : Set ℝ :=
    let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
        (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
      let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
        6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
      { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
          ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
            (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
              p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
            x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
  ;
  ∀ p : ℝ, 4/9 + 2/10^6 < p → p ≤ 162/361 →
      ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S
) :=
  by
    have p837_book_certified_windows_v1 : (
      ∀ p : ℝ, (4 / 9 : ℝ) ≤ p → p ≤ 162 / 361 →
        ∃ (D m n : ℕ) (z : ℝ), 10 ≤ D ∧
          (let L := Finset.Icc 3 (D + 2)
           let B := insert 1 (insert 2 L)
           let V := insert 0 B
           let T := Finset.product ({0} : Finset ℕ)
               ((B.product B).filter (fun e => e.1 < e.2)) ∪
             Finset.product ({1} : Finset ℕ) (Finset.product ({2} : Finset ℕ) L)
           let b := fun j : ℕ => if j = 0 then (4 / 9 : ℚ) else (4 / 9 : ℚ) * (1 - 1 / (j : ℚ))
           let q := fun i : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then ((b m : ℚ) : ℝ)
             else if i = 2 then ((b n : ℚ) : ℝ) else ((D : ℝ) * (4 / 9)) / (D : ℝ)
           let F := fun w : ℕ → ℝ =>
             6 * T.sum (fun e => w e.1 * (w e.2.1 * w e.2.2)) + V.sum (fun i => q i * (w i)^3)
           let W := fun w : ℕ → ℝ => (∀ i ∈ V, 0 ≤ w i) ∧ V.sum w = 1
           let width := ((3 * ((D : ℚ) - 7) / (250 * (D : ℚ)^3) : ℚ) : ℝ)
           z - width ≤ p ∧ p ≤ z ∧ (∀ w, W w → F w ≤ z) ∧ ∃ w, W w ∧ F w = z)
    ) := ProofMesh.Node_p837_book_certified_windows_v1.goal
    have p837_book_halving_from_windows_v1 : (
      (
      ∀ p : ℝ, (4 / 9 : ℝ) ≤ p → p ≤ 162 / 361 →
        ∃ (D m n : ℕ) (z : ℝ), 10 ≤ D ∧
          (let L := Finset.Icc 3 (D + 2)
           let B := insert 1 (insert 2 L)
           let V := insert 0 B
           let T := Finset.product ({0} : Finset ℕ)
               ((B.product B).filter (fun e => e.1 < e.2)) ∪
             Finset.product ({1} : Finset ℕ) (Finset.product ({2} : Finset ℕ) L)
           let b := fun j : ℕ => if j = 0 then (4 / 9 : ℚ) else (4 / 9 : ℚ) * (1 - 1 / (j : ℚ))
           let q := fun i : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then ((b m : ℚ) : ℝ)
             else if i = 2 then ((b n : ℚ) : ℝ) else ((D : ℝ) * (4 / 9)) / (D : ℝ)
           let F := fun w : ℕ → ℝ =>
             6 * T.sum (fun e => w e.1 * (w e.2.1 * w e.2.2)) + V.sum (fun i => q i * (w i)^3)
           let W := fun w : ℕ → ℝ => (∀ i ∈ V, 0 ≤ w i) ∧ V.sum w = 1
           let width := ((3 * ((D : ℚ) - 7) / (250 * (D : ℚ)^3) : ℚ) : ℝ)
           z - width ≤ p ∧ p ≤ z ∧ (∀ w, W w → F w ≤ z) ∧ ∃ w, W w ∧ F w = z)
      ) → (
      let S : Set ℝ :=
        let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
            (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
          let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
            6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
          { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
              ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
                (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
                  p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
                x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
      ;
      ∀ p : ℝ, 4/9 + 2/10^6 < p → p ≤ 162/361 →
          ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S
      )
    ) := ProofMesh.Node_p837_book_halving_from_windows_v1.goal
    exact
      by
        exact p837_book_halving_from_windows_v1 p837_book_certified_windows_v1

end ProofMesh.Node_p837_refine_book_halving_v1
end

section
namespace ProofMesh.Node_p837_liu_mubayi_three_graph_jump_core
private abbrev proofMeshFrozenType : Prop :=
  (
    (
    letI := Classical.propDecidable;
    let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
      (H.card : ℝ) / (n.choose r : ℝ);
    let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
      ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
        ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
          (∀ n, ∀ e ∈ G n, e.card = r) →
          (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
            else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
          ∃ S : (n : ℕ) → Finset (Fin (v n)),
            Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
            β < Filter.atTop.liminf
              (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
                ((S n).card.choose r : ℝ));
    (∀ (n r : ℕ) (H : Finset (Finset (Fin n))), (∀ e ∈ H, e.card = r) → 0 ≤ density r H ∧ density r H ≤ 1) →
    (∀ (r : ℕ) (α β : ℝ), jump r α β false → jump r α β true) →
    ∀ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 →
      (∃ β : ℝ, α < β ∧ jump 3 α β true ∧ ∀ γ : ℝ, β ≤ γ → ¬ jump 3 α γ false) → α < 4 / 9
    )
  )
section ProofMeshHelpers
namespace P837Substitution
theorem extend_by_halving {C : Set ℝ} {a b ε : ℝ} (hε : 0 < ε)
    (hbase : Set.Icc a (a+ε) ⊆ C)
    (hstep : ∀ x, a+ε < x → x ≤ b →
      ∃ y ∈ Set.Icc a (a+(x-a)/2), y ∈ C → x ∈ C) :
    Set.Icc a b ⊆ C := by
  have aux (n : ℕ) : ∀ x, x ∈ Set.Icc a b → x ≤ a+(2:ℝ)^n*ε → x ∈ C := by
    induction n with
    | zero =>
      intro x hx hb
      exact hbase ⟨hx.1,by simpa using hb⟩
    | succ n ih =>
      intro x hx hb
      by_cases h : x ≤ a+ε
      · exact hbase ⟨hx.1,h⟩
      · obtain ⟨y,hy,hxy⟩ := hstep x (lt_of_not_ge h) hx.2
        have hyx : y ≤ x := by linarith [hy.2,hx.1]
        apply hxy
        apply ih y ⟨hy.1,hyx.trans hx.2⟩
        rw [pow_succ] at hb
        linarith [hy.2]
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((x-a)/ε) (show (1:ℝ) < 2 by norm_num)
  have hp := (div_lt_iff₀ hε).mp hn
  exact aux n x hx (by linarith)

end P837Substitution

theorem goal : (
  (
  letI := Classical.propDecidable;
  let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
    (H.card : ℝ) / (n.choose r : ℝ);
  let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
    ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
      ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
        (∀ n, ∀ e ∈ G n, e.card = r) →
        (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
          else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
        ∃ S : (n : ℕ) → Finset (Fin (v n)),
          Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
          β < Filter.atTop.liminf
            (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
              ((S n).card.choose r : ℝ));
  (∀ (n r : ℕ) (H : Finset (Finset (Fin n))), (∀ e ∈ H, e.card = r) → 0 ≤ density r H ∧ density r H ≤ 1) →
  (∀ (r : ℕ) (α β : ℝ), jump r α β false → jump r α β true) →
  ∀ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 →
    (∃ β : ℝ, α < β ∧ jump 3 α β true ∧ ∀ γ : ℝ, β ≤ γ → ¬ jump 3 α γ false) → α < 4 / 9
  )
) :=
  by
    have p837_refine_seed_v1 : (
      let S : Set ℝ :=
        let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
            (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
          let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
            6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
          { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
              ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
                (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
                  p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
                x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
      ;
      Set.Icc (4/9:ℝ) (4/9 + Real.exp (-1000000000)) ⊆ S
    ) := ProofMesh.Node_p837_refine_seed_v1.goal
    have p837_refine_star_halving_v1 : (
      let S : Set ℝ :=
        let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
            (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
          let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
            6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
          { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
              ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
                (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
                  p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
                x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
      ;
      ∀ p : ℝ, 4/9 + Real.exp (-(10:ℝ)^9) < p → p ≤ 4/9 + 2/10^6 →
          ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S
    ) := ProofMesh.Node_p837_refine_star_halving_v1.goal
    have p837_refine_book_halving_v1 : (
      let S : Set ℝ :=
        let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
            (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
          let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
            6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
          { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
              ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
                (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
                  p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
                x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
      ;
      ∀ p : ℝ, 4/9 + 2/10^6 < p → p ≤ 162/361 →
          ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S
    ) := ProofMesh.Node_p837_refine_book_halving_v1.goal
    have p837_refine_book_interval_to_frozen_v1 : (
      let S : Set ℝ :=
        let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
            (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
          let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
            6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
          { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
              ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
                (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
                  p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
                x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
      ;
      (Set.Icc (4/9:ℝ) (162/361) ⊆ S) →
      (letI := Classical.propDecidable;
          let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
            (H.card : ℝ) / (n.choose r : ℝ);
          let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
            ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
              ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
                (∀ n, ∀ e ∈ G n, e.card = r) →
                (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
                  else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
                ∃ S : (n : ℕ) → Finset (Fin (v n)),
                  Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
                  β < Filter.atTop.liminf
                    (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
                      ((S n).card.choose r : ℝ));
          (∀ (n r : ℕ) (H : Finset (Finset (Fin n))), (∀ e ∈ H, e.card = r) → 0 ≤ density r H ∧ density r H ≤ 1) →
          (∀ (r : ℕ) (α β : ℝ), jump r α β false → jump r α β true) →
          ∀ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 →
            (∃ β : ℝ, α < β ∧ jump 3 α β true ∧ ∀ γ : ℝ, β ≤ γ → ¬ jump 3 α γ false) →
            α < 4/9)
    ) := ProofMesh.Node_p837_refine_book_interval_to_frozen_v1.goal
    exact
      by
        have hs := P837Substitution.extend_by_halving (Real.exp_pos (-(10:ℝ)^9))
          (by rw [show -(10:ℝ)^9 = -1000000000 by norm_num]
              exact p837_refine_seed_v1)
          p837_refine_star_halving_v1
        have hb := P837Substitution.extend_by_halving (show (0:ℝ)<2/10^6 by norm_num)
          hs p837_refine_book_halving_v1
        exact p837_refine_book_interval_to_frozen_v1 hb

end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p837_liu_mubayi_three_graph_jump_core
end

section
theorem Conjectures.Erdos.P837 : (
  (
  letI := Classical.propDecidable;
  let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
    (H.card : ℝ) / (n.choose r : ℝ);
  let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
    ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
      ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
        (∀ n, ∀ e ∈ G n, e.card = r) →
        (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
          else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
        ∃ S : (n : ℕ) → Finset (Fin (v n)),
          Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
          β < Filter.atTop.liminf
            (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
              ((S n).card.choose r : ℝ));
  ∀ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 →
    (∃ β : ℝ, α < β ∧ jump 3 α β true ∧ ¬ jump 3 α β false) → α < 4 / 9
  )
) :=
  by
    have p837_uniform_density_bounds : (
      (
      letI := Classical.propDecidable;
      let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
        (H.card : ℝ) / (n.choose r : ℝ);
      let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
        ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
          ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
            (∀ n, ∀ e ∈ G n, e.card = r) →
            (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
              else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
            ∃ S : (n : ℕ) → Finset (Fin (v n)),
              Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
              β < Filter.atTop.liminf
                (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
                  ((S n).card.choose r : ℝ));
      ∀ (n r : ℕ) (H : Finset (Finset (Fin n))),
        (∀ e ∈ H, e.card = r) → 0 ≤ density r H ∧ density r H ≤ 1
      )
    ) := ProofMesh.Node_p837_uniform_density_bounds.goal
    have p837_jump_false_imp_true : (
      (
      letI := Classical.propDecidable;
      let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
        (H.card : ℝ) / (n.choose r : ℝ);
      let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
        ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
          ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
            (∀ n, ∀ e ∈ G n, e.card = r) →
            (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
              else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
            ∃ S : (n : ℕ) → Finset (Fin (v n)),
              Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
              β < Filter.atTop.liminf
                (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
                  ((S n).card.choose r : ℝ));
      ∀ (r : ℕ) (α β : ℝ), jump r α β false → jump r α β true
      )
    ) := ProofMesh.Node_p837_jump_false_imp_true.goal
    have p837_jump_anti_beta : (
      (
      letI := Classical.propDecidable;
      let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
        (H.card : ℝ) / (n.choose r : ℝ);
      let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
        ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
          ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
            (∀ n, ∀ e ∈ G n, e.card = r) →
            (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
              else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
            ∃ S : (n : ℕ) → Finset (Fin (v n)),
              Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
              β < Filter.atTop.liminf
                (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
                  ((S n).card.choose r : ℝ));
      ∀ (r : ℕ) (α β₁ β₂ : ℝ) (strict : Bool), β₁ ≤ β₂ → jump r α β₂ strict → jump r α β₁ strict
      )
    ) := ProofMesh.Node_p837_jump_anti_beta.goal
    have p837_liu_mubayi_three_graph_jump_core : (
      (
      letI := Classical.propDecidable;
      let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
        (H.card : ℝ) / (n.choose r : ℝ);
      let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
        ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
          ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
            (∀ n, ∀ e ∈ G n, e.card = r) →
            (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
              else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
            ∃ S : (n : ℕ) → Finset (Fin (v n)),
              Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
              β < Filter.atTop.liminf
                (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
                  ((S n).card.choose r : ℝ));
      (∀ (n r : ℕ) (H : Finset (Finset (Fin n))), (∀ e ∈ H, e.card = r) → 0 ≤ density r H ∧ density r H ≤ 1) →
      (∀ (r : ℕ) (α β : ℝ), jump r α β false → jump r α β true) →
      ∀ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 →
        (∃ β : ℝ, α < β ∧ jump 3 α β true ∧ ∀ γ : ℝ, β ≤ γ → ¬ jump 3 α γ false) → α < 4 / 9
      )
    ) := ProofMesh.Node_p837_liu_mubayi_three_graph_jump_core.goal
    exact
      by
        intro density jump α hα hwit
        rcases hwit with ⟨β, hαβ, htrue, hnotfalse⟩
        refine p837_liu_mubayi_three_graph_jump_core p837_uniform_density_bounds p837_jump_false_imp_true α hα ⟨β, hαβ, htrue, ?_⟩
        intro γ hβγ hγfalse
        exact hnotfalse (p837_jump_anti_beta 3 α β γ false hβγ hγfalse)
end

example : proofMeshRootFrozenContract := @Conjectures.Erdos.P837
