import Conjectures.Vizing.CorrelatedSamplingOnLimitedSets.Partition
import Conjectures.Vizing.CorrelatedSamplingOnLimitedSets.ResidualCore

open Finset

namespace LimitedRows

private theorem residual_row_total {V W : Type} [Fintype V] [Fintype W] (D : Finset (V × W)) :
    (by classical exact
      (∑ g : V, ((univ.filter fun h : W => (g,h) ∈ D).card : ℝ)) = (D.card : ℝ)) := by
  classical
  have hn : ∑ g : V, (univ.filter fun h : W => (g,h) ∈ D).card = D.card := by
    calc
      _ = ∑ p : V × W, if p ∈ D then 1 else 0 := by
        simp only [Finset.card_filter,Fintype.sum_prod_type]
      _ = _ := by rw [← sum_filter]; simp
  exact_mod_cast hn

theorem deterministic : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    let NG := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let covG := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let covH := fun (S T : Finset W) => ∀ y ∈ T, ∃ h ∈ S, h = y ∨ H.Adj h y
    let packG := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (NG g) (NG x)
    let packH := fun Q : Finset W => ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y → Disjoint (NH h) (NH y)
    ∀ (k l u v : ℕ),
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Finset.univ} k →
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Finset.univ} l →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ packG S} u →
    IsGreatest {m : ℕ | ∃ S : Finset W, S.card = m ∧ packH S} v →
    let T := fun g : V => Finset.univ.filter (fun h : W => (g,h) ∈ D)
    let y := fun g : V => ((T g).card : ℝ)
    ∀ P : Finset V,
    ((v : ℝ) - 2*l) * P.card + (∑ g ∈ P, y g) + 2 * (∑ g ∈ P.biUnion NG, y g) ≤
      3 * (D.card : ℝ) + (k : ℝ) * ((v : ℝ) - 2*l)) := by
  classical
  intro V W _ _ _ _ G H D hdom NG NH covG covH packG packH k l u v hk hl hu hv T y P
  let Z : Finset V := univ \ P.biUnion NG
  obtain ⟨I,π,hsize,_,_,_,hrows,hmiss⟩ := partition_data G H D hdom k hk P
  have hNH (x h : W) : x ∈ NH h ↔ x = h ∨ H.Adj x h := by
    simp only [NH,mem_filter,mem_univ,true_and]
  have hres := residual_of_partition H NH hNH hl hv P Z I (fun i => (π i).biUnion T) T
    hsize hrows hmiss
  change (2 * (l : ℝ) - v) * ((k : ℝ) - P.card) ≤
    2 * (∑ g ∈ Z, y g) + ∑ g ∈ univ \ P, y g at hres
  have htotal : (∑ g : V, y g) = (D.card : ℝ) := residual_row_total D
  have hsplitN : (∑ g ∈ Z, y g) + (∑ g ∈ P.biUnion NG, y g) = (D.card : ℝ) := by
    change (∑ g ∈ univ \ P.biUnion NG, y g) + (∑ g ∈ P.biUnion NG, y g) = _
    rw [sum_sdiff (subset_univ _), htotal]
  have hsplitP : (∑ g ∈ univ \ P, y g) + (∑ g ∈ P, y g) = (D.card : ℝ) := by
    rw [sum_sdiff (subset_univ _), htotal]
  linarith only [hres,hsplitN,hsplitP]

end LimitedRows
