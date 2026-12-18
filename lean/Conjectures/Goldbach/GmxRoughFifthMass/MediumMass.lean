import Conjectures.Goldbach.GmxRoughFifthMass.Medium29
import Conjectures.Goldbach.GmxRoughFifthMass.Medium50
import Conjectures.Goldbach.GmxRoughFifthMass.Medium100
import Conjectures.Goldbach.GmxRoughFifthMass.Medium200
import Conjectures.Goldbach.GmxRoughFifthMass.Medium400
import Conjectures.Goldbach.GmxRoughFifthMass.SieveVectors

/-!
The five certified blocks exhaust the relevant rows of the full table.
For each original sieve prime choose a single supported vector from its
uniform dual bound. All costs are evaluated at the lower grid endpoint.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass
open Real Products Atoms Rows Sieve
open Conjectures.Goldbach.GmxRoughFifthMass.Directed

namespace Medium

private lemma merge {i m n : ℕ} (h : Certified ((Grid.table.drop i).take m))
    (k : Certified ((Grid.table.drop (i+m)).take n)) :
    Certified ((Grid.table.drop i).take (m+n)) := by
  rw [List.take_add, List.drop_drop]
  exact h.append k

theorem certified : Certified ((Grid.table.drop 76).take 610) :=
  merge (i := 76) (m := 210) (n := 400) checked29
    (merge (i := 286) (m := 100) (n := 300) checked50
      (merge (i := 386) (m := 100) (n := 200) checked100
        (merge (i := 486) (m := 100) (n := 100) checked200 checked400)))

set_option maxRecDepth 8192 in
private theorem outside :
    (Grid.table.take 76).all (fun x => decide (x.b ≤ 29*Q)) = true ∧
    (Grid.table.drop 686).all (fun x => decide (800*Q ≤ x.a)) = true := by
  decide +kernel

lemma relevant {L : ℝ} (hl : 29 ≤ L) (hu : L < 800) {x : Grid.Row}
    (hx : x ∈ Grid.table) (ha : Grid.val x.a ≤ L) (hb : L < Grid.val x.b) :
    x ∈ (Grid.table.drop 76).take 610 := by
  rw [← List.take_append_drop 76 Grid.table, List.mem_append] at hx
  rcases hx with hx|hx
  · have h : x.b ≤ 29*Q := of_decide_eq_true (List.all_eq_true.mp outside.1 x hx)
    have h' := val_le_val.mpr h
    rw [val_mul_Q, Nat.cast_ofNat] at h'
    exact (hb.not_ge (h'.trans hl)).elim
  rw [← List.take_append_drop 610 (Grid.table.drop 76), List.mem_append, List.drop_drop] at hx
  rcases hx with hx|hx
  · exact hx
  · have h : 800*Q ≤ x.a := of_decide_eq_true (List.all_eq_true.mp outside.2 x hx)
    have h' := val_le_val.mpr h
    rw [val_mul_Q, Nat.cast_ofNat] at h'
    exact (hu.not_ge (h'.trans ha)).elim

theorem vector_of_charge {L q : ℕ} {cost : ℝ} (hq : 3 ≤ q)
    (h : Charged L q (g q * V q) cost) :
    ∃ (S : Finset (Finset ℕ)) (u : Finset ℕ → ℝ), S ⊆ supports q ∧
      (∀ s ∈ S, 0 ≤ u s) ∧ (∑ s ∈ S, u s) = 1 ∧ vectorCost (val L) q S u ≤ cost := by
  obtain ⟨K,H,⟨hh,hlog,hd⟩,hc⟩ := h.2.2 (mul_pos (g_pos hq) (V_pos q))
  have hs := truncated_subset q K
  obtain ⟨u,hu,hu1,hv⟩ := vector_of_dual hq hs (budget_pos L) hlog (V_pos q) hh hd
  refine ⟨_,u,hs,hu,hu1,hv.trans ?_⟩
  rw [g, mul_div_assoc] at hc
  exact hc

end Medium

theorem medium_mass (n : ℕ) (hn : 442414 < n) (he : Even n)
    (hl : 29 ≤ log (n : ℝ)) (hu : log (n : ℝ) < 800) :
    Grid.MassBound Grid.table (log n) (ratio n) := by
  intro x hx ha hb
  have hrow := Medium.relevant hl hu hx ha hb
  obtain ⟨cost,hc,hr⟩ := Medium.certified x hrow n (by omega) hb
  have hpos (q : ℕ) (hq : q ∈ moduli n) := (hc q hq).2.1
  exact hr.trans (ratio_of_vector_bounds hn he ha (Finset.Subset.refl _) cost hpos
    (fun q hq => Medium.vector_of_charge (mem_moduli_iff.mp hq).1 (hc q hq)))

end Conjectures.Goldbach.GmxRoughFifthMass
