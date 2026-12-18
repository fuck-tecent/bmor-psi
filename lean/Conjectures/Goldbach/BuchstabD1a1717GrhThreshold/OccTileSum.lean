import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileBill
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileBounds
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileRow

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileSum.lean.
The last cut has moved to one third.
-/

/-! The full volume is charged once. Only the noncentral bricks pay the
additional fee, and their disjoint union lies in the two boundary intervals. -/

open Finset Filter
open scoped Classical
noncomputable section
namespace OC.Tile

variable {r k L n : ℕ} {g : Fin r → ℕ}

private lemma points_sum_le {T V : Finset (Fin r → ℕ)}
    (hd : (T : Set (Fin r → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L))
    (h : ∀ t ∈ T, (tile g L t).points L ⊆ V) :
    (∑ t ∈ T, ((tile g L t).points L).card : ℝ) ≤ V.card := by
  have hc := card_le_card (biUnion_subset.mpr h)
  rw [card_biUnion hd] at hc
  exact_mod_cast hc

private lemma bill_sum {T : Finset (Fin r → ℕ)}
    (hb : PerBrick k L r) (ht : T ⊆ indices r k)
    (hd : (T : Set (Fin r → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L))
    (hv : ∀ t ∈ T, let b := tile g L t
      b.Valid (2^k) ∧ b.points L ⊆ window g L 0 1.0001 n ∧
        (¬b.Central (2^k) L → b.points L ⊆ outer g L n)) :
    (∑ t ∈ T, (((tile g L t).candidates L).card:ℝ)) ≤
      charge g L n + ((indices r k).card:ℝ) * Wang2.Pack.save (2^k) 30 := by
  let D (t : Fin r → ℕ) := (tile g L t).Central (2^k) L
  let W (t : Fin r → ℕ) : ℝ := ((tile g L t).points L).card
  let E := T.filter (fun t => ¬ D t)
  have hE : E ⊆ T := filter_subset _ _
  have hw : (∑ t ∈ T, W t) ≤ (window g L 0 1.0001 n).card :=
    points_sum_le hd fun t h => (hv t h).2.1
  have he : (∑ t ∈ E, W t) ≤ (outer g L n).card := by
    refine points_sum_le (g:=g) (L:=L) (T:=E) ?_ ?_
    · exact fun _ hi _ hj => hd (hE hi) (hE hj)
    · exact fun t h => (hv t (hE h)).2.2 (mem_filter.mp h).2
  have hprice : 0 ≤ EXBrick.brPrice L :=
    div_nonneg (le_trans (by norm_num) (WangSieve.sing_half L)) (Real.log_natCast_nonneg L)
  have hsave := BB.Blocks.save_nonneg (2^k) 30
  calc
    _ ≤ EXBrick.brPrice L * (6.778 * (∑ t ∈ T, W t) + 2.222 * (∑ t ∈ E, W t)) +
        (T.card:ℝ) * Wang2.Pack.save (2^k) 30 := by
      rw [show (T.card:ℝ) * Wang2.Pack.save (2^k) 30 =
        ∑ _ ∈ T, Wang2.Pack.save (2^k) 30 by rw [sum_const,nsmul_eq_mul]]
      unfold E
      rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun t h => (hb _ (hv t h).1).trans_eq ?_
      change (6.778 + (if D t then 0 else 2.222)) * EXBrick.brPrice L * W t + _ = _
      by_cases hc : D t <;> simp only [hc, ite_true, not_true, ite_false, not_false_eq_true] <;> ring
    _ ≤ _ := by
      unfold charge
      gcongr

theorem retained_bound {r : ℕ} (hr : r ≤ 11) {g : Fin r → ℕ} (hg : ∀ j, g j ≤ 4)
    {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L → PerBrick k L r →
      ((retained g L n).card : ℝ) ≤
        charge g L n + ((indices r k).card:ℝ) * Wang2.Pack.save (2^k) 30 := by
  filter_upwards [tile_bounds hn] with k hbounds L hL hbrick
  let T := good g k L n
  have hv := hbounds L hL hr hg
  have hd : (T : Set (Fin r → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L) := by
    intro t _ u _ htu
    exact disjoint_left.mpr fun _ ht hu =>
      htu ((mem_tile.mp ht).2.symm.trans (mem_tile.mp hu).2)
  have hsub : retained g L n ⊆ T.biUnion (fun t => (tile g L t).candidates L) := by
    intro q hq
    obtain ⟨hs,_,hp⟩ := mem_filter.mp hq
    obtain ⟨hq',h₁,h₂⟩ := mem_filter.mp hs
    let t := fun j => index (q j)
    have hm : q ∈ (tile g L t).points L := mem_tile.mpr ⟨hq',rfl⟩
    have ht : t ∈ T := mem_filter.mpr ⟨cover hg hL hq',q,hq,hm⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hm,h₁,h₂,hp⟩⟩
  refine le_trans ?_ (bill_sum hbrick (filter_subset _ _) hd hv)
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

end OC.Tile
end
