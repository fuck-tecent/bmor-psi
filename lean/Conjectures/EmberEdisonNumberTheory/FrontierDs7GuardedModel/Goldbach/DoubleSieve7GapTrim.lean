import Conjectures.EmberEdisonNumberTheory.FrontierDs7GuardedModel.Goldbach.DoubleSieve7GapGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6ModelInput.Goldbach.DoubleSieve6MeanBoundary
import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput.Goldbach.DoubleSieve6GapGuard

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7GapTrim (Migrated snapshot after v0.2.0).
Adapted for Goldbach Proofs.
-/

/- The trim score and distance calculations come from Goldbach.DoubleSieve7PieceBins. -/

/-! At a fixed mesh, all unmarked closed cells stay a positive distance
from the original gate. A common refinement puts the trim strip inside
the two guards, so their limiting masses also pay for the trim. -/

namespace Goldbach.DS7

open Finset Filter DS6
open DS6.Pieces (knotExponent)
open scoped Classical

noncomputable section

private theorem closedTypes_coord {g : Grid} {k : ℕ} {u : Fin k → ℝ}
    (h : 0 ≤ (g.exponent : ℝ)) (hu : u ∈ closedTypes g k) (i : Fin k) :
    0 ≤ u i ∧ u i ≤ 1 :=
  ⟨h.trans (hu.2.2 i), (single_le_sum (fun j _ => h.trans (hu.2.2 j)) (mem_univ i)).trans_eq hu.2.1⟩

private theorem typeBoundedMeasurable_smul {F : RoughType → ℝ} (hF : TypeBoundedMeasurable F) (c : ℝ) :
    TypeBoundedMeasurable (fun u => c * F u) := by
  obtain ⟨B, hB, h⟩ := hF
  refine ⟨|c| * B, by positivity, fun k hk => ⟨measurable_const.mul (h k hk).1, fun u => ?_⟩⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((h k hk).2 u) (abs_nonneg _)

private theorem trimGrid_bin {N : ℕ} (hN : 0 < N) (g : DS6.Grid) (knots : List ℕ) (u : ℝ) :
    (trimGrid N g).bin (knots.map (N * ·)) u = g.bin knots u := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [DS6.Pieces.bin_eq_filter, List.filter_map, List.length_map, trimGrid, scaleGrid,
    Nat.cast_mul, mul_assoc, mul_le_mul_iff_of_pos_left hNr, Function.comp_def]

private theorem trimGrid_short_le {N : ℕ} (hN : 0 < N) {g : DS6.Grid} (hg : 0 < g.denominator) :
    knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤ knotExponent g g.shortLimit := by
  have hNr : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold knotExponent trimGrid scaleGrid
  push_cast only [Nat.cast_mul]
  rw [← mul_div_mul_left (g.shortLimit : ℝ) (g.denominator : ℝ) hNr]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.sub_le (N * g.shortLimit) 1

private theorem trimGrid_loss_le {N : ℕ} (hN : 0 < N) {g : DS6.Grid} (hg : 0 < g.denominator) :
    knotExponent g g.shortLimit - knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤
      1 / (N : ℝ) := by
  by_cases h : g.shortLimit = 0
  · simp [knotExponent, trimGrid, scaleGrid, h]
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hG : 0 < (g.denominator : ℝ) := Nat.cast_pos.mpr hg
  have hS : 1 ≤ N * g.shortLimit := Nat.mul_pos hN (Nat.pos_of_ne_zero h)
  unfold knotExponent trimGrid scaleGrid
  rw [Nat.cast_sub hS, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, sub_div,
    mul_div_mul_left _ _ hNr.ne']
  have hd : (N : ℝ) ≤ (N : ℝ) * g.denominator :=
    le_mul_of_one_le_right hNr.le (Nat.one_le_cast.mpr hg)
  rw [sub_sub_cancel]
  exact one_div_le_one_div_of_le hNr hd

/-- The same marked subsets give exactly the original score. All bin keys
and the prime atom are preserved, even at the bin endpoints. -/
private theorem trimGrid_score_eq {N : ℕ} (hN : 0 < N) {g : DS6.Grid} (hg : 0 < g.denominator)
    (D : Table) {k : ℕ} (u : Fin k → ℝ)
    (h : ∀ i, ¬ (knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤ u i ∧
      u i < knotExponent g g.shortLimit)) :
    D.score (trimGrid N g) (.composite k u) = D.score g (.composite k u) := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hG : 0 < (g.denominator : ℝ) := Nat.cast_pos.mpr hg
  have hT : 0 < ((trimGrid N g).denominator : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hN hg)
  have hmarked (i : Fin k) :
      ((trimGrid N g).denominator : ℝ) * u i < ((trimGrid N g).shortLimit : ℝ) ↔
        (g.denominator : ℝ) * u i < (g.shortLimit : ℝ) := by
    rw [mul_comm ((trimGrid N g).denominator : ℝ), ← lt_div_iff₀ hT,
      mul_comm (g.denominator : ℝ), ← lt_div_iff₀ hG]
    change u i < knotExponent (trimGrid N g) _ ↔ u i < knotExponent g _
    exact ⟨fun hi => hi.trans_le (trimGrid_short_le hN hg),
      fun hi => lt_of_not_ge (fun hj => h i ⟨hj, hi⟩)⟩
  have htype (v : ℝ) :
      ((trimGrid N g).denominator : ℝ) * v < ((trimGrid N g).typeILimit : ℝ) ↔
        (g.denominator : ℝ) * v < (g.typeILimit : ℝ) := by
    simp only [trimGrid, scaleGrid, Nat.cast_mul, mul_assoc, mul_lt_mul_iff_of_pos_left hNr]
  have hprime (v : ℝ) : (trimGrid N g).primeCell v = g.primeCell v := by
    unfold DS6.Grid.primeCell
    rw [show (trimGrid N g).primeKnots = g.primeKnots.map (N * ·) from rfl, trimGrid_bin hN]
  have hagg (v : ℝ) : (trimGrid N g).bin (trimGrid N g).aggregateKnots v =
      g.bin g.aggregateKnots v := trimGrid_bin hN g _ v
  have hside (v : ℝ) : (trimGrid N g).bin (trimGrid N g).sideKnots v =
      g.bin g.sideKnots v := trimGrid_bin hN g _ v
  have hempty : (trimGrid N g).aggregateKnots = [] ↔ g.aggregateKnots = [] :=
    List.map_eq_nil_iff
  simp only [Table.score, htype, hprime, hagg, hside, hempty, hmarked]

def guardGrid (g : DS6.Grid) : DS6.Grid := geometryGrid g g.shortLimit

theorem guardGrid_valid {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t) (ht : t ≤ 1 / 6) :
    (guardGrid g).Valid t :=
  geometryGrid_valid hg ht (short_le_denominator hg)

/-- Every point of the half-open strip belongs to a marked cell whenever
the point belongs to the closed enlarged cell used for that label. -/
def TrimCovered (g : DS6.Grid) (J N : ℕ) : Prop :=
  ∀ k ≤ 7, ∀ (j : FineCell J k) (u : Fin k → ℝ), u ∈ enlargedCell (guardGrid g) j →
    ¬cellMarked (guardGrid g) j → ∀ i,
      ¬(knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤ u i ∧
        u i < knotExponent g g.shortLimit)

private theorem enlargedCell_compact (g : DS6.Grid) {J k : ℕ} (j : FineCell J k) :
    IsCompact (enlargedCell g j) := by
  have hLower : IsClosed {u : Fin k → ℝ | ∀ i, (g.exponent : ℝ) ≤ u i} := by
    have h : IsClosed (⋂ i : Fin k, {u : Fin k → ℝ | (g.exponent : ℝ) ≤ u i}) :=
      isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    convert h using 1
    ext u
    simp
  have hClosed : IsClosed (closedTypes g k) :=
    isClosed_monotone.inter ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).inter hLower)
  let l (i : Fin k) := fineLo J (j i) - 2 / J
  let r (i : Fin k) := fineHi J (j i) + 2 / J
  have he : enlargedCell g j = Set.Icc l r ∩ closedTypes g k := by
    ext u
    change (_ ∧ ∀ i, l i ≤ u i ∧ u i ≤ r i) ↔ ((_ ∧ _) ∧ _)
    rw [forall_and, and_comm]
    rfl
  rw [he]
  exact isCompact_Icc.inter_right hClosed

theorem eventually_trimCovered {g : DS6.Grid} (hg : 0 < g.denominator) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, TrimCovered g J N := by
  let ok (k : ℕ) (j : FineCell J k) (i : Fin k) (N : ℕ) :=
    ∀ u ∈ enlargedCell (guardGrid g) j, ¬cellMarked (guardGrid g) j →
      ¬(knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤ u i ∧
        u i < knotExponent g g.shortLimit)
  have hEach (k : Fin 8) (j : FineCell J k) (i : Fin k) : ∀ᶠ N in atTop, ok k j i N := by
    by_cases hm : cellMarked (guardGrid g) j
    · exact Eventually.of_forall fun _ _ _ hu => (hu hm).elim
    by_cases hne : (enlargedCell (guardGrid g) j).Nonempty
    · let d (u : Fin k → ℝ) := |u i - knotExponent g g.shortLimit|
      have hcont : Continuous d := ((continuous_apply i).sub continuous_const).abs
      obtain ⟨v, hv, hmin⟩ := (enlargedCell_compact _ j).exists_isMinOn hne hcont.continuousOn
      have hd : 0 < d v := by
        apply abs_pos.mpr
        intro he
        have hG : 0 < (g.denominator : ℝ) := Nat.cast_pos.mpr hg
        have hEq := (eq_div_iff hG.ne').mp (sub_eq_zero.mp he :
          v i = (g.shortLimit : ℝ) / g.denominator)
        let wall : (guardGrid g).Wall k :=
          ⟨({i}, g.shortLimit), by
            apply mem_union_right
            apply mem_image.mpr
            exact ⟨(i, g.shortLimit), mem_product.mpr ⟨mem_univ _, List.mem_toFinset.mpr
              (geometryGrid_singleton_mem _ _)⟩, rfl⟩⟩
        apply hm
        refine ⟨v, hv, wall, ?_⟩
        change (g.denominator : ℝ) * (∑ a ∈ ({i} : Finset (Fin k)), v a) = _
        simpa [wall, mul_comm] using hEq
      obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (1 / d v))
      filter_upwards [eventually_ge_atTop n] with N hN u hu _ hstrip
      have hNr : 0 < (N : ℝ) :=
        zero_lt_one.trans ((le_max_left ..).trans_lt (hn.trans_le (Nat.cast_le.mpr hN)))
      have hSmall : 1 / (N : ℝ) < d v := by
        have hh := (div_lt_iff₀ hd).mp
          ((le_max_right ..).trans_lt (hn.trans_le (Nat.cast_le.mpr hN)))
        exact (div_lt_iff₀ hNr).mpr (by simpa [mul_comm] using hh)
      refine (not_lt_of_ge (show d v ≤ d u from hmin hu)) ?_
      have hdist := trimGrid_loss_le (Nat.cast_pos.mp hNr) hg
      dsimp only [d]
      rw [abs_of_neg (sub_neg.mpr hstrip.2)]
      linarith [hstrip.1]
    · exact Eventually.of_forall fun _ u hu => (hne ⟨u, hu⟩).elim
  have hAll : ∀ᶠ N : ℕ in atTop, ∀ k : Fin 8, ∀ j : FineCell J k, ∀ i : Fin k, ok k j i N :=
    eventually_all.mpr fun k => eventually_all.mpr fun j => eventually_all.mpr fun i => hEach k j i
  filter_upwards [hAll] with N hN k hk j u hu hm i
  exact hN ⟨k, by omega⟩ j i u hu hm

theorem trimScore_eq_of_unmarked {g : DS6.Grid} (hg : 0 < g.denominator)
    {J N k : ℕ} (hN : 0 < N) (hCover : TrimCovered g J N) (hk : k ≤ 7)
    (D : Table) {j : FineCell J k} {u : Fin k → ℝ}
    (hu : u ∈ enlargedCell (guardGrid g) j) (hm : ¬cellMarked (guardGrid g) j) :
    D.score (trimGrid N g) (.composite k u) = D.score g (.composite k u) :=
  trimGrid_score_eq hN hg D u (hCover k hk j u hu hm)

theorem trimMean_error {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7) {J N : ℕ} (hJ : 0 < J) (hN : 0 < N)
    (hCover : TrimCovered g J N) (D : Table) {B : ℝ}
    (hB : ScoreBound (D.score g) B) (hTrim : ScoreBound (D.score (trimGrid N g)) B) :
    |typeMean t (D.score (trimGrid N g)) - typeMean t (D.score g)| ≤
      2 * B * typeMean t (boundaryScore (guardGrid g) J) := by
  let G := guardGrid g
  have hV := guardGrid_valid hg (ht'.le.trans (by norm_num))
  have ht₀ : 0 ≤ (G.exponent : ℝ) := by
    rw [show G.exponent = t from hV.exponent_eq]
    exact_mod_cast (show (0 : ℚ) ≤ t by linarith)
  have hBoundary : TypeBoundedMeasurable (boundaryScore G J) :=
    ⟨1, zero_le_one, fun k _ => ⟨boundaryScore_measurable G J k, fun u => by
      change |(if cellMarked G (fineCellOf J u) then (1 : ℝ) else 0)| ≤ 1
      split_ifs <;> norm_num⟩⟩
  have hh := typeMean_abs_sub_le hV ht ht'
    (ChamberScore.typeBoundedMeasurable (trimGrid_chamberScore hN hg D))
    (ChamberScore.typeBoundedMeasurable (table_chamberScore hg D))
    (typeBoundedMeasurable_smul hBoundary (2 * B))
    (by simp [Table.score, boundaryScore]) (fun k hk u hu => by
      let v := DS5Plan.closeSlice u
      have hk' : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
      have hClosed : v ∈ closedTypes G (k + 1) := by
        refine ⟨hu.1, DS5Profile.closeAt_sum 1 u, ?_⟩
        rw [show G.exponent = t from hV.exponent_eq]
        exact hu.2
      have hCell : v ∈ enlargedCell G (fineCellOf J v) :=
        mem_enlargedCell_of_close hJ hClosed (closedTypes_coord ht₀ hClosed)
          (fun i => by simp [show 0 ≤ (2 : ℝ) / J by positivity])
      change |D.score (trimGrid N g) (.composite (k + 1) v) - D.score g (.composite (k + 1) v)| ≤
        2 * B * (if cellMarked G (fineCellOf J v) then (1 : ℝ) else 0)
      split_ifs with hm
      · rw [mul_one]
        exact (abs_sub _ _).trans ((add_le_add (hTrim.2.2 _ hk' _) (hB.2.2 _ hk' _)).trans_eq (by ring))
      · rw [trimScore_eq_of_unmarked hg.denominator_pos hN hCover hk' D hCell hm]
        simp)
  simpa only [typeMean_smul] using hh

end

end Goldbach.DS7
