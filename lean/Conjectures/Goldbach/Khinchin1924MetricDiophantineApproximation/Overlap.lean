import Mathlib
-- Adapted from Khintchine1924MetricDiophantineApproximation/Overlap.lean, Apache-2.0.

open MeasureTheory Filter Topology
open Metric

namespace Khinchin1924Aux

private noncomputable def gridPoint (n k : ℕ) : UnitAddCircle :=
  ↑((k : ℝ) / n)

private noncomputable def torsionGrid (n : ℕ) : Finset UnitAddCircle :=
  (Finset.range n).image (gridPoint n)

private theorem mem_torsionGrid {n : ℕ} (hn : 0 < n) {x : UnitAddCircle} :
    x ∈ torsionGrid n ↔ n • x = 0 := by
  rw [AddCircle.nsmul_eq_zero_iff hn]
  simp [torsionGrid, gridPoint]

private theorem card_torsionGrid_le (n : ℕ) : (torsionGrid n).card ≤ n := by
  simpa [torsionGrid] using
    (Finset.card_image_le (s := Finset.range n) (f := gridPoint n))

private noncomputable def orderCenters (n : ℕ) : Finset UnitAddCircle :=
  (torsionGrid n).filter fun x => addOrderOf x = n

private theorem mem_orderCenters {n : ℕ} (hn : 0 < n) {x : UnitAddCircle} :
    x ∈ orderCenters n ↔ addOrderOf x = n := by
  rw [orderCenters, Finset.mem_filter, mem_torsionGrid hn]
  exact ⟨And.right, fun h => ⟨h ▸ addOrderOf_nsmul_eq_zero x, h⟩⟩

private theorem card_orderCenters {n : ℕ} (hn : 0 < n) :
    (orderCenters n).card = n.totient := by
  have h : (↑(orderCenters n) : Set UnitAddCircle) = {x | addOrderOf x = n} :=
    Set.ext fun _ => mem_orderCenters hn
  calc
    _ = Nat.card (↑(orderCenters n) : Set UnitAddCircle) := by simp
    _ = _ := by rw [h]; exact AddCircle.card_addOrderOf_eq_totient (p := (1 : ℝ))

private theorem approx_eq_union {n : ℕ} (hn : 0 < n) (u : ℝ) :
    approxAddOrderOf UnitAddCircle n u = ⋃ x ∈ orderCenters n, ball x u := by
  ext z
  simp only [mem_approx_add_orderOf_iff, Set.mem_iUnion, exists_prop, mem_orderCenters hn]

private theorem ball_measure (x : UnitAddCircle) (u : ℝ) :
    volume (ball x u) = ENNReal.ofReal (min 1 (2 * u)) := by
  rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]

private theorem ball_measure_le (x : UnitAddCircle) (u : ℝ) :
    volume (ball x u) ≤ ENNReal.ofReal (2 * u) :=
  (ball_measure x u).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))

private theorem separated_grid {n : ℕ} (hn : 0 < n) {x y : UnitAddCircle}
    (hx : n • x = 0) (hy : n • y = 0) (hne : x ≠ y) :
    1 / (n : ℝ) ≤ dist x y := by
  have hz : n • (x - y) = 0 := by rw [nsmul_sub, hx, hy, sub_self]
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  have hfin : IsOfFinAddOrder (x - y) :=
    addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hn)
  have hbound := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfin (sub_ne_zero.mpr hne)
  rw [dist_eq_norm, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  rw [nsmul_eq_mul] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd hn hd) (norm_nonneg _))

theorem measure_approx_le (ψ : ℕ → ℝ) (hψ0 : ∀ q : ℕ, 0 ≤ ψ q) {q : ℕ} (hq : 0 < q) :
    MeasureTheory.volume (approxAddOrderOf UnitAddCircle q (ψ q / q)) ≤ ENNReal.ofReal (2 * ψ q) := by
  classical
  rw [approx_eq_union hq]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ orderCenters q, ENNReal.ofReal (2 * (ψ q / q)) :=
      Finset.sum_le_sum fun x _ => ball_measure_le x _
    _ = ENNReal.ofReal ((orderCenters q).card * (2 * (ψ q / q))) := by
      rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (q : ℝ) * (2 * (ψ q / q)) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast ((Finset.card_filter_le _ _).trans (card_torsionGrid_le q) :
              (orderCenters q).card ≤ q)
          · exact mul_nonneg zero_le_two (div_nonneg (hψ0 q) (Nat.cast_nonneg q))
        _ = _ := by field_simp

theorem measure_approx_ge (ψ : ℕ → ℝ) (hψ0 : ∀ q : ℕ, 0 ≤ ψ q) {q : ℕ} (hq : 0 < q) (hhalf : ψ q ≤ 1 / 2) :
    ENNReal.ofReal (2 * ψ q * (Nat.totient q : ℝ) / q) ≤
      MeasureTheory.volume (approxAddOrderOf UnitAddCircle q (ψ q / q)) := by
  classical
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsum : ψ q / q + ψ q / q ≤ 1 / q := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg q)
  have hdisj : (↑(orderCenters q) : Set UnitAddCircle).PairwiseDisjoint
      (fun x => ball x (ψ q / q)) := by
    intro x hx y hy hne
    apply ball_disjoint_ball
    exact hsum.trans (separated_grid hq
      ((mem_orderCenters hq).mp hx ▸ addOrderOf_nsmul_eq_zero x)
      ((mem_orderCenters hq).mp hy ▸ addOrderOf_nsmul_eq_zero y) hne)
  have hrad : 2 * (ψ q / q) ≤ 1 := by
    linarith [div_le_self (hψ0 q) hqR]
  rw [approx_eq_union hq, measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
  simp_rw [ball_measure, min_eq_right hrad]
  rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, card_orderCenters hq]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

private noncomputable def nearbyGrid (n K : ℕ) : Finset UnitAddCircle :=
  ((Finset.Icc 1 K).image (gridPoint n)) ∪
    ((Finset.Icc 1 K).image fun k => gridPoint n (n - k))

private theorem card_nearbyGrid (n K : ℕ) : (nearbyGrid n K).card ≤ 2 * K := by
  unfold nearbyGrid
  refine (Finset.card_union_le _ _).trans ?_
  have h := Nat.card_Icc 1 K
  calc
    _ ≤ (Finset.Icc 1 K).card + (Finset.Icc 1 K).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by omega

private theorem mem_nearbyGrid {n : ℕ} (hn : 0 < n) {x : UnitAddCircle}
    (hx : n • x = 0) (hne : x ≠ 0) {t : ℝ} (ht : ‖x‖ < t) :
    x ∈ nearbyGrid n ⌊t * n⌋₊ := by
  obtain ⟨m, hm, hmx⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hx
  have heq : gridPoint n m = x := by simpa [gridPoint] using hmx
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hne (by simpa [gridPoint] using heq.symm)
  have hnorm : ‖x‖ = (min m (n - m) : ℕ) / (n : ℝ) := by
    rw [← heq]
    simpa [gridPoint, Nat.mod_eq_of_lt hm] using
      (AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := m) (n := n))
  rw [hnorm, div_lt_iff₀ (Nat.cast_pos.mpr hn)] at ht
  have hfloor := Nat.le_floor ht.le
  rcases le_total m (n - m) with h | h
  · rw [min_eq_left h] at hfloor
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨m, Finset.mem_Icc.mpr ⟨by omega, hfloor⟩, heq⟩)
  · rw [min_eq_right h] at hfloor
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, hfloor⟩,
        (by simpa [Nat.sub_sub_self hm.le] using heq)⟩)

private noncomputable def overlapPairs (q r : ℕ) (t : ℝ) :
    Finset (UnitAddCircle × UnitAddCircle) := by
  classical
  exact ((orderCenters q) ×ˢ (orderCenters r)).filter fun p => dist p.1 p.2 < t

private theorem mem_overlapPairs {q r : ℕ} (hq : 0 < q) (hr : 0 < r) {t : ℝ}
    {p : UnitAddCircle × UnitAddCircle} :
    p ∈ overlapPairs q r t ↔
      (addOrderOf p.1 = q ∧ addOrderOf p.2 = r) ∧ dist p.1 p.2 < t := by
  classical
  simp [overlapPairs, mem_orderCenters hq, mem_orderCenters hr]

private theorem difference_fiber_card {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (t : ℝ) (z : UnitAddCircle) :
    ((overlapPairs q r t).filter fun p => p.1 - p.2 = z).card ≤ q.gcd r := by
  classical
  let F := (overlapPairs q r t).filter fun p => p.1 - p.2 = z
  change F.card ≤ _
  rcases F.eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · simp [h]
  have props : ∀ p ∈ F, (q • p.1 = 0 ∧ r • p.2 = 0) ∧ p.1 - p.2 = z := by
    intro p hp
    obtain ⟨hpair, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨hx, hy⟩, _⟩ := (mem_overlapPairs hq hr).mp hpair
    exact ⟨⟨hx ▸ addOrderOf_nsmul_eq_zero _, hy ▸ addOrderOf_nsmul_eq_zero _⟩, heq⟩
  obtain ⟨⟨hx₀, hy₀⟩, heq₀⟩ := props p₀ hp₀
  apply le_trans _ (card_torsionGrid_le (q.gcd r))
  apply Finset.card_le_card_of_injOn (fun p : UnitAddCircle × UnitAddCircle => p.1 - p₀.1)
  · intro p hp
    obtain ⟨⟨hx, hy⟩, heq⟩ := props p hp
    apply (mem_torsionGrid (Nat.gcd_pos_of_pos_left r hq)).mpr
    have hdiff : p.1 - p₀.1 = p.2 - p₀.2 := by
      rw [sub_eq_iff_eq_add.mp heq, sub_eq_iff_eq_add.mp heq₀]
      abel
    change (q.gcd r) • (p.1 - p₀.1) = 0
    apply gcd_nsmul_eq_zero.mpr
    constructor
    · rw [nsmul_sub, hx, hx₀, sub_self]
    · rw [hdiff, nsmul_sub, hy, hy₀, sub_self]
  · intro p hp p' hp' heq
    have hx : p.1 = p'.1 := sub_left_inj.mp heq
    have hd := (props p hp).2.trans (props p' hp').2.symm
    rw [hx] at hd
    exact Prod.ext hx (sub_right_inj.mp hd)

private theorem card_overlapPairs {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hqr : q ≠ r)
    {t : ℝ} (ht : 0 ≤ t) :
    ((overlapPairs q r t).card : ℝ) ≤ 2 * (q : ℝ) * r * t := by
  classical
  let L := q.lcm r
  have hL : 0 < L := Nat.lcm_pos hq hr
  let K := ⌊t * L⌋₊
  have hmap : ∀ p ∈ overlapPairs q r t, p.1 - p.2 ∈ nearbyGrid L K := by
    intro p hp
    obtain ⟨⟨hx, hy⟩, hdist⟩ := (mem_overlapPairs hq hr).mp hp
    apply mem_nearbyGrid hL
    · have h₁ : addOrderOf p.1 ∣ L := hx ▸ Nat.dvd_lcm_left q r
      have h₂ : addOrderOf p.2 ∣ L := hy ▸ Nat.dvd_lcm_right q r
      rw [nsmul_sub, addOrderOf_dvd_iff_nsmul_eq_zero.mp h₁,
        addOrderOf_dvd_iff_nsmul_eq_zero.mp h₂, sub_self]
    · exact sub_ne_zero.mpr fun e => hqr (hx.symm.trans ((congrArg addOrderOf e).trans hy))
    · rwa [← dist_eq_norm]
  have hc := Finset.card_le_mul_card_image_of_maps_to hmap (q.gcd r)
    (fun z _ => difference_fiber_card hq hr t z)
  have hcount := hc.trans (Nat.mul_le_mul_left (q.gcd r) (card_nearbyGrid L K))
  have hgcd : (q.gcd r : ℝ) * L = q * (r : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm q r
  have hfloor : (K : ℝ) ≤ t * L := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg L))
  calc
    _ ≤ (q.gcd r : ℝ) * (2 * (K : ℝ)) := by exact_mod_cast hcount
    _ ≤ (q.gcd r : ℝ) * (2 * (t * L)) := by gcongr
    _ = 2 * ((q.gcd r : ℝ) * L) * t := by ring
    _ = _ := by rw [hgcd]; ring

private theorem ball_inter_measure_le (x y : UnitAddCircle) (u v : ℝ) :
    volume (ball x u ∩ ball y v) ≤ ENNReal.ofReal (2 * min u v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    exact (measure_mono Set.inter_subset_left).trans (ball_measure_le x u)
  · rw [min_eq_right h]
    exact (measure_mono Set.inter_subset_right).trans (ball_measure_le y v)

theorem overlap (ψ : ℕ → ℝ) (hψ0 : ∀ q : ℕ, 0 ≤ ψ q) {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hqr : q ≠ r) :
    MeasureTheory.volume (approxAddOrderOf UnitAddCircle q (ψ q / q) ∩
      approxAddOrderOf UnitAddCircle r (ψ r / r)) ≤ ENNReal.ofReal (8 * ψ q * ψ r) := by
  classical
  let u := ψ q / q
  let v := ψ r / r
  have hu : 0 ≤ u := div_nonneg (hψ0 q) (Nat.cast_nonneg q)
  have hv : 0 ≤ v := div_nonneg (hψ0 r) (Nat.cast_nonneg r)
  let S := overlapPairs q r (u + v)
  let B (p : UnitAddCircle × UnitAddCircle) := ball p.1 u ∩ ball p.2 v
  have hcover : approxAddOrderOf UnitAddCircle q u ∩ approxAddOrderOf UnitAddCircle r v ⊆
      ⋃ p ∈ S, B p := by
    rintro z ⟨hzq, hzr⟩
    obtain ⟨x, hx, hzx⟩ := mem_approx_add_orderOf_iff.mp hzq
    obtain ⟨y, hy, hzy⟩ := mem_approx_add_orderOf_iff.mp hzr
    apply Set.mem_iUnion₂.mpr
    refine ⟨(x, y), (mem_overlapPairs hq hr).mpr ⟨⟨hx, hy⟩, ?_⟩, hzx, hzy⟩
    apply (dist_triangle x z y).trans_lt
    exact add_lt_add (by rwa [dist_comm]) hzy
  have hprod : (u + v) * min u v ≤ 2 * (u * v) := by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right u v) hu
    have h₂ := mul_le_mul_of_nonneg_left (min_le_left u v) hv
    rw [add_mul]
    linarith only [h₁, h₂, (mul_comm v u)]
  have hqu : (q : ℝ) * u = ψ q := by dsimp [u]; field_simp
  have hrv : (r : ℝ) * v = ψ r := by dsimp [v]; field_simp
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le S B).trans ?_)
  calc
    _ ≤ ∑ _p ∈ S, ENNReal.ofReal (2 * min u v) :=
      Finset.sum_le_sum fun p _ => ball_inter_measure_le p.1 p.2 u v
    _ = ENNReal.ofReal ((S.card : ℝ) * (2 * min u v)) := by
      rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2 * (q : ℝ) * r * (u + v)) * (2 * min u v) :=
          mul_le_mul_of_nonneg_right (card_overlapPairs hq hr hqr (add_nonneg hu hv))
            (mul_nonneg zero_le_two (le_min hu hv))
        _ = (4 * (q : ℝ) * r) * ((u + v) * min u v) := by ring
        _ ≤ (4 * (q : ℝ) * r) * (2 * (u * v)) := by gcongr
        _ = 8 * ((q : ℝ) * u) * ((r : ℝ) * v) := by ring
        _ = _ := by rw [hqu, hrv]

end Khinchin1924Aux
