import Conjectures.Erdos.P838.PosetBayes
import Conjectures.Erdos.P838.PosetCorrection

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset.DenseTest

variable {X : Tree.State} {u v : Pt → ℝ} {m H : ℕ}
variable (D : DenseTest X.s X.μ u v m)

def atomWidthAt (cuts : Finset ℝ) (y : ℝ) : ℝ :=
  ∑ k ∈ cutAtoms cuts, if atomMid cuts k = y then atomLength cuts k else 0

theorem atomWidthAt_nonneg (cuts : Finset ℝ) (y : ℝ) : 0 ≤ atomWidthAt cuts y := by
  refine Finset.sum_nonneg fun k hk => ?_
  split_ifs
  · exact (atomLength_pos hk).le
  · exact le_rfl

theorem atomWidthAt_mid (cuts : Finset ℝ) {k : ℕ} (hk : k ∈ cutAtoms cuts) :
    atomWidthAt cuts (atomMid cuts k) = atomLength cuts k := by
  unfold atomWidthAt
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    exact ite_eq_right (fun he => hjk (atomMid_strictMono.injOn hj hk he))
  · exact fun hn => (hn hk).elim

def eventAt (k e : ℕ) : Tree.Event := (atomMid D.cuts k, e)

def rawEvents (H : ℕ) : Finset Tree.Event :=
  ((cutAtoms D.cuts) ×ˢ Finset.range (H + 1)).image (fun p => D.eventAt p.1 p.2)

theorem mem_rawEvents {o : Tree.Event} : o ∈ D.rawEvents H ↔
    ∃ k ∈ cutAtoms D.cuts, ∃ e ∈ Finset.range (H + 1), D.eventAt k e = o := by
  unfold rawEvents
  simp only [Finset.mem_image, Prod.exists, Finset.mem_product]
  tauto

theorem sum_rawEvents (f : Tree.Event → ℝ) :
    ∑ o ∈ D.rawEvents H, f o = ∑ k ∈ cutAtoms D.cuts, ∑ e ∈ Finset.range (H + 1), f (D.eventAt k e) := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => D.eventAt p.1 p.2)
      (↑((cutAtoms D.cuts) ×ˢ Finset.range (H + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    have hp' := (Finset.mem_product.mp hp).1
    have hq' := (Finset.mem_product.mp hq).1
    have he₁ : atomMid D.cuts p.1 = atomMid D.cuts q.1 := congrArg (fun o : Tree.Event => o.1) he
    have he₂ : p.2 = q.2 := congrArg (fun o : Tree.Event => o.2) he
    exact Prod.ext (atomMid_strictMono.injOn hp' hq' he₁) he₂
  rw [rawEvents, Finset.sum_image hinj, Finset.sum_product]

def likelihood (o : Tree.Event) (i : Pt) : ℝ :=
  if D.symbol o.1 i = o.2 then atomWidthAt D.cuts o.1 * D.cellDensity o.1 i else 0

theorem likelihood_nonneg (o : Tree.Event) {i : Pt} (hi : i ∈ X.s) : 0 ≤ D.likelihood o i := by
  unfold likelihood
  split_ifs
  · exact mul_nonneg (atomWidthAt_nonneg D.cuts o.1) (D.cellDensity_nonneg o.1 hi)
  · exact le_rfl

theorem likelihood_atom {k : ℕ} (hk : k ∈ cutAtoms D.cuts) (e : ℕ) (i : Pt) :
    D.likelihood (D.eventAt k e) i = (if D.symbol (atomMid D.cuts k) i = e then
      atomLength D.cuts k * D.cellDensity (atomMid D.cuts k) i else 0) := by
  simp only [likelihood, eventAt, atomWidthAt_mid D.cuts hk]

theorem row_atom (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H)
    {k : ℕ} (hk : k ∈ cutAtoms D.cuts) {i : Pt} (hi : i ∈ X.s) :
    ∑ e ∈ Finset.range (H + 1), D.likelihood (D.eventAt k e) i =
      atomLength D.cuts k * D.cellDensity (atomMid D.cuts k) i := by
  simp only [D.likelihood_atom hk, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (D.symbol_le hh _ hi)))]

theorem row_total (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H)
    {i : Pt} (hi : i ∈ X.s) : ∑ o ∈ D.rawEvents H, D.likelihood o i = 1 := by
  rw [D.sum_rawEvents]
  have he : (∑ k ∈ cutAtoms D.cuts, ∑ e ∈ Finset.range (H + 1), D.likelihood (D.eventAt k e) i) =
      ∑ k ∈ cutAtoms D.cuts, atomLength D.cuts k * D.cellDensity (cutValue D.cuts k) i := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [D.row_atom hh hk hi, D.cellDensity_atom hk (atomMid_mem hk) hi]
  rw [he, D.sum_cellDensity hi]

def sensor (D : DenseTest X.s X.μ u v m) (H : ℕ)
    (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H) : Tree.Sensor X :=
  Tree.bayesSensor X (D.rawEvents H) D.likelihood (fun o _ _ hi => D.likelihood_nonneg o hi)
    (fun _ hi => D.row_total hh hi)

theorem observationMass_atom {k : ℕ} (hk : k ∈ cutAtoms D.cuts) (e : ℕ) :
    Tree.observationMass X D.likelihood (D.eventAt k e) = atomLength D.cuts k * D.symbolDensity (atomMid D.cuts k) e := by
  unfold Tree.observationMass symbolDensity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [likelihood_atom D hk]
  split_ifs
  · ring
  · simp

theorem atomMid_unit {k : ℕ} (hk : k ∈ cutAtoms D.cuts) : atomMid D.cuts k ∈ Set.Ico (0 : ℝ) 1 := by
  have h : k < D.cuts.card - 1 := Finset.mem_range.mp hk
  refine ⟨(D.atomLeft_mem hk).1.trans (atomMid_mem hk).1, ?_⟩
  exact (atomMid_mem hk).2.trans_le (D.cuts_bounds _ (cutValue_mem (by omega))).2

theorem sensor_support (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H)
    {o : Tree.Event} (ho : o ∈ (D.sensor H hh).obs) {i : Pt} :
    i ∈ ((D.sensor H hh).step o).s ↔ i ∈ X.s ∧ 0 < D.likelihood o i := by
  exact (congrArg (i ∈ ·) (Tree.bayesSensor_support _ _ ho)).to_iff.trans Tree.mem_bayesSupport

theorem sensor_same_cell (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H)
    {o : Tree.Event} (ho : o ∈ (D.sensor H hh).obs) {i j : Pt}
    (hi : i ∈ ((D.sensor H hh).step o).s) (hj : j ∈ ((D.sensor H hh).step o).s) (hij : reversal u v i j) :
    cellAt X.s X.μ u v m i = cellAt X.s X.μ u v m j := by
  obtain ⟨hi, hip⟩ := (D.sensor_support hh ho).mp hi
  obtain ⟨hj, hjp⟩ := (D.sensor_support hh ho).mp hj
  have hsym {a : Pt} (ha : 0 < D.likelihood o a) : D.symbol o.1 a = o.2 := by
    unfold likelihood at ha
    by_contra hn
    exact (lt_irrefl (0 : ℝ)) (by rwa [ite_eq_right hn] at ha)
  exact D.reversed_same_symbol_same_cell X.law hi hj hij ((hsym hip).trans (hsym hjp).symm)

theorem observationMass_eq (o : Tree.Event) :
    Tree.observationMass X D.likelihood o = atomWidthAt D.cuts o.1 * D.symbolDensity o.1 o.2 := by
  unfold Tree.observationMass likelihood symbolDensity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · ring
  · simp

theorem sensor_mean_Y (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H) :
    ∑ o ∈ (D.sensor H hh).obs, (D.sensor H hh).pr o * o.1 = 1 / 2 := by
  calc
    _ = ∑ o ∈ D.rawEvents H, Tree.observationMass X D.likelihood o * o.1 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun o ho hn => ?_
      have hn' : ¬ 0 < Tree.observationMass X D.likelihood o := fun h => hn (Finset.mem_filter.mpr ⟨ho, h⟩)
      change Tree.observationMass X D.likelihood o * o.1 = 0
      rw [le_antisymm (le_of_not_gt hn') (Tree.observationMass_nonneg (fun o _ _ hi => D.likelihood_nonneg o hi) ho),
        zero_mul]
    _ = ∑ k ∈ cutAtoms D.cuts, atomLength D.cuts k * atomMid D.cuts k := by
      rw [D.sum_rawEvents]
      refine Finset.sum_congr rfl fun k hk => ?_
      have he (e : ℕ) : (D.eventAt k e).1 = atomMid D.cuts k := rfl
      simp only [he, ← Finset.sum_mul]
      congr 1
      simp_rw [D.observationMass_atom hk, ← Finset.mul_sum]
      rw [D.sum_symbolDensity hh (D.atomMid_unit hk), mul_one]
    _ = _ := by
      have h₀ : 0 ∈ D.cuts := by unfold cuts observationCuts; simp
      have h₁ : 1 ∈ D.cuts := by unfold cuts observationCuts; simp
      simpa using sum_atomMoment h₀ h₁ D.cuts_bounds

theorem sensor_condMean_Y (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H)
    {i : Pt} (hi : i ∈ X.s) :
    ∑ o ∈ (D.sensor H hh).obs, D.likelihood o i * o.1 =
      D.cellLeft (cellAt X.s X.μ u v m i) + D.cellWeight (cellAt X.s X.μ u v m i) / 2 := by
  let c := cellAt X.s X.μ u v m i
  have hc : c ∈ cellSet X.s X.μ u v m := cell_mem hi
  have hl : D.cellLeft c ∈ D.cuts := Finset.mem_union_left _ (Finset.mem_union_right _ (intervalCuts_left_mem hc))
  have hr : D.cellLeft c + D.cellWeight c ∈ D.cuts :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (intervalCuts_right_mem hc))
  have hpos := D.cellLaw.feasible.pos c hc
  calc
    _ = ∑ o ∈ D.rawEvents H, D.likelihood o i * o.1 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun o ho hn => ?_
      have hn' : ¬ 0 < Tree.observationMass X D.likelihood o := fun h => hn (Finset.mem_filter.mpr ⟨ho, h⟩)
      have hle := Finset.single_le_sum (s := X.s) (f := fun j => X.μ j * D.likelihood o j)
        (fun j hj => mul_nonneg (X.law.pos j hj).le (D.likelihood_nonneg o hj)) hi
      change X.μ i * D.likelihood o i ≤ Tree.observationMass X D.likelihood o at hle
      have hz : D.likelihood o i = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right (by linarith [le_of_not_gt hn']) (X.law.pos i hi)) (D.likelihood_nonneg o hi)
      rw [hz, zero_mul]
    _ = ∑ k ∈ cutAtoms D.cuts, atomLength D.cuts k * D.cellDensity (atomMid D.cuts k) i * atomMid D.cuts k := by
      rw [D.sum_rawEvents]
      refine Finset.sum_congr rfl fun k hk => ?_
      have he (e : ℕ) : (D.eventAt k e).1 = atomMid D.cuts k := rfl
      simp only [he, ← Finset.sum_mul, D.row_atom hh hk hi]
    _ = ((D.cellLeft c + D.cellWeight c)^2 / 2 - (D.cellLeft c)^2 / 2) * (D.cellWeight c)⁻¹ := by
      rw [← sum_atomMoment_interval hl hr (le_add_of_nonneg_right hpos.le), Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold cellDensity
      dsimp only
      split_ifs <;> ring
    _ = _ := by
      change _ = D.cellLeft c + D.cellWeight c / 2
      field_simp [hpos.ne']
      ring

theorem sensor_logGain_eq (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H)
    {o : Tree.Event} (ho : o ∈ (D.sensor H hh).obs) {i : Pt} (hi : i ∈ ((D.sensor H hh).step o).s) :
    Real.log (((D.sensor H hh).step o).μ i / X.μ i) =
      -Real.log (D.cellWeight (cellAt X.s X.μ u v m i)) - Real.log (D.symbolDensity o.1 o.2) := by
  obtain ⟨his, hlike⟩ := (D.sensor_support hh ho).mp hi
  have hw : 0 < atomWidthAt D.cuts o.1 := by
    by_contra hw
    have he := le_antisymm (le_of_not_gt hw) (atomWidthAt_nonneg D.cuts o.1)
    unfold likelihood at hlike
    simp [he] at hlike
  have hsym : D.symbol o.1 i = o.2 := by
    unfold likelihood at hlike
    by_contra hn
    rw [ite_eq_right hn] at hlike
    exact (lt_irrefl (0 : ℝ)) hlike
  have hc : D.cellDensity o.1 i = (D.cellWeight (cellAt X.s X.μ u v m i))⁻¹ := by
    rw [likelihood, ite_eq_left hsym] at hlike
    unfold cellDensity at *
    dsimp only at *
    split_ifs with h
    · rfl
    · rw [ite_eq_right h, mul_zero] at hlike
      exact (lt_irrefl (0 : ℝ) hlike).elim
  have hπ := X.law.pos i his
  have ha := D.cellLaw.feasible.pos _ (cell_mem his)
  have ho_pos : 0 < Tree.observationMass X D.likelihood o := (Finset.mem_filter.mp ho).2
  rw [D.observationMass_eq] at ho_pos
  have hs := pos_of_mul_pos_right ho_pos hw.le
  have hpost := Tree.bayesSensor_posterior (fun o _ _ hi => D.likelihood_nonneg o hi) (fun _ hi => D.row_total hh hi) ho i
  change ((D.sensor H hh).step o).μ i = X.μ i * D.likelihood o i / Tree.observationMass X D.likelihood o at hpost
  rw [hpost, likelihood, ite_eq_left hsym, D.observationMass_eq, hc]
  have he : (X.μ i * (atomWidthAt D.cuts o.1 * (D.cellWeight (cellAt X.s X.μ u v m i))⁻¹) /
    (atomWidthAt D.cuts o.1 * D.symbolDensity o.1 o.2) / X.μ i) =
      (D.cellWeight (cellAt X.s X.μ u v m i))⁻¹ / D.symbolDensity o.1 o.2 := by
    field_simp [hπ.ne', hw.ne', ha.ne', hs.ne']
  rw [he, Real.log_div (inv_ne_zero ha.ne') hs.ne', Real.log_inv]

theorem sensor_logGain_ge (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H)
    {o : Tree.Event} (ho : o ∈ (D.sensor H hh).obs) {i : Pt} (hi : i ∈ ((D.sensor H hh).step o).s) :
    -Real.log (D.cellWeight (cellAt X.s X.μ u v m i)) ≤ Real.log (((D.sensor H hh).step o).μ i / X.μ i) := by
  have hor : o ∈ D.rawEvents H := (Finset.mem_filter.mp ho).1
  obtain ⟨k, hk, e, he, rfl⟩ := D.mem_rawEvents.mp hor
  rw [D.sensor_logGain_eq hh ho hi]
  have hs := Finset.single_le_sum (s := Finset.range (H + 1)) (f := D.symbolDensity (atomMid D.cuts k))
    (fun j _ => D.symbolDensity_nonneg X.law _ j) he
  rw [D.sum_symbolDensity hh (D.atomMid_unit hk)] at hs
  have hlog := Real.log_nonpos (D.symbolDensity_nonneg X.law _ _) hs
  dsimp only [eventAt]
  linarith

theorem symbolDensity_atom (k : ℕ) (hk : k ∈ cutAtoms D.cuts) (e : ℕ) :
    D.symbolDensity (atomMid D.cuts k) e = D.symbolDensity (cutValue D.cuts k) e := by
  unfold symbolDensity
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [D.symbol_atom hk (atomMid_mem hk) hi, D.cellDensity_atom hk (atomMid_mem hk) hi]

theorem sensor_expected_logGain (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H) :
    let Z := D.sensor H hh
    (∑ o ∈ Z.obs, Z.pr o * ∑ i ∈ (Z.step o).s, (Z.step o).μ i * Real.log ((Z.step o).μ i / X.μ i)) =
      D.cellCost + D.supplementEntropy H := by
  let Z := D.sensor H hh
  let f : Pt → ℝ := fun i => -Real.log (D.cellWeight (cellAt X.s X.μ u v m i))
  let g : Tree.Event → ℝ := fun o => -Real.log (D.symbolDensity o.1 o.2)
  change (∑ o ∈ Z.obs, Z.pr o * ∑ i ∈ (Z.step o).s, (Z.step o).μ i * Real.log ((Z.step o).μ i / X.μ i)) = _
  have hcost : ∑ i ∈ X.s, X.μ i * f i = D.cellCost := by
    unfold cellCost
    let b := cellAt X.s X.μ u v m
    have he : @Finset.image Pt (ℕ × ℕ) (Classical.decEq _) b X.s = cellSet X.s X.μ u v m := by
      unfold cellSet
      ext j
      simp [b]
    rw [← he, cost_pushLaw]
    rfl
  have hsup : ∑ o ∈ Z.obs, Z.pr o * g o = D.supplementEntropy H := by
    calc
      _ = ∑ o ∈ D.rawEvents H, Tree.observationMass X D.likelihood o * g o := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun o ho hn => ?_
        have hn' : ¬ 0 < Tree.observationMass X D.likelihood o := fun h => hn (Finset.mem_filter.mpr ⟨ho, h⟩)
        change Tree.observationMass X D.likelihood o * g o = 0
        rw [le_antisymm (le_of_not_gt hn') (Tree.observationMass_nonneg (fun o _ _ hi => D.likelihood_nonneg o hi) ho),
          zero_mul]
      _ = _ := by
        rw [D.sum_rawEvents]
        unfold supplementEntropy
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [D.observationMass_atom hk]
        dsimp only [g, eventAt]
        rw [D.symbolDensity_atom k hk e]
        unfold Real.negMulLog
        ring
  calc
    _ = ∑ o ∈ Z.obs, ((Z.pr o * ∑ i ∈ (Z.step o).s, (Z.step o).μ i * f i) + Z.pr o * g o) := by
      refine Finset.sum_congr rfl fun o ho => ?_
      have he : ∑ i ∈ (Z.step o).s, (Z.step o).μ i * Real.log ((Z.step o).μ i / X.μ i) =
          ∑ i ∈ (Z.step o).s, (Z.step o).μ i * (f i + g o) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [D.sensor_logGain_eq hh ho hi]
        unfold f g
        ring
      rw [he]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (Z.step o).law.total, one_mul]
    _ = _ := by rw [Finset.sum_add_distrib, Z.mean, hcost, hsup]

theorem sensor_expected_logGain_le (hh : ∀ C ∈ chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H)
    {ε : ℝ} (hε : D.supplementEntropy H ≤ ε) :
    let Z := D.sensor H hh
    (∑ o ∈ Z.obs, Z.pr o * ∑ i ∈ (Z.step o).s, (Z.step o).μ i * Real.log ((Z.step o).μ i / X.μ i)) ≤
      D.cellCost + ε := by
  dsimp only
  rw [D.sensor_expected_logGain hh]
  exact add_le_add le_rfl hε

end Erdos838.Poset.DenseTest
