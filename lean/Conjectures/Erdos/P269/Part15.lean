import Conjectures.Erdos.P269.Part14
noncomputable section
/- Inlined local module MainFilterTerminal. -/
section




/-! Terminal strict ceilings, their exact crossing arc, and support and drift bounds. -/
namespace Erdos269Proof

open scoped Classical

theorem main_ceiling_positive_crossing (v ε : ℝ) (hε : 0 ≤ ε) (hε' : ε < 1) :
    ⌈v + ε⌉ - ⌈v⌉ = predicateBit (Int.fract (-v) < ε) := by
  have hgap : Int.fract (-v) = (⌈v⌉ : ℝ) - v := by
    simp [Int.fract, Int.floor_neg]
    ring
  have hlo : ⌈v⌉ ≤ ⌈v + ε⌉ := Int.ceil_mono (le_add_of_nonneg_right hε)
  have hhi : ⌈v + ε⌉ ≤ ⌈v⌉ + 1 := by
    apply Int.ceil_le.mpr
    push_cast
    linarith [Int.le_ceil v]
  rw [hgap]
  by_cases hcross : (⌈v⌉ : ℝ) - v < ε
  · have hlt : ⌈v⌉ < ⌈v + ε⌉ := Int.lt_ceil.mpr (by linarith)
    simp [predicateBit, hcross]
    omega
  · have heq : ⌈v + ε⌉ ≤ ⌈v⌉ := Int.ceil_le.mpr (by linarith)
    simp [predicateBit, hcross]
    omega

noncomputable def mainCeilingCrossing (v ε : ℝ) : ℤ :=
  if 0 ≤ ε then predicateBit (Int.fract (-v) < ε)
  else -predicateBit (Int.fract (-(v + ε)) < -ε)

theorem main_ceiling_crossing (v ε : ℝ) (hε : |ε| < 1) :
    ⌈v + ε⌉ - ⌈v⌉ = mainCeilingCrossing v ε := by
  by_cases hsign : 0 ≤ ε
  · simpa [mainCeilingCrossing, hsign] using
      main_ceiling_positive_crossing v ε hsign ((abs_lt.mp hε).2)
  · have hε₀ : 0 ≤ -ε := by linarith
    have hε₁ : -ε < 1 := by linarith [(abs_lt.mp hε).1]
    have h := main_ceiling_positive_crossing (v + ε) (-ε) hε₀ hε₁
    rw [show v + ε + -ε = v by ring] at h
    simp only [mainCeilingCrossing, ite_eq_right hsign]
    omega

theorem main_terminal_ceiling_exact (v ownPeriod freePeriod : ℝ)
    (m e d : ℤ) (hfree : 0 < freePeriod)
    (hε : |(m : ℝ) * (ownPeriod * e - freePeriod * d) / freePeriod| < 1) :
    ⌈v + (m : ℝ) * ownPeriod * e / freePeriod⌉ - ⌈v⌉ =
      m * d + mainCeilingCrossing v ((m : ℝ) * (ownPeriod * e - freePeriod * d) / freePeriod) := by
  let ε := (m : ℝ) * (ownPeriod * e - freePeriod * d) / freePeriod
  have heq : v + (m : ℝ) * ownPeriod * e / freePeriod = (v + ε) + ((m * d : ℤ) : ℝ) := by
    dsimp [ε]
    push_cast
    field_simp [ne_of_gt hfree]
    <;> ring
  rw [heq, Int.ceil_add_intCast]
  have h := main_ceiling_crossing v ε hε
  change _ = m * d + mainCeilingCrossing v ε
  omega

theorem main_terminal_crossing_predicate (v ε : ℝ) :
    mainCeilingCrossing v ε ≠ 0 ↔
      Int.fract (-v - min ε 0) < |ε| := by
  by_cases hε : 0 ≤ ε
  · rw [min_eq_right hε, abs_of_nonneg hε, sub_zero]
    by_cases h : Int.fract (-v) < ε <;> simp [mainCeilingCrossing, hε, predicateBit, h]
  · rw [min_eq_left (le_of_not_ge hε), abs_of_neg (lt_of_not_ge hε)]
    rw [show -v - ε = -(v + ε) by ring]
    by_cases h : Int.fract (-(v + ε)) < -ε <;> simp [mainCeilingCrossing, hε, predicateBit, h]

theorem main_one_axis_strict_count (period t : ℝ) (hp : 0 < period) (ht : 0 ≤ t) :
    (({z : ℤ | 0 ≤ z ∧ (z : ℝ) * period < t} : Set ℤ).ncard : ℤ) = ⌈t / period⌉ := by
  have hset : ({z : ℤ | 0 ≤ z ∧ (z : ℝ) * period < t} : Set ℤ) =
      Set.Ico (0 : ℤ) ⌈t / period⌉ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Int.lt_ceil, lt_div_iff₀ hp]
  rw [hset, Set.ncard_Ico, Int.card_Ico_of_le _ _ (Int.ceil_nonneg (div_nonneg ht hp.le)),
    sub_zero]

theorem main_terminal_crossing_support {κ A : Type*} (offsets : Finset κ)
    (own : Finset A) (v : κ → A → ℝ) (ε : ℝ) (bound : ℕ)
    (hbound : ∀ a ∈ offsets, (own.filter (fun n =>
      Int.fract (- v a n - min ε 0) < |ε|)).card ≤ bound) :
    (own.filter (fun n => (∑ a ∈ offsets, mainCeilingCrossing (v a n) ε) ≠ 0)).card ≤
      offsets.card * bound := by
  classical
  let visits a := own.filter (fun n => Int.fract (-v a n - min ε 0) < |ε|)
  have hsub : own.filter (fun n => (∑ a ∈ offsets, mainCeilingCrossing (v a n) ε) ≠ 0) ⊆
      offsets.biUnion visits := by
    intro n hn
    obtain ⟨hnown, hnonzero⟩ := Finset.mem_filter.mp hn
    by_contra! hnone
    apply hnonzero
    apply Finset.sum_eq_zero
    intro a ha
    by_contra nz
    exact hnone (Finset.mem_biUnion.mpr ⟨a, ha,
      Finset.mem_filter.mpr ⟨hnown, (main_terminal_crossing_predicate _ _).mp nz⟩⟩)
  calc
    _ ≤ (offsets.biUnion visits).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ offsets, (visits a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ offsets, bound := Finset.sum_le_sum hbound
    _ = _ := by simp

theorem main_terminal_integer_drift {κ : Type*} (offsets : Finset κ)
    (v : κ → ℝ) (ownPeriod freePeriod : ℝ) (m e d : ℤ)
    (hfree : 0 < freePeriod)
    (hε : |(m : ℝ) * (ownPeriod * e - freePeriod * d) / freePeriod| < 1) :
    (∑ a ∈ offsets, (⌈v a + (m : ℝ) * ownPeriod * e / freePeriod⌉ - ⌈v a⌉)) =
      (offsets.card : ℤ) * (m * d) +
        ∑ a ∈ offsets, mainCeilingCrossing (v a)
          ((m : ℝ) * (ownPeriod * e - freePeriod * d) / freePeriod) := by
  simp_rw [main_terminal_ceiling_exact _ ownPeriod _ _ _ _ hfree hε]
  rw [Finset.sum_add_distrib]
  simp

theorem main_rotation_finite_type_neg {θ c : ℝ} {k : ℕ}
    (htype : RotationFiniteType θ k c) : RotationFiniteType (-θ) k c := by
  refine ⟨htype.1, ?_⟩
  intro q hq p
  have heq : (q : ℝ) * (-θ) - (p : ℝ) = - ((q : ℝ) * θ - ((-p : ℤ) : ℝ)) := by
    push_cast
    ring
  rw [heq, abs_neg]
  exact htype.2 q hq (-p)
theorem main_terminal_rotation_bound {κ : Type*} (offsets : Finset κ)
    (v : κ → ℝ) {θ c : ℝ} {k : ℕ}
    (htype : RotationFiniteType θ k c) (hk : 0 < k)
    (N : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    ((((Finset.range N).filter (fun n : ℕ => (∑ a ∈ offsets,
      mainCeilingCrossing (v a + (n : ℝ) * θ) ε) ≠ 0)).card : ℕ) : ℝ) ≤
      offsets.card * (2 * (N : ℝ) * |ε| +
        3 * (1 / c ^ (1 / (k : ℝ)) + 1) * (1 + (N : ℝ)) ^ (1 - 1 / (k : ℝ))) := by
  classical
  let visits a := (Finset.range N).filter (fun n : ℕ =>
    Int.fract (- (v a + (n : ℝ) * θ) - min ε 0) < |ε|)
  have hsub : (Finset.range N).filter (fun n : ℕ => (∑ a ∈ offsets,
      mainCeilingCrossing (v a + (n : ℝ) * θ) ε) ≠ 0) ⊆ offsets.biUnion visits := by
    intro n hn
    obtain ⟨hnrange, hnz⟩ := Finset.mem_filter.mp hn
    by_contra h
    apply hnz
    apply Finset.sum_eq_zero
    intro a ha
    by_contra hcross
    exact h (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr
      ⟨hnrange, (main_terminal_crossing_predicate _ _).mp hcross⟩⟩)
  have hsum : ((offsets.biUnion visits).card : ℝ) ≤ ∑ a ∈ offsets, ((visits a).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (offsets.biUnion visits).card ≤
      ∑ a ∈ offsets, (visits a).card)
  have hb a : ((visits a).card : ℝ) ≤ 2 * (N : ℝ) * |ε| +
      3 * (1 / c ^ (1 / (k : ℝ)) + 1) * (1 + (N : ℝ)) ^ (1 - 1 / (k : ℝ)) := by
    have he (n : ℕ) : - (v a + (n : ℝ) * θ) - min ε 0 =
      (-v a - min ε 0) + (n : ℝ) * (-θ) := by ring
    have heq : (visits a).card = rotationArcCount (-θ) (-v a - min ε 0) N |ε| := by
      simp only [visits, rotationArcCount, he]
    rw [heq]
    exact rotationArcCount_upper_power (main_rotation_finite_type_neg htype) hk (abs_nonneg ε) hε N _
  refine (show (_ : ℝ) ≤ ((offsets.biUnion visits).card : ℝ) by
    exact_mod_cast Finset.card_le_card hsub).trans (hsum.trans ?_)
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat] using
    Finset.sum_le_sum (s := offsets) (fun a _ => hb a)
end Erdos269Proof




end

/- Inlined local module MainFilterTerminalSource. -/
section



/-! Evaluating an actual mixed source count with exactly one free axis. -/
namespace Erdos269Proof

open scoped Classical

noncomputable def mainTerminalOffsets {κ : Type*} [Fintype κ] (l r : κ → ℤ) (m : ℤ) :
    Finset (κ → ℤ) :=
  Fintype.piFinset (fun k => Finset.Ico (m * l k) (m * r k))

theorem main_terminal_offset_card {κ : Type*} [Fintype κ] (l r : κ → ℤ) (m : ℤ)
    (hm : 0 ≤ m) (hlr : ∀ k, l k ≤ r k) :
    ((mainTerminalOffsets l r m).card : ℤ) = ∏ k, m * (r k - l k) := by
  rw [mainTerminalOffsets, Fintype.card_piFinset, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro k hk
  rw [Int.card_Ico_of_le _ _ (mul_le_mul_of_nonneg_left (hlr k) hm), mul_sub]

theorem main_terminal_source_eval {κ : Type*} [Fintype κ]
    (period t : ℝ) (hp : 0 < period) (weight : κ → ℝ)
    (l r : κ → ℤ) (m : ℤ)
    (hpositive : ∀ a ∈ mainTerminalOffsets l r m, 0 ≤ t - mainLogRow weight a) :
    mainSourceCount (fun k : Option κ => k.elim period weight)
        (fun k => k.elim ⟨0, none⟩ (fun j => ⟨l j, some (r j)⟩)) m t =
      ∑ a ∈ mainTerminalOffsets l r m, ⌈(t - mainLogRow weight a) / period⌉ := by
  classical
  let offset := mainTerminalOffsets l r m
  let B (k : Option κ) := k.elim (MainFilterAxis.mk 0 none) (fun j => ⟨l j, some (r j)⟩)
  let wgt (k : Option κ) := k.elim period weight
  let v (a : κ → ℤ) := (t - mainLogRow weight a) / period
  let lift (a : κ → ℤ) (z : ℤ) (k : Option κ) := k.elim z a
  let points (a : κ → ℤ) := (Finset.Ico 0 ⌈v a⌉).image (lift a)
  have hlog (a : κ → ℤ) (z : ℤ) :
      mainLogRow wgt (lift a z) = (z : ℝ) * period + mainLogRow weight a := by
    simp [mainLogRow, Fintype.sum_option, wgt, lift]
  have hoff (a : κ → ℤ) :
      a ∈ offset ↔ ∀ k, m * l k ≤ a k ∧ a k < m * r k := by
    simp only [offset, mainTerminalOffsets, Fintype.mem_piFinset, Finset.mem_Ico]
  have hpoint (a : κ → ℤ) (z : ℤ) :
      lift a z ∈ mainSourceSet wgt B m t ↔ a ∈ offset ∧ z ∈ Finset.Ico 0 ⌈v a⌉ := by
    change ((∀ j, (B j).Allows m (lift a z j)) ∧ mainLogRow wgt (lift a z) < t) ↔ _
    rw [hlog, hoff, Finset.mem_Ico, Int.lt_ceil]
    dsimp only [v]
    rw [lt_div_iff₀ hp]
    constructor
    · rintro ⟨haxis, hsum⟩
      refine ⟨fun k => ?_, ?_, by linarith⟩
      · simpa [B, lift, MainFilterAxis.Allows] using haxis (some k)
      · simpa [B, lift, MainFilterAxis.Allows] using haxis none
    · rintro ⟨ha, hz, hv⟩
      refine ⟨fun j => ?_, by linarith⟩
      cases j with
      | none => simpa [B, lift, MainFilterAxis.Allows] using hz
      | some k => simpa [B, lift, MainFilterAxis.Allows] using ha k
  have hset : mainSourceSet wgt B m t = (offset.biUnion points : Set (Option κ → ℤ)) := by
    ext z
    change z ∈ mainSourceSet wgt B m t ↔ z ∈ offset.biUnion points
    constructor
    · intro hz
      let a : κ → ℤ := fun k => z (some k)
      have heq : lift a (z none) = z := by
        funext k
        cases k <;> rfl
      have hz' : lift a (z none) ∈ mainSourceSet wgt B m t := by rwa [heq]
      obtain ⟨ha, hb⟩ := (hpoint a (z none)).mp hz'
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨z none, hb, heq⟩⟩
    · intro hz
      obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      exact (hpoint a u).mpr ⟨ha, hu⟩
  have hdisj : (offset : Set (κ → ℤ)).PairwiseDisjoint points := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    obtain ⟨x, hx, rx⟩ := Finset.mem_image.mp hza
    obtain ⟨y, hy, ry⟩ := Finset.mem_image.mp hzb
    apply hab
    funext k
    exact congrFun (rx.trans ry.symm) (some k)
  have hcard (a : κ → ℤ) (ha : a ∈ offset) : ((points a).card : ℤ) = ⌈v a⌉ := by
    rw [show (points a).card = (Finset.Ico 0 ⌈v a⌉).card from
      Finset.card_image_of_injective _ (fun x y h => congrFun h none)]
    rw [Int.card_Ico_of_le _ _ (Int.ceil_nonneg (div_nonneg (hpositive a ha) hp.le)), sub_zero]
  change ((mainSourceSet wgt B m t).ncard : ℤ) = ∑ a ∈ offset, ⌈v a⌉
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion hdisj, Nat.cast_sum]
  exact Finset.sum_congr rfl hcard

theorem main_terminal_source_difference_exact {κ : Type*} [Fintype κ]
    (period ownPeriod t : ℝ) (hp : 0 < period) (weight : κ → ℝ)
    (l r : κ → ℤ) (m e d : ℤ)
    (hsource : ∀ a ∈ mainTerminalOffsets l r m, 0 ≤ t - mainLogRow weight a)
    (hshift : ∀ a ∈ mainTerminalOffsets l r m,
      0 ≤ t + (m : ℝ) * ownPeriod * e - mainLogRow weight a)
    (hε : |(m : ℝ) * (ownPeriod * e - period * d) / period| < 1) :
    let wgt : Option κ → ℝ := fun k => k.elim period weight
    let box : Option κ → MainFilterAxis := fun k => k.elim ⟨0, none⟩ (fun j => ⟨l j, some (r j)⟩)
    mainSourceCount wgt box m (t + (m : ℝ) * ownPeriod * e) -
        mainSourceCount wgt box m t =
      ((mainTerminalOffsets l r m).card : ℤ) * (m * d) +
          ∑ a ∈ mainTerminalOffsets l r m,
            mainCeilingCrossing ((t - mainLogRow weight a) / period)
              ((m : ℝ) * (ownPeriod * e - period * d) / period) := by
  dsimp
  rw [main_terminal_source_eval period _ hp weight l r m hshift,
    main_terminal_source_eval period _ hp weight l r m hsource, ← Finset.sum_sub_distrib]
  have heq (a : κ → ℤ) :
      (t + (m : ℝ) * ownPeriod * e - mainLogRow weight a) / period =
        (t - mainLogRow weight a) / period + (m : ℝ) * ownPeriod * e / period := by
    rw [← add_div]
    congr 1
    ring
  simp_rw [heq]
  exact main_terminal_integer_drift (mainTerminalOffsets l r m)
    (fun a => (t - mainLogRow weight a) / period) ownPeriod period m e d hp hε
end Erdos269Proof




end

/- Inlined local module MainFilterBoundedDrift. -/
section


/-! The finite last-free-axis strips become constant once the cutoff exceeds their box. -/
namespace Erdos269Proof

open scoped Classical

theorem main_bounded_box_source_constant {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (hp : ∀ j, 0 ≤ period j)
    (box : ι → MainFilterAxis) (upper : ι → ℤ) (hupper : ∀ j, (box j).upper = some (upper j))
    (m : ℤ) (t : ℝ)
    (ht : (∑ j, ((m * upper j : ℤ) : ℝ) * period j) < t) :
    mainSourceCount period box m t =
      ∏ j, (((m * upper j - m * (box j).lower : ℤ).toNat : ℕ) : ℤ) := by
  let points := Fintype.piFinset (fun j => Finset.Ico (m * (box j).lower) (m * upper j))
  have hmem (z : ι → ℤ) : z ∈ points ↔ ∀ j, (box j).Allows m (z j) := by
    simp [points, Fintype.mem_piFinset, Finset.mem_Ico, MainFilterAxis.Allows, hupper]
  have heq : mainSourceSet period box m t = (points : Set (ι → ℤ)) := by
    ext z
    change ((∀ j, (box j).Allows m (z j)) ∧ mainLogRow period z < t) ↔ z ∈ points
    rw [hmem]
    constructor
    · exact And.left
    · intro hz
      refine ⟨hz, ?_⟩
      have hu (j : ι) : (z j : ℝ) ≤ ((m * upper j : ℤ) : ℝ) := by
        exact_mod_cast ((hz j).2 (upper j) (by simp [hupper])).le
      have hsum : mainLogRow period z ≤ ∑ j, ((m * upper j : ℤ) : ℝ) * period j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hu j) (hp j))
      exact hsum.trans_lt ht
  rw [mainSourceCount, heq, Set.ncard_coe_finset]
  simp only [points, Fintype.card_piFinset, Nat.cast_prod, Int.card_Ico]

end Erdos269Proof

end

/- Inlined local module MainFilterRowCutoff. -/
section




/-! One cutoff bound for every discarded finite strip and terminal box in a row. -/
namespace Erdos269Proof

open Filter
open scoped Classical

def mainRowEndpointCap (ι : Type*) [Fintype ι] (bands : ℕ) (stepCap : ℤ) : ℤ :=
  ((Fintype.card ι * (bands + 1) + 1 : ℕ) : ℤ) * stepCap

def mainRowCutoffReady {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (ownPeriod : ℝ) (bands : ℕ) (stepCap : ℤ) (e m n : ℤ) : Prop :=
  (m : ℝ) * ((mainRowEndpointCap ι bands stepCap : ℝ) * (∑ j, period j) +
    |ownPeriod * e|) < ownPeriod * n

theorem main_row_endpoint_cap {ι : Type*} [Fintype ι] {cap : ℕ → ℤ} {bands : ℕ}
    {stepCap : ℤ} (hD : 0 ≤ stepCap) (s : MainRowChart ι cap bands stepCap) (j : ι) :
    (s.box j).EndpointsWithin (mainRowEndpointCap ι bands stepCap) := by
  apply main_endpoints_mono (s.endpoints j)
  unfold mainRowEndpointCap
  have h := s.room
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.depth ≤ _ by omega)) hD

theorem main_row_axis_child_endpoint_cap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ}
    (hD : 0 ≤ stepCap) (s : MainRowChart ι cap bands stepCap)
    (d : ι → ℤ) (hd : ∀ j, |d j| ≤ stepCap)
    (a : ℤ × (ι → MainFilterAxis))
    (ha : a ∈ mainAxisChildren d (Finset.univ : Finset ι).toList s.box) (j : ι) :
    (a.2 j).EndpointsWithin (mainRowEndpointCap ι bands stepCap) := by
  apply main_endpoints_mono
    (main_axis_children_endpoints d _ (Finset.nodup_toList _) s.box hD s.endpoints hd a ha j)
  unfold mainRowEndpointCap
  have h := s.room
  rw [show (s.depth : ℤ) * stepCap + stepCap = ((s.depth : ℤ) + 1) * stepCap by ring]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show s.depth + 1 ≤ Fintype.card ι * (bands + 1) + 1 by omega)) hD

noncomputable def mainRowStripMass {ι : Type*} [Fintype ι]
    (B : ι → MainFilterAxis) (m : ℤ) : ℤ :=
  ∏ j, (((m * (B j).upper.getD (B j).lower - m * (B j).lower : ℤ).toNat : ℕ) : ℤ)

noncomputable def mainRowEarlyDrift {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (r : MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap) (m : ℤ) : ℤ :=
  ((mainRowDiscarded r s).map fun a => a.1 * mainRowStripMass a.2 m).sum

theorem main_row_error_early_on_cutoff {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ}
    (period : ι → ℝ) (hp : ∀ j, 0 ≤ period j) (ownPeriod : ℝ) (own : Clock → ℤ)
    (r : MainRowReturn ι Clock) (s : MainRowChart ι cap bands stepCap)
    (hterminal : ¬ mainRowTerminal s.band)
    (hshift : ∀ j, |r.source j| ≤ cap (mainBandNext bands (s.band j)))
    (hbottom : ∀ j, s.band j = some 0 → r.source j = 0)
    (hD : 0 ≤ stepCap) (hd : ∀ j, |r.source j| ≤ stepCap)
    (m n : ℤ) (hm : 0 ≤ m)
    (hcut : mainRowCutoffReady period ownPeriod bands stepCap (own r.clock) m n) :
    mainRowError period ownPeriod own r s m n =
      mainRowEarlyDrift r s m + mainRowCrossing period ownPeriod own r s m n := by
  simp only [mainRowError, ite_eq_right hterminal, mainRowEarlyDrift]
  rw [add_comm]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have htest := List.mem_filter.mp ha
  have ha' : a ∈ mainAxisChildren r.source (Finset.univ : Finset ι).toList s.box := htest.1
  have hroute : mainRowRouteAxisChild s a = none := Option.isNone_iff_eq_none.mp htest.2
  apply congrArg (a.1 * ·)
  by_cases hfinite : ∀ j, ∃ v, (a.2 j).upper = some v
  · choose upper hu using hfinite
    have he (j : ι) : ((a.2 j).upper.getD (a.2 j).lower) = upper j := by simp [hu]
    simp only [mainRowStripMass, he]
    apply main_bounded_box_source_constant period hp a.2 upper hu
    have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have hbnd :
        (∑ j, ((m * upper j : ℤ) : ℝ) * period j) ≤
          (m : ℝ) * (mainRowEndpointCap ι bands stepCap : ℝ) * ∑ j, period j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hh := main_row_axis_child_endpoint_cap hD s r.source hd a ha' j
      have hupper : (upper j : ℝ) ≤ mainRowEndpointCap ι bands stepCap := by
        exact_mod_cast (le_abs_self (upper j)).trans (hh.2 _ (by simp [hu]))
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper hmR) (hp j)
    change (m : ℝ) * ((mainRowEndpointCap ι bands stepCap : ℝ) * ∑ j, period j +
      |ownPeriod * ↑(own r.clock)|) < ownPeriod * n at hcut
    exact hbnd.trans_lt (by nlinarith [mul_nonneg hmR (abs_nonneg (ownPeriod * ↑(own r.clock)))])
  · have hz := (main_row_unrouted_axis_child s r.source hshift hbottom hD hd _
      (Finset.nodup_toList _) a ha' hroute).resolve_right hfinite
    rw [hz period m hm]
    symm
    push Not at hfinite
    obtain ⟨j, hj⟩ := hfinite
    have hn : (a.2 j).upper = none := by
      cases hh : (a.2 j).upper with
      | none => rfl
      | some v => exact (hj v hh).elim
    unfold mainRowStripMass
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hn])

theorem main_eventually_funded_row_cutoff {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (hp : ∀ j, 0 ≤ period j) (ownPeriod : ℝ) (bands : ℕ)
    {originCost shiftCost lowerTime b boost : ℝ}
    (hOrigin : 0 ≤ originCost) (hShift : 0 ≤ shiftCost) (hTime : 0 < lowerTime)
    (hbudget : b + boost < 1) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m n e stepCap : ℤ),
      0 ≤ m → (m : ℝ) ≤ Y ^ boost → (stepCap : ℝ) ≤ originCost * Y ^ b →
      |ownPeriod * e| ≤ shiftCost * Y ^ b → lowerTime * Y ≤ ownPeriod * n →
      mainRowCutoffReady period ownPeriod bands stepCap e m n := by
  let K := ↑(Fintype.card ι * (bands + 1) + 1) * originCost * (∑ j, period j) + shiftCost
  have hs : 0 ≤ ∑ j, period j := Finset.sum_nonneg (fun j _ => hp j)
  have hlarge := main_eventual_power_margin (C := K) (b := 1) hTime hbudget
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlarge] with Y hY hlarge
  intro m n e stepCap hm hmp hsCap he hn
  have hphase : (mainRowEndpointCap ι bands stepCap : ℝ) * (∑ j, period j) +
      |ownPeriod * e| ≤ K * Y ^ b := by
    unfold mainRowEndpointCap
    rw [Int.cast_mul, Int.cast_natCast]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsCap
        (show (0 : ℝ) ≤ ↑(Fintype.card ι * (bands + 1) + 1) by positivity)) hs
    exact (add_le_add hh he).trans_eq (by dsimp [K]; ring)
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hOrigin) hs) hShift
  unfold mainRowCutoffReady
  calc
    _ ≤ (m : ℝ) * (K * Y ^ b) := mul_le_mul_of_nonneg_left hphase hmR
    _ ≤ Y ^ boost * (K * Y ^ b) :=
      mul_le_mul_of_nonneg_right hmp (mul_nonneg hK (Real.rpow_nonneg hY.le _))
    _ = K * Y ^ (b + boost) := by rw [Real.rpow_add hY]; ring
    _ < lowerTime * Y := by simpa using hlarge
    _ ≤ _ := hn

end Erdos269Proof



end

/- Inlined local module MainFilterRowTerminal. -/
section



/-! Exact terminal evaluation for the actual remaining free coordinate. -/
namespace Erdos269Proof

open scoped Classical

theorem main_source_count_relabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (period : ι → ℝ) (B : ι → MainFilterAxis) (m : ℤ) (t : ℝ) :
    mainSourceCount (period ∘ e) (B ∘ e) m t = mainSourceCount period B m t := by
  let mapZ (z : ι → ℤ) (k : κ) := z (e k)
  have hmem (z : ι → ℤ) : mapZ z ∈ mainSourceSet (period ∘ e) (B ∘ e) m t ↔
      z ∈ mainSourceSet period B m t := by
    change ((∀ j, (B (e j)).Allows m (z (e j))) ∧
      (∑ j, (z (e j) : ℝ) * period (e j)) < t) ↔
      ((∀ j, (B j).Allows m (z j)) ∧ (∑ j, (z j : ℝ) * period j) < t)
    rw [e.sum_comp (fun j => (z j : ℝ) * period j)]
    have he : (∀ j, (B (e j)).Allows m (z (e j))) ↔ (∀ j, (B j).Allows m (z j)) := by
      exact ⟨fun h j => by simpa using h (e.symm j), fun h j => h (e j)⟩
    rw [he]
  have hi : Function.Injective mapZ := by
    intro a b h
    funext i
    simpa [mapZ] using congrFun h (e.symm i)
  have himage : mapZ '' mainSourceSet period B m t =
      mainSourceSet (period ∘ e) (B ∘ e) m t := by
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem _).mpr hz
    · intro ha
      refine ⟨fun j => a (e.symm j), (hmem _).mp ?_, ?_⟩
      · simpa [mapZ] using ha
      · simp [mapZ]
  unfold mainSourceCount
  rw [← himage, Set.ncard_image_of_injective _ hi]

theorem main_terminal_offsets_mem_iff {κ : Type*} [Fintype κ]
    (l r : κ → ℤ) (m : ℤ) (a : κ → ℤ) :
    a ∈ mainTerminalOffsets l r m ↔ ∀ k, m * l k ≤ a k ∧ a k < m * r k := by
  simp only [mainTerminalOffsets, Fintype.mem_piFinset, Finset.mem_Ico]
noncomputable def mainRowTerminalOffsets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → MainFilterAxis) (j : ι) (m : ℤ) : Finset ({k : ι // k ≠ j} → ℤ) :=
  mainTerminalOffsets (fun k => (B k).lower) (fun k => (B k).upper.getD (B k).lower) m

noncomputable def mainRowTerminalDrift {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → MainFilterAxis) (j : ι) (r : MainRowReturn ι Clock) (m : ℤ) : ℤ :=
  (mainRowTerminalOffsets B j m).card * (m * r.source j)

noncomputable def mainRowTerminalArc {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (ownPeriod : ℝ) (own : Clock → ℤ) (r : MainRowReturn ι Clock)
    (B : ι → MainFilterAxis) (j : ι) (m n : ℤ) : ℤ :=
  ∑ a ∈ mainRowTerminalOffsets B j m,
    mainCeilingCrossing ((ownPeriod * n - (m : ℝ) * (B j).lower * period j -
      mainLogRow (fun k : {k : ι // k ≠ j} => period k) a) / period j)
        ((m : ℝ) * (ownPeriod * own r.clock - period j * r.source j) / period j)

theorem main_terminal_source_count_relabel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (B : ι → MainFilterAxis) (j : ι)
    (hfree : (B j).upper = none) (hoff : ∀ k, k ≠ j → (B k).upper.isSome)
    (m : ℤ) (T : ℝ) :
    let l (k : {k : ι // k ≠ j}) := (B k).lower
    let r (k : {k : ι // k ≠ j}) := (B k).upper.getD (B k).lower
    let w (k : Option {k : ι // k ≠ j}) := k.elim (period j) (fun k => period k)
    let box (k : Option {k : ι // k ≠ j}) := k.elim ⟨0, none⟩ (fun k => ⟨l k, some (r k)⟩)
    mainSourceCount period B m T =
      mainSourceCount w box m (T - (m : ℝ) * (B j).lower * period j) := by
  dsimp only
  let d (k : ι) : ℤ := if k = j then (B j).lower else 0
  let C (k : ι) := (B k).shift (d k)
  have hsum : mainLogRow period d = ((B j).lower : ℝ) * period j := by
    change (∑ k, (d k : ℝ) * period k) = _
    rw [Finset.sum_eq_single j]
    · simp [d]
    · intro k _ hk; simp [d, hk]
    · simp
  have hre := main_source_count_reindex period B m (T - (m : ℝ) * (B j).lower * period j) d
  rw [hsum, show T - (m : ℝ) * (B j).lower * period j + (m : ℝ) *
      ((B j).lower * period j) = T by ring] at hre
  rw [hre, ← main_source_count_relabel (Equiv.optionSubtypeNe j) period C]
  have hp : period ∘ Equiv.optionSubtypeNe j =
      (fun k : Option {k : ι // k ≠ j} => k.elim (period j) (fun k => period k)) := by
    funext k
    cases k <;> rfl
  have hB : C ∘ Equiv.optionSubtypeNe j =
      (fun k : Option {k : ι // k ≠ j} => k.elim ⟨0, none⟩
        (fun k => ⟨(B k).lower, some ((B k).upper.getD (B k).lower)⟩)) := by
    funext k
    cases k with
    | none => simp [C, d, hfree, MainFilterAxis.shift]
    | some k =>
      obtain ⟨v, hv⟩ : ∃ v, (B k).upper = some v := Option.isSome_iff_exists.mp (hoff k k.property)
      cases hb : B k with
      | mk ll uu =>
        have hU : uu = some v := by simpa [hb] using hv
        simp [C, d, k.property, hb, hU, MainFilterAxis.shift]
  rw [hp, hB]

theorem main_row_terminal_offset_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ}
    (period : ι → ℝ) (hp : ∀ k, 0 ≤ period k) (s : MainRowChart ι cap bands stepCap)
    (hD : 0 ≤ stepCap) (j : ι) (m : ℤ) (hm : 0 ≤ m)
    (a : {k : ι // k ≠ j} → ℤ) (ha : a ∈ mainRowTerminalOffsets s.box j m) :
    (m : ℝ) * (s.box j).lower * period j +
      mainLogRow (fun k : {k : ι // k ≠ j} => period k) a ≤
      (m : ℝ) * (mainRowEndpointCap ι bands stepCap : ℝ) * ∑ k, period k := by
  let H := mainRowEndpointCap ι bands stepCap
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hHlow : ∀ k, (s.box k).lower ≤ H := fun k =>
    (le_abs_self _).trans (main_row_endpoint_cap hD s k).1
  have hH (k : ι) : (s.box k).upper.getD (s.box k).lower ≤ H := by
    cases hh : (s.box k).upper with
    | none => simpa [hh] using hHlow k
    | some v =>
      have h := (le_abs_self v).trans ((main_row_endpoint_cap hD s k).2 v (by simp [hh]))
      simpa [hh] using h
  have hmH (k : {k : ι // k ≠ j}) : (a k : ℝ) ≤ (m : ℝ) * H := by
    have ha' := ((main_terminal_offsets_mem_iff _ _ _ _).mp ha k).2
    exact_mod_cast ha'.le.trans (mul_le_mul_of_nonneg_left (hH k) hm)
  have hlog : mainLogRow (fun k : {k : ι // k ≠ j} => period k) a ≤
      (m : ℝ) * H * ∑ k : {k : ι // k ≠ j}, period k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hmH k) (hp k))
  have hj : (m : ℝ) * (s.box j).lower * period j ≤ (m : ℝ) * H * period j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hHlow j) hmR) (hp j)
  have hs : (∑ k, period k) = period j + ∑ k : {k : ι // k ≠ j}, period k := by
    rw [← (Equiv.optionSubtypeNe j).sum_comp period, Fintype.sum_option]
    rfl
  simpa only [hs, mul_add, H] using add_le_add hj hlog

theorem main_row_terminal_error_on_cutoff {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (period : ι → ℝ) (hp : ∀ j, 0 < period j)
    (ownPeriod : ℝ) (own : Clock → ℤ) (r : MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap) (j : ι)
    (hj : s.band j = none) (hb : ∀ k, k ≠ j → s.band k = some 0)
    (hD : 0 ≤ stepCap) (m n : ℤ) (hm : 0 ≤ m)
    (hcut : mainRowCutoffReady period ownPeriod bands stepCap (own r.clock) m n)
    (hε : |(m : ℝ) * (ownPeriod * own r.clock - period j * r.source j) / period j| < 1) :
    mainRowError period ownPeriod own r s m n =
      mainRowTerminalDrift s.box j r m + mainRowTerminalArc period ownPeriod own r s.box j m n := by
  have hterm : mainRowTerminal s.band := ⟨j,hj,hb⟩
  have hfree : (s.box j).upper = none := by
    have h := (s.valid j).1
    rw [hj] at h
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)
  have hoff : ∀ k, k ≠ j → (s.box k).upper.isSome := by
    intro k hk
    simpa [hb k hk] using (s.valid k).1
  let t := ownPeriod * (n : ℝ) - (m : ℝ) * (s.box j).lower * period j
  let w (k : {k : ι // k ≠ j}) := period k
  let low (k : {k : ι // k ≠ j}) := (s.box k).lower
  let high (k : {k : ι // k ≠ j}) := (s.box k).upper.getD (s.box k).lower
  have hsrc (a : {k : ι // k ≠ j} → ℤ) (ha : a ∈ mainTerminalOffsets low high m) :
      0 ≤ t - mainLogRow w a := by
    have hh := main_row_terminal_offset_budget period (fun k => (hp k).le) s hD j m hm a ha
    have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [t,w]
    unfold mainRowCutoffReady at hcut
    nlinarith [mul_nonneg hmR (abs_nonneg (ownPeriod * (own r.clock : ℝ)))]
  have hmove (a : {k : ι // k ≠ j} → ℤ) (ha : a ∈ mainTerminalOffsets low high m) :
      0 ≤ t + (m : ℝ) * ownPeriod * own r.clock - mainLogRow w a := by
    have hh := main_row_terminal_offset_budget period (fun k => (hp k).le) s hD j m hm a ha
    have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [t,w]
    unfold mainRowCutoffReady at hcut
    have hh' := mul_le_mul_of_nonneg_left (neg_abs_le (ownPeriod * (own r.clock : ℝ))) hmR
    nlinarith
  have hbase := main_terminal_source_count_relabel period s.box j hfree hoff m (ownPeriod * n)
  have hshift := main_terminal_source_count_relabel period s.box j hfree hoff m
    (ownPeriod * ((n + m * own r.clock : ℤ) : ℝ))
  simp only [mainRowError, ite_eq_left hterm, ownClockDifference, mainRowValue]
  rw [hshift, hbase]
  have htime : ownPeriod * ((n + m * own r.clock : ℤ) : ℝ) - (m : ℝ) * (s.box j).lower * period j =
      t + (m : ℝ) * ownPeriod * own r.clock := by
    push_cast
    dsimp [t]
    ring
  rw [htime]
  exact main_terminal_source_difference_exact (period j) ownPeriod t (hp j) w low high m
    (own r.clock) (r.source j) hsrc hmove hε

end Erdos269Proof


end

/- Inlined local module MainFilterRowReturnAssemble. -/
section



/-! Choose the early and terminal row clocks and evaluate their exact errors on the cutoff. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable def mainFundedTerminalError {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (i : ι) {A Y γ ε : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands)
    (r : MainRowReturn (MainComplement ι i) (ι → ℤ)) (j : MainComplement ι i) (m n : ℤ) : ℤ :=
  mainRowTerminalDrift s.box j r m +
    mainRowTerminalArc (fun k : MainComplement ι i => period k) (period i)
      (fun e => e i) r s.box j m n


theorem main_funded_return_error_on_cutoff {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (hπ : ∀ k, 0 < period k) (ref i : ι)
    {A Y γ ε low high length : ℝ} (hA : 0 ≤ A) (hY : 0 < Y)
    (bands : ℕ) (s : MainFundedChart i A Y γ ε bands)
    (r : MainRowReturn (MainComplement ι i) (ι → ℤ))
    (h : MainFundedReturnSpec period ref i A Y γ ε low high length bands s r)
    (m n : ℤ) (hm : 0 ≤ m)
    (hc : mainRowCutoffReady (fun k : MainComplement ι i => period k) (period i) bands
      (mainFundedBandCap A Y γ ε bands) (r.clock i) m n) :
    let err := mainRowError (fun k : MainComplement ι i => period k) (period i)
      (fun e => e i) r s m n
    (¬ mainRowTerminal s.band →
      err = mainRowEarlyDrift r s m +
        mainRowCrossing (fun k : MainComplement ι i => period k) (period i) (fun e => e i) r s m n) ∧
    ∀ j, s.band j = none → (∀ k, k ≠ j → s.band k = some 0) →
      (∀ k, k ≠ j → r.source k = 0) →
      (m : ℝ) * r.width / period j < 1 →
      err = mainFundedTerminalError period i s r j m n := by
  dsimp only
  let subperiod (k : MainComplement ι i) := period k
  have hcap : 0 ≤ mainFundedBandCap A Y γ ε bands := by
    exact Int.ceil_nonneg (mul_nonneg hA (Real.rpow_nonneg hY.le _))
  refine ⟨fun ht => main_row_error_early_on_cutoff subperiod (fun k => (hπ k).le) _ _ r s ht
    h.nextCap h.bottomZero hcap h.stepCap m n hm hc, ?_⟩
  intro j hj hb hsource hsmall
  have hrow : mainLogRow (fun k : MainComplement ι i => period k) r.source =
      period j * r.source j := by
    change (∑ k : MainComplement ι i, (r.source k : ℝ) * period k) = _
    rw [Finset.sum_eq_single j]
    · ring
    · intro k _ hk
      simp [hsource k hk]
    · simp
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hε : |(m : ℝ) * (period i * r.clock i - period j * r.source j) / period j| < 1 := by
    rw [abs_div, abs_of_pos (hπ j), abs_mul, abs_of_nonneg hmR, ← hrow]
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.residual hmR)
      (hπ j).le)).trans_lt hsmall
  exact main_row_terminal_error_on_cutoff subperiod (fun k => hπ k) _ _ r s j hj hb hcap m n hm hc hε

theorem main_eventually_funded_return_cutoff {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (hπ : ∀ k, 0 ≤ period k) (ref i : ι)
    {A γ ε lowerTime boost cutoffPower : ℝ} (hA : 0 ≤ A) (hTime : 0 < lowerTime)
    (hbudget : 1 - ε + boost < cutoffPower) (bands : ℕ)
    (htop : mainRowBandExponent γ ε bands = 1 - ε) (hb : 0 ≤ 1 - ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ (low high : ℝ) (s : MainFundedChart i A Y γ ε bands)
      (r : MainRowReturn (MainComplement ι i) (ι → ℤ)) (m n : ℤ),
      high ≤ Y ^ (1 - ε) →
      MainFundedReturnSpec period ref i A Y γ ε low high (Y ^ (1 - ε)) bands s r →
      0 ≤ m → (m : ℝ) ≤ Y ^ boost → lowerTime * Y ^ cutoffPower ≤ period i * n →
      mainRowCutoffReady (fun k : MainComplement ι i => period k) (period i) bands
        (mainFundedBandCap A Y γ ε bands) (r.clock i) m n := by
  let N := Fintype.card (MainComplement ι i) * (bands + 1) + 1
  let πsum := ∑ k : MainComplement ι i, period k
  let C := (N : ℝ) * (A + 1) * πsum + 2
  have hsum : 0 ≤ πsum := Finset.sum_nonneg (fun k _ => hπ k)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he := main_eventual_power_margin (C := C) hTime hbudget
  filter_upwards [eventually_ge_atTop (1 : ℝ), he] with Y hY hcut
  intro low high s r m n hhigh hr hm hmY hn
  let L := Y ^ (1 - ε)
  have hcap : (mainFundedBandCap A Y γ ε bands : ℝ) ≤ (A + 1) * L := by
    rw [mainFundedBandCap, htop]
    have hceil := (Int.ceil_lt_add_one (A * Y ^ (1 - ε))).le
    have hpow := Real.one_le_rpow hY hb
    dsimp [L]
    nlinarith
  have hmove : |period i * (r.clock i : ℝ)| ≤ 2 * L := by
    have h := main_row_return_coordinate_time period ref r.clock hr.referenceTime hr.upperPhase i
    dsimp [L]
    linarith
  have hsumCap : (mainRowEndpointCap (MainComplement ι i) bands (mainFundedBandCap A Y γ ε bands) : ℝ) *
      πsum + |period i * (r.clock i : ℝ)| ≤ C * L := by
    unfold mainRowEndpointCap
    rw [Int.cast_mul, Int.cast_natCast]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α := ℝ) N)) hsum
    exact (add_le_add h hmove).trans_eq (by dsimp [C]; ring)
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  unfold mainRowCutoffReady
  calc
    _ ≤ (m : ℝ) * (C * L) := mul_le_mul_of_nonneg_left hsumCap hmR
    _ ≤ Y ^ boost * (C * L) := mul_le_mul_of_nonneg_right hmY
      (mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hY) _))
    _ = C * Y ^ (1 - ε + boost) := by
      dsimp [L]
      rw [Real.rpow_add (zero_lt_one.trans_le hY)]
      ring
    _ < lowerTime * Y ^ cutoffPower := hcut
    _ ≤ _ := hn

theorem main_eventually_funded_terminal_arc_small {Q C c boost : ℝ}
    (hC : 0 ≤ C) (hbudget : boost < c) :
    ∀ᶠ Y : ℝ in atTop, ∀ (period width : ℝ) (m : ℤ),
      0 < period → period⁻¹ ≤ Q → 0 ≤ width → width ≤ C * Y ^ (-c) →
      0 ≤ m → (m : ℝ) ≤ Y ^ boost → (m : ℝ) * width / period < 1 := by
  have he := main_eventual_power_margin (C := C * Q) (D := 1)
    (a := boost - c) (b := 0) zero_lt_one (by linarith)
  filter_upwards [eventually_gt_atTop (0 : ℝ), he] with Y hY hmargin
  intro period width m hperiod hπ hw hwidth hm hmY
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow := Real.rpow_nonneg hY.le (-c)
  calc
    (m : ℝ) * width / period ≤ Y ^ boost * (C * Y ^ (-c)) * Q := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul hmY hwidth hw (Real.rpow_nonneg hY.le _))
        hπ (inv_nonneg.mpr hperiod.le) (mul_nonneg (Real.rpow_nonneg hY.le _) (mul_nonneg hC hpow))
    _ = (C * Q) * Y ^ (boost - c) := by
      rw [sub_eq_add_neg, Real.rpow_add hY]
      ring
    _ < _ := by simpa using hmargin


theorem main_funded_row_choices {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) (ref : ι) (admissible : (ι → ℤ) → Prop)
    {A Q Y γ ε ν low high P : ℝ} (hY : 1 < Y) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hν : 0 ≤ ν ∧ ν < 1) (hQ : 1 ≤ Q)
    (hA : 16 * ((Fintype.card ι : ℝ) + 1) * Q ^ 2 ≤ A)
    (hπ : ∀ j, (mainRowPeriods p j)⁻¹ ≤ Q ∧ mainRowPeriods p j ≤ Q)
    (bands : ℕ) (htop : mainRowBandExponent γ ε bands = 1 - ε)
    (hlow : 0 < low) (hLH : low ≤ high) (hhigh : high ≤ Y ^ (1 - ε))
    (M : ℕ)
    (hbad : let period := mainRowPeriods p
      let S := mainReferenceSection (period ref) Y
      ∀ n ∈ S, (S.filter (fun n' =>
        ∀ k, |mainClockPhase period ref (mainNearestClock period ref n' -
          mainNearestClock period ref n) k| < low)).card ≤ M)
    (hclose : let period := mainRowPeriods p
      let S := mainReferenceSection (period ref) Y
      ∀ n ∈ S, ∀ n' ∈ S,
        (∀ k, |mainClockPhase period ref (mainNearestClock period ref n' -
          mainNearestClock period ref n) k| ≤ high) →
        admissible (mainNearestClock period ref n' - mainNearestClock period ref n))
    (hsize : let period := mainRowPeriods p
      ((mainFundedContainer A Q Y).card : ℝ) * ((Y - Y / 2) / Y ^ (1 - ε) + 2) *
        (∏ k : {k : ι // k ≠ ref}, (period k / high + 2)) * M *
        mainFundedCells (Fintype.card ι) A Y γ ε <
        ((mainReferenceSection (period ref) Y).card : ℝ) * mainFundedThreshold Y ν)
    (htight : ∀ i (s : MainFundedChart i A Y γ ε bands), ∀ j, s.band j = none →
      (∀ k, k ≠ j → s.band k = some 0) →
      ∃ R : MainRowReturn (MainComplement ι i) (ι → ℤ),
        MainFundedReturnSpec (mainRowPeriods p) ref i A Y γ ε low high (Y ^ (1 - ε)) bands s R ∧
        admissible R.clock ∧
        R.width = 4 * P ∧ R.source j = R.clock j ∧ ∀ k, k ≠ j → R.source k = 0) :
    ∃ R : (i : ι) → MainFundedChart i A Y γ ε bands → MainRowReturn (MainComplement ι i) (ι → ℤ),
      ∀ i s,
        MainFundedReturnSpec (mainRowPeriods p) ref i A Y γ ε low high (Y ^ (1 - ε)) bands s (R i s) ∧
        admissible (R i s).clock ∧
        (¬ mainRowTerminal s.band → mainFundedQuantileWidth (mainRowPeriods p) i s ν (R i s).width) ∧
        (mainRowTerminal s.band → ∃ j, s.band j = none ∧ (∀ k, k ≠ j → s.band k = some 0) ∧
          (R i s).width = 4 * P ∧ (R i s).source j = (R i s).clock j ∧
          ∀ k, k ≠ j → (R i s).source k = 0) := by
  classical
  suffices h : ∀ i (s : MainFundedChart i A Y γ ε bands),
      ∃ q : MainRowReturn (MainComplement ι i) (ι → ℤ),
        MainFundedReturnSpec (mainRowPeriods p) ref i A Y γ ε low high (Y ^ (1 - ε)) bands s q ∧
        admissible q.clock ∧
        (¬ mainRowTerminal s.band → mainFundedQuantileWidth (mainRowPeriods p) i s ν q.width) ∧
        (mainRowTerminal s.band → ∃ j, s.band j = none ∧ (∀ k, k ≠ j → s.band k = some 0) ∧
          q.width = 4 * P ∧ q.source j = q.clock j ∧ ∀ k, k ≠ j → q.source k = 0) by
    choose R hR using h
    exact ⟨R,hR⟩
  intro i s
  by_cases ht : mainRowTerminal s.band
  · obtain ⟨j,hj,hb⟩ := ht
    obtain ⟨q,hq,hqW,hwidth,hsj,hs⟩ := htight i s j hj hb
    exact ⟨q,hq,hqW,fun hh => (hh ⟨j,hj,hb⟩).elim,fun _ => ⟨j,hj,hb,hwidth,hsj,hs⟩⟩
  · obtain ⟨j,hj⟩ := s.free
    obtain ⟨q,hq,hwidth,n,hn,n',hn',_,hClk⟩ :=
      main_funded_wide_row_return p hp hinj ref i hY hγ hε hν hQ
        hA hπ bands htop s j hj hlow hLH hhigh M hbad hsize
    have hφ := hq.upperPhase
    rw [hClk] at hφ
    have hqW : admissible q.clock := by
      rw [hClk]
      exact hclose n hn n' hn' hφ
    exact ⟨q,hq,hqW,fun _ => hwidth,fun hh => (ht hh).elim⟩

end Erdos269Proof

end

/- Inlined local module MainFilterTerminalMargins. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Uniform physical margins for the genuine tight terminal pair. -/
namespace Erdos269Proof

theorem main_model_reference_ratio {u v c ε : ℝ}
    (hc : 0 < c) (hv : 2 * c ≤ v) (hε : ε ≤ c) (hnear : |v - u| ≤ ε) :
    (1 / 2 : ℝ) ≤ u / v ∧ u / v ≤ 3 / 2 := by
  have hvpos : 0 < v := (mul_pos (by norm_num : 0 < (2 : ℝ)) hc).trans_le hv
  obtain ⟨hl, hr⟩ := abs_le.mp hnear
  exact ⟨(le_div_iff₀ hvpos).mpr (by linarith), (div_le_iff₀ hvpos).mpr (by linarith)⟩

theorem main_terminal_physical_margins {r : ℕ} (v : Fin r → ℝ) (hp : ∀ k, 0 < v k)
    (ref i j : Fin r) (z : Fin r → ℤ) {T P ρ E R : ℝ}
    (hT : 0 < T) (hR : (1 / 2 : ℝ) ≤ R ∧ R ≤ 3 / 2)
    (hsmall : 3 * ρ < T) (hphaseBudget : P ≤ ρ / 4) (herrBudget : E ≤ P)
    (ht : R * T ≤ (v ref)⁻¹ * (z ref : ℝ) ∧
      (v ref)⁻¹ * (z ref : ℝ) ≤ R * (3 * T))
    (hphase : ∀ k, |mainClockPhase (fun k => (v k)⁻¹) ref z k| ≤ ρ + P + E)
    (hwide : ∃ k, ρ - P - E ≤ |mainClockPhase (fun k => (v k)⁻¹) ref z k|)
    (hpair : |(v i)⁻¹ * (z i : ℝ) - (v j)⁻¹ * (z j : ℝ)| ≤ 2 * P + 2 * E) :
    (∀ k, 0 < z k) ∧
      T / 2 ≤ (v ref)⁻¹ * (z ref : ℝ) ∧ (v ref)⁻¹ * (z ref : ℝ) ≤ 5 * T ∧
      (∀ k, |mainClockPhase (fun k => (v k)⁻¹) ref z k| ≤ 3 * ρ / 2) ∧
      (∃ k, ρ / 2 ≤ |mainClockPhase (fun k => (v k)⁻¹) ref z k|) ∧
      |(v i)⁻¹ * (z i : ℝ) - (v j)⁻¹ * (z j : ℝ)| ≤ 4 * P := by
  have hlo : T / 2 ≤ (v ref)⁻¹ * (z ref : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hR.1 hT.le, ht.1]
  have hhi : (v ref)⁻¹ * (z ref : ℝ) ≤ 5 * T := by
    linarith [mul_le_mul_of_nonneg_right hR.2 (show 0 ≤ 3 * T by positivity), ht.2]
  have hφ (k : Fin r) : |mainClockPhase (fun k => (v k)⁻¹) ref z k| ≤ 3 * ρ / 2 := by
    linarith [hphase k]
  obtain ⟨k, hk⟩ := hwide
  refine ⟨?_, hlo, hhi, hφ, ⟨k, by linarith⟩, by linarith⟩
  intro a
  have ha := (abs_le.mp (hφ a)).1
  change -(3 * ρ / 2) ≤ (v a)⁻¹ * (z a : ℝ) - (v ref)⁻¹ * (z ref : ℝ) at ha
  have hpos : 0 < (v a)⁻¹ * (z a : ℝ) := by linarith
  exact_mod_cast pos_of_mul_pos_right hpos (inv_nonneg.mpr (hp a).le)

end Erdos269Proof

end

/- Inlined local module MainFilterRowReturnTight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A terminal return uses the actual wall pair and changes only the free axis. -/
namespace Erdos269Proof

open Matrix
open scoped Classical
noncomputable section
theorem main_funded_terminal_row_return {r : ℕ} (p : Fin r → ℕ) (hp : ∀ j, (p j).Prime)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (ref i : Fin r)
    (huTime : meshReferenceTime W u ref u = 1) (hdimW : 3 ≤ Module.finrank ℝ W)
    {A Q Y γ ε low high T P ρ c M E D : ℝ}
    (hY : 1 ≤ Y) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hQ : 1 ≤ Q) (hA : 16 * ((r : ℝ) + 1) * Q ^ 2 ≤ A)
    (hπ : ∀ j, (mainRowPeriods p j)⁻¹ ≤ Q ∧ mainRowPeriods p j ≤ Q)
    (bands : ℕ) (htop : mainRowBandExponent γ ε bands = 1 - ε)
    (s : MainFundedChart i A Y γ ε bands) (j : MainComplement (Fin r) i)
    (hj : (mainFundedChartBand s) j = none) (hb : ∀ k, k ≠ j → (mainFundedChartBand s) k = some 0)
    (g : MainMeshFrame W (meshReferenceTime W u ref) u T P)
    (hT : 0 < T) (hP : 0 < P) (hc : 0 < c) (hρ : 0 < ρ) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hu : ∀ k, c ≤ ((u : EuclideanSpace ℝ (Fin r)) k) ∧
      ((u : EuclideanSpace ℝ (Fin r)) k) ≤ M)
    (hv : ∀ k, 2 * c ≤ (mainRowPeriods p k)⁻¹)
    (hnear : ∀ k, |(mainRowPeriods p k)⁻¹ - ((u : EuclideanSpace ℝ (Fin r)) k)| ≤ E)
    (hEc : E ≤ c)
    (hmesh : g.HasBasis (witnessIntegerLattice W) D)
    (hδsmall : (Module.finrank ℝ W : ℝ) *
      (latticeCoordinateConstant (Module.finrank ℝ W) / D) / 2 ≤ min 1 c)
    (htime : 5 * T ≤ Y ^ (1 - ε)) (hsmall : 3 * ρ < T)
    (hphase : P ≤ ρ / 4) (herr : 2 * ((M * (3 * T + ρ + P)) * E / c ^ 2) ≤ P)
    (hlow : low ≤ ρ / 2) (hhigh : 3 * ρ / 2 ≤ high) (hhigh' : high ≤ Y ^ (1 - ε)) :
    ∃ R : MainRowReturn (MainComplement (Fin r) i) (Fin r → ℤ),
      MainFundedReturnSpec (mainRowPeriods p) ref i A Y γ ε low high (Y ^ (1 - ε)) bands s R ∧
      integerEuclideanCast r R.clock ∈ W ∧
      R.width = 4 * P ∧ R.source j = R.clock j ∧ ∀ k, k ≠ j → R.source k = 0 := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  change s.band j = none at hj
  let period := mainRowPeriods p
  let v (k : Fin r) := (period k)⁻¹
  have hvpos (k : Fin r) : 0 < v k := (by linarith : 0 < 2 * c).trans_le (hv k)
  have hv₀ (k : Fin r) : c ≤ v k := (by linarith : c ≤ 2 * c).trans (hv k)
  obtain ⟨e,he,ht₁,ht₂,hφ,hwide,hpair⟩ :=
    main_normalized_terminal_pair W u v ref i j huTime hdimW g hT hP hc hρ hE hM
      hu hv₀ hnear hmesh hδsmall
  have hratio := main_model_reference_ratio hc (hv ref) hEc (hnear ref)
  obtain ⟨hpos,ht₁',ht₂',hφ',hwide',hpair'⟩ :=
    main_terminal_physical_margins v hvpos ref i j e hT hratio hsmall hphase herr
      ⟨ht₁,ht₂⟩ hφ hwide hpair
  have hEq : (fun k => (v k)⁻¹) = period := by funext k; exact inv_inv (period k)
  rw [hEq] at hφ' hwide'
  change T / 2 ≤ ((period ref)⁻¹)⁻¹ * (e ref : ℝ) at ht₁'
  change ((period ref)⁻¹)⁻¹ * (e ref : ℝ) ≤ 5 * T at ht₂'
  change |((period i)⁻¹)⁻¹ * (e i : ℝ) - ((period j)⁻¹)⁻¹ * (e j : ℝ)| ≤ 4 * P at hpair'
  simp only [inv_inv] at ht₁' ht₂' hpair'
  let src (k : MainComplement (Fin r) i) : ℤ := if k = j then e j else 0
  let R : MainRowReturn (MainComplement (Fin r) i) (Fin r → ℤ) := ⟨e,src,4 * P⟩
  have hRj : R.source j = e j := by simp [R, src]
  have hRk (k : MainComplement (Fin r) i) (hk : k ≠ j) : R.source k = 0 := by simp [R, src, hk]
  have href : |period ref * (e ref : ℝ)| ≤ 5 * T := by
    rw [abs_of_nonneg (by linarith [ht₁'])]
    exact ht₂'
  have hcap : |e j| ≤ mainFundedBandCap A Y γ ε bands := by
    have hh := main_row_return_coordinate_time period ref e href hφ' j
    have hh' : |period j * (e j : ℝ)| ≤ 2 * Y ^ (1 - ε) := by
      linarith [hhigh.trans hhigh']
    have hpj : 0 < period j := Real.log_pos (by exact_mod_cast (hp j).one_lt)
    have hQ₀ : 0 ≤ Q := by linarith
    have hA₂ : 2 * Q ≤ A := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg Q),
        mul_nonneg hQ₀ (sub_nonneg.mpr hQ)]
    rw [abs_mul, abs_of_pos hpj, mul_comm (period j)] at hh'
    have hh'' : |(e j : ℝ)| ≤ (2 * Y ^ (1 - ε)) * (period j)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hpj).mpr hh'
    have hreal : |(e j : ℝ)| ≤ (mainFundedBandCap A Y γ ε bands : ℝ) := calc
      _ ≤ (2 * Y ^ (1 - ε)) * (period j)⁻¹ := hh''
      _ ≤ (2 * Y ^ (1 - ε)) * Q := mul_le_mul_of_nonneg_left (hπ j).1 (by positivity)
      _ = (2 * Q) * Y ^ (1 - ε) := by ring
      _ ≤ A * Y ^ (1 - ε) := mul_le_mul_of_nonneg_right hA₂ (by positivity)
      _ ≤ _ := by simpa [mainFundedBandCap, htop] using Int.le_ceil (A * Y ^ (1 - ε))
    exact_mod_cast hreal
  have hcap₀ (k : ℕ) : 0 ≤ mainFundedBandCap A Y γ ε k := by
    simpa [mainFundedSlabRadius] using main_funded_slab_nonneg (γ := γ) (ε := ε)
      (le_trans (by positivity) hA) (zero_le_one.trans hY) (some k)
  refine ⟨R,⟨?_, fun k => (hφ' k).trans hhigh, href.trans htime,
    mul_pos (by norm_num) hP, ?_, ?_, ?_, ?_⟩, he, rfl, hRj, hRk⟩
  · obtain ⟨k,hk⟩ := hwide'
    exact ⟨k,hlow.trans hk⟩
  · change |period i * (e i : ℝ) -
      (∑ k : MainComplement (Fin r) i, (R.source k : ℝ) * period k)| ≤ 4 * P
    rw [Finset.sum_eq_single j]
    · rw [hRj, mul_comm (e j : ℝ) (period j)]
      exact hpair'
    · intro k _ hk
      simp [hRk k hk]
    · simp
  · intro k
    by_cases hk : k = j
    · subst k
      rw [hRj, hj]
      exact hcap
    · simpa [hRk k hk] using hcap₀ (mainBandNext bands (s.band k))
  · intro k hk
    apply hRk
    intro heq
    rw [heq, hj] at hk
    cases hk
  · intro k
    by_cases hk : k = j
    · subst k
      simpa [hRj] using hcap
    · simpa [hRk k hk] using hcap₀ bands

end
end Erdos269Proof

end

/- Inlined local module SpectralPrimeFrameBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The model speed and the reference section have bounds independent of the dyadic scale. -/

namespace Erdos269Proof

theorem PrimeSpectralMeshFrame.uniform_reference_bounds
    {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (F : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) (hc : 0 < c) :
    let ve : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
    let t := meshReferenceTime (integerColumnSpace F.columns) F.speed ref
    ‖ve - (F.speed : EuclideanSpace ℝ (Fin r))‖ ≤ (r : ℝ) * X ^ (g - τ - ℓ) ∧
    ‖F.speed‖ ≤ ‖ve‖ + (r : ℝ) * c ∧
    ‖t‖ + 1 + ‖t‖ * ‖F.speed‖ ≤ c⁻¹ + 1 + c⁻¹ * (‖ve‖ + (r : ℝ) * c) := by
  let ve : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
  let u := (F.speed : EuclideanSpace ℝ (Fin r))
  let t := meshReferenceTime (integerColumnSpace F.columns) F.speed ref
  let err := X ^ (g - τ - ℓ)
  have hn : 0 ≤ err := (abs_nonneg _).trans (F.speed_close ref)
  have hvu : ‖ve - u‖ ≤ (r : ℝ) * err :=
    meshIntegerBasis_norm_le (ve - u) hn F.speed_close
  have hu : ‖F.speed‖ ≤ ‖ve‖ + (r : ℝ) * c := by
    change ‖u‖ ≤ _
    calc
      ‖u‖ = ‖ve - (ve - u)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖ve‖ + ‖ve - u‖ := norm_sub_le _ _
      _ ≤ ‖ve‖ + (r : ℝ) * c := by
        exact add_le_add le_rfl (hvu.trans (mul_le_mul_of_nonneg_left F.error_le (Nat.cast_nonneg r)))
  have ht : ‖t‖ ≤ c⁻¹ := by
    have hnorm := meshReferenceTime_opNorm_le (integerColumnSpace F.columns) F.speed ref
    rw [abs_of_pos (hc.trans_le (F.speed_ge ref))] at hnorm
    exact hnorm.trans (inv_anti₀ hc (F.speed_ge ref))
  exact ⟨hvu, hu, add_le_add (add_le_add ht le_rfl)
    (mul_le_mul ht hu (norm_nonneg _) (inv_nonneg.mpr hc.le))⟩

end Erdos269Proof

end

/- Inlined local module MainFilterPrimeReturns. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The wide and tight return choices on the same concrete prime spectral scale. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section
def MainPrimeReturnProperties {r : ℕ} (p : Fin r → ℕ) (ref : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (A Y γ ε c₀ a₀ ν b : ℝ)
    (bands : ℕ) (R : (i : Fin r) → MainFundedChart i A Y γ ε bands →
      MainRowReturn (MainComplement (Fin r) i) (Fin r → ℤ)) : Prop :=
    ∀ i s,
      MainFundedReturnSpec (mainRowPeriods p) ref i A Y γ ε (Y ^ (-a₀)) (Y ^ (-c₀))
        (Y ^ (1 - ε)) bands s (R i s) ∧
      integerEuclideanCast r (R i s).clock ∈ W ∧
      (¬ mainRowTerminal (mainFundedChartBand s) → mainFundedQuantileWidth (mainRowPeriods p) i s ν (R i s).width) ∧
      (mainRowTerminal (mainFundedChartBand s) → ∃ j, (mainFundedChartBand s) j = none ∧ (∀ k, k ≠ j → (mainFundedChartBand s) k = some 0) ∧
        (R i s).width = 4 * Y ^ (-b) ∧ (R i s).source j = (R i s).clock j ∧
        ∀ k, k ≠ j → (R i s).source k = 0)

def MainPrimeReturns {r : ℕ} (p : Fin r → ℕ) (ref : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (A Y γ ε c₀ a₀ ν b : ℝ)
    (bands : ℕ) : Prop :=
  ∃ R, MainPrimeReturnProperties p ref W A Y γ ε c₀ a₀ ν b bands R

noncomputable def mainPrimeSpeedBound {r : ℕ} (p : Fin r → ℕ) (cFrame : ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (spectralReciprocals p) : EuclideanSpace ℝ (Fin r))‖ + (r : ℝ) * cFrame

theorem exists_prime_main_speed_floor {r : ℕ} (p : Fin r → ℕ) (hp : ∀ j, (p j).Prime)
    (ref : Fin r) {cFrame : ℝ} (hcFrame : 0 < cFrame) :
    ∃ c, 0 < c ∧ c ≤ cFrame ∧ ∀ j, 2 * c ≤ (mainRowPeriods p j)⁻¹ := by
  let v := spectralReciprocals p
  have hv (j : Fin r) : 0 < v j := inv_pos.mpr (Real.log_pos (by exact_mod_cast (hp j).one_lt))
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin r)) v ⟨ref, by simp⟩
  refine ⟨min cFrame (v j / 2), lt_min hcFrame (by linarith [hv j]), min_le_left _ _, fun k => ?_⟩
  change 2 * min cFrame (v j / 2) ≤ v k
  linarith [min_le_right cFrame (v j / 2), hj k (Finset.mem_univ k)]


theorem PrimeSpectralMeshFrame.main_returns_of_windows {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (ref : Fin r)
    {X h H τ ℓ μ g cFrame a C A Q γ ε c₀ a₀ ν b c : ℝ}
    (F : PrimeSpectralMeshFrame (spectralReciprocals p) ref X h H τ ℓ μ g cFrame)
    (hX : 1 ≤ X) (hc : 0 < c) (hcF : c ≤ cFrame)
    (hv : ∀ k, 2 * c ≤ (mainRowPeriods p k)⁻¹)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hν : 0 ≤ ν ∧ ν < 1)
    (hQ : 1 ≤ Q) (hA : 16 * ((r : ℝ) + 1) * Q ^ 2 ≤ A)
    (hπ : ∀ k, (mainRowPeriods p k)⁻¹ ≤ Q ∧ mainRowPeriods p k ≤ Q)
    (bands : ℕ) (htop : mainRowBandExponent γ ε bands = 1 - ε)
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ)
    (hwin : MainPrimeWindows r X h τ ℓ g a C ε c₀ a₀ b c (mainPrimeSpeedBound p cFrame))
    (hδ : 0 < latticeCoordinateConstant F.dimension / X ^ (τ * (2 * a)))
    (hδsmall : (F.dimension : ℝ) * (latticeCoordinateConstant F.dimension / X ^ (τ * (2 * a))) ≤ min 1 c)
    (hsize : let Y := X ^ τ
      let M := mainPrimeSpeedBound p cFrame
      let period := mainRowPeriods p
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      let N := ⌈mainRowBadClockCount F.dimension F.phaseRank M
        (mainWideTimeFactor M c * Y) (mainWidePhaseFactor r M * Y ^ (-a₀))⌉₊
      ((mainFundedContainer A Q Y).card : ℝ) * ((Y - Y / 2) / Y ^ (1 - ε) + 2) *
        (∏ k : {k : Fin r // k ≠ ref}, (period k / Y ^ (-c₀) + 2)) * N *
        mainFundedCells r A Y γ ε <
        ((mainReferenceSection (period ref) Y).card : ℝ) * mainFundedThreshold Y ν) :
    MainPrimeReturns p ref (integerColumnSpace F.columns) A (X ^ τ) γ ε c₀ a₀ ν b bands := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let W := integerColumnSpace F.columns
  let Y := X ^ τ
  let M := mainPrimeSpeedBound p cFrame
  let E := X ^ (g - τ - ℓ)
  let D := X ^ (τ * (2 * a))
  let low := Y ^ (-a₀)
  let high := Y ^ (-c₀)
  let Tw := mainWideTimeFactor M c * Y
  let Pw := mainWidePhaseFactor r M * low
  let Tt := Y ^ (1 - 2 * a)
  let Pt := Y ^ (-b)
  let ρ := high / 2
  have hcFrame : 0 < cFrame := hc.trans_le hcF
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hY : 1 < Y := hwin.scale_gt
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hM : 0 ≤ M := by unfold M mainPrimeSpeedBound; positivity
  have hMu : ‖F.speed‖ ≤ M := (F.uniform_reference_bounds hcFrame).2.1
  have hSpeed (k : Fin r) : c ≤ (F.speed : EuclideanSpace ℝ (Fin r)) k ∧
      (F.speed : EuclideanSpace ℝ (Fin r)) k ≤ M := by
    have hh := hcF.trans (F.speed_ge k)
    refine ⟨hh, ?_⟩
    have ha := le_abs_self ((F.speed : EuclideanSpace ℝ (Fin r)) k)
    have hnorm : |(F.speed : EuclideanSpace ℝ (Fin r)) k| ≤
        ‖(F.speed : EuclideanSpace ℝ (Fin r))‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (F.speed : EuclideanSpace ℝ (Fin r)) k
    exact ha.trans (hnorm.trans hMu)
  have hRec (k : Fin r) : c ≤ (mainRowPeriods p k)⁻¹ ∧ (mainRowPeriods p k)⁻¹ ≤ M := by
    refine ⟨by linarith [hv k], ?_⟩
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (spectralReciprocals p)
    have ha := le_abs_self (v k)
    have hb : |v k| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v k
    exact ha.trans (hb.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hcFrame.le)))
  have hE : 0 ≤ E := Real.rpow_nonneg hXpos.le _
  have hlow : 0 < low := Real.rpow_pos_of_pos hYpos _
  have hhigh : 0 < high := Real.rpow_pos_of_pos hYpos _
  have hLH : low ≤ high := hwin.lower_le.trans (by linarith)
  have htW : 0 < Tw := mul_pos (by unfold mainWideTimeFactor; positivity) hYpos
  have hpW : 0 < Pw := mul_pos (by unfold mainWidePhaseFactor; positivity) hlow
  have htT : 0 < Tt := Real.rpow_pos_of_pos hYpos _
  have hpT : 0 < Pt := Real.rpow_pos_of_pos hYpos _
  let w := F.mainMesh htW hpW hwin.wide_phase_le_time
  let t := F.mainMesh htT hpT hwin.tight_phase_le_time
  have hw := F.mainMesh_hasBasis htW hpW hwin.wide_phase_le_time hX
    hwin.wide_time_min hwin.wide_phase_min hheight htime herr
  have ht := F.mainMesh_hasBasis htT hpT hwin.tight_phase_le_time hX
    hwin.tight_time_min hwin.tight_phase_min hheight htime herr
  have hδW : 0 < latticeCoordinateConstant (Module.finrank ℝ W) / D := by
    rw [F.ambient_rank]; exact hδ
  have hδW₁ : (Module.finrank ℝ W : ℝ) * (latticeCoordinateConstant (Module.finrank ℝ W) / D) ≤ 1 := by
    rw [F.ambient_rank]; exact hδsmall.trans (min_le_left _ _)
  have hδT : (Module.finrank ℝ W : ℝ) * (latticeCoordinateConstant (Module.finrank ℝ W) / D) / 2 ≤
      min 1 c := by
    rw [F.ambient_rank]
    linarith [hδsmall, (lt_min zero_lt_one hc).le]
  have hDim : 3 ≤ Module.finrank ℝ W := by rw [F.ambient_rank]; exact F.dimension_ge
  obtain ⟨hbad,hclose⟩ := main_funded_bad_clock_count p hp W F.speed F.modes F.columns_span ref w
    hYpos.le (Real.rpow_nonneg hXpos.le _) (Real.rpow_nonneg hXpos.le _) hE hc hM
    hlow.le hLH htW hpW hMu F.mode_small hSpeed hRec F.speed_close hwin.mode_small
    hwin.wide_time hwin.wide_phase hw hδW hδW₁
  rw [F.ambient_rank] at hbad
  refine main_funded_row_choices p hp hinj ref (fun e => integerEuclideanCast r e ∈ W)
    hY hγ hε hν hQ (by simpa using hA) hπ bands htop hlow hLH hwin.high_le
    _ ?_ hclose (by simpa only [Fintype.card_fin] using hsize) ?_
  · dsimp only
    intro n hn
    rw [Finset.filter_congr_decidable]
    exact hbad n hn
  · intro i s j hj hb
    exact main_funded_terminal_row_return p hp W F.speed ref i F.reference_time_speed hDim
      hY.le hγ hε hQ hA hπ bands htop s j hj hb t htT hpT hc (half_pos hhigh) hE hM
      hSpeed hv F.speed_close hwin.error_le ht hδT hwin.tight_time_cap hwin.tight_center_small
      hwin.tight_phase_cap hwin.tight_error (by dsimp [ρ,low,high,Y]; linarith [hwin.lower_le])
      (by linarith [hhigh.le]) hwin.high_le


theorem main_eventual_prime_returns {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (ref : Fin r)
    {h H τ ℓ μ g cFrame a C A Q γ ε c₀ a₀ ν b c : ℝ} (bands d : ℕ)
    (hτ : 0 < τ) (hℓ : 0 < ℓ) (hε : 0 < ε) (hεa : ε < 2 * a) (ha₂ : 2 * a < 1)
    (hc₀ : 0 < c₀) (hlo : c₀ < a₀) (hb : c₀ < b) (hc : 0 < c) (hcF : c ≤ cFrame)
    (hv : ∀ k, 2 * c ≤ (mainRowPeriods p k)⁻¹)
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν ∧ ν < 1) (hQ : 1 ≤ Q)
    (hA : 16 * ((r : ℝ) + 1) * Q ^ 2 ≤ A)
    (hπ : ∀ k, (mainRowPeriods p k)⁻¹ ≤ Q ∧ mainRowPeriods p k ≤ Q)
    (htop : mainRowBandExponent γ ε bands = 1 - ε)
    (hmode : h < τ * c₀) (hwideError : g + τ * a₀ < ℓ) (htightError : g + τ * b < ℓ)
    (hwideMesh : a₀ ≤ C * a) (htightMesh : b ≤ C * a)
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ)
    (hbadPower : 0 ≤ 1 - (d : ℝ) * a₀)
    (hbudget : ε + (r : ℝ) * (γ + ε) + (r : ℝ) * c₀ < (d : ℝ) * a₀ - ν) :
    ∀ᶠ X : ℝ in atTop, ∀ F : PrimeSpectralMeshFrame (spectralReciprocals p) ref
        X h H τ ℓ μ g cFrame,
      F.phaseRank = d → MainPrimeReturns p ref (integerColumnSpace F.columns)
        A (X ^ τ) γ ε c₀ a₀ ν b bands := by
  let M := mainPrimeSpeedBound p cFrame
  let K := mainWideTimeFactor M c
  let L := mainWidePhaseFactor r M
  let bad (Y : ℝ) := ⌈mainRowBadClockCount (d + 1) d M (K * Y) (L * Y ^ (-a₀))⌉₊
  have hcFrame : 0 < cFrame := hc.trans_le hcF
  have hM : 0 ≤ M := by unfold M mainPrimeSpeedBound; positivity
  have hK : 0 ≤ K := by unfold K mainWideTimeFactor; positivity
  have hL : 0 ≤ L := by unfold L mainWidePhaseFactor; positivity
  have ha : 0 < a := by linarith
  have hA₀ : 0 ≤ A := (by positivity : (0 : ℝ) ≤ 16 * (↑r + 1) * Q ^ 2).trans hA
  have hwin := main_eventual_prime_windows r hτ hℓ hε hεa ha₂ hc₀ hlo hb hc hM
    hmode hwideError htightError hwideMesh htightMesh
  have hsmall := main_eventually_mesh_factor_small r hτ ha hc
  have hbad := main_eventual_bad_clock_power (s := d + 1) hM hK hL hbadPower
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have hdref : (Fintype.card {k : Fin r // k ≠ ref} : ℝ) ≤ r := by
    exact_mod_cast (Fintype.card_le_of_injective (Subtype.val : {k : Fin r // k ≠ ref} → Fin r)
      Subtype.val_injective).trans_eq (Fintype.card_fin r)
  have hbudget' : ε + (Fintype.card (Fin r) : ℝ) * (γ + ε) +
      (Fintype.card {k : Fin r // k ≠ ref} : ℝ) * c₀ < (d : ℝ) * a₀ - ν := by
    rw [Fintype.card_fin]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hdref hc₀.le) _).trans_lt hbudget
  have hsize := main_eventual_funded_partition (mainRowPeriods p)
    (fun k => Real.log_pos (by exact_mod_cast (hp k).one_lt)) ref A Q γ ε c₀ ν a₀ d
    hA₀ hQ hε.le hc₀.le bad hbad hbudget'
  filter_upwards [eventually_ge_atTop (1 : ℝ), hwin, hsmall,
    (tendsto_rpow_atTop hτ).eventually hsize] with X hX hw hS hsz
  intro F hd
  obtain ⟨hδ,hδsmall⟩ := hS F.dimension F.dimension_le
  have hdim : F.dimension = d + 1 := by rw [← F.phase_rank_succ, hd]
  refine F.main_returns_of_windows p hp hinj ref hX hc hcF hv hγ hε.le hν hQ hA hπ bands
    htop hheight htime herr hw hδ hδsmall ?_
  simpa only [hdim, hd, Fintype.card_fin] using hsz

end
end Erdos269Proof

end

/- Inlined local module MainFilterCommonDirection. -/
section


/-! A finite coefficient grid supplies a common orientation with a uniform margin. -/
namespace Erdos269Proof

open scoped Classical

theorem main_common_direction {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (v : κ → ι → ℝ) {low : ℝ} (hlow : 0 < low)
    (hv : ∀ a, ∃ j, low ≤ |v a j|) :
    let L := Fintype.card κ + 1
    ∃ w : ι → Fin L, ∀ a, low / 2 ≤ |∑ j, ((w j : ℕ) : ℝ) * v a j| := by
  classical
  dsimp only
  let L := Fintype.card κ + 1
  let G := ι → Fin L
  let f (a : κ) (w : G) := ∑ j, ((w j : ℕ) : ℝ) * v a j
  let bad (a : κ) : Finset G := Finset.univ.filter (fun w => |f a w| < low / 2)
  choose j hj using hv
  have hcard₀ : 0 < Fintype.card ι := Fintype.card_pos
  have hbad (a : κ) : (bad a).card ≤ L ^ (Fintype.card ι - 1) := by
    let restrict (w : bad a) (k : {k : ι // k ≠ j a}) := w.val k
    have hinj : Function.Injective restrict := by
      intro x y h
      have heq (k : ι) (hk : k ≠ j a) : x.val k = y.val k :=
        congrFun h ⟨k,hk⟩
      apply Subtype.ext
      funext k
      by_cases hk : k = j a
      · subst k
        by_contra hne
        have hne' : (x.val (j a) : ℕ) ≠ (y.val (j a) : ℕ) := fun e => hne (Fin.ext e)
        have hsep : 1 ≤ |((x.val (j a) : ℕ) : ℝ) - ((y.val (j a) : ℕ) : ℝ)| := by
          rcases lt_or_gt_of_ne hne' with hl | hr
          · have hh : ((x.val (j a) : ℕ) : ℝ) + 1 ≤ (y.val (j a) : ℕ) := by
              exact_mod_cast (show (x.val (j a) : ℕ) + 1 ≤ (y.val (j a) : ℕ) by omega)
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have hh : ((y.val (j a) : ℕ) : ℝ) + 1 ≤ (x.val (j a) : ℕ) := by
              exact_mod_cast (show (y.val (j a) : ℕ) + 1 ≤ (x.val (j a) : ℕ) by omega)
            rw [abs_of_nonneg (by linarith)]
            linarith
        have hdiff : f a x - f a y =
            (((x.val (j a) : ℕ) : ℝ) - ((y.val (j a) : ℕ) : ℝ)) * v a (j a) := by
          simp only [f, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single (j a)]
          · ring
          · intro i _ hi
            simp [heq i hi]
          · simp
        have h₁ : |f a x| < low / 2 := (Finset.mem_filter.mp x.property).2
        have h₂ : |f a y| < low / 2 := (Finset.mem_filter.mp y.property).2
        have hlo : low ≤ |f a x - f a y| := by
          rw [hdiff, abs_mul]
          exact (hj a).trans (le_mul_of_one_le_left (abs_nonneg _) hsep)
        linarith [abs_sub (f a x) (f a y)]
      · exact heq k hk
    have hc := Fintype.card_le_of_injective restrict hinj
    have hk : Fintype.card {k : ι // k ≠ j a} = Fintype.card ι - 1 := by
      have hh := Fintype.card_congr (Equiv.optionSubtypeNe (j a))
      rw [Fintype.card_option] at hh
      omega
    simpa [Fintype.card_fun, hk] using hc
  let U := Finset.univ.biUnion bad
  have hU : U.card ≤ Fintype.card κ * L ^ (Fintype.card ι - 1) := by
    calc
      _ ≤ ∑ a, (bad a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : κ, L ^ (Fintype.card ι - 1) := Finset.sum_le_sum (fun a _ => hbad a)
      _ = _ := by simp
  have hG : Fintype.card κ * L ^ (Fintype.card ι - 1) < Fintype.card G := by
    have hp : L ^ Fintype.card ι = L ^ (Fintype.card ι - 1) * L := by
      conv_lhs => rw [show Fintype.card ι = Fintype.card ι - 1 + 1 by omega, pow_succ]
    change _ < Fintype.card (ι → Fin L)
    rw [Fintype.card_fun, Fintype.card_fin, hp]
    have hL : Fintype.card κ < L := by dsimp [L]; omega
    have hpos : 0 < L ^ (Fintype.card ι - 1) := by positivity
    rw [mul_comm (Fintype.card κ)]
    exact Nat.mul_lt_mul_of_pos_left hL hpos
  have hn : ∃ w : G, w ∉ U := by
    by_contra! hh
    have hle : (Finset.univ : Finset G).card ≤ U.card :=
      Finset.card_le_card (fun w _ => hh w)
    exact (not_le_of_gt (hU.trans_lt hG)) (by simpa using hle)
  obtain ⟨w,hw⟩ := hn
  refine ⟨w, fun a => le_of_not_gt ?_⟩
  intro h
  exact hw (Finset.mem_biUnion.mpr
    ⟨a,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

theorem main_common_direction_subset_spread {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (v : κ → ι → ℝ) {low : ℝ} (hlow : 0 < low)
    (hv : ∀ a, ∃ j, low ≤ |v a j|) :
    ∃ w : ι → Fin (Fintype.card κ + 1), ∃ reverse : κ → Bool,
      (∀ a, low / 2 ≤ ∑ j, ((w j : ℕ) : ℝ) * (if reverse a then -v a j else v a j)) ∧
      ∀ (S : Finset κ), S.Nonempty → ∃ j : ι,
        low / (2 * Fintype.card ι * (Fintype.card κ + 1)) ≤
          |∑ a ∈ S, if reverse a then -v a j else v a j| := by
  classical
  obtain ⟨w,hw⟩ := main_common_direction v hlow hv
  let f (a : κ) := ∑ j, ((w j : ℕ) : ℝ) * v a j
  let reverse (a : κ) : Bool := decide (f a < 0)
  let V (a : κ) (j : ι) := if reverse a then -v a j else v a j
  have he (a : κ) : (∑ j, ((w j : ℕ) : ℝ) * V a j) = |f a| := by
    by_cases h : f a < 0
    · simp only [V, reverse, decide_eq_true_eq, if_pos h, mul_neg, Finset.sum_neg_distrib]
      exact (abs_of_neg h).symm
    · simp only [V, reverse, decide_eq_true_eq, if_neg h, abs_of_nonneg (le_of_not_gt h), f]
  refine ⟨w,reverse,fun a => (hw a).trans_eq (he a).symm,?_⟩
  intro S hS
  let z (j : ι) := ∑ a ∈ S, V a j
  let D := low / (2 * Fintype.card ι * (Fintype.card κ + 1))
  change ∃ j, D ≤ |z j|
  have hR : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hL : (0 : ℝ) < (Fintype.card κ : ℝ) + 1 := by positivity
  have hD : 0 < D := div_pos hlow (by positivity)
  have hsum : (∑ j, ((w j : ℕ) : ℝ) * z j) = ∑ a ∈ S, |f a| := by
    dsimp [z]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => he a)
  obtain ⟨a,ha⟩ := hS
  have hlo : low / 2 ≤ (∑ j, ((w j : ℕ) : ℝ) * z j) := by
    rw [hsum]
    exact (hw a).trans (Finset.single_le_sum (fun k _ => abs_nonneg (f k)) ha)
  by_contra! hz
  have hu (j : ι) : ((w j : ℕ) : ℝ) * z j < (Fintype.card κ + 1) * D := by
    have hW : ((w j : ℕ) : ℝ) ≤ (Fintype.card κ : ℝ) + 1 := by
      have hj := (w j).isLt.le
      exact_mod_cast hj
    calc
      _ ≤ ((w j : ℕ) : ℝ) * |z j| := mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (Fintype.card κ + 1) * |z j| := mul_le_mul_of_nonneg_right hW (abs_nonneg _)
      _ < _ := mul_lt_mul_of_pos_left (hz j) hL
  have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hu j)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  have hEq : (Fintype.card ι : ℝ) * ((Fintype.card κ + 1) * D) = low / 2 := by
    dsimp [D]
    field_simp
  rw [hEq] at ht
  exact (not_lt_of_ge hlo) ht

theorem main_common_word_phase_spread {ι : Type*} [Fintype ι] [Nonempty ι]
    (period : ι → ℝ) (ref : ι) (E : List (ι → ℤ)) {low : ℝ} (hlow : 0 < low)
    (hphase : ∀ e ∈ E, ∃ j, low ≤ |mainClockPhase period ref e j|) :
    ∃ w : ι → Fin (E.length + 1), ∃ reverse : Fin E.length → Bool,
      let es (a : Fin E.length) := if reverse a then -E.get a else E.get a
      (∀ a, low / 2 ≤ ∑ j, ((w j : ℕ) : ℝ) * mainClockPhase period ref (es a) j) ∧
      ∀ S : Finset (Fin E.length), S.Nonempty → ∃ j,
        low / (2 * Fintype.card ι * (E.length + 1)) ≤
          |mainClockPhase period ref (∑ a ∈ S, es a) j| := by
  classical
  let v (a : Fin E.length) (j : ι) := mainClockPhase period ref (E.get a) j
  have hv (a : Fin E.length) : ∃ j, low ≤ |v a j| := hphase (E.get a) (List.get_mem _ _)
  obtain ⟨w,rev,hpos,hspread⟩ := main_common_direction_subset_spread v hlow hv
  let w' (j : ι) : Fin (E.length + 1) := (w j).cast (by simp)
  let es (a : Fin E.length) : ι → ℤ := if rev a then -E.get a else E.get a
  let φ (j : ι) : (ι → ℤ) →+ ℝ := {
    toFun := fun e => mainClockPhase period ref e j
    map_zero' := by simp [mainClockPhase]
    map_add' := fun a b => by simp only [mainClockPhase, Pi.add_apply, Int.cast_add, mul_add]; ring }
  have he (a : Fin E.length) (j : ι) :
      φ j (es a) = if rev a then -v a j else v a j := by
    by_cases h : rev a
    · simp only [es, h, ite_true, map_neg] <;> rfl
    · simp only [es, h, ite_false] <;> rfl
  refine ⟨w',rev,?_,?_⟩
  · intro a
    change low / 2 ≤ ∑ j, ((w' j : ℕ) : ℝ) * φ j (es a)
    simp only [he,w', Fin.val_cast]
    exact hpos a
  · intro S hS
    obtain ⟨j,hj⟩ := hspread S hS
    refine ⟨j,?_⟩
    change _ ≤ |φ j (∑ a ∈ S, es a)|
    rw [map_sum]
    simp only [he]
    simpa only [Fintype.card_fin] using hj

end Erdos269Proof

end

/- Inlined local module MainFilterWordReflection. -/
section


/-! Reversing individual main clock directions shifts the exact row labels. -/
namespace Erdos269Proof

theorem main_roster_operator_reflect {Clock : Type*} (own : Clock → ℤ)
    (reverse : Clock → Bool) (m : ℤ) (E : List Clock) (f : ℤ → ℤ) (n : ℤ) :
    mainRosterOperator (fun e => if reverse e then -own e else own e) m E f n =
      (-1 : ℤ) ^ (E.filter reverse).length *
        mainRosterOperator own m E f (n - m * ((E.filter reverse).map own).sum) := by
  induction E generalizing n with
  | nil => simp [mainRosterOperator, ownClockPacket]
  | cons e E ih =>
    let r := m * own e
    let δ := m * ((E.filter reverse).map own).sum
    let k := (-1 : ℤ) ^ (E.filter reverse).length
    let F := mainRosterOperator own m E f
    cases h : reverse e with
    | false =>
      simp only [mainRosterOperator, List.map_cons, ownClockPacket, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, h, Bool.false_eq_true, ite_false, List.filter_cons, ownClockDifference]
      change mainRosterOperator (fun e => if reverse e then -own e else own e) m E f (n + r) -
        mainRosterOperator (fun e => if reverse e then -own e else own e) m E f n =
          k * (F (n - δ + r) - F (n - δ))
      rw [ih, ih]
      change k * F (n + r - δ) - k * F (n - δ) = _
      rw [show n + r - δ = n - δ + r by ring]
      ring
    | true =>
      simp only [mainRosterOperator, List.map_cons, ownClockPacket, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, h, ite_true, List.filter_cons, List.length_cons, List.sum_cons,
        ownClockDifference, mul_neg]
      change mainRosterOperator (fun e => if reverse e then -own e else own e) m E f (n + -r) -
        mainRosterOperator (fun e => if reverse e then -own e else own e) m E f n =
          (-1 : ℤ) ^ ((E.filter reverse).length + 1) *
            (F (n - m * (own e + ((E.filter reverse).map own).sum) + r) -
              F (n - m * (own e + ((E.filter reverse).map own).sum)))
      rw [ih, ih, pow_succ]
      change k * F (n + -r - δ) - k * F (n - δ) = k * -1 * (_ - _)
      rw [show n - m * (own e + ((E.filter reverse).map own).sum) + r = n - δ by dsimp [r,δ]; ring,
        show n - m * (own e + ((E.filter reverse).map own).sum) = n + -r - δ by dsimp [r,δ]; ring]
      ring

theorem main_roster_operator_reflect_indices {ι : Type*} (i : ι)
    (E : List (ι → ℤ)) (reverse : Fin E.length → Bool) (m : ℤ) (f : ℤ → ℤ) (n : ℤ) :
    let I := List.finRange E.length
    let reversed := I.filter reverse
    let E' := I.map (fun a => if reverse a then -E.get a else E.get a)
    mainRosterOperator (fun e => e i) m E' f n =
      (-1 : ℤ) ^ reversed.length *
        mainRosterOperator (fun e => e i) m E f
          (n - m * (reversed.map fun a => E.get a i).sum) := by
  dsimp only
  let I := List.finRange E.length
  let own (a : Fin E.length) := E.get a i
  let revOwn (a : Fin E.length) := if reverse a then -own a else own a
  have hl : mainRosterOperator (fun e => e i) m (I.map
      (fun a => if reverse a then -E.get a else E.get a)) f n =
      mainRosterOperator revOwn m I f n := by
    change ownClockPacket ((I.map _).map _) f n = ownClockPacket (I.map _) f n
    rw [List.map_map]
    apply congrArg (fun L => ownClockPacket L f n)
    apply List.map_congr_left
    intro a _
    cases h : reverse a <;> simp [own, revOwn, h]
  have hr (k : ℤ) : mainRosterOperator own m I f k =
      mainRosterOperator (fun e => e i) m E f k := by
    change ownClockPacket (I.map fun a => m * (E.get a i)) f k =
      ownClockPacket (E.map fun e => m * e i) f k
    have he : I.map (fun a => m * (E.get a i)) = E.map (fun e => m * e i) := by
      calc
        _ = (I.map E.get).map (fun e => m * e i) := by simp [List.map_map]
        _ = _ := by rw [show I.map E.get = E from List.map_get_finRange E]
    rw [he]
  rw [hl, show revOwn = (fun a => if reverse a then -own a else own a) by rfl,
    main_roster_operator_reflect, hr]

end Erdos269Proof

end

/- Inlined local module MainFilterOrientedPhysical. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Physical and integer bounds for the actual occurrences in an oriented main word. -/
namespace Erdos269Proof

open scoped Classical

def mainOrientedOccurrence {r : ℕ} (E : List (Fin r → ℤ))
    (reverse : Fin E.length → Bool) (k : Fin E.length) : Fin r → ℤ :=
  if reverse k then -E.get k else E.get k

structure MainOrientedPhysical {r : ℕ} (period : Fin r → ℝ) (ref : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (E : List (Fin r → ℤ))
    (low high time Q : ℝ) where
  covector : Fin r → Fin (E.length + 1)
  reverse : Fin E.length → Bool
  cast_mem : ∀ k, integerEuclideanCast r (mainOrientedOccurrence E reverse k) ∈ W
  positive : ∀ k, low / 2 ≤
    ∑ j, ((covector j : ℕ) : ℝ) * mainClockPhase period ref (mainOrientedOccurrence E reverse k) j
  spread : ∀ S : Finset (Fin E.length), S.Nonempty → ∃ j,
    low / (2 * (r : ℝ) * (E.length + 1)) ≤
      |mainClockPhase period ref (∑ k ∈ S, mainOrientedOccurrence E reverse k) j|
  phase_cap : ∀ (S : Finset (Fin E.length)) j,
    |mainClockPhase period ref (∑ k ∈ S, mainOrientedOccurrence E reverse k) j| ≤ S.card * high
  time_cap : ∀ (S : Finset (Fin E.length)) j,
    |period j * (((∑ k ∈ S, mainOrientedOccurrence E reverse k) j : ℤ) : ℝ)| ≤
      S.card * (time + high)
  height_cap : ∀ (S : Finset (Fin E.length)) j,
    |(((∑ k ∈ S, mainOrientedOccurrence E reverse k) j : ℤ) : ℝ)| ≤
      Q * (S.card * (time + high))

namespace MainOrientedPhysical

variable {r : ℕ} {period : Fin r → ℝ} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {E : List (Fin r → ℤ)}
    {low high time Q : ℝ}

def word (G : MainOrientedPhysical period ref W E low high time Q) : List (Fin r → ℤ) :=
  (List.finRange E.length).map (mainOrientedOccurrence E G.reverse)

def reversed (G : MainOrientedPhysical period ref W E low high time Q) : List (Fin E.length) :=
  (List.finRange E.length).filter G.reverse

theorem reflected_row (G : MainOrientedPhysical period ref W E low high time Q)
    (i : Fin r) (m : ℤ) (f : ℤ → ℤ) (n : ℤ) :
    mainRosterOperator (fun e => e i) m G.word f n =
      (-1 : ℤ) ^ G.reversed.length * mainRosterOperator (fun e => e i) m E f
        (n - m * (G.reversed.map fun a => E.get a i).sum) := by
  exact main_roster_operator_reflect_indices i E G.reverse m f n

noncomputable def model (G : MainOrientedPhysical period ref W E low high time Q)
    (k : Fin E.length) : W :=
  ⟨integerEuclideanCast r (mainOrientedOccurrence E G.reverse k), G.cast_mem k⟩

theorem model_sum (G : MainOrientedPhysical period ref W E low high time Q)
    (S : Finset (Fin E.length)) :
    ((∑ k ∈ S, G.model k : W) : EuclideanSpace ℝ (Fin r)) =
      integerEuclideanCast r (∑ k ∈ S, mainOrientedOccurrence E G.reverse k) := by
  simp only [Submodule.coe_sum, map_sum, model]

theorem pairwise_phase_cap (G : MainOrientedPhysical period ref W E low high time Q)
    (S : Finset (Fin E.length)) (i j : Fin r) :
    let z := ∑ k ∈ S, mainOrientedOccurrence E G.reverse k
    |period i * (z i : ℝ) - period j * (z j : ℝ)| ≤ 2 * S.card * high := by
  dsimp only
  let z := ∑ k ∈ S, mainOrientedOccurrence E G.reverse k
  have he : period i * (z i : ℝ) - period j * (z j : ℝ) =
      mainClockPhase period ref z i - mainClockPhase period ref z j := by
    unfold mainClockPhase
    ring
  change |period i * (z i : ℝ) - period j * (z j : ℝ)| ≤ _
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (G.phase_cap S i) (G.phase_cap S j)).trans_eq (by ring))

end MainOrientedPhysical

private theorem main_subset_abs_cap {r : ℕ} (φ : (Fin r → ℤ) →+ ℝ)
    {N : ℕ} (S : Finset (Fin N)) (e : Fin N → Fin r → ℤ) {C : ℝ}
    (h : ∀ i, |φ (e i)| ≤ C) :
    |φ (∑ i ∈ S, e i)| ≤ (S.card : ℝ) * C := by
  rw [map_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := S) (fun i _ => h i))

theorem main_oriented_physical {r : ℕ} (period : Fin r → ℝ) (ref : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (E : List (Fin r → ℤ))
    {low high time Q : ℝ} (hπ : ∀ j, 0 < period j) (hinv : ∀ j, (period j)⁻¹ ≤ Q)
    (hlow : 0 < low) (hhigh : 0 ≤ high) (htime : 0 ≤ time)
    (hphase : ∀ e ∈ E, ∃ j, low ≤ |mainClockPhase period ref e j|)
    (hphaseCap : ∀ e ∈ E, ∀ j, |mainClockPhase period ref e j| ≤ high)
    (href : ∀ e ∈ E, |period ref * (e ref : ℝ)| ≤ time)
    (hW : ∀ e ∈ E, integerEuclideanCast r e ∈ W) :
    Nonempty (MainOrientedPhysical period ref W E low high time Q) := by
  letI : Nonempty (Fin r) := ⟨ref⟩
  obtain ⟨w,reverse,hpos,hspread⟩ := main_common_word_phase_spread period ref E hlow hphase
  let es := mainOrientedOccurrence E reverse
  let φ (j : Fin r) : (Fin r → ℤ) →+ ℝ := {
    toFun := fun e => mainClockPhase period ref e j
    map_zero' := by simp [mainClockPhase]
    map_add' := fun e f => by simp only [mainClockPhase, Pi.add_apply, Int.cast_add, mul_add]; ring }
  let t (j : Fin r) : (Fin r → ℤ) →+ ℝ := {
    toFun := fun e => period j * (e j : ℝ)
    map_zero' := by simp
    map_add' := fun e f => by simp [Pi.add_apply, Int.cast_add, mul_add] }
  have htCap (S : Finset (Fin E.length)) (j : Fin r) :
      |t j (∑ k ∈ S, es k)| ≤ S.card * (time + high) := by
    apply main_subset_abs_cap
    intro k
    have hk := main_row_return_coordinate_time period ref (E.get k)
      (href _ (List.get_mem _ _)) (hphaseCap _ (List.get_mem _ _)) j
    change |t j (E.get k)| ≤ time + high at hk
    by_cases h : reverse k <;> simpa only [es, mainOrientedOccurrence, h, Bool.false_eq_true, ite_true, ite_false,
      map_neg, abs_neg] using hk
  refine ⟨⟨w,reverse,?_,hpos,?_,?_,htCap,?_⟩⟩
  · intro k
    have hk := hW (E.get k) (List.get_mem _ _)
    by_cases h : reverse k
    · simpa only [mainOrientedOccurrence, h, ite_true, map_neg] using W.neg_mem hk
    · simpa only [mainOrientedOccurrence, h, Bool.false_eq_true, ite_false] using hk
  · simpa only [Fintype.card_fin, mainOrientedOccurrence] using hspread
  · intro S j
    change |φ j (∑ k ∈ S, es k)| ≤ _
    apply main_subset_abs_cap
    intro k
    have hk : |φ j (E.get k)| ≤ high := hphaseCap (E.get k) (List.get_mem _ _) j
    by_cases h : reverse k <;> simpa only [es, mainOrientedOccurrence, h, Bool.false_eq_true, ite_true, ite_false,
      map_neg, abs_neg] using hk
  · intro S j
    let z := ∑ k ∈ S, es k
    have hT := htCap S j
    change |period j * (z j : ℝ)| ≤ S.card * (time + high) at hT
    rw [abs_mul, abs_of_pos (hπ j), mul_comm] at hT
    have hh := (le_div_iff₀ (hπ j)).mpr hT
    rw [div_eq_mul_inv] at hh
    exact hh.trans (by
      rw [mul_comm Q]
      exact mul_le_mul_of_nonneg_left (hinv j) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg htime hhigh)))

end Erdos269Proof

end

/- Inlined local module MainFilterRosterSigns. -/
section


/-! The signed shortening recursion preserves unit integer coefficients. -/
namespace Erdos269Proof

open scoped Classical

def MainRosterUnitWeights {Clock State : Type*} (A : List (MainRosterTerm Clock State)) : Prop :=
  ∀ a ∈ A, |a.weight| = 1

theorem main_extend_unit_weights {Clock State : Type*}
    (F : List Clock) (A : List (MainRosterTerm Clock State)) {w : ℤ}
    (hw : |w| = 1) (hA : MainRosterUnitWeights A) :
    MainRosterUnitWeights (mainExtendTerms F w A) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  change |w * b.weight| = 1
  rw [abs_mul, hw, hA b hb, one_mul]

theorem main_axis_children_unit_weights {ι : Type*} [DecidableEq ι]
    (d : ι → ℤ) (L : List ι) (B : ι → MainFilterAxis)
    (a : ℤ × (ι → MainFilterAxis)) (ha : a ∈ mainAxisChildren d L B) : |a.1| = 1 := by
  induction L generalizing B with
  | nil => simp [mainAxisChildren] at ha
  | cons j tail ih =>
    simp only [mainAxisChildren, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · norm_num
    · norm_num
    · exact ih _ ha

theorem main_row_children_unit_weights {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (r : MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap)
    (a : ℤ × MainRowChart ι cap bands stepCap) (ha : a ∈ mainRowChildren r s) : |a.1| = 1 := by
  by_cases h : mainRowTerminal s.band
  · simp [mainRowChildren,h] at ha
  · simp only [mainRowChildren, ite_eq_right h] at ha
    obtain ⟨b,hb,hx⟩ := List.mem_filterMap.mp ha
    rw [(main_row_axis_route_exact s b a hx).1]
    exact main_axis_children_unit_weights r.source _ s.box b hb

private theorem main_merge_unit_child_rosters {Clock State : Type*}
    (own : Clock → ℤ) (clock : State → Clock)
    (f err : State → ℤ → ℤ → ℤ) (children : List (ℤ × State)) (D : ℕ)
    (hsign : ∀ c ∈ children, |c.1| = 1)
    (h : ∀ c ∈ children, ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ D ∧ mainRosterSupported clock E A ∧ MainRosterUnitWeights A ∧
      ∀ m : ℤ, 0 < m → mainRosterOperator own m E (f c.2 m) = mainRosterValue own err m A) :
    ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ children.length * D ∧ mainRosterSupported clock E A ∧ MainRosterUnitWeights A ∧
      ∀ m : ℤ, 0 < m → mainRosterOperator own m E (mainChildrenValue f m children) =
        mainRosterValue own err m A := by
  induction children with
  | nil => exact ⟨[], [], by simp, by simp [mainRosterSupported], by simp [MainRosterUnitWeights],
      fun _ _ => rfl⟩
  | cons c children ih =>
    obtain ⟨Ec,Ac,hEc,hAc,huC,hc⟩ := h c List.mem_cons_self
    obtain ⟨Et,At,hEt,hAt,huT,ht⟩ := ih
      (fun a ha => hsign a (List.mem_cons_of_mem _ ha))
      (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨Ec ++ Et, mainExtendTerms Et c.1 Ac ++ mainExtendTerms Ec 1 At, ?_,
      main_roster_supported_merge clock Ec Et Ac At c.1 hAc hAt, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.add_mul, one_mul]
      omega
    · intro a ha
      exact (List.mem_append.mp ha).elim
        (main_extend_unit_weights Et Ac (hsign c List.mem_cons_self) huC a)
        (main_extend_unit_weights Ec At (abs_one : |(1 : ℤ)| = 1) huT a)
    · intro m hm
      rw [mainChildrenValue, map_add, map_zsmul, main_roster_value_append,
        main_roster_value_extend, main_roster_value_extend, one_smul]
      have hperm : (Ec ++ Et).Perm (Et ++ Ec) := List.perm_append_comm
      rw [main_roster_operator_perm own m hperm (f c.2 m),
        main_roster_operator_append, hc m hm, main_roster_operator_append, ht m hm]

theorem main_supported_unit_clock_roster {Clock State : Type*}
    (own : Clock → ℤ) (f err : State → ℤ → ℤ → ℤ)
    (clock : State → Clock) (child : State → List (ℤ × State)) (rank : State → ℕ) (B : ℕ)
    (hchildren : ∀ s, (child s).length ≤ B ∧ ∀ c ∈ child s, rank c.2 < rank s)
    (hsign : ∀ s, ∀ c ∈ child s, |c.1| = 1)
    (hexact : ∀ s (m : ℤ), 0 < m →
      ownClockDifference (m * own (clock s)) (f s m) =
        err s m + mainChildrenValue f m (child s)) :
    ∀ s, ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ (B + 1) ^ (rank s + 1) ∧ mainRosterSupported clock E A ∧
        MainRosterUnitWeights A ∧
        ∀ m : ℤ, 0 < m → mainRosterOperator own m E (f s m) = mainRosterValue own err m A := by
  intro s
  generalize hk : rank s = k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    have hc (c : ℤ × State) (hc : c ∈ child s) :
        ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
          E.length ≤ (B + 1) ^ k ∧ mainRosterSupported clock E A ∧ MainRosterUnitWeights A ∧
          ∀ m : ℤ, 0 < m → mainRosterOperator own m E (f c.2 m) = mainRosterValue own err m A := by
      have hr : rank c.2 < k := hk ▸ (hchildren s).2 c hc
      obtain ⟨E,A,hE,ht,hu,hval⟩ := ih (rank c.2) hr c.2 rfl
      exact ⟨E,A,hE.trans (Nat.pow_le_pow_right (by omega) (by omega)),ht,hu,hval⟩
    obtain ⟨E,A,hE,hA,hu,hval⟩ :=
      main_merge_unit_child_rosters own clock f err (child s) ((B + 1) ^ k) (hsign s) hc
    refine ⟨E ++ [clock s], ⟨s,1,E⟩ :: A, ?_, ?_, ?_, ?_⟩
    · have hd := hE.trans (Nat.mul_le_mul_right ((B + 1) ^ k) (hchildren s).1)
      have hpos : 0 < (B + 1) ^ k := Nat.pow_pos (by omega)
      rw [List.length_append, List.length_singleton, pow_succ', Nat.add_mul, Nat.one_mul]
      omega
    · obtain ⟨hcard,hclock,hterm⟩ := hA
      refine ⟨by simp [hcard], ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hclock e he
        · exact ⟨s,(List.mem_singleton.mp he).symm⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨by simp,fun e he => List.mem_append.mpr (Or.inl he)⟩
        · exact ⟨(hterm a ha).1.trans (by simp),fun e he =>
            List.mem_append.mpr (Or.inl ((hterm a ha).2 e he))⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact abs_one
      · exact hu a ha
    · intro m hm
      rw [main_roster_operator_append]
      have hstep : mainRosterOperator own m [clock s] (f s m) =
          err s m + mainChildrenValue f m (child s) := hexact s m hm
      rw [hstep, map_add, hval m hm]
      simp [mainRosterValue]

theorem main_actual_unit_row_roster {ι Clock : Type*} [Fintype ι] [DecidableEq ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ} (period : ι → ℝ) (hperiod : ∀ j, 0 < period j)
    (ownPeriod : ℝ) (own : Clock → ℤ)
    (R : MainRowChart ι cap bands stepCap → MainRowReturn ι Clock)
    (s : MainRowChart ι cap bands stepCap) :
    ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock (MainRowChart ι cap bands stepCap)),
      E.length ≤ (2 * Fintype.card ι + 1) ^ (Fintype.card ι * (bands + 1) + 1) ∧
      mainRosterSupported (fun s => (R s).clock) E A ∧ MainRosterUnitWeights A ∧
      ∀ m : ℤ, 0 < m → mainRosterOperator own m E (mainRowValue period ownPeriod s m) =
        mainRosterValue own (fun s => mainRowError period ownPeriod own (R s) s) m A := by
  obtain ⟨E,A,hE,hA,hsign,hval⟩ :=
    main_supported_unit_clock_roster own (mainRowValue period ownPeriod)
      (fun s => mainRowError period ownPeriod own (R s) s) (fun s => (R s).clock)
      (fun s => mainRowChildren (R s) s) (fun s => mainRowRank bands s.band) (2 * Fintype.card ι)
      (fun s => main_row_children_count_rank (R s) s)
      (fun s => main_row_children_unit_weights (R s) s)
      (fun s m hm => main_row_exact_stage period hperiod ownPeriod own (R s) s m hm) s
  have hr := s.room
  exact ⟨E,A,hE.trans (Nat.pow_le_pow_right (by omega) (by omega)),hA,hsign,hval⟩

theorem main_unit_roster_mass {Clock State : Type*} (A : List (MainRosterTerm Clock State))
    (T : ℕ) (hA : MainRosterUnitWeights A) (hT : ∀ a ∈ A, a.outerWord.length ≤ T) :
    (A.map (fun a => |(a.weight : ℝ)| * (2 : ℝ) ^ a.outerWord.length)).sum ≤
      (A.length : ℝ) * (2 : ℝ) ^ T := by
  induction A with
  | nil => simp
  | cons a tail ih =>
    have htail := ih (fun b hb => hA b (List.mem_cons_of_mem _ hb))
      (fun b hb => hT b (List.mem_cons_of_mem _ hb))
    have ha : |(a.weight : ℝ)| = 1 := by exact_mod_cast hA a List.mem_cons_self
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hT a List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, ha, one_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end Erdos269Proof

end

/- Inlined local module MainFilterGlobalRoster. -/
section


/-! One main clock word for all rows, with the unused factors retained at their actual labels. -/
namespace Erdos269Proof

open scoped Classical

private theorem main_global_word_row_suffix {ι Clock : Type*} (owners : List ι)
    (rowWord : ι → List Clock) (i : ι) (hi : i ∈ owners) :
    ∃ U : List Clock, (owners.flatMap rowWord).Perm (U ++ rowWord i) := by
  induction owners with
  | nil => simp at hi
  | cons j tail ih =>
    rcases List.mem_cons.mp hi with he | hi
    · subst j
      exact ⟨tail.flatMap rowWord, by
        simpa only [List.flatMap_cons] using
          (List.perm_append_comm (l₁ := rowWord i) (l₂ := tail.flatMap rowWord))⟩
    · obtain ⟨U, hU⟩ := ih hi
      exact ⟨rowWord j ++ U, by
        simpa [List.append_assoc] using List.Perm.append_left (rowWord j) hU⟩

private theorem main_global_word_length {ι Clock : Type*} (owners : List ι)
    (rowWord : ι → List Clock) (D : ℕ) (hD : ∀ i, (rowWord i).length ≤ D) :
    (owners.flatMap rowWord).length ≤ owners.length * D := by
  induction owners with
  | nil => simp
  | cons i tail ih =>
    have hi := hD i
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    omega

theorem main_global_clock_roster {ι Clock : Type*} [Fintype ι] {State : ι → Type*}
    (own : ι → Clock → ℤ) (clock : (i : ι) → State i → Clock)
    (f : ι → ℤ → ℤ → ℤ) (err : (i : ι) → State i → ℤ → ℤ → ℤ) (D : ℕ)
    (h : ∀ i, ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock (State i)),
      E.length ≤ D ∧ mainRosterSupported (clock i) E A ∧ MainRosterUnitWeights A ∧
      ∀ m : ℤ, 0 < m → mainRosterOperator (own i) m E (f i m) =
        mainRosterValue (own i) (err i) m A) :
    ∃ E : List Clock, ∃ A : (i : ι) → List (MainRosterTerm Clock (State i)),
      E.length ≤ Fintype.card ι * D ∧
      (∀ e ∈ E, ∃ i, ∃ s, clock i s = e) ∧
      ∀ i, (A i).length ≤ D ∧ MainRosterUnitWeights (A i) ∧
        (∀ a ∈ A i, a.outerWord.length ≤ E.length ∧ ∀ e ∈ a.outerWord, e ∈ E) ∧
        ∀ m : ℤ, 0 < m → mainRosterOperator (own i) m E (f i m) =
          mainRosterValue (own i) (err i) m (A i) := by
  classical
  choose rowWord rowTerms hD hterms hweights heval using h
  let owners := (Finset.univ : Finset ι).toList
  let E := owners.flatMap rowWord
  have hperm (i : ι) : ∃ U, E.Perm (U ++ rowWord i) :=
    main_global_word_row_suffix owners rowWord i (by simp [owners])
  choose U hU using hperm
  let A (i : ι) := mainExtendTerms (U i) 1 (rowTerms i)
  refine ⟨E,A,?_,?_,?_⟩
  · simpa [E, owners] using main_global_word_length owners rowWord D hD
  · intro e he
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
    obtain ⟨s,hs⟩ := (hterms i).2.1 e hi
    exact ⟨i,s,hs⟩
  · intro i
    obtain ⟨hlen,_,hA⟩ := hterms i
    refine ⟨by simpa [A, mainExtendTerms, hlen] using hD i,
      main_extend_unit_weights _ _ (abs_one : |(1 : ℤ)| = 1) (hweights i), ?_, ?_⟩
    · intro a ha
      change a ∈ (rowTerms i).map (fun a => ⟨a.source, 1 * a.weight, U i ++ a.outerWord⟩) at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hB,hmem⟩ := hA b hb
      have ht := (hU i).length_eq
      constructor
      · simp only [List.length_append] at ht ⊢
        omega
      · intro e he
        apply (hU i).mem_iff.mpr
        exact List.mem_append.mpr ((List.mem_append.mp he).elim Or.inl
          (fun hh => Or.inr (hmem e hh)))
    · intro m hm
      change mainRosterOperator (own i) m E (f i m) =
        mainRosterValue (own i) (err i) m (mainExtendTerms (U i) 1 (rowTerms i))
      rw [main_roster_operator_perm (own i) m (hU i), main_roster_operator_append,
        heval i m hm, main_roster_value_extend, one_smul]

end Erdos269Proof

end

/- Inlined local module MainFilterGlobalOriginal. -/
section



/-! Relabel the actual strict complementary counts in every row of the common main word. -/
namespace Erdos269Proof

open scoped Classical

private def main_complement_prime_equiv {ι : Type*} {P : Finset ℕ} (p : ι ≃ P) (i : ι) :
    {j : ι // j ≠ i} ≃ P.erase (p i : ℕ) where
  toFun j := ⟨p j, Finset.mem_erase.mpr
    ⟨fun e => j.property (p.injective (Subtype.ext e)), (p j).property⟩⟩
  invFun q := ⟨p.symm ⟨q, Finset.mem_of_mem_erase q.property⟩, fun e =>
    (Finset.mem_erase.mp q.property).1 (by
      simpa only [Equiv.apply_symm_apply] using congrArg (fun x => (p x : ℕ)) e)⟩
  left_inv j := Subtype.ext (p.symm_apply_apply j)
  right_inv q := Subtype.ext (congrArg (fun x : P => (x : ℕ)) (p.apply_symm_apply
    ⟨q, Finset.mem_of_mem_erase q.property⟩))

theorem main_actual_global_prime_roster {ι : Type*} [Fintype ι] {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (p : ι ≃ P)
    (hι : 1 < Fintype.card ι)
    {Clock : Type*} {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ}
    (own : ι → Clock → ℤ)
    (R : (i : ι) → MainRowChart {j : ι // j ≠ i} cap bands stepCap →
      MainRowReturn {j : ι // j ≠ i} Clock) :
    let D := (2 * Fintype.card ι + 1) ^ (Fintype.card ι * (bands + 1) + 1)
    let State (i : ι) := MainRowChart {j : ι // j ≠ i} cap bands stepCap
    let err (i : ι) (s : State i) :=
      mainRowError (fun j : {j : ι // j ≠ i} => Real.log (p j : ℕ))
        (Real.log (p i : ℕ)) (own i) (R i s) s
    ∃ E : List Clock, ∃ A : (i : ι) → List (MainRosterTerm Clock (State i)),
      E.length ≤ Fintype.card ι * D ∧
      (∀ e ∈ E, ∃ i, ∃ s, (R i s).clock = e) ∧
      ∀ i, (A i).length ≤ D ∧ MainRosterUnitWeights (A i) ∧
        (∀ a ∈ A i, a.outerWord.length ≤ E.length ∧ ∀ e ∈ a.outerWord, e ∈ E) ∧
        ∀ m : ℤ, 0 < m →
          mainRosterOperator (own i) m E (forcingSmoothOwnCount (P.erase (p i : ℕ)) (p i : ℕ)) =
            mainRosterValue (own i) (err i) m (A i) := by
  classical
  dsimp only
  let D := (2 * Fintype.card ι + 1) ^ (Fintype.card ι * (bands + 1) + 1)
  let period (i : ι) (j : {j : ι // j ≠ i}) := Real.log (p j : ℕ)
  let f (i : ι) (_m : ℤ) := forcingSmoothOwnCount (P.erase (p i : ℕ)) (p i : ℕ)
  refine main_global_clock_roster own (fun i s => (R i s).clock) f
    (fun i s => mainRowError (period i) (Real.log (p i : ℕ)) (own i) (R i s) s) D ?_
  intro i
  letI : Nonempty {j : ι // j ≠ i} := by
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hι i
    exact ⟨⟨j,hj⟩⟩
  let s := mainRootRowChart {j : ι // j ≠ i} cap bands stepCap
  have hπ (j : {j : ι // j ≠ i}) : 0 < period i j := by
    apply Real.log_pos
    exact_mod_cast (hP _ (p j).property).one_lt
  obtain ⟨E,A,hE,hA,hweights,hval⟩ := main_actual_unit_row_roster (period i) hπ (Real.log (p i : ℕ))
    (own i) (R i) s
  have hcard : Fintype.card {j : ι // j ≠ i} ≤ Fintype.card ι :=
    Fintype.card_le_of_injective Subtype.val Subtype.coe_injective
  refine ⟨E,A,hE.trans ?_,hA,hweights,?_⟩
  · unfold D
    refine (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcard) 1) _).trans ?_
    exact Nat.pow_le_pow_right (by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_right (bands + 1) hcard) 1)
  · intro m hm
    have hv : mainRowValue (period i) (Real.log (p i : ℕ)) s m = f i m := by
      let e := main_complement_prime_equiv p i
      have hsub : ∀ q ∈ P.erase (p i : ℕ), q.Prime :=
        fun q hq => hP q (Finset.mem_of_mem_erase hq)
      funext n
      have he := main_source_count_relabel e
        (fun q : P.erase (p i : ℕ) => Real.log (q : ℕ)) (fun _ => ⟨0,none⟩) m
        (Real.log (p i : ℕ) * (n : ℝ))
      have hbase := main_smooth_count_is_free_source hsub m (Real.log (p i : ℕ) * (n : ℝ))
      change mainSourceCount (period i) (fun _ => ⟨0,none⟩) m
        (Real.log (p i : ℕ) * (n : ℝ)) = _
      rw [show period i = (fun q : P.erase (p i : ℕ) => Real.log (q : ℕ)) ∘ e by rfl]
      simpa [f, forcingSmoothOwnCount, mul_comm, Function.comp_def] using he.trans hbase.symm
    rw [← hv]
    exact hval m hm

end Erdos269Proof

end

/- Inlined local module MainFilterPrimeOrientedRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! One physical oriented main word and its exact signed original row rosters. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section
def mainPrimeRosterBound (r bands : ℕ) : ℕ := (2 * r + 1) ^ (r * (bands + 1) + 1)

abbrev MainPrimeRowChoice (r : ℕ) (A Y γ ε : ℝ) (bands : ℕ) :=
  (i : Fin r) → MainFundedChart i A Y γ ε bands →
    MainRowReturn (MainComplement (Fin r) i) (Fin r → ℤ)

def mainPrimeRowError {r : ℕ} (p : Fin r → ℕ) {A Y γ ε : ℝ} {bands : ℕ}
    (R : MainPrimeRowChoice r A Y γ ε bands) (i : Fin r) (s : MainFundedChart i A Y γ ε bands) :
    ℤ → ℤ → ℤ :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  mainRowError (fun j : MainComplement (Fin r) i => mainRowPeriods p j)
    (mainRowPeriods p i) (fun e => e i) (R i s) s

structure MainPrimeOrientedRoster {r : ℕ} {P : Finset ℕ} (p : Fin r ≃ P) (ref : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (A Q Y γ ε c₀ a₀ ν b : ℝ)
    (bands : ℕ) where
  returns : MainPrimeRowChoice r A Y γ ε bands
  returns_valid : MainPrimeReturnProperties (fun k => (p k : ℕ)) ref W
    A Y γ ε c₀ a₀ ν b bands returns
  clocks : List (Fin r → ℤ)
  terms : (i : Fin r) → List (MainRosterTerm (Fin r → ℤ) (MainFundedChart i A Y γ ε bands))
  physical : MainOrientedPhysical (mainRowPeriods (fun k => (p k : ℕ))) ref W clocks
    (Y ^ (-a₀)) (Y ^ (-c₀)) (Y ^ (1 - ε)) Q
  clock_count : clocks.length ≤ r * mainPrimeRosterBound r bands
  origins : ∀ e ∈ clocks, ∃ i s, (returns i s).clock = e
  term_bounds : ∀ i, (terms i).length ≤ mainPrimeRosterBound r bands ∧
    MainRosterUnitWeights (terms i) ∧
    ∀ a ∈ terms i, a.outerWord.length ≤ clocks.length ∧ ∀ e ∈ a.outerWord, e ∈ clocks
  unreflected_exact : ∀ (i : Fin r) (m : ℤ), 0 < m →
    mainRosterOperator (fun e => e i) m clocks (forcingSmoothOwnCount (P.erase (p i : ℕ)) (p i : ℕ)) =
      mainRosterValue (fun e => e i) (mainPrimeRowError (fun k => (p k : ℕ)) returns i) m (terms i)

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}

theorem reflected_exact (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (i : Fin r) (m : ℤ) (hm : 0 < m) (n : ℤ) :
    mainRosterOperator (fun e => e i) m G.physical.word
        (forcingSmoothOwnCount (P.erase (p i : ℕ)) (p i : ℕ)) n =
      (-1 : ℤ) ^ G.physical.reversed.length *
        mainRosterValue (fun e => e i) (mainPrimeRowError (fun k => (p k : ℕ)) G.returns i) m (G.terms i)
          (n - m * (G.physical.reversed.map fun a => G.clocks.get a i).sum) := by
  rw [G.physical.reflected_row, G.unreflected_exact i m hm]

theorem uniform_physical_bounds (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (hY : 0 < Y) (hQ : 0 ≤ Q) (hHigh : Y ^ (-c₀) ≤ Y ^ (1 - ε))
    (S : Finset (Fin G.clocks.length)) :
    let N := r * mainPrimeRosterBound r bands
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let z := ∑ k ∈ S, mainOrientedOccurrence G.clocks G.physical.reverse k
    (S.Nonempty → ∃ j, Y ^ (-a₀) / (2 * (r : ℝ) * (N + 1)) ≤
      |mainClockPhase period ref z j|) ∧
    (∀ j, |mainClockPhase period ref z j| ≤ (N : ℝ) * Y ^ (-c₀)) ∧
    (∀ j, |period j * (z j : ℝ)| ≤ 2 * (N : ℝ) * Y ^ (1 - ε)) ∧
    ∀ j, |(z j : ℝ)| ≤ 2 * Q * (N : ℝ) * Y ^ (1 - ε) := by
  dsimp only
  let N := r * mainPrimeRosterBound r bands
  let H := Y ^ (-c₀)
  let T := Y ^ (1 - ε)
  have hS : S.card ≤ G.clocks.length := by simpa using Finset.card_le_univ S
  have hN : (S.card : ℝ) ≤ N := by exact_mod_cast hS.trans G.clock_count
  have hE : (G.clocks.length : ℝ) ≤ N := by exact_mod_cast G.clock_count
  have hT : 0 ≤ T := Real.rpow_nonneg hY.le _
  have hH : 0 ≤ H := Real.rpow_nonneg hY.le _
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ref.isLt)
  have hscale : S.card * (T + H) ≤ 2 * (N : ℝ) * T := by
    calc
      _ ≤ (N : ℝ) * (T + T) := mul_le_mul hN (add_le_add le_rfl hHigh) (add_nonneg hT hH)
        (Nat.cast_nonneg _)
      _ = _ := by ring
  refine ⟨?_,fun j => (G.physical.phase_cap S j).trans (mul_le_mul_of_nonneg_right hN hH),
    fun j => (G.physical.time_cap S j).trans hscale, fun j => ?_⟩
  · intro hs
    obtain ⟨j,hj⟩ := G.physical.spread S hs
    have hden : 2 * (r : ℝ) * (G.clocks.length + 1) ≤ 2 * (r : ℝ) * (N + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) (by positivity)
    exact ⟨j,(div_le_div_of_nonneg_left (Real.rpow_nonneg hY.le _) (by positivity) hden).trans hj⟩
  · exact (G.physical.height_cap S j).trans
      ((mul_le_mul_of_nonneg_left hscale hQ).trans_eq (by ring))

end MainPrimeOrientedRoster


theorem main_prime_oriented_roster {r : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    (p : Fin r ≃ P) (ref : Fin r) (hr : 1 < r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (hY : 0 < Y) (hπ : ∀ j, (mainRowPeriods (fun k => (p k : ℕ)) j)⁻¹ ≤ Q)
    (hR : MainPrimeReturns (fun k => (p k : ℕ)) ref W A Y γ ε c₀ a₀ ν b bands) :
    Nonempty (MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands) := by
  obtain ⟨R,hR⟩ := hR
  have hr' : 1 < Fintype.card (Fin r) := by simpa only [Fintype.card_fin] using hr
  obtain ⟨E,terms,hE,hOrigin,ht⟩ :=
    main_actual_global_prime_roster hP p hr' (fun i (e : Fin r → ℤ) => e i) R
  let period := mainRowPeriods (fun k => (p k : ℕ))
  have hpos (j : Fin r) : 0 < period j :=
    Real.log_pos (by exact_mod_cast (hP (p j) (p j).property).one_lt)
  have hSpread (e : Fin r → ℤ) (he : e ∈ E) : ∃ j, Y ^ (-a₀) ≤ |mainClockPhase period ref e j| := by
    obtain ⟨i,s,rfl⟩ := hOrigin e he
    exact (hR i s).1.lowerPhase
  have hCap (e : Fin r → ℤ) (he : e ∈ E) (j : Fin r) :
      |mainClockPhase period ref e j| ≤ Y ^ (-c₀) := by
    obtain ⟨i,s,rfl⟩ := hOrigin e he
    exact (hR i s).1.upperPhase j
  have hTime (e : Fin r → ℤ) (he : e ∈ E) : |period ref * (e ref : ℝ)| ≤ Y ^ (1 - ε) := by
    obtain ⟨i,s,rfl⟩ := hOrigin e he
    exact (hR i s).1.referenceTime
  have hmem (e : Fin r → ℤ) (he : e ∈ E) : integerEuclideanCast r e ∈ W := by
    obtain ⟨i,s,rfl⟩ := hOrigin e he
    exact (hR i s).2.1
  obtain ⟨G⟩ := main_oriented_physical period ref W E hpos hπ (Real.rpow_pos_of_pos hY _)
    (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg hY.le _) hSpread hCap hTime hmem
  refine ⟨⟨R,hR,E,terms,G,?_,hOrigin,?_,?_⟩⟩
  · simpa only [mainPrimeRosterBound, Fintype.card_fin] using hE
  · intro i
    exact ⟨by simpa only [mainPrimeRosterBound, Fintype.card_fin] using (ht i).1,
      (ht i).2.1,(ht i).2.2.1⟩
  · exact fun i => (ht i).2.2.2

theorem frequently_prime_frame_phase_rank {α : Type*} {l : Filter α} {r : ℕ}
    (v : Fin r → ℝ) (ref : Fin r) (X : α → ℝ) {h H τ ℓ μ g c : ℝ}
    (hF : ∃ᶠ n in l, Nonempty (PrimeSpectralMeshFrame v ref (X n) h H τ ℓ μ g c)) :
    ∃ d : ℕ, 2 ≤ d ∧ d + 1 ≤ r ∧
      ∃ᶠ n in l, ∃ F : PrimeSpectralMeshFrame v ref (X n) h H τ ℓ μ g c, F.phaseRank = d := by
  have hf : ∃ᶠ n in l, ∃ d : Fin (r + 1),
      ∃ F : PrimeSpectralMeshFrame v ref (X n) h H τ ℓ μ g c,
        F.phaseRank = d ∧ 2 ≤ (d : ℕ) ∧ (d : ℕ) + 1 ≤ r := by
    refine hF.mono ?_
    rintro n ⟨F⟩
    have h₁ : 2 ≤ F.phaseRank := by have := F.phase_rank_succ; have := F.dimension_ge; omega
    have h₂ : F.phaseRank + 1 ≤ r := F.phase_rank_succ.le.trans F.dimension_le
    exact ⟨⟨F.phaseRank, by omega⟩, F, rfl, h₁, h₂⟩
  obtain ⟨d, hd⟩ := Filter.frequently_exists.mp hf
  obtain ⟨_, _, _, hlo, hhi⟩ := hd.exists
  exact ⟨d, hlo, hhi, hd.mono (fun _ ⟨F, he, _⟩ => ⟨F, he⟩)⟩

end
end Erdos269Proof

end

/- Inlined local module SourceStageGates. -/
section



/-! Raw endpoint operations for one independent row of an aligned source cone. -/

namespace Erdos269Proof

structure SourceStageEndpoint where
  lower : Bool
  boundary : GateBoundary
  scale : ℝ

def SourceStageEndpoint.shift (a : SourceStageEndpoint) (δ : ℝ) : SourceStageEndpoint :=
  { a with scale := a.scale + δ }

def SourceStageEndpoint.complement (a : SourceStageEndpoint) : SourceStageEndpoint :=
  { a with lower := !a.lower, boundary := a.boundary.flip }

def SourceStageEndpoint.holds (a : SourceStageEndpoint) (v m : ℝ) : Prop :=
  if a.lower then upperCondition a.boundary v (m * a.scale)
  else upperCondition a.boundary (m * a.scale) v

theorem SourceStageEndpoint.holds_complement (a : SourceStageEndpoint) (v m : ℝ) :
    a.complement.holds v m ↔ ¬ a.holds v m := by
  rcases a with ⟨(_ | _), (_ | _), a⟩ <;>
    simp [SourceStageEndpoint.complement, SourceStageEndpoint.holds, upperCondition,
      GateBoundary.flip, not_lt, not_le]

theorem SourceStageEndpoint.holds_shift (a : SourceStageEndpoint) (v m δ : ℝ) :
    (a.shift δ).holds v m ↔ a.holds (v - m * δ) m := by
  rcases a with ⟨(_ | _), (_ | _), a⟩ <;>
    simp [SourceStageEndpoint.shift, SourceStageEndpoint.holds, upperCondition, mul_add] <;>
    constructor <;> intro h <;> linarith

def sourceStageBandHolds (band : List SourceStageEndpoint) (v m : ℝ) : Prop :=
  ∀ a ∈ band, a.holds v m

noncomputable def sourceStageBandValue (band : List SourceStageEndpoint) (v m : ℝ) : ℤ :=
  predicateBit (sourceStageBandHolds band v m)

theorem sourceStageBandHolds_shift (band : List SourceStageEndpoint) (v m δ : ℝ) :
    sourceStageBandHolds (band.map (·.shift δ)) v m ↔
      sourceStageBandHolds band (v - m * δ) m := by
  simp [sourceStageBandHolds, SourceStageEndpoint.holds_shift]

theorem sourceStageBandValue_cons (a : SourceStageEndpoint) (band : List SourceStageEndpoint)
    (v m : ℝ) :
    sourceStageBandValue (a :: band) v m =
      predicateBit (a.holds v m) * sourceStageBandValue band v m := by
  rw [sourceStageBandValue, sourceStageBandValue, predicateBit_and]
  simp [sourceStageBandHolds]

def sourceStageBandDifference (δ : ℝ) :
    List SourceStageEndpoint → List (ℤ × List SourceStageEndpoint)
  | [] => []
  | a :: rest =>
      (1, a :: (a.shift δ).complement :: rest.map (·.shift δ)) ::
      (-1, a.complement :: a.shift δ :: rest.map (·.shift δ)) ::
      (sourceStageBandDifference δ rest).map (fun child => (child.1, a :: child.2))

theorem sourceStageBandDifference_length (δ : ℝ) (band : List SourceStageEndpoint) :
    (sourceStageBandDifference δ band).length = 2 * band.length := by
  induction band with
  | nil => simp [sourceStageBandDifference]
  | cons a rest ih =>
    simp only [sourceStageBandDifference, List.length_cons, List.length_map, ih]
    omega

private theorem sourceStage_bit_difference (p q : Prop) :
    predicateBit p - predicateBit q =
      predicateBit p * predicateBit (¬ q) - predicateBit (¬ p) * predicateBit q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [predicateBit, hp, hq]

theorem sourceStageBandDifference_eval (δ : ℝ) (band : List SourceStageEndpoint)
    (v m : ℝ) :
    ((sourceStageBandDifference δ band).map
      (fun child => child.1 * sourceStageBandValue child.2 v m)).sum =
        sourceStageBandValue band v m -
          sourceStageBandValue (band.map (·.shift δ)) v m := by
  induction band with
  | nil => simp [sourceStageBandDifference]
  | cons a rest ih =>
    simp only [sourceStageBandDifference, List.map_cons, List.map_map, List.sum_cons,
      Function.comp_def, sourceStageBandValue_cons, one_mul, neg_one_mul,
      SourceStageEndpoint.holds_complement]
    have hsum :
        ((sourceStageBandDifference δ rest).map (fun child =>
          child.1 * (predicateBit (a.holds v m) * sourceStageBandValue child.2 v m))).sum =
        predicateBit (a.holds v m) * ((sourceStageBandDifference δ rest).map
          (fun child => child.1 * sourceStageBandValue child.2 v m)).sum := by
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro child _
      ring
    rw [hsum, ih]
    have hbits := sourceStage_bit_difference (a.holds v m) ((a.shift δ).holds v m)
    linear_combination -sourceStageBandValue (List.map (·.shift δ) rest) v m * hbits

theorem sourceStageEndpoint_changed_bound (a : SourceStageEndpoint) (v m δ : ℝ)
    (hchange : ¬ (a.holds v m ↔ (a.shift δ).holds v m)) :
    |v - m * a.scale| ≤ |m * δ| := by
  have halg : m * (a.scale + δ) - m * a.scale = m * δ := by ring
  have hshifted : m * (a.shift δ).scale = m * (a.scale + δ) := rfl
  rw [← halg, ← hshifted]
  apply between_endpoints_abs_bound
  rcases a with ⟨(_ | _), b, a⟩
  · apply upperGate_difference_support b
    intro hab
    apply hchange
    simp only [SourceStageEndpoint.holds, Bool.false_eq_true, if_false]
    unfold upperGate predicateBit at hab
    by_cases h : upperCondition b (m * a) v <;>
      by_cases h' : upperCondition b (m * (a + δ)) v <;>
      simp [SourceStageEndpoint.shift, h, h'] at hab ⊢
  · apply upperGate_difference_support b.flip
    intro hab
    apply hchange
    have hl := congrArg (fun z : ℤ => 1 - z) hab
    change lowerGate b (m * a) v = lowerGate b (m * (a + δ)) v at hl
    rw [lowerGate_eq, lowerGate_eq] at hl
    simp only [SourceStageEndpoint.holds, if_true, SourceStageEndpoint.shift]
    unfold predicateBit at hl
    by_cases h : upperCondition b v (m * a) <;>
      by_cases h' : upperCondition b v (m * (a + δ)) <;> simp [h, h'] at hl ⊢

theorem sourceStageBandDifference_strip {δ : ℝ} {band : List SourceStageEndpoint}
    {child : ℤ × List SourceStageEndpoint} (hc : child ∈ sourceStageBandDifference δ band) :
    ∃ a ∈ band, ∀ v m, sourceStageBandHolds child.2 v m →
      |v - m * a.scale| ≤ |m * δ| := by
  induction band generalizing child with
  | nil => simp [sourceStageBandDifference] at hc
  | cons a rest ih =>
    simp only [sourceStageBandDifference, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | rfl | ⟨prior, hp, rfl⟩
    · refine ⟨a, List.mem_cons_self, fun v m hh => ?_⟩
      apply sourceStageEndpoint_changed_bound
      intro heq
      have hleft := hh a (by simp)
      have hright := ((a.shift δ).holds_complement v m).mp
        (hh (a.shift δ).complement (by simp))
      exact hright (heq.mp hleft)
    · refine ⟨a, List.mem_cons_self, fun v m hh => ?_⟩
      apply sourceStageEndpoint_changed_bound
      intro heq
      have hleft := (a.holds_complement v m).mp (hh a.complement (by simp))
      have hright := hh (a.shift δ) (by simp)
      exact hleft (heq.mpr hright)
    · obtain ⟨b, hb, hstrip⟩ := ih hp
      exact ⟨b, List.mem_cons_of_mem _ hb, fun v m hh =>
        hstrip v m (fun c hc => hh c (List.mem_cons_of_mem _ hc))⟩

theorem sourceStageBandDifference_atom_bound {δ : ℝ} {band : List SourceStageEndpoint}
    {child : ℤ × List SourceStageEndpoint} (hc : child ∈ sourceStageBandDifference δ band) :
    child.2.length = band.length + 1 ∧ (child.1 = 1 ∨ child.1 = -1) := by
  induction band generalizing child with
  | nil => simp [sourceStageBandDifference] at hc
  | cons a rest ih =>
    simp only [sourceStageBandDifference, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | rfl | ⟨prior, hp, rfl⟩
    · simp
    · simp
    · simpa [Nat.add_assoc] using ih hp

end Erdos269Proof

end

/- Inlined local module SourceStageRows. -/
section



/-! A row-grouped difference keeps every unselected strip at its full prior width bound. -/

namespace Erdos269Proof

open scoped BigOperators

structure SourceStageRows (X : Type*) (k n : ℕ) where
  row : Fin n → (Fin k → ℝ) →ₗ[ℝ] ℝ
  base : Fin n → X → ℝ
  own : Fin n → ℝ
  clip : X → ℤ → Finset (Fin k → ℤ)

abbrev SourceStageBands (n : ℕ) := Fin n → List SourceStageEndpoint

def SourceStageRows.raw {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    (i : Fin n) (x : X) (z : Fin k → ℤ) (h : ℤ) : ℝ :=
  R.row i (fun j => (z j : ℝ)) - R.base i x - R.own i * h

def SourceStageRows.increment {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    (e : ℤ) (d : Fin k → ℤ) (i : Fin n) : ℝ :=
  R.own i * e - R.row i (fun j => (d j : ℝ))

def sourceStageShiftBands {n : ℕ} (B : SourceStageBands n) (δ : Fin n → ℝ) :
    SourceStageBands n := fun i => (B i).map (·.shift (δ i))

theorem SourceStageRows.raw_translate {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    (i : Fin n) (x : X) (z d : Fin k → ℤ) (h m e : ℤ) :
    R.raw i x (z + m • d) (h + m * e) = R.raw i x z h - m * R.increment e d i := by
  have hshift := sourceRow_reindex (R.row i) (R.base i) (R.own i) 0 x z d h m e
  simp only [sourceRowValue, zero_mul, sub_zero] at hshift
  unfold raw increment
  rw [hshift]
  ring

noncomputable def sourceStageBandProduct {n : ℕ} (B : SourceStageBands n)
    (v : Fin n → ℝ) (m : ℝ) : ℤ :=
  ∏ i, sourceStageBandValue (B i) (v i) m

def sourceStageMixedBands {n : ℕ} (B : SourceStageBands n) (δ : Fin n → ℝ)
    (j : Fin n) (child : List SourceStageEndpoint) : SourceStageBands n :=
  fun i => if i = j then child else if i < j then B i else sourceStageShiftBands B δ i

noncomputable def sourceStageBandChildren {n : ℕ} (B : SourceStageBands n) (δ : Fin n → ℝ) :
    List (ℤ × SourceStageBands n) :=
  (List.finRange n).flatMap (fun j =>
    (sourceStageBandDifference (δ j) (B j)).map (fun child =>
      (child.1, sourceStageMixedBands B δ j child.2)))

private theorem sourceStage_finProduct_difference {n : ℕ} (a b : Fin n → ℤ) :
    (∏ i, a i) - (∏ i, b i) =
      ∑ j, (a j - b j) * ∏ i, if i = j then 1 else if i < j then a i else b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ a, Fin.prod_univ_succ b, Fin.sum_univ_succ]
    have hne0 (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have hlt0 (i : Fin n) : (0 : Fin (n + 1)) < i.succ := by
      change 0 < i.val + 1
      omega
    simp only [Fin.prod_univ_succ, eq_self, ite_true, one_mul, Fin.succ_ne_zero,
      Fin.not_lt_zero, ite_false, hne0, hlt0, Fin.succ_inj,
      Fin.succ_lt_succ_iff]
    have hsum :
        (∑ j : Fin n, (a j.succ - b j.succ) *
          (a 0 * ∏ i : Fin n, if i = j then 1 else if i < j then a i.succ else b i.succ)) =
        a 0 * (∑ j : Fin n, (a j.succ - b j.succ) *
          ∏ i : Fin n, if i = j then 1 else if i < j then a i.succ else b i.succ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum, ← ih (fun i => a i.succ) (fun i => b i.succ)]
    ring

theorem sourceStageBandChildren_eval {n : ℕ} (B : SourceStageBands n) (δ v : Fin n → ℝ)
    (m : ℝ) :
    ((sourceStageBandChildren B δ).map
      (fun child => child.1 * sourceStageBandProduct child.2 v m)).sum =
        sourceStageBandProduct B v m - sourceStageBandProduct (sourceStageShiftBands B δ) v m := by
  unfold sourceStageBandChildren
  rw [List.map_flatMap]
  have hterm (j : Fin n) :
      ((sourceStageBandDifference (δ j) (B j)).map
        (fun child => child.1 * sourceStageBandProduct (sourceStageMixedBands B δ j child.2) v m)).sum =
      (sourceStageBandValue (B j) (v j) m -
          sourceStageBandValue (sourceStageShiftBands B δ j) (v j) m) *
        ∏ i, if i = j then 1 else if i < j then sourceStageBandValue (B i) (v i) m
          else sourceStageBandValue (sourceStageShiftBands B δ i) (v i) m := by
    have hd :
        sourceStageBandValue (B j) (v j) m -
          sourceStageBandValue (sourceStageShiftBands B δ j) (v j) m =
        ((sourceStageBandDifference (δ j) (B j)).map
          (fun child => child.1 * sourceStageBandValue child.2 (v j) m)).sum :=
      (sourceStageBandDifference_eval (δ j) (B j) (v j) m).symm
    rw [hd, ← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro child _
    rw [mul_assoc]
    congr 1
    unfold sourceStageBandProduct
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [sourceStageMixedBands, eq_self, ite_true, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    simp only [ite_eq_right hne]
    split <;> rfl
  simp only [List.flatMap, List.sum_flatten, List.map_map, Function.comp_def, hterm]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  exact (sourceStage_finProduct_difference _ _).symm

/- A cap bound does not depend on own offset. A strip bound translates with its row.
   The coefficient in either bound is fixed across the whole multiplier range. -/
def SourceStageRows.hasWidth {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    (allowed : ℤ → Prop) (i : Fin n) (B : List SourceStageEndpoint) (W : ℝ) : Prop :=
  (∃ center : X → ℝ, ∃ c : ℝ, ∀ x m, allowed m → ∀ z ∈ R.clip x m,
    |R.row i (fun j => (z j : ℝ)) - center x - (m : ℝ) * c| ≤ W) ∨
  ∃ c : ℝ, ∀ v (m : ℤ), allowed m → sourceStageBandHolds B v m → |v - (m : ℝ) * c| ≤ W

theorem SourceStageRows.hasWidth_shift {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    {allowed : ℤ → Prop} {i : Fin n} {B : List SourceStageEndpoint} {W : ℝ}
    (h : R.hasWidth allowed i B W) (δ : ℝ) :
    R.hasWidth allowed i (B.map (·.shift δ)) W := by
  rcases h with hcap | ⟨c, hc⟩
  · exact Or.inl hcap
  · refine Or.inr ⟨c + δ, fun v m hm hband => ?_⟩
    have hbound := hc (v - (m : ℝ) * δ) m hm ((sourceStageBandHolds_shift B v m δ).mp hband)
    simpa only [mul_add, ← sub_sub, add_comm c δ] using hbound

theorem SourceStageRows.hasWidth_strip {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    {allowed : ℤ → Prop} {i : Fin n} {B : List SourceStageEndpoint}
    {δ W : ℝ} {child : ℤ × List SourceStageEndpoint}
    (hchild : child ∈ sourceStageBandDifference δ B)
    (herror : ∀ m : ℤ, allowed m → |(m : ℝ) * δ| ≤ W) :
    R.hasWidth allowed i child.2 W := by
  obtain ⟨a, _, ha⟩ := sourceStageBandDifference_strip hchild
  exact Or.inr ⟨a.scale, fun v m hm hband => (ha v m hband).trans (herror m hm)⟩

theorem SourceStageRows.width_center {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    {allowed : ℤ → Prop} {i : Fin n} {B : List SourceStageEndpoint} {W : ℝ}
    (h : R.hasWidth allowed i B W) :
    ∃ center : X → ℝ, ∃ b c : ℝ, ∀ x h m, allowed m →
      ∀ z ∈ R.clip x m, sourceStageBandHolds B (R.raw i x z h) m →
      |R.row i (fun j => (z j : ℝ)) - (center x + b * (h : ℝ) + c * (m : ℝ))| ≤ W := by
  rcases h with ⟨center, c, hc⟩ | ⟨c, hc⟩
  · refine ⟨center, 0, c, fun x h m hm z hz _ => ?_⟩
    simpa only [zero_mul, add_zero, ← sub_sub, mul_comm c] using hc x m hm z hz
  · refine ⟨R.base i, R.own i, c, fun x h m hm z _ hband => ?_⟩
    simpa only [SourceStageRows.raw, ← sub_sub, mul_comm c] using
      hc (R.raw i x z h) m hm hband

end Erdos269Proof

end
