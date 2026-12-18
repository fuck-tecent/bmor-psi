import Conjectures.Erdos.P269.Part03
noncomputable section
/- Inlined local module MainFilterAssembly. -/
section




/-! Explicit signed child boxes and a one-witness-per-index cell. -/
namespace Erdos269Proof

open scoped Classical

theorem main_quantile_witnesses_in_bins {G A κ : Type*} [Inhabited G] [Fintype κ]
    (S : Finset G) (own : G → A) (height : G → ℝ) (W : ℝ)
    (f : κ → G → ℝ) (w l r : κ → ℝ)
    (hw : ∀ j, 0 < w j) (hends : ∀ j, l j ≤ r j)
    (hcap : ∀ z ∈ S, height z ≤ W → ∀ j, l j ≤ f j z ∧ f j z ≤ r j)
    (hproj : (mainProjected S own height W).Nonempty) :
    ∃ (T : Finset A) (witness : A → G),
      ((mainProjected S own height W).card : ℝ) ≤
        (∏ j, ((r j - l j) / w j + 2)) * T.card ∧
      (∀ n ∈ T, witness n ∈ S ∧ own (witness n) = n ∧ height (witness n) ≤ W) ∧
      ∀ a ∈ T, ∀ a' ∈ T, ∀ j, |f j (witness a) - f j (witness a')| < w j := by
  obtain ⟨witness, h⟩ := main_choose_witnesses S own height W
  let z (n : A) := (witness n).getD default
  have hz {n : A} (hn : n ∈ mainProjected S own height W) :
      z n ∈ S ∧ own (z n) = n ∧ height (z n) ≤ W := by
    obtain ⟨x, hx, he, ho, hxw⟩ := h n hn
    simpa [z, he] using And.intro hx (And.intro ho hxw)
  obtain ⟨T, hsub, hsize, hclose⟩ := main_floor_cells (mainProjected S own height W)
    (fun j n => f j (z n)) w l r hw hends
    (fun n hn => hcap _ (hz hn).1 (hz hn).2.2) hproj
  exact ⟨T, z, hsize, fun n hn => hz (hsub hn), hclose⟩

def mainAxisChildren {ι : Type*} [DecidableEq ι] (d : ι → ℤ) :
    List ι → (ι → MainFilterAxis) → List (ℤ × (ι → MainFilterAxis))
  | [], _ => []
  | j :: rest, B =>
      (1, Function.update B j ((B j).gained (d j))) ::
      (-1, Function.update B j ((B j).lost (d j))) ::
      mainAxisChildren d rest (Function.update B j ((B j).shift (d j)))

theorem main_axis_children_length {ι : Type*} [DecidableEq ι]
    (d : ι → ℤ) (L : List ι) (B : ι → MainFilterAxis) :
    (mainAxisChildren d L B).length = 2 * L.length := by
  induction L generalizing B with
  | nil => rfl
  | cons j rest ih =>
    simp only [mainAxisChildren, List.length_cons, ih]
    omega

theorem main_axis_children_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (d : ι → ℤ) (m : ℤ) (t : ℝ)
    (L : List ι) (B : ι → MainFilterAxis) :
    ((mainAxisChildren d L B).map (fun child =>
      child.1 * mainSourceCount period child.2 m t)).sum =
      mainAxisTelescoping period d m t L B := by
  induction L generalizing B with
  | nil => rfl
  | cons j rest ih =>
    simp only [mainAxisChildren, List.map_cons, List.sum_cons, mainAxisTelescoping, ih,
      one_mul, neg_one_mul]
    ring

theorem main_actual_filter_splits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (hperiod : ∀ j, 0 < period j)
    (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e m n : ℤ) (hm : 0 < m) (L : List ι)
    (hL : L.Nodup) (hcover : ∀ j, j ∈ L) :
    mainSourceCount period box m (ownPeriod * ((n + m * e : ℤ) : ℝ) + (m : ℝ) * θ) -
        mainSourceCount period box m (ownPeriod * n + (m : ℝ) * θ) =
      ((mainAxisChildren d L box).map (fun child =>
        child.1 * mainSourceCount period child.2 m (ownPeriod * n + (m : ℝ) * θ))).sum +
      (if mainLogRow period d ≤ ownPeriod * e then 1 else -1) *
        (mainCrossingSet period box ownPeriod θ d e m n).ncard := by
  rw [main_actual_source_difference period hperiod box ownPeriod θ d e m n hm,
    main_axis_children_sum]
  congr 1
  simpa only [hcover, ite_true] using
    main_axis_telescoping period hperiod d m hm (ownPeriod * n + (m : ℝ) * θ) L hL box

theorem main_recenter_free_axes {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (m : ℤ) (u θ : ℝ) :
    let d : ι → ℤ := fun j => if (box j).upper = none then (box j).lower else 0
    mainSourceCount period box m (u + (m : ℝ) * θ) =
      mainSourceCount period (fun j => (box j).shift (d j)) m
        (u + (m : ℝ) * (θ - mainLogRow period d)) := by
  intro d
  have h := main_source_count_reindex period box m
    (u + (m : ℝ) * (θ - mainLogRow period d)) d
  rw [show u + (m : ℝ) * (θ - mainLogRow period d) +
    (m : ℝ) * mainLogRow period d = u + (m : ℝ) * θ by ring] at h
  exact h

end Erdos269Proof

end

/- Inlined local module MainFilterSelection. -/
section



/-! The same genuine wide return carries a signed source witness. -/
namespace Erdos269Proof

open scoped Classical

theorem main_wide_clock_with_source {ι G κ : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (period : ι → ℝ) (hp : ∀ j, 0 < period j) (ref i : ι)
    (S A U₀ : Finset ℤ) (hA : A.Nonempty)
    (cell : Finset G) (own : G →+ ℤ) (f : κ → G →+ ℝ) (w : κ → ℝ)
    (hwit : ∀ a ∈ A, ∃ z ∈ cell, own z = a)
    (hclose : ∀ u ∈ cell, ∀ v ∈ cell, ∀ k, |f k u - f k v| ≤ w k)
    (hU₀ : ∀ n ∈ S, mainTranslate A (mainNearestClock period ref n i) ⊆ U₀)
    (L U length low high : ℝ) (ht : ∀ n ∈ S, L ≤ (n : ℝ) * period ref ∧
      (n : ℝ) * period ref ≤ U)
    (hLU : L ≤ U) (hlen : 0 < length) (hhigh : 0 < high) (hlow : 0 < low)
    (M : ℕ) (hbad : ∀ n ∈ S, (S.filter (fun n' =>
      ∀ j, |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) j| < low)).card ≤ M)
    (hsize : (U₀.card : ℝ) * ((U - L) / length + 2) *
        (∏ j : {j : ι // j ≠ ref}, (period j / high + 2)) * M < (S.card : ℝ) * A.card) :
    ∃ n ∈ S, ∃ n' ∈ S, n ≠ n' ∧
      (∃ j, low ≤ |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) j|) ∧
      (∀ j, |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) j| ≤ high) ∧
      |((n' : ℝ) - n) * period ref| ≤ length ∧
      ∃ z, own z = mainNearestClock period ref n' i - mainNearestClock period ref n i ∧
        ∀ k, |f k z| ≤ 2 * w k := by
  classical
  let q (n : ℤ) := mainNearestClock period ref n i
  let Q := S.image q
  have hU (x : ℤ) (hx : x ∈ Q) : mainTranslate A x ⊆ U₀ := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact hU₀ n hn
  obtain ⟨C, cover, hc, hcov, hrepr⟩ := main_four_witness own cell A Q U₀ hA hU hwit
  let label (n : ℤ) := cover (q n)
  have hq (n : ℤ) (hn : n ∈ S) : q n ∈ Q := Finset.mem_image_of_mem q hn
  have hlabel (n : ℤ) (hn : n ∈ S) : label n ∈ C := hcov (q n) (hq n hn)
  let P := ∏ j : {j : ι // j ≠ ref}, (period j / high + 2)
  let T := (U - L) / length + 2
  have hcR : (C.card : ℝ) * A.card ≤ U₀.card := by exact_mod_cast hc
  have hP0 : 0 ≤ P := by
    apply Finset.prod_nonneg
    intro j hj
    exact add_nonneg (div_nonneg (hp j).le hhigh.le) (by norm_num)
  have hT0 : 0 ≤ T := add_nonneg (div_nonneg (sub_nonneg.mpr hLU) hlen.le) (by norm_num)
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hsize' : (C.card : ℝ) * T * P * M < S.card := by
    apply (mul_lt_mul_iff_left₀ hA0).mp
    calc
      ((C.card : ℝ) * T * P * M) * A.card = ((C.card : ℝ) * A.card) * (T * P * M) := by ring
      _ ≤ (U₀.card : ℝ) * (T * P * M) :=
        mul_le_mul_of_nonneg_right hcR (mul_nonneg (mul_nonneg hT0 hP0) (Nat.cast_nonneg _))
      _ = (U₀.card : ℝ) * T * P * M := by ring
      _ < (S.card : ℝ) * A.card := hsize
  obtain ⟨n, hn, n', hn', hnn, hs, hwide, hnarrow, hshort⟩ :=
    main_genuine_wide_return period hp ref S C label hlabel L U length low high
      ht hLU hlen hhigh hlow M hbad hsize'
  obtain ⟨u, hu, v, hv, u', hu', v', hv', hdiff⟩ :=
    hrepr (q n') (hq n' hn') (q n) (hq n hn) hs.symm
  refine ⟨n, hn, n', hn', hnn, hwide, hnarrow, hshort, (u - v) - (u' - v'), hdiff, ?_⟩
  intro k
  exact main_four_witness_bound (f k) (hclose u hu v hv k) (hclose u' hu' v' hv' k)

end Erdos269Proof

end

/- Inlined local module MainFilterQuantileSelect. -/
section


/-! A projected quantile cell and the actual wide clock chosen from it. -/
namespace Erdos269Proof

open scoped Classical

theorem main_clock_from_projected_quantile
    {ι G κ : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Inhabited G] [Fintype κ]
    (period : ι → ℝ) (hp : ∀ j, 0 < period j) (ref i : ι)
    (slab : Finset G) (own : G →+ ℤ) (height : G → ℝ) (width : ℝ)
    (K : ℕ) (hK : 0 < K) (hq : K ≤ (mainProjected slab own height width).card)
    (f : κ → G →+ ℝ) (w l r : κ → ℝ)
    (hw : ∀ j, 0 < w j) (hends : ∀ j, l j ≤ r j)
    (hcap : ∀ z ∈ slab, height z ≤ width → ∀ j, l j ≤ f j z ∧ f j z ≤ r j)
    (B : ℝ) (hB : 0 < B) (hbin : (∏ j, ((r j - l j) / w j + 2)) ≤ B)
    (S U₀ : Finset ℤ)
    (hU₀ : ∀ n ∈ S, ∀ a ∈ mainProjected slab own height width,
      mainNearestClock period ref n i + a ∈ U₀)
    (L U length low high : ℝ) (ht : ∀ n ∈ S, L ≤ (n : ℝ) * period ref ∧
      (n : ℝ) * period ref ≤ U)
    (hLU : L ≤ U) (hlen : 0 < length) (hhigh : 0 < high) (hlow : 0 < low)
    (M : ℕ) (hbad : ∀ n ∈ S, (S.filter (fun n' =>
      ∀ j, |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) j| < low)).card ≤ M)
    (hsize : (U₀.card : ℝ) * ((U - L) / length + 2) *
        (∏ j : {j : ι // j ≠ ref}, (period j / high + 2)) * M * B < (S.card : ℝ) * K) :
    ∃ n ∈ S, ∃ n' ∈ S, n ≠ n' ∧
      (∃ j, low ≤ |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) j|) ∧
      (∀ j, |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) j| ≤ high) ∧
      |((n' : ℝ) - n) * period ref| ≤ length ∧
      ∃ z, own z = mainNearestClock period ref n' i - mainNearestClock period ref n i ∧
        ∀ k, |f k z| ≤ 2 * w k := by
  classical
  have hproj := Finset.card_pos.mp (hK.trans_le hq)
  obtain ⟨A, witness, hAcount, hwitness, hclose⟩ := main_quantile_witnesses_in_bins slab own height width
    (fun j => f j) w l r hw hends hcap hproj
  have hK_A : (K : ℝ) ≤ B * A.card := calc
    _ ≤ ((mainProjected slab own height width).card : ℝ) := Nat.cast_le.mpr hq
    _ ≤ (∏ j, ((r j - l j) / w j + 2)) * A.card := hAcount
    _ ≤ _ := mul_le_mul_of_nonneg_right hbin (Nat.cast_nonneg _)
  have hA : A.Nonempty := by
    by_contra ha
    have hc : (A.card : ℝ) = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp ha]
    rw [hc, mul_zero] at hK_A
    have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    linarith
  let cell := A.image witness
  have hcell (a : ℤ) (ha : a ∈ A) : ∃ z ∈ cell, own z = a :=
    ⟨witness a, Finset.mem_image_of_mem witness ha, (hwitness a ha).2.1⟩
  have hcellclose (u : G) (hu : u ∈ cell) (v : G) (hv : v ∈ cell) (k : κ) :
      |f k u - f k v| ≤ w k := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact (hclose a ha b hb k).le
  have hspread (n : ℤ) (hn : n ∈ S) : mainTranslate A (mainNearestClock period ref n i) ⊆ U₀ := by
    intro q hq'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨hmem, hown, hheight⟩ := hwitness a ha
    exact hU₀ n hn a (main_mem_projected.mpr ⟨witness a, hmem, hown, hheight⟩)
  have hsize' : (U₀.card : ℝ) * ((U - L) / length + 2) *
        (∏ j : {j : ι // j ≠ ref}, (period j / high + 2)) * M < (S.card : ℝ) * A.card := by
    apply (mul_lt_mul_iff_left₀ hB).mp
    refine hsize.trans_le ?_
    calc
      _ ≤ (S.card : ℝ) * (B * A.card) := mul_le_mul_of_nonneg_left hK_A (Nat.cast_nonneg _)
      _ = _ := by ring
  exact main_wide_clock_with_source period hp ref i S A U₀ hA cell own f w hcell hcellclose
    hspread L U length low high ht hLU hlen hhigh hlow M hbad hsize'

end Erdos269Proof

end

/- Inlined local module MainFilterPowers. -/
section



/-! The actual reference section and the power margins in its clock partition. -/
namespace Erdos269Proof

open Filter

theorem main_time_partition_power {Y ε L U : ℝ} (hY : 1 ≤ Y) (hε : 0 ≤ ε)
    (hinterval : U - L ≤ Y) :
    (U - L) / Y ^ (1 - ε) + 2 ≤ 3 * Y ^ ε := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hp : 0 < Y ^ (1 - ε) := Real.rpow_pos_of_pos hYpos _
  have hpow : 1 ≤ Y ^ ε := Real.one_le_rpow hY hε
  have heq : Y / Y ^ (1 - ε) = Y ^ ε := calc
    _ = Y ^ (1 : ℝ) / Y ^ (1 - ε) := by simp
    _ = Y ^ ((1 : ℝ) - (1 - ε)) := (Real.rpow_sub hYpos _ _).symm
    _ = _ := by ring_nf
  have h := div_le_div_of_nonneg_right hinterval hp.le
  rw [heq] at h
  linarith

theorem main_phase_partition_power {κ : Type*} [Fintype κ]
    (period : κ → ℝ) (hp : ∀ j, 0 ≤ period j) {Y u : ℝ} (hY : 1 ≤ Y) (hu : 0 ≤ u) :
    (∏ j, (period j / Y ^ (-u) + 2)) ≤
      (∏ j, (period j + 2)) * Y ^ (u * (Fintype.card κ : ℝ)) := by
  classical
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hpow : 1 ≤ Y ^ u := Real.one_le_rpow hY hu
  calc
    _ ≤ ∏ j, ((period j + 2) * Y ^ u) := by
      apply Finset.prod_le_prod₀
      · intro j hj
        exact add_nonneg (div_nonneg (hp j) (Real.rpow_nonneg hY0 _)) (by norm_num)
      · intro j hj
        rw [Real.rpow_neg hY0, div_inv_eq_mul, add_mul]
        linarith
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.rpow_mul_natCast hY0 u]

theorem main_eventual_power_margin {C D a b : ℝ} (hD : 0 < D) (h : a < b) :
    ∀ᶠ Y : ℝ in atTop, C * Y ^ a < D * Y ^ b := by
  have hlarge : ∀ᶠ Y : ℝ in atTop, C / D < Y ^ (b - a) :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop (C / D))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlarge] with Y hY hwidth
  have hval : C < Y ^ (b - a) * D := (div_lt_iff₀ hD).mp hwidth
  have hpow : 0 < Y ^ a := Real.rpow_pos_of_pos hY _
  calc
    _ < (Y ^ (b - a) * D) * Y ^ a := mul_lt_mul_of_pos_right hval hpow
    _ = D * (Y ^ (b - a) * Y ^ a) := by ring
    _ = D * Y ^ b := by rw [← Real.rpow_add hY, sub_add_cancel]

theorem main_eventual_quantile_budget {C D ε c c₀ ν a₀ d : ℝ} (hD : 0 < D)
    (r : ℕ) (hmargin : ε + c + (r : ℝ) * c₀ < d * a₀ - ν) :
    ∀ᶠ Y : ℝ in atTop,
      C * Y ^ (2 - d * a₀ + ε + c + (r : ℝ) * c₀) < D * Y ^ (2 - ν) :=
  main_eventual_power_margin hD (by linarith)

theorem main_eventually_small_clock_modes {τ ℓ h p C : ℝ}
    (hℓ : 0 < ℓ) (hh : h < τ * p) :
    ∀ᶠ X : ℝ in atTop,
      X ^ τ * X ^ (-τ - ℓ) + C * X ^ h * X ^ (-(τ * p)) < 1 := by
  have h₁ : ∀ᶠ X : ℝ in atTop, (1 : ℝ) * X ^ (-ℓ) < (1 / 2 : ℝ) * X ^ (0 : ℝ) :=
    main_eventual_power_margin (by norm_num) (by linarith)
  have h₂ : ∀ᶠ X : ℝ in atTop, C * X ^ (h - τ * p) < (1 / 2 : ℝ) * X ^ (0 : ℝ) :=
    main_eventual_power_margin (by norm_num) (by linarith)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h₁, h₂] with X hX h₁' h₂'
  have ha : X ^ τ * X ^ (-τ - ℓ) = X ^ (-ℓ) := by
    rw [← Real.rpow_add hX]
    ring_nf
  have hb : C * X ^ h * X ^ (-(τ * p)) = C * X ^ (h - τ * p) := by
    rw [mul_assoc, ← Real.rpow_add hX]
    ring_nf
  rw [ha, hb]
  simp only [one_mul, Real.rpow_zero, mul_one] at h₁' h₂'
  linarith

theorem main_eventual_model_error_absorbed {C τ p g ℓ : ℝ} (h : g + τ * p < ℓ) :
    ∀ᶠ X : ℝ in atTop, C * X ^ (g - ℓ) < X ^ (-(τ * p)) := by
  simpa only [one_mul] using
    (main_eventual_power_margin (C := C) (D := 1) (a := g - ℓ) (b := -(τ * p))
      zero_lt_one (by linarith))

noncomputable def mainReferenceSection (period Y : ℝ) : Finset ℤ :=
  Finset.Icc ⌈Y / (2 * period)⌉ ⌊Y / period⌋

theorem main_reference_section_mem {period Y : ℝ} (hperiod : 0 < period) (n : ℤ) :
    n ∈ mainReferenceSection period Y ↔ Y / 2 ≤ (n : ℝ) * period ∧ (n : ℝ) * period ≤ Y := by
  rw [mainReferenceSection, Finset.mem_Icc, Int.ceil_le, Int.le_floor,
    div_le_iff₀ (mul_pos two_pos hperiod), le_div_iff₀ hperiod]
  constructor <;> intro h
  · exact ⟨by linarith [h.1], h.2⟩
  · exact ⟨by linarith [h.1], h.2⟩

theorem main_reference_section_lower {period Y : ℝ} (hperiod : 0 < period) (hY : 4 * period ≤ Y) :
    Y / (4 * period) ≤ ((mainReferenceSection period Y).card : ℝ) := by
  let a := ⌈Y / (2 * period)⌉
  let b := ⌊Y / period⌋
  have ha := Int.ceil_lt_add_one (Y / (2 * period))
  have hb := Int.sub_one_lt_floor (Y / period)
  have h₁ : Y / period = 2 * (Y / (2 * period)) := by field_simp
  have h₂ : Y / (2 * period) = 2 * (Y / (4 * period)) := by field_simp <;> ring
  have hy : 1 ≤ Y / (4 * period) := (le_div_iff₀ (by positivity)).mpr (by simpa using hY)
  have hlen : a ≤ b + 1 := by
    have h : (a : ℝ) ≤ (b : ℝ) + 1 := by
      dsimp [a, b]
      linarith
    exact_mod_cast h
  have hcard := Int.card_Icc_of_le a b hlen
  change Y / (4 * period) ≤ ((Finset.Icc a b).card : ℝ)
  have hc : ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
    exact_mod_cast hcard
  rw [hc]
  dsimp [a, b]
  linarith

end Erdos269Proof



end

/- Inlined local module LatticeCoordinateImage. -/
section


/-! Integral and surjective quotient coordinates furnished by a full lattice basis. -/

namespace Erdos269Proof

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem orthogonalQuotientLattice_norm_gap (L : Submodule ℤ E) (U : Submodule ℝ E)
    {R : ℝ} (hgap : ∀ z : E, z ∈ L → Uᗮ.starProjection z ≠ 0 → R ≤ ‖Uᗮ.starProjection z‖) :
    ∀ x : Uᗮ, x ∈ orthogonalQuotientLattice L U → x ≠ 0 → R ≤ ‖x‖ := by
  intro x hx hx0
  obtain ⟨z, hz, heq⟩ := hx
  change Uᗮ.orthogonalProjectionOnto z = x at heq
  have hne : Uᗮ.starProjection z ≠ 0 := by
    intro hzero
    apply hx0
    rw [← heq]
    exact Subtype.ext hzero
  have h := hgap z hz hne
  change R ≤ ‖Uᗮ.orthogonalProjectionOnto z‖ at h
  rw [heq] at h
  exact h

theorem quotient_basis_coordinates_integral {ι : Type*} [Fintype ι]
    (L : Submodule ℤ E) (U : Submodule ℝ E) (basis : Module.Basis ι ℝ Uᗮ)
    (hspan : Submodule.span ℤ (Set.range basis) = orthogonalQuotientLattice L U)
    (z : E) (hz : z ∈ L) (i : ι) :
    ∃ a : ℤ, (a : ℝ) = basis.repr (Uᗮ.orthogonalProjectionOnto z) i := by
  have hmem : Uᗮ.orthogonalProjectionOnto z ∈ Submodule.span ℤ (Set.range basis) := by
    rw [hspan]
    exact ⟨z, hz, rfl⟩
  exact ((basis.mem_span_iff_repr_mem ℤ _).mp hmem) i

theorem quotient_basis_coordinates_integer_surjective {ι : Type*} [Fintype ι]
    (L : Submodule ℤ E) (U : Submodule ℝ E) (basis : Module.Basis ι ℝ Uᗮ)
    (hspan : Submodule.span ℤ (Set.range basis) = orthogonalQuotientLattice L U)
    (a : ι → ℤ) :
    ∃ z : E, z ∈ L ∧ ∀ i, basis.repr (Uᗮ.orthogonalProjectionOnto z) i = (a i : ℝ) := by
  let y := basis.equivFun.symm (fun i => (a i : ℝ))
  have hmem : y ∈ Submodule.span ℤ (Set.range basis) := by
    apply (basis.mem_span_iff_repr_mem ℤ y).mpr
    intro i
    refine ⟨a i, ?_⟩
    change (a i : ℝ) = basis.equivFun y i
    simp only [y, LinearEquiv.apply_symm_apply]
  rw [hspan] at hmem
  obtain ⟨z, hz, hzy⟩ := hmem
  change Uᗮ.orthogonalProjectionOnto z = y at hzy
  refine ⟨z, hz, ?_⟩
  intro i
  change basis.equivFun (Uᗮ.orthogonalProjectionOnto z) i = _
  rw [hzy]
  simp only [y, LinearEquiv.apply_symm_apply]

end Erdos269Proof

end

/- Inlined local module ThinQuotientCoordinates. -/
section



/-! Uniformly thin integral quotient coordinates after the short-vector choiceCase fails. -/

namespace Erdos269Proof

open Submodule Filter

def latticeCoordinateConstantSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), latticeCoordinateConstant k

theorem latticeCoordinateConstant_le_sum {k n : ℕ} (hkn : k ≤ n) :
    latticeCoordinateConstant k ≤ latticeCoordinateConstantSum n := by
  exact Finset.single_le_sum (fun i _ => (latticeCoordinateConstant_pos i).le)
    (Finset.mem_range.mpr (by omega))

theorem latticeCoordinateConstantSum_pos (n : ℕ) : 0 < latticeCoordinateConstantSum n :=
  (latticeCoordinateConstant_pos 0).trans_le (latticeCoordinateConstant_le_sum (Nat.zero_le n))

theorem eventually_uniform_thin_quotient_coordinates
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop, ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ i : Fin (Module.finrank ℝ E), ‖greedyLatticeBasis L i‖ ≤ Y ^ η) ∨
      ∃ U : Submodule ℝ E, Module.finrank ℝ U < Module.finrank ℝ E ∧
        ∃ basis : Module.Basis (Fin (Module.finrank ℝ Uᗮ)) ℝ Uᗮ,
          Submodule.span ℤ (Set.range basis) = orthogonalQuotientLattice L U ∧
          ∀ x : E, ∀ i, |basis.repr (Uᗮ.orthogonalProjectionOnto x) i| ≤
            (2 * latticeCoordinateConstantSum (Module.finrank ℝ E)) *
              Y ^ (-(η / 2)) * ‖x‖ := by
  filter_upwards [eventually_uniform_lattice_dichotomy (E := E) hη,
    eventually_gt_atTop (0 : ℝ)] with Y hY hpositive
  intro L _ _
  rcases hY L with hshort | ⟨n, hn, hseparation⟩
  · exact Or.inl hshort
  · right
    let U := greedyLatticeSpan L n
    let Q := orthogonalQuotientLattice L U
    let R := Y ^ (η / 2) / 2
    have hR : 0 < R := by dsimp [R]; positivity
    let : DiscreteTopology Q := orthogonalQuotientLattice_discrete L U hR hseparation
    let : IsZLattice ℝ Q := orthogonalQuotientLattice_full L U
    obtain ⟨basis, hspan, hbound⟩ := bounded_lattice_coordinates Uᗮ Q hR
      (orthogonalQuotientLattice_norm_gap L U hseparation)
    have hUdim : Module.finrank ℝ U = n := by
      change Module.finrank ℝ (Submodule.span ℝ
        (Set.range (fun i : Fin n => greedyLatticeVector L i))) = n
      simpa only [Fintype.card_fin] using
        finrank_span_eq_card (greedyLatticeVectors_independent L n hn.le)
    have hQdim : Module.finrank ℝ Uᗮ ≤ Module.finrank ℝ E := by
      have h := U.finrank_add_finrank_orthogonal
      omega
    have hconstant := latticeCoordinateConstant_le_sum hQdim
    have hcoefficient : latticeCoordinateConstant (Module.finrank ℝ Uᗮ) / R ≤
        (2 * latticeCoordinateConstantSum (Module.finrank ℝ E)) * Y ^ (-(η / 2)) := by
      have hpower : Y ^ (η / 2) ≠ 0 := (Real.rpow_pos_of_pos hpositive _).ne'
      have hidentity : latticeCoordinateConstantSum (Module.finrank ℝ E) / R =
          (2 * latticeCoordinateConstantSum (Module.finrank ℝ E)) * Y ^ (-(η / 2)) := by
        rw [Real.rpow_neg hpositive.le]
        dsimp [R]
        field_simp [hpower]
      rw [← hidentity]
      exact div_le_div_of_nonneg_right hconstant hR.le
    refine ⟨U, by omega, basis, hspan, ?_⟩
    intro x i
    calc
      _ ≤ (latticeCoordinateConstant (Module.finrank ℝ Uᗮ) / R) *
          ‖Uᗮ.orthogonalProjectionOnto x‖ := hbound _ i
      _ ≤ (latticeCoordinateConstant (Module.finrank ℝ Uᗮ) / R) * ‖x‖ :=
        mul_le_mul_of_nonneg_left (Uᗮ.norm_orthogonalProjectionOnto_apply_le x)
          (div_nonneg (latticeCoordinateConstant_pos _).le hR.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg x)

end Erdos269Proof

end

/- Inlined local module MainFilterSpectralScale. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The short basis supplied by the plateau's uniform spectral scale theorem. -/
namespace Erdos269Proof

open Filter Matrix

theorem main_mesh_frame_short_basis_on_scale {r m s : ℕ}
    (A : Matrix (Fin m) (Fin r) ℤ) (D : Matrix (Fin r) (Fin s) ℤ)
    (hD : Function.Injective D.mulVec) (hW : integerColumnSpace D = meshModeKernel A)
    (u : integerColumnSpace D) (v : EuclideanSpace ℝ (Fin r)) (ref : Fin r)
    {X B T P g H τ ℓ a C μ : ℝ}
    (frame : MainMeshFrame (integerColumnSpace D) (meshReferenceTime (integerColumnSpace D) u ref) u T P)
    (hX : 1 ≤ X) (hB : 0 ≤ B) (hDheight : ∀ i j, |(D i j : ℝ)| ≤ B) (hP : 0 < P)
    (hTscale : X ^ (τ * (1 - 4 * a)) ≤ T) (hPscale : X ^ (-(τ * C * a)) ≤ P)
    (hrX : (r : ℝ) ≤ X ^ μ) (htwoX : (2 : ℝ) ≤ X ^ μ)
    (hGram : meshGramDetBound r s B ≤ X ^ g) (hExtend : meshExtensionBound r s B ≤ X ^ g)
    (hK : ‖meshReferenceTime (integerColumnSpace D) u ref‖ + 1 +
      ‖meshReferenceTime (integerColumnSpace D) u ref‖ * ‖u‖ ≤ X ^ μ)
    (hclose : ∀ i, |v i - (u : EuclideanSpace ℝ (Fin r)) i| ≤ X ^ (g - τ - ℓ))
    (hspan : spectralSpan (fun i => v i) (X ^ H) (X ^ (-τ + ℓ)) =
      Submodule.span ℚ (Set.range (fun j => spectralIntCast (A.row j))))
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ) :
    frame.HasBasis (witnessIntegerLattice (integerColumnSpace D)) (X ^ (τ * (2 * a))) := by
  letI := frame.normed
  letI := frame.hilbert
  letI := frame.finite
  letI := frame.measurable
  letI := frame.borel
  exact normalized_short_basis_on_spectral_scale A D hD hW frame.equiv u v hX hB hDheight hP
    (by positivity) frame.equivNorm frame.directionNorm hTscale hPscale hrX htwoX hGram hExtend
    hK hclose hspan hheight htime herr

theorem main_eventually_mesh_factor_small (r : ℕ) {τ a c : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ s ≤ r,
      0 < latticeCoordinateConstant s / X ^ (τ * (2 * a)) ∧
      (s : ℝ) * (latticeCoordinateConstant s / X ^ (τ * (2 * a))) ≤ min 1 c := by
  let D : ℝ := (r : ℝ) * latticeCoordinateConstantSum r
  let e := τ * (2 * a)
  have hmin : 0 < min 1 c := lt_min zero_lt_one hc
  have hE : 0 < e := mul_pos hτ (mul_pos two_pos ha)
  have hlarge : ∀ᶠ X : ℝ in atTop, D / min 1 c ≤ X ^ e :=
    (tendsto_rpow_atTop hE).eventually (eventually_ge_atTop (D / min 1 c))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlarge] with X hX hdiv
  intro s hs
  have hpow : 0 < X ^ e := Real.rpow_pos_of_pos hX _
  refine ⟨div_pos (latticeCoordinateConstant_pos s) hpow, ?_⟩
  have hmono : (s : ℝ) * latticeCoordinateConstant s ≤ D :=
    mul_le_mul (by exact_mod_cast hs) (latticeCoordinateConstant_le_sum hs)
      (latticeCoordinateConstant_pos _).le (Nat.cast_nonneg _)
  rw [← mul_div_assoc, div_le_iff₀ hpow]
  exact hmono.trans (((div_le_iff₀ hmin).mp hdiv).trans_eq (mul_comm _ _))

theorem main_model_coord_bounds {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (v : Fin r → ℝ)
    {c V ε : ℝ} (hc : 0 < c) (hε : ε ≤ c)
    (hv : ∀ j, 2 * c ≤ v j ∧ v j ≤ V)
    (hnear : ∀ j, |v j - ((u : EuclideanSpace ℝ (Fin r)) j)| ≤ ε) :
    (∀ j, c ≤ ((u : EuclideanSpace ℝ (Fin r)) j) ∧
      ((u : EuclideanSpace ℝ (Fin r)) j) ≤ V + c) ∧
      (∀ j, c ≤ v j ∧ v j ≤ V + c) := by
  constructor
  · intro j
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hnear j)
    exact ⟨by linarith [(hv j).1], by linarith [(hv j).2]⟩
  · intro j
    exact ⟨by linarith [(hv j).1], by linarith [(hv j).2]⟩

end Erdos269Proof

end

/- Inlined local module SpectralPlateauEliminate. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Rank reduction by eliminating all except two coordinates of a short integer mode. -/

namespace Erdos269Proof

open Matrix Filter

private theorem spectral_int_combination {r k : ℕ} (a : Fin k → Fin r → ℤ)
    (b : Fin k → ℤ) :
    spectralIntCast (∑ i, b i • a i) = ∑ i, (b i : ℚ) • spectralIntCast (a i) := by
  ext j
  simp [spectralIntCast, Finset.sum_apply, zsmul_eq_mul]

theorem spectral_abs_sum_mul_bound {k : ℕ} (x y : Fin k → ℝ) {B H : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ H) :
    |∑ i, x i * y i| ≤ k * B * H := by
  calc
    |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, B * H := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hB
    _ = k * B * H := by simp; ring

private theorem spectral_integer_kernel_power (m n : ℕ) (hmn : m < n) :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ h : ℝ, 0 ≤ h → ∀ A : Matrix (Fin m) (Fin n) ℤ,
        (∀ i j, |(A i j : ℝ)| ≤ X ^ h) →
        ∃ b : Fin n → ℤ, b ≠ 0 ∧ A *ᵥ b = 0 ∧
          ∀ j, |(b j : ℝ)| ≤ X ^ (h * d + ε) := by
  let g : Fin (m + 1) → ℝ → ℝ := fun q B =>
    (integerKernelBasisBound n q (integerImageMatrixBound m n q B) : ℝ)
  have hg (q : Fin (m + 1)) : PolynomialUpperBound (g q) :=
    (integerKernelBasisBound_polynomial n q).comp (integerImageMatrixBound_polynomial m n q)
  obtain ⟨d, hd⟩ := (polynomialUpperBound_finite_sup g hg).eventually_uniform_power
  refine ⟨d, fun ε hε => ?_⟩
  filter_upwards [hd ε hε, eventually_ge_atTop (0 : ℝ)] with X hX hX0
  intro h hh A hA
  obtain ⟨q, hq, k, basis, _, hk, hbound⟩ :=
    arbitrary_integer_matrix_kernel_basis A (Real.rpow_nonneg hX0 _) hA
  have hk' : 0 < k := by omega
  let i : Fin k := ⟨0, hk'⟩
  refine ⟨basis i, ?_, (basis i).2, fun j => ?_⟩
  · intro hz
    exact basis.ne_zero i (Subtype.ext hz)
  · let q' : Fin (m + 1) := ⟨q, by omega⟩
    have hi : |(((basis i : Fin n → ℤ) j : ℤ) : ℝ)| ≤ g q' (X ^ h) := by
      dsimp [g, q']
      exact_mod_cast hbound i j
    exact hi.trans ((Finset.le_sup' (fun j => g j (X ^ h)) (Finset.mem_univ q')).trans (hX h hh))

/-- Eliminating the first r minus two coordinates preserves quantitative smallness of the mode. -/
theorem spectral_two_coordinate_reduction {r : ℕ} (hr : 3 ≤ r) (v : Fin r → ℝ) :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ h : ℝ, 0 ≤ h →
      ∀ E : ℝ, 0 ≤ E → (r - 1 ≤ Module.finrank ℚ (spectralSpan v (X ^ h) E)) →
      ∃ i j : Fin r, i ≠ j ∧ ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
        |(a : ℝ)| ≤ X ^ (h * (d + 1) + ε) ∧ |(b : ℝ)| ≤ X ^ (h * (d + 1) + ε) ∧
        |(a : ℝ) * v i + (b : ℝ) * v j| ≤ X ^ (h * d + ε) * E := by
  obtain ⟨d, hd⟩ := spectral_integer_kernel_power (r - 2) (r - 1) (by omega)
  refine ⟨d, fun ε hε => ?_⟩
  have hcount : ∀ᶠ X : ℝ in atTop, ((r - 1 : ℕ) : ℝ) ≤ X ^ (ε / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hd (ε / 2) (by positivity), eventually_gt_atTop (1 : ℝ), hcount] with X hX hX1 hn
  intro h hh E hE hdim
  obtain ⟨a, ha, haind, _⟩ := spectralSpan_integer_basis v (X ^ h) E
  let rows : Fin (r - 1) → Fin r → ℤ := a ∘ Fin.castLE hdim
  have hind : LinearIndependent ℚ (spectralIntCast ∘ rows) :=
    haind.comp (Fin.castLE hdim) (Fin.castLE_injective hdim)
  let restrict : Fin (r - 2) → Fin r := Fin.castLE (by omega)
  let A : Matrix (Fin (r - 2)) (Fin (r - 1)) ℤ := fun i j => rows j (restrict i)
  obtain ⟨b, hb, hAb, hbBound⟩ := hX h hh A (fun i j => (ha (Fin.castLE hdim j)).1 _)
  let w : Fin r → ℤ := ∑ j, b j • rows j
  have hw : w ≠ 0 := by
    intro hz
    have hzero : ∑ j, (b j : ℚ) • (spectralIntCast ∘ rows) j = 0 := by
      simp only [Function.comp_apply]
      rw [← spectral_int_combination rows b]
      change spectralIntCast w = 0
      rw [hz]
      ext k
      simp [spectralIntCast]
    apply hb
    ext j
    exact_mod_cast Fintype.linearIndependent_iff.mp hind _ hzero j
  have hwRestrict (i : Fin (r - 2)) : w (restrict i) = 0 := by
    have hz := congrFun hAb i
    simpa [w, A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hz
  let i : Fin r := ⟨r - 2, by omega⟩
  let j : Fin r := ⟨r - 1, by omega⟩
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
  have hwi (s : Fin r) (hsi : s ≠ i) (hsj : s ≠ j) : w s = 0 := by
    have hlt : s.val < r - 2 := by
      have hsi : s.val ≠ i.val := fun h => hsi (Fin.ext h)
      have hsj : s.val ≠ j.val := fun h => hsj (Fin.ext h)
      dsimp [i, j] at hsi hsj
      have := s.isLt
      omega
    exact hwRestrict ⟨s.val, hlt⟩
  have hpair : w i ≠ 0 ∨ w j ≠ 0 := by
    by_contra! hz
    apply hw
    ext s
    by_cases hsi : s = i
    · simpa [hsi] using hz.1
    by_cases hsj : s = j
    · simpa [hsj] using hz.2
    exact hwi s hsi hsj
  have hXY : 0 < X := by linarith
  have hmult : ((r - 1 : ℕ) : ℝ) * X ^ (h * d + ε / 2) ≤ X ^ (h * d + ε) := by
    calc
      _ ≤ X ^ (ε / 2) * X ^ (h * d + ε / 2) :=
        mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hXY.le _)
      _ = _ := by rw [← Real.rpow_add hXY]; congr 1; ring
  have hwBound (s : Fin r) : |(w s : ℝ)| ≤ X ^ (h * (d + 1) + ε) := by
    calc
      |(w s : ℝ)| ≤ ((r - 1 : ℕ) : ℝ) * X ^ (h * d + ε / 2) * X ^ h := by
        simpa [w, Finset.sum_apply, zsmul_eq_mul] using
          spectral_abs_sum_mul_bound (fun k => (b k : ℝ)) (fun k => (rows k s : ℝ))
            (Real.rpow_nonneg hXY.le _) hbBound (fun k => (ha (Fin.castLE hdim k)).1 s)
      _ ≤ X ^ (h * d + ε) * X ^ h := mul_le_mul_of_nonneg_right hmult (Real.rpow_nonneg hXY.le _)
      _ = _ := by rw [← Real.rpow_add hXY]; congr 1; ring
  have heval : spectralEval v (spectralIntCast w) = (w i : ℝ) * v i + (w j : ℝ) * v j := by
    classical
    rw [spectralEval_intCast]
    rw [← Finset.sum_pair (f := fun s : Fin r => (w s : ℝ) * v s) hij]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp [hwi s hs.1 hs.2]
  refine ⟨i, j, hij, w i, w j, hpair, hwBound i, hwBound j, ?_⟩
  rw [← heval]
  calc
    |spectralEval v (spectralIntCast w)| ≤
        ((r - 1 : ℕ) : ℝ) * X ^ (h * d + ε / 2) * E := by
      rw [show spectralIntCast w = ∑ k, (b k : ℚ) • spectralIntCast (rows k)
          from spectral_int_combination rows b, map_sum]
      simp only [map_smul, Rat.smul_def]
      exact spectral_abs_sum_mul_bound _ _ (Real.rpow_nonneg hXY.le _) hbBound
        (fun k => (ha (Fin.castLE hdim k)).2)
    _ ≤ X ^ (h * d + ε) * E := mul_le_mul_of_nonneg_right hmult hE

/-- A common height bound works for the individual dyadic spans and their adjacent unions. -/
theorem spectral_eventual_rank_bound {r : ℕ} (hr : 3 ≤ r) (v : Fin r → ℝ)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) (hsep : TwoCoordinateSeparation v c κ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ * (2 * r) < 1 / 4 ∧
      ∀ᶠ X : ℝ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
        Module.finrank ℚ (spectralSpan v (X ^ h) (X ^ (-(1 / 4 : ℝ)))) ≤ r - 2 := by
  obtain ⟨d, hd⟩ := spectral_two_coordinate_reduction hr v
  let δ : ℝ := 1 / (64 * (κ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδκ : δ * (κ + 1) = 1 / 64 := by
    dsimp [δ]
    field_simp
  have hδsmall : δ ≤ 1 / 64 := by nlinarith
  let h₀ : ℝ := δ / (d + 2 * r + 2)
  have h₀pos : 0 < h₀ := by dsimp [h₀]; positivity
  have h₀δ : h₀ * ((d : ℝ) + 2 * r + 2) = δ := by
    dsimp [h₀]
    field_simp
  have h₀1 : h₀ * ((d : ℝ) + 1) ≤ δ := by nlinarith
  have h₀2 : h₀ * (2 * r) < 1 / 4 := by nlinarith
  have hconstant : ∀ᶠ X : ℝ in atTop, (3 : ℝ) ^ κ / c ≤ X ^ δ :=
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop _)
  refine ⟨h₀, h₀pos, h₀2, ?_⟩
  filter_upwards [hd δ hδ, eventually_gt_atTop (1 : ℝ), hconstant] with X hX hX1 hconst
  intro h hh hh₀
  by_contra! hbad
  have hXpos : 0 < X := by linarith
  obtain ⟨i, j, hij, a, b, hab, ha, hb, heval⟩ :=
    hX h hh (X ^ (-(1 / 4 : ℝ))) (Real.rpow_nonneg hXpos.le _) (by omega)
  have hH : h * ((d : ℝ) + 1) + δ ≤ 2 * δ := by
    have := mul_le_mul_of_nonneg_right hh₀ (show (0 : ℝ) ≤ d + 1 by positivity)
    linarith
  have hExp : h * d + δ ≤ 2 * δ := by nlinarith
  have hA := ha.trans (Real.rpow_le_rpow_of_exponent_le hX1.le hH)
  have hB := hb.trans (Real.rpow_le_rpow_of_exponent_le hX1.le hH)
  have hone : 1 ≤ X ^ (2 * δ) := Real.one_le_rpow hX1.le (by positivity)
  have hheight : 1 + |(a : ℝ)| + |(b : ℝ)| ≤ 3 * X ^ (2 * δ) := by linarith
  have hbpos : 0 < 1 + |(a : ℝ)| + |(b : ℝ)| := by positivity
  have hconst' : (X ^ δ)⁻¹ ≤ c / (3 : ℝ) ^ κ := by
    calc
      _ ≤ ((3 : ℝ) ^ κ / c)⁻¹ :=
        inv_anti₀ (div_pos (by positivity) hc) hconst
      _ = _ := inv_div _ _
  have hlower : X ^ (-(2 * δ * κ + δ)) ≤ |(a : ℝ) * v i + (b : ℝ) * v j| := by
    calc
      _ = (X ^ δ)⁻¹ * X ^ (2 * δ * (-κ)) := by
        rw [← Real.rpow_neg hXpos.le, ← Real.rpow_add hXpos]
        congr 1
        ring
      _ ≤ (c / (3 : ℝ) ^ κ) * X ^ (2 * δ * (-κ)) :=
        mul_le_mul_of_nonneg_right hconst' (Real.rpow_nonneg hXpos.le _)
      _ = c * (3 * X ^ (2 * δ)) ^ (-κ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hXpos.le _),
          ← Real.rpow_mul hXpos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      _ ≤ c * (1 + |(a : ℝ)| + |(b : ℝ)|) ^ (-κ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hbpos hheight (by linarith)) hc.le
      _ ≤ _ := hsep i j hij a b hab
  have hupper : |(a : ℝ) * v i + (b : ℝ) * v j| ≤ X ^ (2 * δ - 1 / 4) := by
    calc
      _ ≤ _ := heval
      _ ≤ X ^ (2 * δ) * X ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX1.le hExp)
          (Real.rpow_nonneg hXpos.le _)
      _ = _ := by rw [← Real.rpow_add hXpos]; congr 1
  have hstrict : 2 * δ - 1 / 4 < -(2 * δ * κ + δ) := by nlinarith
  exact (Real.rpow_lt_rpow_of_exponent_lt hX1 hstrict).not_ge (hlower.trans hupper)

end Erdos269Proof




end

/- Inlined local module SpectralScaleStabilize. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Stabilization on neighboring dyadic scales and arbitrarily late low-rank scales. -/

namespace Erdos269Proof

open Matrix Filter Topology

theorem spectralSpan_eval_bound {r : ℕ} (v : Fin r → ℝ) {R E : ℝ} (hR : 0 ≤ R)
    (hE : 0 ≤ E) {x : Fin r → ℚ} (hx : x ∈ spectralSpan v R E)
    (hbound : ∀ i, |(x i : ℝ)| ≤ R) :
    |spectralEval v x| ≤
      r * (Nat.factorial r : ℝ) * (1 + r * R ^ 2) ^ r * E := by
  let k := Module.finrank ℚ (spectralSpan v R E)
  have hk : k ≤ r := by
    simpa [k] using (Submodule.finrank_le (spectralSpan v R E))
  obtain ⟨a, ha, hind, hspan⟩ := spectralSpan_integer_basis v R E
  have hx' : x ∈ Submodule.span ℚ (Set.range (spectralIntCast ∘ a)) := hspan.symm ▸ hx
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx'
  let A : Matrix (Fin r) (Fin k) ℤ := fun i j => a j i
  let B := A.map (Int.castRingHom ℝ)
  let x' : Fin r → ℝ := fun j => x j
  let b' : Fin k → ℝ := fun j => b j
  have hsolve : B *ᵥ b' = x' := by
    ext i
    have hi := congrFun hb i
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, spectralIntCast, smul_eq_mul] at hi
    have hre := congrArg (fun z : ℚ => (z : ℝ)) hi
    push_cast at hre
    change (∑ j, (A i j : ℝ) * (b j : ℝ)) = (x i : ℝ)
    simpa [A, mul_comm] using hre
  have hAinjective : Function.Injective A.mulVec := by
    apply (injective_iff_map_eq_zero A.mulVecLin).mpr
    intro z hz
    have hcomb : ∑ j, (z j : ℚ) • (spectralIntCast ∘ a) j = 0 := by
      ext i
      have hi := congrFun hz i
      change (∑ j, A i j * z j) = 0 at hi
      have hq := congrArg (fun w : ℤ => (w : ℚ)) hi
      push_cast at hq
      simpa [Finset.sum_apply, A, spectralIntCast, mul_comm] using hq
    ext j
    exact_mod_cast Fintype.linearIndependent_iff.mp hind _ hcomb j
  let G := Aᵀ * A
  have hdet := integer_matrix_det_abs_lower G (integer_injection_gram_det_ne_zero A hAinjective)
  have hsolveGram : (G.map (Int.castRingHom ℝ)) *ᵥ b' = Bᵀ *ᵥ x' := by
    change (Aᵀ * A).map (Int.castRingHom ℝ) *ᵥ b' = _
    rw [Matrix.map_mul]
    change (Bᵀ * B) *ᵥ b' = _
    rw [← Matrix.mulVec_mulVec, hsolve]
  have hG (i j : Fin k) : |(G i j : ℝ)| ≤ 1 + r * R ^ 2 := by
    have h := integer_gram_entry_bound Aᵀ (fun i j => (ha i).1 j) i j
    simp only [Matrix.transpose_transpose, Fintype.card_fin] at h
    exact h.trans (by linarith)
  have hbentry (i : Fin k) : |(Bᵀ *ᵥ x') i| ≤ 1 + r * R ^ 2 := by
    change |∑ j, ((A j i : ℤ) : ℝ) * (x j : ℝ)| ≤ _
    have hh := spectral_abs_sum_mul_bound (fun j => (A j i : ℝ)) (fun j => (x j : ℝ)) hR
      (ha i).1 hbound
    nlinarith
  have hbase : 1 ≤ 1 + (r : ℝ) * R ^ 2 := le_add_of_nonneg_right (by positivity)
  have hbBound (i : Fin k) : |(b i : ℝ)| ≤ (Nat.factorial r : ℝ) * (1 + r * R ^ 2) ^ r := by
    have h := source_cramer_coordinate_bound (G.map (Int.castRingHom ℝ)) _ b' hsolveGram
      (by norm_num : (0 : ℝ) < 1) hdet hG hbentry i
    simp only [Fintype.card_fin, div_one] at h
    exact h.trans (mul_le_mul
      (by exact_mod_cast Nat.factorial_le hk) (pow_le_pow_right₀ hbase hk)
      (by positivity) (by positivity))
  rw [← hb, map_sum]
  simp only [map_smul, Rat.smul_def]
  let C : ℝ := (Nat.factorial r : ℝ) * (1 + r * R ^ 2) ^ r
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hkreal : (k : ℝ) ≤ r := by exact_mod_cast hk
  calc
    _ ≤ (k : ℝ) * C * E := spectral_abs_sum_mul_bound (fun i => (b i : ℝ))
      (fun i => spectralEval v (spectralIntCast (a i))) hC hbBound (fun i => (ha i).2)
    _ ≤ (r : ℝ) * C * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkreal hC) hE
    _ = _ := by dsimp [C]; ring

noncomputable def spectralDyadic (n : ℕ) : ℝ := 2 ^ n

theorem spectralDyadic_tendsto : Tendsto spectralDyadic atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private theorem spectralDyadic_succ (n : ℕ) : spectralDyadic (n + 1) = 2 * spectralDyadic n := by
  simp [spectralDyadic, pow_succ, mul_comm]

private theorem spectralDyadic_one_le (n : ℕ) : 1 ≤ spectralDyadic n :=
  one_le_pow₀ (by norm_num)

theorem spectral_frequently_low_rank {r : ℕ} (hr : 3 ≤ r) (v : Fin r → ℝ)
    (hnull : Module.finrank ℚ (LinearMap.ker (spectralEval v)) ≤ r - 3)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) (hsep : TwoCoordinateSeparation v c κ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ᶠ n : ℕ in atTop, Module.finrank ℚ
        (spectralSpan v (spectralDyadic n ^ h) (spectralDyadic n ^ (-(1 / 4 : ℝ)))) ≤ r - 3 := by
  obtain ⟨h₁, hh₁pos, hh₁bound, hmax⟩ := spectral_eventual_rank_bound hr v hc hκ hsep
  refine ⟨h₁ / 2, by positivity, ?_⟩
  intro h hh hle
  let K : ℕ → Submodule ℚ (Fin r → ℚ) := fun n =>
    spectralSpan v (spectralDyadic n ^ h) (spectralDyadic n ^ (-(1 / 4 : ℝ)))
  by_contra hbad
  have hbad' : ∀ᶠ n : ℕ in atTop, r - 3 < Module.finrank ℚ (K n) :=
    (not_frequently.mp hbad).mono (fun _ hn => lt_of_not_ge hn)
  have hdouble : 2 * h ≤ h₁ := by linarith
  have habove : ∀ᶠ n : ℕ in atTop, Module.finrank ℚ (K n) ≤ r - 2 ∧
      Module.finrank ℚ (spectralSpan v (spectralDyadic n ^ (2 * h))
        (spectralDyadic n ^ (-(1 / 4 : ℝ)))) ≤ r - 2 := by
    filter_upwards [spectralDyadic_tendsto.eventually hmax] with n hn
    exact ⟨hn h hh.le (by linarith), hn (2 * h) (by positivity) hdouble⟩
  have heqRank : ∀ᶠ n : ℕ in atTop, Module.finrank ℚ (K n) = r - 2 := by
    filter_upwards [habove, hbad'] with n hn hl
    change r - 3 < Module.finrank ℚ (K n) at hl
    omega
  obtain ⟨N, hN⟩ := eventually_atTop.mp (habove.and heqRank)
  let n₀ := max N 1
  have hadj (n : ℕ) (hn : n₀ ≤ n) : K n = K (n + 1) := by
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have h2 : (2 : ℝ) ≤ spectralDyadic n := by
      have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
      simpa [spectralDyadic] using
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hn1)
    let J := spectralSpan v (spectralDyadic n ^ (2 * h)) (spectralDyadic n ^ (-(1 / 4 : ℝ)))
    have hj : Module.finrank ℚ J ≤ r - 2 := (hN n hnN).1.2
    have hsub : K n ≤ J := spectralSpan_mono v
      (Real.rpow_le_rpow_of_exponent_le (spectralDyadic_one_le n) (by linarith)) le_rfl
    have hsbase : spectralDyadic n ≤ spectralDyadic (n + 1) := by
      rw [spectralDyadic_succ]
      linarith
    have hsupper : spectralDyadic (n + 1) ≤ spectralDyadic n ^ (2 : ℝ) := by
      rw [spectralDyadic_succ, Real.rpow_two]
      nlinarith
    have hKnext : K (n + 1) ≤ J := spectralSpan_mono v
      (by
        calc
          spectralDyadic (n + 1) ^ h ≤ (spectralDyadic n ^ (2 : ℝ)) ^ h :=
            Real.rpow_le_rpow (by linarith) hsupper hh.le
          _ = spectralDyadic n ^ (2 * h) := by
            rw [Real.rpow_mul (by linarith : 0 ≤ spectralDyadic n)])
      (Real.rpow_le_rpow_of_nonpos (by linarith) hsbase (by norm_num))
    exact (Submodule.eq_of_le_of_finrank_le hsub (by rw [(hN n hnN).2]; exact hj)).trans
      (Submodule.eq_of_le_of_finrank_le hKnext
        (by rw [(hN (n + 1) (by omega)).2]; exact hj)).symm
  have hsame (n : ℕ) (hn : n₀ ≤ n) : K n₀ = K n := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (hadj n hn)
  have hinKer : K n₀ ≤ LinearMap.ker (spectralEval v) := by
    intro x hx
    have hRx : ∀ᶠ X : ℝ in atTop, ∀ j, |(x j : ℝ)| ≤ X ^ h :=
      Filter.eventually_all.mpr (fun j => (tendsto_rpow_atTop hh).eventually (eventually_ge_atTop _))
    have hε : h * (2 * r) < 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_right (show h ≤ h₁ by linarith)
        (show (0 : ℝ) ≤ 2 * r by positivity)
      linarith
    let C : ℝ := r * (Nat.factorial r : ℝ) * (1 + r) ^ r
    have hlim : Tendsto (fun X : ℝ => C * X ^ (h * (2 * r) - 1 / 4)) atTop (𝓝 0) := by
      have hneg := tendsto_rpow_neg_atTop (sub_pos.mpr hε)
      rw [show h * (2 * r) - 1 / 4 = -(1 / 4 - h * (2 * r)) by ring]
      simpa using hneg.const_mul C
    have hbnd : ∀ᶠ n : ℕ in atTop,
        |spectralEval v x| ≤ C * spectralDyadic n ^ (h * (2 * r) - 1 / 4) := by
      filter_upwards [spectralDyadic_tendsto.eventually hRx, eventually_ge_atTop n₀] with n hxn hn
      let X := spectralDyadic n
      have hX : 1 ≤ X := spectralDyadic_one_le n
      have hX0 : 0 < X := by linarith
      have hXR : 1 ≤ X ^ h := Real.one_le_rpow hX hh.le
      have hsmall : 1 + r * (X ^ h) ^ 2 ≤ (1 + r) * (X ^ h) ^ 2 := by nlinarith
      have hpowers : ((X ^ h) ^ 2) ^ r = X ^ (h * (2 * r)) := by
        rw [← pow_mul, ← Real.rpow_mul_natCast hX0.le]
        congr 1
        push_cast
        ring
      have hxmem : x ∈ K n := hsame n hn ▸ hx
      calc
        _ ≤ r * (Nat.factorial r : ℝ) * (1 + r * (X ^ h) ^ 2) ^ r * X ^ (-(1 / 4 : ℝ)) :=
          spectralSpan_eval_bound v (Real.rpow_nonneg hX0.le _) (Real.rpow_nonneg hX0.le _)
            hxmem hxn
        _ ≤ r * (Nat.factorial r : ℝ) * ((1 + r) * (X ^ h) ^ 2) ^ r * X ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hsmall _) (by positivity)) (by positivity)
        _ = C * X ^ (h * (2 * r) - 1 / 4) := by
          rw [mul_pow, hpowers, sub_eq_add_neg, Real.rpow_add hX0]
          dsimp [C]
          ring
    have hzero := le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.comp spectralDyadic_tendsto) hbnd
    exact LinearMap.mem_ker.mpr (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  have hKle := Submodule.finrank_mono hinKer
  have hdim := (hN n₀ (le_max_left _ _)).2
  omega

end Erdos269Proof




end

/- Inlined local module SpectralScale. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A fixed interval and adjacent ladder heights along arbitrarily large dyadic scales. -/

namespace Erdos269Proof

open Filter

private theorem spectral_eq_step_of_antitone {f : ℕ → ℕ} (hf : Antitone f)
    {N : ℕ} (hN : f 0 < N) : ∃ j : Fin N, f (j + 1) = f j := by
  by_contra! h
  have hstep (j : ℕ) (hj : j < N) : f (j + 1) < f j :=
    lt_of_le_of_ne (hf (by omega)) (h ⟨j, hj⟩)
  have hsum (j : ℕ) (hj : j ≤ N) : f j + j ≤ f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hstep j (by omega)
      have hi := ih (by omega)
      omega
  have := hsum N le_rfl
  omega

private theorem spectral_eq_step_of_monotone {f : ℕ → ℕ} (hf : Monotone f)
    {N : ℕ} (hN : f N < N) : ∃ j : Fin N, f (j + 1) = f j := by
  by_contra! h
  have hstep (j : ℕ) (hj : j < N) : f j < f (j + 1) :=
    lt_of_le_of_ne (hf (by omega)) (Ne.symm (h ⟨j, hj⟩))
  have hsum (j : ℕ) (hj : j ≤ N) : j ≤ f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hs := hstep j (by omega)
      have hi := ih (by omega)
      omega
  have := hsum N le_rfl
  omega

private noncomputable def spectralGrid (r j : ℕ) : ℝ := 1 / 4 + j / (2 * ((r * r + 1 : ℕ) : ℝ))

noncomputable def spectralGridHalfWidth (r : ℕ) : ℝ :=
  1 / (4 * ((r * r + 1 : ℕ) : ℝ))

theorem spectralGridHalfWidth_pos (r : ℕ) : 0 < spectralGridHalfWidth r := by
  unfold spectralGridHalfWidth
  positivity

private theorem spectralGrid_mono (r : ℕ) : Monotone (spectralGrid r) := by
  intro j k hjk
  have hcast : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hcast (by positivity : 0 ≤
    (2 : ℝ) * ((r * r + 1 : ℕ) : ℝ)))

private theorem spectralGrid_mem (r : ℕ) (j : Fin (r * r + 1)) :
    1 / 4 ≤ spectralGrid r j ∧ spectralGrid r (j + 1) ≤ 3 / 4 ∧
      spectralGrid r j < spectralGrid r (j + 1) := by
  let N : ℝ := (r * r + 1 : ℕ)
  have hN : 0 < 2 * N := by dsimp [N]; positivity
  have hcast : ((j : ℕ) : ℝ) + 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show j.val + 1 ≤ r * r + 1 by omega)
  have h₀ : (0 : ℝ) ≤ j.val / (2 * N) := by positivity
  have h₁ : ((j : ℕ) + 1 : ℝ) / (2 * N) ≤ 1 / 2 := by
    apply (div_le_iff₀ hN).mpr
    linarith
  have hlt : ((j : ℕ) : ℝ) / (2 * N) < ((j : ℕ) + 1 : ℝ) / (2 * N) :=
    (div_lt_div_iff_of_pos_right hN).mpr (by linarith)
  have hnext : spectralGrid r (j + 1) = 1 / 4 + ((j : ℕ) + 1 : ℝ) / (2 * N) := by
    simp only [spectralGrid, N, Nat.cast_add, Nat.cast_one]
  have hthis : spectralGrid r j = 1 / 4 + j.val / (2 * N) := rfl
  rw [hnext, hthis]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- At any low-rank scale, a whole grid interval and two adjacent ladder heights share a span. -/
theorem spectral_select_grid {r : ℕ} (hr : 3 ≤ r) (v : Fin r → ℝ) (height : ℕ → ℝ)
    (hheight : Monotone height) {X : ℝ} (hX : 1 ≤ X)
    (hrank : Module.finrank ℚ
      (spectralSpan v (X ^ height (r - 1)) (X ^ (-(1 / 4 : ℝ)))) ≤ r - 3) :
    ∃ (i : Fin (r - 1)) (j : Fin (r * r + 1)),
      spectralSpan v (X ^ height i) (X ^ (-spectralGrid r (j + 1))) =
        spectralSpan v (X ^ height (i + 1)) (X ^ (-spectralGrid r j)) ∧
      Module.finrank ℚ
        (spectralSpan v (X ^ height i) (X ^ (-spectralGrid r (j + 1)))) ≤ r - 3 := by
  let K : ℕ → ℕ → Submodule ℚ (Fin r → ℚ) :=
    fun i j => spectralSpan v (X ^ height i) (X ^ (-spectralGrid r j))
  have hstepHeight (j : ℕ) : Monotone (fun i => K i j) := by
    intro i k hik
    exact spectralSpan_mono v (Real.rpow_le_rpow_of_exponent_le hX (hheight hik)) le_rfl
  have hstepGrid (i : ℕ) : Antitone (K i) := by
    intro j k hjk
    exact spectralSpan_mono v le_rfl
      (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg (spectralGrid_mono r hjk)))
  have hsmall (i j : ℕ) (hi : i < r) : Module.finrank ℚ (K i j) ≤ r - 3 := by
    apply le_trans (Submodule.finrank_mono ?_) hrank
    apply spectralSpan_mono v (Real.rpow_le_rpow_of_exponent_le hX (hheight (by omega)))
    apply Real.rpow_le_rpow_of_exponent_le hX
    simp [spectralGrid]
    positivity
  let F : ℕ → ℕ := fun j => ∑ i : Fin r, Module.finrank ℚ (K i j)
  have hF : Antitone F := fun j k hjk =>
    Finset.sum_le_sum (fun i _ => Submodule.finrank_mono (hstepGrid i hjk))
  have hFbound : F 0 < r * r + 1 := by
    have h := calc
      F 0 ≤ ∑ _i : Fin r, r := Finset.sum_le_sum (fun i _ => (hsmall i 0 i.isLt).trans (by omega))
      _ = r * r := by simp
    omega
  obtain ⟨j, hj⟩ := spectral_eq_step_of_antitone hF hFbound
  have hconstant (i : ℕ) (hi : i < r) : K i (j + 1) = K i j := by
    apply Submodule.eq_of_le_of_finrank_le (hstepGrid i (by omega))
    by_contra! hlt
    let i' : Fin r := ⟨i, hi⟩
    have hs : F (j + 1) < F j := Finset.sum_lt_sum
      (fun k _ => Submodule.finrank_mono (hstepGrid k (by omega)))
      ⟨i', Finset.mem_univ _, hlt⟩
    omega
  let G : ℕ → ℕ := fun i => Module.finrank ℚ (K i j)
  have hG : Monotone G := fun i k hik => Submodule.finrank_mono (hstepHeight j hik)
  have hGbound : G (r - 1) < r - 1 := (hsmall (r - 1) j (by omega)).trans_lt (by omega)
  obtain ⟨i, hi⟩ := spectral_eq_step_of_monotone hG hGbound
  refine ⟨i, j, ?_, hsmall i (j + 1) (by omega)⟩
  exact (hconstant i (by omega)).trans
    (Submodule.eq_of_le_of_finrank_le (hstepHeight j (by omega)) hi.le)

/-- The grid interval and the adjacent pair can be fixed as the dyadic scale diverges. -/
theorem spectral_frequently_plateau {r : ℕ} (hr : 3 ≤ r) (v : Fin r → ℝ)
    (hnull : Module.finrank ℚ (LinearMap.ker (spectralEval v)) ≤ r - 3)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) (hsep : TwoCoordinateSeparation v c κ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ height : ℕ → ℝ,
      StrictMono height → 0 < height 0 → height (r - 1) ≤ h₀ →
      ∃ (i : Fin (r - 1)) (τ ℓ : ℝ),
        ℓ = spectralGridHalfWidth r ∧ 1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
        ∃ᶠ n : ℕ in atTop,
          let X := spectralDyadic n
          let K := spectralSpan v (X ^ height i) (X ^ (-(τ + ℓ)))
          K = spectralSpan v (X ^ height (i + 1)) (X ^ (-(τ - ℓ))) ∧
            Module.finrank ℚ K ≤ r - 3 := by
  obtain ⟨h₀, h₀pos, h₀freq⟩ := spectral_frequently_low_rank hr v hnull hc hκ hsep
  refine ⟨h₀, h₀pos, fun height hmono hpos hmax => ?_⟩
  have hfreq := h₀freq (height (r - 1)) (hpos.trans_le (hmono.monotone (Nat.zero_le _))) hmax
  have hex := hfreq.mono fun n hn =>
    spectral_select_grid hr v height hmono.monotone (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hn
  obtain ⟨i, hex'⟩ := Filter.frequently_exists.mp hex
  obtain ⟨j, hj⟩ := Filter.frequently_exists.mp hex'
  let A := spectralGrid r j
  let B := spectralGrid r (j + 1)
  let τ := (A + B) / 2
  let ℓ := (B - A) / 2
  obtain ⟨hA, hB, _⟩ := spectralGrid_mem r j
  have hminus : τ - ℓ = A := by dsimp [τ, ℓ]; ring
  have hplus : τ + ℓ = B := by dsimp [τ, ℓ]; ring
  have hℓ : ℓ = spectralGridHalfWidth r := by
    have hden : (((r * r + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    dsimp [ℓ, B, A, spectralGrid, spectralGridHalfWidth]
    push_cast
    field_simp
    ring
  refine ⟨i, τ, ℓ, hℓ, ?_, ?_, ?_⟩
  · rwa [hminus]
  · rwa [hplus]
  · apply hj.mono
    intro n hn
    have hlo : spectralSpan v (spectralDyadic n ^ height i) (spectralDyadic n ^ (-(τ + ℓ))) =
        spectralSpan v (spectralDyadic n ^ height i) (spectralDyadic n ^ (-B)) := by rw [hplus]
    have hhi : spectralSpan v (spectralDyadic n ^ height (i + 1))
        (spectralDyadic n ^ (-(τ - ℓ))) =
        spectralSpan v (spectralDyadic n ^ height (i + 1)) (spectralDyadic n ^ (-A)) := by rw [hminus]
    exact ⟨hlo.trans (hn.1.trans hhi.symm), hlo.symm ▸ hn.2⟩

/-- Equality at the opposite corners implies equality throughout the closed rectangle. -/
theorem spectral_plateau_between {r : ℕ} (v : Fin r → ℝ) {X lowerHeight h upperHeight A e B : ℝ}
    (hX : 1 ≤ X) (hlo : lowerHeight ≤ h) (hhi : h ≤ upperHeight) (hA : A ≤ e) (hB : e ≤ B)
    (heq : spectralSpan v (X ^ lowerHeight) (X ^ (-B)) =
      spectralSpan v (X ^ upperHeight) (X ^ (-A))) :
    spectralSpan v (X ^ h) (X ^ (-e)) = spectralSpan v (X ^ lowerHeight) (X ^ (-B)) := by
  apply le_antisymm
  · rw [heq]
    exact spectralSpan_mono v (Real.rpow_le_rpow_of_exponent_le hX hhi)
      (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg hA))
  · exact spectralSpan_mono v (Real.rpow_le_rpow_of_exponent_le hX hlo)
      (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg hB))

end Erdos269Proof




end

/- Inlined local module PrivateSix. -/
section



/- Public source module StrongSix.Defs -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Basic definitions: logarithms of algebraic numbers and the space `L̃`

* `StrongSix.logAlg` : the set `𝓛 = {ℓ ∈ ℂ | exp ℓ is algebraic}` of logarithms of (nonzero)
  algebraic numbers. It is a `ℚ`-vector subspace of `ℂ` (proved later).
* `StrongSix.LTilde` : the `ℚ̄`-vector space `L̃` spanned by `1` and `𝓛`, i.e. the numbers
  `β₀ + β₁ ℓ₁ + ⋯ + βₙ ℓₙ` with `βᵢ` algebraic and `ℓᵢ ∈ 𝓛`.

Main statements (proved in later files):
* `StrongSix.SixExponentials` (Lang 1966, Ramachandra 1968),
* `StrongSix.StrongSixExponentials` (Roy 1992), with `ℚ̄`-linear independence hypotheses.
-/

open Complex

namespace StrongSix

/-- `𝓛`: the complex logarithms of nonzero algebraic numbers. -/
def logAlg : Set ℂ := {ℓ | IsAlgebraic ℚ (exp ℓ)}

/-- `L̃`: the `ℚ̄`-span of `1` and `𝓛`, i.e. numbers `β₀ + Σᵢ βᵢ ℓᵢ` with algebraic `βᵢ` and
`ℓᵢ ∈ 𝓛`. -/
def LTilde : Set ℂ :=
  {z | ∃ (n : ℕ) (β : Fin (n + 1) → ℂ) (ℓ : Fin n → ℂ),
      (∀ i, IsAlgebraic ℚ (β i)) ∧ (∀ i, ℓ i ∈ logAlg) ∧
      z = β 0 + ∑ i, β i.succ * ℓ i}

/-- **Six exponentials theorem** (Lang, Ramachandra). If `x₁, x₂` are `ℚ`-linearly independent
and `y₁, y₂, y₃` are `ℚ`-linearly independent, one of the six numbers `exp (xᵢ yⱼ)` is
transcendental. -/
def SixExponentials : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j, Transcendental ℚ (exp (x i * y j))

/-- Linear independence over the field `ℚ̄` of algebraic numbers (inside `ℂ`). -/
def QbarIndep {n : ℕ} (v : Fin n → ℂ) : Prop :=
  ∀ c : Fin n → ℂ, (∀ i, IsAlgebraic ℚ (c i)) → ∑ i, c i * v i = 0 → ∀ i, c i = 0

/-- **Strong six exponentials theorem** (Roy 1992, Corollary 2). If `x₁, x₂` are linearly
independent over `ℚ̄` and `y₁, y₂, y₃` are linearly independent over `ℚ̄`, one of the six numbers
`xᵢ yⱼ` is not in `L̃`.

(Independence over `ℚ̄` is essential: `L̃` is a `ℚ̄`-vector space, so `x = (1, √2)` and
`y = (log 2, log 3, log 5)` give six products in `L̃`.) -/
def StrongSixExponentials : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ), QbarIndep x → QbarIndep y →
    ∃ i j, x i * y j ∉ LTilde

end StrongSix

end


/- Public source module StrongSix.SixExp.Setup -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Six exponentials: frequencies, points and the multiplicative identity

For `x : Fin 2 → ℂ`, `y : Fin 3 → ℂ` and natural-number index vectors `k`, `s` we set

  `μ_k = k₀ x₀ + k₁ x₁`,   `γ_s = s₀ y₀ + s₁ y₁ + s₂ y₂`.

* `ℚ`-linear independence of `x` (resp. `y`) makes `k ↦ μ_k` (resp. `s ↦ γ_s`) injective;
* `exp (μ_k γ_s) = ∏ᵢ ∏ⱼ exp (xᵢ yⱼ) ^ (kᵢ sⱼ)`, so the values of the auxiliary function at the
  points `γ_s` are polynomials in the six numbers `exp (xᵢ yⱼ)`;
* elementary size bounds for `μ_k` and `γ_s`.
-/

open Complex Finset

namespace StrongSix.SixExp

/-- Natural-number combination `∑ᵢ kᵢ vᵢ`. -/
def comb {n : ℕ} (v : Fin n → ℂ) (k : Fin n → ℕ) : ℂ := ∑ i, (k i : ℂ) * v i

theorem comb_injective {n : ℕ} {v : Fin n → ℂ} (hv : LinearIndependent ℚ v) :
    Function.Injective (comb v) := by
  intro k k' h
  unfold comb at h
  have h0 : ∑ i, (((k i : ℚ) - (k' i : ℚ)) • v i) = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib, h,
      sub_self]
  have := Fintype.linearIndependent_iff.mp hv _ h0
  funext i
  have hi := this i
  rw [sub_eq_zero] at hi
  exact_mod_cast hi

theorem exp_comb_mul_comb (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) :
    exp (comb x k * comb y s) = ∏ i, ∏ j, exp (x i * y j) ^ (k i * s j) := by
  unfold comb
  rw [Finset.sum_mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_comb_le {n : ℕ} (v : Fin n → ℂ) (k : Fin n → ℕ) {V : ℝ} (hV : ∀ i, ‖v i‖ ≤ V)
    {N : ℕ} (hk : ∀ i, k i ≤ N) : ‖comb v k‖ ≤ n * N * V := by
  unfold comb
  calc ‖∑ i, (k i : ℂ) * v i‖ ≤ ∑ i, ‖(k i : ℂ) * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (N : ℝ) * V := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul (by exact_mod_cast hk i) (hV i) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = n * N * V := by simp [Finset.card_univ]; ring

end StrongSix.SixExp

end


/- Public source module StrongSix.SixExp.Arith -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Six exponentials: the arithmetic side

`K` is a number field containing six numbers `aᵢⱼ` (with `σ aᵢⱼ = exp (xᵢ yⱼ)` for a fixed
embedding `σ`), and `d ≥ 1` is a common denominator: every `d * aᵢⱼ` is an algebraic integer.

* `val a k s = ∏ᵢ ∏ⱼ aᵢⱼ ^ (kᵢ sⱼ)`; its image under `σ` is `exp (μ_k γ_s)`.
* `ival d a E k s = d ^ E * val a k s` written as a manifest algebraic integer when
  `(∑ k)(∑ s) ≤ E`, with `house (ival …) ≤ (d A) ^ E`.
* `siegel_six`: Siegel's lemma produces the coefficients of the auxiliary function.
-/

open Complex Finset NumberField
open private c₁ c₂ c₂_nonneg from Mathlib.NumberTheory.NumberField.House

namespace StrongSix.SixExp

variable {K : Type*} [Field K] [NumberField K]


/-! ### Submultiplicativity of the house over finite products -/

theorem house_one' : house (1 : K) = 1 := by
  have := house_intCast (K := K) 1
  simpa using this

theorem house_natCast' (n : ℕ) : house (n : K) = n := by
  have := house_intCast (K := K) n
  simpa using this

theorem house_prod_le' {ι : Type*} (s : Finset ι) (g : ι → K) :
    house (∏ i ∈ s, g i) ≤ ∏ i ∈ s, house (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_one']
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (house_nonneg _))

/-! ### Values -/

/-- `v(k, s) = ∏ᵢ ∏ⱼ aᵢⱼ ^ (kᵢ sⱼ)`. -/
def val (a : Fin 2 → Fin 3 → K) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) : K :=
  ∏ i, ∏ j, a i j ^ (k i * s j)

theorem map_val (σ : K →+* ℂ) {x : Fin 2 → ℂ} {y : Fin 3 → ℂ} {a : Fin 2 → Fin 3 → K}
    (ha : ∀ i j, σ (a i j) = exp (x i * y j)) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) :
    σ (val a k s) = exp (comb x k * comb y s) := by
  rw [exp_comb_mul_comb, val, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [map_pow, ha]

/-- The weight `(∑ᵢ kᵢ)(∑ⱼ sⱼ)`. -/
def wt (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) : ℕ := (∑ i, k i) * (∑ j, s j)

/-- `d ^ E * v(k, s)`, written so that it is visibly an algebraic integer. -/
def ival (d : ℕ) (a : Fin 2 → Fin 3 → K) (E : ℕ) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) : K :=
  (d : K) ^ (E - wt k s) * ∏ i, ∏ j, ((d : K) * a i j) ^ (k i * s j)

theorem prod_prod_pow_const (c : K) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) :
    ∏ i, ∏ j, c ^ (k i * s j) = c ^ wt k s := by
  simp only [prod_pow_eq_pow_sum, wt, sum_mul_sum]

theorem ival_eq (d : ℕ) (a : Fin 2 → Fin 3 → K) {E : ℕ} (k : Fin 2 → ℕ) (s : Fin 3 → ℕ)
    (h : wt k s ≤ E) : ival d a E k s = (d : K) ^ E * val a k s := by
  unfold ival val
  simp only [mul_pow, prod_mul_distrib, prod_prod_pow_const]
  rw [← mul_assoc, pow_sub_mul_pow _ h]

theorem ival_integral (d : ℕ) {a : Fin 2 → Fin 3 → K} (hint : ∀ i j, IsIntegral ℤ ((d : K) * a i j))
    (E : ℕ) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) : IsIntegral ℤ (ival d a E k s) := by
  have hmem : ival d a E k s ∈ integralClosure ℤ K := by
    unfold ival
    refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.natCast_mem _ d) _) ?_
    refine Subalgebra.prod_mem _ fun i _ => Subalgebra.prod_mem _ fun j _ => ?_
    exact Subalgebra.pow_mem _ (hint i j) _
  exact hmem

theorem house_ival_le (d : ℕ) (hd : 1 ≤ d) (a : Fin 2 → Fin 3 → K) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ i j, house (a i j) ≤ A) {E : ℕ} (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) (h : wt k s ≤ E) :
    house (ival d a E k s) ≤ ((d : ℝ) * A) ^ E := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdA : (d : ℝ) ≤ d * A := le_mul_of_one_le_right (by positivity) hA1
  have hdA0 : (0 : ℝ) ≤ d * A := by positivity
  unfold ival
  calc house ((d : K) ^ (E - wt k s) * ∏ i, ∏ j, ((d : K) * a i j) ^ (k i * s j))
      ≤ house ((d : K) ^ (E - wt k s)) * house (∏ i, ∏ j, ((d : K) * a i j) ^ (k i * s j)) :=
        house_mul_le _ _
    _ ≤ (d : ℝ) ^ (E - wt k s) * ∏ i, ∏ j, ((d : ℝ) * A) ^ (k i * s j) := by
        apply mul_le_mul
        · rw [house_pow, house_natCast']
        · refine (house_prod_le' _ _).trans (prod_le_prod₀ (fun _ _ => house_nonneg _) ?_)
          intro i _
          refine (house_prod_le' _ _).trans (prod_le_prod₀ (fun _ _ => house_nonneg _) ?_)
          intro j _
          rw [house_pow]
          refine pow_le_pow_left₀ (house_nonneg _) ?_ _
          refine (house_mul_le _ _).trans ?_
          rw [house_natCast']
          exact mul_le_mul_of_nonneg_left (hA i j) (Nat.cast_nonneg _)
        · exact house_nonneg _
        · positivity
    _ = (d : ℝ) ^ (E - wt k s) * ((d : ℝ) * A) ^ wt k s := by
        congr 1
        simp only [prod_pow_eq_pow_sum, wt, sum_mul_sum]
    _ ≤ ((d : ℝ) * A) ^ (E - wt k s) * ((d : ℝ) * A) ^ wt k s := by
        gcongr
    _ = ((d : ℝ) * A) ^ E := pow_sub_mul_pow _ h

theorem wt_le {L S : ℕ} (k : Fin 2 → Fin L) (s : Fin 3 → Fin S) :
    wt (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) ≤ 6 * L * S := by
  unfold wt
  have hk : ∑ i, ((k i : ℕ)) ≤ 2 * L := by
    calc ∑ i, ((k i : ℕ)) ≤ ∑ _i : Fin 2, L := sum_le_sum fun i _ => (k i).isLt.le
      _ = 2 * L := by simp
  have hs : ∑ j, ((s j : ℕ)) ≤ 3 * S := by
    calc ∑ j, ((s j : ℕ)) ≤ ∑ _j : Fin 3, S := sum_le_sum fun j _ => (s j).isLt.le
      _ = 3 * S := by simp
  calc (∑ i, ((k i : ℕ))) * ∑ j, ((s j : ℕ)) ≤ (2 * L) * (3 * S) := Nat.mul_le_mul hk hs
    _ = 6 * L * S := by ring

/-! ### Siegel's lemma for the six exponentials problem -/

/-- Real-power bound used to simplify Siegel's estimate. -/
theorem rpow_le_one_add {b t : ℝ} (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : b ^ t ≤ 1 + b := by
  rcases le_total b 1 with h | h
  · exact (Real.rpow_le_one hb h ht0).trans (le_add_of_nonneg_right hb)
  · calc b ^ t ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h ht1
      _ = b := Real.rpow_one b
      _ ≤ 1 + b := le_add_of_nonneg_left zero_le_one

/-- **Siegel's lemma, specialized.** There is a constant `C ≥ 0` depending only on `K` such that
for all `L, S` with `0 < S` and `2 S³ ≤ L²` there are algebraic integers `ξ_k`, not all zero,
with `∑_k ξ_k v(k, s) = 0` for all `s ∈ [0,S)³` and `house ξ_k ≤ C (1 + C L² (d A)^{6LS})`. -/
theorem siegel_six (d : ℕ) (hd : 1 ≤ d) (a : Fin 2 → Fin 3 → K)
    (hint : ∀ i j, IsIntegral ℤ ((d : K) * a i j)) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ i j, house (a i j) ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L S : ℕ, 0 < S → 2 * S ^ 3 ≤ L ^ 2 →
      ∃ ξ : (Fin 2 → Fin L) → 𝓞 K, ξ ≠ 0 ∧
        (∀ s : Fin 3 → Fin S,
          ∑ k, (ξ k : K) * val a (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) = 0) ∧
        ∀ k, house (ξ k : K) ≤ C * (1 + C * L ^ 2 * ((d : ℝ) * A) ^ (6 * L * S)) := by
  classical
  refine ⟨c₁ K, ?_, ?_⟩
  · unfold c₁
    exact mul_nonneg (Nat.cast_nonneg _) (c₂_nonneg K)
  intro L S hS hLS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  have hL2 : S ^ 3 < L ^ 2 := by omega
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hL2
    · exact h
  set E := 6 * L * S with hE
  -- the matrix of the linear system, with algebraic integer entries
  let M : Matrix (Fin 3 → Fin S) (Fin 2 → Fin L) (𝓞 K) := fun s k =>
    ⟨ival d a E (fun i => (k i : ℕ)) (fun j => (s j : ℕ)), ival_integral d hint _ _ _⟩
  have hM0 : M ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h (fun _ => ⟨0, hS⟩)) (fun _ => ⟨0, hL⟩)
    have h1 : ((M (fun _ => ⟨0, hS⟩) (fun _ => ⟨0, hL⟩) : 𝓞 K) : K) = 0 := by
      rw [h0]; rfl
    simp only [M, ival, wt] at h1
    simp at h1
    omega
  have hcardα : Fintype.card (Fin 3 → Fin S) = S ^ 3 := by simp
  have hcardβ : Fintype.card (Fin 2 → Fin L) = L ^ 2 := by simp
  have hbound : ∀ s k, house ((algebraMap (𝓞 K) K) (M s k)) ≤ ((d : ℝ) * A) ^ E := by
    intro s k
    exact house_ival_le d hd a hA1 hA _ _ (wt_le k s)
  obtain ⟨ξ, hξ0, hMξ, hξb⟩ := house.exists_ne_zero_int_vec_house_le K M hM0 hS3 hL2 hcardβ
    hbound hcardα
  refine ⟨ξ, hξ0, ?_, ?_⟩
  · intro s
    have hs := congrFun hMξ s
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hs
    have hsK := congrArg (algebraMap (𝓞 K) K) hs
    rw [map_sum, map_zero] at hsK
    have hdE : ((d : K) ^ E) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show d ≠ 0 by omega))
    have : (d : K) ^ E * ∑ k, (ξ k : K) * val a (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) = 0 := by
      rw [mul_sum, ← hsK]
      refine sum_congr rfl fun k _ => ?_
      rw [map_mul]
      change _ = ival d a E (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) * (ξ k : K)
      rw [ival_eq d a _ _ (wt_le k s)]
      ring
    exact (mul_eq_zero.mp this).resolve_left hdE
  · intro k
    have hk := hξb k
    have hc : 0 ≤ c₁ K := by unfold c₁; exact mul_nonneg (Nat.cast_nonneg _) (c₂_nonneg K)
    have hp : (0 : ℝ) < S ^ 3 := by exact_mod_cast hS3
    have hqp : (0 : ℝ) < (L ^ 2 : ℕ) - (S ^ 3 : ℕ) := by
      have : (S ^ 3 : ℝ) < (L ^ 2 : ℝ) := by exact_mod_cast hL2
      push_cast; linarith
    have ht0 : (0 : ℝ) ≤ ((S ^ 3 : ℕ) : ℝ) / ((L ^ 2 : ℕ) - (S ^ 3 : ℕ)) := by
      push_cast at hqp ⊢; positivity
    have ht1 : ((S ^ 3 : ℕ) : ℝ) / ((L ^ 2 : ℕ) - (S ^ 3 : ℕ)) ≤ 1 := by
      rw [div_le_one hqp]
      have : (2 * S ^ 3 : ℝ) ≤ (L ^ 2 : ℝ) := by exact_mod_cast hLS
      push_cast; linarith
    have hb0 : 0 ≤ c₁ K * ((L ^ 2 : ℕ) : ℝ) * ((d : ℝ) * A) ^ E := by positivity
    calc house (ξ k : K) ≤ c₁ K * (c₁ K * ((L ^ 2 : ℕ) : ℝ) * ((d : ℝ) * A) ^ E) ^
          (((S ^ 3 : ℕ) : ℝ) / ((L ^ 2 : ℕ) - (S ^ 3 : ℕ))) := hk
      _ ≤ c₁ K * (1 + c₁ K * ((L ^ 2 : ℕ) : ℝ) * ((d : ℝ) * A) ^ E) :=
          mul_le_mul_of_nonneg_left (rpow_le_one_add hb0 ht0 ht1) hc
      _ = c₁ K * (1 + c₁ K * (L : ℝ) ^ 2 * ((d : ℝ) * A) ^ (6 * L * S)) := by push_cast; rfl

end StrongSix.SixExp

end


/- Public source module StrongSix.Analytic.Schwarz -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# A Schwarz lemma for entire functions with many zeros

If an entire function `f` vanishes at the points of a finite set `Z` contained in the closed disc
of radius `r`, and `‖f‖ ≤ M` on the circle of radius `R > r`, then on the closed disc of radius `r`

  `‖f z‖ ≤ M * (2 r / (R - r)) ^ #Z`.

This is the analytic upper bound used in every transcendence proof of Schneider type.
-/

open Complex Metric Set Finset

namespace StrongSix

/-- Factor out the zeros: an entire function vanishing on a finite set `Z` is
`∏_{z ∈ Z} (w - z)` times an entire function. -/
theorem exists_entire_factor (f : ℂ → ℂ) (hf : Differentiable ℂ f) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, f z = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ w, f w = (∏ z ∈ Z, (w - z)) * g w := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, fun w => by simp⟩
  | insert a Z haZ ih =>
    obtain ⟨g, hg, hfg⟩ := ih (fun z hz => hZ z (Finset.mem_insert_of_mem hz))
    have hga : g a = 0 := by
      have h0 := hfg a
      rw [hZ a (Finset.mem_insert_self a Z)] at h0
      have hprod : (∏ z ∈ Z, (a - z)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro z hz h
        exact haZ (sub_eq_zero.mp h ▸ hz)
      exact (mul_eq_zero.mp h0.symm).resolve_left hprod
    refine ⟨dslope g a, ?_, fun w => ?_⟩
    · have := (differentiableOn_dslope (s := univ) (f := g) (c := a) Filter.univ_mem).mpr
        hg.differentiableOn
      exact fun w => (this w trivial).differentiableAt Filter.univ_mem
    · have h1 : (w - a) • dslope g a w = g w - g a := sub_smul_dslope g a w
      rw [hga, sub_zero, smul_eq_mul] at h1
      rw [hfg w, Finset.prod_insert haZ, ← h1]
      ring

/-- **Schwarz lemma with many zeros.** -/
theorem norm_le_of_zeros (f : ℂ → ℂ) (hf : Differentiable ℂ f) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, f z = 0) {r R M : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hZr : ∀ z ∈ Z, ‖z‖ ≤ r) (hM : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ M * (2 * r / (R - r)) ^ Z.card := by
  obtain ⟨g, hg, hfg⟩ := exists_entire_factor f hf Z hZ
  have hR : 0 < R := hr.trans_lt hrR
  have hRr : 0 < R - r := sub_pos.mpr hrR
  -- bound for `g` on the circle of radius `R`
  have hgR : ∀ w : ℂ, ‖w‖ = R → ‖g w‖ ≤ M / (R - r) ^ Z.card := by
    intro w hw
    have hlow : (R - r) ^ Z.card ≤ ‖∏ z ∈ Z, (w - z)‖ := by
      rw [norm_prod, ← Finset.prod_const (s := Z)]
      apply Finset.prod_le_prod₀ (fun _ _ => hRr.le)
      intro z hz
      have := norm_sub_norm_le w z
      linarith [hZr z hz]
    have hpos : 0 < ‖∏ z ∈ Z, (w - z)‖ := lt_of_lt_of_le (pow_pos hRr _) hlow
    rw [le_div_iff₀ (pow_pos hRr _)]
    calc ‖g w‖ * (R - r) ^ Z.card ≤ ‖g w‖ * ‖∏ z ∈ Z, (w - z)‖ :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      _ = ‖f w‖ := by rw [hfg w, norm_mul, mul_comm]
      _ ≤ M := hM w hw
  -- maximum modulus principle on the ball of radius `R`
  have hgz : ‖g z‖ ≤ M / (R - r) ^ Z.card := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R)
      isBounded_ball hg.diffContOnCl
    · intro w hw
      rw [frontier_ball (0 : ℂ) hR.ne'] at hw
      exact hgR w (by simpa using hw)
    · rw [closure_ball (0 : ℂ) hR.ne']
      simpa using hz.trans hrR.le
  -- upper bound for the product at `z`
  have hup : ‖∏ z' ∈ Z, (z - z')‖ ≤ (2 * r) ^ Z.card := by
    rw [norm_prod]
    calc ∏ z' ∈ Z, ‖z - z'‖ ≤ ∏ _z' ∈ Z, (2 * r) := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro z' hz'
          have := norm_sub_le z z'
          linarith [hZr z' hz']
      _ = (2 * r) ^ Z.card := Finset.prod_const _
  calc ‖f z‖ = ‖∏ z' ∈ Z, (z - z')‖ * ‖g z‖ := by rw [hfg z, norm_mul]
    _ ≤ (2 * r) ^ Z.card * (M / (R - r) ^ Z.card) :=
        mul_le_mul hup hgz (norm_nonneg _) (by positivity)
    _ = M * (2 * r / (R - r)) ^ Z.card := by rw [div_pow]; ring

end StrongSix

end


/- Public source module StrongSix.Analytic.ExpPoly -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Exponential polynomials

`expPoly c μ z = ∑ i, c i * exp (μ i * z)` for finitely many coefficients `c i` and frequencies
`μ i`. We prove:

* `expPoly` is entire, with an explicit bound `‖expPoly c μ z‖ ≤ (∑ ‖c i‖) * exp (B * ‖z‖)`
  when all `‖μ i‖ ≤ B`;
* **linear independence of exponentials**: if the `μ i` are pairwise distinct and `expPoly c μ`
  vanishes identically, then `c = 0` (via the iterated derivatives at `0` and Vandermonde).
-/

open Complex Finset Matrix

namespace StrongSix

variable {ι : Type*} [Fintype ι]

/-- The exponential polynomial `z ↦ ∑ i, c i * exp (μ i * z)`. -/
noncomputable def expPoly (c μ : ι → ℂ) (z : ℂ) : ℂ := ∑ i, c i * exp (μ i * z)

theorem hasDerivAt_expPoly (c μ : ι → ℂ) (z : ℂ) :
    HasDerivAt (expPoly c μ) (expPoly (fun i => c i * μ i) μ z) z := by
  unfold expPoly
  have : ∀ i ∈ (univ : Finset ι), HasDerivAt (fun z => c i * exp (μ i * z))
      (c i * μ i * exp (μ i * z)) z := by
    intro i _
    have h := ((hasDerivAt_id z).const_mul (μ i)).cexp.const_mul (c i)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  simpa using HasDerivAt.fun_sum this

theorem differentiable_expPoly (c μ : ι → ℂ) : Differentiable ℂ (expPoly c μ) :=
  fun z => (hasDerivAt_expPoly c μ z).differentiableAt

theorem iteratedDeriv_expPoly (c μ : ι → ℂ) (m : ℕ) :
    iteratedDeriv m (expPoly c μ) = expPoly (fun i => c i * μ i ^ m) μ := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [(hasDerivAt_expPoly _ μ z).deriv]
    simp [expPoly, pow_succ, mul_assoc]

theorem iteratedDeriv_zero_function (m : ℕ) : iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iteratedDeriv_succ, ih]; funext z; simp

theorem expPoly_zero_arg (c μ : ι → ℂ) : expPoly c μ 0 = ∑ i, c i := by
  simp [expPoly]

/-- **Linear independence of exponentials with distinct frequencies.** -/
theorem eq_zero_of_expPoly_eq_zero {c μ : ι → ℂ} (hμ : Function.Injective μ)
    (h : ∀ z, expPoly c μ z = 0) : c = 0 := by
  classical
  -- transport to `Fin n`
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  set v : Fin n → ℂ := μ ∘ e.symm
  set c' : Fin n → ℂ := c ∘ e.symm
  have hv : Function.Injective v := hμ.comp e.symm.injective
  -- all power sums vanish
  have hsum : ∀ m : ℕ, ∑ i, c' i * v i ^ m = 0 := by
    intro m
    have h0 : expPoly c μ = fun _ => 0 := funext h
    have := congrFun (iteratedDeriv_expPoly c μ m) 0
    rw [h0, iteratedDeriv_zero_function, expPoly_zero_arg, Pi.zero_apply] at this
    have hs : ∑ i, c' i * v i ^ m = ∑ i, c i * μ i ^ m :=
      Equiv.sum_comp e.symm (fun i => c i * μ i ^ m)
    rw [hs, ← this]
  have hdet : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hvec : c' ᵥ* Matrix.vandermonde v = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    exact hsum j
  have hc' : c' = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hvec
  funext i
  have := congrFun hc' (e i)
  simpa [c'] using this

/-- Growth bound for an exponential polynomial. -/
theorem norm_expPoly_le (c μ : ι → ℂ) {B : ℝ} (hB : ∀ i, ‖μ i‖ ≤ B) (z : ℂ) :
    ‖expPoly c μ z‖ ≤ (∑ i, ‖c i‖) * Real.exp (B * ‖z‖) := by
  unfold expPoly
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_exp]
  gcongr
  calc (μ i * z).re ≤ ‖μ i * z‖ := re_le_norm _
    _ = ‖μ i‖ * ‖z‖ := norm_mul _ _
    _ ≤ B * ‖z‖ := by gcongr; exact hB i

end StrongSix

end


/- Public source module StrongSix.Arith.Liouville -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Liouville's inequality for algebraic integers

For a nonzero algebraic integer `β` of a number field `K` and any embedding `σ : K →+* ℂ`,

  `1 ≤ ‖σ β‖ * house β ^ ([K : ℚ] - 1)`.

This is the arithmetic lower bound used in every transcendence proof: a nonzero algebraic
integer cannot be too small at one place if it is not too large at all the others.
-/

open NumberField

namespace StrongSix

variable {K : Type*} [Field K] [NumberField K]

theorem one_le_norm_algebraNorm_of_integral {β : K} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    1 ≤ ‖Algebra.norm ℚ β‖ := by
  let b : 𝓞 K := ⟨β, hβ⟩
  have hb0 : b ≠ 0 := fun h => hβ0 (congrArg Subtype.val h)
  have hn : Algebra.norm ℤ b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb0
  have hcast : ((Algebra.norm ℤ b : ℤ) : ℚ) = Algebra.norm ℚ β := Algebra.coe_norm_int b
  rw [← hcast, Int.norm_cast_rat, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

/-- **Liouville's inequality.** -/
theorem one_le_norm_mul_house_pow {β : K} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) (σ : K →+* ℂ) :
    1 ≤ ‖σ β‖ * house β ^ (Module.finrank ℚ K - 1) :=
  (one_le_norm_algebraNorm_of_integral hβ hβ0).trans (norm_norm_le_norm_mul_house_pow β σ)

end StrongSix

end


/- Public source module StrongSix.SixExp.Extrapolation -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The extrapolation step

Let `F = expPoly c μ` with `‖μ i‖ ≤ B`, vanishing on a finite set `Z` of points of norm `≤ r`.
If `ζ` (with `‖ζ‖ ≤ r`) is such that `D • F ζ = σ β` for an algebraic integer `β` of a number
field `K` with `house β ≤ H`, then `F ζ = 0` as soon as

  `D * ((∑ ‖c i‖) * exp (7 B r)) * (1/3) ^ #Z * H ^ ([K:ℚ] - 1) < 1`.

Analytic upper bound: Schwarz on the circle of radius `7r`, where `2r / (7r - r) = 1/3`.
Arithmetic lower bound: Liouville's inequality.
-/

open Complex NumberField

namespace StrongSix

theorem expPoly_eq_zero_of_small {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (c μ : ι → ℂ) {B : ℝ} (hB : ∀ i, ‖μ i‖ ≤ B)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, expPoly c μ z = 0) {r : ℝ} (hr : 0 < r)
    (hZr : ∀ z ∈ Z, ‖z‖ ≤ r) {ζ : ℂ} (hζ : ‖ζ‖ ≤ r)
    {β : K} (hβ : IsIntegral ℤ β) {D : ℝ} (hD : 0 < D) (hβζ : σ β = D * expPoly c μ ζ)
    {H : ℝ} (hH : house β ≤ H)
    (hsmall : D * ((∑ i, ‖c i‖) * Real.exp (B * (7 * r))) * (1 / 3 : ℝ) ^ Z.card *
      H ^ (Module.finrank ℚ K - 1) < 1) :
    expPoly c μ ζ = 0 := by
  by_contra hne
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [map_zero] at hβζ
    exact hne ((mul_eq_zero.mp hβζ.symm).resolve_left (by exact_mod_cast hD.ne'))
  -- analytic upper bound
  set M := (∑ i, ‖c i‖) * Real.exp (B * (7 * r)) with hM
  have hcirc : ∀ w : ℂ, ‖w‖ = 7 * r → ‖expPoly c μ w‖ ≤ M := by
    intro w hw
    have := norm_expPoly_le c μ hB w
    rwa [hw] at this
  have hF : ‖expPoly c μ ζ‖ ≤ M * (1 / 3 : ℝ) ^ Z.card := by
    have h := norm_le_of_zeros (expPoly c μ) (differentiable_expPoly c μ) Z hZ hr.le
      (by linarith : r < 7 * r) hZr hcirc hζ
    have h13 : 2 * r / (7 * r - r) = 1 / 3 := by field_simp; ring
    rwa [h13] at h
  -- arithmetic lower bound
  have hL := one_le_norm_mul_house_pow hβ hβ0 σ
  have hHn : house β ^ (Module.finrank ℚ K - 1) ≤ H ^ (Module.finrank ℚ K - 1) :=
    pow_le_pow_left₀ (house_nonneg _) hH _
  have hσ : ‖σ β‖ ≤ D * (M * (1 / 3 : ℝ) ^ Z.card) := by
    rw [hβζ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le]
    exact mul_le_mul_of_nonneg_left hF hD.le
  have hH0 : 0 ≤ H := (house_nonneg _).trans hH
  have : (1 : ℝ) ≤ D * M * (1 / 3 : ℝ) ^ Z.card * H ^ (Module.finrank ℚ K - 1) := by
    calc (1 : ℝ) ≤ ‖σ β‖ * house β ^ (Module.finrank ℚ K - 1) := hL
      _ ≤ (D * (M * (1 / 3 : ℝ) ^ Z.card)) * H ^ (Module.finrank ℚ K - 1) :=
          mul_le_mul hσ hHn (pow_nonneg (house_nonneg _) _) (by positivity)
      _ = D * M * (1 / 3 : ℝ) ^ Z.card * H ^ (Module.finrank ℚ K - 1) := by ring
  linarith

end StrongSix

end


/- Public source module StrongSix.SixExp.Params -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Six exponentials: choice of parameters

With `S = n²`, `L = 2n³` and `Hξ = C (1 + C L² G^{6LS})` (Siegel's bound), the smallness
condition of the extrapolation step,

  `G^{6LT} · (L² Hξ · e^{2LX · 7 · 3TY}) · (1/3)^{T³} · (L² Hξ G^{6LT})^{h-1} < 1`,

holds for every `T ≥ n²` once `n` is large (depending on `h, C, G, X, Y` only).
Every exponent other than `T³` is `O(n³ T) = O(T³ / n)`.
-/

open Real

namespace StrongSix.SixExp

/-- `x^m = exp (m log x)` for `x > 0`. -/
theorem pow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (m : ℕ) : x ^ m = exp (m * log x) := by
  rw [← exp_log (pow_pos hx m), log_pow]

theorem one_third_pow_le_exp_neg (N : ℕ) : (1 / 3 : ℝ) ^ N ≤ exp (-(N : ℝ)) := by
  have h3 : exp 1 ≤ 3 := (exp_one_lt_d9.le).trans (by norm_num)
  rw [exp_neg, ← exp_one_pow, one_div, inv_pow]
  apply inv_anti₀ (pow_pos (exp_pos 1) N)
  exact pow_le_pow_left₀ (exp_pos 1).le h3 N

theorem nat_le_exp (L : ℝ) : L ≤ exp L := by linarith [add_one_le_exp L]

/-- The main parameter inequality. -/
theorem params_exist (h : ℕ) (hh : 1 ≤ h) {C G X Y : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G)
    (hX : 0 ≤ X) (hY : 1 ≤ Y) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ T : ℕ, n ^ 2 ≤ T →
      G ^ (6 * (2 * n ^ 3) * T) *
          (((2 * n ^ 3 : ℕ) : ℝ) ^ 2 * (C * (1 + C * ((2 * n ^ 3 : ℕ) : ℝ) ^ 2 *
              G ^ (6 * (2 * n ^ 3) * n ^ 2))) *
            exp (2 * ((2 * n ^ 3 : ℕ) : ℝ) * X * (7 * (3 * T * Y)))) *
          (1 / 3 : ℝ) ^ (T ^ 3) *
          (((2 * n ^ 3 : ℕ) : ℝ) ^ 2 * (C * (1 + C * ((2 * n ^ 3 : ℕ) : ℝ) ^ 2 *
              G ^ (6 * (2 * n ^ 3) * n ^ 2))) * G ^ (6 * (2 * n ^ 3) * T)) ^ (h - 1) < 1 := by
  set a : ℝ := 1 + C with ha
  have ha1 : 1 ≤ a := by linarith
  have hG0 : 0 < G := by linarith
  have hlogG : 0 ≤ log G := log_nonneg hG
  have hloga : 0 ≤ log a := log_nonneg ha1
  set κ : ℝ := 4 * h + 12 * h * log G + 42 * X * Y with hκ
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * h * log a + 4 * κ)
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  refine ⟨n, hn1, fun T hT => ?_⟩
  -- abbreviations
  set L : ℕ := 2 * n ^ 3 with hL
  set S : ℕ := n ^ 2 with hS
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
    have : 1 ≤ L := by rw [hL]; have := Nat.one_le_pow 3 n hn1; omega
    exact_mod_cast this
  have hT1 : (1 : ℝ) ≤ T := by
    have : 1 ≤ T := le_trans (Nat.one_le_pow _ _ hn1) hT
    exact_mod_cast this
  have hST : S ≤ T := hT
  -- Step A: Siegel's bound
  set Hξ : ℝ := C * (1 + C * (L : ℝ) ^ 2 * G ^ (6 * L * S)) with hHξ
  have hGS1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 * G ^ (6 * L * S) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (one_le_pow₀ hG)
  have hHξ0 : 0 ≤ Hξ := by positivity
  have hHξ_le : Hξ ≤ a * (a * ((L : ℝ) ^ 2 * G ^ (6 * L * S))) := by
    have h1 : C ≤ a := by linarith
    have h2 : 1 + C * (L : ℝ) ^ 2 * G ^ (6 * L * S) ≤ a * ((L : ℝ) ^ 2 * G ^ (6 * L * S)) := by
      rw [ha]; nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by linarith)
  have hGST : G ^ (6 * L * S) ≤ G ^ (6 * L * T) :=
    pow_le_pow_right₀ hG (Nat.mul_le_mul_left _ hST)
  -- P := a² L⁴ G^{6LT} bounds L² Hξ
  set P : ℝ := a ^ 2 * (L : ℝ) ^ 4 * G ^ (6 * L * T) with hP
  have hLH : (L : ℝ) ^ 2 * Hξ ≤ P := by
    calc (L : ℝ) ^ 2 * Hξ ≤ (L : ℝ) ^ 2 * (a * (a * ((L : ℝ) ^ 2 * G ^ (6 * L * S)))) :=
          mul_le_mul_of_nonneg_left hHξ_le (by positivity)
      _ = a ^ 2 * (L : ℝ) ^ 4 * G ^ (6 * L * S) := by ring
      _ ≤ P := by
          rw [hP]; exact mul_le_mul_of_nonneg_left hGST (by positivity)
  set E : ℝ := exp (2 * (L : ℝ) * X * (7 * (3 * T * Y))) with hE
  set Q : ℝ := (1 / 3 : ℝ) ^ (T ^ 3) with hQ
  have hE0 : 0 ≤ E := (exp_pos _).le
  have hQ0 : 0 ≤ Q := by positivity
  -- Step B: replace by the cruder bound
  have hstepB : G ^ (6 * L * T) * ((L : ℝ) ^ 2 * Hξ * E) * Q *
        ((L : ℝ) ^ 2 * Hξ * G ^ (6 * L * T)) ^ (h - 1) ≤
      G ^ (6 * L * T) * (P * E) * Q * (P * G ^ (6 * L * T)) ^ (h - 1) := by
    gcongr
  -- the crude bound as a single exponential
  have hcrude : G ^ (6 * L * T) * (P * E) * Q * (P * G ^ (6 * L * T)) ^ (h - 1) ≤
      exp (2 * h * log a + 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T - T ^ 3) := by
    -- algebraic regrouping: everything is (a²L⁴)^h G^{12 h L T} E Q
    have hregroup : G ^ (6 * L * T) * (P * E) * Q * (P * G ^ (6 * L * T)) ^ (h - 1) =
        (a ^ 2) ^ h * ((L : ℝ) ^ 4) ^ h * G ^ (12 * h * L * T) * E * Q := by
      obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
      simp only [Nat.add_sub_cancel, hP]
      have : 12 * (m + 1) * L * T = 6 * L * T + 6 * L * T + m * (6 * L * T + 6 * L * T) := by ring
      rw [this, pow_add, pow_add, pow_mul, mul_pow, mul_pow, mul_pow, pow_succ (a ^ 2),
        pow_succ ((L : ℝ) ^ 4)]
      ring
    rw [hregroup]
    have hA : (a ^ 2) ^ h = exp (2 * h * log a) := by
      rw [← pow_mul, pow_eq_exp_mul_log (by linarith : (0 : ℝ) < a)]
      congr 1; push_cast; ring
    have hB : ((L : ℝ) ^ 4) ^ h ≤ exp (4 * h * L) := by
      rw [← pow_mul]
      calc (L : ℝ) ^ (4 * h) ≤ (exp L) ^ (4 * h) :=
            pow_le_pow_left₀ (by positivity) (nat_le_exp _) _
        _ = exp (4 * h * L) := by rw [← exp_nat_mul]; push_cast; ring_nf
    have hC' : G ^ (12 * h * L * T) = exp (12 * h * L * T * log G) := by
      rw [pow_eq_exp_mul_log hG0]; push_cast; ring_nf
    have hD : Q ≤ exp (-(T : ℝ) ^ 3) := by
      have := one_third_pow_le_exp_neg (T ^ 3)
      rw [hQ]; push_cast at this; exact this
    calc (a ^ 2) ^ h * ((L : ℝ) ^ 4) ^ h * G ^ (12 * h * L * T) * E * Q
        ≤ exp (2 * h * log a) * exp (4 * h * L) * exp (12 * h * L * T * log G) * E *
            exp (-(T : ℝ) ^ 3) := by
          rw [hA, hC']
          gcongr
      _ = exp (2 * h * log a + 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T -
            T ^ 3) := by
          rw [hE, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
          congr 1; ring
  -- Step D: the exponent is negative
  have hexp : 2 * h * log a + 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T -
      (T : ℝ) ^ 3 < 0 := by
    have hLr : (L : ℝ) = 2 * (n : ℝ) ^ 3 := by rw [hL]; push_cast; ring
    have hTn : (n : ℝ) ^ 2 ≤ T := by exact_mod_cast hT
    have hT2 : (n : ℝ) ^ 4 ≤ (T : ℝ) ^ 2 := by
      calc (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hTn 2
    -- the κ-part
    have hLT : (L : ℝ) ≤ L * T := le_mul_of_one_le_right (by positivity) hT1
    have hκpart : 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T ≤ κ * L * T := by
      have e : κ * L * T = 4 * h * (L * T) + 12 * h * L * T * log G + 42 * L * X * Y * T := by
        rw [hκ]; ring
      have : 4 * (h : ℝ) * L ≤ 4 * h * (L * T) :=
        mul_le_mul_of_nonneg_left hLT (by positivity)
      linarith
    have hloga4 : 0 ≤ 4 * (h : ℝ) * log a := by positivity
    have h4κ : 4 * κ ≤ n := by linarith
    have hκT : κ * L * T ≤ (T : ℝ) ^ 3 / 2 := by
      rw [hLr]
      have hT0 : (0 : ℝ) ≤ T := by linarith
      have hn3T : 0 ≤ (n : ℝ) ^ 3 * T := by positivity
      calc κ * (2 * (n : ℝ) ^ 3) * T = (2 * κ) * ((n : ℝ) ^ 3 * T) := by ring
        _ ≤ ((n : ℝ) / 2) * ((n : ℝ) ^ 3 * T) :=
            mul_le_mul_of_nonneg_right (by linarith) hn3T
        _ = (n : ℝ) ^ 4 * T / 2 := by ring
        _ ≤ (T : ℝ) ^ 2 * T / 2 := by gcongr
        _ = (T : ℝ) ^ 3 / 2 := by ring
    have hapart : 2 * h * log a < (T : ℝ) ^ 3 / 2 := by
      have h1 : 2 * (h : ℝ) * log a < (n : ℝ) / 2 := by linarith
      have h2 : (n : ℝ) ≤ (T : ℝ) ^ 3 := by
        calc (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnr (by norm_num)
          _ ≤ T := hTn
          _ ≤ (T : ℝ) ^ 3 := le_self_pow₀ hT1 (by norm_num)
      linarith
    linarith
  have hfin : exp (2 * h * log a + 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T -
      (T : ℝ) ^ 3) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp.mpr hexp
  exact lt_of_le_of_lt (hstepB.trans hcrude) hfin

end StrongSix.SixExp

end


/- Public source module StrongSix.SixExp.Main -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The six exponentials theorem

Proof (Lang, Ramachandra), following the classical Schneider-type argument:

1. Siegel's lemma gives `F(z) = ∑_k ξ_k e^{μ_k z}` (`ξ_k` algebraic integers, not all `0`)
   vanishing at `γ_s` for `s ∈ [0,S)³`.
2. Extrapolation: for every `T ≥ S`, `F` vanishes at `γ_s` for `s ∈ [0,T)³`
   (Schwarz + Liouville + the parameter inequality).
3. `F ≢ 0` (linear independence of exponentials), but Schwarz with `T → ∞` forces `F ≡ 0`.
-/

open Complex Finset NumberField

namespace StrongSix.SixExp

theorem wt_le_of_le {L T : ℕ} (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) (hk : ∀ i, k i ≤ L)
    (hs : ∀ j, s j ≤ T) : wt k s ≤ 6 * L * T := by
  unfold wt
  have h1 : ∑ i, k i ≤ 2 * L := by
    calc ∑ i, k i ≤ ∑ _i : Fin 2, L := sum_le_sum fun i _ => hk i
      _ = 2 * L := by simp
  have h2 : ∑ j, s j ≤ 3 * T := by
    calc ∑ j, s j ≤ ∑ _j : Fin 3, T := sum_le_sum fun j _ => hs j
      _ = 3 * T := by simp
  calc (∑ i, k i) * ∑ j, s j ≤ (2 * L) * (3 * T) := Nat.mul_le_mul h1 h2
    _ = 6 * L * T := by ring

theorem fin_vec_coe_injective {n m : ℕ} :
    Function.Injective (fun k : Fin n → Fin m => (fun i => ((k i : ℕ)))) := by
  intro k k' h
  funext i
  exact Fin.ext (congrFun h i)

/-- **Core of the six exponentials theorem**, in a fixed number field. -/
theorem six_exp_core {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {x : Fin 2 → ℂ} {y : Fin 3 → ℂ} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (a : Fin 2 → Fin 3 → K) (ha : ∀ i j, σ (a i j) = exp (x i * y j))
    (d : ℕ) (hd : 1 ≤ d) (hint : ∀ i j, IsIntegral ℤ ((d : K) * a i j))
    {A : ℝ} (hA1 : 1 ≤ A) (hA : ∀ i j, house (a i j) ≤ A) : False := by
  classical
  obtain ⟨C, hC0, hsiegel⟩ := siegel_six d hd a hint hA1 hA
  -- size constants
  set X : ℝ := ‖x 0‖ + ‖x 1‖ with hXdef
  set Y : ℝ := 1 + (‖y 0‖ + ‖y 1‖ + ‖y 2‖) with hYdef
  have hX0 : 0 ≤ X := by positivity
  have hY1 : 1 ≤ Y := by
    have : 0 ≤ ‖y 0‖ + ‖y 1‖ + ‖y 2‖ := by positivity
    linarith
  have hxX : ∀ i, ‖x i‖ ≤ X := by
    intro i
    fin_cases i <;> simp <;> linarith [norm_nonneg (x 0), norm_nonneg (x 1)]
  have hyY : ∀ j, ‖y j‖ ≤ Y := by
    intro j
    fin_cases j <;> simp <;> linarith [norm_nonneg (y 0), norm_nonneg (y 1), norm_nonneg (y 2)]
  set h := Module.finrank ℚ K with hhdef
  have hh : 1 ≤ h := Module.finrank_pos
  set G : ℝ := (d : ℝ) * A with hGdef
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le hd1 hA1
  obtain ⟨n, hn1, hpar⟩ := params_exist h hh hC0 hG hX0 hY1
  set L : ℕ := 2 * n ^ 3 with hL
  set S : ℕ := n ^ 2 with hS
  have hS0 : 0 < S := by positivity
  have hLS : 2 * S ^ 3 ≤ L ^ 2 := by
    rw [hS, hL]; ring_nf; omega
  obtain ⟨ξ, hξ0, hξvan, hξb⟩ := hsiegel L S hS0 hLS
  set Hξ : ℝ := C * (1 + C * (L : ℝ) ^ 2 * ((d : ℝ) * A) ^ (6 * L * S)) with hHξ
  -- the auxiliary function
  set c : (Fin 2 → Fin L) → ℂ := fun k => σ (ξ k : K) with hc
  set μ : (Fin 2 → Fin L) → ℂ := fun k => comb x (fun i => (k i : ℕ)) with hμ
  have hμB : ∀ k, ‖μ k‖ ≤ 2 * L * X := by
    intro k
    have := norm_comb_le x (fun i => (k i : ℕ)) hxX (N := L) (fun i => (k i).isLt.le)
    simpa using this
  have hcard : Fintype.card (Fin 2 → Fin L) = L ^ 2 := by simp
  have hcsum : ∑ k, ‖c k‖ ≤ (L : ℝ) ^ 2 * Hξ := by
    calc ∑ k, ‖c k‖ ≤ ∑ _k : Fin 2 → Fin L, Hξ :=
          sum_le_sum fun k _ => (norm_embedding_le_house _ σ).trans (hξb k)
      _ = (L : ℝ) ^ 2 * Hξ := by
          rw [sum_const, card_univ, hcard, nsmul_eq_mul]; push_cast; ring
  have hFval : ∀ s : Fin 3 → ℕ, expPoly c μ (comb y s) =
      σ (∑ k, (ξ k : K) * val a (fun i => (k i : ℕ)) s) := by
    intro s
    simp only [expPoly, map_sum, map_mul, map_val σ ha, hc, hμ]
  have hγ_inj : Function.Injective
      (fun t : Fin 3 → ℕ => comb y t) := comb_injective hy
  -- Step 2: vanishing at all lattice points
  have hvan : ∀ T, S ≤ T → ∀ s : Fin 3 → Fin T,
      expPoly c μ (comb y (fun j => (s j : ℕ))) = 0 := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base =>
      intro s
      rw [hFval, hξvan s, map_zero]
    | succ T hST ih =>
      intro s
      set Z : Finset ℂ :=
        Finset.univ.image (fun t : Fin 3 → Fin T => comb y (fun j => (t j : ℕ))) with hZdef
      have hZcard : Z.card = T ^ 3 := by
        have hinjT : Function.Injective (fun t : Fin 3 → Fin T => comb y (fun j => (t j : ℕ))) :=
          fun t t' h => fin_vec_coe_injective (hγ_inj h)
        rw [hZdef, Finset.card_image_of_injective _ hinjT]
        simp
      have hZ : ∀ z ∈ Z, expPoly c μ z = 0 := by
        intro z hz
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
        exact ih t
      have hT1 : (1 : ℝ) ≤ T := by
        have : 1 ≤ T := le_trans hS0 hST
        exact_mod_cast this
      set r : ℝ := 3 * T * Y with hr
      have hr0 : 0 < r := by positivity
      have hZr : ∀ z ∈ Z, ‖z‖ ≤ r := by
        intro z hz
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
        have := norm_comb_le y (fun j => (t j : ℕ)) hyY (N := T) (fun j => (t j).isLt.le)
        simpa [hr] using this
      have hsT : ∀ j, ((s j : ℕ)) ≤ T := fun j => Nat.lt_succ_iff.mp (s j).isLt
      have hζ : ‖comb y (fun j => (s j : ℕ))‖ ≤ r := by
        have := norm_comb_le y (fun j => (s j : ℕ)) hyY (N := T) hsT
        simpa [hr] using this
      set E : ℕ := 6 * L * T with hE
      set β : K := ∑ k, (ξ k : K) * ival d a E (fun i => (k i : ℕ)) (fun j => (s j : ℕ))
        with hβ
      have hwt : ∀ k : Fin 2 → Fin L, wt (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) ≤ E :=
        fun k => wt_le_of_le _ _ (fun i => (k i).isLt.le) hsT
      have hβint : IsIntegral ℤ β := by
        have hmem : β ∈ integralClosure ℤ K := by
          refine Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ ?_ ?_
          · exact (ξ k).2
          · exact ival_integral d hint _ _ _
        exact hmem
      have hβσ : σ β = ((d : ℝ) ^ E : ℝ) * expPoly c μ (comb y (fun j => (s j : ℕ))) := by
        rw [hFval, hβ, map_sum, map_sum, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [ival_eq d a _ _ (hwt k), map_mul, map_mul, map_mul, map_pow, map_natCast]
        push_cast
        ring
      have hβH : house β ≤ (L : ℝ) ^ 2 * Hξ * G ^ E := by
        calc house β ≤ ∑ k : Fin 2 → Fin L,
              house ((ξ k : K) * ival d a E (fun i => (k i : ℕ)) (fun j => (s j : ℕ))) :=
              house_sum_le_sum_house _ _
          _ ≤ ∑ _k : Fin 2 → Fin L, Hξ * G ^ E := by
              refine sum_le_sum fun k _ => (house_mul_le _ _).trans ?_
              exact mul_le_mul (hξb k) (house_ival_le d hd a hA1 hA _ _ (hwt k))
                (house_nonneg _) ((house_nonneg _).trans (hξb k))
          _ = (L : ℝ) ^ 2 * Hξ * G ^ E := by
              rw [sum_const, card_univ, hcard, nsmul_eq_mul]; push_cast; ring
      have hDpos : (0 : ℝ) < (d : ℝ) ^ E := by positivity
      refine expPoly_eq_zero_of_small σ c μ hμB Z hZ hr0 hZr hζ hβint hDpos hβσ hβH ?_
      -- the smallness condition, from the parameter inequality
      have hpT := hpar T hST
      have hdG : (d : ℝ) ^ E ≤ G ^ E :=
        pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hA1) _
      have hHξ0 : 0 ≤ Hξ := le_trans (house_nonneg _) (hξb (fun _ => ⟨0, by positivity⟩))
      rw [hZcard]
      calc (d : ℝ) ^ E * ((∑ k, ‖c k‖) * Real.exp (2 * L * X * (7 * r))) * (1 / 3 : ℝ) ^ (T ^ 3) *
            ((L : ℝ) ^ 2 * Hξ * G ^ E) ^ (h - 1)
          ≤ G ^ E * (((L : ℝ) ^ 2 * Hξ) * Real.exp (2 * L * X * (7 * r))) *
              (1 / 3 : ℝ) ^ (T ^ 3) * ((L : ℝ) ^ 2 * Hξ * G ^ E) ^ (h - 1) := by
            gcongr
        _ < 1 := by
            simpa [hr, hE, hHξ, hGdef, hL, hS, mul_assoc] using hpT
  -- Step 3: `F ≢ 0`
  obtain ⟨k₀, hk₀⟩ : ∃ k, ξ k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hξ0 (funext hcon)
  have hμinj : Function.Injective μ := (comb_injective hx).comp fin_vec_coe_injective
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, expPoly c μ z₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hc0 := congrFun (eq_zero_of_expPoly_eq_zero hμinj hcon) k₀
    simp only [hc, Pi.zero_apply, map_eq_zero_iff σ σ.injective] at hc0
    exact hk₀ (by exact_mod_cast hc0)
  -- Step 4: Schwarz at `z₀` with `T` large
  set P : ℝ := max 1 ((L : ℝ) ^ 2 * Hξ) with hP
  have hP1 : 1 ≤ P := le_max_left _ _
  set f0 : ℝ := ‖expPoly c μ z₀‖ with hf0
  have hf0pos : 0 < f0 := norm_pos_iff.mpr hz₀
  set Qc : ℝ := |Real.log P| + |Real.log f0| + 42 * L * X * Y + ‖z₀‖ + S + 1 with hQc
  obtain ⟨T, hTQ⟩ := exists_nat_gt Qc
  have hQ1 : 1 ≤ Qc := by
    have : 0 ≤ |Real.log P| + |Real.log f0| + 42 * L * X * Y + ‖z₀‖ + S := by positivity
    linarith
  have hTr : (1 : ℝ) ≤ T := by linarith
  have hST : S ≤ T := by
    have : (S : ℝ) < T := by
      have : (S : ℝ) ≤ Qc := by
        have : 0 ≤ |Real.log P| + |Real.log f0| + 42 * L * X * Y + ‖z₀‖ := by positivity
        linarith
      linarith
    exact_mod_cast this.le
  set Z : Finset ℂ :=
    Finset.univ.image (fun t : Fin 3 → Fin T => comb y (fun j => (t j : ℕ))) with hZdef
  have hZcard : Z.card = T ^ 3 := by
    have hinjT : Function.Injective (fun t : Fin 3 → Fin T => comb y (fun j => (t j : ℕ))) :=
      fun t t' h => fin_vec_coe_injective (hγ_inj h)
    rw [hZdef, Finset.card_image_of_injective _ hinjT]
    simp
  have hZ : ∀ z ∈ Z, expPoly c μ z = 0 := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    exact hvan T hST t
  set r : ℝ := 3 * T * Y with hr
  have hr0 : 0 < r := by positivity
  have hZr : ∀ z ∈ Z, ‖z‖ ≤ r := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    have := norm_comb_le y (fun j => (t j : ℕ)) hyY (N := T) (fun j => (t j).isLt.le)
    simpa [hr] using this
  have hz0r : ‖z₀‖ ≤ r := by
    have h1 : ‖z₀‖ ≤ T := by
      have : ‖z₀‖ ≤ Qc := by
        have : 0 ≤ |Real.log P| + |Real.log f0| + 42 * L * X * Y + (S : ℝ) + 1 := by positivity
        linarith
      linarith
    have h2 : (T : ℝ) ≤ 3 * T * Y := by nlinarith
    linarith
  have hcirc : ∀ w : ℂ, ‖w‖ = 7 * r → ‖expPoly c μ w‖ ≤ P * Real.exp (2 * L * X * (7 * r)) := by
    intro w hw
    have := norm_expPoly_le c μ hμB w
    rw [hw] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hcsum.trans (le_max_right _ _))
      (Real.exp_pos _).le)
  have hschw := norm_le_of_zeros (expPoly c μ) (differentiable_expPoly c μ) Z hZ hr0.le
    (by linarith : r < 7 * r) hZr hcirc hz0r
  have h13 : 2 * r / (7 * r - r) = 1 / 3 := by field_simp; ring
  rw [h13, hZcard] at hschw
  -- `(1/3)^{T³} ≤ exp(-T³)` and the exponent is too negative
  have hthird := one_third_pow_le_exp_neg (T ^ 3)
  have hbound : f0 ≤ Real.exp (Real.log P + 42 * L * X * Y * T - (T : ℝ) ^ 3) := by
    calc f0 ≤ P * Real.exp (2 * L * X * (7 * r)) * (1 / 3 : ℝ) ^ (T ^ 3) := hschw
      _ ≤ P * Real.exp (2 * L * X * (7 * r)) * Real.exp (-((T ^ 3 : ℕ) : ℝ)) := by
          gcongr
      _ = Real.exp (Real.log P) * Real.exp (2 * L * X * (7 * r)) *
            Real.exp (-((T ^ 3 : ℕ) : ℝ)) := by
          rw [Real.exp_log (by linarith : (0 : ℝ) < P)]
      _ = Real.exp (Real.log P + 2 * L * X * (7 * r) + -((T ^ 3 : ℕ) : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (Real.log P + 42 * L * X * Y * T - (T : ℝ) ^ 3) := by
          congr 1; rw [hr]; push_cast; ring
  have hexp_lt : Real.log P + 42 * L * X * Y * T - (T : ℝ) ^ 3 < Real.log f0 := by
    have hT3 : (T : ℝ) * T ≤ (T : ℝ) ^ 3 := by nlinarith
    have hTQ' : (T : ℝ) * Qc ≤ T * T := mul_le_mul_of_nonneg_left hTQ.le (by linarith)
    have hlin : Real.log P - Real.log f0 + 42 * L * X * Y * T < (T : ℝ) * Qc := by
      have e1 : Real.log P ≤ |Real.log P| := le_abs_self _
      have e2 : -Real.log f0 ≤ |Real.log f0| := neg_le_abs _
      have e3 : |Real.log P| ≤ T * |Real.log P| := le_mul_of_one_le_left (abs_nonneg _) hTr
      have e4 : |Real.log f0| ≤ T * |Real.log f0| := le_mul_of_one_le_left (abs_nonneg _) hTr
      have e5 : 0 ≤ (T : ℝ) * (‖z₀‖ + S) := by positivity
      have e6 : (T : ℝ) * Qc = T * |Real.log P| + T * |Real.log f0| + 42 * L * X * Y * T +
          T * (‖z₀‖ + S) + T := by rw [hQc]; ring
      linarith
    linarith
  have := hbound.trans_lt (Real.exp_lt_exp.mpr hexp_lt)
  rw [Real.exp_log hf0pos] at this
  exact lt_irrefl _ this

/-- **The six exponentials theorem** (Lang 1966, Ramachandra 1968). -/
theorem six_exponentials : SixExponentials := by
  intro x y hx hy
  by_contra hcon
  push Not at hcon
  -- all six numbers are algebraic
  have halg : ∀ i j, IsAlgebraic ℚ (exp (x i * y j)) := by
    intro i j
    have := hcon i j
    rwa [Transcendental, not_not] at this
  -- the number field they generate
  set Sset : Set ℂ := Set.range (fun p : Fin 2 × Fin 3 => exp (x p.1 * y p.2)) with hSset
  set K := IntermediateField.adjoin ℚ Sset with hK
  have hint' : ∀ z ∈ Sset, IsIntegral ℚ z := by
    rintro z ⟨⟨i, j⟩, rfl⟩
    exact (halg i j).isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hint'
  have : NumberField K := ⟨⟩
  let a : Fin 2 → Fin 3 → K := fun i j =>
    ⟨exp (x i * y j), IntermediateField.subset_adjoin ℚ Sset ⟨(i, j), rfl⟩⟩
  let σ : K →+* ℂ := algebraMap K ℂ
  have ha : ∀ i j, σ (a i j) = exp (x i * y j) := fun i j => rfl
  -- a common denominator
  classical
  obtain ⟨m, hm0, hm⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image (fun p : Fin 2 × Fin 3 => a p.1 p.2))
  set d : ℕ := m.natAbs with hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm0)
  have hdint : ∀ i j, IsIntegral ℤ ((d : K) * a i j) := by
    intro i j
    have hmem := hm (a i j) (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    rw [zsmul_eq_mul] at hmem
    rcases Int.natAbs_eq m with h | h
    · have : (d : K) = (m : K) := by rw [hd, ← Int.cast_natCast, ← h]
      rw [this]; exact hmem
    · have : (d : K) = -(m : K) := by
        rw [hd, ← Int.cast_natCast]
        have h' : (m.natAbs : ℤ) = -m := by omega
        rw [h']; push_cast; ring
      rw [this, neg_mul]; exact hmem.neg
  -- a bound for the houses
  set A : ℝ := 1 + ∑ p : Fin 2 × Fin 3, house (a p.1 p.2) with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ ∑ p : Fin 2 × Fin 3, house (a p.1 p.2) :=
      sum_nonneg fun p _ => house_nonneg _
    linarith
  have hAb : ∀ i j, house (a i j) ≤ A := by
    intro i j
    have := single_le_sum (f := fun p : Fin 2 × Fin 3 => house (a p.1 p.2))
      (fun p _ => house_nonneg _) (Finset.mem_univ (i, j))
    simp only at this
    linarith
  exact six_exp_core σ hx hy a ha d hd1 hdint hA1 hAb

end StrongSix.SixExp

end




end

/- Inlined local module SpectralRank. -/
section



/-! The six-exponentials obstruction to a two-dimensional reciprocal-log span. -/

namespace Erdos269Proof

theorem algebraic_exp_rat_mul {z : ℂ} (hz : IsAlgebraic ℚ (Complex.exp z)) (q : ℚ) :
    IsAlgebraic ℚ (Complex.exp ((q : ℂ) * z)) := by
  apply IsAlgebraic.of_pow q.den_pos
  rw [← Complex.exp_nat_mul]
  have hmul : (q.den : ℂ) * ((q : ℂ) * z) = (q.num : ℂ) * z := by
    rw [← mul_assoc, mul_comm (q.den : ℂ), Rat.cast_def]
    field_simp
  rw [hmul, Complex.exp_int_mul]
  cases q.num with
  | ofNat n => simpa using hz.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hz.pow (n + 1)).inv

theorem algebraic_exp_prime_log (p : ℕ) (hp : p.Prime) :
    IsAlgebraic ℚ (Complex.exp (Real.log p : ℂ)) := by
  rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hp.pos)]
  exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℂ) p

theorem algebraic_exp_rat_prime_combination {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (c : ι → ℚ) :
    IsAlgebraic ℚ (Complex.exp (∑ i, (c i : ℂ) * (Real.log (p i) : ℂ))) := by
  classical
  rw [Complex.exp_sum]
  apply Finset.prod_induction
  · exact fun _ _ ha hb => ha.mul hb
  · exact isAlgebraic_one
  · intro i _
    exact algebraic_exp_rat_mul (algebraic_exp_prime_log (p i) (hp i)) (c i)

theorem reciprocal_relation_mixed_log {ell0 ell1 ell : ℝ} {a b : ℚ}
    (h₀ : ell0 ≠ 0) (h₁ : ell1 ≠ 0) (hell : ell ≠ 0) (ha : a ≠ 0)
    (hrel : ell⁻¹ = (a : ℝ) * ell0⁻¹ + (b : ℝ) * ell1⁻¹) :
    ell1 * (ell / ell0) = (1 / (a : ℝ)) * ell1 - ((b : ℝ) / a) * ell := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  field_simp at hrel ⊢
  nlinarith

theorem four_prime_reciprocals_not_two_span
    (p : Fin 4 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ¬ ∃ a b : Fin 2 → ℚ, ∀ i : Fin 2,
      (Real.log (p ⟨i.val + 2, by omega⟩))⁻¹ =
        (a i : ℝ) * (Real.log (p 0))⁻¹ +
          (b i : ℝ) * (Real.log (p 1))⁻¹ := by
  rintro ⟨a, b, hrel⟩
  let ell : Fin 4 → ℝ := fun i => Real.log (p i)
  have hell (i : Fin 4) : ell i ≠ 0 := by
    dsimp [ell]
    exact ne_of_gt (Real.log_pos (by exact_mod_cast (hp i).one_lt))
  have hli := prime_logs_complex_linearIndependent p hp hinj
  let x : Fin 2 → ℂ := ![(ell 0 : ℂ), (ell 1 : ℂ)]
  let y : Fin 3 → ℂ := ![1, (ell 2 : ℂ) / ell 0, (ell 3 : ℂ) / ell 0]
  have hx : LinearIndependent ℚ x := by
    have hx' := hli.comp (Fin.castLE (show 2 ≤ 4 by omega))
      (Fin.castLE_injective (show 2 ≤ 4 by omega))
    convert hx' using 1
    ext i
    fin_cases i <;> rfl
  have hy : LinearIndependent ℚ y := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hz : (c 0 : ℂ) * ell 0 + (c 1 : ℂ) * ell 2 + (c 2 : ℂ) * ell 3 = 0 := by
      have hc' := congrArg (fun z : ℂ => z * (ell 0 : ℂ)) hc
      simp only [Fin.sum_univ_three, Rat.smul_def] at hc'
      change ((c 0 : ℂ) * 1 + (c 1 : ℂ) * ((ell 2 : ℂ) / ell 0) +
        (c 2 : ℂ) * ((ell 3 : ℂ) / ell 0)) * ell 0 = 0 * ell 0 at hc'
      have hellc : (ell 0 : ℂ) ≠ 0 := by exact_mod_cast hell 0
      field_simp [hellc] at hc'
      linear_combination hc'
    have hzero : ∑ i : Fin 4, (![c 0, 0, c 1, c 2] i) • (Real.log (p i) : ℂ) = 0 := by
      simpa [Fin.sum_univ_four, Rat.smul_def, ell] using hz
    have hz' := Fintype.linearIndependent_iff.mp hli _ hzero
    intro i
    fin_cases i
    · simpa using hz' 0
    · simpa using hz' 2
    · simpa using hz' 3
  have ha (i : Fin 2) : a i ≠ 0 := by
    intro hai
    have hri := hrel i
    rw [hai, Rat.cast_zero, zero_mul, zero_add] at hri
    have hri' : ell 1 = (b i : ℝ) * ell ⟨i.val + 2, by omega⟩ := by
      change (ell ⟨i.val + 2, by omega⟩)⁻¹ = (b i : ℝ) * (ell 1)⁻¹ at hri
      field_simp [hell 1, hell ⟨i.val + 2, by omega⟩] at hri
      nlinarith
    have hc : (b i : ℂ) * (ell ⟨i.val + 2, by omega⟩ : ℂ) - ell 1 = 0 := by
      exact_mod_cast (sub_eq_zero.mpr hri'.symm)
    have hvec : ∑ j : Fin 4,
        ((if j = (⟨i.val + 2, by omega⟩ : Fin 4) then b i else 0) -
          if j = 1 then 1 else 0 : ℚ) • (Real.log (p j) : ℂ) = 0 := by
      fin_cases i <;> simpa [Fin.sum_univ_four, Rat.smul_def, ell,
        sub_eq_add_neg, add_comm] using hc
    have hbad := Fintype.linearIndependent_iff.mp hli _ hvec 1
    fin_cases i <;> norm_num at hbad
  have halg : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j)) := by
    intro i j
    have hmix (k : Fin 2) :
        (ell 1 : ℂ) * ((ell ⟨k.val + 2, by omega⟩ : ℂ) / ell 0) =
          ((1 / a k : ℚ) : ℂ) * ell 1 - ((b k / a k : ℚ) : ℂ) * ell ⟨k.val + 2, by omega⟩ := by
      have h := reciprocal_relation_mixed_log (hell 0) (hell 1)
        (hell ⟨k.val + 2, by omega⟩) (ha k) (hrel k)
      exact_mod_cast h
    fin_cases i <;> fin_cases j
    · simpa [x, y, ell] using algebraic_exp_prime_log (p 0) (hp 0)
    · have hn : (ell 0 : ℂ) ≠ 0 := by exact_mod_cast hell 0
      change IsAlgebraic ℚ (Complex.exp ((ell 0 : ℂ) * ((ell 2 : ℂ) / ell 0)))
      rw [mul_div_cancel₀ _ hn]
      exact algebraic_exp_prime_log (p 2) (hp 2)
    · have hn : (ell 0 : ℂ) ≠ 0 := by exact_mod_cast hell 0
      change IsAlgebraic ℚ (Complex.exp ((ell 0 : ℂ) * ((ell 3 : ℂ) / ell 0)))
      rw [mul_div_cancel₀ _ hn]
      exact algebraic_exp_prime_log (p 3) (hp 3)
    · simpa [x, y, ell] using algebraic_exp_prime_log (p 1) (hp 1)
    · change IsAlgebraic ℚ (Complex.exp ((ell 1 : ℂ) * ((ell 2 : ℂ) / ell 0)))
      have hm2 : (ell 1 : ℂ) * ((ell 2 : ℂ) / ell 0) =
          ((1 / a 0 : ℚ) : ℂ) * ell 1 - ((b 0 / a 0 : ℚ) : ℂ) * ell 2 := by
        simpa using hmix 0
      rw [hm2, Complex.exp_sub, div_eq_mul_inv]
      exact (algebraic_exp_rat_mul (algebraic_exp_prime_log (p 1) (hp 1)) (1 / a 0)).mul
        (algebraic_exp_rat_mul (algebraic_exp_prime_log (p 2) (hp 2)) (b 0 / a 0)).inv
    · change IsAlgebraic ℚ (Complex.exp ((ell 1 : ℂ) * ((ell 3 : ℂ) / ell 0)))
      have hm3 : (ell 1 : ℂ) * ((ell 3 : ℂ) / ell 0) =
          ((1 / a 1 : ℚ) : ℂ) * ell 1 - ((b 1 / a 1 : ℚ) : ℂ) * ell 3 := by
        simpa using hmix 1
      rw [hm3, Complex.exp_sub, div_eq_mul_inv]
      exact (algebraic_exp_rat_mul (algebraic_exp_prime_log (p 1) (hp 1)) (1 / a 1)).mul
        (algebraic_exp_rat_mul (algebraic_exp_prime_log (p 3) (hp 3)) (b 1 / a 1)).inv
  obtain ⟨i, j, hij⟩ := StrongSix.SixExp.six_exponentials x y hx hy
  exact hij (halg i j)

end Erdos269Proof

end

/- Inlined local module SpectralScalePrimes. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Prime-specific rank obstruction and the conditional spectral scale theorem. -/

namespace Erdos269Proof

open Filter

private theorem spectral_prime_reciprocal_pair (p : Fin 4 → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ ![spectralReciprocals p 0, spectralReciprocals p 1] := by
  let e := Fin.castLE (show 2 ≤ 4 by omega)
  have hind : LinearIndependent ℚ ![Real.log (p 0), Real.log (p 1)] := by
    convert (prime_logs_linearIndependent p hp hinj).comp e
      (Fin.castLE_injective (show 2 ≤ 4 by omega)) using 1
    ext i
    fin_cases i <;> rfl
  have hlog (i : Fin 4) : Real.log (p i) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (hp i).one_lt))
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  change (a : ℝ) * (Real.log (p 0))⁻¹ + (b : ℝ) * (Real.log (p 1))⁻¹ = 0 at hab
  have hswap : (b : ℝ) * Real.log (p 0) + (a : ℝ) * Real.log (p 1) = 0 := by
    field_simp [hlog] at hab
    linarith
  have hz := LinearIndependent.pair_iff.mp hind b a (by simpa [Rat.smul_def] using hswap)
  exact ⟨hz.2, hz.1⟩

theorem spectral_prime_annihilator_rank {r : ℕ} (hr : 3 ≤ r) (p : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (htriple : r = 3 → LinearIndependent ℚ (spectralReciprocals p)) :
    Module.finrank ℚ (LinearMap.ker (spectralEval (spectralReciprocals p))) ≤ r - 3 := by
  let E := spectralEval (spectralReciprocals p)
  by_cases hr3 : r = 3
  · have hinjective : Function.Injective E := by
      apply (injective_iff_map_eq_zero E).mpr
      intro a ha
      apply funext
      apply Fintype.linearIndependent_iff.mp (htriple hr3) a
      simpa [E, spectralEval, Rat.smul_def] using ha
    rw [show LinearMap.ker (spectralEval (spectralReciprocals p)) = ⊥ from
      LinearMap.ker_eq_bot.mpr hinjective]
    simp
  have hr4 : 4 ≤ r := by omega
  let e := Fin.castLE hr4
  let p₄ := p ∘ e
  have hp₄ : ∀ i, (p₄ i).Prime := fun i => hp (e i)
  have hinj₄ : Function.Injective p₄ := hinj.comp (Fin.castLE_injective hr4)
  let u (i : Fin 4) : E.range := ⟨spectralReciprocals p₄ i, ⟨Pi.single (e i) 1, by
    simp [E, spectralEval_single, spectralReciprocals, p₄]⟩⟩
  let a : Fin 2 → E.range := ![u 0, u 1]
  have hli : LinearIndependent ℚ a := by
    apply LinearIndependent.pair_iff.mpr
    intro q₀ q₁ h
    apply LinearIndependent.pair_iff.mp (spectral_prime_reciprocal_pair p₄ hp₄ hinj₄) q₀ q₁
    exact congrArg Subtype.val h
  have hdim : 3 ≤ Module.finrank ℚ E.range := by
    by_contra! hrank
    have hge : 2 ≤ Module.finrank ℚ E.range := by simpa using hli.fintype_card_le_finrank
    have heq : Fintype.card (Fin 2) = Module.finrank ℚ E.range := by
      simp only [Fintype.card_fin]
      omega
    have hspan := hli.span_eq_top_of_card_eq_finrank' heq
    have hrepr (i : Fin 2) : ∃ a b : ℚ, spectralReciprocals p₄ ⟨i.val + 2, by omega⟩ =
        (a : ℝ) * spectralReciprocals p₄ 0 + (b : ℝ) * spectralReciprocals p₄ 1 := by
      have hmem : u ⟨i.val + 2, by omega⟩ ∈ Submodule.span ℚ (Set.range a) := by simp [hspan]
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
      refine ⟨b 0, b 1, ?_⟩
      rw [Fin.sum_univ_two] at hb
      have hre := congrArg Subtype.val hb.symm
      simpa [a, u, Rat.smul_def] using hre
    choose b₀ b₁ hb using hrepr
    exact four_prime_reciprocals_not_two_span p₄ hp₄ hinj₄ ⟨b₀, b₁, hb⟩
  have hrank := E.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hrank
  change Module.finrank ℚ E.ker ≤ r - 3
  omega

/-- Spectral preparation for independent reciprocal triples and all larger prime sets. -/
theorem prime_spectral_frequently_plateau {r : ℕ} (hr : 3 ≤ r) (p : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (htriple : r = 3 → LinearIndependent ℚ (spectralReciprocals p))
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ)
    (hsep : TwoCoordinateSeparation (spectralReciprocals p) c κ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ height : ℕ → ℝ,
      StrictMono height → 0 < height 0 → height (r - 1) ≤ h₀ →
      ∃ (i : Fin (r - 1)) (τ ℓ : ℝ),
        ℓ = spectralGridHalfWidth r ∧ 1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
        ∃ᶠ n : ℕ in atTop,
          let X := spectralDyadic n
          let v := spectralReciprocals p
          let K := spectralSpan v (X ^ height i) (X ^ (-(τ + ℓ)))
          K = spectralSpan v (X ^ height (i + 1)) (X ^ (-(τ - ℓ))) ∧
            Module.finrank ℚ K ≤ r - 3 :=
  spectral_frequently_plateau hr (spectralReciprocals p)
    (spectral_prime_annihilator_rank hr p hp hinj htriple) hc hκ hsep

end Erdos269Proof


end

/- Inlined local module SpectralHeightLadder. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Reserve every lower spectral height before the dyadic plateau selects a pair. -/

namespace Erdos269Proof

noncomputable def decreasingSpectralHeights (top : ℝ) (cap : ℝ → ℝ) : ℕ → ℝ
  | 0 => top
  | k + 1 =>
      min (decreasingSpectralHeights top cap k / 2) (cap (decreasingSpectralHeights top cap k) / 2)

theorem exists_reserved_spectral_height_ladder (m : ℕ) {top : ℝ} (htop : 0 < top)
    (cap : ℝ → ℝ) (hcap : ∀ x > 0, 0 < cap x) :
    ∃ height : ℕ → ℝ, StrictMono height ∧ 0 < height 0 ∧ height m = top ∧
      ∀ i < m, height i ≤ cap (height (i + 1)) := by
  let d := decreasingSpectralHeights top cap
  have hd₀ : d 0 = top := rfl
  have hd (k : ℕ) : d (k + 1) = min (d k / 2) (cap (d k) / 2) := rfl
  have hpos : ∀ k, 0 < d k := by
    intro k
    induction k with
    | zero => simpa only [hd₀] using htop
    | succ k ih =>
      rw [hd]
      exact lt_min (half_pos ih) (half_pos (hcap _ ih))
  have hstep (k : ℕ) : d (k + 1) < d k := by
    rw [hd]
    exact (min_le_left _ _).trans_lt (half_lt_self (hpos _))
  have hdCap (k : ℕ) : d (k + 1) ≤ cap (d k) := by
    rw [hd]
    exact (min_le_right _ _).trans (half_lt_self (hcap _ (hpos _))).le
  let height (i : ℕ) : ℝ := if i ≤ m then d (m - i) else top + (i - m : ℕ)
  have hfirst {i : ℕ} (hi : i ≤ m) : height i = d (m - i) := ite_eq_left hi
  have hlast {i : ℕ} (hi : m ≤ i) : height i = top + (i - m : ℕ) := by
    rcases hi.eq_or_lt with rfl | hi
    · simp [height, hd₀]
    · exact ite_eq_right (not_le_of_gt hi)
  refine ⟨height, strictMono_nat_of_lt_succ ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < m
    · rw [hfirst hi.le, hfirst (by omega : i + 1 ≤ m), show m - i = (m - (i + 1)) + 1 by omega]
      exact hstep _
    · have him := le_of_not_gt hi
      rw [hlast him, hlast (by omega : m ≤ i + 1)]
      have hiCast : ((i - m : ℕ) : ℝ) < ((i + 1 - m : ℕ) : ℝ) := by
        exact_mod_cast (show i - m < i + 1 - m by omega)
      linarith only [hiCast]
  · rw [hfirst (Nat.zero_le m)]
    exact hpos _
  · rw [hfirst (i := m) le_rfl, Nat.sub_self, hd₀]
  · intro i hi
    rw [hfirst hi.le, hfirst (by omega : i + 1 ≤ m), show m - i = (m - (i + 1)) + 1 by omega]
    exact hdCap _

end Erdos269Proof

end

/- Inlined local module SpectralFiniteGrid. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The plateau center is chosen from a fixed finite grid of possible values. -/

namespace Erdos269Proof

open Filter

noncomputable def spectralGridEdge (r j : ℕ) : ℝ :=
  1 / 4 + j / (2 * ((r * r + 1 : ℕ) : ℝ))

noncomputable def spectralGridCenter (r : ℕ) (j : Fin (r * r + 1)) : ℝ :=
  (spectralGridEdge r j + spectralGridEdge r (j.val + 1)) / 2

theorem spectralGridCenter_endpoints (r : ℕ) (j : Fin (r * r + 1)) :
    spectralGridCenter r j - spectralGridHalfWidth r = spectralGridEdge r j ∧
    spectralGridCenter r j + spectralGridHalfWidth r = spectralGridEdge r (j.val + 1) := by
  have hDen : (((r * r + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  constructor <;>
    dsimp only [spectralGridCenter, spectralGridEdge, spectralGridHalfWidth] <;>
    push_cast <;> field_simp <;> ring

theorem spectralGridCenter_bounds (r : ℕ) (j : Fin (r * r + 1)) :
    1 / 4 ≤ spectralGridCenter r j - spectralGridHalfWidth r ∧
      spectralGridCenter r j + spectralGridHalfWidth r ≤ 3 / 4 := by
  obtain ⟨hlo, hhi⟩ := spectralGridCenter_endpoints r j
  rw [hlo, hhi]
  constructor
  · unfold spectralGridEdge
    apply le_add_of_nonneg_right
    positivity
  · let N : ℝ := (r * r + 1 : ℕ)
    have hN : 0 < 2 * N := by dsimp only [N]; positivity
    have hj : ((j.val + 1 : ℕ) : ℝ) ≤ N := by
      dsimp only [N]
      exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have h : ((j.val + 1 : ℕ) : ℝ) / (2 * N) ≤ 1 / 2 :=
      (div_le_iff₀ hN).mpr (by linarith)
    change 1 / 4 + ((j.val + 1 : ℕ) : ℝ) / (2 * N) ≤ 3 / 4
    linarith

theorem spectral_frequently_plateau_on_grid {r : ℕ} (hr : 3 ≤ r) (v : Fin r → ℝ)
    (hnull : Module.finrank ℚ (LinearMap.ker (spectralEval v)) ≤ r - 3)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) (hsep : TwoCoordinateSeparation v c κ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ height : ℕ → ℝ,
      StrictMono height → 0 < height 0 → height (r - 1) ≤ h₀ →
      ∃ (i : Fin (r - 1)) (j : Fin (r * r + 1)),
        ∃ᶠ n : ℕ in atTop,
          let X := spectralDyadic n
          let τ := spectralGridCenter r j
          let ℓ := spectralGridHalfWidth r
          let K := spectralSpan v (X ^ height i) (X ^ (-(τ + ℓ)))
          K = spectralSpan v (X ^ height (i + 1)) (X ^ (-(τ - ℓ))) ∧
            Module.finrank ℚ K ≤ r - 3 := by
  obtain ⟨h₀, h₀pos, h₀freq⟩ := spectral_frequently_low_rank hr v hnull hc hκ hsep
  refine ⟨h₀, h₀pos, fun height hmono hpos hmax => ?_⟩
  have hfreq := h₀freq (height (r - 1)) (hpos.trans_le (hmono.monotone (Nat.zero_le _))) hmax
  have hex := hfreq.mono fun n hn =>
    spectral_select_grid hr v height hmono.monotone (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hn
  obtain ⟨i, hex'⟩ := Filter.frequently_exists.mp hex
  obtain ⟨j, hj⟩ := Filter.frequently_exists.mp hex'
  obtain ⟨hlo, hhi⟩ := spectralGridCenter_endpoints r j
  refine ⟨i, j, hj.mono ?_⟩
  intro n hn
  change spectralSpan v (spectralDyadic n ^ height i) (spectralDyadic n ^ (-spectralGridEdge r (j.val + 1))) =
      spectralSpan v (spectralDyadic n ^ height (i + 1)) (spectralDyadic n ^ (-spectralGridEdge r j)) ∧
    Module.finrank ℚ (spectralSpan v (spectralDyadic n ^ height i)
      (spectralDyadic n ^ (-spectralGridEdge r (j.val + 1)))) ≤ r - 3 at hn
  dsimp only
  rwa [hlo, hhi]

end Erdos269Proof

end
