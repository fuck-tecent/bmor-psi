import Conjectures.Legendre.RichertWeightFloor.ProfileCenter

section SieveRectanglePart

open Finset Filter Set MeasureTheory
open scoped Topology

namespace LegendreFloor.Sieve

noncomputable section

/-- One split works throughout the remaining rectangle of additional exponent mass. -/
def Rectangle {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ℝ) (A B : ℝ) : Prop :=
  ∃ s : Finset ι, ∀ a ∈ Icc (0 : ℝ) A, ∀ b ∈ Icc (0 : ℝ) B,
    StrictExpo ((∑ i ∈ s, P i) + a) ((∑ i ∈ sᶜ, P i) + b)

theorem Rectangle.openCover {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {A B R : ℝ}
    (h : Rectangle P A B) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : R ≤ max A B) : OpenCover P R := by
  obtain ⟨s, hs⟩ := h
  intro r hr hrR
  rcases le_max_iff.mp (hrR.trans hR) with hra | hrb
  · exact ⟨s, true, hs r ⟨hr, hra⟩ 0 ⟨le_rfl, hB⟩⟩
  · exact ⟨s, false, hs 0 ⟨le_rfl, hA⟩ r ⟨hr, hrb⟩⟩

private def rectangleSplit {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (left : Bool) :
    Finset (Option ι) := by
  classical
  exact Finset.univ.filter (fun i => match i with
    | none => left = true
    | some j => j ∈ s)

private theorem rectangleSplit_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → ℝ) (s : Finset ι) (left : Bool) (x : ℝ) :
    ∑ i ∈ rectangleSplit s left, addPrime P x i = (∑ i ∈ s, P i) + if left then x else 0 := by
  classical
  unfold rectangleSplit
  rw [Finset.sum_filter, Fintype.sum_option]
  simp only [addPrime]
  rw [add_comm]
  congr 1
  let F : ι → ℝ := fun i => if i ∈ s then P i else 0
  have h := Finset.sum_subset (f := F) (Finset.subset_univ s)
    (fun i _ hi => by simp [F, hi])
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h.symm.trans ?_)
  · simp [F]
  · exact Finset.sum_congr rfl fun i hi => by simp [F, hi]
  · split_ifs <;> rfl

private theorem rectangleSplit_compl_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → ℝ) (s : Finset ι) (left : Bool) (x : ℝ) :
    ∑ i ∈ (rectangleSplit s left)ᶜ, addPrime P x i = (∑ i ∈ sᶜ, P i) + if left then 0 else x := by
  have h := Finset.sum_compl_add_sum (rectangleSplit s left) (addPrime P x)
  rw [rectangleSplit_sum, Fintype.sum_option] at h
  have h' := Finset.sum_compl_add_sum s P
  change _ + _ = x + ∑ i, P i at h
  cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> linarith

/-- If the next factor fits in either column, add it there and preserve the box condition. -/
theorem Rectangle.child {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {A B x : ℝ}
    (h : Rectangle P A B) (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hxm : x ≤ max A B) :
    ∃ A' B', 0 ≤ A' ∧ 0 ≤ B' ∧ A' + B' = A + B - x ∧ Rectangle (addPrime P x) A' B' := by
  obtain ⟨s, hs⟩ := h
  rcases le_max_iff.mp hxm with hxa | hxb
  · refine ⟨A-x, B, sub_nonneg.mpr hxa, hB, by ring, rectangleSplit s true, ?_⟩
    intro a ha b hb
    rw [rectangleSplit_sum, rectangleSplit_compl_sum]
    simpa only [ite_true, add_zero, add_assoc] using hs (x+a) ⟨by linarith [ha.1], by linarith [ha.2]⟩ b hb
  · refine ⟨A, B-x, hA, sub_nonneg.mpr hxb, by ring, rectangleSplit s false, ?_⟩
    intro a ha b hb
    rw [rectangleSplit_sum, rectangleSplit_compl_sum]
    simpa only [Bool.false_eq_true, ite_false, add_zero, add_assoc] using
      hs a ha (x+b) ⟨by linarith [hb.1], by linarith [hb.2]⟩

private theorem rectangle_lower_zero {ι : Type} [Fintype ι] (P : ι → ℝ) (z : ℝ) : Bound P z (-1) 0 := by
  intro ε hε
  refine ⟨1, one_pos, fun f hf a _ => ?_⟩
  obtain ⟨c, hc, hF⟩ := hf
  filter_upwards [hF, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  have hT : 0 ≤ ∏ i, mass n (f n i) := (hc.trans_le hn.2).le
  have hL : 0 ≤ L n := Real.log_nonneg (x_gt hn₂).le
  have hs : 0 ≤ sift n ⌈X n ^ a⌉₊ (∏ i, f n i) :=
    (positive_prod fun i => (hn.1 i).1).sift_nonneg _ _
  have hscore : 0 ≤ score n (f n) a := by unfold score; positivity
  linarith

private theorem rectangle_leaf {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {D z σ : ℝ}
    (hP : ∀ i, 0 < P i) (hc : OpenCover P D) (hD : 0 < D) (hz : 0 < z)
    (hs : σ = 1 ∨ σ = -1) : Bound P z σ (signedMain σ D z) := by
  by_cases h : 2*z ≤ D
  · exact bound_signed_leaf hs hP hc hz h
  rcases hs with rfl | rfl
  · have hhalf : 0 < D/2 := by positivity
    have hbase := bound_signed_leaf (Or.inl rfl) hP hc hhalf (by linarith : 2*(D/2) ≤ D)
    rw [signedMain_upper, upperMain_initial hhalf hD (by linarith)] at hbase
    rw [signedMain_upper, upperMain_initial hz hD (by linarith)]
    exact hbase.raise (by linarith)
  · rw [signedMain_lower, lowerMain_initial hz (by linarith), neg_zero]
    exact rectangle_lower_zero P z

private theorem rectangle_gap_square {s : ℝ} (hs : 5 ≤ s) : s ^ 2 * profileGap s ≤ 1 := by
  have h1 : s * profileGap s ≤ profileGap (s-1) :=
    (mul_le_mul_of_nonneg_right (by linarith : s ≤ 2*s-3) (profile_gap_pos (by linarith)).le).trans
      (profile_gap_step (by linarith : 3 ≤ s))
  have h2 : s * profileGap (s-1) ≤ profileGap (s-2) :=
    (mul_le_mul_of_nonneg_right (by linarith : s ≤ 2*(s-1)-3) (profile_gap_pos (by linarith)).le).trans
      (by simpa only [show s-1-1 = s-2 by ring] using profile_gap_step (by linarith : 3 ≤ s-1))
  have h3 : profileGap (s-2) ≤ 1 :=
    (antitoneOn_profileGap (by norm_num : (2:ℝ) ∈ Set.Ioi 0)
      (show s-2 ∈ Set.Ioi (0 : ℝ) by change 0 < s-2; linarith) (by linarith)).trans_eq
        (profile_gap_initial (by norm_num) le_rfl)
  rw [pow_two, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (h2.trans h3)

private theorem rectangle_start_price {ρ D a σ : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hsmall : 5*a ≤ ρ) (hD : ρ ≤ D) :
    signedMain σ ρ a ≤ signedMain σ D a + (2*a/ρ^3)*a := by
  have hsq := rectangle_gap_square ((le_div_iff₀ ha).mpr hsmall)
  have hcost : 2 / ρ * profileGap (ρ/a) ≤ (2*a/ρ^3)*a := by
    have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*a^2/ρ^3 by positivity)
    convert h using 1 <;> field_simp
  exact (signedMain_le_gap ha hρ hD).trans (add_le_add_right hcost _)

private theorem rectangle_integral_linear {a z c : ℝ} (ha : 0 < a) (haz : a ≤ z) :
    IntervalIntegrable (fun x : ℝ => (c*x) / x) volume a z ∧
      (∫ x in a..z, (c*x)/x) = c*(z-a) := by
  have hEq (x : ℝ) (hx : x ∈ uIcc a z) : (c*x)/x = c := by
    rw [uIcc_of_le haz] at hx
    exact mul_div_cancel_right₀ c (ha.trans_le hx.1).ne'
  have hi : IntervalIntegrable (fun _ : ℝ => c) volume a z := continuous_const.intervalIntegrable _ _
  refine ⟨hi.congr ?_, ?_⟩
  · intro x hx
    exact (hEq x (Set.uIoc_subset_uIcc hx)).symm
  · rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private theorem rectangle_approx {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (has : 5*a ≤ ρ) (N : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ (P : ι → ℝ) (A B D z σ : ℝ),
      (∀ i, 0 < P i) → 0 ≤ A → 0 ≤ B → Rectangle P A B → 0 < D → D + ρ ≤ A+B →
      D ≤ (N : ℝ)*a → a ≤ z → z < 1 → (σ = 1 ∨ σ = -1) →
      Bound P z σ (signedMain σ D z + (2*a/ρ^3)*z) := by
  induction N with
  | zero =>
    intro ι _ _ P A B D z σ hP hA hB hRect hD hsum hN haz hz hs
    norm_num at hN
    linarith
  | succ N ih =>
    intro ι _ _ P A B D z σ hP hA hB hRect hD hsum hN haz hz hs
    have hz0 := ha.trans_le haz
    have hmax : (A+B)/2 ≤ max A B := by linarith [le_max_left A B, le_max_right A B]
    have hc : 0 ≤ 2*a/ρ^3 := by positivity
    by_cases hDt : D ≤ ρ
    · have hcov := hRect.openCover hA hB (show D ≤ max A B by linarith)
      exact (rectangle_leaf hP hcov hD hz0 hs).mono (le_add_of_nonneg_right (mul_nonneg hc hz0.le))
    have hρD : ρ ≤ D := (lt_of_not_ge hDt).le
    have hloc : OpenCover P ρ := hRect.openCover hA hB (by linarith)
    have hshift (w : ℝ) (haw : a ≤ w) (hwz : w ≤ z) (hwD : 2*w ≤ D) :
        Bound P w σ (signedMain σ D w + (2*a/ρ^3)*w) := by
      have hb := (bound_signed_leaf hs hP hloc ha (by linarith : 2*a ≤ ρ)).mono
        (rectangle_start_price hρ ha has hρD (σ := σ))
      have hflip : -σ = 1 ∨ -σ = -1 := by rcases hs with rfl | rfl <;> norm_num
      have hchild (x : ℝ) (hx : x ∈ Icc a w) :
          Bound (addPrime P x) x (-σ) (signedMain (-σ) (D-x) x + (2*a/ρ^3)*x) := by
        have hx₀ := ha.trans_le hx.1
        have hxz := hx.2.trans hwz
        have hxD : 0 < D-x := by linarith [hx.2]
        obtain ⟨A', B', hA', hB', hsum', hrect'⟩ :=
          hRect.child hA hB hx₀.le (show x ≤ max A B by linarith [hx.2])
        have ht : ∀ i, 0 < addPrime P x i := by
          intro i
          cases i with
          | none => exact hx₀
          | some i => exact hP i
        refine ih (Option ι) (addPrime P x) A' B' (D-x) x (-σ) ht hA' hB' hrect' hxD
          (by linarith) ?_ hx.1 (hxz.trans_lt hz) hflip
        push_cast at hN
        linarith [hx.1]
      obtain ⟨hInt, hIntEq⟩ := rectangle_integral_linear (c := 2*a/ρ^3) ha haw
      have hb := bound_signed_shift hs ha haw (hwz.trans_lt hz) hwD hb hchild hInt
      rw [hIntEq] at hb
      apply hb.mono
      linarith only
    rcases hs with rfl | rfl
    · let w := min z (D/3)
      have hwz : w ≤ z := min_le_left _ _
      have hw₀ : 0 < w := lt_min hz0 (by positivity)
      have haw : a ≤ w := le_min haz (by linarith)
      have hwD : 2*w ≤ D := by linarith [show w ≤ D/3 from min_le_right _ _]
      have hmain : upperMain D w = upperMain D z := by
        rcases le_total z (D/3) with he | he
        · simp only [w, min_eq_left he]
        · rw [show w = D/3 from min_eq_right he, upperMain_initial (by positivity) hD (by linarith),
            upperMain_initial hz0 hD (by linarith)]
      rw [signedMain_upper]
      have he := (hshift w haw hwz hwD).raise hwz
      rw [signedMain_upper, hmain] at he
      exact he.mono (add_le_add_right (mul_le_mul_of_nonneg_left hwz hc) _)
    · by_cases hle : 2*z ≤ D
      · exact hshift z haz le_rfl hle
      rw [signedMain_lower, lowerMain_initial hz0 (by linarith), neg_zero]
      exact (rectangle_lower_zero P z).mono (by positivity)

/-- A strict capacity reserve suffices to attain the full linear-sieve profile. -/
theorem Rectangle.bound {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {A B D z σ : ℝ}
    (h : Rectangle P A B) (hP : ∀ i, 0 < P i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 < D) (hDsum : D < A+B) (hz : 0 < z) (hz₁ : z < 1) (hs : σ = 1 ∨ σ = -1) :
    Bound P z σ (signedMain σ D z) := by
  apply Bound.of_relax
  intro ε hε
  let ρ := A+B-D
  have hρ : 0 < ρ := sub_pos.mpr hDsum
  let a := min (min z (ρ/5)) (ε*ρ^3/(2*z))
  have ha : 0 < a := by unfold a; positivity
  have haz : a ≤ z := (min_le_left _ _).trans (min_le_left _ _)
  have has : 5*a ≤ ρ := by linarith [show a ≤ ρ/5 from (min_le_left _ _).trans (min_le_right _ _)]
  have hsmall : (2*a/ρ^3)*z ≤ ε := by
    have h := (le_div_iff₀ (show 0 < 2*z by positivity)).mp (min_le_right (min z (ρ/5)) (ε*ρ^3/(2*z)))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [h]
  let N := ⌈D/a⌉₊
  have hN : D ≤ (N : ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  exact (rectangle_approx hρ ha has N ι P A B D z σ hP hA hB h hD (by dsimp [ρ]; linarith)
    hN haz hz₁ hs).mono (add_le_add_right hsmall _)

/-- Continuity in the remaining level closes the capacity bound. -/
theorem Rectangle.bound_le {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {A B D z σ : ℝ}
    (h : Rectangle P A B) (hP : ∀ i, 0 < P i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 < D) (hDsum : D ≤ A+B) (hz : 0 < z) (hz₁ : z < 1) (hs : σ = 1 ∨ σ = -1) :
    Bound P z σ (signedMain σ D z) := by
  apply Bound.of_relax
  intro ε hε
  have hc : ContinuousAt (fun r => signedMain σ r z) D := by
    rcases hs with rfl | rfl
    · simpa only [signedMain_upper, id_eq] using upperMain_continuousAt continuousAt_id continuousAt_const hD hz
    · simp only [signedMain_lower]
      exact ContinuousAt.neg (show ContinuousAt (fun r : ℝ => lowerMain r z) _ from
        lowerMain_continuousAt continuousAt_id continuousAt_const hD hz)
  obtain ⟨η, hη, hh⟩ := Metric.continuousAt_iff.mp hc ε hε
  let d := D - min (D/2) (η/2)
  have hd : 0 < d := by dsimp [d]; linarith [min_le_left (D/2) (η/2)]
  have hdD : d < D := by dsimp [d]; linarith [lt_min (half_pos hD) (half_pos hη)]
  have hdist : dist d D < η := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hdD.le)]
    dsimp [d]
    linarith [min_le_right (D/2) (η/2)]
  apply (h.bound hP hA hB hd (hdD.trans_le hDsum) hz hz₁ hs).mono
  have hb := hh hdist
  rw [Real.dist_eq, abs_lt] at hb
  linarith [hb.2]

theorem Rectangle.bound_full {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {A B z σ : ℝ}
    (h : Rectangle P A B) (hP : ∀ i, 0 < P i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 < A+B) (hz : 0 < z) (hz₁ : z < 1) (hs : σ = 1 ∨ σ = -1) :
    Bound P z σ (signedMain σ (A+B) z) :=
  h.bound_le hP hA hB hD le_rfl hz hz₁ hs

/-- When the two capacities are given with open right endpoints, shrink them before
building the closed rectangle. Continuity restores the original level. -/
theorem bound_of_open_rectangle {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {A B z σ : ℝ}
    (s : Finset ι)
    (h : ∀ a ∈ Ico (0 : ℝ) A, ∀ b ∈ Ico (0 : ℝ) B,
      StrictExpo ((∑ i ∈ s, P i) + a) ((∑ i ∈ sᶜ, P i) + b))
    (hP : ∀ i, 0 < P i) (hA : 0 < A) (hB : 0 < B)
    (hz : 0 < z) (hz₁ : z < 1) (hs : σ = 1 ∨ σ = -1) :
    Bound P z σ (signedMain σ (A+B) z) := by
  apply Bound.of_relax
  intro ε hε
  have hD : 0 < A+B := by positivity
  have hc : ContinuousAt (fun r => signedMain σ r z) (A+B) := by
    rcases hs with rfl | rfl
    · simpa only [signedMain_upper, id_eq] using upperMain_continuousAt continuousAt_id continuousAt_const hD hz
    · simp only [signedMain_lower]
      exact ContinuousAt.neg (show ContinuousAt (fun r : ℝ => lowerMain r z) _ from
        lowerMain_continuousAt continuousAt_id continuousAt_const hD hz)
  obtain ⟨η, hη, hh⟩ := Metric.continuousAt_iff.mp hc ε hε
  let δ := min (min (A/2) (B/2)) (η/4)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hA) (half_pos hB)) (by positivity)
  have hδA : δ ≤ A/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδB : δ ≤ B/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδl : δ ≤ η/4 := min_le_right _ _
  have hrect : Rectangle P (A-δ) (B-δ) := by
    refine ⟨s, fun a ha b hb => h a ⟨ha.1, ?_⟩ b ⟨hb.1, ?_⟩⟩
    · linarith [ha.2]
    · linarith [hb.2]
  have hdist : dist (A-δ + (B-δ)) (A+B) < η := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hb := hh hdist
  rw [Real.dist_eq, abs_lt] at hb
  exact (hrect.bound_full hP (by linarith) (by linarith) (by linarith) hz hz₁ hs).mono (by linarith [hb.2])

end
end LegendreFloor.Sieve

end SieveRectanglePart

section RegionPart

open Finset Set

namespace LegendreFloor.Sieve

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : ι → ℝ} {R m n : ℝ}

def Ready (P : ι → ℝ) (R : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → z < 1 → 2*z ≤ R → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    Bound P z σ (signedMain σ R z)

theorem ready_of_open_rectangle (s : Finset ι) {A B : ℝ}
    (hm : ∑ i ∈ s, P i = m) (hn : ∑ i ∈ sᶜ, P i = n)
    (hP : ∀ i, 0 < P i) (hA : 0 < A) (hB : 0 < B) (hR : R ≤ A+B)
    (h : ∀ a ∈ Ico (0 : ℝ) A, ∀ b ∈ Ico (0 : ℝ) B, StrictExpo (m+a) (n+b)) :
    Ready P R := by
  intro z hz hz₁ hzR σ hs
  have hh := bound_of_open_rectangle (P := P) s (A := A) (B := B)
    (by simpa only [hm,hn] using h) hP hA hB hz hz₁ hs
  apply hh.mono
  have hR₀ : 0 < R := by linarith
  rcases hs with rfl | rfl
  · simp only [signedMain_upper]
    exact upperMain_level_anti hz hR₀ hR
  · simp only [signedMain_lower]
    exact neg_le_neg (lowerMain_level_mono hz hR₀ hR)

theorem ready_of_rectangle (s : Finset ι) {A B : ℝ}
    (hm : ∑ i ∈ s, P i = m) (hn : ∑ i ∈ sᶜ, P i = n)
    (hP : ∀ i, 0 < P i) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : R ≤ A+B)
    (h : ∀ a ∈ Icc (0 : ℝ) A, ∀ b ∈ Icc (0 : ℝ) B, StrictExpo (m+a) (n+b)) :
    Ready P R := by
  intro z hz hz₁ hzR σ hs
  have hr : Rectangle P A B := ⟨s, by simpa only [hm,hn] using h⟩
  exact hr.bound_le hP hA hB (by linarith) hR hz hz₁ hs

/-- A rectangular range of admissible exponents yields their full remaining level. -/
theorem ready_rect (s : Finset ι) {N : ℝ}
    (hm : ∑ i ∈ s, P i = m) (hn : ∑ i ∈ sᶜ, P i = n) (hP : ∀ i, 0 < P i)
    (hExpo : ∀ u v : ℝ, u < 1/2 → v < N → StrictExpo u v)
    (hm₀ : m < 1/2) (hn₀ : n < N) (hR : R ≤ 1/2-m + (N-n)) : Ready P R := by
  refine ready_of_open_rectangle s hm hn hP (sub_pos.mpr hm₀) (sub_pos.mpr hn₀) hR ?_
  intro a ha b hb
  exact hExpo _ _ (by linarith [ha.2]) (by linarith [hb.2])

theorem ready_il (s : Finset ι)
    (hm : ∑ i ∈ s, P i = m) (hn : ∑ i ∈ sᶜ, P i = n) (hP : ∀ i, 0 < P i)
    (hIL : ∀ u v : ℝ, u < 1/2 → v < 1/6 → StrictExpo u v)
    (hm₀ : m < 1/2) (hn₀ : n < 1/6) (hR : R ≤ 1/2-m + (1/6-n)) : Ready P R :=
  ready_rect s hm hn hP hIL hm₀ hn₀ hR

theorem ready_cauchy (s : Finset ι)
    (hm : ∑ i ∈ s, P i = m) (hn : ∑ i ∈ sᶜ, P i = n) (hP : ∀ i, 0 < P i)
    (_hm₀ : m < 1/2) (hn₀ : n < 22/100) (_hs : m+2*n < 3/4)
    (hRm : R < 1/2-m) (hRs : R < 3/4-m-2*n) : Ready P R := by
  intro z hz hz₁ hzR σ hσ
  have hr : 0 < R := by linarith
  refine ready_of_rectangle (A := R) (B := 0) s hm hn hP hr.le le_rfl (by linarith)
    (fun a ha b hb => ?_) z hz hz₁ hzR σ hσ
  have hb₀ : b = 0 := le_antisymm hb.2 hb.1
  refine ⟨by linarith only [ha.2, hRm], by linarith, Or.inr (Or.inl ?_)⟩
  linarith only [ha.2, hb₀, hRs]

theorem ready_four (s : Finset ι)
    (hm : ∑ i ∈ s, P i = m) (hn : ∑ i ∈ sᶜ, P i = n) (hP : ∀ i, 0 < P i)
    (hm₀ : m < 1/2) (_hn₀ : n < 22/100) (hs : 14 < 29*m+2*n)
    (hn₁ : n < (20*m-7)/16) (hR : R ≤ 1/2-m + ((20*m-7)/16-n)) : Ready P R := by
  refine ready_of_open_rectangle s hm hn hP (sub_pos.mpr hm₀) (sub_pos.mpr hn₁) hR ?_
  intro a ha b hb
  refine ⟨by linarith [ha.2], by linarith only [hb.2,hm₀],
    Or.inr (Or.inr ⟨4, Or.inl rfl, ?_⟩)⟩
  rw [strictGoodOrder_four]
  constructor <;> linarith [ha.1,hb.1,hb.2]

theorem ready_five (s : Finset ι)
    (hm : ∑ i ∈ s, P i = m) (hn : ∑ i ∈ sᶜ, P i = n) (hP : ∀ i, 0 < P i)
    (hm₀ : m < 1/2) (_hn₀ : n < 22/100) (hs : 63 < 125*m+10*n)
    (hn₁ : n < (50*m-21)/20) (hR : R ≤ 1/2-m + ((50*m-21)/20-n)) : Ready P R := by
  refine ready_of_open_rectangle s hm hn hP (sub_pos.mpr hm₀) (sub_pos.mpr hn₁) hR ?_
  intro a ha b hb
  refine ⟨by linarith [ha.2], by linarith only [hb.2,hm₀],
    Or.inr (Or.inr ⟨5, Or.inr rfl, ?_⟩)⟩
  rw [strictGoodOrder_five]
  constructor <;> linarith [ha.1,hb.1,hb.2]

def InColumnBox (ml mh nl nh m n : ℝ) : Prop :=
  ml ≤ m ∧ m < mh ∧ nl ≤ n ∧ n ≤ nh

/-- The four level bounds can be checked on column interval endpoints. -/
def RegionCheck (N ml mh nl nh R : ℝ) : Prop :=
  mh ≤ 1/2 ∧
    ((nh < N ∧ R ≤ 1/2-mh + (N-nh)) ∨
      (nh < 22/100 ∧ R ≤ 1/2-mh ∧ R ≤ 3/4-mh-2*nh) ∨
      (nh < 22/100 ∧ 14 < 29*ml+2*nl ∧ nh < (20*ml-7)/16 ∧
        R ≤ 1/2-mh + ((20*ml-7)/16-nh)) ∨
      (nh < 22/100 ∧ 63 < 125*ml+10*nl ∧ nh < (50*ml-21)/20 ∧
        R ≤ 1/2-mh + ((50*ml-21)/20-nh)))

theorem ready_of_region_check (s : Finset ι) {N ml mh nl nh : ℝ}
    (hm : ∑ i ∈ s, P i = m) (hn : ∑ i ∈ sᶜ, P i = n) (hP : ∀ i, 0 < P i)
    (hExpo : ∀ u v : ℝ, u < 1/2 → v < N → StrictExpo u v)
    (h : InColumnBox ml mh nl nh m n) (hc : RegionCheck N ml mh nl nh R) : Ready P R := by
  obtain ⟨hml,hmh,hnlo,hnh⟩ := h
  have hm₀ := hmh.trans_le hc.1
  rcases hc.2 with ⟨hN,hR⟩ | ⟨hN,hmR,hnR⟩ | ⟨hN,h4,h4n,h4R⟩ | ⟨hN,h5,h5n,h5R⟩
  · exact ready_rect s hm hn hP hExpo hm₀ (hnh.trans_lt hN) (by linarith)
  · intro z hz hz₁ hzR σ hσ
    have hready := ready_cauchy (R := R) s hm hn hP hm₀ (hnh.trans_lt hN)
      (by linarith) (by linarith) (by linarith)
    exact hready z hz hz₁ hzR σ hσ
  · exact ready_four s hm hn hP hm₀ (hnh.trans_lt hN) (by linarith) (by linarith) (by linarith)
  · exact ready_five s hm hn hP hm₀ (hnh.trans_lt hN) (by linarith) (by linarith) (by linarith)

end
end LegendreFloor.Sieve

end RegionPart

section RegionGridPart

open Finset Set

namespace LegendreFloor.Sieve

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ}

def readyCell (K i j r : ℕ) : Bool :=
  decide (2*(i+1) ≤ K ∧
    ((12*j < K ∧ 12*r+6*(i+1)+12*j ≤ 4*K) ∨
      (100*j < 11*K ∧ 4*r+2*(i+1) ≤ K ∧ 8*r+4*(i+1)+16*j ≤ 3*K) ∨
      (100*j < 11*K ∧ 14*K < 29*i+4*(j-1) ∧ 7*K+32*j < 20*i ∧
        32*r+16*(i+1)+32*j+7*K ≤ 8*K+20*i) ∨
      (100*j < 11*K ∧ 63*K < 125*i+20*(j-1) ∧ 21*K+40*j < 50*i ∧
        40*r+20*(i+1)+40*j+21*K ≤ 10*K+50*i)))

def AtCell (K i j : ℕ) (P : ι → ℝ) : Prop :=
  (∀ x, 0 < P x) ∧ ∃ s : Finset ι,
    InColumnBox ((i : ℝ)/K) ((i+1 : ℝ)/K) (2*((j-1:ℕ):ℝ)/K) (2*(j : ℝ)/K)
      (∑ x ∈ s, P x) (∑ x ∈ sᶜ, P x)

theorem AtCell.ready {K i j r : ℕ} (h : AtCell K i j P)
    (hK : 0 < K) (hr : readyCell K i j r = true)
    (hExpo : ∀ u v : ℝ, u < 1/2 → v < 1/6 → StrictExpo u v) : Ready P (2*(r : ℝ)/K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨hp,s,hbox⟩ := h
  simp only [readyCell, decide_eq_true_eq] at hr
  obtain ⟨hi,hr⟩ := hr
  have hi' : 2 * ((i : ℝ)+1) ≤ K := by exact_mod_cast hi
  apply ready_of_region_check s rfl rfl hp hExpo hbox
  refine ⟨(div_le_iff₀ hK').mpr (by linarith), ?_⟩
  rcases hr with ⟨hN,hR⟩ | ⟨hN,hM,hR⟩ | ⟨hN,hF,hS,hR⟩ | ⟨hN,hF,hS,hR⟩
  · have hN' : 12 * (j : ℝ) < K := by exact_mod_cast hN
    have hR' : 12*(r : ℝ)+6*(i+1)+12*j ≤ 4*K := by exact_mod_cast hR
    left
    constructor
    · exact (div_lt_iff₀ hK').mpr (by linarith)
    · field_simp [hK'.ne']
      linarith
  · have hN' : 100 * (j : ℝ) < 11*K := by exact_mod_cast hN
    have hM' : 4*(r : ℝ)+2*(i+1) ≤ K := by exact_mod_cast hM
    have hR' : 8*(r : ℝ)+4*(i+1)+16*j ≤ 3*K := by exact_mod_cast hR
    right; left
    refine ⟨(div_lt_iff₀ hK').mpr (by linarith), ?_, ?_⟩ <;>
      field_simp [hK'.ne'] <;> linarith
  · have hN' : 100 * (j : ℝ) < 11*K := by exact_mod_cast hN
    have hF' : 14*(K : ℝ) < 29*i+4*((j-1:ℕ):ℝ) := by exact_mod_cast hF
    have hS' : 7*(K : ℝ)+32*j < 20*i := by exact_mod_cast hS
    have hR' : 32*(r : ℝ)+16*(i+1)+32*j+7*K ≤ 8*K+20*i := by exact_mod_cast hR
    right; right; left
    refine ⟨(div_lt_iff₀ hK').mpr (by linarith), ?_, ?_, ?_⟩ <;>
      field_simp [hK'.ne'] <;> linarith
  · have hN' : 100 * (j : ℝ) < 11*K := by exact_mod_cast hN
    have hF' : 63*(K : ℝ) < 125*i+20*((j-1:ℕ):ℝ) := by exact_mod_cast hF
    have hS' : 21*(K : ℝ)+40*j < 50*i := by exact_mod_cast hS
    have hR' : 40*(r : ℝ)+20*(i+1)+40*j+21*K ≤ 10*K+50*i := by exact_mod_cast hR
    right; right; right
    refine ⟨(div_lt_iff₀ hK').mpr (by linarith), ?_, ?_, ?_⟩ <;>
      field_simp [hK'.ne'] <;> linarith

private def extendSplit (s : Finset ι) (left : Bool) : Finset (Option ι) := by
  classical
  exact Finset.univ.filter fun i => match i with
    | none => left = true
    | some j => j ∈ s

private theorem extendSplit_sum (s : Finset ι) (left : Bool) (t : ℝ) :
    (∑ x ∈ extendSplit s left, addPrime P t x) =
      (∑ x ∈ s, P x) + if left then t else 0 := by
  classical
  unfold extendSplit
  rw [Finset.sum_filter, Fintype.sum_option]
  simp only [addPrime]
  rw [add_comm]
  congr 1
  let f : ι → ℝ := fun i => if i ∈ s then P i else 0
  have h := Finset.sum_subset (f := f) (Finset.subset_univ s) (fun i _ hi => by simp [f,hi])
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h.symm.trans ?_)
  · simp [f]
  · exact Finset.sum_congr rfl fun i hi => by simp [f,hi]
  · split_ifs <;> rfl

private theorem extendSplit_compl (s : Finset ι) (left : Bool) (t : ℝ) :
    (∑ x ∈ (extendSplit s left)ᶜ, addPrime P t x) =
      (∑ x ∈ sᶜ, P x) + if left then 0 else t := by
  have h := Finset.sum_compl_add_sum (extendSplit s left) (addPrime P t)
  rw [extendSplit_sum,Fintype.sum_option] at h
  have h' := Finset.sum_compl_add_sum s P
  change _ + _ = t + ∑ i, P i at h
  cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem extendPositive (h : ∀ x, 0 < P x) {t : ℝ} (ht : 0 < t) :
    ∀ x, 0 < addPrime P t x := by
  intro x
  cases x with
  | none => exact ht
  | some x => exact h x

theorem AtCell.left {K i j k : ℕ} (h : AtCell K i j P) (hK : 0 < K) (hk : 3 ≤ k)
    {t : ℝ} (ht : t ∈ Icc (((k-1:ℕ):ℝ)/K) ((k:ℝ)/K)) :
    AtCell K (i+k-1) j (addPrime P t) ∨ AtCell K (i+k) j (addPrime P t) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hk' : 1 ≤ k := by omega
  have ht₀ : 0 < t := lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0 < k-1 by omega)) hK') ht.1
  obtain ⟨hp,s,hmlo,hmhi,hnlo,hnhi⟩ := h
  let m := ∑ x ∈ s, P x
  let n := ∑ x ∈ sᶜ, P x
  change (i:ℝ)/K ≤ m at hmlo
  change m < (i+1:ℝ)/K at hmhi
  have hml := (div_le_iff₀ hK').mp hmlo
  have hmh := (lt_div_iff₀ hK').mp hmhi
  have htl := (div_le_iff₀ hK').mp ht.1
  have hth := (le_div_iff₀ hK').mp ht.2
  rw [Nat.cast_sub hk',Nat.cast_one] at htl
  have target (i' : ℕ) (a : (i':ℝ)/K ≤ m+t) (b : m+t < (i'+1:ℝ)/K) :
      AtCell K i' j (addPrime P t) := by
    refine ⟨extendPositive hp ht₀, extendSplit s true, ?_⟩
    simp only [extendSplit_sum,extendSplit_compl,ite_true,add_zero]
    exact ⟨a,b,hnlo,hnhi⟩
  by_cases hmid : m+t < (i+k:ℝ)/K
  · left
    refine target (i+k-1) ?_ ?_
    · apply (div_le_iff₀ hK').mpr
      have hs : 1 ≤ i+k := by omega
      rw [Nat.cast_sub hs,Nat.cast_add,Nat.cast_one]
      nlinarith
    · have hs : 1 ≤ i+k := by omega
      simpa only [Nat.cast_sub hs,Nat.cast_add,Nat.cast_one,sub_add_cancel] using hmid
  · right
    refine target (i+k) ?_ ?_
    · exact_mod_cast le_of_not_gt hmid
    · apply (lt_div_iff₀ hK').mpr
      push_cast
      nlinarith

theorem AtCell.right {K i j k : ℕ} (h : AtCell K i j P) (hK : 0 < K) (hk : 3 ≤ k)
    {t : ℝ} (ht : t ∈ Icc (((k-1:ℕ):ℝ)/K) ((k:ℝ)/K)) :
    (j = 0 → AtCell K i ((k-1)/2+1) (addPrime P t)) ∧
    (0 < j → AtCell K i (j+(k-1)/2) (addPrime P t) ∨
      AtCell K i (j+(k-1)/2+1) (addPrime P t)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ht₀ : 0 < t := lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0 < k-1 by omega)) hK') ht.1
  have hk' : 1 ≤ k := by omega
  obtain ⟨hp,s,hmlo,hmhi,hnlo,hnhi⟩ := h
  let n := ∑ x ∈ sᶜ, P x
  let l := (k-1)/2
  have hkl : (2:ℝ)*(l:ℝ) ≤ (k:ℝ)-1 := by
    have h : 2*l+1 ≤ k := by dsimp [l]; omega
    exact (le_sub_iff_add_le).mpr (by exact_mod_cast h)
  have hku : (k:ℝ) ≤ 2*((l:ℝ)+1) := by
    exact_mod_cast (show k ≤ 2*(l+1) by dsimp [l]; omega)
  have hnL := (div_le_iff₀ hK').mp hnlo
  have hnU := (le_div_iff₀ hK').mp hnhi
  have htL := (div_le_iff₀ hK').mp ht.1
  have htU := (le_div_iff₀ hK').mp ht.2
  rw [Nat.cast_sub hk',Nat.cast_one] at htL
  have target (j' : ℕ) (a : 2*((j'-1:ℕ):ℝ)/K ≤ n+t) (b : n+t ≤ 2*(j':ℝ)/K) :
      AtCell K i j' (addPrime P t) := by
    refine ⟨extendPositive hp ht₀, extendSplit s false, ?_⟩
    simp only [extendSplit_sum,extendSplit_compl,Bool.false_eq_true,ite_false,add_zero]
    exact ⟨hmlo,hmhi,a,b⟩
  constructor
  · intro hj
    have hn0 : n = 0 := by simp [hj] at hnlo hnhi; linarith
    refine target (l+1) ?_ ?_
    · apply (div_le_iff₀ hK').mpr
      simp only [Nat.add_sub_cancel,hn0,zero_add]
      linarith
    · apply (le_div_iff₀ hK').mpr
      simp only [Nat.cast_add,Nat.cast_one,hn0,zero_add]
      linarith
  · intro hj
    have hj' : 1 ≤ j := hj
    rw [Nat.cast_sub hj',Nat.cast_one] at hnL
    by_cases mid : n+t ≤ 2*(j+l:ℝ)/K
    · left
      refine target (j+l) ?_ (by simpa only [Nat.cast_add] using mid)
      apply (div_le_iff₀ hK').mpr
      have hsum : 1 ≤ j+l := by omega
      rw [Nat.cast_sub hsum,Nat.cast_add,Nat.cast_one]
      nlinarith
    · right
      refine target (j+l+1) ?_ ?_
      · simpa only [Nat.add_sub_cancel,Nat.cast_add] using le_of_not_ge mid
      · apply (le_div_iff₀ hK').mpr
        push_cast
        nlinarith

theorem atCell_empty {K : ℕ} (hK : 0 < K) :
    AtCell K 0 0 (fun x : Fin 0 => Fin.elim0 x) := by
  refine ⟨fun x => Fin.elim0 x, ∅, ?_⟩
  simp [InColumnBox,hK]

theorem atCell_mark {K i : ℕ} {p : ℝ} (hp : 0 < p)
    (hlo : (i:ℝ)/K ≤ p) (hhi : p < (i+1:ℝ)/K) :
    AtCell K i 0 (fun _ : PUnit => p) := by
  refine ⟨fun _ => hp, Finset.univ, ?_⟩
  simp only [InColumnBox,Finset.compl_univ,Finset.sum_empty,Nat.zero_sub,Nat.cast_zero,
    mul_zero,zero_div,le_refl,and_true]
  have hsum : (∑ _ : PUnit, p) = p := by simp
  rw [hsum]
  exact ⟨hlo,hhi⟩

theorem atCell_short_mark {K j : ℕ} {p : ℝ} (hK : 0 < K) (hp : 0 < p)
    (hlo : 2*((j-1:ℕ):ℝ)/K ≤ p) (hhi : p ≤ 2*(j:ℝ)/K) :
    AtCell K 0 j (fun _ : PUnit => p) := by
  refine ⟨fun _ => hp, ∅, ?_⟩
  simp only [InColumnBox,Finset.compl_empty,Finset.sum_empty,Nat.cast_zero,zero_div,
    zero_add,one_div_pos,Nat.cast_pos,le_refl,true_and]
  have hsum : (∑ _ : PUnit, p) = p := by simp
  rw [hsum]
  exact ⟨hK,hlo,hhi⟩

end
end LegendreFloor.Sieve

end RegionGridPart
