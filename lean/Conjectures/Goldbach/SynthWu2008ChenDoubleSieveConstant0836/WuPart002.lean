import Mathlib

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiPowerCoordinates

open Set

namespace MathlibNt.SieveTheory.SuzukiPowerCoordinates

theorem log_upper_endpoint
    {D s z : ℝ} (hD : 1 < D) (_hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log z = Real.log D / s := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  rw [hz, Real.log_rpow hD0]
  ring

theorem log_lower_endpoint
    {D σ w : ℝ} (hD : 1 < D) (_hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log w = Real.log D / σ := by
  exact log_upper_endpoint hD _hσ hw

theorem endpoints_order
    {D s σ w z : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ)) :
    1 < w ∧ w ≤ z := by
  have hσ : 0 < σ := hs.trans_le hsσ
  constructor
  · rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  · rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)

theorem log_div_log_mem_Icc
    {D s σ w z x : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hx : x ∈ Set.Icc w z) :
    Real.log D / Real.log x ∈ Set.Icc s σ := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hord := endpoints_order hD hs hsσ hz hw
  have hx1 : 1 < x := hord.1.trans_le hx.1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogw : Real.log w = Real.log D / σ :=
    log_lower_endpoint hD hσ hw
  have hlogz : Real.log z = Real.log D / s :=
    log_upper_endpoint hD hs hz
  have hlogwx : Real.log w ≤ Real.log x :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hord.1) (zero_lt_one.trans hx1) hx.1
  have hlogxz : Real.log x ≤ Real.log z :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hx1)
      (zero_lt_one.trans (lt_of_lt_of_le hord.1 hord.2)) hx.2
  constructor
  · rw [le_div_iff₀ hlogx]
    rw [hlogz] at hlogxz
    simpa [mul_comm] using (le_div_iff₀ hs).mp hlogxz
  · rw [div_le_iff₀ hlogx]
    rw [hlogw] at hlogwx
    simpa [mul_comm] using (div_le_iff₀ hσ).mp hlogwx

theorem coordinate_at_upper
    {D s z : ℝ} (hD : 1 < D) (hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log D / Real.log z = s := by
  rw [log_upper_endpoint hD hs hz]
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  field_simp

theorem coordinate_at_lower
    {D σ w : ℝ} (hD : 1 < D) (hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log D / Real.log w = σ := by
  exact coordinate_at_upper hD hσ hw

end MathlibNt.SieveTheory.SuzukiPowerCoordinates

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteAbel

namespace MathlibNt.SieveTheory.LinearSieve

open scoped BigOperators

def finiteNodeAtomSum {α A : Type*} [CommRing A]
    (R g : α → A) : List α → A
  | x :: y :: xs => (R x - R y) * g x + finiteNodeAtomSum R g (y :: xs)
  | _ => 0

def finiteNodeVariationSum {α A : Type*} [CommRing A]
    (R g : α → A) : List α → A
  | x :: y :: xs => R y * (g y - g x) + finiteNodeVariationSum R g (y :: xs)
  | _ => 0

theorem finiteNodeAbel {α A : Type*} [CommRing A]
    (R g : α → A) (w z : α) (interior : List α) :
    finiteNodeAtomSum R g (w :: interior ++ [z]) =
      R w * g w - R z * g z +
        finiteNodeVariationSum R g (w :: interior ++ [z]) := by
  induction interior generalizing w with
  | nil =>
      simp [finiteNodeAtomSum, finiteNodeVariationSum]
      ring
  | cons x xs ih =>
      simp only [List.cons_append]
      rw [finiteNodeAtomSum, finiteNodeVariationSum]
      have htail := ih x
      simp only [List.cons_append] at htail
      rw [htail]
      ring

def finiteNodeStieltjesSum {α A : Type*} [CommRing A]
    (F g : α → A) : List α → A
  | x :: y :: xs => g x * (F x - F y) + finiteNodeStieltjesSum F g (y :: xs)
  | _ => 0

theorem finiteNodeStieltjesSum_eq_atomSum {α A : Type*} [CommRing A]
    (F g : α → A) (nodes : List α) :
    finiteNodeStieltjesSum F g nodes = finiteNodeAtomSum F g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [finiteNodeStieltjesSum, finiteNodeAtomSum, ih]
          ring

theorem finiteNodeVariationSum_add {α A : Type*} [CommRing A]
    (F E g : α → A) (nodes : List α) :
    finiteNodeVariationSum (fun x => F x + E x) g nodes =
      finiteNodeVariationSum F g nodes + finiteNodeVariationSum E g nodes := by
  induction nodes with
  | nil => simp [finiteNodeVariationSum]
  | cons x xs ih =>
      cases xs with
      | nil => simp [finiteNodeVariationSum]
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum,
            finiteNodeVariationSum, ih]
          ring

noncomputable def finiteNodeLogRatio (z x : ℝ) : ℝ :=
  Real.log z / Real.log x

noncomputable def finiteNodeMainRatioSum
    (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) : ℝ :=
  finiteNodeStieltjesSum (finiteNodeLogRatio z) g nodes

theorem finiteNodeMainRatio_boundary_variation
    (w u z : ℝ) (interior : List ℝ) (g : ℝ → ℝ) :
    finiteNodeLogRatio z w * g w - finiteNodeLogRatio z u * g u +
        finiteNodeVariationSum (finiteNodeLogRatio z) g
          (w :: interior ++ [u]) =
      finiteNodeMainRatioSum z g (w :: interior ++ [u]) := by
  rw [finiteNodeMainRatioSum, finiteNodeStieltjesSum_eq_atomSum,
    finiteNodeAbel]

theorem finiteNodeAbel_mainRatio_errorVariation
    (R E g : ℝ → ℝ) (w u z : ℝ) (interior : List ℝ)
    (hR : ∀ x, R x = finiteNodeLogRatio z x + E x) :
    finiteNodeAtomSum R g (w :: interior ++ [u]) =
      finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
  let M : ℝ → ℝ := finiteNodeLogRatio z
  have hfun : R = fun x => M x + E x := by
    funext x
    exact hR x
  calc
    finiteNodeAtomSum R g (w :: interior ++ [u]) =
        R w * g w - R u * g u +
          finiteNodeVariationSum R g (w :: interior ++ [u]) :=
      finiteNodeAbel R g w u interior
    _ = (M w * g w - M u * g u +
          finiteNodeVariationSum M g (w :: interior ++ [u])) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
      rw [hfun, finiteNodeVariationSum_add]
      ring
    _ = finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
      rw [finiteNodeMainRatio_boundary_variation]

theorem finiteNodeVariationSum_mono_of_pairwise
    {α : Type*} (E B g : α → ℝ) (nodes : List α)
    (h : nodes.Pairwise (fun x y => E y * (g y - g x) ≤ B y * (g y - g x))) :
    finiteNodeVariationSum E g nodes ≤ finiteNodeVariationSum B g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum]
          exact add_le_add ((List.pairwise_cons.mp h).1 y (by simp))
            (ih (List.pairwise_cons.mp h).2)

theorem finiteNodeVariationSum_smul_left
    {α : Type*} (C : ℝ) (B g : α → ℝ) (nodes : List α) :
    finiteNodeVariationSum (fun x => C * B x) g nodes =
      C * finiteNodeVariationSum B g nodes := by
  induction nodes with
  | nil => simp [finiteNodeVariationSum]
  | cons x xs ih =>
      cases xs with
      | nil => simp [finiteNodeVariationSum]
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum, ih]
          ring

theorem finiteNodeAtomSum_le_telescope
    {α : Type*} (R g t : α → ℝ) (C : ℝ) (w z : α) (interior : List α)
    (h : (w :: interior ++ [z]).Pairwise
      (fun x y => (R x - R y) * g x ≤ C * (t x - t y))) :
    finiteNodeAtomSum R g (w :: interior ++ [z]) ≤ C * (t w - t z) := by
  induction interior generalizing w with
  | nil => simpa [finiteNodeAtomSum] using h
  | cons x xs ih =>
      simp only [List.cons_append] at h ⊢
      have hfirst := (List.pairwise_cons.mp h).1 x (by simp)
      have htail := ih x (List.pairwise_cons.mp h).2
      change (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
        C * (t w - t z)
      calc
        (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
            C * (t w - t x) + C * (t x - t z) := add_le_add hfirst htail
        _ = C * (t w - t z) := by ring

end MathlibNt.SieveTheory.LinearSieve

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMainRatioBound

open MeasureTheory Set

open scoped Interval

namespace MathlibNt.SieveTheory.LinearSieve

noncomputable def M (z x : ℝ) := Real.log z / Real.log x

noncomputable def dens (z x : ℝ) := Real.log z / (x * (Real.log x)^2)

lemma deriv_M {z x : ℝ} (hx : 1 < x) :
    HasDerivAt (M z) (- dens z x) x := by
  have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx)
  have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have h := (Real.hasDerivAt_log hx0).inv hl |>.const_mul (Real.log z)
  have hd : Real.log z * (-x⁻¹ / Real.log x ^ 2) =
      -(Real.log z / (x * Real.log x ^ 2)) := by
    field_simp
  exact_mod_cast h.congr_deriv hd

lemma dens_continuousOn {z x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    ContinuousOn (dens z) (uIcc x y) := by
  rw [uIcc_of_le hxy]
  intro t ht
  have ht1 : 1 < t := hx.trans_le ht.1
  have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans ht1)
  have hlt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_const.div
    (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
    (mul_ne_zero ht0 (pow_ne_zero 2 hlt))

lemma M_sub_M_eq_integral {z x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    M z x - M z y = ∫ t in x..y, dens z t := by
  have hderiv : ∀ t ∈ uIcc x y, HasDerivAt (M z) (- dens z t) t := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact deriv_M (hx.trans_le ht.1)
  have hint : IntervalIntegrable (fun t => - dens z t) volume x y :=
    (dens_continuousOn hx hxy).neg.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at h
  linarith

lemma integrand_intervalIntegrable {z x y : ℝ} {g : ℝ → ℝ}
    (hx : 1 < x) (hxy : x ≤ y) (hg : MonotoneOn g (Icc x y)) :
    IntervalIntegrable (fun t => g t * dens z t) volume x y := by
  apply (show IntervalIntegrable g volume x y by
    apply MonotoneOn.intervalIntegrable
    simpa [uIcc_of_le hxy] using hg).mul_continuousOn
  exact dens_continuousOn hx hxy

lemma local_mainRatio_le_integral {z x y : ℝ} {g : ℝ → ℝ}
    (hx : 1 < x) (hxy : x ≤ y) (hz : 1 < z)
    (hg : MonotoneOn g (Icc x y)) :
    g x * (M z x - M z y) ≤ ∫ t in x..y, g t * dens z t := by
  rw [M_sub_M_eq_integral hx hxy, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hxy
  · exact (dens_continuousOn hx hxy).const_mul (g x) |>.intervalIntegrable
  · exact integrand_intervalIntegrable hx hxy hg
  · intro t ht
    apply mul_le_mul_of_nonneg_right (hg (left_mem_Icc.mpr hxy) ht ht.1)
    exact div_nonneg (Real.log_pos hz).le
      (mul_nonneg (by linarith [hx, ht.1]) (sq_nonneg (Real.log t)))

theorem finiteNodeMainRatioSum_le_integral
    {w z : ℝ} (g : ℝ → ℝ) (interior : List ℝ)
    (hw : 1 < w) (hwz : w ≤ z)
    (hnodes : (w :: interior ++ [z]).Pairwise (· ≤ ·))
    (hg : MonotoneOn g (Icc w z)) :
    finiteNodeMainRatioSum z g (w :: interior ++ [z]) ≤
      ∫ x in w..z, g x * (Real.log z / (x * (Real.log x) ^ 2)) := by
  change finiteNodeStieltjesSum (M z) g (w :: interior ++ [z]) ≤
    ∫ x in w..z, g x * dens z x
  have hz : 1 < z := hw.trans_le hwz
  induction interior generalizing w with
  | nil =>
      simpa [finiteNodeStieltjesSum] using
        local_mainRatio_le_integral hw hwz hz hg
  | cons x xs ih =>
      have hnodes' := hnodes
      change (w :: (x :: (xs ++ [z]))).Pairwise (· ≤ ·) at hnodes'
      rw [List.pairwise_cons] at hnodes'
      have hwx : w ≤ x := hnodes'.1 x (by simp)
      have htail : (x :: xs ++ [z]).Pairwise (· ≤ ·) := hnodes'.2
      have htail' := htail
      change (x :: (xs ++ [z])).Pairwise (· ≤ ·) at htail'
      rw [List.pairwise_cons] at htail'
      have hxz : x ≤ z := htail'.1 z (by simp)
      have hx : 1 < x := hw.trans_le hwx
      have hgwx : MonotoneOn g (Icc w x) := by
        intro a ha b hb hab
        exact hg ⟨ha.1, ha.2.trans hxz⟩ ⟨hb.1, hb.2.trans hxz⟩ hab
      have hgxz : MonotoneOn g (Icc x z) := by
        intro a ha b hb hab
        exact hg ⟨hwx.trans ha.1, ha.2⟩ ⟨hwx.trans hb.1, hb.2⟩ hab
      calc
        finiteNodeStieltjesSum (M z) g (w :: x :: xs ++ [z]) =
            g w * (M z w - M z x) +
              finiteNodeStieltjesSum (M z) g (x :: xs ++ [z]) := rfl
        _ ≤ (∫ t in w..x, g t * dens z t) +
              (∫ t in x..z, g t * dens z t) := by
          exact add_le_add (local_mainRatio_le_integral hw hwx hz hgwx)
            (ih hx hxz htail hgxz)
        _ = ∫ t in w..z, g t * dens z t :=
          intervalIntegral.integral_add_adjacent_intervals
            (integrand_intervalIntegrable hw hwx hgwx)
            (integrand_intervalIntegrable hx hxz hgxz)

end MathlibNt.SieveTheory.LinearSieve

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteContinuousLayers

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open MeasureTheory intervalIntegral

open scoped Interval

def sourceEpsilon (n : ℕ) : ℕ := n % 2

@[simp] theorem sourceEpsilon_even {n : ℕ} (h : Even n) : sourceEpsilon n = 0 := by
  exact Nat.even_iff.mp h

noncomputable def dPowDensity (κ t : ℝ) : ℝ := κ * t ^ (κ - 1)

def baseLower (β s : ℝ) : ℝ := min s (β + 1)

def recursionLower (β s : ℝ) (n : ℕ) : ℝ :=
  min (max s (β + sourceEpsilon n)) (β + n)

noncomputable def suzukiLayer (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s => (s ^ κ)⁻¹ *
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t

noncomputable def suzukiLayerNumerator (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s =>
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t

noncomputable def finiteSourceLayer (κ β : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    if n % 2 = N % 2 then suzukiLayer κ β n s else 0

theorem suzukiLayer_one (κ β s : ℝ) :
    suzukiLayer κ β 1 s = (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl

theorem suzukiLayer_succ_succ (κ β s : ℝ) (n : ℕ) :
    suzukiLayer κ β (n + 2) s = (s ^ κ)⁻¹ *
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl

theorem suzukiLayerNumerator_one (κ β s : ℝ) :
    suzukiLayerNumerator κ β 1 s =
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl

theorem suzukiLayerNumerator_succ_succ (κ β s : ℝ) (n : ℕ) :
    suzukiLayerNumerator κ β (n + 2) s =
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl

theorem suzukiLayer_eq_inv_rpow_mul_numerator (κ β : ℝ) (n : ℕ) (s : ℝ) :
    suzukiLayer κ β n s =
      (s ^ κ)⁻¹ * suzukiLayerNumerator κ β n s := by
  cases n with
  | zero => simp [suzukiLayer, suzukiLayerNumerator]
  | succ n =>
      cases n with
      | zero => rfl
      | succ n => rfl

theorem rpow_mul_suzukiLayer_of_ne (κ β : ℝ) (n : ℕ) (s : ℝ)
    (hs : s ^ κ ≠ 0) :
    s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
  rw [suzukiLayer_eq_inv_rpow_mul_numerator]
  field_simp

theorem rpow_mul_suzukiLayer (κ β : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
  exact rpow_mul_suzukiLayer_of_ne κ β n s
    (ne_of_gt (Real.rpow_pos_of_pos hs κ))

@[simp] theorem baseLower_eq_upper {β s : ℝ} (hs : β + 1 ≤ s) :
    baseLower β s = β + 1 := by simp [baseLower, hs]

@[simp] theorem recursionLower_eq_upper {β s : ℝ} {n : ℕ}
    (hs : β + n ≤ s) : recursionLower β s n = β + n := by
  simp [recursionLower, hs]

theorem suzukiLayerNumerator_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayerNumerator κ β n s = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          have hs' : β + 1 ≤ s := by norm_num at hs ⊢; exact hs
          rw [suzukiLayerNumerator_one, baseLower_eq_upper hs']
          exact intervalIntegral.integral_same
      | succ n =>
          have hlower : recursionLower β s (n + 2) = β + ((n : ℝ) + 2) := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using
              (recursionLower_eq_upper (β := β) (s := s) (n := n + 2) hs)
          rw [suzukiLayerNumerator_succ_succ, hlower]
          exact intervalIntegral.integral_same

theorem suzukiLayer_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayer κ β n s = 0 := by
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    suzukiLayerNumerator_eq_zero_of_le κ β n hs, mul_zero]

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteContinuousLayersKappaOne

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel

open MeasureTheory intervalIntegral

open scoped Interval

noncomputable section

def eps (n : ℕ) : ℕ := n % 2

def closedDomain (β : ℝ) (n : ℕ) : Set ℝ := Set.Ici (β - eps n)

def parityDomain (β : ℝ) (n : ℕ) : Set ℝ :=
  if n % 2 = 1 then Set.Ioi (β - 1) else Set.Ici β

def lower (β s : ℝ) (n : ℕ) : ℝ :=
  min (max s (β + eps n)) (β + n)

noncomputable def layer (β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => s⁻¹ * ∫ _t in min s (β + 1)..(β + 1), (1 : ℝ)
  | n + 2, s =>
      s⁻¹ * ∫ t in lower β s (n + 2)..(β + (n + 2)), layer β (n + 1) (t - 1)

lemma eps_succ_add (n : ℕ) : eps (n + 1) + eps n = 1 := by
  unfold eps
  omega

lemma eps_succ_succ_add (n : ℕ) : eps (n + 2) + eps (n + 1) = 1 := by
  simpa [Nat.add_assoc] using eps_succ_add (n + 1)

lemma parityDomain_subset_closedDomain (β : ℝ) (n : ℕ) :
    parityDomain β n ⊆ closedDomain β n := by
  intro s hs
  change β - ((n % 2 : ℕ) : ℝ) ≤ s
  unfold parityDomain at hs
  split at hs
  · simp only [Set.mem_Ioi] at hs
    norm_num [*]
    linarith
  · simp only [Set.mem_Ici] at hs ⊢
    have hn : n % 2 = 0 := by omega
    rw [hn]
    norm_num at hs ⊢
    exact hs

lemma closedDomain_pos {β : ℝ} (hβ : 1 < β) {n : ℕ} {s : ℝ}
    (hs : s ∈ closedDomain β n) : 0 < s := by
  unfold closedDomain eps at hs
  simp only [Set.mem_Ici] at hs
  have heN : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have he : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ heN)
  linarith

lemma lower_mem (β s : ℝ) (n : ℕ) :
    lower β s n ∈ Set.Icc (β + eps n) (β + n) := by
  unfold lower
  constructor
  · apply le_min
    · exact le_max_right _ _
    · have : eps n ≤ n := by
        unfold eps
        omega
      have hcast : (eps n : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      simpa [add_comm] using add_le_add_left hcast β
  · exact min_le_right _ _

lemma lower_mono (β : ℝ) (n : ℕ) : Monotone (fun s => lower β s n) := by
  intro s t hst
  exact min_le_min_right _ (max_le_max_right _ hst)

lemma lower_continuous (β : ℝ) (n : ℕ) : Continuous (fun s => lower β s n) := by
  unfold lower
  exact (continuous_id.max continuous_const).min continuous_const

lemma continuousOn_integral_to_const {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun x => ∫ t in x..b, f t) (Set.Icc a b) := by
  have hInt : IntegrableOn f (Set.uIcc a b) := by
    simpa only [Set.uIcc_of_le hab] using hf.integrableOn_Icc
  simpa only [Set.uIcc_of_le hab] using
    intervalIntegral.continuousOn_primitive_interval_left hInt

structure Regular (β : ℝ) (n : ℕ) : Prop where
  continuous : ContinuousOn (layer β n) (closedDomain β n)
  nonneg : ∀ s ∈ closedDomain β n, 0 ≤ layer β n s
  weighted_antitone : AntitoneOn (fun s => s * layer β n s) (closedDomain β n)

lemma shifted_mem_previous {β : ℝ} {n : ℕ} {t : ℝ}
    (ht : β + eps (n + 2) ≤ t) : t - 1 ∈ closedDomain β (n + 1) := by
  unfold closedDomain
  simp only [Set.mem_Ici]
  have he := eps_succ_succ_add n
  have heR : (eps (n + 2) : ℝ) + eps (n + 1) = 1 := by exact_mod_cast he
  linarith

lemma regular_zero (β : ℝ) : Regular β 0 := by
  constructor
  · exact continuousOn_const
  · simp [layer]
  · intro a ha b hb hab
    simp [layer]

lemma regular_one {β : ℝ} (hβ : 1 < β) : Regular β 1 := by
  let a : ℝ := β - 1
  let b : ℝ := β + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hF : ContinuousOn (fun x => ∫ _t in x..b, (1 : ℝ)) (Set.Icc a b) :=
    continuousOn_integral_to_const hab continuousOn_const
  have hmin_cont : ContinuousOn (fun s => min s b) (closedDomain β 1) :=
    (continuous_id.min continuous_const).continuousOn
  have hmin_map : Set.MapsTo (fun s => min s b) (closedDomain β 1) (Set.Icc a b) := by
    intro s hs
    change a ≤ min s b ∧ min s b ≤ b
    constructor
    · apply le_min
      · simpa [closedDomain, eps, a] using hs
      · exact hab
    · exact min_le_right _ _
  have hnum : ContinuousOn (fun s => ∫ _t in min s b..b, (1 : ℝ))
      (closedDomain β 1) := by
    change ContinuousOn ((fun x => ∫ _t in x..b, (1 : ℝ)) ∘ fun s => min s b)
      (closedDomain β 1)
    exact hF.comp hmin_cont hmin_map
  constructor
  · rw [show layer β 1 = (fun s => s⁻¹ * ∫ _t in min s b..b, (1 : ℝ)) by
      funext s; rfl]
    exact (continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))).mul hnum
  · intro s hs
    rw [layer]
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (intervalIntegral.integral_nonneg (min_le_right _ _) (by simp))
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    apply intervalIntegral.integral_mono_interval
        (min_le_min_right b hst) (min_le_right _ _) le_rfl
    · filter_upwards [] with x
      norm_num
    · exact continuous_const.intervalIntegrable _ _

lemma regular_step {β : ℝ} (hβ : 1 < β) (n : ℕ)
    (ih : Regular β (n + 1)) : Regular β (n + 2) := by
  let a : ℝ := β + eps (n + 2)
  let b : ℝ := β + (n + 2)
  let g : ℝ → ℝ := fun t => layer β (n + 1) (t - 1)
  have hab : a ≤ b := by
    dsimp [a, b]
    have : eps (n + 2) ≤ n + 2 := by unfold eps; omega
    have hcast : (eps (n + 2) : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast this
    simpa [add_comm, Nat.cast_add, Nat.cast_ofNat] using add_le_add_left hcast β
  have hg : ContinuousOn g (Set.Icc a b) := by
    apply ih.continuous.comp (continuous_id.sub continuous_const).continuousOn
    intro t ht
    exact shifted_mem_previous ht.1
  have hg_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ g t := by
    intro t ht
    exact ih.nonneg _ (shifted_mem_previous ht.1)
  have hF : ContinuousOn (fun x => ∫ t in x..b, g t) (Set.Icc a b) :=
    continuousOn_integral_to_const hab hg
  have hnum : Continuous (fun s => ∫ t in lower β s (n + 2)..b, g t) := by
    apply hF.comp_continuous (lower_continuous β (n + 2))
    intro s
    simpa [a, b] using lower_mem β s (n + 2)
  constructor
  · have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (closedDomain β (n + 2)) :=
      continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))
    rw [show layer β (n + 2) =
      (fun s => s⁻¹ * ∫ t in lower β s (n + 2)..b, g t) by funext s; rfl]
    exact hinv.mul hnum.continuousOn
  · intro s hs
    rw [layer]
    have hl := lower_mem β s (n + 2)
    have hI : 0 ≤ ∫ t in lower β s (n + 2)..(β + (n + 2 : ℕ)),
        layer β (n + 1) (t - 1) :=
      intervalIntegral.integral_nonneg hl.2 (by
        intro t ht
        apply hg_nonneg t
        constructor
        · exact hl.1.trans ht.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using ht.2)
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (by simpa [Nat.cast_add, Nat.cast_ofNat] using hI)
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    have hmono :
        (∫ x in lower β t (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1)) ≤
        ∫ x in lower β s (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1) := by
      apply intervalIntegral.integral_mono_interval
          (lower_mono β (n + 2) hst) (lower_mem β t (n + 2)).2 le_rfl
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
        apply hg_nonneg x
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1.le
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (lower_mem β s (n + 2)).2]
        apply hg.mono
        intro x hx
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
    simpa [Nat.cast_add, Nat.cast_ofNat] using hmono

theorem regular {β : ℝ} (hβ : 1 < β) (n : ℕ) : Regular β n := by
  induction n using Nat.twoStepInduction with
  | zero => exact regular_zero β
  | one => exact regular_one hβ
  | more n _ ih => exact regular_step hβ n ih

theorem continuousOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ContinuousOn (layer β n) (parityDomain β n) :=
  (regular hβ n).continuous.mono (parityDomain_subset_closedDomain β n)

theorem nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∀ s ∈ parityDomain β n, 0 ≤ layer β n s := by
  intro s hs
  exact (regular hβ n).nonneg s (parityDomain_subset_closedDomain β n hs)

theorem weighted_antitoneOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    AntitoneOn (fun s => s * layer β n s) (parityDomain β n) :=
  (regular hβ n).weighted_antitone.mono (parityDomain_subset_closedDomain β n)

theorem antitoneOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    AntitoneOn (layer β n) (parityDomain β n) := by
  intro s hs t ht hst
  have hs' := parityDomain_subset_closedDomain β n hs
  have ht' := parityDomain_subset_closedDomain β n ht
  have hweighted := (regular hβ n).weighted_antitone hs' ht' hst
  have hscale : s * layer β n t ≤ t * layer β n t :=
    mul_le_mul_of_nonneg_right hst ((regular hβ n).nonneg t ht')
  nlinarith [hscale.trans hweighted, closedDomain_pos hβ hs']

theorem layer_eq_suzukiLayer (β : ℝ) (n : ℕ) (s : ℝ) :
    layer β n s = MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer 1 β n s := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one =>
      simp [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.baseLower,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
  | more n _ ih =>
      rw [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer]
      have hinv : s⁻¹ = (s ^ (1 : ℝ))⁻¹ := by norm_num
      rw [← hinv]
      have hlower : lower β s (n + 2) =
          MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.recursionLower β s (n + 2) := rfl
      rw [hlower]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      rw [ih]
      norm_num [MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]

end

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

abbrev suzukiParityDomainOne := KappaOneModel.parityDomain

theorem suzukiLayer_one_continuousOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ContinuousOn (suzukiLayer 1 β n) (suzukiParityDomainOne β n) := by
  exact (KappaOneModel.continuousOn_parityDomain hβ n).congr
    (fun s _ => (KappaOneModel.layer_eq_suzukiLayer β n s).symm)

theorem suzukiLayer_one_nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∀ s ∈ suzukiParityDomainOne β n, 0 ≤ suzukiLayer 1 β n s := by
  simpa only [KappaOneModel.layer_eq_suzukiLayer] using
    KappaOneModel.nonneg_on_parityDomain hβ n

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteSourceLayerProp93

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open KappaOneModel

noncomputable section

theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simpa [dPowDensity, Nat.cast_add, Nat.cast_ofNat] using
    suzukiLayerNumerator_succ_succ (1 : ℝ) β s k

private lemma wu239_parityDomain_eq_of_mod_eq {β : ℝ} {m n : ℕ}
    (h : m % 2 = n % 2) : parityDomain β m = parityDomain β n := by
  simp only [parityDomain, h]

private lemma wu239_sourceTerm_continuousOn {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    ContinuousOn (fun s => if n % 2 = N % 2 then suzukiLayer 1 β n s else 0)
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, ite_true]
    have hn := continuousOn_parityDomain hβ n
    rw [wu239_parityDomain_eq_of_mod_eq h] at hn
    exact hn.congr fun s _ => (layer_eq_suzukiLayer β n s).symm
  · simp only [h, ite_false]
    exact continuousOn_const

private lemma wu239_sourceTerm_nonneg {β : ℝ} (hβ : 1 < β) (N n : ℕ)
    {s : ℝ} (hs : s ∈ parityDomain β N) :
    0 ≤ (if n % 2 = N % 2 then suzukiLayer 1 β n s else 0) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, ite_true]
    rw [← layer_eq_suzukiLayer]
    apply nonneg_on_parityDomain hβ n s
    rwa [wu239_parityDomain_eq_of_mod_eq h]
  · simp [h]

private lemma wu239_sourceTerm_weighted_antitone {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    AntitoneOn
      (fun s => s * (if n % 2 = N % 2 then suzukiLayer 1 β n s else 0))
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, ite_true]
    have hn := weighted_antitoneOn_parityDomain hβ n
    rw [wu239_parityDomain_eq_of_mod_eq h] at hn
    intro s hs t ht hst
    simpa only [← layer_eq_suzukiLayer] using hn hs ht hst
  · simp only [h, ite_false, mul_zero]
    intro s hs t ht hst
    exact le_rfl

private lemma wu239_sourceTerm_antitone {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    AntitoneOn
      (fun s => if n % 2 = N % 2 then suzukiLayer 1 β n s else 0)
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, ite_true]
    have hn := antitoneOn_parityDomain hβ n
    rw [wu239_parityDomain_eq_of_mod_eq h] at hn
    intro s hs t ht hst
    simpa only [← layer_eq_suzukiLayer] using hn hs ht hst
  · simp only [h, ite_false]
    intro s hs t ht hst
    exact le_rfl

theorem finiteSourceLayer_continuousOn_parityDomain {β : ℝ} (hβ : 1 < β)
    (N : ℕ) : ContinuousOn (finiteSourceLayer 1 β N) (parityDomain β N) := by
  classical
  unfold finiteSourceLayer
  exact continuousOn_finsetSum _ fun n _ => wu239_sourceTerm_continuousOn hβ N n

theorem finiteSourceLayer_nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β)
    (N : ℕ) {s : ℝ} (hs : s ∈ parityDomain β N) :
    0 ≤ finiteSourceLayer 1 β N s := by
  unfold finiteSourceLayer
  exact Finset.sum_nonneg fun n _ => wu239_sourceTerm_nonneg hβ N n hs

theorem finiteSourceLayer_weighted_antitoneOn_parityDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (fun s => s * finiteSourceLayer 1 β N s) (parityDomain β N) := by
  intro s hs t ht hst
  unfold finiteSourceLayer
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ =>
    wu239_sourceTerm_weighted_antitone hβ N n hs ht hst

theorem finiteSourceLayer_antitoneOn_parityDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (finiteSourceLayer 1 β N) (parityDomain β N) := by
  intro s hs t ht hst
  unfold finiteSourceLayer
  exact Finset.sum_le_sum fun n _ => wu239_sourceTerm_antitone hβ N n hs ht hst

theorem finiteSourceLayer_eq_zero_of_le (β : ℝ) (N : ℕ) {s : ℝ}
    (hs : β + N ≤ s) : finiteSourceLayer 1 β N s = 0 := by
  classical
  unfold finiteSourceLayer
  apply Finset.sum_eq_zero
  intro n hn
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hβnN : β + (n : ℝ) ≤ β + (N : ℝ) := by linarith
  have hns : β + n ≤ s := hβnN.trans hs
  rw [suzukiLayer_eq_zero_of_le 1 β n hns]
  split <;> rfl

theorem finiteSourceLayer_add_two (β : ℝ) (N : ℕ) (s : ℝ) :
    finiteSourceLayer 1 β (N + 2) s =
      finiteSourceLayer 1 β N s + suzukiLayer 1 β (N + 2) s := by
  unfold finiteSourceLayer
  have hpar : (N + 2) % 2 = N % 2 := by omega
  rw [hpar]
  rw [show N + 2 = (N + 1) + 1 by omega]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1 + 1)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  have hskip : (N + 1) % 2 ≠ N % 2 := by omega
  have htake : (N + 1 + 1) % 2 = N % 2 := by omega
  simp only [hskip, htake, ite_false, ite_true, add_zero]

end

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ErrorObjects

open scoped Classical BigOperators

open Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144KappaOne

inductive ErrorSign
  | plus
  | minus
  deriving DecidableEq, Repr

namespace ErrorSign

def opposite : ErrorSign → ErrorSign
  | .plus => .minus
  | .minus => .plus

def ofDepth (N : ℕ) : ErrorSign := if Odd N then .plus else .minus

@[simp] theorem ofDepth_of_odd {N : ℕ} (hN : Odd N) : ofDepth N = .plus := by
  simp [ofDepth, hN]

@[simp] theorem ofDepth_of_even {N : ℕ} (hN : Even N) : ofDepth N = .minus := by
  have hnodd : ¬ Odd N := Nat.not_odd_iff_even.mpr hN
  simp [ofDepth, hnodd]

def epsilon : ErrorSign → ℝ
  | .plus => 1
  | .minus => 0

theorem ofDepth_pred_eq_opposite {N : ℕ} (hN : 1 ≤ N) :
    ofDepth (N - 1) = (ofDepth N).opposite := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hPredOdd : Odd (N - 1) := by
      obtain ⟨k, hk⟩ := hEven
      have hkpos : 0 < k := by omega
      refine ⟨k - 1, ?_⟩
      omega
    simp [ofDepth_of_even hEven, ofDepth_of_odd hPredOdd, opposite]
  · have hPredEven : Even (N - 1) := by
      obtain ⟨k, hk⟩ := hOdd
      refine ⟨k, ?_⟩
      omega
    simp [ofDepth_of_odd hOdd, ofDepth_of_even hPredEven, opposite]

end ErrorSign

structure Section13HatLayers where
  betaHat : ℝ
  Tplus : ℝ → ℝ
  Tminus : ℝ → ℝ

def Section13HatLayers.T (H : Section13HatLayers) : ErrorSign → ℝ → ℝ
  | .plus => H.Tplus
  | .minus => H.Tminus

def Section13HatLayers.kappaHat (_H : Section13HatLayers) : ℝ := 1

noncomputable def errorEnvelope
    (H : Section13HatLayers) (N : ℕ) (D d s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ s *
    s ^ (H.kappaHat - 1 + 1) * H.T (ErrorSign.ofDepth N) s

noncomputable def qD
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ (s - 1) *
    (s - 1) ^ (H.kappaHat - 1 + 1) * H.T sign (s - 1) *
      (s / (s - 1)) ^ Δ

noncomputable def lambda
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) : ℝ :=
  (1 + (t + ε) ^ d / Real.log D) ^ t *
    t ^ (H.kappaHat + 1) * H.T sign t

theorem errorEnvelope_odd {N : ℕ} (hN : Odd N) (H : Section13HatLayers) (D d s : ℝ) :
    errorEnvelope H N D d s =
      (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s := by
  simp [errorEnvelope, Section13HatLayers.kappaHat, ErrorSign.ofDepth_of_odd hN,
    Section13HatLayers.T]

theorem errorEnvelope_even {N : ℕ} (hN : Even N) (H : Section13HatLayers) (D d s : ℝ) :
    errorEnvelope H N D d s =
      (1 + s ^ d / Real.log D) ^ s * s * H.Tminus s := by
  simp [errorEnvelope, Section13HatLayers.kappaHat, ErrorSign.ofDepth_of_even hN,
    Section13HatLayers.T]

theorem equation14_13_source_normalization
    (H : Section13HatLayers) {N : ℕ} (hN : 1 ≤ N) (x d s : ℝ) :
    errorEnvelope H (N - 1) x d (s - 1) =
      (1 + (s - 1) ^ d / Real.log x) ^ (s - 1) *
        (s - 1) *
          H.T (ErrorSign.ofDepth N).opposite (s - 1) := by
  unfold errorEnvelope Section13HatLayers.kappaHat
  rw [ErrorSign.ofDepth_pred_eq_opposite hN]
  norm_num [Real.rpow_one]

def Claim14_13PointwisePremise
    (H : Section13HatLayers) (N : ℕ) (D d Δ s x : ℝ) : Prop :=
  errorEnvelope H (N - 1) x d (s - 1) * (Real.log x) ^ (-Δ) ≤
    (Real.log D) ^ (-Δ) * qD H (ErrorSign.ofDepth N).opposite D d Δ s

theorem equation14_14
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    qD H sign D d Δ t * t =
      (1 + t ^ d / Real.log D) ^ (t - 1) *
        (t - 1) ^ (H.kappaHat + 1) * H.T sign (t - 1) *
          (t / (t - 1)) ^ (1 + Δ) := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hratio : 0 < t / (t - 1) := div_pos ht0 htm0
  rw [qD]
  rw [show H.kappaHat - 1 + 1 = H.kappaHat by ring]
  rw [Real.rpow_add htm0, Real.rpow_add hratio]
  rw [Real.rpow_one, Real.rpow_one]
  field_simp

theorem equation14_15
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    lambda H sign D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) =
      qD H sign D d Δ t * t := by
  rw [lambda]
  norm_num
  exact (equation14_14 H sign D d Δ t ht).symm

private lemma wu244_errorBase_pos {D d s : ℝ} (hD : 1 < D) (hs : 0 ≤ s) :
    0 < 1 + s ^ d / Real.log D := by
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.rpow_nonneg hs _) (Real.log_pos hD).le)

theorem errorEnvelope_nonneg
    (H : Section13HatLayers) (N : ℕ) {D d s : ℝ}
    (hD : 1 < D) (hs : 0 ≤ s) (hT : 0 ≤ H.T (ErrorSign.ofDepth N) s) :
    0 ≤ errorEnvelope H N D d s := by
  unfold errorEnvelope
  have hbase : 0 ≤ 1 + s ^ d / Real.log D := (wu244_errorBase_pos hD hs).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hs _)) hT

theorem lambda_nonneg
    (H : Section13HatLayers) (sign : ErrorSign) {D d ε t : ℝ}
    (hD : 1 < D) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hT : 0 ≤ H.T sign t) :
    0 ≤ lambda H sign D d ε t := by
  unfold lambda
  have hte : 0 ≤ t + ε := add_nonneg ht hε
  have hbase : 0 ≤ 1 + (t + ε) ^ d / Real.log D := (wu244_errorBase_pos hD hte).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg ht _)) hT

theorem qD_pos
    (H : Section13HatLayers) (sign : ErrorSign) {D d Δ s : ℝ}
    (hD : 1 < D) (hs : 1 < s) (hT : 0 < H.T sign (s - 1)) :
    0 < qD H sign D d Δ s := by
  unfold qD
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsm0 : 0 < s - 1 := sub_pos.mpr hs
  have hbase : 0 < 1 + s ^ d / Real.log D := wu244_errorBase_pos hD hs0.le
  exact mul_pos
    (mul_pos
      (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos hsm0 _)) hT)
    (Real.rpow_pos_of_pos (div_pos hs0 hsm0) _)

theorem lambda_pos
    (H : Section13HatLayers) (sign : ErrorSign) {D d ε t : ℝ}
    (hD : 1 < D) (hε : 0 ≤ ε) (ht : 0 < t) (hT : 0 < H.T sign t) :
    0 < lambda H sign D d ε t := by
  unfold lambda
  have hte : 0 < t + ε := add_pos_of_pos_of_nonneg ht hε
  have hbase : 0 < 1 + (t + ε) ^ d / Real.log D := wu244_errorBase_pos hD hte.le
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos ht _)) hT

def Claim14_6_MonotoneLambdaPremise
    (H : Section13HatLayers) (D d σ : ℝ) : Prop :=
  ∀ sign ε, ε = 0 ∨ ε = 1 →
    AntitoneOn (lambda H sign D d ε) (Icc (H.betaHat + sign.epsilon) σ)

def Claim14_6_MonotoneQPremise
    (H : Section13HatLayers) (D d Δ σ : ℝ) : Prop :=
  ∀ sign : ErrorSign,
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t)
      (Ioc (H.betaHat + sign.epsilon) σ)

end SuzukiLemma144KappaOne

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13HatLayersKappaOne

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

def weightedHat (H : Section13HatLayers) (sign : ErrorSign) (s : ℝ) : ℝ :=
  s ^ 2 * H.T sign s

structure Section13HatContract (H : Section13HatLayers) (β : ℝ) : Prop where
  betaHat_eq : H.betaHat = β
  beta_gt_one : 1 < β
  continuous : ∀ sign, ContinuousOn (H.T sign) (Ioi 0)
  positive : ∀ sign s, 0 < s → 0 < H.T sign s
  initial_plus : ∀ s, 0 < s → s ≤ β + 1 → weightedHat H .plus s = β - 1
  initial_minus : ∀ s, 0 < s → s ≤ β → weightedHat H .minus s = β
  dde : ∀ sign s, β + sign.epsilon < s →
    HasDerivAt (weightedHat H sign) (-s * H.T sign.opposite (s - 1)) s
  weighted_tendsto_zero : ∀ sign,
    Tendsto (weightedHat H sign) atTop (𝓝 0)

@[simp] theorem lambda_eq_perturb_mul_weightedHat
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) :
    lambda H sign D d ε t =
      (1 + (t + ε) ^ d / Real.log D) ^ t * weightedHat H sign t := by
  norm_num [lambda, weightedHat, Section13HatLayers.kappaHat]
  ac_rfl

theorem AntitoneOn.mul_nonneg_on {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : AntitoneOn f S) (hg : AntitoneOn g S)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hg0 : ∀ x ∈ S, 0 ≤ g x) :
    AntitoneOn (fun x => f x * g x) S := by
  intro x hx y hy hxy
  exact mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 y hy) (hf0 x hx)

theorem ratio_rpow_antitoneOn_Ioi {Δ : ℝ} (hΔ : -1 ≤ Δ) :
    AntitoneOn (fun t : ℝ => (t / (t - 1)) ^ (1 + Δ)) (Ioi 1) := by
  intro x hx y hy hxy
  have hxm : 0 < x - 1 := sub_pos.mpr hx
  have hym : 0 < y - 1 := sub_pos.mpr hy
  have hratio : y / (y - 1) ≤ x / (x - 1) := by
    rw [div_le_div_iff₀ hym hxm]
    nlinarith
  exact Real.rpow_le_rpow
    (div_nonneg (zero_lt_one.trans hy).le (sub_nonneg.mpr hy.le)) hratio (by linarith)

theorem qD_mul_antitoneOn_of_factors
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ) {S : Set ℝ}
    (hLambda : AntitoneOn (fun t => lambda H sign.opposite D d 1 (t - 1)) S)
    (hRatio : AntitoneOn (fun t : ℝ => (t / (t - 1)) ^ (1 + Δ)) S)
    (hLambda0 : ∀ t ∈ S, 0 ≤ lambda H sign.opposite D d 1 (t - 1))
    (hRatio0 : ∀ t ∈ S, 0 ≤ (t / (t - 1)) ^ (1 + Δ))
    (hgt1 : ∀ t ∈ S, 1 < t) :
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t) S := by
  intro x hx y hy hxy
  change qD H sign.opposite D d Δ y * y ≤ qD H sign.opposite D d Δ x * x
  rw [← equation14_15 H sign.opposite D d Δ x (hgt1 x hx),
      ← equation14_15 H sign.opposite D d Δ y (hgt1 y hy)]
  exact AntitoneOn.mul_nonneg_on hLambda hRatio hLambda0 hRatio0 hx hy hxy

theorem qD_mul_antitoneOn_of_shifted_lambda
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ) {S : Set ℝ}
    (hΔ : -1 ≤ Δ) (hS : S ⊆ Ioi (1 : ℝ))
    (hLambda : AntitoneOn (fun t => lambda H sign.opposite D d 1 (t - 1)) S)
    (hLambda0 : ∀ t ∈ S, 0 ≤ lambda H sign.opposite D d 1 (t - 1)) :
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t) S := by
  apply qD_mul_antitoneOn_of_factors H sign D d Δ hLambda
  · exact (ratio_rpow_antitoneOn_Ioi hΔ).mono hS
  · exact hLambda0
  · intro t ht
    exact Real.rpow_nonneg
      (div_nonneg (zero_lt_one.trans (hS ht)).le (sub_nonneg.mpr (hS ht).le)) _
  · exact fun t ht => hS ht

def hatTailIntegrand (H : Section13HatLayers) (sign : ErrorSign) (t : ℝ) : ℝ :=
  t * H.T sign.opposite (t - 1)

theorem integrableOn_hatTailIntegrand_Ioi
    {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon < a) :
    IntegrableOn (hatTailIntegrand H sign) (Ioi a) := by
  let f : ℝ → ℝ := weightedHat H sign
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
  have hcont : ContinuousWithinAt f (Ici a) a :=
    (hH.dde sign a ha).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
  have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := by
      have hβ : 1 < β := hH.beta_gt_one
      have hax : a < x := hx
      cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
      (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
  have hi : IntegrableOn f' (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero sign)
  have hineg := hi.neg
  change IntegrableOn (fun t => -f' t) (Ioi a) at hineg
  dsimp only [f'] at hineg
  simpa only [neg_neg] using hineg

theorem integral_Ioi_hatTailIntegrand
    {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon < a) :
    (∫ t in Ioi a, hatTailIntegrand H sign t) = weightedHat H sign a := by
  let f : ℝ → ℝ := weightedHat H sign
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
  have hcont : ContinuousWithinAt f (Ici a) a :=
    (hH.dde sign a ha).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
  have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := by
      have hβ : 1 < β := hH.beta_gt_one
      have hax : a < x := hx
      cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
      (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero sign)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146Integral

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

lemma continuousOn_qD_Icc_of_contract
    {H : Section13HatLayers} {β D d Δ s σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hD : 1 < D) (hs : 1 < s) :
    ContinuousOn (qD H sign D d Δ) (Icc s σ) := by
  unfold qD
  have hlog : 0 < Real.log D := Real.log_pos hD
  have htpos : ∀ t ∈ Icc s σ, 0 < t := fun t ht => (zero_lt_one.trans hs).trans_le ht.1
  have htmpos : ∀ t ∈ Icc s σ, 0 < t - 1 := fun t ht => sub_pos.mpr (hs.trans_le ht.1)
  have htpow : ContinuousOn (fun t : ℝ => t ^ d) (Icc s σ) :=
    continuousOn_id.rpow continuousOn_const (fun t ht => Or.inl (ne_of_gt (htpos t ht)))
  have hbase : ContinuousOn (fun t : ℝ => 1 + t ^ d / Real.log D) (Icc s σ) :=
    continuousOn_const.add (htpow.div_const _)
  have hbasePos : ∀ t ∈ Icc s σ, 0 < 1 + t ^ d / Real.log D := by
    intro t ht
    have : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (htpos t ht).le _) hlog.le
    linarith
  have houter : ContinuousOn
      (fun t : ℝ => (1 + t ^ d / Real.log D) ^ (t - 1)) (Icc s σ) :=
    hbase.rpow (continuousOn_id.sub continuousOn_const)
      (fun t ht => Or.inl (ne_of_gt (hbasePos t ht)))
  have hshift : ContinuousOn (fun t : ℝ => (t - 1) ^ (H.kappaHat - 1 + 1))
      (Icc s σ) :=
    (continuousOn_id.sub continuousOn_const).rpow continuousOn_const
      (fun t ht => Or.inl (ne_of_gt (htmpos t ht)))
  have hratio : ContinuousOn (fun t : ℝ => t / (t - 1)) (Icc s σ) :=
    continuousOn_id.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => ne_of_gt (htmpos t ht))
  have hratioPow : ContinuousOn (fun t : ℝ => (t / (t - 1)) ^ Δ) (Icc s σ) :=
    hratio.rpow continuousOn_const (fun t ht =>
      Or.inl (ne_of_gt (div_pos (htpos t ht) (htmpos t ht))))
  have hTshift : ContinuousOn (fun t : ℝ => H.T sign (t - 1)) (Icc s σ) := by
    exact (hH.continuous sign).comp (continuousOn_id.sub continuousOn_const) (by
      intro t ht
      exact sub_pos.mpr (hs.trans_le ht.1))
  exact ((houter.mul hshift).mul hTshift).mul hratioPow

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146Quantitative

open Set Filter Topology

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def perturbation (D d ε t : ℝ) : ℝ :=
  (1 + (t + ε) ^ d / Real.log D) ^ t

lemma tendsto_fixed_perturbation
    (d t : ℝ) :
    Tendsto (fun D : ℝ => perturbation D d 0 t) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun D : ℝ => t ^ d / Real.log D) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop (t ^ d)
  have hbase : Tendsto (fun D : ℝ => 1 + t ^ d / Real.log D) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv
  simpa [perturbation] using hbase.rpow_const (Or.inl one_ne_zero)

noncomputable def perturbationSlope (D d ε t : ℝ) : ℝ :=
  Real.log (1 + (t + ε) ^ d / Real.log D) +
    t * (d * (t + ε) ^ (d - 1) / Real.log D) /
      (1 + (t + ε) ^ d / Real.log D)

lemma perturbationSlope_le
    {D d ε t σ : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (htσ : t ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    perturbationSlope D d ε t ≤
      (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
  let x := t + ε
  let u := x ^ d / Real.log D
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx1
  have hu0 : 0 ≤ u := div_nonneg (Real.rpow_nonneg hx0 _) hlog.le
  have hB1 : 1 ≤ 1 + u := by linarith
  have hBpos : 0 < 1 + u := lt_of_lt_of_le (by norm_num) hB1
  have hlogB : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos hBpos]
  have hxm : x ^ (d - 1) ≤ x ^ d :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hnum0 : 0 ≤ d * x ^ (d - 1) / Real.log D :=
    div_nonneg (mul_nonneg hd (Real.rpow_nonneg hx0 _)) hlog.le
  have hdiv : (d * x ^ (d - 1) / Real.log D) / (1 + u) ≤
      d * x ^ (d - 1) / Real.log D := div_le_self hnum0 hB1
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hσ0 : 0 ≤ σ := ht0.trans htσ
  have hterm1 : (t * (d * x ^ (d - 1) / Real.log D)) / (1 + u) ≤
      σ * (d * x ^ d / Real.log D) := by
    rw [show (t * (d * x ^ (d - 1) / Real.log D)) / (1 + u) =
      t * ((d * x ^ (d - 1) / Real.log D) / (1 + u)) by ring]
    calc
      t * ((d * x ^ (d - 1) / Real.log D) / (1 + u)) ≤
          t * (d * x ^ (d - 1) / Real.log D) :=
        mul_le_mul_of_nonneg_left hdiv ht0
      _ ≤ t * (d * x ^ d / Real.log D) := by
        gcongr
      _ ≤ σ * (d * x ^ d / Real.log D) := by
        gcongr
  have hxσ : x ≤ σ + 1 := by dsimp [x]; linarith
  have hxpow : x ^ d ≤ (σ + 1) ^ d :=
    Real.rpow_le_rpow hx0 hxσ hd
  dsimp [perturbationSlope, x, u] at *
  calc
    Real.log (1 + (t + ε) ^ d / Real.log D) +
        t * (d * (t + ε) ^ (d - 1) / Real.log D) /
          (1 + (t + ε) ^ d / Real.log D) ≤
        (t + ε) ^ d / Real.log D +
          σ * (d * (t + ε) ^ d / Real.log D) := add_le_add hlogB hterm1
    _ = (1 + σ * d) * (t + ε) ^ d / Real.log D := by ring
    _ ≤ (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
      gcongr

private lemma wu248_rpow_deriv_factor {B F t : ℝ} (hB : 0 < B) :
    F * t * B ^ (t - 1) + B ^ t * Real.log B =
      B ^ t * (Real.log B + t * F / B) := by
  rw [Real.rpow_sub hB, Real.rpow_one]
  field_simp [ne_of_gt hB]
  ring

lemma hasDerivAt_perturbation
    {D d ε t : ℝ} (hlog : 0 < Real.log D) (hte : 0 < t + ε) :
    HasDerivAt (perturbation D d ε)
      (perturbation D d ε t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D))) t := by
  let B : ℝ → ℝ := fun x => 1 + (x + ε) ^ d / Real.log D
  have hpow0 := ((hasDerivAt_id t).add_const ε).rpow_const
    (p := d) (Or.inl (ne_of_gt hte))
  have hpow : HasDerivAt (fun x : ℝ => (x + ε) ^ d)
      (d * (t + ε) ^ (d - 1)) t := by
    convert hpow0 using 1 <;> simp only [id_eq]; ring
  have hB : HasDerivAt B (d * (t + ε) ^ (d - 1) / Real.log D) t := by
    simpa [B] using hpow.div_const (Real.log D) |>.const_add 1
  have hBpos : 0 < B t := by
    dsimp [B]
    have hu : 0 ≤ (t + ε) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hte.le _) hlog.le
    linarith
  have hout := hB.rpow (hasDerivAt_id t) hBpos
  have hout' : HasDerivAt (fun x => B x ^ x)
      ((d * (t + ε) ^ (d - 1) / Real.log D) * t * B t ^ (t - 1) +
        B t ^ t * Real.log (B t)) t := by
    simpa only [id_eq, one_mul] using hout
  have hfac := wu248_rpow_deriv_factor (B := B t)
    (F := d * (t + ε) ^ (d - 1) / Real.log D) (t := t) hBpos
  rw [show perturbation D d ε = fun x => B x ^ x by rfl]
  change HasDerivAt (fun x => B x ^ x)
    (B t ^ t * (Real.log (B t) +
      t * (d * (t + ε) ^ (d - 1) / Real.log D) / B t)) t
  rw [← hfac]
  exact hout'

lemma hasDerivAt_lambda_of_contract
    {H : Section13HatLayers} {β D d ε t : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (hte : 0 < t + ε)
    (hthreshold : β + sign.epsilon < t) :
    HasDerivAt (lambda H sign D d ε)
      (perturbation D d ε t *
        (weightedHat H sign t *
          (Real.log (1 + (t + ε) ^ d / Real.log D) +
            t * (d * (t + ε) ^ (d - 1) / Real.log D) /
              (1 + (t + ε) ^ d / Real.log D)) -
          t * H.T sign.opposite (t - 1))) t := by
  have hfun : lambda H sign D d ε =
      fun x => perturbation D d ε x * weightedHat H sign x := by
    funext x
    simp only [lambda_eq_perturb_mul_weightedHat, perturbation]
  rw [hfun]
  change HasDerivAt (perturbation D d ε * weightedHat H sign)
    (perturbation D d ε t *
      (weightedHat H sign t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D)) -
        t * H.T sign.opposite (t - 1))) t
  have hp := hasDerivAt_perturbation (d := d) hlog hte
  have hw := hH.dde sign t hthreshold
  have hprod := hp.mul hw
  rw [show perturbation D d ε t *
      (weightedHat H sign t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D)) -
        t * H.T sign.opposite (t - 1)) =
      perturbation D d ε t *
          (Real.log (1 + (t + ε) ^ d / Real.log D) +
            t * (d * (t + ε) ^ (d - 1) / Real.log D) /
              (1 + (t + ε) ^ d / Real.log D)) * weightedHat H sign t +
        perturbation D d ε t * (-t * H.T sign.opposite (t - 1)) by ring]
  exact hprod

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146ShortInterval

open Set Filter Topology

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

private lemma wu249_hasDerivAt_shifted_perturbation
    {D d t : ℝ} (hlog : 0 < Real.log D) (ht : 1 < t) :
    HasDerivAt (fun x => perturbation D d 1 (x - 1))
      (perturbation D d 1 (t - 1) * perturbationSlope D d 1 (t - 1)) t := by
  simpa only [Function.comp_def, id_eq, one_mul, mul_one, perturbationSlope, sub_add_cancel] using
    ((hasDerivAt_perturbation (D := D) (d := d) (ε := 1)
      (t := t - 1) hlog (by linarith)).comp t ((hasDerivAt_id t).sub_const 1))

private lemma wu249_hasDerivAt_ratio_rpow
    {Δ t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => (x / (x - 1)) ^ (1 + Δ))
      (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hr : 0 < t / (t - 1) := div_pos ht0 htm0
  have hq : HasDerivAt (fun x : ℝ => x / (x - 1)) (-1 / (t - 1) ^ 2) t := by
    have h' : HasDerivAt (fun x : ℝ => x / (x - 1))
        ((1 * (t - 1) - t * 1) / (t - 1) ^ 2) t :=
      (hasDerivAt_id t).div ((hasDerivAt_id t).sub_const 1) (ne_of_gt htm0)
    apply h'.congr_deriv
    ring
  have hp := hq.rpow_const (p := 1 + Δ) (Or.inl (ne_of_gt hr))
  convert hp using 1
  rw [Real.rpow_sub_one (ne_of_gt hr)]
  field_simp [ne_of_gt ht0, ne_of_gt htm0, ne_of_gt hr]

lemma perturbationSlope_shift_one_le
    {D d u σ : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (huσ : u ≤ σ) :
    perturbationSlope D d 1 u ≤
      (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
  let x := u + 1
  let z := x ^ d / Real.log D
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg hx0 _) hlog.le
  have hB1 : 1 ≤ 1 + z := by linarith
  have hlogB : Real.log (1 + z) ≤ z := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hB1)]
  have hxm : x ^ (d - 1) ≤ x ^ d :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hnum0 : 0 ≤ d * x ^ (d - 1) / Real.log D :=
    div_nonneg (mul_nonneg hd (Real.rpow_nonneg hx0 _)) hlog.le
  have hdiv : (d * x ^ (d - 1) / Real.log D) / (1 + z) ≤
      d * x ^ (d - 1) / Real.log D := div_le_self hnum0 hB1
  have hσ0 : 0 ≤ σ := hu.trans huσ
  have hterm : u * (d * x ^ (d - 1) / Real.log D) / (1 + z) ≤
      σ * (d * x ^ d / Real.log D) := by
    rw [show u * (d * x ^ (d - 1) / Real.log D) / (1 + z) =
      u * ((d * x ^ (d - 1) / Real.log D) / (1 + z)) by ring]
    calc
      _ ≤ u * (d * x ^ (d - 1) / Real.log D) :=
        mul_le_mul_of_nonneg_left hdiv hu
      _ ≤ u * (d * x ^ d / Real.log D) := by gcongr
      _ ≤ σ * (d * x ^ d / Real.log D) := by gcongr
  have hxσ : x ≤ σ + 1 := by dsimp [x]; linarith
  have hxpow : x ^ d ≤ (σ + 1) ^ d := Real.rpow_le_rpow hx0 hxσ hd
  dsimp [perturbationSlope, x, z] at *
  calc
    Real.log (1 + (u + 1) ^ d / Real.log D) +
        u * (d * (u + 1) ^ (d - 1) / Real.log D) /
          (1 + (u + 1) ^ d / Real.log D) ≤
        (u + 1) ^ d / Real.log D +
          σ * (d * (u + 1) ^ d / Real.log D) := add_le_add hlogB hterm
    _ = (1 + σ * d) * (u + 1) ^ d / Real.log D := by ring
    _ ≤ (1 + σ * d) * (σ + 1) ^ d / Real.log D := by gcongr

lemma qD_mul_eq_short_minus
    {H : Section13HatLayers} {β D d Δ t : ℝ}
    (hH : Section13HatContract H β) (ht : 1 < t) (htop : t ≤ β + 2) :
    qD H ErrorSign.plus D d Δ t * t =
      (β - 1) * perturbation D d 1 (t - 1) *
        (t / (t - 1)) ^ (1 + Δ) := by
  rw [← equation14_15 H ErrorSign.plus D d Δ t ht]
  rw [lambda_eq_perturb_mul_weightedHat]
  rw [hH.initial_plus (t - 1) (by linarith) (by linarith)]
  simp only [perturbation]
  ring

lemma qD_mul_antitoneOn_short_minus
    {H : Section13HatLayers} {β D d Δ τ σ ρ : ℝ}
    (hH : Section13HatContract H β)
    (hd : 0 ≤ d) (_hΔ : -1 ≤ Δ) (hρ : 0 < ρ)
    (hlog : 0 < Real.log D)
    (hDlarge : (1 + σ * d) * (σ + 1) ^ d ≤ ρ * Real.log D)
    (hτlower : β ≤ τ) (hτupper : τ ≤ β + 2) (hτσ : τ ≤ σ)
    (hshort : ρ * (σ * (σ - 1)) ≤ 1 + Δ) :
    AntitoneOn (fun t => qD H ErrorSign.plus D d Δ t * t) (Ioc β τ) := by
  have hβ1 : 1 < β := hH.beta_gt_one
  let f : ℝ → ℝ := fun t =>
    (β - 1) * perturbation D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ)
  have hEq : ∀ t ∈ Ioc β τ, qD H ErrorSign.plus D d Δ t * t = f t := by
    intro t ht
    exact qD_mul_eq_short_minus hH (hβ1.trans ht.1) (ht.2.trans hτupper)
  have hf : AntitoneOn f (Icc β τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc β τ)
    · intro t ht
      have ht1 : 1 < t := hβ1.trans_le ht.1
      exact ((((wu249_hasDerivAt_shifted_perturbation hlog ht1).const_mul (β - 1)).mul
        (wu249_hasDerivAt_ratio_rpow ht1)).continuousAt.continuousWithinAt)
    · intro t ht
      have htI : t ∈ Icc β τ := interior_subset ht
      have ht1 : 1 < t := hβ1.trans_le htI.1
      exact (((wu249_hasDerivAt_shifted_perturbation hlog ht1).const_mul (β - 1)).mul
        (wu249_hasDerivAt_ratio_rpow ht1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI : t ∈ Icc β τ := interior_subset ht
      have htβ : β < t := by
        rw [interior_Icc] at ht
        exact ht.1
      have ht1 : 1 < t := hβ1.trans htβ
      have htσ : t ≤ σ := htI.2.trans hτσ
      have hslope := perturbationSlope_shift_one_le (D := D) (d := d)
        (u := t - 1) (σ := σ) hlog hd (by linarith) (by linarith)
      have hC : (1 + σ * d) * (σ + 1) ^ d / Real.log D ≤ ρ :=
        (div_le_iff₀ hlog).2 (by simpa [mul_comm] using hDlarge)
      have hslopeρ : perturbationSlope D d 1 (t - 1) ≤ ρ := hslope.trans hC
      have htt : 0 < t * (t - 1) := mul_pos (zero_lt_one.trans ht1) (sub_pos.mpr ht1)
      have httσ : t * (t - 1) ≤ σ * (σ - 1) := by nlinarith
      have hratio : ρ ≤ (1 + Δ) / (t * (t - 1)) := by
        rw [le_div_iff₀ htt]
        calc
          ρ * (t * (t - 1)) ≤ ρ * (σ * (σ - 1)) :=
            mul_le_mul_of_nonneg_left httσ hρ.le
          _ ≤ 1 + Δ := hshort
      have hbracket : perturbationSlope D d 1 (t - 1) -
          (1 + Δ) / (t * (t - 1)) ≤ 0 := by linarith
      have hp0 : 0 ≤ perturbation D d 1 (t - 1) := by
        apply Real.rpow_nonneg
        have : 0 ≤ t ^ d / Real.log D :=
          div_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht1).le _) hlog.le
        simpa [perturbation] using (show 0 ≤ 1 + t ^ d / Real.log D by linarith)
      have hr0 : 0 ≤ (t / (t - 1)) ^ (1 + Δ) := Real.rpow_nonneg
        (div_nonneg (zero_lt_one.trans ht1).le (sub_pos.mpr ht1).le) _
      have hβ0 : 0 ≤ β - 1 := by linarith
      have hderiv : deriv f t =
          ((β - 1) * perturbation D d 1 (t - 1)) *
              perturbationSlope D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) +
            ((β - 1) * perturbation D d 1 (t - 1)) *
              (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) := by
        have hraw := (((wu249_hasDerivAt_shifted_perturbation
          (D := D) (d := d) (t := t) hlog ht1).const_mul (β - 1)).mul
          (wu249_hasDerivAt_ratio_rpow (Δ := Δ) (t := t) ht1)).deriv
        change deriv ((fun y => (β - 1) * perturbation D d 1 (y - 1)) *
          fun x => (x / (x - 1)) ^ (1 + Δ)) t = _
        rw [hraw]
        ring
      rw [hderiv]
      rw [show ((β - 1) * perturbation D d 1 (t - 1)) *
              perturbationSlope D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) +
            ((β - 1) * perturbation D d 1 (t - 1)) *
              (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) =
          (β - 1) * perturbation D d 1 (t - 1) *
            (t / (t - 1)) ^ (1 + Δ) *
              (perturbationSlope D d 1 (t - 1) - (1 + Δ) / (t * (t - 1))) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hβ0 hp0) hr0) hbracket
  intro x hx y hy hxy
  change qD H ErrorSign.plus D d Δ y * y ≤ qD H ErrorSign.plus D d Δ x * x
  rw [hEq x hx, hEq y hy]
  exact hf ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma133WeightedTail

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

lemma integral_hatTailIntegrand_closedThreshold
    {H : Section13HatLayers} {β a b : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, hatTailIntegrand H sign t) =
      weightedHat H sign a - weightedHat H sign b := by
  let g : ℝ → ℝ := fun t => hatTailIntegrand H sign t
  let f : ℝ → ℝ := -weightedHat H sign
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have ha1 : 1 < a := by linarith [hH.beta_gt_one]
  have hTcont : ContinuousOn (H.T sign) (Icc a b) :=
    (hH.continuous sign).mono (by
      intro x hx
      exact (zero_lt_one.trans ha1).trans_le hx.1)
  have hfcont : ContinuousOn f (Icc a b) := by
    exact ((continuousOn_id.pow 2).mul hTcont).neg
  have hgcont : ContinuousOn g (Icc a b) := by
    apply continuousOn_id.mul
    exact (hH.continuous sign.opposite).comp
      (continuousOn_id.sub continuousOn_const) (by
        intro x hx
        exact sub_pos.mpr (ha1.trans_le hx.1))
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x := by
    intro x hx
    simpa [f, g, hatTailIntegrand, neg_mul] using
      (hH.dde sign x (lt_of_le_of_lt ha hx.1)).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    hfcont hderiv (hgcont.intervalIntegrable_of_Icc hab)
  change (∫ t in a..b, g t) = _
  rw [hFTC]
  change -weightedHat H sign b - (-weightedHat H sign a) = _
  ring

theorem lemma13_3_weightedTail_strict_closedRange
    {H : Section13HatLayers} {β θ s σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hθ : 0 ≤ θ) (hs : β + sign.epsilon ≤ s) (hsσ : s ≤ σ) :
    (∫ t in s..σ, ((t - 1) / t) ^ θ * hatTailIntegrand H sign t) <
      weightedHat H sign s := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hs1 : 1 < s := by linarith [hH.beta_gt_one]
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hWs : 0 < weightedHat H sign s :=
    mul_pos (sq_pos_of_pos hs0) (hH.positive sign s hs0)
  rcases hsσ.eq_or_lt with rfl | hsσlt
  · simpa using hWs
  · have hσ1 : 1 < σ := hs1.trans hsσlt
    have hWσ : 0 < weightedHat H sign σ := by
      have hσ0 : 0 < σ := zero_lt_one.trans hσ1
      exact mul_pos (sq_pos_of_pos hσ0) (hH.positive sign σ hσ0)
    have htailcont : ContinuousOn (hatTailIntegrand H sign) (Icc s σ) := by
      apply continuousOn_id.mul
      exact (hH.continuous sign.opposite).comp
        (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          exact sub_pos.mpr (hs1.trans_le ht.1))
    have hratio : ContinuousOn (fun t : ℝ => (t - 1) / t) (Icc s σ) :=
      (continuousOn_id.sub continuousOn_const).div continuousOn_id (by
        intro t ht
        exact ne_of_gt (hs0.trans_le ht.1))
    have hweightcont : ContinuousOn (fun t : ℝ => ((t - 1) / t) ^ θ) (Icc s σ) := by
      apply hratio.rpow continuousOn_const
      intro t ht
      left
      exact ne_of_gt (div_pos (sub_pos.mpr (hs1.trans_le ht.1))
        (hs0.trans_le ht.1))
    have hweightedcont : ContinuousOn
        (fun t : ℝ => ((t - 1) / t) ^ θ * hatTailIntegrand H sign t)
        (Icc s σ) := hweightcont.mul htailcont
    have hpoint : ∀ t ∈ Icc s σ,
        ((t - 1) / t) ^ θ * hatTailIntegrand H sign t ≤
          hatTailIntegrand H sign t := by
      intro t ht
      have ht1 : 1 < t := hs1.trans_le ht.1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hbase0 : 0 ≤ (t - 1) / t := (div_pos (sub_pos.mpr ht1) ht0).le
      have hbase1 : (t - 1) / t ≤ 1 := (div_le_one ht0).2 (by linarith)
      have hw1 : ((t - 1) / t) ^ θ ≤ 1 := Real.rpow_le_one hbase0 hbase1 hθ
      have htail0 : 0 ≤ hatTailIntegrand H sign t :=
        (mul_pos ht0 (hH.positive sign.opposite (t - 1) (sub_pos.mpr ht1))).le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 htail0
    have hmono :
        (∫ t in s..σ, ((t - 1) / t) ^ θ * hatTailIntegrand H sign t) ≤
          ∫ t in s..σ, hatTailIntegrand H sign t :=
      intervalIntegral.integral_mono_on hsσ
        (hweightedcont.intervalIntegrable_of_Icc hsσ)
        (htailcont.intervalIntegrable_of_Icc hsσ) hpoint
    have hfinite := integral_hatTailIntegrand_closedThreshold hH sign hs hsσ
    have hunweighted :
        (∫ t in s..σ, hatTailIntegrand H sign t) < weightedHat H sign s := by
      rw [hfinite]
      linarith
    exact hmono.trans_lt hunweighted

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13PQBridge

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

def section13Phat (H : Section13HatLayers) (s : ℝ) : ℝ :=
  H.T .plus s - H.T .minus s

set_option maxHeartbeats 800000 in

def section13Qhat (H : Section13HatLayers) (s : ℝ) : ℝ :=
  H.T .plus s + H.T .minus s

set_option maxHeartbeats 800000 in

theorem section13Hat_hasDerivAt
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {s : ℝ} (hs : 2 + sign.epsilon < s) :
    HasDerivAt (H.T sign)
      (-(2 * H.T sign s + H.T sign.opposite (s - 1)) / s) s := by
  have hs0 : s ≠ 0 := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hw := hH.dde sign s hs
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s)
  have hquot := hw.div hsquare (pow_ne_zero 2 hs0)
  have hfun : H.T sign =ᶠ[𝓝 s] weightedHat H sign / (fun x : ℝ => x ^ 2) := by
    filter_upwards [eventually_ne_nhds hs0] with x hx
    simp [weightedHat, hx]
  have hT := hquot.congr_of_eventuallyEq hfun
  apply hT.congr_deriv
  change
    ((-s * H.T sign.opposite (s - 1)) * s ^ 2 -
      (s ^ 2 * H.T sign s) * (2 * s)) / (s ^ 2) ^ 2 =
    -(2 * H.T sign s + H.T sign.opposite (s - 1)) / s
  field_simp [hs0]
  ring

set_option maxHeartbeats 800000 in

theorem section13Qhat_dde
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (section13Qhat H)
      (-(2 * section13Qhat H s + section13Qhat H (s - 1)) / s) s := by
  have hp := section13Hat_hasDerivAt hH .plus (by
    show 2 + ErrorSign.epsilon .plus < s
    norm_num [ErrorSign.epsilon]
    exact hs)
  have hm := section13Hat_hasDerivAt hH .minus (by simp [ErrorSign.epsilon]; linarith)
  change HasDerivAt (fun x => H.T .plus x + H.T .minus x) _ s
  apply (hp.add hm).congr_deriv
  dsimp [section13Qhat, ErrorSign.opposite]
  ring

set_option maxHeartbeats 800000 in

theorem section13Phat_dde
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (section13Phat H)
      (-(2 * section13Phat H s - section13Phat H (s - 1)) / s) s := by
  have hp := section13Hat_hasDerivAt hH .plus (by
    show 2 + ErrorSign.epsilon .plus < s
    norm_num [ErrorSign.epsilon]
    exact hs)
  have hm := section13Hat_hasDerivAt hH .minus (by simp [ErrorSign.epsilon]; linarith)
  change HasDerivAt (fun x => H.T .plus x - H.T .minus x) _ s
  apply (hp.sub hm).congr_deriv
  dsimp [section13Phat, ErrorSign.opposite]
  ring

set_option maxHeartbeats 800000 in

theorem section13Qhat_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2) :
    ContinuousOn (section13Qhat H) (Ioi 0) := by
  change ContinuousOn (fun s => H.T .plus s + H.T .minus s) (Ioi 0)
  exact (hH.continuous .plus).add (hH.continuous .minus)

set_option maxHeartbeats 800000 in

theorem section13Qhat_pos
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 0 < s) : 0 < section13Qhat H s := by
  exact add_pos (hH.positive .plus s hs) (hH.positive .minus s hs)

set_option maxHeartbeats 800000 in

theorem section13_comparison_of_P_abs_le
    {H : Section13HatLayers} {ρ s : ℝ} (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1)
    (hP : |section13Phat H s| ≤ ρ * section13Qhat H s) :
    ((1 - ρ) / 2) * section13Qhat H s ≤ H.T .plus s ∧
      H.T .plus s ≤ ((1 + ρ) / 2) * section13Qhat H s ∧
    ((1 - ρ) / 2) * section13Qhat H s ≤ H.T .minus s ∧
      H.T .minus s ≤ ((1 + ρ) / 2) * section13Qhat H s := by
  have habs := (abs_le).mp hP
  have hlo : -(ρ * section13Qhat H s) ≤ section13Phat H s := habs.1
  have hhi : section13Phat H s ≤ ρ * section13Qhat H s := habs.2
  have hplus : H.T .plus s = (section13Qhat H s + section13Phat H s) / 2 := by
    simp [section13Qhat, section13Phat]
  have hminus : H.T .minus s = (section13Qhat H s - section13Phat H s) / 2 := by
    simp [section13Qhat, section13Phat]
  rw [hplus, hminus]
  constructor
  · ring_nf at ⊢
    nlinarith
  constructor
  · ring_nf at ⊢
    nlinarith
  constructor
  · ring_nf at ⊢
    nlinarith
  · ring_nf at ⊢
    nlinarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1017Comparison

open Set MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Lemma1017Comparison

set_option maxHeartbeats 800000 in

noncomputable def adjointPlus (s : ℝ) : ℝ := s ^ 2 - 2 * s + 1 / 2

set_option maxHeartbeats 800000 in

def adjointMinus (_s : ℝ) : ℝ := 1

set_option maxHeartbeats 800000 in

theorem adjointPlus_pos {s : ℝ} (hs : 2 ≤ s) : 0 < adjointPlus s := by
  dsimp [adjointPlus]
  nlinarith [sq_nonneg (s - 1)]

set_option maxHeartbeats 800000 in

structure SignedPQData (P Q : ℝ → ℝ) : Prop where
  continuousP : Continuous P
  continuousQ : Continuous Q
  positiveQ : ∀ s, 0 < s → 0 < Q s
  ddeP : ∀ s, 3 < s →
    HasDerivAt P (-(2 * P s - P (s - 1)) / s) s
  ddeQ : ∀ s, 3 < s →
    HasDerivAt Q (-(2 * Q s + Q (s - 1)) / s) s
  pairingP_zero : ∀ s, 3 ≤ s →
    s * adjointMinus s * P s +
      (∫ t in s - 1..s, adjointMinus (t + 1) * P t) = 0
  pairingQ_zero : ∀ s, 3 ≤ s →
    s * adjointPlus s * Q s -
      (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) = 0

set_option maxHeartbeats 800000 in

theorem strict_adjoint_window
    {Q : ℝ → ℝ} (hQ : Continuous Q) (hQpos : ∀ t, 0 < t → 0 < Q t)
    {s : ℝ} (hs : 3 ≤ s) :
    adjointPlus s * (∫ t in s - 1..s, Q t) <
      ∫ t in s - 1..s, adjointPlus (t + 1) * Q t := by
  let g : ℝ → ℝ := fun t => (adjointPlus (t + 1) - adjointPlus s) * Q t
  have hcont : ContinuousOn g (Icc (s - 1) s) := by
    dsimp [g, adjointPlus]
    fun_prop
  have hnonneg : ∀ t ∈ Ioc (s - 1) s, 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hdiff : 0 ≤ adjointPlus (t + 1) - adjointPlus s := by
      have h₁ : 0 ≤ t - (s - 1) := by linarith [ht.1]
      have h₂ : 0 ≤ t + (s - 1) := by linarith [ht.1]
      dsimp [adjointPlus]
      nlinarith [mul_nonneg h₁ h₂]
    exact mul_nonneg hdiff (hQpos t ht0).le
  have hc_mem : s - 1 / 2 ∈ Icc (s - 1) s := by constructor <;> linarith
  have hc_pos : 0 < g (s - 1 / 2) := by
    apply mul_pos
    · dsimp [adjointPlus]
      nlinarith
    · apply hQpos
      linarith
  have hgap : 0 < ∫ t in s - 1..s, g t :=
    intervalIntegral.integral_pos (by linarith) hcont hnonneg
      ⟨s - 1 / 2, hc_mem, hc_pos⟩
  have hQint : IntervalIntegrable Q volume (s - 1) s := hQ.intervalIntegrable _ _
  have hWint : IntervalIntegrable (fun t => adjointPlus (t + 1) * Q t)
      volume (s - 1) s := by
    apply Continuous.intervalIntegrable
    dsimp [adjointPlus]
    fun_prop
  have heq :
      (∫ t in s - 1..s, g t) =
        (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) -
          adjointPlus s * (∫ t in s - 1..s, Q t) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub hWint (hQint.const_mul (adjointPlus s))]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g]
    ring
  rw [heq] at hgap
  linarith

set_option maxHeartbeats 800000 in

theorem claim10_18_one_step_strict
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 3 ≤ s)
    (hwindow : ∀ t ∈ Icc (s - 1) s, |P t| ≤ ρ * Q t) :
    |P s| < ρ * Q s := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < adjointPlus s := adjointPlus_pos (by linarith)
  have hQint : IntervalIntegrable Q volume (s - 1) s := h.continuousQ.intervalIntegrable _ _
  have hPint : IntervalIntegrable P volume (s - 1) s := h.continuousP.intervalIntegrable _ _
  have habsint : IntervalIntegrable (fun t => |P t|) volume (s - 1) s := hPint.norm
  have hrQint : IntervalIntegrable (fun t => ρ * Q t) volume (s - 1) s := hQint.const_mul ρ
  have hmono : (∫ t in s - 1..s, |P t|) ≤ ρ * (∫ t in s - 1..s, Q t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) habsint hrQint hwindow
  have habs : |∫ t in s - 1..s, P t| ≤ ∫ t in s - 1..s, |P t| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hQstrict := strict_adjoint_window h.continuousQ h.positiveQ hs
  have hQpair := h.pairingQ_zero s hs
  have hQwindow : (∫ t in s - 1..s, Q t) < s * Q s := by
    have hw : (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) =
        s * adjointPlus s * Q s := by linarith
    rw [hw] at hQstrict
    nlinarith
  have hPpair := h.pairingP_zero s hs
  simp only [adjointMinus, one_mul, mul_one] at hPpair
  have hPeq : s * |P s| = |∫ t in s - 1..s, P t| := by
    have heq : s * P s = -(∫ t in s - 1..s, P t) := by linarith
    calc
      s * |P s| = |s * P s| := by rw [abs_mul, abs_of_pos hs0]
      _ = |∫ t in s - 1..s, P t| := by rw [heq, abs_neg]
  have hchain : s * |P s| < ρ * (s * Q s) := by
    rw [hPeq]
    calc
      |∫ t in s - 1..s, P t| ≤ ∫ t in s - 1..s, |P t| := habs
      _ ≤ ρ * (∫ t in s - 1..s, Q t) := hmono
      _ < ρ * (s * Q s) := mul_lt_mul_of_pos_left hQwindow hρ
  exact (mul_lt_mul_iff_right₀ hs0).mp (by simpa only [mul_left_comm ρ s] using hchain)

set_option maxHeartbeats 800000 in

theorem compact_eta_extraction
    {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {a b : ℝ} (hab : a ≤ b) (hQpos : ∀ s ∈ Icc a b, 0 < Q s)
    (hpoint : ∀ s ∈ Icc a b, |P s| < Q s) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      ∀ s ∈ Icc a b, |P s| ≤ η * Q s := by
  let r : ℝ → ℝ := fun s => |P s| / Q s
  have hrcont : ContinuousOn r (Icc a b) := by
    apply ContinuousOn.div hP.abs.continuousOn hQ.continuousOn
    intro s hs
    exact ne_of_gt (hQpos s hs)
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hrcont
  refine ⟨r x, ?_, ?_, ?_⟩
  · exact div_nonneg (abs_nonneg _) (hQpos x hx).le
  · exact (div_lt_one (hQpos x hx)).mpr (hpoint x hx)
  · intro s hs
    have hrs : r s ≤ r x := hxmax hs
    exact (div_le_iff₀ (hQpos s hs)).mp hrs

set_option maxHeartbeats 800000 in

theorem compact_eta_and_one_step
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {a : ℝ} (ha : 4 ≤ a)
    (hpoint : ∀ t ∈ Icc (a - 1) a, |P t| < Q t) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      (∀ t ∈ Icc (a - 1) a, |P t| ≤ η * Q t) ∧
      |P a| < η * Q a := by
  obtain ⟨η₀, hη₀, hη₀1, hseed₀⟩ := compact_eta_extraction
    h.continuousP h.continuousQ (by linarith)
    (fun t ht => h.positiveQ t (by linarith [ht.1])) hpoint
  let η : ℝ := (η₀ + 1) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hη1 : η < 1 := by dsimp [η]; linarith
  have hseed : ∀ t ∈ Icc (a - 1) a, |P t| ≤ η * Q t := by
    intro t ht
    have hQt := h.positiveQ t (by linarith [ht.1])
    have hη₀η : η₀ ≤ η := by dsimp [η]; linarith
    exact (hseed₀ t ht).trans (mul_le_mul_of_nonneg_right hη₀η hQt.le)
  exact ⟨η, hη, hη1, hseed, claim10_18_one_step_strict h hη (by linarith) hseed⟩

end Section10Lemma1017Comparison

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1017GlobalPropagation

open Set MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Lemma1017Comparison

set_option maxHeartbeats 800000 in

theorem propagate_one_unit
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {ρ a : ℝ}
    (hρ : 0 < ρ) (ha : 4 ≤ a)
    (hprev : ∀ t ∈ Icc (a - 1) a, |P t| ≤ ρ * Q t) :
    ∀ t ∈ Icc a (a + 1), |P t| ≤ ρ * Q t := by
  let F : ℝ → ℝ := fun t => |P t| - ρ * Q t
  have hFcont : Continuous F :=
    h.continuousP.abs.sub (continuous_const.mul h.continuousQ)
  have ha_strict : F a < 0 := by
    dsimp [F]
    have := claim10_18_one_step_strict h hρ (by linarith) hprev
    linarith
  intro x hx
  by_contra hfail
  have hFx : 0 < F x := by
    dsimp [F]
    push Not at hfail
    linarith
  let B : Set ℝ := Icc a x ∩ F ⁻¹' Ici 0
  have hBcompact : IsCompact B :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hFcont)
  have hxB : x ∈ B := by
    constructor
    · exact ⟨hx.1, le_rfl⟩
    · exact hFx.le
  obtain ⟨c, hcB, hcmin⟩ :=
    hBcompact.exists_isMinOn ⟨x, hxB⟩ continuousOn_id
  have hcax : c ∈ Icc a x := hcB.1
  have hFc_nonneg : 0 ≤ F c := hcB.2
  have hac : a < c := by
    rcases lt_or_eq_of_le hcax.1 with hac | rfl
    · exact hac
    · linarith
  have hFc_nonpos : F c ≤ 0 := by
    by_contra hposnot
    have hFcpos : 0 < F c := lt_of_not_ge hposnot
    have hzmem : (0 : ℝ) ∈ Icc (F a) (F c) := ⟨ha_strict.le, hFcpos.le⟩
    obtain ⟨d, hdac, hFd⟩ :=
      (intermediate_value_Icc hac.le (hFcont.continuousOn)) hzmem
    have hdB : d ∈ B := by
      constructor
      · exact ⟨hdac.1, hdac.2.trans hcax.2⟩
      · simp [hFd]
    have hcd : c ≤ d := hcmin hdB
    have hdc : d < c := lt_of_le_of_ne hdac.2 (by
      intro hdc
      subst d
      linarith)
    linarith
  have hFc : F c = 0 := le_antisymm hFc_nonpos hFc_nonneg
  have hc_upper : c ≤ a + 1 := hcax.2.trans hx.2
  have hcwindow : ∀ t ∈ Icc (c - 1) c, |P t| ≤ ρ * Q t := by
    intro t ht
    have hFt : F t ≤ 0 := by
      by_cases hta : t ≤ a
      · have htprev : t ∈ Icc (a - 1) a := by
          constructor
          · linarith [ht.1, hc_upper]
          · exact hta
        dsimp [F]
        linarith [hprev t htprev]
      · have hat : a < t := lt_of_not_ge hta
        by_cases htc : t = c
        · simp [htc, hFc]
        · have htc_lt : t < c := lt_of_le_of_ne ht.2 htc
          by_contra hnot
          have hFt0 : 0 ≤ F t := le_of_not_ge hnot
          have htB : t ∈ B := by
            constructor
            · exact ⟨hat.le, htc_lt.le.trans hcax.2⟩
            · exact hFt0
          exact (not_le_of_gt htc_lt) (hcmin htB)
    dsimp [F] at hFt
    linarith
  have hc3 : 3 ≤ c := by linarith
  have hcstrict := claim10_18_one_step_strict h hρ hc3 hcwindow
  dsimp [F] at hFc
  linarith

set_option maxHeartbeats 800000 in

theorem global_eta_of_compact_seed
    {P Q : ℝ → ℝ} (h : SignedPQData P Q)
    (hpoint : ∀ t ∈ Icc (3 : ℝ) 4, |P t| < Q t) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s, 3 ≤ s → |P s| ≤ η * Q s := by
  obtain ⟨η, hη, hη1, hseed, _⟩ :=
    compact_eta_and_one_step h (a := (4 : ℝ)) (by norm_num) (by
      intro t ht
      apply hpoint t
      constructor <;> linarith [ht.1, ht.2])
  refine ⟨η, hη, hη1, ?_⟩
  have hcovered : ∀ n : ℕ, ∀ t ∈ Icc (3 : ℝ) (4 + n), |P t| ≤ η * Q t := by
    intro n
    induction n with
    | zero =>
        intro t ht
        norm_num at ht
        apply hseed t
        constructor
        · norm_num
          exact ht.1
        · exact ht.2
    | succ n ih =>
        have ha : (4 : ℝ) ≤ 4 + n := by
          exact le_add_of_nonneg_right (Nat.cast_nonneg n)
        have hprev : ∀ t ∈ Icc ((4 + (n : ℝ)) - 1) (4 + n),
            |P t| ≤ η * Q t := by
          intro t ht
          apply ih t
          constructor
          · linarith [ht.1]
          · exact ht.2
        have hnext := propagate_one_unit h hη ha hprev
        intro t ht
        rw [Nat.cast_succ] at ht
        by_cases hta : t ≤ 4 + (n : ℝ)
        · exact ih t ⟨ht.1, hta⟩
        · apply hnext t
          constructor
          · exact le_of_not_ge hta
          · linarith [ht.2]
  intro s hs
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge (s - 4)
  exact hcovered n s ⟨hs, by exact_mod_cast (show s ≤ 4 + (n : ℝ) by linarith)⟩

set_option maxHeartbeats 800000 in

theorem lemma10_17_global_uniform_eta
    {Tplus Tminus P Q : ℝ → ℝ} (h : SignedPQData P Q)
    (hP : P = fun s => Tplus s - Tminus s)
    (hQ : Q = fun s => Tplus s + Tminus s)
    (hp_pos : ∀ s ∈ Icc (3 : ℝ) 4, 0 < Tplus s)
    (hm_pos : ∀ s ∈ Icc (3 : ℝ) 4, 0 < Tminus s) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s, 3 ≤ s → |P s| ≤ η * Q s := by
  apply global_eta_of_compact_seed h
  intro s hs
  rw [hP, hQ, abs_lt]
  constructor <;> linarith [hp_pos s hs, hm_pos s hs]

end Section10Lemma1017Comparison

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingDerivativeDDECompactRange

open Set Filter Topology

open scoped Classical

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

noncomputable def compactDerivativeRatio
    (H : Section13HatLayers) (sign : ErrorSign) (t : ℝ) : ℝ :=
  (t * H.T sign.opposite (t - 1)) / weightedHat H sign t

set_option maxHeartbeats 800000 in

lemma compactDerivativeRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (M : ℝ) :
    ContinuousOn (compactDerivativeRatio H sign) (Icc 2 M) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have htm0 : 0 < t - 1 := by linarith [ht.1]
  have hTt : ContinuousAt (H.T sign) t :=
    (hH.continuous sign).continuousAt (Ioi_mem_nhds ht0)
  have hTop : ContinuousAt (H.T sign.opposite) (t - 1) :=
    (hH.continuous sign.opposite).continuousAt (Ioi_mem_nhds htm0)
  have hshift : ContinuousAt (fun x : ℝ => H.T sign.opposite (x - 1)) t :=
    hTop.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl
  have hnum : ContinuousAt (fun x : ℝ => x * H.T sign.opposite (x - 1)) t :=
    continuousAt_id.mul hshift
  have hden : ContinuousAt (weightedHat H sign) t := by
    change ContinuousAt (fun x : ℝ => x ^ 2 * H.T sign x) t
    exact (continuousAt_id.pow 2).mul hTt
  have hden_ne : weightedHat H sign t ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt ht0))
      (ne_of_gt (hH.positive sign t ht0))
  exact (hnum.div hden hden_ne).continuousWithinAt

set_option maxHeartbeats 800000 in

lemma compactDerivativeRatio_pos
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {t : ℝ} (ht : 2 ≤ t) :
    0 < compactDerivativeRatio H sign t := by
  have ht0 : 0 < t := by linarith
  have htm0 : 0 < t - 1 := by linarith
  apply div_pos
  · exact mul_pos ht0 (hH.positive sign.opposite (t - 1) htm0)
  · dsimp [weightedHat]
    exact mul_pos (sq_pos_of_pos ht0) (hH.positive sign t ht0)

set_option maxHeartbeats 800000 in

theorem exists_compactDerivativeRatio_bounds
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {M : ℝ} (hM : 3 ≤ M) :
    ∃ m B : ℝ, 0 < m ∧
      ∀ (sign : ErrorSign) (t : ℝ), t ∈ Icc 2 M →
        m ≤ compactDerivativeRatio H sign t ∧
          compactDerivativeRatio H sign t ≤ B := by
  have hne : (Icc (2 : ℝ) M).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨tp, htp, hpmin⟩ := isCompact_Icc.exists_isMinOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.plus M)
  obtain ⟨tm, htm, hmmin⟩ := isCompact_Icc.exists_isMinOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.minus M)
  obtain ⟨up, hup, hpmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.plus M)
  obtain ⟨um, hum, hmmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.minus M)
  let m := min (compactDerivativeRatio H ErrorSign.plus tp)
    (compactDerivativeRatio H ErrorSign.minus tm)
  let B := max (compactDerivativeRatio H ErrorSign.plus up)
    (compactDerivativeRatio H ErrorSign.minus um)
  have hmpos : 0 < m := lt_min
    (compactDerivativeRatio_pos hH ErrorSign.plus htp.1)
    (compactDerivativeRatio_pos hH ErrorSign.minus htm.1)
  refine ⟨m, B, hmpos, ?_⟩
  intro sign t ht
  cases sign with
  | plus =>
      exact ⟨(min_le_left _ _).trans (hpmin ht),
        (hpmax ht).trans (le_max_left _ _)⟩
  | minus =>
      exact ⟨(min_le_right _ _).trans (hmmin ht),
        (hmmax ht).trans (le_max_right _ _)⟩

set_option maxHeartbeats 800000 in

theorem eventually_derivativeDDE_domination_on_compactRange
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {d M : ℝ} (hd : 0 ≤ d) (hM : 3 ≤ M) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (sign : ErrorSign) (ε t : ℝ),
        (ε = 0 ∨ ε = 1) → 2 + sign.epsilon < t → t ≤ M →
        weightedHat H sign t * perturbationSlope D d ε t ≤
          t * H.T sign.opposite (t - 1) := by
  obtain ⟨m, B, hm, hrange⟩ := exists_compactDerivativeRatio_bounds hH hM
  let C : ℝ := (1 + M * d) * (M + 1) ^ d
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  let X : ℝ := max 1 (C / m)
  let D₀ : ℝ := Real.exp X
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hD₀ : 1 < D₀ := by
    dsimp [D₀]
    exact Real.one_lt_exp_iff.mpr hX
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD sign ε t hε ht hMt
  have hD1 : 1 < D := hD₀.trans_le hD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hXD : X ≤ Real.log D := by
    apply (Real.le_log_iff_exp_le (zero_lt_one.trans hD1)).2
    simpa [D₀] using hD
  have hCm : C / m ≤ Real.log D := (le_max_right _ _).trans hXD
  have hCle : C ≤ m * Real.log D := by
    simpa [mul_comm] using (div_le_iff₀ hm).mp hCm
  have hslope : perturbationSlope D d ε t ≤ m := by
    have hε0 : 0 ≤ ε := by rcases hε with rfl | rfl <;> norm_num
    have hε1 : ε ≤ 1 := by rcases hε with rfl | rfl <;> norm_num
    have ht1 : 1 ≤ t := by
      cases sign <;> simp [ErrorSign.epsilon] at ht <;> linarith
    have hs := perturbationSlope_le hlog hd ht1 hMt hε0 hε1
    have hfrac : C / Real.log D ≤ m := (div_le_iff₀ hlog).2 (by
      simpa [mul_comm] using hCle)
    exact hs.trans (by simpa [C] using hfrac)
  have ht2 : 2 ≤ t := by
    cases sign <;> simp [ErrorSign.epsilon] at ht <;> linarith
  have hratio := (hrange sign t ⟨ht2, hMt⟩).1
  have hsratio : perturbationSlope D d ε t ≤
      compactDerivativeRatio H sign t := hslope.trans hratio
  have ht0 : 0 < t := by linarith
  have hWpos : 0 < weightedHat H sign t := by
    dsimp [weightedHat]
    exact mul_pos (sq_pos_of_pos ht0) (hH.positive sign t ht0)
  calc
    weightedHat H sign t * perturbationSlope D d ε t ≤
        weightedHat H sign t * compactDerivativeRatio H sign t :=
      mul_le_mul_of_nonneg_left hsratio hWpos.le
    _ = t * H.T sign.opposite (t - 1) := by
      dsimp [compactDerivativeRatio]
      field_simp [ne_of_gt hWpos]

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim1413Internal

open scoped Classical BigOperators

open Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144KappaOne

theorem carrier_logRatio_range {D p : ℕ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) :
    1 < Real.log (D : ℝ) / Real.log (p : ℝ) ∧
      Real.log (D : ℝ) / Real.log (p : ℝ) ≤
        Real.log (D : ℝ) / Real.log 2 := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hDp' : (p : ℝ) < (D : ℝ) := by
    exact_mod_cast (show p < D by omega)
  have hD1 : 1 < (D : ℝ) := hp1.trans hDp'
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlogpD : Real.log (p : ℝ) < Real.log (D : ℝ) :=
    Real.strictMonoOn_log (show (p : ℝ) ∈ Ioi 0 from hp0)
      (show (D : ℝ) ∈ Ioi 0 from zero_lt_one.trans hD1) hDp'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2p : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.strictMonoOn_log.monotoneOn (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (p : ℝ) ∈ Ioi 0 from hp0)
      (by exact_mod_cast hp)
  constructor
  · exact (one_lt_div hlogp).2 hlogpD
  · exact div_le_div_of_nonneg_left hlogD.le hlog2 hlog2p

theorem claim14_13_pointwise_of_log_coordinates
    (H : Section13HatLayers) {N : ℕ} (hN : 1 ≤ N)
    {D d Δ s x ℓ : ℝ}
    (hℓ : 0 < ℓ) (hs : 1 < s) (hd : 1 < d) (_hΔ : 0 < Δ)
    (hlogD : Real.log D = ℓ * s)
    (hlogx : Real.log x = ℓ * (s - 1))
    (hT : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (s - 1)) :
    Claim14_13PointwisePremise H N D d Δ s x := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ht : 0 < s - 1 := sub_pos.mpr hs
  have hd0 : 0 ≤ d - 1 := by linarith
  have hlogD0 : 0 < Real.log D := by rw [hlogD]; positivity
  have hlogx0 : 0 < Real.log x := by rw [hlogx]; positivity
  have htpow : (s - 1) ^ (d - 1) ≤ s ^ (d - 1) :=
    Real.rpow_le_rpow ht.le (by linarith) hd0
  have ht_d : (s - 1) ^ d = (s - 1) ^ (d - 1) * (s - 1) := by
    simpa only [sub_add_cancel] using Real.rpow_add_one ht.ne' (d - 1)
  have hs_d : s ^ d = s ^ (d - 1) * s := by
    simpa only [sub_add_cancel] using Real.rpow_add_one hs0.ne' (d - 1)
  have hquot :
      (s - 1) ^ d / Real.log x ≤ s ^ d / Real.log D := by
    rw [div_le_div_iff₀ hlogx0 hlogD0, ht_d, hs_d, hlogD, hlogx]
    have hcommon : 0 ≤ (s - 1) * ℓ * s := by positivity
    nlinarith [mul_le_mul_of_nonneg_right htpow hcommon]
  have hbase :
      1 + (s - 1) ^ d / Real.log x ≤ 1 + s ^ d / Real.log D := by
    linarith
  have hbase0 : 0 ≤ 1 + (s - 1) ^ d / Real.log x := by
    have : 0 ≤ (s - 1) ^ d / Real.log x :=
      div_nonneg (Real.rpow_nonneg ht.le _) hlogx0.le
    linarith
  have hbasePow :
      (1 + (s - 1) ^ d / Real.log x) ^ (s - 1) ≤
        (1 + s ^ d / Real.log D) ^ (s - 1) :=
    Real.rpow_le_rpow hbase0 hbase ht.le
  have hcore :
      (1 + (s - 1) ^ d / Real.log x) ^ (s - 1) *
          ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) ≤
        (1 + s ^ d / Real.log D) ^ (s - 1) *
          ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) :=
    mul_le_mul_of_nonneg_right hbasePow (mul_nonneg ht.le hT)
  have hlog_relation :
      Real.log x = Real.log D * ((s - 1) / s) := by
    rw [hlogD, hlogx]
    field_simp
  have hratio0 : 0 ≤ (s - 1) / s := (div_pos ht hs0).le
  have hfactor :
      (Real.log x) ^ (-Δ) =
        (Real.log D) ^ (-Δ) * (s / (s - 1)) ^ Δ := by
    rw [hlog_relation, Real.mul_rpow hlogD0.le hratio0]
    congr 1
    rw [Real.rpow_neg hratio0, Real.div_rpow ht.le hs0.le,
      Real.div_rpow hs0.le ht.le]
    have htΔ : 0 < (s - 1) ^ Δ := Real.rpow_pos_of_pos ht _
    have hsΔ : 0 < s ^ Δ := Real.rpow_pos_of_pos hs0 _
    field_simp
  have hrest :
      0 ≤ (Real.log D) ^ (-Δ) * (s / (s - 1)) ^ Δ :=
    mul_nonneg (Real.rpow_nonneg hlogD0.le _) (Real.rpow_nonneg (div_pos hs0 ht).le _)
  unfold Claim14_13PointwisePremise
  rw [equation14_13_source_normalization H hN, hfactor]
  unfold qD Section13HatLayers.kappaHat
  norm_num [Real.rpow_one]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right hcore hrest

theorem claim14_13_pointwise_carrier
    (H : Section13HatLayers) {N D p : ℕ} {d Δ : ℝ}
    (hN : 1 ≤ N) (hp : 2 ≤ p) (hDp : 2 * p ≤ D)
    (hd : 1 < d) (hΔ : 0 < Δ)
    (hT : 0 ≤ H.T (ErrorSign.ofDepth (N - 1))
      (Real.log (D : ℝ) / Real.log (p : ℝ) - 1)) :
    Claim14_13PointwisePremise H N (D : ℝ) d Δ
      (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
  have hrange := carrier_logRatio_range hp hDp
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hD0 : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast (show 0 < D by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < p by omega))
  have hlogDcoord :
      Real.log (D : ℝ) = Real.log (p : ℝ) *
        (Real.log (D : ℝ) / Real.log (p : ℝ)) := by
    field_simp
  have hlogxcoord :
      Real.log ((D : ℝ) / (p : ℝ)) = Real.log (p : ℝ) *
        (Real.log (D : ℝ) / Real.log (p : ℝ) - 1) := by
    rw [Real.log_div hD0.ne' hp0.ne']
    field_simp
  have hTopp : 0 ≤ H.T (ErrorSign.ofDepth N).opposite
      (Real.log (D : ℝ) / Real.log (p : ℝ) - 1) := by
    rw [← ErrorSign.ofDepth_pred_eq_opposite hN]
    exact hT
  exact claim14_13_pointwise_of_log_coordinates H hN hlogp hrange.1 hd hΔ
    hlogDcoord hlogxcoord hTopp

end SuzukiLemma144KappaOne

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1028FirstCrossing

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Lemma1028FirstCrossing

set_option maxHeartbeats 800000 in

noncomputable def normalizedMinusBase
    (R ξ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -R (s - 1) / (s * R s) + ξ s - 2 / s

set_option maxHeartbeats 800000 in

structure FirstCrossingDDEApparatus (R : ℝ → ℝ) (β : ℝ) where
  adjoint : ℝ → ℝ
  beta_ge_one : 1 ≤ β
  continuous : ContinuousOn R (Ioi (β - 1))
  positive : ∀ s, β - 1 < s → 0 < R s
  original_dde : ∀ s, β < s →
    HasDerivAt R (-(2 * R s + R (s - 1)) / s) s
  adjoint_positive : ∀ s, β ≤ s → 0 < adjoint s
  adjoint_dde : ∀ s, 0 < s →
    HasDerivAt (fun u => u * adjoint u)
      (2 * adjoint s + adjoint (s + 1)) s
  pairing_zero : ∀ s, β < s →
    s * adjoint s * R s = ∫ t in s - 1..s, adjoint (t + 1) * R t

set_option maxHeartbeats 800000 in

structure Section10CommonMajorant (R : ℝ → ℝ) where
  xi : ℝ → ℝ
  cMinus : ℝ
  cutoff : ℝ
  A : ℝ
  four_le_cutoff : 4 ≤ cutoff
  one_le_A : 1 ≤ A
  majorizes_log : ∀ s, cutoff ≤ s →
    (1 / A) * Real.log (Real.exp 1 * s) ≤ xi s - cMinus - 2 / s
  envelope_slope_nonpos : ∀ s, cutoff ≤ s →
    -(R (s - 1)) + s * (xi s - cMinus - 2 / s) * R s ≤ 0

end Section10Lemma1028FirstCrossing

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1028CommonMajorant

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Lemma1028

set_option maxHeartbeats 800000 in

structure Proposition1020Xi (ξ : ℝ → ℝ) : Prop where
  continuous : Continuous ξ
  positive : ∀ s, 1 < s → 0 < ξ s
  equation : ∀ s, 1 < s → Real.exp (ξ s) - 1 = s * ξ s
  differentiableAt : ∀ s, 1 < s → DifferentiableAt ℝ ξ s
  etaSlopeLower : ∀ s, 1 < s → (1 / 2 : ℝ) < s - (s - 1) / ξ s

set_option maxHeartbeats 800000 in

theorem Proposition1020Xi.hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt ξ (1 / (s - (s - 1) / ξ s)) s := by
  have hpos : 0 < ξ s := hξ.positive s hs
  have hne : ξ s ≠ 0 := ne_of_gt hpos
  have hqpos : 0 < s - (s - 1) / ξ s :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs)
  have hqne : s - (s - 1) / ξ s ≠ 0 := ne_of_gt hqpos
  have hd : HasDerivAt ξ (deriv ξ s) s := (hξ.differentiableAt s hs).hasDerivAt
  have heq :
      (fun u : ℝ => Real.exp (ξ u) - 1) =ᶠ[𝓝 s]
        (fun u : ℝ => u * ξ u) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact hξ.equation u hu
  have hleft : HasDerivAt (fun u : ℝ => Real.exp (ξ u) - 1)
      (Real.exp (ξ s) * deriv ξ s) s :=
    hd.exp.sub_const 1
  have hright : HasDerivAt (fun u : ℝ => u * ξ u)
      (ξ s + s * deriv ξ s) s := by
    simpa only [Pi.mul_def, id_eq, one_mul] using
      (hasDerivAt_id s).mul hd
  have hderivEq : Real.exp (ξ s) * deriv ξ s = ξ s + s * deriv ξ s := by
    exact hleft.unique (hright.congr_of_eventuallyEq heq)
  have hsourceEq := hξ.equation s hs
  have hexp : Real.exp (ξ s) = s * ξ s + 1 := by linarith
  have hmul : (deriv ξ s) * (s * ξ s - (s - 1)) = ξ s := by
    rw [hexp] at hderivEq
    linear_combination hderivEq
  have hdenEq : s * ξ s - (s - 1) = ξ s * (s - (s - 1) / ξ s) := by
    field_simp [hne]
  have hdenNe : s * ξ s - (s - 1) ≠ 0 := by
    rw [hdenEq]
    exact mul_ne_zero hne hqne
  have hdform : deriv ξ s = ξ s / (s * ξ s - (s - 1)) := by
    apply (eq_div_iff hdenNe).2
    simpa only [mul_comm] using hmul
  apply hd.congr_deriv
  rw [hdform]
  field_simp [hne, hqne, hdenNe]

set_option maxHeartbeats 800000 in

theorem Proposition1020Xi.deriv_pos
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    0 < deriv ξ s := by
  rw [(hξ.hasDerivAt hs).deriv]
  exact one_div_pos.mpr
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs))

set_option maxHeartbeats 800000 in

theorem proposition1020_secant_nonneg
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {t s : ℝ}
    (ht : 2 ≤ t) (hts : t ≤ s) :
    0 ≤ ξ s - ξ t := by
  rcases hts.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hcderiv⟩ := exists_hasDerivAt_eq_slope
      ξ (deriv ξ) hlt hξ.continuous.continuousOn
      (fun u hu => (hξ.differentiableAt u (by linarith [hu.1, ht])).hasDerivAt)
    have hcPos : 0 < deriv ξ c := hξ.deriv_pos (by linarith [hc.1, ht])
    rw [hcderiv] at hcPos
    exact ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hcPos).le

set_option maxHeartbeats 800000 in

noncomputable def xiPhase (ξ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..s, ξ t

set_option maxHeartbeats 800000 in

theorem xiPhase_hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) (s : ℝ) :
    HasDerivAt (xiPhase ξ) (ξ s) s := by
  exact (hξ.continuous.integral_hasStrictDerivAt 1 s).hasDerivAt

set_option maxHeartbeats 800000 in

noncomputable def logEnvelopeMinus
    (R ξ : ℝ → ℝ) (c : ℝ) (s : ℝ) : ℝ :=
  Real.log (R s) + xiPhase ξ s - c * s

set_option maxHeartbeats 800000 in

theorem lemma1028_logEnvelopeMinus_hasDerivAt
    {R ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {c s : ℝ}
    (hs : 0 < s) (hR : 0 < R s)
    (hDDE : HasDerivAt R (-(2 * R s + R (s - 1)) / s) s) :
    HasDerivAt (logEnvelopeMinus R ξ c)
      (-R (s - 1) / (s * R s) + ξ s - c - 2 / s) s := by
  have hlog := hDDE.log (ne_of_gt hR)
  have hphase := xiPhase_hasDerivAt hξ s
  have hlin : HasDerivAt (fun u : ℝ => c * u) c s :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c
  have hsum := hlog.add hphase |>.sub hlin
  have hcoeff :
      (-(2 * R s + R (s - 1)) / s) / R s + ξ s - c =
        -R (s - 1) / (s * R s) + ξ s - c - 2 / s := by
    field_simp [ne_of_gt hs, ne_of_gt hR]
    ring
  exact hsum.congr_deriv hcoeff

end Section10Lemma1028

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1053MinusExclusion

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Equation1053

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

set_option maxHeartbeats 800000 in

noncomputable def phiMinus (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  xiPhase ξ s - c * s

set_option maxHeartbeats 800000 in

noncomputable def psiMinus (r ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  phiMinus ξ c s - Real.log (r (s + 1))

set_option maxHeartbeats 800000 in

noncomputable def envelopeMinus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  R s * Real.exp (phiMinus ξ c s)

set_option maxHeartbeats 800000 in

@[simp] lemma exp_neg_psiMinus
    {r ξ : ℝ → ℝ} {c t : ℝ} (hr : 0 < r (t + 1)) :
    Real.exp (-psiMinus r ξ c t) =
      r (t + 1) * Real.exp (-phiMinus ξ c t) := by
  rw [psiMinus, neg_sub, Real.exp_sub, Real.exp_log hr]
  rw [Real.exp_neg]
  rfl

set_option maxHeartbeats 800000 in

theorem pairing_zero_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hs : β < s)
    (hr : ∀ t ∈ Icc (s - 1) s, 0 < h.adjoint (t + 1)) :
    s * h.adjoint s * R s =
      ∫ t in s - 1..s,
        envelopeMinus R ξ c t * Real.exp (-psiMinus h.adjoint ξ c t) := by
  rw [h.pairing_zero s hs]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (s - 1) s := by
    simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
  change h.adjoint (t + 1) * R t =
    envelopeMinus R ξ c t * Real.exp (-psiMinus h.adjoint ξ c t)
  rw [exp_neg_psiMinus (hr t ht')]
  dsimp [envelopeMinus]
  have hexp : Real.exp (phiMinus ξ c t) * Real.exp (-phiMinus ξ c t) = 1 := by
    rw [← Real.exp_add]
    simp
  symm
  calc
    R t * Real.exp (phiMinus ξ c t) *
        (h.adjoint (t + 1) * Real.exp (-phiMinus ξ c t)) =
      h.adjoint (t + 1) * R t *
        (Real.exp (phiMinus ξ c t) * Real.exp (-phiMinus ξ c t)) := by ring
    _ = h.adjoint (t + 1) * R t := by rw [hexp, mul_one]

end Section10Equation1053

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1053NonCircular

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Equation1053NonCircular

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10Equation1053

set_option maxHeartbeats 800000 in

noncomputable def explicitKappaOneAdjointPlus (s : ℝ) : ℝ :=
  s ^ 2 - 2 * s + 1 / 2

set_option maxHeartbeats 800000 in

lemma explicitKappaOneAdjointPlus_pos {s : ℝ} (hs : 2 ≤ s) :
    0 < explicitKappaOneAdjointPlus s := by
  dsimp [explicitKappaOneAdjointPlus]
  nlinarith [sq_nonneg (s - 1)]

set_option maxHeartbeats 800000 in

noncomputable def kappaOneLogSlope (s : ℝ) : ℝ :=
  4 * s / (2 * s ^ 2 - 1)

set_option maxHeartbeats 800000 in

lemma kappaOneLogSlope_hasDerivAt {s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt kappaOneLogSlope
      (-4 * (2 * s ^ 2 + 1) / (2 * s ^ 2 - 1) ^ 2) s := by
  have hden : 2 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg s]
  have hnum : HasDerivAt (fun u : ℝ => 4 * u) 4 s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul 4
  have hden' : HasDerivAt (fun u : ℝ => 2 * u ^ 2 - 1) (4 * s) s := by
    exact (((hasDerivAt_pow 2 s).const_mul 2).sub_const 1).congr_deriv (by norm_num; ring)
  have h := hnum.div hden' hden
  change HasDerivAt ((fun u : ℝ => 4 * u) / fun u => 2 * u ^ 2 - 1) _ s
  apply h.congr_deriv
  field_simp [hden]
  ring

set_option maxHeartbeats 800000 in

lemma explicit_pairing_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (hsβ : β < s) (hs2 : 2 ≤ s) :
    s * explicitKappaOneAdjointPlus s * R s =
      ∫ t in s - 1..s,
        envelopeMinus R ξ c t *
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t) := by
  have hr : ∀ t ∈ Icc (s - 1) s, 0 < h.adjoint (t + 1) := by
    intro t ht
    rw [hadj]
    exact explicitKappaOneAdjointPlus_pos (by linarith [ht.1])
  have hp := pairing_zero_weighted_identity h (ξ := ξ) (c := c) hsβ hr
  rw [hadj] at hp
  exact hp

end Section10Equation1053NonCircular

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1053KernelExpansion

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Equation1053KernelExpansion

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10Equation1053

open Section10Equation1053NonCircular

set_option maxHeartbeats 1200000 in

noncomputable def equation1056ScalarRatio
    (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  (ξ s - c - 2 / s) *
    (∫ t in s - 1..s,
      Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) /
    Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c (s - 1))

set_option maxHeartbeats 1200000 in

def Equation1053EarliestScalarInequality (ξ : ℝ → ℝ) (c s : ℝ) : Prop :=
  equation1056ScalarRatio ξ c s < 1

end Section10Equation1053KernelExpansion

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132OddLowStrip

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

private lemma wu358_suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn

private lemma wu358_weighted_suzukiLayer_odd_lowStrip
    {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * suzukiLayer 1 2 n x = 3 * suzukiLayer 1 2 n 3 := by
  have hlowerx : recursionLower 2 x n = 3 := by
    unfold recursionLower sourceEpsilon
    rw [hodd]
    norm_num
    rw [max_eq_right hx3]
    apply min_eq_left
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlower3 : recursionLower 2 3 n = 3 := by
    unfold recursionLower sourceEpsilon
    rw [hodd]
    norm_num
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnum : suzukiLayerNumerator 1 2 n x =
      suzukiLayerNumerator 1 2 n 3 := by
    rw [wu358_suzukiLayerNumerator_eq_sourceRecursion_of_two_le 2 x (by omega),
      wu358_suzukiLayerNumerator_eq_sourceRecursion_of_two_le 2 3 (by omega),
      hlowerx, hlower3]
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    suzukiLayer_eq_inv_rpow_mul_numerator,
    show x ^ (1 : ℝ) = x by norm_num,
    show (3 : ℝ) ^ (1 : ℝ) = 3 by norm_num,
    ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul,
    ← mul_assoc]
  norm_num [hnum]

private lemma wu358_weighted_suzukiLayer_one_lowStrip
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * suzukiLayer 1 2 1 x = 3 - x := by
  rw [suzukiLayer_one]
  norm_num [baseLower, min_eq_left hx3, dPowDensity]
  field_simp

theorem finiteSourceLayer_odd_lowStrip_exact
    (N : ℕ) (x : ℝ) (hN : 3 ≤ N) (hodd : N % 2 = 1)
    (hx1 : 1 < x) (hx3 : x ≤ 3) :
    x * finiteSourceLayer 1 2 N x =
      (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := by
  classical
  have hx0 : 0 < x := by linarith
  have hbase := wu358_weighted_suzukiLayer_one_lowStrip hx0 hx3
  let S : Finset ℕ := Finset.Icc 1 N
  have hmem : 1 ∈ S := by
    simp [S]
    omega
  have hpoint : ∀ n ∈ S,
      x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
        (if n = 1 then 3 - x else 0) +
          3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst n
      have hz : suzukiLayer 1 2 1 3 = 0 := by
        apply suzukiLayer_eq_zero_of_le
        norm_num
      simp only [Nat.one_mod, hodd, ite_true, hz, mul_zero, add_zero]
      exact hbase
    · by_cases hnpar : n % 2 = N % 2
      · have hnodd : n % 2 = 1 := by omega
        have hnIcc : n ∈ Finset.Icc 1 N := hn
        have hn3 : 3 ≤ n := by
          have hn_ge_one : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
          omega
        simp only [hn1, ite_false, zero_add, hnpar, ite_true]
        exact wu358_weighted_suzukiLayer_odd_lowStrip hn3 hnodd hx0 hx3
      · simp [hn1, hnpar]
  have hfirst : (∑ n ∈ S, if n = 1 then (3 - x) else 0) = 3 - x := by
    simp [hmem]
  unfold finiteSourceLayer
  change x * (∑ n ∈ S,
      if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
    (3 - x) + 3 * (∑ n ∈ S,
      if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)
  rw [Finset.mul_sum]
  calc
    (∑ n ∈ S,
        x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0)) =
        ∑ n ∈ S, ((if n = 1 then 3 - x else 0) +
          3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)) := by
      apply Finset.sum_congr rfl
      exact hpoint
    _ = (∑ n ∈ S, if n = 1 then 3 - x else 0) +
        ∑ n ∈ S, 3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = (3 - x) + 3 * (∑ n ∈ S,
        if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
      rw [hfirst, Finset.mul_sum]

end MathlibNt.SieveTheory

end

section

-- Source: Hf4QuadRatCore

namespace Hf4Quad.RationalModel

structure Certificate where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  error : ℚ
  deriving DecidableEq

def addCondition (p q r : Certificate) : Prop :=
  p.error+q.error+|p.a+q.a-r.a|+|p.b+q.b-r.b|+
    |p.c+q.c-r.c|+|p.d+q.d-r.d| ≤ r.error

end Hf4Quad.RationalModel

end
