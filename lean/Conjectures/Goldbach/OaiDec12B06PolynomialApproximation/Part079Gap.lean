import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part081Pivot
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part027ComparisonPower
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part029SinglePlace
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part042Height
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part053Minimum
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part065BoxCount

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.Obstruction
section

/-!
# Obstruction from the key lemma

Paper 6, § Comparison spaces, reduction from gaps. Given a Betti system
with strictly positive mean weights, and a basis whose first n−1 vectors
have sufficiently low heights, the key lemma excludes exponential-rate tilt
of a coefficient in the normalized equation of their span.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {n : Type} [Fintype n] [DecidableEq n] {c : Comparison K n}
  (i : RootI K)

section
open Gauge

private lemma inverse_estimate (X : Matrix n n K) (hx : IsUnit X)
    {E : Place K → ℝ} {m : ℝ} (h : HasMean E m)
    (E₀ : ∀ v, 0 ≤ E v)
    (bound : ∀ v j k, v.abv (X j k) ≤ exp (E v))
    (v : Place K) (j k : n) :
    v.abv (X⁻¹ j k) ≤ exp ((Fintype.card n * (m + log (Fintype.card n))) / v.weight) := by
  let D : ℝ := Fintype.card n
  let F := fun v ↦ D * (E v + arch v (log D))
  have hF : HasMean F (D * (m + log D)) := (h.add (hasMean_arch _)).const_mul D
  have hdet (v) (Y : Matrix n n K) (hy : ∀ r s, v.abv (Y r s) ≤ exp (E v)) :
      v.abv Y.det ≤ exp (F v) := by
    simpa only [F, D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero, add_zero,
      mul_add, abv_place] using abv_det_le (isSeminorm_abv v) Y (fun _ ↦ E v) (fun _ ↦ 0)
        (fun r s ↦ by rw [add_zero]; exact hy r s)
  have hadj : v.abv (X.adjugate j k) ≤ exp (F v) := by
    rw [adjugate_apply]
    refine hdet _ _ (fun r s ↦ ?_)
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]
      split
      · rw [map_one]
        exact Real.one_le_exp (E₀ _)
      · rw [map_zero]
        exact (Real.exp_pos _).le
    · exact bound _ _ _
  have hdet0 := ((isUnit_iff_isUnit_det _).mp hx).ne_zero
  have hlb := hF.lower_bound (fun w ↦ hdet w X (bound w)) hdet0 v
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at hlb
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, map_mul,
    map_inv₀, inv_mul_le_iff₀ (v.abv.pos hdet0)]
  exact hadj.trans hlb

variable (S n) in
private lemma inv_bound {C : ℝ} (hC : 0 ≤ C) :
    ∃ A : ℝ, ∀ w : ℝ, 1 ≤ w → ∀ X : Matrix n n K, IsUnit X →
      (∀ v : Place K, v ∉ S → ∀ j k, v.abv (X j k) ≤ 1) →
      (∀ v : S, ∀ j k, v.val.abv (X j k) ≤ exp (C * w)) →
      ∀ v : S, ∀ j k, v.val.abv (X⁻¹ j k) ≤ exp (A * w) := by
  obtain ⟨A, hA⟩ := Finite.exists_le (fun v : S ↦
    (Fintype.card n * (S.mass * C + log (Fintype.card n))) / v.val.weight)
  refine ⟨A, ?_⟩
  intro w hw X hx hout hin v j k
  have hw' := zero_le_one.trans hw
  have hm : HasMean (S.fill (fun _ ↦ C * w)) (S.mass * (C * w)) :=
    ⟨S.light_fill _, S.mean_fill_const _⟩
  refine (inverse_estimate X hx hm ?_ ?_ v.val j k).trans ?_
  · intro v'
    unfold Marks.fill
    split
    · exact mul_nonneg hC hw'
    · exact le_rfl
  · intro v' r s
    unfold Marks.fill
    split
    · next h => exact hin ⟨v', h⟩ r s
    · next h =>
      rw [Real.exp_zero]
      exact hout v' h _ _
  · rw [Real.exp_le_exp]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hA v) hw')
    rw [div_mul_eq_mul_div, mul_assoc, add_mul, ← mul_assoc]
    have hv := v.val.weight_pos
    gcongr
    exact le_mul_of_one_le_right (Real.log_natCast_nonneg _) hw

end

variable (B : Betti S c)

abbrev sys := (B.system i).toTest

abbrev loc (v : S) := (sys i B).test v

/-- The measuring linear form. -/
abbrev obs (v : S) (j : n) := (loc i B v).row j

lemma obs_col (v : S) (X : Matrix n n K) (j k : n) :
    obs i B v j (X.col k) = B.eval i v X j k :=
  Tests.ofMatrix_apply (B.test i v) (B.wt v) j (X.col k)

lemma eval_eq (v : S) (X : Matrix n n K) :
    B.eval i v X = Gauge.evalMatrix (obs i B v) X.col := by
  ext j k
  exact (obs_col i B v X j k).symm

lemma obs_le (v : S) (j : n) (x : n → K) (t : ℝ) :
    exp (B.wt v j * t) * ‖obs i B v j x‖ ≤ (loc i B v).mag t x :=
  Tests.le_mag (loc i B v) t j x

lemma obs_le_zeroTime (v : S) (j : n) (x : n → K) :
    ‖obs i B v j x‖ ≤ (loc i B v).mag 0 x := by
  simpa only [mul_zero, Real.exp_zero, one_mul] using obs_le i B v j x 0

variable {i B}

lemma loc_le {v : S} {x : n → K} {t C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, exp (B.wt v j * t) * ‖obs i B v j x‖ ≤ C) :
    (loc i B v).mag t x ≤ C :=
  Tests.mag_le hC h

lemma loc_le_zeroTime {v : S} {x : n → K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ‖obs i B v j x‖ ≤ C) :
    (loc i B v).mag 0 x ≤ C :=
  loc_le hC fun j ↦ by rw [mul_zero, Real.exp_zero, one_mul]; exact h j

variable (i B)

lemma loc_pos (v : S) (t : ℝ) {x : n → K} (hx : x ≠ 0) :
    0 < (loc i B v).mag t x :=
  ((sys i B).spans v).mag_pos t hx

private lemma coarse (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : ℝ, 1 ≤ w → ∀ v x, (loc i B v).mag w x ≤ exp (R * w) →
      ∀ j, max (v.val.abv (x j)) ‖obs i B v j x‖ ≤ exp (C * w) := by
  choose c hc using fun v j ↦
    ((sys i B).spans v).bound 0
      ((Algebra.linearMap K v.val.Completion).comp (LinearMap.proj j))
  choose d _ hd using fun v ↦ (loc i B v).mag_lip
  obtain ⟨C, hC⟩ := Finite.exists_le
    (fun p : S × n ↦ max 0 (c p.1 p.2) + (d p.1 + R))
  refine ⟨max C 0, le_max_right _ _, fun w hw v x hx j ↦ ?_⟩
  have hw₀ := zero_le_one.trans hw
  have hm : (loc i B v).mag 0 x ≤ exp ((d v + R) * w) := by
    have hh := hd v 0 w x
    rw [zero_sub, abs_neg, abs_of_nonneg hw₀] at hh
    rw [add_mul, Real.exp_add]
    exact hh.trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
  let e := max 0 (c v j)
  have ee : e + (d v + R) ≤ max C 0 := le_max_of_le_left (hC (v, j))
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ee hw₀))
  rw [add_mul, Real.exp_add]
  have el := le_mul_of_one_le_right (show 0 ≤ e from le_max_left _ _) hw
  apply max_le
  · rw [← Place.norm_algebraMap]
    refine (hc v j x).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_max_right _ _).trans el)) hm
      (Tests.mag_nonneg ..) (Real.exp_pos _).le
  · exact (obs_le_zeroTime i B v j x).trans <| hm.trans <|
      le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp ((le_max_left _ _).trans el))

/-! ### Excluding a band -/

/-- Relative to a maximum norm, there's no coefficient in an exponential band. -/
def NoBand {J : Type} (a A : ℝ) (f : J → ℝ) : Prop :=
  ∀ y z, (∀ j, f j ≤ f z) → 0 < f z →
    exp (-A) * f z ≤ f y → exp (-a) * f z ≤ f y

namespace NoBand
variable {J L : Type} {a A : ℝ} {f : J → ℝ}

lemma pullback (h : NoBand a A f) {r : L → J} (hr : Function.Surjective r) :
    NoBand a A (f ∘ r) :=
  fun y z hz ↦ h (r y) (r z) (hr.forall.mpr hz)

lemma scale (h : NoBand a A f) {d : ℝ} (hd : 0 ≤ d) {g : J → ℝ}
    (he : ∀ j, g j = d * f j) :
    NoBand a A g := by
  intro y z hmax hz
  rw [he] at hz
  have hd' : 0 < d := hd.lt_of_ne (Ne.symm (left_ne_zero_of_mul hz.ne'))
  have hz' := pos_of_mul_pos_right hz hd
  have hm (j) : f j ≤ f z := by
    simpa only [he, mul_le_mul_iff_right₀ hd'] using hmax j
  rw [he, he y, mul_left_comm, mul_le_mul_iff_right₀ hd', mul_left_comm (exp (-a)),
    mul_le_mul_iff_right₀ hd']
  exact h y z hm hz'

end NoBand

/-- Sizes of coefficients of an equation for the hyperplane given by all but
one element of the basis, in test coordinates. -/
def normal (v : S) (b : Basis n K (n → K)) (j : n) : n → ℝ :=
  fun z ↦ ‖(B.eval i v (basisMat b))⁻¹ j z‖

variable {i B}

lemma NoBand.normal_transfer {v : S} {b b' : Basis n K (n → K)} {j k : n}
    {a A : ℝ} (h : NoBand a A (normal i B v b' k))
    (hh : ∀ l, l ≠ k → b.repr (b' l) j = 0) :
    NoBand a A (normal i B v b j) := by
  let P := (b.toMatrix b').map (algebraMap K v.val.Completion)
  have him := fun b ↦ (isUnit_iff_isUnit_det _).mp (B.unit_eval i v (basisMat_unit b))
  have he : B.eval i v (basisMat b) * P = B.eval i v (basisMat b') := by
    rw [eval_eq, eval_eq]
    exact Gauge.evalMatrix_mul b (obs i B v) b'
  have he' : (B.eval i v (basisMat b))⁻¹ = P * (B.eval i v (basisMat b'))⁻¹ := by
    apply inv_eq_right_inv
    rw [← Matrix.mul_assoc, he, mul_nonsing_inv _ (him b')]
  apply h.scale (norm_nonneg (P j k))
  intro z
  rw [normal, he', Matrix.mul_apply, Fintype.sum_eq_single k, norm_mul]
  · rfl
  · intro l hl
    rw [show P j l = 0 from by simp [P, Basis.toMatrix_apply, hh l hl], zero_mul]

/-- An allowed place for tilt. -/
def Allowed (c : Comparison K n) (v : S) : Prop := v.val.IsInf ∨ c = 1

omit [DecidableEq n] in
lemma Allowed.choose_star {v : S} (h : Allowed c v) :
    ∃ star, v = S.inf star ∨ (c = 1 ∧ ∃ p, v = S.fin p) := by
  induction v using S.elim with
  | arch _ => exact ⟨_, .inl rfl⟩
  | nonarch p =>
    obtain ⟨star⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
    exact ⟨star, .inr ⟨Or.resolve_left h (Place.not_isInf_fin _), p, rfl⟩⟩

private lemma obstruction_of_mag
    (key : Key i c) {v : S} (hv : Allowed c v)
    {κ : ℝ} (hκ : 0 < κ) (hm : ∀ u, κ * Fintype.card n ≤ ∑ j, B.wt u j)
    (R : ℝ) {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ k b,
      (∀ p : Place K, p ∉ S → ∀ j l, p.abv (basisMat b j l) ≤ 1) →
      (∀ u l, (loc i B u).mag ⌈t⌉₊ (b l) ≤ exp (R * ⌈t⌉₊)) →
      (∀ u l, l ≠ k → (loc i B u).mag ⌈t⌉₊ (b l) ≤ 1) →
      NoBand (a * t) (A * t) (normal i B v b k) := by
  obtain ⟨star, hstar⟩ := hv.choose_star
  obtain ⟨C, hC₀, hC⟩ := coarse i B R
  obtain ⟨C', hC'⟩ := inv_bound S n hC₀
  obtain ⟨A', hA', hA'C, hA'C', hA'A⟩ :
      ∃ A', 0 < A' ∧ C ≤ A' ∧ C' ≤ A' ∧ A ≤ A' :=
    ⟨max 1 (max C (max C' A)), by positivity,
      le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
      le_max_of_le_right (le_max_of_le_right (le_max_right ..))⟩
  let D (k y z : n) (h : y ≠ z) : KeyData i c S := {
    toBetti := B
    κ := κ
    κ_pos := hκ
    mean := hm
    tilt := v
    star := star
    tilt_case := hstar
    k := k
    y := y
    z := z
    yz := h
    a := a / 2
    A := A'
    a_pos := by positivity
    A_pos := hA' }
  have bad : ∀ᶠ w in atTop, ∀ k y z h X, ¬ (D k y z h).Sample w X := by
    simp only [eventually_all]
    intro k y z h
    have H := key S (D k y z h)
    simpa only [KeyData.Unbounded, not_forall, not_exists, not_and, eventually_atTop] using H
  filter_upwards [tendsto_nat_ceil_atTop.eventually bad, eventually_ge_atTop (1:ℝ)] with
    t badt ht k b hout hx hsmall y z hmax hz hlow
  have ht₀ := zero_le_one.trans ht
  by_cases he : y = z
  · rw [he]
    exact mul_le_of_le_one_left hz.le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))
  have hw := Nat.le_ceil t
  have hb := ht.trans hw
  have hc u l j := max_le_iff.mp (hC _ hb u _ (hx u l) j)
  have hci := hC' _ hb _ (basisMat_unit b) hout (fun u j l ↦ (hc u l j).1)
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA'C (ht₀.trans hw))
  by_contra! hhi
  apply badt k y z he (basisMat b)
  refine {
    pos := Nat.ceil_pos.mpr (zero_lt_one.trans_le ht)
    unit := basisMat_unit b
    integral := fun h ↦ hout _ h
    small := ?_
    eval_le := ?_
    bound := fun u j l ↦ (hc u l j).1.trans hexp
    bound_inv := fun u j l ↦ (hci u j l).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA'C' (ht₀.trans hw)))
    tilt_max := hmax
    tilt_pos := hz
    tilt_lo := ?_
    tilt_hi := ?_ }
  · intro u j l hl
    change ‖B.eval i u _ j l‖ ≤ exp (-B.wt u j * _)
    rw [← obs_col, neg_mul, Real.exp_neg,
      ← one_div, le_div_iff₀' (Real.exp_pos _)]
    exact (obs_le i B u j _ _).trans (hsmall u l hl)
  · intro u j l
    change ‖B.eval i u _ j l‖ ≤ _
    rw [← obs_col]
    exact (hc u l j).2.trans hexp
  · refine (le_div_iff₀ hz).mpr ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      hz.le).trans hlow)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul hA'A hw ht₀ hA'.le)
  · refine (div_le_iff₀ hz).mpr (hhi.le.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hz.le))
    change _ ≤ -(a / 2) * _
    rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht, Nat.ceil_lt_add_one ht₀]) ha.le

variable [GeometryResults]

/-- The key obstruction at basis vectors with low line costs. -/
lemma obstruction_of_basis
    (key : Key i c) {v : S} (hv : Allowed c v)
    {κ : ℝ} (hκ : 0 < κ) (hm : ∀ u, κ * Fintype.card n ≤ ∑ j, B.wt u j)
    {δ g : ℝ} (hδ : 0 < δ) (hg : 0 ≤ g)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ t in atTop, ∀ k (b : Basis n K (n → K)),
      (∀ l, (sys i B).ht t (b l) ≤ (if l = k then g else 0) * t - δ * t) →
      NoBand (a * t) (A * t) (normal i B v b k) := by
  obtain ⟨C, hC⟩ := GeometryResults.representative (sys i B)
  obtain ⟨L, hL₀, hL⟩ := (sys i B).ht_lip
  filter_upwards [obstruction_of_mag key hv hκ hm g ha A, eventually_add_lt_slope hδ (L+C),
    eventually_ge_atTop 0] with t ho ht ht₀ k b hb
  choose z hz harch hnon using fun l ↦ hC ⌈t⌉₊ (b l) (b.ne_zero l)
  let b' := b.unitsSMul (fun l ↦ Units.mk0 (z l) (hz l))
  have hb' l : b' l = z l • b l := by
    simp only [b', Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
  rw [zero_mul, zero_add] at ht
  have he : L * |(⌈t⌉₊ : ℝ) - t| ≤ L := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil t))]
    exact mul_le_of_le_one_right hL₀ (sub_le_iff_le_add'.mpr (Nat.ceil_lt_add_one ht₀).le)
  have hbnd (u : S) (l) :
      (loc i B u).mag ⌈t⌉₊ (b' l) ≤ exp ((if l = k then g else 0) * t) := by
    rw [loc, ← TestSystem.mag_marked, hb']
    by_cases hu : u.val.IsInf
    · refine (harch l u.val hu).trans (Real.exp_le_exp.mpr ?_)
      linear_combination hL (⌈t⌉₊ : ℝ) t (b l) + he + hb l + ht.le
    · refine (hnon l u.val hu).trans (Real.one_le_exp ?_)
      exact mul_nonneg (by split <;> positivity) ht₀
  refine NoBand.normal_transfer (ho k b' ?_ ?_ ?_) ?_
  · intro p hp j l
    refine (le_supNormAt p (b' l) j).trans ?_
    rw [hb', ← (sys i B).mag_unmarked ⌈t⌉₊ hp]
    exact hnon l p (fun h ↦ hp (S.mem_of_isInf h))
  · intro u l
    have hl : (if l = k then g else 0) ≤ g := by split <;> simp [hg]
    exact (hbnd u l).trans (Real.exp_le_exp.mpr (mul_le_mul hl (Nat.le_ceil t) ht₀ hg))
  · intro u l hl
    simpa only [ite_eq_right hl, zero_mul, Real.exp_zero] using hbnd u l
  · intro l hl
    simp [hb', hl]

omit [GeometryResults] [DecidableEq n] in
lemma ordinate_card (f : ℕ → ℝ) (e : n ≃ Fin (Fintype.card n)) :
    ordinate f (Fintype.card n) = ∑ j, f (e j).val :=
  (Fin.sum_univ_eq_sum_range _ _).symm.trans (e.sum_comp _).symm

/-- One high direction criterion. If every line has cost at least
`-d t` and every line outside a hyperplane has cost at least
`(g-d) t` (both with some small loss), and the total cost budget is
exactly `g - d * dimension`, then short lines will fill that hyperplane.
Hence if `d > 0` and the means are positive, the key obstruction applies to
it, without building the realizing lines by hand. -/
lemma obstruction_centered
    (key : Key i c) {v : S} (hv : Allowed c v)
    {κ : ℝ} (hκ : 0 < κ) (hm : ∀ u, κ * Fintype.card n ≤ ∑ j, B.wt u j)
    {d g : ℝ}
    (hc : (sys i B).cost ⊤ = g - Fintype.card n * d)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hεd : Fintype.card n * ε < d)
    (hεg : Fintype.card n * ε < g)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ t in atTop, ∀ j (b : Basis n K (n → K)),
      (∀ x, x ≠ 0 → (0 - d - ε) * t ≤ (sys i B).ht t x) →
      (∀ x, b.repr x j ≠ 0 → (g - d - ε) * t ≤ (sys i B).ht t x) →
      NoBand (a * t) (A * t) (normal i B v b j) := by
  have hg := (mul_nonneg (Nat.cast_nonneg _) hε).trans hεg.le
  obtain ⟨C, hC⟩ := GeometryResults.minsum (sys i B)
  obtain ⟨p, hpe, hpd, hpg⟩ : ∃ p, Fintype.card n * ε < p ∧ p < d ∧ p < g := by
    simpa only [lt_min_iff] using exists_between (lt_min hεd hεg)
  filter_upwards [
    obstruction_of_basis key hv hκ hm (sub_pos.mpr hpd) hg ha A,
    eventually_add_lt_slope hpe C,
    eventually_ge_atTop 0] with t ho he ht j b lo high
  let e := Fintype.equivFin n
  obtain ⟨b', hb'⟩ := GeometryResults.minimizing (sys i B) t e
  obtain ⟨k, hk⟩ : ∃ k, b.repr (b' k) j ≠ 0 := by
    by_contra! hall
    have hz : b.coord j = 0 := b'.ext hall
    have h := DFunLike.congr_fun hz (b j)
    simp at h
  let residual l := (sys i B).ht t (b' l) - ((if l = k then g else 0) - d - ε) * t
  have sum_re : ∑ l, residual l < p * t := by
    have h := (abs_le.mp (hC t ht)).2
    rw [hc, ordinate_card _ e] at h
    simp_rw [residual, show ∀ l, _ = _ from hb']
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    rw [Finset.sum_ite_eq' Finset.univ k (fun _ => g), ite_eq_left (Finset.mem_univ k)]
    linear_combination h + he
  have re l : 0 ≤ residual l := by
    unfold residual
    rw [sub_nonneg]
    split
    · next h => subst l; exact high _ hk
    · exact lo _ (b'.ne_zero l)
  have rem l : residual l < p * t :=
    lt_of_le_of_lt (Finset.single_le_sum (fun s _ ↦ re s) (Finset.mem_univ l)) sum_re
  refine NoBand.normal_transfer (ho k b' ?_) ?_
  · intro l
    have h := (rem l).le
    unfold residual at h
    linear_combination h + mul_nonneg hε ht
  · intro l hl
    by_contra hne
    have h := (rem l).trans_le (mul_le_mul_of_nonneg_right hpg.le ht)
    unfold residual at h
    rw [ite_eq_right hl] at h
    linarith only [high _ hne, h]

end OAI.NumberTheory.Transcendence.CurvePeriods.Reduction

/-! ### A local lemma for the reweighting

Assign each of `n` rows a slope from a column (by a permutation), such
that on the span of the columns with slope `≤ a`, the rows assigned
slopes `≤ a` control the whole max norm. Uniform in the matrix and row
weights; works simultaneously at all thresholds. We can forget the
arithmetic here.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
open Finset Module

variable {F L J V : Type} [Field F] [NormedField L] [Algebra F L]
  [Fintype J] [DecidableEq J] [AddCommGroup V] [Module F V]
  (b : Basis J F V) (T : J → V →ₗ[F] L)

/-- Drop a row while controlling its size, on a set of fewer columns. -/
private lemma drop_row {w : J → ℝ} (hw : ∀ j, 0 < w j)
    (r s : Finset J) (h : s.card < r.card) :
    ∃ i ∈ r, ∀ x : V,
      (∀ j, b.repr x j ≠ 0 → j ∈ s) →
      ∀ M : ℝ, 0 ≤ M → (∀ j ∈ r.erase i, w j * ‖T j x‖ ≤ M) →
      w i * ‖T i x‖ ≤ (Fintype.card J : ℝ) * M := by
  have hdep : ¬ LinearIndependent L (fun i : r ↦ fun j : s ↦ T i (b j)) := by
    intro hi
    have := hi.fintype_card_le_finrank
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at this
    exact h.not_ge this
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨i, hi⟩ : ∃ i : r, ∀ k : r, ‖g k‖ / w k ≤ ‖g i‖ / w i := by
    have : Nonempty (r : Type) := ⟨j⟩
    exact Finite.exists_max _
  have hp := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj) (hw j.val)) (hi j)
  refine ⟨i, i.property, ?_⟩
  intro x hx M hM hm
  let f : V →ₗ[F] L := ∑ k : r, g k • T k
  have hf y : f y = ∑ k : r, g k * T k y := by simp [f, smul_eq_mul]
  have hf0 : f x = 0 := by
    rw [← b.sum_repr x, map_sum]
    refine sum_eq_zero fun l _ ↦ ?_
    rw [map_smul]
    by_cases hl : b.repr x l = 0
    · rw [hl, zero_smul]
    · have e : f (b l) = 0 := by
        rw [hf]
        simpa [smul_eq_mul] using congrFun hg ⟨l, hx l hl⟩
      rw [e, smul_zero]
  rw [hf, ← add_sum_erase _ _ (mem_univ i), add_eq_zero_iff_eq_neg] at hf0
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, div_mul_cancel₀ _ (hw i.val).ne', ← norm_mul, hf0, norm_neg,
    mul_left_comm]
  have hcard : (univ.erase i).card ≤ Fintype.card J :=
    (card_erase_le ..).trans (by rw [card_univ, Fintype.card_coe]; exact card_le_univ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hp.le hM))
  rw [← nsmul_eq_mul, ← sum_const]
  refine norm_sum_le_of_le _ ?_
  intro k hk
  have hk' : k.val ∈ r.erase i := mem_erase.mpr
    ⟨fun h' ↦ (mem_erase.mp hk).1 (Subtype.ext h'), k.property⟩
  rw [norm_mul]
  specialize hi k
  rw [div_le_iff₀ (hw _)] at hi
  exact le_trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm _ hk') hp.le)

private lemma row_match_aux {w : J → ℝ} (hw : ∀ j, 0 < w j) (σ : J → ℝ)
    (r s : Finset J) (h : r.card = s.card) :
    ∃ e : Equiv.Perm J, (∀ j ∈ r, e j ∈ s) ∧
      ∀ (x : V) (a : ℝ), (∀ j, b.repr x j ≠ 0 → j ∈ s ∧ σ j ≤ a) →
      ∀ M : ℝ, 0 ≤ M → (∀ j ∈ r, σ (e j) ≤ a → w j * ‖T j x‖ ≤ M) →
      ∀ j ∈ r, w j * ‖T j x‖ ≤ (Fintype.card J : ℝ) ^ s.card * M := by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have := card_eq_zero.mp h
      subst r
      exact ⟨Equiv.refl _, by simp⟩
    obtain ⟨k, hk, hkmax⟩ := s.exists_max_image σ hs
    obtain ⟨i, hi, hdrop⟩ := drop_row b T hw r (s.erase k)
      (h.symm ▸ card_erase_lt_of_mem hk)
    obtain ⟨e, he, he'⟩ := ih (s.erase k) (erase_ssubset hk) (r.erase i)
      (by rw [card_erase_of_mem hi, card_erase_of_mem hk, h])
    let g := e.trans (Equiv.swap (e i) k)
    have gi : g i = k := Equiv.swap_apply_left _ _
    have ge j (hj : j ∈ r.erase i) : g j = e j :=
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne (mem_erase.mp hj).1)
        (mem_erase.mp (he j hj)).1
    have hg j (hj : j ∈ r) : g j ∈ s := by
      by_cases hji : j = i
      · rwa [hji, gi]
      · have hj' := mem_erase.mpr ⟨hji, hj⟩
        rw [ge j hj']
        exact (mem_erase.mp (he j hj')).2
    refine ⟨g, hg, ?_⟩
    intro x a hx M hM hm j hj
    have hc : (1 : ℝ) ≤ Fintype.card J := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨k⟩)
    by_cases ha : σ k ≤ a
    · exact (hm j hj ((hkmax _ (hg j hj)).trans ha)).trans
        (le_mul_of_one_le_left hM (one_le_pow₀ hc))
    have hx' l (hl : b.repr x l ≠ 0) : l ∈ s.erase k ∧ σ l ≤ a :=
      let ⟨hl₁, hl₂⟩ := hx l hl
      ⟨mem_erase.mpr ⟨fun h' ↦ ha (h' ▸ hl₂), hl₁⟩, hl₂⟩
    have hb := he' x a hx' M hM fun l hl hla ↦
      hm l (mem_erase.mp hl).2 ((ge l hl) ▸ hla)
    rw [← card_erase_add_one hk, pow_succ', mul_assoc]
    by_cases hji : j = i
    · rw [hji]
      exact hdrop x (fun l hl ↦ (hx' l hl).1) _ (by positivity) hb
    · exact (hb j (mem_erase.mpr ⟨hji, hj⟩)).trans
        (le_mul_of_one_le_left (by positivity) hc)

omit [DecidableEq J] in
lemma row_match {w : J → ℝ} (hw : ∀ j, 0 < w j) (σ : J → ℝ) :
    ∃ e : Equiv.Perm J,
      ∀ (x : V) (a : ℝ), (∀ j, b.repr x j ≠ 0 → σ j ≤ a) →
      ∀ M : ℝ, 0 ≤ M → (∀ j, σ (e j) ≤ a → w j * ‖T j x‖ ≤ M) →
      ∀ j, w j * ‖T j x‖ ≤ Real.exp ((Fintype.card J : ℝ) ^ Fintype.card J) * M := by
  classical
  obtain ⟨e, -, h⟩ := row_match_aux b T hw σ univ univ rfl
  simp only [mem_univ, true_and, true_implies, card_univ] at h
  refine ⟨e, fun x a hx M hM hm j ↦ (h x a hx M hM hm j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) hM

end OAI.NumberTheory.Transcendence.CurvePeriods.Reduction

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.Gap
section

/-!
# Gaps give no intermediate rate

Given a graded basis at critical slopes with a top gap, clip that
last slope (it saves a gap in total cost). Subtract the clipped slopes
from the archimedean weights, assigning rows to columns as in `row_match`.
Any vector has a top occupied slope, and its archimedean norm was
controlled on rows whose weight is reduced by at most that (clipped)
slope. We can therefore propagate **lower** bounds on heights to
these new systems. Then `obstruction_centered` applies. This is a
version of the Davenport step not requiring lattice rounding in a
triangular basis.

Composing with complementary compounds gives the Plücker conclusion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {n : Type} [Fintype n] [DecidableEq n] {c : Comparison K n}
  (i : RootI K)

variable (B : Betti S c)

lemma total_cost :
    (sys i B).cost ⊤ = ∑ v, v.val.weight * ∑ j, B.wt v j :=
  (B.system i).cost

lemma mass_pos (S : Marks K) : 0 < S.mass := by
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  exact Finset.sum_pos (fun v _ ↦ v.val.weight_pos)
    ⟨S.inf w, Finset.mem_univ _⟩

section
open Finset

def iu : S → ℝ :=
  S.elim (fun _ ↦ 1) (fun _ ↦ 0)

private lemma iu_nonneg (v : S) : 0 ≤ iu v :=
  S.elim (motive := fun v ↦ 0 ≤ iu v) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) v

private lemma iu_sum : ∑ v : S, v.val.weight * iu v = 1 := by
  rw [S.sum]
  simp [iu, Place.sum_weight_inf]

variable (τ : n → ℝ) (f : S → ℝ) (e : S → Equiv.Perm n)

/-- Subtract clipped slopes at infinity; center. -/
def modified : Betti S c where
  r := B.r
  unit := B.unit
  wt v j := B.wt v j - (f v + iu v * τ (e v j))
  compat p v := by
    intro j l hjl
    refine B.compat p v ?_
    simpa [iu] using hjl

private lemma mod_local (v : S) :
    ∑ j, (modified B τ f e).wt v j =
      (∑ j, B.wt v j) - (f v * Fintype.card n + iu v * ∑ j, τ j) := by
  simp only [modified]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, Equiv.sum_comp (e v),
    sum_const, card_univ, nsmul_eq_mul, mul_comm (f v)]

private lemma mod_cost {g : ℝ} (hc : (sys i B).cost ⊤ = g + ∑ j, τ j) :
    (sys i (modified B τ f e)).cost ⊤ = g - Fintype.card n * ∑ v, v.val.weight * f v := by
  rw [total_cost]
  simp_rw [mod_local, mul_sub, mul_add, ← mul_assoc]
  rw [sum_sub_distrib, ← total_cost i, hc, sum_add_distrib, ← sum_mul, ← sum_mul, iu_sum]
  ring

private lemma choose_center [Nonempty n] {g : ℝ} (hg : 0 < g)
    (hc : (sys i B).cost ⊤ = g + ∑ j, τ j) :
    ∃ (f : S → ℝ) (κ : ℝ), 0 < κ ∧
      (0 < ∑ v, v.val.weight * f v) ∧
      ∀ e v, κ * Fintype.card n ≤ ∑ j, (modified B τ f e).wt v j := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨κ, hκ, hκg⟩ := exists_between (div_pos hg (mul_pos hn (mass_pos S)))
  rw [lt_div_iff₀ (mul_pos hn (mass_pos S)), ← mul_assoc] at hκg
  let f (v : S) :=
    ((∑ j, B.wt v j) - iu v * ∑ j, τ j) / Fintype.card n - κ
  have hf e v : ∑ j, (modified B τ f e).wt v j = κ * Fintype.card n := by
    rw [mod_local]
    dsimp only [f]
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    ring
  refine ⟨f, κ, hκ, ?_, fun e v ↦ (hf e v).ge⟩
  have he := mod_cost i B τ f (fun _ ↦ Equiv.refl _) hc
  rw [total_cost] at he
  simp_rw [hf] at he
  rw [← sum_mul, ← Marks.mass, mul_comm] at he
  have h := sub_pos.mpr (he ▸ hκg)
  rwa [sub_sub_cancel, mul_pos_iff_of_pos_left hn] at h

private lemma permute (t : ℝ) (ht : 0 ≤ t) (b : Basis n K (n → K)) :
    ∃ e, ∀ x : n → K, x ≠ 0 → ∀ a, (∀ j, b.repr x j ≠ 0 → τ j ≤ a) →
      (sys i B).ht t x ≤ (sys i (modified B τ f e)).ht t x +
        (S.mass * (Fintype.card n : ℝ) ^ Fintype.card n +
          ((∑ v, v.val.weight * f v) + a) * t) := by
  choose e he using fun v ↦ row_match b (obs i B v) (fun j ↦ Real.exp_pos (B.wt v j * t)) τ
  refine ⟨e, fun x hx a ha ↦ ?_⟩
  let C := (Fintype.card n : ℝ) ^ Fintype.card n
  let B' := modified B τ f e
  have heq : ∑ v : S, v.val.weight * (C + (f v + iu v * a) * t) =
      S.mass * C + ((∑ v, v.val.weight * f v) + a) * t := by
    simp_rw [mul_add, ← mul_assoc]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul]
    simp_rw [mul_add, ← mul_assoc]
    rw [sum_add_distrib, ← sum_mul, iu_sum, one_mul]
    rfl
  rw [← heq]
  apply TestSystem.ht_le_of_marked hx
  intro v
  let m := (loc i B' v).mag t x
  have hm : 0 < m := loc_pos i B' v t hx
  rw [Real.exp_add, mul_assoc]
  refine loc_le (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hm.le)) ?_
  refine he v x a ha _ (mul_nonneg (Real.exp_pos _).le hm.le) ?_
  intro j hj
  have hw : B.wt v j ≤ (f v + iu v * a) + B'.wt v j := by
    change _ ≤ _ + (B.wt v j - (f v + iu v * τ (e v j)))
    linear_combination mul_le_mul_of_nonneg_left hj (iu_nonneg v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (obs_le i B' v j x t) (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw ht))
    (norm_nonneg _)

end

variable {i B}

/-- A full slope budget with a unique top index is enough.
We express everything with *lower* bounds on heights of vectors
in terms of active basis coefficients. -/
lemma obstruction_graded [GeometryResults]
    (key : Key i c) {v : S} (hv : Allowed c v)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {b : ℕ → Basis n K (n → K)}
    {σ : n → ℝ}
    (lo : ∀ δ : ℝ, 0 < δ → ∀ᶠ s in atTop, ∀ x j, (b s).repr x j ≠ 0 →
      (σ j - δ) * t s ≤ (sys i B).ht (t s) x)
    (sum : (sys i B).cost ⊤ = ∑ j, σ j)
    {k : n} (top : ∀ j ≠ k, σ j < σ k)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ s in atTop, NoBand (a * t s) (A * t s) (normal i B v (b s) k) := by
  have : Nonempty n := ⟨k⟩
  obtain ⟨g, hg, gap⟩ : ∃ g, 0 < g ∧ ∀ j ≠ k, σ j ≤ σ k - g := by
    have h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ≠ k, σ j ≤ σ k - r := by
      rw [eventually_all]
      intro j
      rw [eventually_all]
      intro hj
      simp_rw [le_sub_comm]
      exact (eventually_le_nhds (sub_pos.mpr (top j hj))).filter_mono nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin.and h).exists)
  let τ j := σ j - if j = k then g else 0
  have hc : (sys i B).cost ⊤ = g + ∑ j, τ j := by
    simp [sum, τ, Finset.sum_sub_distrib]
  have tk : τ k = σ k - g := by simp [τ]
  have tmax j : τ j ≤ τ k := by
    by_cases hj : j = k
    · rw [hj]
    · simpa [τ, hj] using gap j hj
  obtain ⟨f, κ, hκ, hd, hm⟩ := choose_center i B τ hg hc
  let d := ∑ v, v.val.weight * f v
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ε, hε, hεd, hεg⟩ :
      ∃ ε, 0 < ε ∧ Fintype.card n * ε < d ∧ Fintype.card n * ε < g := by
    simpa only [lt_div_iff₀' hn, lt_min_iff] using
      exists_between (div_pos (lt_min hd hg) hn)
  have obstruction := eventually_all.mpr fun e ↦ ht.eventually
    (obstruction_centered key hv hκ (hm e) (mod_cost i B τ f e hc)
      hε.le hεd hεg ha A)
  let C := S.mass * (Fintype.card n : ℝ) ^ Fintype.card n
  filter_upwards [ht.eventually (eventually_ge_atTop 0), lo _ (half_pos hε),
    ht.eventually (eventually_add_lt_slope (half_lt_self hε) C), obstruction] with
    s ht₀ hlow herr hobs
  obtain ⟨e, he⟩ := permute i B τ f (t s) ht₀ (b s)
  refine hobs e k (b s) ?_ ?_
  · intro x hx
    have hne : ((b s).repr x).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff _ (b s).repr.injective).mpr hx)
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ τ hne
    have high := he x hx (τ j) (fun l hl ↦ hmax l (Finsupp.mem_support_iff.mpr hl))
    have hjσ : τ j ≤ σ j := sub_le_self _ (by split <;> positivity)
    dsimp only [C] at herr
    linear_combination high + hlow x j (Finsupp.mem_support_iff.mp hj) + herr.le
      + mul_le_mul_of_nonneg_right hjσ ht₀
  · intro x hxk
    have hx : x ≠ 0 := by rintro rfl; simp at hxk
    have high := he x hx (τ k) (fun j _ ↦ tmax j)
    rw [tk] at high
    dsimp only [C] at herr
    linear_combination high + hlow x k hxk + herr.le

/-! ### Exterior systems -/

variable (i B)

def wedge (k : ℕ) : Betti S (c.compound k) where
  r v := (B.r v).compound k
  unit v := Matrix.compound_isUnit _ (B.unit v)
  wt v I := ∑ j ∈ I.val, B.wt v j
  compat p v := by
    rw [Comparison.mat_compound, ← Matrix.compound_map,
      ← Matrix.compound_inv k ((isUnit_iff_isUnit_det _).mp (B.unit_r_map _ ℂ)),
      ← Matrix.compound_transpose, ← Matrix.compound_mul, ← Matrix.compound_mul]
    intro I J hne
    by_contra hb
    refine hne (Matrix.compound_weight_eq ?_ I J hb)
    intro x y h
    exact of_not_not (fun h' ↦ h (B.compat p v h'))

variable (k : ℕ)

lemma wt_wedge (v : S) (I) :
    (wedge B k).wt v I = ∑ j ∈ I.val, B.wt v j := rfl

lemma test_wedge (v : S) :
    (wedge B k).test i v = (B.test i v).compound k := by
  induction v using S.elim with
  | arch v =>
    simp only [Betti.test_inf, Betti.chart, Matrix.compound_map, Comparison.mat_compound,
      wedge, Matrix.compound_mul, Matrix.compound_transpose]
  | nonarch p =>
    simp only [Betti.test_fin, Matrix.compound_map, wedge]

lemma sys_wedge :
    sys i (wedge B k) = ((B.system i).compound k).toTest := by
  apply congrArg BasisSystem.toTest
  simp only [Betti.system, BasisSystem.compound]
  congr 1
  exact funext (test_wedge i B k)

lemma eval_wedge (v : S) (b : Basis n K (n → K)) :
    (wedge B k).eval i v (basisMat (compoundBasis k b)) =
      (B.eval i v (basisMat b)).compound k := by
  rw [Betti.eval, basisMat_compoundBasis, test_wedge, ← Matrix.compound_map,
    ← Matrix.compound_mul]
  rfl

lemma obs_wedge (v : S) (b : Basis n K (n → K)) (I J : powersetCard n k) :
    obs i (wedge B k) v I (compoundBasis k b J) =
      (B.eval i v (basisMat b)).compound k I J := by
  rw [← eval_wedge]
  exact obs_col i _ v (basisMat (compoundBasis k b)) I J

variable {i B k}

omit [DecidableEq n] in
lemma Allowed.compound {v : S} (hv : Allowed c v) (k : ℕ) :
    Allowed (c.compound k) v :=
  Or.imp id (fun h ↦ by rw [h, Comparison.compound_one]) hv

lemma norm_sign {F : Type} [NormedField F] (u : ℤˣ) :
    ‖((u : ℤ) : F)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Complementary compounds. -/
lemma NoBand.jacobi {v : S} {b : Basis n K (n → K)}
    {l : ℕ} (h : l + k = Fintype.card n) {K₀ : powersetCard n k}
    {a A : ℝ} (hb : NoBand a A (normal i (wedge B k) v (compoundBasis k b) K₀)) :
    NoBand a A (fun I ↦ ‖obs i (wedge B l) v I (compoundBasis l b (powersetCard.compl h K₀))‖) := by
  have hu := (isUnit_iff_isUnit_det _).mp (B.unit_eval i v (basisMat_unit b))
  refine (hb.pullback (powersetCard.compl h).symm.surjective).scale
    (norm_nonneg (B.eval i v (basisMat b)).det) ?_
  intro I
  obtain ⟨J, rfl⟩ := (powersetCard.compl h).surjective I
  rw [Function.comp_apply, Equiv.symm_apply_apply, normal, eval_wedge,
    ← Matrix.compound_inv k hu, obs_wedge, ← Matrix.compound_inv_apply h hu, norm_mul, norm_mul]
  rw [norm_sign, one_mul]

open Finset in
private lemma separation_sum {s : n → ℝ} {d : ℝ} {I : powersetCard n k}
    (lo : ∀ j ∉ I.val, s j ≤ d) (hi : ∀ j ∈ I.val, d < s j) :
    ∀ J : powersetCard n k, J ≠ I → ∑ j ∈ J.val, s j < ∑ j ∈ I.val, s j := by
  intro J h
  obtain ⟨i, hiI, hiJ⟩ : ∃ i ∈ I.val, i ∉ J.val :=
    (powersetCard.exists_mem_notMem_iff_ne ..).mp h.symm
  have hh :
      (∑ j, if j ∈ J.val then s j - d else 0) <
        ∑ j, if j ∈ I.val then s j - d else 0 := by
    refine sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ _, ?_⟩
    · split_ifs with hm hm' hm'
      · exact le_rfl
      · exact sub_nonpos.mpr (lo _ hm')
      · exact sub_nonneg.mpr (hi _ hm').le
      · exact le_rfl
    · rw [ite_eq_right hiJ, ite_eq_left hiI]
      exact sub_pos.mpr (hi _ hiI)
  simpa [sum_ite_mem, sum_sub_distrib] using hh

/-! ### Evaluation along profiles -/

/-- Linear asymptotic along a sequence. -/
structure Rate (t f : ℕ → ℝ) (a : ℝ) : Prop where
  times : Tendsto t atTop atTop
  tendsto : Tendsto (fun s ↦ f s / t s) atTop (𝓝 a)

variable {t : ℕ → ℝ}

namespace Rate
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma pos (h : Rate t f a) : ∀ᶠ s in atTop, 0 < t s :=
  h.times.eventually (eventually_gt_atTop _)

lemma lower (h : Rate t f a) (hb : b < a) : ∀ᶠ s in atTop, b * t s < f s := by
  filter_upwards [h.pos, (tendsto_order.mp h.tendsto).1 _ hb] with s hs
  exact (lt_div_iff₀ hs).mp

lemma upper (h : Rate t f a) (hb : a < b) : ∀ᶠ s in atTop, f s < b * t s := by
  filter_upwards [h.pos, (tendsto_order.mp h.tendsto).2 _ hb] with s hs
  exact (div_lt_iff₀ hs).mp

lemma mono (h : Rate t f a) (h' : Rate t g b) (hle : ∀ᶠ s in atTop, f s ≤ g s) :
    a ≤ b := by
  apply le_of_tendsto_of_tendsto h.tendsto h'.tendsto
  filter_upwards [h.pos, hle] with s hs hfg
  exact div_le_div_of_nonneg_right hfg hs.le

lemma const (ht : Tendsto t atTop atTop) (C : ℝ) : Rate t (fun _ ↦ C) 0 :=
  ⟨ht, tendsto_const_nhds.div_atTop ht⟩

lemma slope (ht : Tendsto t atTop atTop) (a : ℝ) : Rate t (fun s ↦ a * t s) a := by
  refine ⟨ht, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with s hs
  exact (mul_div_cancel_right₀ a hs.ne').symm

lemma add (h : Rate t f a) (h' : Rate t g b) : Rate t (fun s ↦ f s + g s) (a + b) :=
  ⟨h.times, by simp_rw [add_div]; exact h.tendsto.add h'.tendsto⟩

lemma add_const (h : Rate t f a) (C : ℝ) : Rate t (fun s ↦ f s + C) a := by
  simpa only [add_zero] using h.add (const h.times C)

lemma sub_const (h : Rate t f a) (C : ℝ) : Rate t (fun s ↦ f s - C) a := by
  simp_rw [sub_eq_add_neg]
  exact h.add_const _

lemma sum {J : Type} (ht : Tendsto t atTop atTop)
    {s : Finset J} {f : J → ℕ → ℝ} {a : J → ℝ} (h : ∀ j ∈ s, Rate t (f j) (a j)) :
    Rate t (fun r ↦ ∑ j ∈ s, f j r) (∑ j ∈ s, a j) := by
  refine ⟨ht, ?_⟩
  simp_rw [Finset.sum_div]
  exact tendsto_finsetSum s (fun j hj ↦ (h j hj).tendsto)

lemma bounded_error (h : Rate t f a) (C : ℝ)
    (hg : ∀ᶠ s in atTop, f s - C ≤ g s ∧ g s ≤ f s + C) :
    Rate t g a := by
  refine ⟨h.times, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.sub_const C).tendsto (h.add_const C).tendsto ?_ ?_⟩
  · filter_upwards [h.pos, hg] with s hs h
    exact div_le_div_of_nonneg_right h.1 hs.le
  · filter_upwards [h.pos, hg] with s hs h
    exact div_le_div_of_nonneg_right h.2 hs.le

lemma subseq (h : Rate t f a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Rate (t ∘ φ) (f ∘ φ) a :=
  ⟨h.times.comp hφ.tendsto_atTop, h.tendsto.comp hφ.tendsto_atTop⟩

end Rate

variable (i B t)

/-- A profile with accompanying bases. -/
structure Run (α : ℕ → ℝ) where
  profile : (sys i B).Profile t α
  e : n ≃ Fin (Fintype.card n)
  b : ℕ → Basis n K (n → K)
  minimizes (s) : (sys i B).Minimizes (t s) e (b s)

/-- Key hypothesis for the family. -/
def Keys (F : CmpFamily K) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (c : Comparison K n), F.mem c → Key i c

variable {i B t} {α : ℕ → ℝ} {F : CmpFamily K}

namespace Run

lemma nonempty [GeometryResults] (h : (sys i B).Profile t α) :
    Nonempty (Run i B t α) := by
  choose b hb using fun s ↦ GeometryResults.minimizing (sys i B) (t s) (Fintype.equivFin n)
  exact ⟨⟨h, _, b, hb⟩⟩

variable (r : Run i B t α)

def slope (j : n) := α (r.e j).val

lemma rate (j : n) :
    Rate t (fun s ↦ (sys i B).minimum (t s) (r.e j).val) (r.slope j) :=
  ⟨r.profile.times, r.profile.tendsto _ (r.e j).isLt⟩

lemma rate_basis (j : n) :
    Rate t (fun s ↦ (sys i B).ht (t s) (r.b s j)) (r.slope j) := by
  simp_rw [show ∀ s j, _ = _ from r.minimizes]
  exact rate r j

def pw (I : powersetCard n k) := ∑ j ∈ I.val, r.slope j

def pl (I : powersetCard n k) (s : ℕ) := compoundBasis k (r.b s) I

lemma pl_ne (I : powersetCard n k) (s : ℕ) : r.pl I s ≠ 0 :=
  (compoundBasis k _).ne_zero I

lemma sum_pw :
    (sys i (wedge B k)).cost ⊤ = ∑ I : powersetCard n k, r.pw I := by
  simp only [pw]
  rw [sys_wedge, BasisSystem.cost_compound, sum_sum_powersetCard]
  have he := r.profile.sum
  rw [ordinate_card _ r.e] at he
  unfold slope
  rw [he]

private lemma rate_pw (I : powersetCard n k) :
    Rate t (fun s ↦ ∑ j ∈ I.val, (sys i B).minimum (t s) (r.e j).val) (r.pw I) :=
  Rate.sum r.profile.times (fun j _ ↦ r.rate j)

variable [GeometryResults]

lemma rate_pl (I : powersetCard n k) :
    Rate t (fun s ↦ (sys i (wedge B k)).ht (t s) (r.pl I s)) (r.pw I) := by
  obtain ⟨C, hC⟩ := GeometryResults.wedge (B.system i) k
  rw [sys_wedge]
  refine (r.rate_pw I).bounded_error C ?_
  filter_upwards [(r.rate_pw I).pos] with s hs
  have h := hC (t s) hs.le _ _ (r.minimizes s)
  exact ⟨h.lower I _ (by simp [pl]), h.upper I⟩

private lemma lo (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ s in atTop, ∀ x I, (compoundBasis k (r.b s)).repr x I ≠ 0 →
      (r.pw I - δ) * t s ≤ (sys i (wedge B k)).ht (t s) x := by
  obtain ⟨C, hC⟩ := GeometryResults.wedge (B.system i) k
  rw [sys_wedge]
  filter_upwards [r.profile.times.eventually (eventually_ge_atTop 0),
    eventually_all.mpr (fun I : powersetCard n k ↦
      ((r.rate_pw I).sub_const C).lower (sub_lt_self _ hδ))] with s hs hall x I hx
  exact (hall I).le.trans ((hC (t s) hs _ _ (r.minimizes s)).lower I x hx)

def Cut (I : powersetCard n k) : Prop :=
  ∃ d, (∀ j ∈ I.val, r.slope j ≤ d) ∧ (∀ j ∉ I.val, d < r.slope j)

/-- Plücker coordinate conclusion (paper's lem:plucker). Tilt at
a finite place is included if the comparison is trivial. -/
lemma noBand (key : Keys i F) (hc : F.mem c)
    {I : powersetCard n k} (cut : r.Cut I)
    {v : S} (hv : Allowed c v)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ s in atTop, NoBand (a * t s) (A * t s)
      (fun J ↦ ‖obs i (wedge B k) v J (r.pl I s)‖) := by
  let l := Fintype.card n - k
  have h : k + l = Fintype.card n :=
    Nat.add_sub_of_le (I.property ▸ Finset.card_le_univ I.val)
  obtain ⟨K₀, rfl⟩ := (powersetCard.compl h).surjective I
  obtain ⟨d, hlo, hhi⟩ := cut
  have top : ∀ J ≠ K₀, r.pw J < r.pw K₀ := by
    refine separation_sum (d := d) (fun j hj ↦ hlo j (powersetCard.mem_compl.mpr hj)) ?_
    exact fun j hj ↦ hhi j (fun h' ↦ powersetCard.mem_compl.mp h' hj)
  filter_upwards [obstruction_graded (key _ _ (F.compound l hc)) (hv.compound l)
    r.profile.times r.lo r.sum_pw top ha A] with s hs
  exact hs.jacobi h

end Run

/-! ### Convergence criterion -/

lemma rate_minimum [GeometryResults] (h : (sys i B).Profile t α) (hk : k ≤ Fintype.card n) :
    Rate t (fun s ↦ (sys i (wedge B k)).minimum (t s) 0) (ordinate α k) := by
  have hh : Rate t (fun s ↦ ordinate ((sys i B).minimum (t s)) k) (ordinate α k) :=
    Rate.sum h.times (fun j hj ↦
      ⟨h.times, h.tendsto j ((Finset.mem_range.mp hj).trans_le hk)⟩)
  obtain ⟨C, hC⟩ := GeometryResults.wedge_min (B.system i) k hk
  rw [sys_wedge]
  apply hh.bounded_error C
  filter_upwards [hh.pos] with s hs
  have hbound := abs_le.mp (hC (t s) hs.le)
  rw [sub_le_iff_le_add', neg_le_sub_iff_le_add, ← sub_le_iff_le_add] at hbound
  exact hbound

lemma convergence_of_cut [GeometryResults]
    (h : ∀ t α (r : Run i B t α) k (I : powersetCard n k),
      r.Cut I → ∀ u β, Rate u (fun s ↦ (sys i (wedge B k)).minimum (u s) 0) β →
        β ≤ r.pw I) :
    (sys i B).Converges := by
  by_contra hn
  obtain ⟨t, u, α, β, k, ht, hu, -, hk, hgap, hlt⟩ := GeometryResults.divergence _ hn
  obtain ⟨r⟩ := Run.nonempty ht
  let I : powersetCard n k := ⟨initialFinset r.e k, card_initialFinset r.e hk.le⟩
  have cut : r.Cut I := by
    refine ⟨α (k - 1), ?_, ?_⟩
    · intro j hj
      have hltj := mem_initialFinset.mp hj
      exact ht.mono (r.e j).isLt ((Nat.sub_le k 1).trans_lt hk) (by omega)
    · intro j hj
      have hj' := not_lt.mp (mt mem_initialFinset.mpr hj)
      exact hgap.trans_le (ht.mono hk (r.e j).isLt hj')
  exact hlt.not_ge ((h t α r k I cut u _ (rate_minimum hu hk.le)).trans_eq
    (sum_initialFinset r.e α hk.le))

end OAI.NumberTheory.Transcendence.CurvePeriods.Reduction

end
end
end
