import Conjectures.Tfc.Tf079Part01.Charts
import Conjectures.Tfc.Tf079Part01

noncomputable section

open MeasureTheory Filter Topology Set Metric
open TfcTf000 Spectral079.Chart

namespace Tf079Part02

abbrev UnitBall (N : ℕ) := Metric.closedBall (0 : Space N) 1
abbrev ContBall (N : ℕ) := ContinuousMap (UnitBall N) ℝ

def ballMeas (N : ℕ) : Measure (UnitBall N) :=
  (volume : Measure (Space N)).comap (Subtype.val : UnitBall N → Space N)

def Lb (a : Parameters) : ℝ :=
  (a.q * (a.p - 2) / (2 * (a.q - a.p))) ^ (1 / (a.q - 2))

def sb (a : Parameters) : ℝ := (Lb a) ^ a.p

def bval (a : Parameters) : ℝ :=
  (Lb a) ^ (2 - a.p) + (Lb a) ^ (a.q - a.p)

def turn (a : Parameters) : ℝ := (2 / a.q) ^ (a.p / (a.q - 2))

def Ffun (a : Parameters) (h : ℝ) : ℝ :=
  ((sb a * h) ^ (2 / a.p - 1) + (sb a * h) ^ (a.q / a.p - 1)) / bval a

def ellfun (a : Parameters) (ρ : ℝ) : ℝ :=
  (2 / a.p - 1) * ρ ^ (2 / a.p - 2) + (a.q / a.p - 1) * ρ ^ (a.q / a.p - 2)

def fpot (a : Parameters) (ρ : ℝ) : ℝ :=
  ρ ^ (2 / a.p) / 2 + ρ ^ (a.q / a.p) / a.q

def opfun (a : Parameters) (z : ContBall a.N) (x : UnitBall a.N) : ℝ :=
  ∫ t, rieszKernel a.N a.alpha (x.val - t.val) * z t ∂ballMeas a.N

def isRadial {N : ℕ} (z : ContBall N) : Prop :=
  ∀ a d : UnitBall N, ‖a.val‖ = ‖d.val‖ → z a = z d

def isContact (a : Parameters) (Λ : ℝ) (z : ContBall a.N) : Prop :=
  isRadial z ∧ 0 < Λ ∧
    (∀ x : UnitBall a.N, turn a < z x ∧ Ffun a (z x) = Λ * opfun a z x) ∧
    (∀ x : UnitBall a.N, ‖x.val‖ = 1 → z x = 1)

section ParameterAlgebra

variable {a : Parameters}

theorem Lb_eq_jumpValue : Lb a = BoundaryScalar.jumpValue a.p a.q := rfl

theorem bval_eq_boundaryNonlinearity :
    bval a = BoundaryScalar.boundaryNonlinearity a.p a.q (Lb a) := rfl

theorem Lb_pos (ha : a.IsAdmissible) (hp : 2 < a.p) : 0 < Lb a :=
  Endpoint.jumpValue_pos hp ha.q_gt_p

theorem Lb_pow_q_sub_two (ha : a.IsAdmissible) (hp : 2 < a.p) :
    (Lb a) ^ (a.q - 2) = a.q * (a.p - 2) / (2 * (a.q - a.p)) :=
  Endpoint.jumpValue_power hp ha.q_gt_p

theorem sb_pos (ha : a.IsAdmissible) (hp : 2 < a.p) : 0 < sb a :=
  Real.rpow_pos_of_pos (Lb_pos ha hp) _

theorem bval_pos (ha : a.IsAdmissible) (hp : 2 < a.p) : 0 < bval a := by
  have hL := Lb_pos ha hp
  exact add_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hL _)

theorem turn_pos (ha : a.IsAdmissible) (hp : 2 < a.p) : 0 < turn a := by
  have hq : 0 < a.q := by linarith [ha.q_gt_p]
  exact Real.rpow_pos_of_pos (div_pos zero_lt_two hq) _

theorem turn_lt_one (ha : a.IsAdmissible) (hp : 2 < a.p) : turn a < 1 := by
  have hq2 : 2 < a.q := hp.trans ha.q_gt_p
  have hq : 0 < a.q := by linarith
  have hexp : 0 < a.p / (a.q - 2) := div_pos (by linarith) (by linarith)
  have hbase : 2 / a.q < 1 := (div_lt_one hq).mpr hq2
  exact Real.rpow_lt_one (div_nonneg zero_le_two hq.le) hbase hexp

theorem sb_mul_turn (ha : a.IsAdmissible) (hp : 2 < a.p) :
    sb a * turn a = (BoundaryScalar.lambdaStar a.p a.q) ^ a.p := by
  have hpq := ha.q_gt_p
  have hq : 0 < a.q := by linarith
  have hL := Lb_pos ha hp
  have hst := BoundaryScalar.lambdaStar_pos hp hpq
  have hfac : Lb a = (a.q / 2) ^ (1 / (a.q - 2)) * BoundaryScalar.lambdaStar a.p a.q :=
    BoundaryScalar.factor_of_power hp hpq hL (Lb_pow_q_sub_two ha hp)
  have h1 : 1 / (a.q - 2) * a.p = a.p / (a.q - 2) := by ring
  unfold sb turn
  rw [hfac, Real.mul_rpow (Real.rpow_pos_of_pos (div_pos hq zero_lt_two) _).le hst.le,
    ← Real.rpow_mul (div_pos hq zero_lt_two).le, h1, mul_right_comm,
    ← Real.mul_rpow (div_pos hq zero_lt_two).le (div_pos zero_lt_two hq).le]
  have h2 : a.q / 2 * (2 / a.q) = 1 := by field_simp
  rw [h2, Real.one_rpow, one_mul]

theorem Ffun_of_pow (ha : a.IsAdmissible) (hp : 2 < a.p) {s : ℝ} (hs : 0 < s) :
    Ffun a (s ^ a.p / sb a) = BoundaryScalar.boundaryNonlinearity a.p a.q s / bval a := by
  have hsb := sb_pos ha hp
  have hp0 : a.p ≠ 0 := by linarith
  unfold Ffun BoundaryScalar.boundaryNonlinearity
  rw [mul_div_cancel₀ _ hsb.ne']
  rw [← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le]
  have h1 : a.p * (2 / a.p - 1) = 2 - a.p := by field_simp
  have h2 : a.p * (a.q / a.p - 1) = a.q - a.p := by field_simp
  rw [h1, h2]

theorem Ffun_one (ha : a.IsAdmissible) (hp : 2 < a.p) : Ffun a 1 = 1 := by
  have hsb := sb_pos ha hp
  have h := Ffun_of_pow ha hp (Lb_pos ha hp)
  rw [show (Lb a) ^ a.p / sb a = 1 by exact div_self hsb.ne'] at h
  rw [h, ← bval_eq_boundaryNonlinearity, div_self (bval_pos ha hp).ne']

theorem ellfun_eq_diag {s : ℝ} : ellfun a (s ^ a.p) = Spectral079.diag a.p a.q s := rfl

theorem ellfun_pos (ha : a.IsAdmissible) (hp : 2 < a.p) {h : ℝ} (hh : turn a < h) :
    0 < ellfun a (sb a * h) := by
  have hpq := ha.q_gt_p
  have hp0 : 0 < a.p := by linarith
  have hsb := sb_pos ha hp
  have hρ : 0 < sb a * h := mul_pos hsb ((turn_pos ha hp).trans hh)
  have hst := BoundaryScalar.lambdaStar_pos hp hpq
  have hρgt : (BoundaryScalar.lambdaStar a.p a.q) ^ a.p < sb a * h := by
    rw [← sb_mul_turn ha hp]
    exact mul_lt_mul_of_pos_left hh hsb
  have hfac : ellfun a (sb a * h) =
      (sb a * h) ^ (2 / a.p - 2) *
        ((a.q / a.p - 1) * (sb a * h) ^ ((a.q - 2) / a.p) - (1 - 2 / a.p)) := by
    unfold ellfun
    rw [mul_sub, ← mul_assoc, mul_comm ((sb a * h) ^ (2 / a.p - 2)) (a.q / a.p - 1),
      mul_assoc, ← Real.rpow_add hρ]
    have hexp : 2 / a.p - 2 + (a.q - 2) / a.p = a.q / a.p - 2 := by field_simp; ring
    rw [hexp]
    ring
  rw [hfac]
  refine mul_pos (Real.rpow_pos_of_pos hρ _) (sub_pos.mpr ?_)
  have hpow : (BoundaryScalar.lambdaStar a.p a.q) ^ (a.q - 2) <
      (sb a * h) ^ ((a.q - 2) / a.p) := by
    have h1 : (BoundaryScalar.lambdaStar a.p a.q) ^ (a.q - 2) =
        ((BoundaryScalar.lambdaStar a.p a.q) ^ a.p) ^ ((a.q - 2) / a.p) := by
      rw [← Real.rpow_mul hst.le, mul_div_cancel₀ _ hp0.ne']
    rw [h1]
    exact Real.rpow_lt_rpow (Real.rpow_pos_of_pos hst _).le hρgt (div_pos (by linarith) hp0)
  rw [BoundaryScalar.lambdaStar_power hp hpq] at hpow
  have hqp : 0 < a.q / a.p - 1 := by
    rw [sub_pos, one_lt_div hp0]
    exact hpq
  have hmul := mul_lt_mul_of_pos_left hpow hqp
  have hlhs : (a.q / a.p - 1) * ((a.p - 2) / (a.q - a.p)) = 1 - 2 / a.p := by
    have hqpn : a.q - a.p ≠ 0 := (sub_pos.mpr hpq).ne'
    field_simp
  rwa [hlhs] at hmul

theorem hasDerivAt_Ffun (ha : a.IsAdmissible) (hp : 2 < a.p) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (Ffun a) ((sb a / bval a) * ellfun a (sb a * h)) h := by
  have hsb := sb_pos ha hp
  have hρ : 0 < sb a * h := mul_pos hsb hh
  have hd0 : HasDerivAt (fun t : ℝ => sb a * t) (sb a) h := by
    simpa using (hasDerivAt_id h).const_mul (sb a)
  have hd1 : HasDerivAt (fun t : ℝ => (sb a * t) ^ (2 / a.p - 1))
      ((2 / a.p - 1) * (sb a * h) ^ (2 / a.p - 2) * sb a) h := by
    have hr := (Real.hasDerivAt_rpow_const (p := 2 / a.p - 1) (Or.inl hρ.ne')).comp h hd0
    simpa only [Function.comp_def, show 2 / a.p - 1 - 1 = 2 / a.p - 2 by ring] using hr
  have hd2 : HasDerivAt (fun t : ℝ => (sb a * t) ^ (a.q / a.p - 1))
      ((a.q / a.p - 1) * (sb a * h) ^ (a.q / a.p - 2) * sb a) h := by
    have hr := (Real.hasDerivAt_rpow_const (p := a.q / a.p - 1) (Or.inl hρ.ne')).comp h hd0
    simpa only [Function.comp_def, show a.q / a.p - 1 - 1 = a.q / a.p - 2 by ring] using hr
  have hsum : HasDerivAt (Ffun a)
      (((2 / a.p - 1) * (sb a * h) ^ (2 / a.p - 2) * sb a +
        (a.q / a.p - 1) * (sb a * h) ^ (a.q / a.p - 2) * sb a) / bval a) h :=
    (hd1.add hd2).div_const (bval a)
  refine hsum.congr_deriv ?_
  unfold ellfun
  ring

theorem hasDerivAt_ellfun {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (ellfun a)
      ((2 / a.p - 1) * (2 / a.p - 2) * ρ ^ (2 / a.p - 3) +
        (a.q / a.p - 1) * (a.q / a.p - 2) * ρ ^ (a.q / a.p - 3)) ρ := by
  have hd1 := (Real.hasDerivAt_rpow_const (p := 2 / a.p - 2) (Or.inl hρ.ne')).const_mul
    (2 / a.p - 1)
  have hd2 := (Real.hasDerivAt_rpow_const (p := a.q / a.p - 2) (Or.inl hρ.ne')).const_mul
    (a.q / a.p - 1)
  have hsum : HasDerivAt (ellfun a)
      ((2 / a.p - 1) * ((2 / a.p - 2) * ρ ^ (2 / a.p - 2 - 1)) +
        (a.q / a.p - 1) * ((a.q / a.p - 2) * ρ ^ (a.q / a.p - 2 - 1))) ρ :=
    hd1.add hd2
  refine hsum.congr_deriv ?_
  rw [show 2 / a.p - 2 - 1 = 2 / a.p - 3 by ring,
    show a.q / a.p - 2 - 1 = a.q / a.p - 3 by ring]
  ring

theorem hasDerivAt_fpot (ha : a.IsAdmissible) (hp : 2 < a.p) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fpot a) ((bval a / a.p) * Ffun a (ρ / sb a)) ρ := by
  have hp0 : a.p ≠ 0 := by linarith
  have hq0 : a.q ≠ 0 := by linarith [ha.q_gt_p]
  have hsb := sb_pos ha hp
  have hd1 := (Real.hasDerivAt_rpow_const (p := 2 / a.p) (Or.inl hρ.ne')).div_const 2
  have hd2 := (Real.hasDerivAt_rpow_const (p := a.q / a.p) (Or.inl hρ.ne')).div_const a.q
  have hsum : HasDerivAt (fpot a)
      ((2 / a.p) * ρ ^ (2 / a.p - 1) / 2 + (a.q / a.p) * ρ ^ (a.q / a.p - 1) / a.q) ρ :=
    hd1.add hd2
  refine hsum.congr_deriv ?_
  unfold Ffun
  rw [mul_div_cancel₀ _ hsb.ne']
  have hb0 : bval a ≠ 0 := (bval_pos ha hp).ne'
  field_simp

theorem fpot_of_pow (hp : 2 < a.p) {s : ℝ} (hs : 0 ≤ s) :
    fpot a (s ^ a.p) = s ^ 2 / 2 + s ^ a.q / a.q := by
  have hp0 : a.p ≠ 0 := by linarith
  unfold fpot
  rw [← Real.rpow_mul hs, ← Real.rpow_mul hs, mul_div_cancel₀ _ hp0, mul_div_cancel₀ _ hp0,
    Real.rpow_two]

theorem maxwell_zero (ha : a.IsAdmissible) (hp : 2 < a.p) :
    fpot a (sb a) - (1 / a.p) * bval a * sb a = 0 := by
  have hL := Lb_pos ha hp
  have hpq := ha.q_gt_p
  have hp0 : a.p ≠ 0 := by linarith
  have hq0 : a.q ≠ 0 := by linarith
  have hqp0 : a.q - a.p ≠ 0 := (sub_pos.mpr hpq).ne'
  unfold sb
  rw [fpot_of_pow hp hL.le]
  have hbi : bval a * (Lb a) ^ a.p = (Lb a) ^ 2 + (Lb a) ^ a.q :=
    BoundaryScalar.boundary_interaction hL rfl
  rw [mul_assoc, hbi]
  have hpow : (Lb a) ^ a.q = (Lb a) ^ 2 * (Lb a) ^ (a.q - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hL]
    congr 1; ring
  rw [hpow, Lb_pow_q_sub_two ha hp]
  field_simp
  ring

theorem taylor_bound_of_lipschitz_deriv {φ φ' : ℝ → ℝ} {u v K : ℝ}
    (hderiv : ∀ t ∈ Icc u v, HasDerivAt φ (φ' t) t)
    (hlip : ∀ t ∈ Icc u v, ∀ s ∈ Icc u v, |φ' t - φ' s| ≤ K * |t - s|)
    {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    |φ y - φ x - φ' x * (y - x)| ≤ K * (y - x) ^ 2 := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hK : 0 ≤ K := by
      have h := hlip x hx y hy
      have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
      nlinarith [abs_nonneg (φ' x - φ' y)]
    let ψ : ℝ → ℝ := fun t => φ t - φ' x * t
    have hψ : ∀ t ∈ Icc u v, HasDerivAt ψ (φ' t - φ' x) t := fun t ht =>
      (hderiv t ht).sub (by simpa using (hasDerivAt_id t).const_mul (φ' x))
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · have hsub : Icc x y ⊆ Icc u v := Icc_subset_Icc hx.1 hy.2
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope ψ (fun t => φ' t - φ' x) hxy
        (fun t ht => (hψ t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hψ t (hsub (Ioo_subset_Icc_self ht)))
      have heq : φ y - φ x - φ' x * (y - x) = (φ' c - φ' x) * (y - x) := by
        have h1 : (φ' c - φ' x) * (y - x) = ψ y - ψ x := by
          rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
        dsimp [ψ] at h1
        linarith
      rw [heq, abs_mul]
      have hcx : |c - x| ≤ |y - x| := by
        rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hxy)]
        exact sub_le_sub_right hc.2.le x
      have h1 := hlip c (hsub (Ioo_subset_Icc_self hc)) x hx
      calc |φ' c - φ' x| * |y - x|
          ≤ (K * |c - x|) * |y - x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ (K * |y - x|) * |y - x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcx hK) (abs_nonneg _)
        _ = K * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    · have hsub : Icc y x ⊆ Icc u v := Icc_subset_Icc hy.1 hx.2
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope ψ (fun t => φ' t - φ' x) hyx
        (fun t ht => (hψ t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hψ t (hsub (Ioo_subset_Icc_self ht)))
      have heq : φ y - φ x - φ' x * (y - x) = (φ' c - φ' x) * (y - x) := by
        have h1 : (φ' c - φ' x) * (x - y) = ψ x - ψ y := by
          rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')]
        dsimp [ψ] at h1
        linarith
      rw [heq, abs_mul]
      have hcx : |c - x| ≤ |y - x| := by
        rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hyx)]
        linarith [hc.1]
      have h1 := hlip c (hsub (Ioo_subset_Icc_self hc)) x hx
      calc |φ' c - φ' x| * |y - x|
          ≤ (K * |c - x|) * |y - x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ (K * |y - x|) * |y - x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcx hK) (abs_nonneg _)
        _ = K * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem lipschitz_of_hasDerivAt_bdd {g g' : ℝ → ℝ} {u v K : ℝ}
    (hd : ∀ t ∈ Icc u v, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Icc u v, |g' t| ≤ K)
    {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    |g x - g y| ≤ K * |x - y| := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hxy | hyx
    · have hsub : Icc x y ⊆ Icc u v := Icc_subset_Icc hx.1 hy.2
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g g' hxy
        (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
      have heq : g y - g x = g' c * (y - x) := by
        rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
      rw [abs_sub_comm, heq, abs_mul, abs_sub_comm y x]
      exact mul_le_mul_of_nonneg_right (hb c (hsub (Ioo_subset_Icc_self hc))) (abs_nonneg _)
    · have hsub : Icc y x ⊆ Icc u v := Icc_subset_Icc hy.1 hx.2
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g g' hyx
        (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
      have heq : g x - g y = g' c * (x - y) := by
        rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')]
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb c (hsub (Ioo_subset_Icc_self hc))) (abs_nonneg _)

theorem Ffun_taylor_bound (ha : a.IsAdmissible) (hp : 2 < a.p) {u v : ℝ} (hu : 0 < u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
      |Ffun a y - Ffun a x - (sb a / bval a) * ellfun a (sb a * x) * (y - x)| ≤ K * (y - x) ^ 2 := by
  by_cases huv : u ≤ v
  · have hsb := sb_pos ha hp
    let g' : ℝ → ℝ := fun t => (sb a / bval a) * ellfun a (sb a * t)
    let g'' : ℝ → ℝ := fun t => (sb a / bval a) *
      ((2 / a.p - 1) * (2 / a.p - 2) * (sb a * t) ^ (2 / a.p - 3) +
        (a.q / a.p - 1) * (a.q / a.p - 2) * (sb a * t) ^ (a.q / a.p - 3)) * sb a
    have hgd : ∀ t ∈ Icc u v, HasDerivAt g' (g'' t) t := by
      intro t ht
      have hρ : 0 < sb a * t := mul_pos hsb (hu.trans_le ht.1)
      have h0 : HasDerivAt (fun s : ℝ => sb a * s) (sb a) t := by
        simpa using (hasDerivAt_id t).const_mul (sb a)
      have hc : HasDerivAt g'
          ((sb a / bval a) * (((2 / a.p - 1) * (2 / a.p - 2) * (sb a * t) ^ (2 / a.p - 3) +
            (a.q / a.p - 1) * (a.q / a.p - 2) * (sb a * t) ^ (a.q / a.p - 3)) * sb a)) t :=
        ((hasDerivAt_ellfun (a := a) hρ).comp t h0).const_mul (sb a / bval a)
      refine hc.congr_deriv ?_
      dsimp [g'']
      ring
    have hcont : ContinuousOn (fun t => |g'' t|) (Icc u v) := by
      intro t ht
      have hρ : 0 < sb a * t := mul_pos hsb (hu.trans_le ht.1)
      have h1 : ContinuousAt (fun s : ℝ => (sb a * s) ^ (2 / a.p - 3)) t :=
        (continuousAt_const.mul continuousAt_id).rpow_const (Or.inl hρ.ne')
      have h2 : ContinuousAt (fun s : ℝ => (sb a * s) ^ (a.q / a.p - 3)) t :=
        (continuousAt_const.mul continuousAt_id).rpow_const (Or.inl hρ.ne')
      exact (((continuousAt_const.mul ((continuousAt_const.mul h1).add
        (continuousAt_const.mul h2))).mul continuousAt_const).abs).continuousWithinAt
    obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) hcont
    refine ⟨|g'' t₀|, abs_nonneg _, fun x hx y hy => ?_⟩
    exact taylor_bound_of_lipschitz_deriv
      (fun t ht => hasDerivAt_Ffun ha hp (hu.trans_le ht.1))
      (fun s hs t ht => lipschitz_of_hasDerivAt_bdd hgd
        (fun r hr => hmax hr) hs ht) hx hy
  · refine ⟨0, le_rfl, fun x hx => (huv (hx.1.trans hx.2)).elim⟩

theorem fpot_taylor_bound (ha : a.IsAdmissible) (hp : 2 < a.p) {u v : ℝ} (hu : 0 < u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
      |fpot a y - fpot a x - (bval a / a.p) * Ffun a (x / sb a) * (y - x)| ≤ K * (y - x) ^ 2 := by
  by_cases huv : u ≤ v
  · have hsb := sb_pos ha hp
    let g' : ℝ → ℝ := fun t => (bval a / a.p) * Ffun a (t / sb a)
    let g'' : ℝ → ℝ := fun t => (1 / a.p) * ellfun a t
    have hgd : ∀ t ∈ Icc u v, HasDerivAt g' (g'' t) t := by
      intro t ht
      have ht0 : 0 < t := hu.trans_le ht.1
      have hd0 : HasDerivAt (fun s : ℝ => s / sb a) (1 / sb a) t := by
        simpa using (hasDerivAt_id t).div_const (sb a)
      have hc : HasDerivAt g'
          ((bval a / a.p) * ((sb a / bval a) * ellfun a (sb a * (t / sb a)) * (1 / sb a))) t :=
        ((hasDerivAt_Ffun ha hp (div_pos ht0 hsb)).comp t hd0).const_mul (bval a / a.p)
      refine hc.congr_deriv ?_
      dsimp [g'']
      rw [mul_div_cancel₀ _ hsb.ne']
      have hb0 : bval a ≠ 0 := (bval_pos ha hp).ne'
      have hsb0 : sb a ≠ 0 := hsb.ne'
      field_simp
    have hcont : ContinuousOn (fun t => |g'' t|) (Icc u v) := by
      intro t ht
      have ht0 : 0 < t := hu.trans_le ht.1
      have h1 : ContinuousAt (fun s : ℝ => s ^ (2 / a.p - 2)) t :=
        continuousAt_id.rpow_const (Or.inl ht0.ne')
      have h2 : ContinuousAt (fun s : ℝ => s ^ (a.q / a.p - 2)) t :=
        continuousAt_id.rpow_const (Or.inl ht0.ne')
      exact ((continuousAt_const.mul ((continuousAt_const.mul h1).add
        (continuousAt_const.mul h2))).abs).continuousWithinAt
    obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) hcont
    refine ⟨|g'' t₀|, abs_nonneg _, fun x hx y hy => ?_⟩
    exact taylor_bound_of_lipschitz_deriv
      (fun t ht => hasDerivAt_fpot ha hp (hu.trans_le ht.1))
      (fun s hs t ht => lipschitz_of_hasDerivAt_bdd hgd
        (fun r hr => hmax hr) hs ht) hx hy
  · refine ⟨0, le_rfl, fun x hx => (huv (hx.1.trans hx.2)).elim⟩

end ParameterAlgebra

section MeasureAndRadial

variable {N : ℕ}

theorem measurePreserving_ballMeas (hN : 1 ≤ N) :
    MeasurePreserving (Subtype.val : UnitBall N → Space N)
      (ballMeas N) (Spectral079.coreMeasure N 1) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  unfold ballMeas
  rw [core_closed hN]
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht => measurableSet_closedBall.subtype_image ht) _ (measurable_subtype_coe hs),
    Measure.restrict_apply hs, Set.image_preimage_eq_inter_range, Subtype.range_coe]

theorem integral_ballMeas (hN : 1 ≤ N) (f : Space N → ℝ) :
    (∫ t : UnitBall N, f t.val ∂ballMeas N) = ∫ y, f y ∂Spectral079.coreMeasure N 1 := by
  unfold ballMeas
  rw [MeasureTheory.integral_subtype_comap measurableSet_closedBall f, core_closed hN]

theorem ae_ballMeas_of_ae_ball (hN : 1 ≤ N) {P : Space N → Prop}
    (h : ∀ᵐ x ∂Spectral079.coreMeasure N 1, P x) :
    ∀ᵐ t : UnitBall N ∂ballMeas N, P t.val :=
  (measurePreserving_ballMeas hN).quasiMeasurePreserving.ae h

theorem opfun_eq_V {a : Parameters} (ha : a.IsAdmissible) (f : E) (z : ContBall a.N)
    (hz : ∀ x : UnitBall a.N, z x = f (coord x.val)) (x : UnitBall a.N) :
    opfun a z x = V a f x.val := by
  unfold opfun V
  have hfn : (fun t : UnitBall a.N => rieszKernel a.N a.alpha (x.val - t.val) * z t) =
      (fun t : UnitBall a.N => rieszKernel a.N a.alpha (x.val - t.val) * f (coord t.val)) := by
    funext t
    rw [hz t]
  rw [hfn, integral_ballMeas ha.1 (fun y => rieszKernel a.N a.alpha (x.val - y) * f (coord y))]

theorem opfun_eq_T {a : Parameters} (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} (hT : Samples a e T) (f : E) (z : ContBall a.N)
    (hz : ∀ x : UnitBall a.N, z x = f (coord x.val)) (x : UnitBall a.N) :
    opfun a z x = T f (coord x.val) := by
  rw [opfun_eq_V ha f z hz x, hT f (coord x.val)]
  apply V_round ha f
  rw [ray_norm he]
  have hx : ‖x.val‖ ≤ 1 := by simpa [dist_zero_right] using mem_closedBall.mp x.property
  exact (min_eq_left hx).symm

def radSubmodule (N : ℕ) : Submodule ℝ (ContBall N) :=
  { carrier := {z | isRadial z}, add_mem' := fun {f g} hf hg a d h => by
      simp only [ContinuousMap.add_apply, hf a d h, hg a d h]
    zero_mem' := fun _ _ _ => rfl
    smul_mem' := fun c {f} hf a d h => by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, hf a d h] }

theorem mem_radSubmodule_iff {N : ℕ} (z : ContBall N) :
    z ∈ radSubmodule N ↔ isRadial z := Iff.rfl

def liftRad {N : ℕ} (f : E) : radSubmodule N :=
  ⟨⟨fun x : UnitBall N => f (coord x.val), f.continuous.comp (coord_cont.comp continuous_subtype_val)⟩,
    fun a d h => by
      change f (coord a.val) = f (coord d.val)
      congr 1
      apply Subtype.ext
      change min ‖a.val‖ 1 = min ‖d.val‖ 1
      rw [h]⟩

def restrictRad {N : ℕ} {e : Space N} (he : ‖e‖ = 1) (z : radSubmodule N) : E :=
  ⟨fun r : Segment => z.val ⟨ray e r, ray_closed he r⟩,
    z.val.continuous.comp ((ray_cont e).subtype_mk (ray_closed he))⟩

theorem liftRad_apply {N : ℕ} (f : E) (x : UnitBall N) :
    (liftRad f).val x = f (coord x.val) := rfl

theorem restrictRad_apply {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    (z : radSubmodule N) (r : Segment) :
    restrictRad he z r = z.val ⟨ray e r, ray_closed he r⟩ := rfl

theorem lift_restrictRad {N : ℕ} {e : Space N} (he : ‖e‖ = 1) (z : radSubmodule N) :
    liftRad (restrictRad he z) = z := by
  apply Subtype.ext
  ext x
  change z.val ⟨ray e (coord x.val), ray_closed he (coord x.val)⟩ = z.val x
  apply z.property
  rw [ray_norm he]
  have hx : ‖x.val‖ ≤ 1 := by simpa [dist_zero_right] using mem_closedBall.mp x.property
  exact min_eq_left hx

theorem restrict_liftRad {N : ℕ} {e : Space N} (he : ‖e‖ = 1) (f : E) :
    restrictRad he (liftRad f) = f := by
  ext r
  change f (coord (ray e r)) = f r
  rw [coord_ray he]

theorem norm_liftRad {N : ℕ} {e : Space N} (he : ‖e‖ = 1) (f : E) :
    ‖liftRad (N := N) f‖ = ‖f‖ := by
  apply le_antisymm
  · change ‖(liftRad (N := N) f).val‖ ≤ ‖f‖
    exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm (coord x.val)
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun r => by
      have h := (liftRad (N := N) f).val.norm_coe_le_norm ⟨ray e r, ray_closed he r⟩
      change ‖f r‖ ≤ ‖(liftRad (N := N) f).val‖
      simpa only [liftRad_apply, coord_ray he] using h

def radEquiv {N : ℕ} {e : Space N} (he : ‖e‖ = 1) : E ≃L[ℝ] radSubmodule N :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := liftRad
      invFun := restrictRad he
      left_inv := restrict_liftRad he
      right_inv := lift_restrictRad he
      map_add' := fun f g => by apply Subtype.ext; ext x; rfl
      map_smul' := fun c f => by apply Subtype.ext; ext x; rfl
      norm_map' := norm_liftRad he }

theorem radEquiv_apply {N : ℕ} {e : Space N} (he : ‖e‖ = 1) (f : E) (x : UnitBall N) :
    (radEquiv he f).val x = f (coord x.val) := rfl

theorem radEquiv_symm_apply {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    (z : radSubmodule N) (r : Segment) :
    (radEquiv he).symm z r = z.val ⟨ray e r, ray_closed he r⟩ := rfl

end MeasureAndRadial

end Tf079Part02
