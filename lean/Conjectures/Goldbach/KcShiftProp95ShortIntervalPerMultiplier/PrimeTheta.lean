import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

/- The elementary closed-endpoint comparison follows the verified Corollary 7.3 proof. -/
namespace KcShift95.PNT
open Finset Filter
noncomputable section
noncomputable def theta (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)

noncomputable def intervalTheta (Y l r : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
    if q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r then Real.log (q : ℝ) else 0

private theorem interval_theta_bounds {Y l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Y) :
    0 ≤ intervalTheta Y l r - (theta r - theta l) ∧
      intervalTheta Y l r - (theta r - theta l) ≤ Real.log (max Y 1) := by
  classical
  let T (y : ℝ) := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  let J := (Finset.range (⌊Y⌋₊ + 1)).filter
    (fun q : ℕ => q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r)
  let E := J.filter (fun q : ℕ => (q : ℝ) = l)
  have hsub : T l ⊆ T r := by
    intro q hq
    obtain ⟨hrange, hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hrange).1,
      (mem_Icc.mp hrange).2.trans (Nat.floor_mono hlr)⟩, hp⟩
  have hd : Disjoint (T r \ T l) E := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq he
    obtain ⟨hqJ, hql⟩ := mem_filter.mp he
    have hp := (mem_filter.mp hqJ).2.1
    apply (mem_sdiff.mp hq).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hql.le⟩, hp⟩
  have hu : (T r \ T l) ∪ E = J := by
    ext q
    constructor
    · intro hq
      rcases mem_union.mp hq with hq | he
      · obtain ⟨ht, hnt⟩ := mem_sdiff.mp hq
        obtain ⟨hrr, hp⟩ := mem_filter.mp ht
        have hqr : (q : ℝ) ≤ r := (Nat.le_floor_iff (hl.trans hlr)).mp
          (mem_Icc.mp hrr).2
        have hql : l < (q : ℝ) := by
          by_contra! hh
          exact hnt (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hh⟩, hp⟩)
        exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (Nat.le_floor (hqr.trans hr)),
          hp, hql.le, hqr⟩
      · exact (mem_filter.mp he).1
    · intro hq
      obtain ⟨_, hp, hql, hqr⟩ := mem_filter.mp hq
      rcases lt_or_eq_of_le hql with hlt | he
      · apply mem_union_left
        apply Finset.mem_sdiff.mpr
        refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hqr⟩, hp⟩, ?_⟩
        intro hb
        exact (not_le_of_gt hlt) ((Nat.le_floor_iff hl).mp (mem_Icc.mp (mem_filter.mp hb).1).2)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, he.symm⟩)
  have hdecomp : intervalTheta Y l r - (theta r - theta l) =
      ∑ q ∈ E, Real.log (q : ℝ) := by
    unfold intervalTheta theta
    rw [← sum_filter]
    change (∑ q ∈ J, Real.log (q : ℝ)) -
      ((∑ q ∈ T r, Real.log (q : ℝ)) - ∑ q ∈ T l, Real.log (q : ℝ)) = _
    rw [← hu, sum_union hd]
    linarith [Finset.sum_sdiff (f := fun q : ℕ => Real.log (q : ℝ)) hsub]
  rw [hdecomp]
  have hlog (q : ℕ) (hq : q ∈ E) : 0 ≤ Real.log (q : ℝ) ∧
      Real.log (q : ℝ) ≤ Real.log (max Y 1) := by
    obtain ⟨_, hprime, _, hqr⟩ := mem_filter.mp (mem_filter.mp hq).1
    have h2 : (1 : ℝ) < q := by exact_mod_cast hprime.one_lt
    exact ⟨Real.log_nonneg h2.le, Real.log_le_log (by linarith)
      ((hqr.trans hr).trans (le_max_left _ _))⟩
  have hcard : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro q hq p hp
    have hq' := (mem_filter.mp hq).2
    have hp' := (mem_filter.mp hp).2
    exact_mod_cast hq'.trans hp'.symm
  refine ⟨Finset.sum_nonneg (fun q hq => (hlog q hq).1), ?_⟩
  calc
    _ ≤ ∑ _q ∈ E, Real.log (max Y 1) := sum_le_sum fun q hq => (hlog q hq).2
    _ = (E.card : ℝ) * Real.log (max Y 1) := by simp
    _ ≤ _ := by
      have hℝ : (E.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa using mul_le_mul_of_nonneg_right hℝ (Real.log_nonneg (le_max_right _ _))


theorem interval_theta_error {Y l r E : ℝ} (hY : 1 ≤ Y)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Y)
    (hel : |theta l - l| ≤ E) (her : |theta r - r| ≤ E) :
    |intervalTheta Y l r - (r-l)| ≤ Real.log Y + 2*E := by
  obtain ⟨hz, hb⟩ := interval_theta_bounds hl hlr hr
  rw [max_eq_left hY] at hb
  calc
    _ = |(intervalTheta Y l r - (theta r - theta l)) +
        ((theta r - r) - (theta l - l))| := by congr 1; ring
    _ ≤ |intervalTheta Y l r - (theta r - theta l)| +
        |(theta r - r) - (theta l - l)| := abs_add_le _ _
    _ ≤ Real.log Y + 2 * E := by
      rw [abs_of_nonneg hz]
      have hsplit : |(theta r - r) - (theta l - l)| ≤ |theta r - r| + |theta l - l| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (theta r - r) (-(theta l - l))
      linarith

private theorem log_sq_eventually (r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x)^2 ≤ d*x^r := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 hr).bound hd,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
  simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] using hx

private theorem eventually_theta_power
    (hEstimate : ∀ y : ℝ, (73.2 : ℝ) ≤ y → |theta y-y| ≤
      Real.sqrt y * (Real.log y)^2 / (8 * Real.pi) + Real.log 4 * Real.sqrt y +
      2*y^(1/3 : ℝ)*Real.log y) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ y : ℝ, T ≤ y → |theta y-y| ≤ y^(2/3 : ℝ) := by
  have hlog := log_sq_eventually (1/6) (1/10) (by norm_num) (by norm_num)
  have ht : ∀ᶠ y : ℝ in Filter.atTop, (73.2 : ℝ) ≤ y ∧ |theta y-y| ≤ y^(2/3 : ℝ) := by
    filter_upwards [hlog, Filter.eventually_ge_atTop (73.2 : ℝ),
      Filter.eventually_ge_atTop (Real.exp 1)] with y hpow h73 hexp
    have h1 : 1 ≤ y := by linarith
    have hy : 0 < y := by linarith
    have hL : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy).mpr hexp
    have hL2 : 1 ≤ (Real.log y)^2 := by nlinarith
    have hLy : Real.log y ≤ (Real.log y)^2 := by nlinarith
    have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
      norm_num at h
      exact h
    have h13 : y^(1/3 : ℝ) ≤ Real.sqrt y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hpi : (1 : ℝ) ≤ 8*Real.pi := by linarith [Real.pi_gt_three]
    let J := Real.sqrt y * (Real.log y)^2
    have hb₁ : J / (8*Real.pi) ≤ J := div_le_self (by dsimp [J]; positivity) hpi
    have hb₂ : Real.log 4 * Real.sqrt y ≤ 3*J := by
      have hb := mul_le_mul hlog4 (show Real.sqrt y ≤ J by
        dsimp [J]
        exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hL2)
        (Real.sqrt_nonneg _) (by norm_num)
      exact hb
    have hb₃ : 2*y^(1/3 : ℝ)*Real.log y ≤ 2*J := by
      dsimp [J]
      calc
        _ = 2*(y^(1/3 : ℝ)*Real.log y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul h13 hLy (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
    refine ⟨h73, (hEstimate y h73).trans ?_⟩
    have hle : 6*J ≤ y^(2/3 : ℝ) := by
      calc
        _ ≤ 10*J := mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [J]; positivity)
        _ ≤ Real.sqrt y * y^(1/6 : ℝ) := by
          dsimp [J]
          calc
            _ = Real.sqrt y * (10*(Real.log y)^2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy, show (1/2:ℝ)+1/6=2/3 by norm_num]
    dsimp [J] at hb₁ hb₂ hb₃ hle
    linarith
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ht
  exact ⟨max 1 T, le_max_left _ _, fun y hy => (hT y ((le_max_right _ _).trans hy)).2⟩

private theorem theta_input (y : ℝ) (hy : (73.2 : ℝ) ≤ y) : |theta y-y| ≤
    Real.sqrt y * (Real.log y)^2 / (8*Real.pi) + Real.log 4 * Real.sqrt y +
      2*y^(1/3 : ℝ)*Real.log y := by
  have hz (z : ℂ) (hz : 1/2 < z.re) (hz₁ : z ≠ 1) : riemannZeta z ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) z hz (Or.inr hz₁))
  let ψ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
  have hψ : |ψ-y| ≤ Real.sqrt y * (Real.log y)^2 / (8*Real.pi) :=
    Conjectures.Goldbach.RhSchoenfeldPsi hz y hy
  have hpow := Conjectures.Goldbach.ExplicitPsiSubTheta y (by linarith)
  change 0 ≤ ψ-theta y ∧ ψ-theta y ≤ Real.log 4 * Real.sqrt y + 2*y^(1/3 : ℝ)*Real.log y at hpow
  have hgap : |theta y-ψ| ≤ Real.log 4 * Real.sqrt y + 2*y^(1/3 : ℝ)*Real.log y := by
    rw [abs_of_nonpos (show theta y-ψ ≤ 0 by linarith [hpow.1])]
    linarith only [hpow.2]
  exact (abs_sub_le (theta y) ψ y).trans (by linarith only [hgap, hψ])



theorem theta_power : ∃ T : ℝ, 1 ≤ T ∧ ∀ y : ℝ, T ≤ y → |theta y-y| ≤ y^(2/3 : ℝ) :=
  eventually_theta_power theta_input

theorem prime_window_power {Y l r H T : ℝ} (hH : 1 ≤ H) (hY : 1 ≤ Y) (hYH : Y ≤ 2*H)
    (hT : 1 ≤ T) (ht : ∀ y : ℝ, T ≤ y → |theta y-y| ≤ y^(2/3 : ℝ))
    (hl : T ≤ l) (hlr : l ≤ r) (hr : r ≤ Y) :
    |intervalTheta Y l r - (r-l)| ≤ Real.log (2*H)+2*(2*H)^((2:ℝ)/3) := by
  have hp : 0 ≤ l := by linarith
  have hq : 0 ≤ r := hp.trans hlr
  have e₁ := (ht l hl).trans (Real.rpow_le_rpow hp (hlr.trans (hr.trans hYH)) (by norm_num : (0:ℝ) ≤ 2/3))
  have e₂ := (ht r (hl.trans hlr)).trans (Real.rpow_le_rpow hq (hr.trans hYH) (by norm_num : (0:ℝ) ≤ 2/3))
  exact (interval_theta_error hY hp hlr hr e₁ e₂).trans
    (add_le_add_left (Real.log_le_log (by linarith) hYH) _)

end
end KcShift95.PNT
