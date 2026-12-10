import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ErrorTermIntA1

/-!
`error_integral` (family ERROR TERM, paper (3.23)) from the statement of `Lam_error_box`.

Inside the box `|x|, |y| ≤ 5 log 2q` the kernel bound times the box bound is at most
`Cw C₁ q^(1-ω+ε/2) (1 + 10 log 2q)^(D+2)` (the two exponentials multiply to at most one), and the
box has area `(10 log 2q)^2`. Outside the box the crude bound `K q^3 (1+|x|)(1+|y|)` meets the
kernel decay `exp(-(|x|+|y|)) ≤ (2q)^(-4) exp(-(|x|+|y|)/5)`.
-/

namespace GouB2

open MeasureTheory

/-- Powers of `log 2q` are absorbed by any positive power of `q`. -/
lemma eti_log_pow (k δ : ℝ) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → (1 + 10 * Real.log (2 * q)) ^ k ≤ C * q ^ δ := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = δ / k := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  refine ⟨((1 + 10 / a) * (2 : ℝ) ^ a) ^ k, by positivity, ?_⟩
  intro q hq
  have hq0 : 0 < q := by linarith
  have h2q : 1 ≤ 2 * q := by linarith
  have h2q0 : 0 ≤ 2 * q := by linarith
  have hlog0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg h2q
  have hlog : Real.log (2 * q) ≤ (2 * q) ^ a / a := Real.log_le_rpow_div h2q0 ha0
  have hpow1 : 1 ≤ (2 * q) ^ a := Real.one_le_rpow h2q ha0.le
  have hmul : (2 * q) ^ a = (2 : ℝ) ^ a * q ^ a := Real.mul_rpow (by norm_num) hq0.le
  have hbase : 1 + 10 * Real.log (2 * q) ≤ (1 + 10 / a) * (2 : ℝ) ^ a * q ^ a := by
    calc 1 + 10 * Real.log (2 * q) ≤ (2 * q) ^ a + 10 * ((2 * q) ^ a / a) := by linarith
      _ = (1 + 10 / a) * (2 * q) ^ a := by ring
      _ = (1 + 10 / a) * (2 : ℝ) ^ a * q ^ a := by rw [hmul]; ring
  have hqa : (q ^ a) ^ k = q ^ δ := by
    rw [← Real.rpow_mul hq0.le, ha, div_mul_cancel₀ _ hk.ne']
  calc (1 + 10 * Real.log (2 * q)) ^ k ≤ ((1 + 10 / a) * (2 : ℝ) ^ a * q ^ a) ^ k :=
        Real.rpow_le_rpow (by linarith) hbase hk.le
    _ = ((1 + 10 / a) * (2 : ℝ) ^ a) ^ k * (q ^ a) ^ k :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = ((1 + 10 / a) * (2 : ℝ) ^ a) ^ k * q ^ δ := by rw [hqa]

/-- Inside the box the two exponentials multiply to at most one. -/
lemma eti_exp_inside (x y : ℝ) :
    Real.exp (-(Real.pi / 2) * (|x| + |y|) + |x + y| / 3) *
      Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) ≤ 1 := by
  rw [← Real.exp_add, Real.exp_le_one_iff]
  have h := abs_nonneg (x + y)
  have hpi := Real.pi_gt_three
  nlinarith [mul_nonneg h (sub_nonneg.mpr hpi.le)]

/-- Outside the box the kernel exponential gains `exp(-4 L)` and keeps `exp(-(|x|+|y|)/5)`. -/
lemma eti_exp_outside (L x y : ℝ) (hS : 5 * L ≤ |x| + |y|) :
    Real.exp (-(Real.pi / 2) * (|x| + |y|) + |x + y| / 3) ≤
      Real.exp (-(4 * L)) * (Real.exp (-(1 / 5 * |x|)) * Real.exp (-(1 / 5 * |y|))) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h := abs_add_le x y
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hpi := Real.pi_gt_three
  nlinarith [mul_nonneg (add_nonneg hx hy) (sub_nonneg.mpr hpi.le)]

lemma eti_rpow_le_self (η t : ℝ) (hη' : η ≤ 1) (ht : 0 ≤ t) : (1 + t) ^ η ≤ 1 + t := by
  have h := Real.rpow_le_rpow_of_exponent_le (x := 1 + t) (by linarith) hη'
  rwa [Real.rpow_one] at h

lemma eti_q_exp (q : ℝ) (hq : 1 ≤ q) : q ^ 3 * Real.exp (-(4 * Real.log (2 * q))) ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have h2q : 0 < 2 * q := by linarith
  have he : Real.exp (Real.log (2 * q)) = 2 * q := Real.exp_log h2q
  have h4 : Real.exp (4 * Real.log (2 * q)) = (2 * q) ^ 4 := by
    rw [show 4 * Real.log (2 * q) = Real.log (2 * q) + Real.log (2 * q) + Real.log (2 * q) +
      Real.log (2 * q) by ring, Real.exp_add, Real.exp_add, Real.exp_add, he]
    ring
  rw [Real.exp_neg, h4]
  have hpos : (0 : ℝ) < (2 * q) ^ 4 := by positivity
  rw [← div_eq_mul_inv, div_le_one hpos]
  have h3 : 0 < q ^ 3 := by positivity
  have e : (2 * q) ^ 4 = 16 * q * q ^ 3 := by ring
  rw [e]
  nlinarith

/-- `error_integral` from the statement of `Lam_error_box`. -/
theorem eti_error_integral_of_box
    (hbox : ∀ (ω : ℝ), 0 < ω → ω ≤ 1 / 2 → RC ω → GRH →
      ∀ ε : ℝ, 0 < ε → ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
        ∃ C : ℝ, 0 < C ∧ ∃ D : ℝ, 0 ≤ D ∧
          ∀ (q : ℕ) [NeZero q], 1 < q → ∀ x y : ℝ,
            |x| ≤ 5 * Real.log (2 * (q : ℝ)) → |y| ≤ 5 * Real.log (2 * (q : ℝ)) →
            ‖Lam q (sg η x) (sg η y) - Mmain η q (sg η x) (sg η y)‖ ≤
              C * (q : ℝ) ^ (1 - ω + ε) * (1 + |x| + |y|) ^ D *
                Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)))
    (ω : ℝ) (hω : 0 < ω) (hω' : ω ≤ 1 / 2) (hRC : RC ω) (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
        MeasureTheory.Integrable (fun p : ℝ × ℝ => ‖Wker (sg η p.1) (sg η p.2)‖ *
          ‖Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)‖) ∧
        ∫ p : ℝ × ℝ, ‖Wker (sg η p.1) (sg η p.2)‖ *
          ‖Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) := by
  intro ε hε
  obtain ⟨η₁, hη₁, hη₁', hB⟩ := hbox ω hω hω' hRC hGRH (ε / 2) (by positivity)
  refine ⟨η₁, hη₁, hη₁', ?_⟩
  intro η hη hηlt
  have hη16 : η < 1 / 16 := lt_of_lt_of_le hηlt hη₁'
  obtain ⟨C₁, hC₁, D, hD, hbx⟩ := hB η hη hηlt
  obtain ⟨Cw, hCw, hW⟩ := Wker_bound η hη (by linarith)
  obtain ⟨K, hK, hcr⟩ := eti_crude_bound hGRH η hη hη16
  obtain ⟨Cl, hCl, hlog⟩ := eti_log_pow (D + 4) (ε / 2) (by linarith) (by positivity)
  -- the weight of the tail
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => (1 + |x|) ^ 2 * Real.exp (-(1 / 5 * |x|)) :=
    ⟨_, rfl⟩
  have hga : ∀ x, g x = (1 + |x|) ^ 2 * Real.exp (-(1 / 5 * |x|)) := by intro x; rw [hg]
  have hgint : Integrable g := by rw [hg]; exact mel_g_integrable 2 (1 / 5) (by norm_num)
  have hg0 : ∀ x, 0 ≤ g x := by intro x; rw [hga]; positivity
  obtain ⟨Ig, hIg⟩ : ∃ Ig : ℝ, Ig = ∫ x, g x := ⟨_, rfl⟩
  have hIg0 : 0 ≤ Ig := by rw [hIg]; exact integral_nonneg hg0
  have hKI0 : 0 ≤ Cw * K * (Ig * Ig) := by positivity
  refine ⟨Cw * C₁ * Cl + Cw * K * (Ig * Ig) + 1, by positivity, ?_⟩
  intro q _ hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (2 * (q : ℝ)) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; exact Real.log_nonneg (by linarith)
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (1 - ω + ε / 2) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQdef]; positivity
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 1 + 10 * L := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hTdef]; linarith
  have hT0 : 0 < T := by linarith
  have hTD0 : 0 < T ^ D := Real.rpow_pos_of_pos hT0 D
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Cw * C₁ * Q * (T ^ 2 * T ^ D) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  -- the indicator of the box in one variable
  obtain ⟨ind, hind⟩ : ∃ ind : ℝ → ℝ,
      ind = Set.indicator (Set.Icc (-(5 * L)) (5 * L)) (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hind0 : ∀ x, 0 ≤ ind x := by
    intro x
    rw [hind]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hind1 : ∀ x, |x| ≤ 5 * L → ind x = 1 := by
    intro x hx
    rw [hind]
    exact Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp hx)) _
  have hindint : Integrable ind := by
    rw [hind]
    exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hindI : ∫ x, ind x = 10 * L := by
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  -- the integrand and its majorant
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun p => ‖Wker (sg η p.1) (sg η p.2)‖ *
      ‖Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)‖ := ⟨_, rfl⟩
  have hFa : ∀ p, F p = ‖Wker (sg η p.1) (sg η p.2)‖ *
      ‖Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)‖ := by intro p; rw [hF]
  have hFc : Continuous F := by
    rw [hF]
    exact (eti_Wker_continuous η hη).norm.mul
      ((eti_Lam_continuous hGRH η hη (by linarith) q).sub
        (eti_Mmain_continuous η hη hη16 q)).norm
  have hF0 : ∀ p, 0 ≤ F p := by intro p; rw [hFa]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ,
      G = fun p => A * (ind p.1 * ind p.2) + Cw * K * (g p.1 * g p.2) := ⟨_, rfl⟩
  have hGa : ∀ p, G p = A * (ind p.1 * ind p.2) + Cw * K * (g p.1 * g p.2) := by
    intro p; rw [hG]
  have hI1 : Integrable (fun p : ℝ × ℝ => A * (ind p.1 * ind p.2)) :=
    (hindint.mul_prod hindint).const_mul A
  have hI2 : Integrable (fun p : ℝ × ℝ => Cw * K * (g p.1 * g p.2)) :=
    (hgint.mul_prod hgint).const_mul (Cw * K)
  have hGint : Integrable G := by
    rw [hG]
    exact hI1.add hI2
  have hGI : ∫ p, G p = A * (10 * L * (10 * L)) + Cw * K * (Ig * Ig) := by
    have e1 : ∫ p : ℝ × ℝ, ind p.1 * ind p.2 = (∫ x, ind x) * ∫ y, ind y :=
      integral_prod_mul ind ind
    have e2 : ∫ p : ℝ × ℝ, g p.1 * g p.2 = (∫ x, g x) * ∫ y, g y := integral_prod_mul g g
    rw [hG, integral_add hI1 hI2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, e1, e2, hindI, ← hIg]
  have hpt : ∀ p : ℝ × ℝ, F p ≤ G p := by
    intro p
    obtain ⟨x, y⟩ := p
    rw [hFa, hGa]
    show ‖Wker (sg η x) (sg η y)‖ * ‖Lam q (sg η x) (sg η y) - Mmain η q (sg η x) (sg η y)‖ ≤
      A * (ind x * ind y) + Cw * K * (g x * g y)
    have hax := abs_nonneg x
    have hay := abs_nonneg y
    have hw := hW x y
    have hpx : (1 + |x|) ^ η ≤ 1 + |x| := eti_rpow_le_self η |x| (by linarith) hax
    have hpy : (1 + |y|) ^ η ≤ 1 + |y| := eti_rpow_le_self η |y| (by linarith) hay
    have hpy0 : 0 ≤ (1 + |y|) ^ η := by positivity
    obtain ⟨E, hEdef⟩ : ∃ E : ℝ,
        E = Real.exp (-(Real.pi / 2) * (|x| + |y|) + |x + y| / 3) := ⟨_, rfl⟩
    have hE0 : 0 < E := by rw [hEdef]; exact Real.exp_pos _
    rw [← hEdef] at hw
    have hw2 : ‖Wker (sg η x) (sg η y)‖ ≤ Cw * ((1 + |x|) * (1 + |y|)) * E := by
      refine hw.trans ?_
      have h1 : (1 + |x|) ^ η * (1 + |y|) ^ η ≤ (1 + |x|) * (1 + |y|) :=
        mul_le_mul hpx hpy hpy0 (by linarith)
      calc Cw * (1 + |x|) ^ η * (1 + |y|) ^ η * E
          = Cw * ((1 + |x|) ^ η * (1 + |y|) ^ η) * E := by ring
        _ ≤ Cw * ((1 + |x|) * (1 + |y|)) * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCw.le) hE0.le
    have hgg0 : 0 ≤ Cw * K * (g x * g y) :=
      mul_nonneg (mul_nonneg hCw.le hK.le) (mul_nonneg (hg0 x) (hg0 y))
    have hii0 : 0 ≤ A * (ind x * ind y) := mul_nonneg hA0 (mul_nonneg (hind0 x) (hind0 y))
    by_cases hin : |x| ≤ 5 * L ∧ |y| ≤ 5 * L
    · -- inside the box: the statement of `Lam_error_box`
      have hb := hbx q hq x y (by rw [← hLdef]; exact hin.1) (by rw [← hLdef]; exact hin.2)
      rw [← hQdef] at hb
      rw [hind1 x hin.1, hind1 y hin.2]
      obtain ⟨E', hE'def⟩ : ∃ E' : ℝ,
          E' = Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) := ⟨_, rfl⟩
      have hE'0 : 0 < E' := by rw [hE'def]; exact Real.exp_pos _
      rw [← hE'def] at hb
      have hEE : E * E' ≤ 1 := by rw [hEdef, hE'def]; exact eti_exp_inside x y
      have hxT : 1 + |x| ≤ T := by rw [hTdef]; linarith [hin.1]
      have hyT : 1 + |y| ≤ T := by rw [hTdef]; linarith [hin.2]
      have hxyT : 1 + |x| + |y| ≤ T := by rw [hTdef]; linarith [hin.1, hin.2]
      have hD1 : (1 + |x| + |y|) ^ D ≤ T ^ D := Real.rpow_le_rpow (by linarith) hxyT hD
      have hD0 : 0 ≤ (1 + |x| + |y|) ^ D := by positivity
      have h2 : (1 + |x|) * (1 + |y|) ≤ T ^ 2 := by
        rw [pow_two]
        exact mul_le_mul hxT hyT (by linarith) (by linarith)
      have h3 : (1 + |x|) * (1 + |y|) * (1 + |x| + |y|) ^ D ≤ T ^ 2 * T ^ D :=
        mul_le_mul h2 hD1 hD0 (by positivity)
      have hc0 : 0 ≤ Cw * C₁ * Q := by positivity
      calc ‖Wker (sg η x) (sg η y)‖ *
            ‖Lam q (sg η x) (sg η y) - Mmain η q (sg η x) (sg η y)‖
          ≤ (Cw * ((1 + |x|) * (1 + |y|)) * E) * (C₁ * Q * (1 + |x| + |y|) ^ D * E') :=
            mul_le_mul hw2 hb (norm_nonneg _) (by positivity)
        _ = Cw * C₁ * Q * ((1 + |x|) * (1 + |y|) * (1 + |x| + |y|) ^ D) * (E * E') := by ring
        _ ≤ Cw * C₁ * Q * (T ^ 2 * T ^ D) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 hc0) hEE (by positivity) (by positivity)
        _ = A := by rw [hAdef]; ring
        _ ≤ A * (1 * 1) + Cw * K * (g x * g y) := by linarith
    · -- outside the box: crude bound against the decay of the kernel
      have hS : 5 * L ≤ |x| + |y| := by
        by_contra hcon
        have hlt : |x| + |y| < 5 * L := not_le.mp hcon
        exact hin ⟨by linarith, by linarith⟩
      have hc := hcr q hq x y
      obtain ⟨ex, hex⟩ : ∃ ex : ℝ, ex = Real.exp (-(1 / 5 * |x|)) := ⟨_, rfl⟩
      obtain ⟨ey, hey⟩ : ∃ ey : ℝ, ey = Real.exp (-(1 / 5 * |y|)) := ⟨_, rfl⟩
      obtain ⟨e4, he4⟩ : ∃ e4 : ℝ, e4 = Real.exp (-(4 * L)) := ⟨_, rfl⟩
      have hex0 : 0 < ex := by rw [hex]; exact Real.exp_pos _
      have hey0 : 0 < ey := by rw [hey]; exact Real.exp_pos _
      have he40 : 0 < e4 := by rw [he4]; exact Real.exp_pos _
      have hEo : E ≤ e4 * (ex * ey) := by
        rw [hEdef, he4, hex, hey]
        exact eti_exp_outside L x y hS
      have hqe : (q : ℝ) ^ 3 * e4 ≤ 1 := by
        rw [he4, hLdef]
        exact eti_q_exp q hq1
      have hw3 : ‖Wker (sg η x) (sg η y)‖ ≤ Cw * ((1 + |x|) * (1 + |y|)) * (e4 * (ex * ey)) :=
        hw2.trans (mul_le_mul_of_nonneg_left hEo (by positivity))
      calc ‖Wker (sg η x) (sg η y)‖ *
            ‖Lam q (sg η x) (sg η y) - Mmain η q (sg η x) (sg η y)‖
          ≤ (Cw * ((1 + |x|) * (1 + |y|)) * (e4 * (ex * ey))) *
              (K * (q : ℝ) ^ 3 * ((1 + |x|) * (1 + |y|))) :=
            mul_le_mul hw3 hc (norm_nonneg _) (by positivity)
        _ = Cw * K * ((q : ℝ) ^ 3 * e4) * (((1 + |x|) ^ 2 * ex) * ((1 + |y|) ^ 2 * ey)) := by
            ring
        _ ≤ Cw * K * 1 * (((1 + |x|) ^ 2 * ex) * ((1 + |y|) ^ 2 * ey)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqe (by positivity))
              (by positivity)
        _ = Cw * K * (g x * g y) := by rw [hga x, hga y, hex, hey]; ring
        _ ≤ A * (ind x * ind y) + Cw * K * (g x * g y) := by linarith
  have hFint : Integrable F := hGint.mono' hFc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (hF0 p)]
      exact hpt p)
  have hIle : ∫ p, F p ≤ ∫ p, G p := integral_mono hFint hGint hpt
  -- the size of the majorant
  have hX : (1 : ℝ) ≤ (q : ℝ) ^ (1 - ω + ε) := Real.one_le_rpow hq1 (by linarith)
  have h1 : A * (10 * L * (10 * L)) ≤ Cw * C₁ * Cl * (q : ℝ) ^ (1 - ω + ε) := by
    have hTL : 10 * L ≤ T := by rw [hTdef]; linarith
    have hLL : 10 * L * (10 * L) ≤ T ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hTL hTL (by positivity) (by linarith)
    have h4 : T ^ (4 : ℝ) = T ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast T 4
    have hpow : T ^ 2 * T ^ D * T ^ 2 = T ^ (D + 4) := by
      rw [Real.rpow_add hT0, h4]
      ring
    have hl := hlog (q : ℝ) hq1
    rw [← hLdef, ← hTdef] at hl
    have hQq : Q * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ (1 - ω + ε) := by
      rw [hQdef, ← Real.rpow_add hq0]
      congr 1
      ring
    calc A * (10 * L * (10 * L)) ≤ A * T ^ 2 := mul_le_mul_of_nonneg_left hLL hA0
      _ = Cw * C₁ * Q * T ^ (D + 4) := by rw [hAdef, ← hpow]; ring
      _ ≤ Cw * C₁ * Q * (Cl * (q : ℝ) ^ (ε / 2)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = Cw * C₁ * Cl * (Q * (q : ℝ) ^ (ε / 2)) := by ring
      _ = Cw * C₁ * Cl * (q : ℝ) ^ (1 - ω + ε) := by rw [hQq]
  have h2 : Cw * K * (Ig * Ig) + 1 ≤ (Cw * K * (Ig * Ig) + 1) * (q : ℝ) ^ (1 - ω + ε) :=
    le_mul_of_one_le_right (by linarith) hX
  have hfin : A * (10 * L * (10 * L)) + Cw * K * (Ig * Ig) ≤
      (Cw * C₁ * Cl + Cw * K * (Ig * Ig) + 1) * (q : ℝ) ^ (1 - ω + ε) := by
    have e : (Cw * C₁ * Cl + Cw * K * (Ig * Ig) + 1) * (q : ℝ) ^ (1 - ω + ε) =
        Cw * C₁ * Cl * (q : ℝ) ^ (1 - ω + ε) +
          (Cw * K * (Ig * Ig) + 1) * (q : ℝ) ^ (1 - ω + ε) := by ring
    rw [e]
    linarith
  have hres : ∫ p, F p ≤ (Cw * C₁ * Cl + Cw * K * (Ig * Ig) + 1) * (q : ℝ) ^ (1 - ω + ε) :=
    (hIle.trans hGI.le).trans hfin
  rw [hF] at hFint hres
  exact ⟨hFint, hres⟩

end GouB2
