import Conjectures.Erdos.EpsMrtL2ShortVariance.DyadicFar
import Conjectures.Erdos.EpsMrtL2ShortVariance.LowerBands
import Conjectures.Erdos.EpsMrtL2ShortVariance.Windows

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

theorem restricted_square_add {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ u in E, ‖F u + G u‖ ^ 2) ≤
      2 * (∫ u in E, ‖F u‖ ^ 2) + 2 * (∫ u in E, ‖G u‖ ^ 2) := by
  have hiF := mrt_continuous_square_integrable hF hT hE
  have hiG := mrt_continuous_square_integrable hG hT hE
  calc
    _ ≤ ∫ u in E, 2 * ‖F u‖ ^ 2 + 2 * ‖G u‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((hiF.const_mul 2).add (hiG.const_mul 2))
      intro u _
      change ‖F u + G u‖ ^ 2 ≤ 2 * ‖F u‖ ^ 2 + 2 * ‖G u‖ ^ 2
      have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F u) (G u)) 2
      nlinarith only [hb, sq_nonneg (‖F u‖ - ‖G u‖)]
    _ = _ := by rw [integral_add (hiF.const_mul 2) (hiG.const_mul 2), integral_const_mul, integral_const_mul]

private theorem polynomial_adjacent (f : ℕ → ℂ) {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C)
    (t : ℝ) :
    angularMellinPolynomial (Ioc A C) f t =
      angularMellinPolynomial (Ioc A B) f t + angularMellinPolynomial (Ioc B C) f t :=
  (sum_Ioc_consecutive _ hAB hBC).symm

private theorem dyadic_rate_budget {X N H h T P Q R : ℝ} (hx : 4 ≤ X)
    (hnlo : X / 2 ≤ N) (hn : 1 < N) (hH : 1 ≤ h) (hhH : h ≤ H)
    (hT : 0 ≤ T) (hQ : Q ≤ H) (hR : 0 < R)
    (hratio : (Real.log P / Real.log Q) ^ 2 ≤ (600000 : ℝ) ^ 2 *
      (lengthRate H + 1 / Real.log N ^ (1 / 50 : ℝ)))
    (hiH : 1 / h ≤ lengthRate H + 1 / Real.log N ^ (1 / 50 : ℝ))
    (hiP : 1 / P ≤ lengthRate H + 1 / Real.log N ^ (1 / 50 : ℝ))
    (hiR : 1 / R ≤ lengthRate H + 1 / Real.log N ^ (1 / 50 : ℝ)) :
    (Real.log P / Real.log Q) ^ 2 + 1 / Real.log N ^ (1 / 50 : ℝ) + 1 / h +
      T / N + 1 / P + (1 + T * Q / N) / R ≤
        (1440000000024 : ℝ) * (1 + T * H / X) * errorRate X H := by
  let rateN := lengthRate H + 1 / Real.log N ^ (1 / 50 : ℝ)
  let e := errorRate X H
  let k := T * H / X
  have hX₀ : 0 < X := by linarith
  have hH₀ : 0 < H := by linarith
  have hN₀ : 0 < N := by linarith
  have hln : 0 < Real.log N := Real.log_pos hn
  have hlx : 0 < Real.log X := Real.log_pos (by linarith)
  have he : 0 ≤ e := by unfold e errorRate; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have hRateN : 0 ≤ rateN := by unfold rateN lengthRate; positivity
  have hRate : rateN ≤ 2 * e := by
    have hlog : Real.log X ≤ 2 * Real.log N := by
      have ha := Real.log_le_log hX₀ (show X ≤ 2 * N by linarith)
      rw [Real.log_mul (by norm_num) hN₀.ne'] at ha
      have h2 : 2 ≤ N := by linarith
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2]
    have hh : 1 / Real.log N ^ (1 / 50 : ℝ) ≤ 2 / Real.log X ^ (1 / 50 : ℝ) := by
      have hh := Real.rpow_le_rpow hlx.le hlog (show (0 : ℝ) ≤ 1 / 50 by norm_num)
      rw [Real.mul_rpow (by norm_num) hln.le] at hh
      have hh' := hh.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 50 : ℝ) ≤ 1))
        (Real.rpow_nonneg hln.le _))
      exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hln _) (Real.rpow_pos_of_pos hlx _)).mpr
        (by simpa only [one_mul] using hh')
    change lengthRate H + _ ≤ 2 * e
    unfold e errorRate
    unfold lengthRate
    linarith only [hh, sq_nonneg (Real.log (Real.log H) / Real.log H),
      show 2 / Real.log X ^ (1 / 50 : ℝ) = 2 * (1 / Real.log X ^ (1 / 50 : ℝ)) by ring]
  have hi : 1 / Real.log N ^ (1 / 50 : ℝ) ≤ rateN :=
    le_add_of_nonneg_left (sq_nonneg _)
  have hiH' : 1 / H ≤ rateN := (one_div_le_one_div_of_le (by linarith : 0 < h) hhH).trans hiH
  have hdiv : T * H / N ≤ 2 * k := by
    calc
      _ ≤ T * H / (X / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hnlo
      _ = _ := by unfold k; ring
  have hTdiv : T / N ≤ 2 * k * rateN := by
    calc
      _ = T * H / N * (1 / H) := by field_simp
      _ ≤ _ := mul_le_mul hdiv hiH' (by positivity) (by positivity)
  have hRdiv : (1 + T * Q / N) / R ≤ (1 + 2 * k) * rateN := by
    have hQdiv : T * Q / N ≤ 2 * k :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hT) hN₀.le).trans hdiv
    rw [div_eq_mul_one_div]
    exact mul_le_mul (add_le_add le_rfl hQdiv) hiR (by positivity) (by positivity)
  have hp := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hratio hi) hiH) hTdiv) hiP) hRdiv
  apply hp.trans
  change (600000 : ℝ) ^ 2 * rateN + rateN + rateN + 2 * k * rateN + rateN +
    (1 + 2 * k) * rateN ≤ _
  calc
    _ ≤ (720000000012 : ℝ) * (1 + k) * rateN := by nlinarith only [hRateN, mul_nonneg hk hRateN]
    _ ≤ (720000000012 : ℝ) * (1 + k) * (2 * e) := mul_le_mul_of_nonneg_left hRate (by positivity)
    _ = _ := by unfold k e; ring

set_option maxHeartbeats 1800000 in
theorem uncentered_far_energy :
    ∃ C H₀ : ℝ, 0 < C ∧ 10 ≤ H₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, H₀ ≤ H →
      ∀ f : ℕ → ℂ, f 1 = 1 → OneBounded f → Multiplicative f →
      ∀ t₀ : ℝ, |t₀| ≤ X →
      (∀ u : ℝ, |u| ≤ X → distanceSquared f ⌊4 * X⌋₊ t₀ ≤ distanceSquared f ⌊4 * X⌋₊ u) →
      ∀ (E : Set ℝ) (T : ℝ), MeasurableSet E → 0 < T → T ≤ X / 2 → E ⊆ Set.Ioc (-T) T →
      (∀ t ∈ E, Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ t₀ ∨
        Real.log (4 * X) ^ 8 + 1 ≤ |t - t₀|) →
      (∫ t in E, ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) f t‖ ^ 2) ≤
        C * (1 + T * H / X) * errorRate X H := by
  obtain ⟨C, N₀, hC, hdyadic⟩ := dyadic_far_energy
  obtain ⟨H₀, hH₀, hParams⟩ := lower_band_parameters
  let C₀ := 1440000000024 * C
  refine ⟨8 * C₀ + 100, H₀, by unfold C₀; positivity, hH₀, ?_⟩
  obtain ⟨L₀, hbase⟩ := eventually_atTop.mp hParams
  let X₀ := max 10 (max (2 * (N₀ : ℝ)) (2 * Real.exp L₀))
  filter_upwards [hdyadic, eventually_ge_atTop X₀] with X hdyadic hX
  intro H hH f hf₁ hf hfm t₀ ht₀ hmin E T hEm hT hTX hET hsep
  let A := ⌊X⌋₊
  let B := ⌊4 * X⌋₊
  let g := fun n : ℕ => if n = 0 then 0 else f n
  have hX₁₀ : 10 ≤ X := (le_max_left _ _).trans hX
  have hX₄ : 4 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hHpos : 0 < H := by linarith
  have ha (N : ℕ) (h₁ : X / 2 ≤ (N : ℝ)) (h₂ : (N : ℝ) ≤ 2 * X) :
      (∫ t in E, ‖angularMellinPolynomial (Ioc N (2 * N)) f t‖ ^ 2) ≤
        C₀ * (1 + T * H / X) * errorRate X H := by
    have hN : N₀ ≤ N := by
      have hx := ((le_max_left (2 * (N₀ : ℝ)) (2 * Real.exp L₀)).trans (le_max_right 10 _)).trans hX
      exact_mod_cast (show (N₀ : ℝ) ≤ N by linarith)
    have hN₁ : 1 < (N : ℝ) := by linarith
    have hNL : L₀ ≤ Real.log (N : ℝ) := by
      have hx := ((le_max_right (2 * (N₀ : ℝ)) (2 * Real.exp L₀)).trans (le_max_right 10 _)).trans hX
      exact (Real.le_log_iff_exp_le (by linarith : 0 < (N : ℝ))).mpr (by linarith)
    let L := Real.log (N : ℝ)
    let h := bandLength L H
    let P := mellinFirstPrime h
    let Q := mellinLastPrime h
    let R := mellinResolution h
    obtain ⟨hQ, hh, hhH, hP, hPQ, hLP, hRes, hR, hRcap, hJ, hQH, hΔ,
      hrat, hih, hiP, hiR⟩ := hbase L hNL H hH
    have hgb : ∀ n, ‖g n‖ ≤ 1 := by
      intro n
      by_cases he : n = 0
      · simp [g, he]
      · simpa only [g, ite_eq_right he] using hf n (Nat.pos_of_ne_zero he)
    have hgm : Multiplicative g := by
      intro n m hn hm hcop
      simpa only [g, hn.ne', hm.ne', (Nat.mul_pos hn hm).ne', ite_false] using hfm n m hn hm hcop
    have hgdist (u : ℝ) : distanceSquared g ⌊4 * X⌋₊ u = distanceSquared f ⌊4 * X⌋₊ u := by
      unfold distanceSquared squaredDistance
      apply sum_congr rfl
      intro n hn
      have hh := (mem_filter.mp hn).2.ne_zero
      simp only [g, hh, ite_false]
    have hepol (u : ℝ) : angularMellinPolynomial (Ioc N (2 * N)) g u =
        angularMellinPolynomial (Ioc N (2 * N)) f u := by
      unfold angularMellinPolynomial
      apply sum_congr rfl
      intro n hn
      have he := ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1).ne'
      simp only [g, he, ite_false]
    have hE := hdyadic N hN h₁ h₂ P Q hP hLP hPQ hQ hJ hR hRcap hRes h ⌈h ^ 2⌉₊ hh
      (Nat.le_ceil _) hΔ g (by simpa [g] using hf₁) hgb hgm t₀ ht₀
      (fun u hu => by simpa only [hgdist] using hmin u hu)
      E T hEm hT hTX hET (fun t ht => by simpa only [hgdist] using hsep t ht)
    simp_rw [hepol] at hE
    have hb := dyadic_rate_budget hX₄ h₁ hN₁ hh hhH hT.le
      hQH (show 0 < R by linarith) hrat hih hiP hiR
    exact hE.trans ((mul_le_mul_of_nonneg_left hb hC.le).trans_eq (by unfold C₀; ring))
  have hA : X / 2 ≤ (A : ℝ) := by
    have hh := Nat.lt_floor_add_one X
    change _ < (A : ℝ) + 1 at hh
    linarith
  have hAhi : (A : ℝ) ≤ X := Nat.floor_le hX₀.le
  have hB : 4 * A ≤ B := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 4 * X)).mpr
    push_cast
    linarith
  have hB4 : B < 4 * A + 4 := by
    have hh := Nat.lt_floor_add_one X
    have hBhi := Nat.floor_le (by positivity : 0 ≤ 4 * X)
    exact_mod_cast (show (B : ℝ) < ((4 * A + 4 : ℕ) : ℝ) by push_cast; dsimp only [A, B]; linarith)
  have h1 := ha A hA (by linarith)
  have h2 := ha (2 * A) (by push_cast; linarith) (by push_cast; linarith)
  let Z := angularMellinPolynomial (Ioc (4 * A) B) f
  have hb : (∫ t in E, ‖Z t‖ ^ 2) ≤ 18 / X := by
    have hnorm (t : ℝ) : ‖Z t‖ ≤ 3 / X := by
      have hS : (Ioc (4 * A) B).card ≤ 3 := by rw [Nat.card_Ioc]; omega
      have hh := halasz_polynomial_norm_le (Ioc (4 * A) B) (fun n => f n / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t
      apply hh.trans
      calc
        _ ≤ ∑ _n ∈ Ioc (4 * A) B, 1 / X := by
          apply sum_le_sum
          intro n hn
          have hnA := (mem_Ioc.mp hn).1
          have hnX : X ≤ (n : ℝ) := by
            have hh : 4 * (A : ℝ) ≤ n := by exact_mod_cast hnA.le
            linarith
          rw [norm_div, Complex.norm_natCast]
          exact (div_le_div_of_nonneg_right (hf n ((Nat.zero_le _).trans_lt hnA)) (Nat.cast_nonneg _)).trans
            (one_div_le_one_div_of_le hX₀ hnX)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          have hh : ((Ioc (4 * A) B).card : ℝ) ≤ 3 := by exact_mod_cast hS
          exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1 / X)).trans_eq (by ring)
    calc
      _ ≤ ∫ t in -T..T, ‖Z t‖ ^ 2 :=
        mrt_restricted_square_le_interval (angularMellinPolynomial_continuous _ _) hT.le hET
      _ ≤ 2 * T * (3 / X) ^ 2 := angularMellin_bounded_energy_le _ f hT.le (by positivity) (fun t _ => hnorm t)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (show 2 * T ≤ 2 * X by linarith) (sq_nonneg (3 / X))
        exact hh.trans_eq (by field_simp; ring)
  have hXcost : 1 / X ≤ errorRate X H := by
    have hlog := Real.log_pos (by linarith : 1 < X)
    have hlog₁ : 1 ≤ Real.log X := (log_gt_one hX₁₀).le
    have hh : Real.log X ^ (1 / 50 : ℝ) ≤ X :=
      (Real.rpow_le_self_of_one_le hlog₁ (by norm_num)).trans (by linarith [Real.log_le_sub_one_of_pos hX₀])
    exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog _) hh).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  let F₁ := angularMellinPolynomial (Ioc A (2 * A)) f
  let F₂ := angularMellinPolynomial (Ioc (2 * A) (2 * (2 * A))) f
  have he (t : ℝ) : angularMellinPolynomial (Ioc A B) f t = (F₁ t + F₂ t) + Z t := by
    rw [polynomial_adjacent f (B := 4 * A) (by omega) hB t,
      polynomial_adjacent f (B := 2 * A) (by omega) (by omega) t]
    simp only [F₁, F₂, Z, ← Nat.mul_assoc]
  have hf₁c : Continuous F₁ := angularMellinPolynomial_continuous _ _
  have hf₂c : Continuous F₂ := angularMellinPolynomial_continuous _ _
  have hZc : Continuous Z := angularMellinPolynomial_continuous _ _
  have h₁ := restricted_square_add hf₁c hf₂c hT.le hET
  have h₂ := restricted_square_add (hf₁c.add hf₂c) hZc hT.le hET
  have hc : errorRate X H ≤ (1 + T * H / X) * errorRate X H := by
    exact le_mul_of_one_le_left (errorRate_pos (H := H) hX₁₀).le
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hT.le hHpos.le) hX₀.le))
  change (∫ t in E, ‖angularMellinPolynomial (Ioc A B) f t‖ ^ 2) ≤ _
  simp_rw [he]
  apply h₂.trans
  have ht := mul_le_mul_of_nonneg_left (h₁.trans
    (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2 (by norm_num)))) (by norm_num : (0 : ℝ) ≤ 2)
  let rate := (1 + T * H / X) * errorRate X H
  have hBands : 2 * (∫ u in E, ‖(F₁ + F₂) u‖ ^ 2) ≤ 8 * C₀ * rate :=
    ht.trans_eq (by unfold rate; ring)
  have hTail : 2 * (∫ u in E, ‖Z u‖ ^ 2) ≤ 36 * rate := by
    calc
      _ ≤ 2 * (18 / X) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = 36 * (1 / X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hXcost.trans hc) (by norm_num)
  change 2 * (∫ u in E, ‖(F₁ + F₂) u‖ ^ 2) + 2 * (∫ u in E, ‖Z u‖ ^ 2) ≤ _
  calc
    _ ≤ 8 * C₀ * rate + 36 * rate := by exact add_le_add hBands hTail
    _ = (8 * C₀ + 36) * rate := by ring
    _ ≤ (8 * C₀ + 100) * rate :=
      mul_le_mul_of_nonneg_right (by linarith) ((errorRate_pos (H := H) hX₁₀).le.trans hc)
    _ = _ := by unfold rate; ring

end

end MrtShortVariance
