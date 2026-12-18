import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ScoutBounds
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Fejer
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Drift

open MeasureTheory Set Filter

noncomputable section
namespace Shift18

private theorem wave_norm_cont {μ : ℝ → ℝ} (hμ : Continuous μ)
    (ω : ℝ) : Continuous (fun c => ‖wave μ c ω‖) := by
  have hcos : Continuous (fun x : ℝ => (Real.cos (Real.pi*(x/a)/2))^2) := by fun_prop
  have he : Continuous (fun x : ℝ => e (ω*x)) := e_cont.comp (continuous_const.mul continuous_id)
  have ht : Continuous (Function.uncurry (fun (c x : ℝ) =>
      ((((Real.cos (Real.pi*(x/a)/2))^2) * μ (x+c) : ℝ):ℂ) * e (ω*x))) := by
    unfold Function.uncurry
    exact (Complex.continuous_ofReal.comp
      ((hcos.comp continuous_snd).mul (hμ.comp (continuous_snd.add continuous_fst)))).mul
      (he.comp continuous_snd)
  have hc := continuous_parametric_integral_of_continuous (μ := volume) ht
      (isCompact_Icc (a := -a) (b := a))
  have hcw : Continuous (fun c => wave μ c ω) := by
    simpa only [wave_int _ _ _ hμ, intervalIntegral.integral_of_le (show -a ≤ a by linarith [a_pos]),
      integral_Icc_eq_integral_Ioc] using hc
  exact hcw.norm

set_option maxRecDepth 2000 in
private theorem point_wave (C : ℝ) (hC : 0 < C)
    (hLip : ∀ (μ : ℝ → ℝ) (c d ω τ B : ℝ), Continuous μ →
      (∀ x, 0 ≤ μ x) → 0 ≤ B → |c-d| ≤ 1 →
      (∫ x in Icc (c-7) (c+7), μ x) ≤ B →
      |‖wave μ c ω‖-‖wave μ d τ‖| ≤ C*(|c-d| * Real.sqrt B *
        (Real.sqrt (M μ c) + |c-d| * Real.sqrt B) + |ω-τ| * M μ c))
    {N : ℕ} {Q s y ω : ℝ} (hQ : 2 ≤ Q) (hCq : 4000*C ≤ Q^10)
    (hy : y ∈ Icc s (s+Q))
    (hml : 1/Q^50 ≤ M (rho N) y)
    (hB : (∫ x in Icc (y-7) (y+7), rho N x) ≤ Q^110)
    (hint : (∫ x in Icc (s-1) (s+Q+1), ‖wave (rho N) x ω‖) ≤ 2/Q^160) :
    ‖wave (rho N) y ω‖ < M (rho N) y / 1000 := by
  let r := 1/Q^90
  have Q0 : 0 < Q := by linarith
  have Q1 : 1 ≤ Q := by linarith
  have Q90 : 1 ≤ Q^90 := one_le_pow₀ Q1
  have hr : 0 < r := one_div_pos.mpr (pow_pos Q0 90)
  have hr1 : r ≤ 1 := by simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one Q90
  let mass := M (rho N) y
  have hm0 : 0 ≤ mass := (one_div_pos.mpr (pow_pos Q0 50)).le.trans hml
  have hroot : 1/Q^25 ≤ Real.sqrt mass := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,one_pow, ← pow_mul]
    exact hml
  have hQ10 : 1 ≤ Q^10 := one_le_pow₀ Q1
  have hSQ : Real.sqrt (Q^110) = Q^55 := by
    rw [show Q^110 = (Q^55)^2 by rw [← pow_mul],Real.sqrt_sq (pow_nonneg Q0.le _)]
  have hlip {x : ℝ} (hx : x ∈ Icc (y-r) (y+r)) :
      |‖wave (rho N) y ω‖-‖wave (rho N) x ω‖| ≤ mass / 2000 := by
    have hx' : |y-x| ≤ r := abs_le.mpr ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have H := hLip (rho N) y x ω ω (Q^110) (rho_cont N) (rho_nonneg N)
      (pow_nonneg Q0.le _) (hx'.trans hr1) hB
    rw [hSQ,sub_self,abs_zero,zero_mul,add_zero] at H
    let v := |y-x| * Q^55
    have hv0 : 0 ≤ v := mul_nonneg (abs_nonneg _) (pow_nonneg Q0.le _)
    have hcancel : r*Q^55 = (1/Q^25)/Q^10 := by
      unfold r
      rw [div_div, one_div_mul_eq_div,
        show Q^90 = Q^55*(Q^25 * Q^10) by rw [← pow_add, ← pow_add]]
      field_simp
    have hv : v ≤ Real.sqrt mass/Q^10 :=
      ((mul_le_mul_of_nonneg_right hx' (pow_nonneg Q0.le 55)).trans_eq hcancel).trans
        (div_le_div_of_nonneg_right hroot (pow_nonneg Q0.le _))
    have hR : Real.sqrt mass + v ≤ 2 * Real.sqrt mass := by
      linarith only [hv.trans (div_le_self (Real.sqrt_nonneg _) hQ10)]
    calc
      _ ≤ C * (v * (Real.sqrt mass + v)) := H
      _ ≤ C * ((Real.sqrt mass / Q^10) * (2 * Real.sqrt mass)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hv hR
          (add_nonneg (Real.sqrt_nonneg _) hv0)
          (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg Q0.le _))) hC.le
      _ = (2*C/Q^10) * mass := by
        calc
          _ = (2*C/Q^10) * (Real.sqrt mass)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt hm0]
      _ ≤ _ := by
        rw [div_eq_mul_inv mass 2000, mul_comm mass]
        apply mul_le_mul_of_nonneg_right _ hm0
        apply (div_le_iff₀ (pow_pos Q0 10)).2
        linarith only [hCq]
  by_contra! hw
  let W := fun x => ‖wave (rho N) x ω‖
  have hW : Continuous W := wave_norm_cont (rho_cont N) ω
  have hconst : ∀ x ∈ Icc (y-r) (y+r), mass / 2000 ≤ W x := by
    intro x hx
    have h := (abs_le.mp (hlip hx)).2
    change mass / 1000 ≤ W y at hw
    change W y - W x ≤ mass / 2000 at h
    have he : mass / 1000 = 2*(mass / 2000) := by ring
    linarith only [hw,h,he]
  have hb := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc measure_Icc_lt_top.ne
    hconst hW.integrableOn_Icc
  rw [Real.volume_real_Icc,max_eq_left (by linarith [hr])] at hb
  have hsubset : Icc (y-r) (y+r) ⊆ Icc (s-1) (s+Q+1) :=
    Icc_subset_Icc (by linarith only [hy.1,hr1]) (by linarith only [hy.2,hr1])
  have hc : (∫ x in Icc (y-r) (y+r), W x) ≤ ∫ x in Icc (s-1) (s+Q+1), W x :=
    setIntegral_mono_set hW.integrableOn_Icc
      (.of_forall (fun x => show 0 ≤ W x from norm_nonneg _)) (.of_forall hsubset)
  have hx := hb.trans (hc.trans hint)
  have hbase : (1/Q^50)/2000 * (y+r-(y-r)) ≤ mass/2000 * (y+r-(y-r)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hml (by norm_num)) (by linarith)
  have hfail := hbase.trans hx
  rw [show y+r-(y-r) = 2*r by ring] at hfail
  have hcalc : (1/Q^50)/2000*(2*r) = (1/1000)/Q^140 := by
    unfold r
    rw [show Q^140 = Q^50 * Q^90 by rw [← pow_add]]
    ring
  rw [hcalc] at hfail
  have hbad : 2 / Q^160 < (1/1000)/Q^140 := by
    rw [show Q^160 = Q^20 * Q^140 by rw [← pow_add], ← div_div]
    apply div_lt_div_of_pos_right _ (pow_pos Q0 140)
    apply (div_lt_iff₀ (pow_pos Q0 20)).2
    have hq20 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hQ 20
    norm_num at hq20
    linarith only [hq20]
  exact hbad.not_ge hfail

private theorem drift_budget {C Q : ℝ} (hC : 0 < C) (hQ : 2 ≤ Q)
    (hQ' : (321*C)^2 ≤ Q) :
    C * (1 + Real.log (Q^110 / (1/Q^50))) ≤ Q := by
  have Q0 : 0 < Q := by linarith
  have hEq : Q^110 / (1/Q^50) = Q^160 := by rw [div_div_eq_mul_div,div_one,← pow_add]
  rw [hEq, Real.log_pow]
  norm_num
  have H := Real.log_le_rpow_div Q0.le (by norm_num : (0:ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at H
  have hroot : 321*C ≤ Real.sqrt Q := Real.le_sqrt_of_sq_le hQ'
  have hroot1 : 1 ≤ Real.sqrt Q := Real.one_le_sqrt.mpr (by linarith)
  calc
    _ ≤ C * (321 * Real.sqrt Q) := by gcongr; linarith only [H,hroot1]
    _ = (321*C)*Real.sqrt Q := by ring
    _ ≤ Real.sqrt Q*Real.sqrt Q := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = Q := Real.mul_self_sqrt Q0.le

set_option maxRecDepth 2000 in
theorem scout (d : ℝ) (n : ℕ) (hd : 0 < d) (hd' : d ≤ 1/100) :
    ∃ m : ℕ, n ≤ m ∧ ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, pressure N s 0 ≤ q N^104 →
      (∀ i ∈ Finset.Icc (n+1) m, ∀ j ∈ Finset.Icc (3:ℕ) 4, ∀ k ∈ Finset.Icc (4:ℕ) 30,
        (∫ x in Icc (s-1) (s+q N+1),
          ‖wave (rho N) x ((k:ℝ)*scaleFreq (scale N (i*d)) (i*d) j)‖) ≤ 2/q N^160) →
      ∃ i ∈ Finset.Icc (n+1) m, ∃ y ∈ Icc s (s+q N),
         1/q N^50 ≤ M (rho N) y ∧ ∀ j ∈ Finset.Icc (2:ℕ) 4,
           ‖wave (rho N) y (scaleFreq (scale N (i*d)) (i*d) j)‖ ≤ 89/100*M (rho N) y := by
  obtain ⟨C,r,hC,hr,hDrift⟩ := drift
  obtain ⟨C',hC',hLip⟩ := wave_lip
  obtain ⟨m,hm,hDetune⟩ := detune_step r d n hr hd hd'
  refine ⟨m,hm,?_⟩
  filter_upwards [eventually_scout_mass,
    q_tendsto.eventually_ge_atTop (2:ℝ),
    q_tendsto.eventually_ge_atTop ((321*C)^2),
    q_tendsto.eventually_ge_atTop (4000*C')] with N hmass hq hQ' hQ''
  intro s hpr hhigh
  let Q := q N
  have Q0 : 0 < Q := by linarith
  have Q1 : 1 ≤ Q := by linarith
  have hpow : 4000*C' ≤ Q^10 := hQ''.trans
    (by simpa using (pow_le_pow_right₀ Q1 (by decide : 1 ≤ (10:ℕ))))
  have hmpos : 0 < 1/Q^50 := one_div_pos.mpr (pow_pos Q0 50)
  have hmm : 1/Q^50 ≤ Q^110 := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ Q1)).trans
    (by simpa using (one_le_pow₀ Q1 : 1 ≤ Q^110))
  obtain ⟨y,hy,hn⟩ := hDrift (rho N) s Q (1/Q^50) (Q^110) (rho_cont N) (rho_nonneg N)
    hmpos hmm (drift_budget hC hq hQ') (fun t ht => by
      obtain ⟨hlo,hhi⟩ := hmass s hpr t ht
      exact ⟨hlo,(M_le_rho_local N t).trans hhi⟩)
  obtain ⟨hmy,hBy⟩ := hmass s hpr y hy
  have hpos : 0 < M (rho N) y := hmpos.trans_le hmy
  obtain ⟨i,hi,hiw⟩ := hDetune (rho N) y (rho_cont N) (rho_nonneg N) hpos hn
  refine ⟨i,hi,y,hy,hmy,?_⟩
  intro j hj
  by_cases h2 : j = 2
  · subst j
    simpa [scaleFreq] using hiw
  have hj' : j ∈ Finset.Icc (3:ℕ) 4 := by
    have hh := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,hh.2⟩
  by_contra! hf
  obtain ⟨k,hk,hw⟩ := harmonic (rho N) y
    (scaleFreq (scale N (i*d)) (i*d) j) (rho_cont N) (rho_nonneg N) hpos hf.le
  have hc := point_wave C' hC' hLip hq hpow hy hmy hBy (hhigh i hi j hj' k hk)
  linarith only [hw,hc]

end Shift18
