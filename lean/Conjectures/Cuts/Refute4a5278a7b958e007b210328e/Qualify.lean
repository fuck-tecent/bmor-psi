import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Plan
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Raw
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.WaveLip
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShellTransfer

open MeasureTheory Set Filter
noncomputable section
namespace Shift18
open Shell

private theorem stripe_move {G : ℂ → ℂ} {K : ℕ} {A y s : ℝ} (hA : 2 ≤ A)
    (hy : |y-s| ≤ A) :
    stripe G K y ≤ A^2 * stripe G K s := by
  have hc (x : ℝ) : Continuous (fun v => pressure K x v) := by
    have h := (pressure_cont₂ K).comp (show Continuous (fun v : ℝ => (x,v)) by fun_prop)
    exact h
  unfold stripe
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hc y).integrableOn_Icc
    (continuous_const.mul (hc s)).integrableOn_Icc measurableSet_Icc
  intro v _
  exact pressure_compare A hA hy

private theorem stripe_size {Q L : ℝ} (hQ : 100 ≤ Q) (hl : Q^100 ≤ L) :
    (3*Q)^2 * Q^10 ≤ L^4 := by
  have h0 : 0 < Q := by linarith only [hQ]
  have h1 : 1 ≤ Q := by linarith only [hQ]
  calc
    _ = 9*Q^12 := by ring
    _ ≤ Q*Q^12 := mul_le_mul_of_nonneg_right (by linarith only [hQ]) (by positivity)
    _ ≤ (Q^100)^4 := by
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ h1 (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl _

private theorem shift_control {Q L σ y t : ℝ} (hQ : 100 ≤ Q) (hl : Q^100 ≤ L)
    (hs : σ ∈ seg) (hy : |y-t| ≤ 1/Q^90) :
    |y - σ/L - y| ≤ 1 ∧ |t-(y - σ/L)| ≤ 2/Q^90 ∧ 2/Q^90 ≤ 1 := by
  have h0 : 0 < Q := by linarith
  have h1 : 1 ≤ Q := by linarith
  have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
  have h2 : 2/Q^90 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact (show 2 ≤ Q^1 by simpa using (show 2 ≤ Q by linarith)).trans
      (pow_le_pow_right₀ h1 (by decide))
  have hp : σ/L ≤ 1/Q^90 := by
    rw [div_le_div_iff₀ hl' (by positivity), one_mul]
    calc
      _ ≤ Q^10 * Q^90 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine (show σ ≤ Q^1 by rw [pow_one]; linarith only [hQ, hs.2, Real.pi_lt_four]).trans ?_
        exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ L := by rw [← pow_add]; exact hl
  have hp' : |y - σ/L-y| ≤ 1/Q^90 := by
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (div_nonneg hs.1 hl'.le)]
    exact hp
  refine ⟨hp'.trans ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
    (by positivity)).trans h2), ?_, h2⟩
  rw [show 2/Q^90 = 1/Q^90 + 1/Q^90 by rw [← add_div]; norm_num]
  apply (abs_sub_le t y _).trans
  rw [abs_sub_comm t y, abs_sub_comm y (y - σ/L)]
  exact add_le_add hy hp'

private theorem mass_control {Q ε m d : ℝ} (hQ : 100 ≤ Q)
    (he : 2 ≤ ε*Q) (hm : 1/Q^50 ≤ m) (hd : d ≤ 2/Q^90) (hε : 0 ≤ ε) :
    d * Real.sqrt (Q^110) ≤ ε * Real.sqrt m := by
  have h0 : 0 < Q := by linarith
  have h1 : 1 ≤ Q := by linarith
  have hr : (1:ℝ)/Q^25 ≤ Real.sqrt m := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 1/Q^25)]
    apply Real.sqrt_le_sqrt
    rw [div_pow, one_pow, ← pow_mul]
    exact hm
  calc
    _ ≤ 2/Q^90 * Real.sqrt (Q^110) :=
      mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
    _ ≤ ε * (1/Q^25) := by
      rw [show Q^110 = (Q^55)^2 by rw [← pow_mul], Real.sqrt_sq (by positivity)]
      have hi : 2 ≤ ε * Q^10 := he.trans (mul_le_mul_of_nonneg_left
        (by simpa using (pow_le_pow_right₀ h1 (show 1 ≤ 10 by decide))) hε)
      rw [show Q^90 = Q^55*(Q^25*Q^10) by simp only [← pow_add]]
      field_simp
      simpa only [mul_comm] using hi
    _ ≤ _ := mul_le_mul_of_nonneg_left hr hε

private theorem move_error {C ε m u v : ℝ} (hC : 0 ≤ C) (he : 0 < ε)
    (he' : ε ≤ 1) (hce : C * ε ≤ 1/10000) (hm : 0 ≤ m)
    (hu : u ≤ ε * Real.sqrt m) (hu0 : 0 ≤ u) (hv : v ≤ ε) :
    C * (u * (Real.sqrt m + u) + v*m) ≤ m/1000 := by
  calc
    _ ≤ C * ((ε * Real.sqrt m)*(2*Real.sqrt m) + ε*m) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hu ?_ (by positivity)
        (by positivity)) (mul_le_mul_of_nonneg_right hv hm)) hC
      linarith [hu.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) he')]
    _ = 3*m*(C*ε) := by
      rw [show ε*Real.sqrt m*(2*Real.sqrt m) = 2*ε*(Real.sqrt m)^2 by ring, Real.sq_sqrt hm]
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hce (by positivity : 0 ≤ 3*m)]

private theorem small_errors {Q L m : ℝ} (hQ : 100 ≤ Q) (hl : Q^100 ≤ L)
    (hm : 1/Q^50 ≤ m) :
    Q^110 ≤ L^2 ∧ 1/L ≤ m/1000 ∧ 1/Q^180 ≤ m/1000 := by
  have h0 : 0 < Q := by linarith only [hQ]
  have h1 : 1 ≤ Q := by linarith only [hQ]
  have h2 : 1/Q^100 ≤ m/1000 := by
    have h3 : (1000:ℝ) ≤ Q^50 :=
      (show 1000 ≤ Q^2 by nlinarith only [hQ]).trans
        (pow_le_pow_right₀ h1 (by decide))
    refine le_trans ?_ (div_le_div_of_nonneg_right hm (by norm_num))
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by
      rw [show Q^100 = Q^50 * Q^50 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_left h3 (by positivity))
  refine ⟨?_, (one_div_le_one_div_of_le (by positivity) hl).trans h2,
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h1 (show 100 ≤ 180 by decide))).trans h2⟩
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 2)
  rw [← pow_mul]
  exact pow_le_pow_right₀ h1 (by decide)

private theorem compare_total {M M' W V P D E : ℝ} (hm : 0 < M)
    (hw : W ≤ 89/100*M) (hd : D ≤ M/1000) (he : E ≤ M/1000)
    (h1 : |W - V| ≤ M/1000) (h2 : |P-V| ≤ D)
    (h3 : |M-M'| ≤ M/1000 + D) :
    ∀ R : ℝ, |R-P| ≤ E → R < 9/10*M' := by
  intro R hr
  linarith only [hm, hw, hd, he, (abs_le.mp h1).1, (abs_le.mp h2).2,
    (abs_le.mp h3).2, (abs_le.mp hr).2]

theorem qualify (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) : Qualify G := by
  obtain ⟨C,hC,hL⟩ := wave_lip
  let ε := 1/(10000*(C+1))
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := by
    apply div_le_one_of_le₀ (by linarith only [hC]) (by positivity)
  have hec : C*ε ≤ 1/10000 := by
    unfold ε
    field_simp
    linarith only [hC]
  refine ⟨ε,he,?_⟩
  intro B d hB hd
  obtain ⟨K₀,h₀⟩ := eventually_atTop.1 (raw_wave G hG d hd)
  filter_upwards [shell_transfer B hB, eventually_ge_atTop K₀, eventually_ge_atTop 100,
    q_large.eventually (eventually_ge_atTop 100),
    q_large.eventually (eventually_ge_atTop (2/ε))] with N hn hN₀ hN hq hq'
  intro K s t y c u hnk hk hs hs' hp hr ht hm hw hy hdy hyK hcode
  have h0 : 0 < q N := by linarith only [hq]
  have h1 : 1 ≤ q N := by linarith only [hq]
  have hl : q N^100 ≤ Real.log K := by
    rw [q_power hN]
    exact Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
      (by exact_mod_cast hnk)
  have hyt := hy.trans (div_le_one_of_le₀ (one_le_pow₀ h1) (by positivity))
  have hys : y ∈ Icc (s-1) (s+q N+1) :=
    ⟨by linarith only [ht.1,(abs_le.mp hyt).1], by linarith only [ht.2,(abs_le.mp hyt).2]⟩
  have heq : 2 ≤ ε * q N := by rw [mul_comm]; exact (div_le_iff₀ he).mp hq'
  have hmh : 0 < M (rho N) t := lt_of_lt_of_le (by positivity) hm
  obtain ⟨hb,heL,heQ⟩ := small_errors hq hl hm
  have hT := (hn K s hnk hk hs hs' hp).1
  have htn : t ∈ Icc (s-1) (s+q N+1) :=
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hB' := (hn N s le_rfl (le_mul_of_one_le_left (by positivity) hB)
    hs hs' hp).1 t htn
  have hρ (j : ℕ) : ∀ x, 0 ≤ rho j x := fun x => by unfold rho; positivity
  constructor
  · intro σ hσ m hmi
    let z := y - σ/Real.log K
    obtain ⟨hz,htz,hz1⟩ := shift_control hq hl hσ hy
    have hz' := abs_le.mp (htz.trans hz1)
    have hzmem : z ∈ Icc (s-1) (s+q N+1) :=
      ⟨by unfold z; linarith only [ht.1,hz'.2], by unfold z; linarith only [ht.2,hz'.1]⟩
    have hmo := mass_control hq heq hm htz he.le
    have hm' (ω τ : ℝ) (hω : |ω-τ| ≤ ε) :
        |‖wave (rho N) t ω‖-‖wave (rho N) z τ‖| ≤ M (rho N) t/1000 := by
      apply (hL (rho N) t z ω τ (q N^110) (rho_cont N) (hρ N)
        (by positivity) (htz.trans hz1) hB'.1).trans
      exact move_error hC.le he he1 hec hmh.le hmo (by positivity) hω
    have hm0 := hm' 0 0 (by simpa using he.le)
    have hm1 := (hT z hzmem).2 0
    rw [wave_zero_mass (hρ N), wave_zero_mass (hρ N)] at hm0
    rw [wave_zero_mass (hρ K), wave_zero_mass (hρ N), abs_sub_comm] at hm1
    have hm2 := (abs_sub_le _ _ _).trans (add_le_add hm0 hm1)
    have hw' := hm' (scaleFreq K u m) (code G K c y m) (by rw [abs_sub_comm]; exact hcode m hmi)
    have hr' := h₀ K (hN₀.trans hnk) c y hdy hyK ((hT y hys).1.trans hb) m hmi z hz
    exact compare_total hmh (hw m hmi) heQ heL hw' ((hT z hzmem).2 _) hm2 _ hr'
  · have hy' : |y-s| ≤ 3*q N := by
      rw [abs_le]
      constructor <;> linarith only [hys.1,hys.2,hq]
    exact (stripe_move (G := G) (K := K) (by linarith only [hq]) hy').trans
      ((mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans (stripe_size hq hl))

end Shift18
