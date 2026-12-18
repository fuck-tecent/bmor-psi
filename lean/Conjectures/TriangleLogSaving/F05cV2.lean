import Conjectures.TriangleLogSaving.F05cV2.Assemble

open scoped BigOperators
open Conjectures.TriangleLogSaving.F05cV2

theorem Conjectures.TriangleLogSaving.F05cV2 : (RiemannHypothesis →
∀ Φ W : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n Φ) → (∀ n : ℕ, ContDiff ℝ n W) →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
  (x ∉ Set.Ioo (1:ℝ) 2 → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
let b : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
let C₂ : ℝ := ∏' p, b p
let S : ℕ → ℝ := fun n => if 2 ∣ n then
 2*C₂*(∏ p ∈ n.primeFactors, if 2 < p then 1+1/((p:ℝ)-2) else 1) else 0
let I := Set.Icc (0:ℝ) 1
let w : ℝ → ℝ → ℝ := fun θ x => W (x/θ)
let F : ℕ → ℝ → ℂ := fun N x =>
 ∑ n ∈ Finset.Icc 1 (2*N), ((Φ ((n:ℝ)/(N:ℝ))*(S n-1):ℝ):ℂ)*e (2*Real.pi*(n:ℝ)*x)
let energy : ℝ → (ℝ → ℂ) → ℝ := fun θ f => ∫ x in I, w θ x * ‖f x‖^2
let a : ℕ → ℝ := fun q => if 2 ≤ q ∧ Squarefree q then 1/(Nat.totient q:ℝ)^2 else 0
let d : ℝ → ℕ → ℝ := fun θ q =>
 a q^2 * ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), w θ ((r:ℝ)/(q:ℝ))
let D : ℕ → ℝ → ℝ := fun N θ => (N:ℝ)*(∫ t : ℝ, Φ t^2)*(∑' q, d θ q)
Multipliable b ∧ 0 < C₂ ∧
(∀ θ : ℝ, 0 < θ → θ ≤ 1/8 → Summable (d θ) ∧ 0 < D 1 θ) ∧
∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1 →
∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (θ : ℝ), N₀ ≤ N →
 0 < θ → θ ≤ 1/8 → (N:ℝ)^ε ≤ Real.pi*(N:ℝ)*θ →
 let z := θ*Real.sqrt N
 z ≤ 1 → MeasureTheory.IntegrableOn (fun x => w θ x * ‖F N x‖^2) I ∧
 energy θ (F N) ≤ C*z^(1-δ)*D N θ) := by
  intro hRH Φ W hΦ hW hsupp hΦne hWpos e b C₂ S I w F energy a d D
  have hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0 := fun x hx => (hsupp x).1 hx
  have hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0 := fun x hx => (hsupp x).2.1 hx
  have hW0 : ∀ x : ℝ, 0 ≤ W x := fun x => (hsupp x).2.2.1
  have hW1 : ∀ x : ℝ, W x ≤ 1 := fun x => (hsupp x).2.2.2
  have htb := twinB_multipliable_and_pos
  have hΦpos : 0 < ∫ t : ℝ, Φ t ^ 2 := integral_phi_sq_pos (hΦ 0).continuous hΦsupp hΦne
  refine ⟨htb.1, htb.2, ?_, ?_⟩
  · intro θ hθ hθ8
    have hsum : Summable (d θ) := diagTerm_summable hW0 hW1 θ
    have hpos : 0 < ∑' q : ℕ, d θ q :=
      diagTerm_tsum_pos (hW 0).continuous hWsupp hW0 hW1 hWpos hθ hθ8
    refine ⟨hsum, ?_⟩
    unfold D
    push_cast
    positivity
  · intro ε δ hε hε1 hδ hδ1
    obtain ⟨cD, θ₀, hcD, hθ₀, hDlb⟩ :=
      diagTerm_tsum_lower_bound (hW 0).continuous hWsupp hW0 hW1 hWpos
    obtain ⟨Cmain, hCmain, N_main, hN_main, Hmain⟩ :=
      main_energy_bound hRH hΦ hΦsupp hW hWsupp hW0 hWpos hε hε1 hδ hδ1
    let N_th : ℕ := ⌈1 / θ₀ ^ 2⌉₊ + 1
    let N₀ : ℕ := max N_main N_th
    let C : ℝ := Cmain / (cD * (∫ t : ℝ, Φ t ^ 2))
    refine ⟨C, by positivity, N₀, le_trans hN_main (le_max_left _ _), ?_⟩
    intro N θ hN hθ hθ8 hNε z hz
    have hN_main_le : N_main ≤ N := le_trans (le_max_left _ _) hN
    have hN_th_le : N_th ≤ N := le_trans (le_max_right _ _) hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hzpos : 0 < z := mul_pos hθ (Real.sqrt_pos.mpr hN0)
    have hθ_le_θ₀ : θ ≤ θ₀ := by
      have h1 : 1 / θ₀ ^ 2 ≤ (N : ℝ) := by
        have h2 : ⌈1 / θ₀ ^ 2⌉₊ ≤ N := by unfold N_th at hN_th_le; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
      have hsq : (1 / θ₀) ^ 2 ≤ (N : ℝ) := by rw [div_pow, one_pow]; exact h1
      have hrt : 1 / θ₀ ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hsq
      have hmul : θ * (1 / θ₀) ≤ z := mul_le_mul_of_nonneg_left hrt hθ.le
      have hdiv : θ / θ₀ ≤ 1 := by rw [← mul_one_div]; exact hmul.trans hz
      exact (div_le_one hθ₀).mp hdiv
    have hD_ge : cD * θ ^ 3 ≤ ∑' q : ℕ, d θ q := hDlb θ hθ hθ_le_θ₀
    have hFc : Continuous (F N) := by
      unfold F e
      exact continuous_finsetSum _ (fun n _ => continuous_const.mul (by fun_prop))
    have hwc : Continuous (w θ) := (hW 0).continuous.comp (continuous_id.div_const θ)
    have hF2c : Continuous (fun x => ‖F N x‖ ^ 2) := hFc.norm.pow 2
    have hint : MeasureTheory.IntegrableOn (fun x => w θ x * ‖F N x‖ ^ 2) I :=
      (hwc.mul hF2c).continuousOn.integrableOn_Icc
    refine ⟨hint, ?_⟩
    have hE_eq : energy θ (F N) = ∫ x in Set.Icc θ (2 * θ), w θ x * ‖F N x‖ ^ 2 := by
      unfold energy I w
      rw [setIntegral_Icc_zero_one_eq_theta (fun x => ‖F N x‖ ^ 2) hθ hθ8 hWsupp,
        intervalIntegral.integral_of_le (by linarith : θ ≤ 2 * θ),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hE_le : energy θ (F N) ≤ ∫ x in Set.Icc θ (2 * θ), ‖F N x‖ ^ 2 := by
      rw [hE_eq]
      refine MeasureTheory.setIntegral_mono_on (hwc.mul hF2c).continuousOn.integrableOn_Icc
        hF2c.continuousOn.integrableOn_Icc measurableSet_Icc (fun x _ => ?_)
      exact mul_le_of_le_one_left (sq_nonneg _) (hW1 _)
    have hmain := Hmain N θ hN_main_le hθ hθ8 hNε hz
    have hmain_eq : (∫ x in Set.Icc θ (2 * θ), ‖F N x‖ ^ 2) ≤
        Cmain * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := hmain
    have hC_eq : Cmain * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 =
        C * z ^ (1 - δ) * ((N : ℝ) * (∫ t : ℝ, Φ t ^ 2) * (cD * θ ^ 3)) := by
      unfold C
      field_simp [hcD.ne', hΦpos.ne']
    have hD_mono : C * z ^ (1 - δ) * ((N : ℝ) * (∫ t : ℝ, Φ t ^ 2) * (cD * θ ^ 3)) ≤
        C * z ^ (1 - δ) * D N θ := by
      unfold D
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hD_ge (by positivity)
    exact (hE_le.trans hmain_eq).trans (hC_eq.le.trans hD_mono)
