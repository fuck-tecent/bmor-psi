import Mathlib
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh

open Filter Finset Real MeasureTheory
open scoped BigOperators Topology Classical

namespace Conjectures.Goldbach.KcHigherPowersAux

private lemma half_eq_min (d : ℕ) (hd : 3 ≤ d) :
    PrimePowerShift.half d = min (2 ^ (d - 1)) (d * (d + 1) / 2) := by
  by_cases h3 : d = 3
  · subst h3; decide
  by_cases h4 : d = 4
  · subst h4; decide
  have hd5 : 5 ≤ d := by omega
  have hle : d * (d + 1) / 2 ≤ 2 ^ (d - 1) := by
    clear hd h3 h4
    induction d, hd5 using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have heven : 2 ∣ k * (k + 1) := by
        simpa using (Nat.even_mul_succ_self k).two_dvd
      have hmul : (k + 1) * (k + 1 + 1) ≤ 2 * (k * (k + 1)) := by nlinarith
      have hdiv : (k + 1) * (k + 1 + 1) / 2 ≤ 2 * (k * (k + 1) / 2) := by
        have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' heven
        omega
      have hpow : 2 * 2 ^ (k - 1) = 2 ^ (k + 1 - 1) := by
        have hk1 : k - 1 + 1 = k := by omega
        calc
          2 * 2 ^ (k - 1) = 2 ^ (k - 1 + 1) := by rw [pow_succ, mul_comm]
          _ = 2 ^ k := by rw [hk1]
          _ = 2 ^ (k + 1 - 1) := by simp
      calc
        (k + 1) * (k + 1 + 1) / 2 ≤ 2 * (k * (k + 1) / 2) := hdiv
        _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 - 1) := hpow
  simp only [PrimePowerShift.half, h3, h4, ↓reduceIte]
  exact (min_eq_right hle).symm

private lemma half_pos (d : ℕ) (hd : 3 ≤ d) : 1 ≤ PrimePowerShift.half d := by
  rw [half_eq_min d hd]
  have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ d * (d + 1) / 2 := by
    have : 2 ≤ d * (d + 1) := by nlinarith
    omega
  exact le_min h1 h2

private noncomputable def energy (j : ℕ) (B : Finset ℤ) : ℝ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
    ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
      if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0

private lemma integral_e_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1,
      Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hreal : (2 * Real.pi * (k : ℝ) : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hreal) Complex.I_ne_zero
    have hfun : (fun α : ℝ => Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I)) =
        fun α : ℝ => Complex.exp (c * (α : ℂ)) := by
      ext α; dsimp only [c]; congr 1; push_cast; ring
    rw [hfun]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by simpa using h1.const_mul c
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x :=
        h2.cexp
      simpa [mul_div_cancel_right₀ _ hc] using h3.div_const c
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      have heq : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp only [c]; push_cast; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h1]

private lemma intervalIntegrable_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finset_sum_c s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma energy_eq_integral (j : ℕ) (B : Finset ℤ) :
    energy j B =
      ∫ α in (0 : ℝ)..1,
        ‖∑ m ∈ B, Complex.exp (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I)‖ ^ (2 * j) := by
  let S : Finset (Fin j → ℤ) := Fintype.piFinset (fun _ : Fin j => B)
  let e : ℤ → ℝ → ℂ := fun m α =>
    Complex.exp (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I)
  have hpow_expand : ∀ α : ℝ,
      (∑ m ∈ B, e m α) ^ j = ∑ f ∈ S, e (∑ i : Fin j, f i) α := by
    intro α
    calc
      (∑ m ∈ B, e m α) ^ j = ∏ _i : Fin j, ∑ m ∈ B, e m α := by simp
      _ = ∑ f ∈ S, ∏ i : Fin j, e (f i) α := by
        simpa [S] using (Finset.prod_univ_sum (fun (_ : Fin j) => B) (fun (_ : Fin j) (m : ℤ) => e m α))
      _ = ∑ f ∈ S, e (∑ i : Fin j, f i) α := by
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp only [e]
        rw [← Complex.exp_sum]
        congr 1
        rw [← Finset.sum_mul]
        push_cast
        rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hnorm_sq : ∀ α : ℝ,
      ((‖∑ m ∈ B, e m α‖ ^ (2 * j) : ℝ) : ℂ) =
      ∑ f ∈ S, ∑ g ∈ S, e ((∑ i : Fin j, f i) - (∑ i : Fin j, g i)) α := by
    intro α
    have h1 : ‖∑ m ∈ B, e m α‖ ^ (2 * j) = ‖(∑ m ∈ B, e m α) ^ j‖ ^ 2 := by
      rw [norm_pow, ← pow_mul, mul_comm]
    rw [h1, Complex.ofReal_pow, ← Complex.mul_conj', hpow_expand α, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only [e]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hC :
      (((∫ α in (0 : ℝ)..1, ‖∑ m ∈ B, e m α‖ ^ (2 * j) : ℝ) : ℂ)) = ((energy j B : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hnorm_sq]
    have hint1 : ∀ f g : Fin j → ℤ,
        IntervalIntegrable (fun α => e ((∑ i : Fin j, f i) - (∑ i : Fin j, g i)) α) volume 0 1 :=
      fun f g => Continuous.intervalIntegrable (by dsimp only [e]; fun_prop) 0 1
    rw [intervalIntegral_finset_sum_c S _ (fun f _ =>
      intervalIntegrable_finset_sum_c S _ (fun g _ => hint1 f g))]
    have hstep :
        ∑ f ∈ S, ∫ α in (0 : ℝ)..1, ∑ g ∈ S, e ((∑ i : Fin j, f i) - (∑ i : Fin j, g i)) α =
        ∑ f ∈ S, ∑ g ∈ S, if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [intervalIntegral_finset_sum_c S _ (fun g _ => hint1 f g)]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hi := integral_e_int ((∑ i : Fin j, f i) - (∑ i : Fin j, g i))
      dsimp only [e]
      rw [hi]
      by_cases h : (∑ i : Fin j, f i) = (∑ i : Fin j, g i)
      · simp [h]
      · simp [h, sub_ne_zero.mpr h]
    rw [hstep]
    unfold energy
    push_cast
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  exact (Complex.ofReal_injective hC).symm

private lemma energy_affine_eq (j d : ℕ) (_hd : 0 < d) (A : Finset ℕ) (a₀ s : ℤ) (hs : s ≠ 0) :
    energy j (A.image (fun r : ℕ => a₀ + s * ((r ^ d : ℕ) : ℤ))) =
      PrimePowerShift.moment A d (2 * j) := by
  unfold PrimePowerShift.moment
  rw [← energy_eq_integral j (PrimePowerShift.shifts A d)]
  let B := A.image (fun r : ℕ => a₀ + s * ((r ^ d : ℕ) : ℤ))
  let C := PrimePowerShift.shifts A d
  let φ : ℤ → ℤ := fun x => a₀ - s * x
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    dsimp only [φ] at hxy
    have : s * x = s * y := by linarith
    exact mul_left_cancel₀ hs this
  have hB_eq : B = C.image φ := by
    ext z
    simp only [B, C, PrimePowerShift.shifts, φ, Finset.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨-((r ^ d : ℕ) : ℤ), ⟨r, hr, rfl⟩, by ring⟩
    · rintro ⟨x, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, by ring⟩
  let Φ : (Fin j → ℤ) → (Fin j → ℤ) := fun f i => φ (f i)
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    ext i
    exact hφ_inj (congrFun hfg i)
  have hpi_eq :
      Fintype.piFinset (fun _ : Fin j => B) = (Fintype.piFinset (fun _ : Fin j => C)).image Φ := by
    ext f
    simp only [Fintype.mem_piFinset, Finset.mem_image, hB_eq]
    constructor
    · intro hf
      choose g hg using hf
      refine ⟨g, fun i => (hg i).1, ?_⟩
      ext i
      exact (hg i).2
    · rintro ⟨g, hg, rfl⟩ i
      exact ⟨g i, hg i, rfl⟩
  unfold energy
  rw [hpi_eq]
  rw [Finset.sum_image (fun x _ y _ h => hΦ_inj h)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => hΦ_inj h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hiff : (∑ i : Fin j, Φ f i) = (∑ i : Fin j, Φ g i) ↔
      (∑ i : Fin j, f i) = (∑ i : Fin j, g i) := by
    simp only [Φ, φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum]
    constructor
    · intro h
      have h1 : s * ∑ i : Fin j, f i = s * ∑ i : Fin j, g i := by linarith
      exact mul_left_cancel₀ hs h1
    · intro h
      rw [h]
  by_cases h : (∑ i : Fin j, f i) = (∑ i : Fin j, g i)
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma card_image_affine_pow (A : Finset ℕ) (d : ℕ) (hd : 0 < d) (a₀ s : ℤ) (hs : s ≠ 0) :
    (A.image (fun r : ℕ => a₀ + s * ((r ^ d : ℕ) : ℤ))).card = A.card := by
  refine Finset.card_image_of_injective A ?_
  intro x y hxy
  have h1 : s * ((x ^ d : ℕ) : ℤ) = s * ((y ^ d : ℕ) : ℤ) := by linarith
  have h2 : ((x ^ d : ℕ) : ℤ) = ((y ^ d : ℕ) : ℤ) := mul_left_cancel₀ hs h1
  exact Nat.pow_left_injective hd.ne' (Int.ofNat_inj.mp h2)

private lemma bad_ap_pow_bound {C_mom : ℝ} (hC_mom : 1 ≤ C_mom)
    (hMom : ∀ N : ℝ, 3 ≤ N → ∀ (a step : ℤ) (L : ℕ), step ≠ 0 → 2 ≤ L →
      (∀ k : ℕ, k ∈ Finset.range L → N ≤ ((a + step * (k : ℤ) : ℤ) : ℝ) ∧ ((a + step * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) →
      ∀ B : Finset ℤ, B.Nonempty →
        (∀ n ∈ B, ∃ k : ℕ, k ∈ Finset.range L ∧ n = a + step * (k : ℤ) ∧ Even n ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n) →
        ∀ j : ℕ, 1 ≤ j →
          energy j B ≥ (B.card : ℝ) ^ (2 * j) /
            (Real.sqrt (L : ℝ) * Real.log (3 * N) * (C_mom * (Real.log (3 * N)) ^ 2) ^ j))
    {d M m : ℕ} (hd : 3 ≤ d) (hM : 3 ≤ M) (hm : 1 ≤ m)
    {N : ℝ} (hN3 : 3 ≤ N) (hNM : 3 * N ≤ (M : ℝ) ^ 3)
    {a step : ℤ} {L : ℕ} (hstep : step ≠ 0) (hL2 : 2 ≤ L) (hLm : L ≤ 2 * m ^ d)
    (hAP : ∀ k : ℕ, k ∈ Finset.range L → N ≤ ((a + step * (k : ℤ) : ℤ) : ℝ) ∧ ((a + step * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N)
    {a₀ s : ℤ} (hs : s ≠ 0) (S : Finset ℕ)
    (hS : ∀ r ∈ S, ∃ k : ℕ, k ∈ Finset.range L ∧ a₀ + s * ((r ^ d : ℕ) : ℤ) = a + step * (k : ℤ) ∧
      Even (a₀ + s * ((r ^ d : ℕ) : ℤ)) ∧
      ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = a₀ + s * ((r ^ d : ℕ) : ℤ)) :
    let j := PrimePowerShift.half d
    (S.card : ℝ) ^ (2 * j) ≤
      (2 * C_mom ^ j * 3 ^ (2 * j + 1)) * (Real.log (M : ℝ)) ^ (2 * j + 1) *
        Real.sqrt (((m ^ d : ℕ) : ℝ)) * PrimePowerShift.moment S d (2 * j) := by
  intro j
  have hj : 1 ≤ j := half_pos d hd
  by_cases hSne : S.Nonempty
  · let B := S.image (fun r : ℕ => a₀ + s * ((r ^ d : ℕ) : ℤ))
    have hBne : B.Nonempty := hSne.image _
    have hB_card : B.card = S.card := card_image_affine_pow S d (by omega) a₀ s hs
    have hB_mem : ∀ n ∈ B, ∃ k : ℕ, k ∈ Finset.range L ∧ n = a + step * (k : ℤ) ∧ Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
      exact hS r hr
    have hineq := hMom N hN3 a step L hstep hL2 hAP B hBne hB_mem j hj
    have hlog3N_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
    have hL_pos : (0 : ℝ) < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hden_pos : 0 < Real.sqrt (L : ℝ) * Real.log (3 * N) * (C_mom * (Real.log (3 * N)) ^ 2) ^ j := by
      positivity
    have hpow_le : (B.card : ℝ) ^ (2 * j) ≤
        energy j B * (Real.sqrt (L : ℝ) * Real.log (3 * N) * (C_mom * (Real.log (3 * N)) ^ 2) ^ j) :=
      (div_le_iff₀ hden_pos).mp hineq
    have hE_eq : energy j B = PrimePowerShift.moment S d (2 * j) :=
      energy_affine_eq j d (by omega) S a₀ s hs
    have hE_nn : 0 ≤ PrimePowerShift.moment S d (2 * j) := by
      rw [← hE_eq]
      unfold energy
      refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
      split_ifs <;> norm_num
    have hsqrt_le : Real.sqrt (L : ℝ) ≤ 2 * Real.sqrt (((m ^ d : ℕ) : ℝ)) := by
      have h1 : (L : ℝ) ≤ 4 * ((m ^ d : ℕ) : ℝ) := by
        have : L ≤ 4 * m ^ d := by omega
        exact_mod_cast this
      calc
        Real.sqrt (L : ℝ) ≤ Real.sqrt (4 * ((m ^ d : ℕ) : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 4 * Real.sqrt (((m ^ d : ℕ) : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (((m ^ d : ℕ) : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog_le : Real.log (3 * N) ≤ 3 * Real.log (M : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : Real.log (3 * N) ≤ Real.log ((M : ℝ) ^ 3) :=
        Real.log_le_log (by linarith) hNM
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hM_log_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have hlog_pow : Real.log (3 * N) * (C_mom * (Real.log (3 * N)) ^ 2) ^ j ≤
        C_mom ^ j * 3 ^ (2 * j + 1) * (Real.log (M : ℝ)) ^ (2 * j + 1) := by
      have h1 : Real.log (3 * N) * (C_mom * (Real.log (3 * N)) ^ 2) ^ j =
          C_mom ^ j * (Real.log (3 * N)) ^ (2 * j + 1) := by
        rw [mul_pow, ← pow_mul, pow_succ]
        ring
      rw [h1]
      have h2 : (Real.log (3 * N)) ^ (2 * j + 1) ≤ (3 * Real.log (M : ℝ)) ^ (2 * j + 1) :=
        pow_le_pow_left₀ hlog3N_pos.le hlog_le _
      rw [mul_pow] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C_mom ^ j)
      linarith
    rw [hB_card, hE_eq] at hpow_le
    calc
      (S.card : ℝ) ^ (2 * j)
        ≤ PrimePowerShift.moment S d (2 * j) *
            (Real.sqrt (L : ℝ) * (Real.log (3 * N) * (C_mom * (Real.log (3 * N)) ^ 2) ^ j)) := by
          linarith
      _ ≤ PrimePowerShift.moment S d (2 * j) *
            ((2 * Real.sqrt (((m ^ d : ℕ) : ℝ))) *
              (C_mom ^ j * 3 ^ (2 * j + 1) * (Real.log (M : ℝ)) ^ (2 * j + 1))) := by
          gcongr
      _ = (2 * C_mom ^ j * 3 ^ (2 * j + 1)) * (Real.log (M : ℝ)) ^ (2 * j + 1) *
            Real.sqrt (((m ^ d : ℕ) : ℝ)) * PrimePowerShift.moment S d (2 * j) := by ring
  · have hcard0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSne)
    rw [hcard0, Nat.cast_zero, zero_pow (by omega : 2 * j ≠ 0)]
    have hE_nn : 0 ≤ PrimePowerShift.moment S d (2 * j) := by
      unfold PrimePowerShift.moment
      rw [← energy_eq_integral j (PrimePowerShift.shifts S d)]
      unfold energy
      refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
      split_ifs <;> norm_num
    have hM_log_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    positivity

private lemma shell_count_le_rpow (d : ℕ) (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, (((d * (Nat.log 2 m + 1) : ℕ) : ℝ)) ≤ (m : ℝ) ^ η := by
  have hlog := (isLittleO_log_rpow_atTop hη).bound (show 0 < Real.log 2 / (4 * (d : ℝ)) by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog,
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ)) |>.eventually_ge_atTop (4 * (d : ℝ)),
    eventually_ge_atTop 2] with m hlm hm4 hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hlm' : Real.log (m : ℝ) ≤ (Real.log 2 / (4 * (d : ℝ))) * (m : ℝ) ^ η := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlogm_nn,
      abs_of_pos (Real.rpow_pos_of_pos hm_pos η)] using hlm
  have hnatlog : ((Nat.log 2 m : ℕ) : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
    have h2pow : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 := Real.log_le_log (by positivity) h2pow
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr h1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : (d : ℝ) * ((Nat.log 2 m : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ) ^ η := by
    have ha : (d : ℝ) * ((Nat.log 2 m : ℕ) : ℝ) ≤ (d : ℝ) * (Real.log (m : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hnatlog hd_pos.le
    have hb : (d : ℝ) * (Real.log (m : ℝ) / Real.log 2) ≤
        (d : ℝ) * (((Real.log 2 / (4 * (d : ℝ))) * (m : ℝ) ^ η) / Real.log 2) := by
      gcongr
    have hc : (d : ℝ) * (((Real.log 2 / (4 * (d : ℝ))) * (m : ℝ) ^ η) / Real.log 2) =
        (1 / 4 : ℝ) * (m : ℝ) ^ η := by
      field_simp [hlog2_pos.ne', hd_pos.ne']
    linarith
  have h2 : (d : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ) ^ η := by
    have : 4 * (d : ℝ) ≤ (m : ℝ) ^ η := hm4
    linarith
  push_cast
  linarith

end Conjectures.Goldbach.KcHigherPowersAux

theorem Conjectures.Goldbach.KcDeviationHigherPowersExistence : (by
  classical
  exact
    ∀ (d : ℕ), 3 ≤ d → let jd := min (2 ^ (d - 1)) (d * (d + 1) / 2); ∀ A : ℝ, (4 * (jd : ℝ) + 2) / (d : ℝ) < A → ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → Even M → ∃ r : ℕ, Nat.Prime r ∧ (r : ℝ) ≤ 2 * (Real.log (3 * (M : ℝ))) ^ A ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = M * r ^ d) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) - 2 * (r : ℤ) ^ d) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) + 2 * (r : ℤ) ^ d)) := by
  classical
  open Conjectures.Goldbach.KcHigherPowersAux in
  intro d hd jd A hA
  have hjd_eq : PrimePowerShift.half d = jd := half_eq_min d hd
  set j := PrimePowerShift.half d with hj_def
  have hj_pos : 1 ≤ j := half_pos d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_pos : 0 < A := by
    have : 0 < (4 * (jd : ℝ) + 2) / (d : ℝ) := by positivity
    linarith
  have hexp : (((2 * j : ℕ) : ℝ) + 1) / A < (d : ℝ) / 2 := by
    rw [div_lt_iff₀ hA_pos]
    have h1 := (div_lt_iff₀ hd_pos).mp hA
    rw [← hjd_eq] at h1
    push_cast
    linarith
  obtain ⟨C_mom, hC_mom, hMom⟩ := Conjectures.Goldbach.KcDeviationMomentInequality
  set C_big : ℝ := 2 * C_mom ^ j * 3 ^ (2 * j + 1)
  have hC_big_pos : 0 < C_big := by dsimp only [C_big]; positivity
  have hMomBound : PrimePowerShift.MomentBound d (2 * j) :=
    PrimePowerVM.moment_of_linear PrimePowerVM.linear_all d hd
  -- Budget parameters for Bad2, Bad3, and dyadic-shell Bad1
  let b : ℝ := (((2 * j : ℕ) : ℝ) + 1) / A
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have hgap : 0 < (d : ℝ) / 2 - b := sub_pos.mpr hexp
  let u : ℝ := ((d : ℝ) / 2 - b) / (((2 * j : ℕ) : ℝ) + 2)
  have hu_pos : 0 < u := div_pos hgap (by positivity)
  have he_lt : ((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b < (1 - u) * ((2 * j : ℕ) : ℝ) := by
    have hz : u * (((2 * j : ℕ) : ℝ) + 2) = (d : ℝ) / 2 - b :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  let η : ℝ := ((1 - u) * ((2 * j : ℕ) : ℝ) - (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b)) /
    (2 * ((2 * j : ℕ) : ℝ))
  have hη_pos : 0 < η := div_pos (sub_pos.mpr he_lt) (by positivity)
  have he_shell_lt : ((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b + ((2 * j : ℕ) : ℝ) * η <
      (1 - u) * ((2 * j : ℕ) : ℝ) := by
    have hmul : ((2 * j : ℕ) : ℝ) * η =
        ((1 - u) * ((2 * j : ℕ) : ℝ) - (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b)) / 2 := by
      dsimp only [η]
      have h2j_ne : (((2 * j : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp [h2j_ne]
    linarith
  obtain ⟨D_mom, hD_mom, hVM⟩ := hMomBound u hu_pos
  have hbud_single := PrimePowerShift.absorb_constants
    (C_big * (2 : ℝ) ^ b * D_mom) (by norm_num : (0 : ℝ) < 1 / 4) (2 * j) hu_pos he_lt
  have hbud_shell := PrimePowerShift.absorb_constants
    (C_big * (2 : ℝ) ^ b * D_mom) (by norm_num : (0 : ℝ) < 1 / 4) (2 * j) hu_pos he_shell_lt
  have hfilt : ∀ᶠ M : ℕ in atTop,
      16 ≤ M ∧
      2 ≤ PrimePowerShift.cut A M ∧
      2000 * 2 * (PrimePowerShift.cut A M) ^ d ≤ M ∧
      (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (PrimePowerShift.cut A M) →
        PrimePowerShift.moment S d (2 * j) ≤
          D_mom * (PrimePowerShift.cut A M : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) + u)) ∧
      (C_big * (2 : ℝ) ^ b * D_mom) *
          (PrimePowerShift.cut A M : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b) ≤
        ((1 / 4 : ℝ) * ((PrimePowerShift.primes (PrimePowerShift.cut A M)).card : ℝ)) ^ (2 * j) ∧
      (C_big * (2 : ℝ) ^ b * D_mom) *
          (PrimePowerShift.cut A M : ℝ) ^
            (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b + ((2 * j : ℕ) : ℝ) * η) ≤
        ((1 / 4 : ℝ) * ((PrimePowerShift.primes (PrimePowerShift.cut A M)).card : ℝ)) ^ (2 * j) ∧
      (((d * (Nat.log 2 (PrimePowerShift.cut A M) + 1) : ℕ) : ℝ)) ≤
        (PrimePowerShift.cut A M : ℝ) ^ η ∧
      1 ≤ (PrimePowerShift.primes (PrimePowerShift.cut A M)).card := by
    have hprime_pos : ∀ᶠ m : ℕ in atTop, 1 ≤ (PrimePowerShift.primes m).card := by
      filter_upwards [PrimePowerShift.prime_lower (show (0 : ℝ) < 1 / 2 by norm_num),
        eventually_ge_atTop 1] with m hm h1
      have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast h1) (by norm_num)
      have hcardR : (1 : ℝ) ≤ ((PrimePowerShift.primes m).card : ℝ) := hge1.trans hm
      exact_mod_cast hcardR
    filter_upwards [eventually_ge_atTop 16,
      (PrimePowerShift.cut_tend hA_pos).eventually_ge_atTop 2,
      PrimePowerShift.scale_small d hA_pos,
      (PrimePowerShift.cut_tend hA_pos).eventually hVM,
      (PrimePowerShift.cut_tend hA_pos).eventually hbud_single,
      (PrimePowerShift.cut_tend hA_pos).eventually hbud_shell,
      (PrimePowerShift.cut_tend hA_pos).eventually (shell_count_le_rpow d (by omega) hη_pos),
      (PrimePowerShift.cut_tend hA_pos).eventually hprime_pos]
      with M h16 hm2 hsc hvm hs1 hs2 hsh hp1
    exact ⟨h16, hm2, hsc.2.1, hvm, hs1, hs2, hsh, hp1⟩
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hfilt
  refine ⟨M0, ?_⟩
  intro M hM hEven
  obtain ⟨h16, hm2, hscale, hvm, hbd_single, hbd_shell, hshells_rpow, hp_ge1⟩ := hM0 M hM
  set m := PrimePowerShift.cut A M with hm_def
  set P := PrimePowerShift.primes m with hP_def
  have hm_pos : 0 < m := by omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hab : A * b = ((2 * j : ℕ) : ℝ) + 1 := by
    dsimp only [b]; field_simp [hA_pos.ne']
  have hlog_abs : (Real.log (M : ℝ)) ^ (2 * j + 1) ≤ (2 : ℝ) ^ b * (m : ℝ) ^ b :=
    PrimePowerShift.log_absorb (2 * j) hA_pos hb_nn hab (by omega) (by omega)
  let Bad1 : Finset ℕ := P.filter (fun r : ℕ => ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = M * r ^ d)
  let Bad2 : Finset ℕ := P.filter (fun r : ℕ => ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) - 2 * (r : ℤ) ^ d)
  let Bad3 : Finset ℕ := P.filter (fun r : ℕ => ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) + 2 * (r : ℤ) ^ d)
  have hP_sub : P ⊆ Finset.Icc 1 m := Finset.filter_subset _ _
  have h16R : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h16
  have hM2R : (16 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith only [h16R]
  have hM3R : (16 : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := by nlinarith only [h16R, hM2R]
  have hBad2_le : (Bad2.card : ℝ) ≤ (1 / 4 : ℝ) * (P.card : ℝ) := by
    have hBad2_sub : Bad2 ⊆ Finset.Icc 1 m := (Finset.filter_subset _ _).trans hP_sub
    have hN3 : (3 : ℝ) ≤ (M : ℝ) / 2 := by linarith only [h16R]
    have hNM : 3 * ((M : ℝ) / 2) ≤ (M : ℝ) ^ 3 := by nlinarith only [h16R, hM2R]
    have hpow_ge1 : 1 ≤ m ^ d := Nat.one_le_pow d m hm_pos
    have hAP : ∀ k ∈ Finset.range (m ^ d + 1),
        (M : ℝ) / 2 ≤ ((((M : ℤ) - 2 * ((m ^ d : ℕ) : ℤ)) + 2 * (k : ℤ) : ℤ) : ℝ) ∧
        ((((M : ℤ) - 2 * ((m ^ d : ℕ) : ℤ)) + 2 * (k : ℤ) : ℤ) : ℝ) ≤ 2 * ((M : ℝ) / 2) := by
      intro k hk
      have hkle : k ≤ m ^ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hscR : (2000 : ℝ) * 2 * ((m ^ d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hscale
      have hkR : (k : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by exact_mod_cast hkle
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast at hscR hkR ⊢
      constructor <;> linarith only [hscR, hkR, hk0]
    have hS : ∀ r ∈ Bad2, ∃ k ∈ Finset.range (m ^ d + 1),
        (M : ℤ) + (-2) * ((r ^ d : ℕ) : ℤ) = ((M : ℤ) - 2 * ((m ^ d : ℕ) : ℤ)) + 2 * (k : ℤ) ∧
        Even ((M : ℤ) + (-2) * ((r ^ d : ℕ) : ℤ)) ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) + (-2) * ((r ^ d : ℕ) : ℤ) := by
      intro r hr
      have hrI := hBad2_sub hr
      have hrle : r ^ d ≤ m ^ d := Nat.pow_le_pow_left (Finset.mem_Icc.mp hrI).2 d
      refine ⟨m ^ d - r ^ d, Finset.mem_range.mpr (by omega), ?_, ?_, ?_⟩
      · have hsub : ((m ^ d - r ^ d : ℕ) : ℤ) = ((m ^ d : ℕ) : ℤ) - ((r ^ d : ℕ) : ℤ) :=
          Int.ofNat_sub hrle
        rw [hsub]; ring
      · rcases hEven with ⟨t, ht⟩
        refine ⟨(t : ℤ) - ((r ^ d : ℕ) : ℤ), ?_⟩
        have hM_eq : (M : ℤ) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
        omega
      · intro hex
        apply (Finset.mem_filter.mp hr).2
        rcases hex with ⟨p, q, hp, hq, heq⟩
        refine ⟨p, q, hp, hq, ?_⟩
        push_cast at heq ⊢
        linarith only [heq]
    have hstep := bad_ap_pow_bound hC_mom hMom hd (by omega) hm_pos hN3 hNM
      (by norm_num) (by omega) (by omega) hAP (by norm_num) Bad2 hS
    have hprod := PrimePowerShift.product_bound d (2 * j) m b u C_big D_mom (Real.log (M : ℝ))
      (PrimePowerShift.moment Bad2 d (2 * j)) hm_pos hlogM_nn hC_big_pos.le hD_mom.le
      hlog_abs (hvm Bad2 hBad2_sub)
    exact le_of_pow_le_pow_left₀ (by omega : 2 * j ≠ 0) (by positivity)
      ((hstep.trans hprod).trans hbd_single)
  have hBad3_le : (Bad3.card : ℝ) ≤ (1 / 4 : ℝ) * (P.card : ℝ) := by
    have hBad3_sub : Bad3 ⊆ Finset.Icc 1 m := (Finset.filter_subset _ _).trans hP_sub
    have hN3 : (3 : ℝ) ≤ (M : ℝ) := by linarith only [h16R]
    have hNM : 3 * (M : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith only [h16R, hM2R]
    have hpow_ge1 : 1 ≤ m ^ d := Nat.one_le_pow d m hm_pos
    have hAP : ∀ k ∈ Finset.range (m ^ d + 1),
        (M : ℝ) ≤ ((M : ℤ) + 2 * (k : ℤ) : ℤ) ∧ (((M : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) ≤ 2 * (M : ℝ) := by
      intro k hk
      have hkle : k ≤ m ^ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hscR : (2000 : ℝ) * 2 * ((m ^ d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hscale
      have hkR : (k : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by exact_mod_cast hkle
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast at hscR hkR ⊢
      constructor <;> linarith only [hscR, hkR, hk0]
    have hS : ∀ r ∈ Bad3, ∃ k ∈ Finset.range (m ^ d + 1),
        (M : ℤ) + 2 * ((r ^ d : ℕ) : ℤ) = (M : ℤ) + 2 * (k : ℤ) ∧
        Even ((M : ℤ) + 2 * ((r ^ d : ℕ) : ℤ)) ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) + 2 * ((r ^ d : ℕ) : ℤ) := by
      intro r hr
      have hrI := hBad3_sub hr
      have hrle : r ^ d ≤ m ^ d := Nat.pow_le_pow_left (Finset.mem_Icc.mp hrI).2 d
      refine ⟨r ^ d, Finset.mem_range.mpr (by omega), rfl, ?_, ?_⟩
      · rcases hEven with ⟨t, ht⟩
        refine ⟨(t : ℤ) + ((r ^ d : ℕ) : ℤ), ?_⟩
        have hM_eq : (M : ℤ) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
        omega
      · intro hex
        apply (Finset.mem_filter.mp hr).2
        rcases hex with ⟨p, q, hp, hq, heq⟩
        refine ⟨p, q, hp, hq, ?_⟩
        push_cast at heq ⊢
        linarith only [heq]
    have hstep := bad_ap_pow_bound hC_mom hMom hd (by omega) hm_pos hN3 hNM
      (by norm_num) (by omega) (by omega) hAP (by norm_num) Bad3 hS
    have hprod := PrimePowerShift.product_bound d (2 * j) m b u C_big D_mom (Real.log (M : ℝ))
      (PrimePowerShift.moment Bad3 d (2 * j)) hm_pos hlogM_nn hC_big_pos.le hD_mom.le
      hlog_abs (hvm Bad3 hBad3_sub)
    exact le_of_pow_le_pow_left₀ (by omega : 2 * j ≠ 0) (by positivity)
      ((hstep.trans hprod).trans hbd_single)
  have hBad1_le : (Bad1.card : ℝ) ≤ (1 / 4 : ℝ) * (P.card : ℝ) := by
    let K := d * (Nat.log 2 m + 1)
    let Sh : ℕ → Finset ℕ := fun t => Bad1.filter (fun r : ℕ => 2 ^ t ≤ r ^ d ∧ r ^ d < 2 ^ (t + 1))
    have hBad1_sub : Bad1 ⊆ Finset.Icc 1 m := (Finset.filter_subset _ _).trans hP_sub
    have hcov : Bad1 ⊆ (Finset.range K).biUnion Sh := by
      intro r hr
      have hrI := hBad1_sub hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
      have hrm : r ≤ m := (Finset.mem_Icc.mp hrI).2
      have hrd_pos : 0 < r ^ d := pow_pos (by omega) d
      set t := Nat.log 2 (r ^ d)
      have ht_le : 2 ^ t ≤ r ^ d := Nat.pow_log_le_self 2 hrd_pos.ne'
      have ht_lt : r ^ d < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) (r ^ d)
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
      have hpow_lt : r ^ d < 2 ^ K := by
        calc
          r ^ d ≤ m ^ d := Nat.pow_le_pow_left hrm d
          _ < (2 ^ (Nat.log 2 m + 1)) ^ d := Nat.pow_lt_pow_left hm_lt (by omega)
          _ = 2 ^ K := by rw [← pow_mul, mul_comm]
      have ht_lt_K : t < K := by
        by_contra hge
        have h1 : 2 ^ K ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt_K,
        Finset.mem_filter.mpr ⟨hr, ht_le, ht_lt⟩⟩
    have hshell_bd : ∀ t ∈ Finset.range K,
        ((Sh t).card : ℝ) ^ (2 * j) ≤
          (C_big * (2 : ℝ) ^ b * D_mom) * (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b) := by
      intro t _
      by_cases hne : (Sh t).Nonempty
      · rcases hne with ⟨r0, hr0⟩
        have hr0_f := Finset.mem_filter.mp hr0
        have hr0_m : r0 ≤ m := (Finset.mem_Icc.mp (hBad1_sub hr0_f.1)).2
        have h2t_le_md : 2 ^ t ≤ m ^ d := hr0_f.2.1.trans (Nat.pow_le_pow_left hr0_m d)
        have hpow_ge1 : 1 ≤ m ^ d := Nat.one_le_pow d m hm_pos
        have h2t_ge1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
        have h2t_ge1R : (1 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast h2t_ge1
        have hN3 : (3 : ℝ) ≤ (M : ℝ) * ((2 ^ t : ℕ) : ℝ) := by nlinarith only [h16R, h2t_ge1R]
        have hNM : 3 * ((M : ℝ) * ((2 ^ t : ℕ) : ℝ)) ≤ (M : ℝ) ^ 3 := by
          have h1 : 2 ^ t ≤ M := h2t_le_md.trans (by omega)
          have h1R : ((2 ^ t : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
          nlinarith only [h16R, h1R, hM2R]
        have hAP : ∀ k ∈ Finset.range (2 ^ t + 1),
            (M : ℝ) * ((2 ^ t : ℕ) : ℝ) ≤ (((M : ℤ) * ((2 ^ t : ℕ) : ℤ) + (M : ℤ) * (k : ℤ) : ℤ) : ℝ) ∧
            (((M : ℤ) * ((2 ^ t : ℕ) : ℤ) + (M : ℤ) * (k : ℤ) : ℤ) : ℝ) ≤
              2 * ((M : ℝ) * ((2 ^ t : ℕ) : ℝ)) := by
          intro k hk
          have hkle : k ≤ 2 ^ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkR : (k : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast hkle
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          push_cast at hkR ⊢
          constructor <;> nlinarith only [hkR, hk0, hM_nn]
        have hS : ∀ r ∈ Sh t, ∃ k ∈ Finset.range (2 ^ t + 1),
            0 + (M : ℤ) * ((r ^ d : ℕ) : ℤ) = (M : ℤ) * ((2 ^ t : ℕ) : ℤ) + (M : ℤ) * (k : ℤ) ∧
            Even (0 + (M : ℤ) * ((r ^ d : ℕ) : ℤ)) ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
              (p : ℤ) + (q : ℤ) = 0 + (M : ℤ) * ((r ^ d : ℕ) : ℤ) := by
          intro r hr
          have hr_f := Finset.mem_filter.mp hr
          refine ⟨r ^ d - 2 ^ t, Finset.mem_range.mpr (by
            have h2s : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
            omega), ?_, ?_, ?_⟩
          · have hsub : ((r ^ d - 2 ^ t : ℕ) : ℤ) = ((r ^ d : ℕ) : ℤ) - ((2 ^ t : ℕ) : ℤ) :=
              Int.ofNat_sub hr_f.2.1
            rw [hsub]; ring
          · rcases hEven with ⟨s0, hs0⟩
            refine ⟨(s0 : ℤ) * ((r ^ d : ℕ) : ℤ), ?_⟩
            have hM_eq : (M : ℤ) = (s0 : ℤ) + (s0 : ℤ) := by exact_mod_cast hs0
            rw [hM_eq]; ring
          · intro hex
            apply (Finset.mem_filter.mp hr_f.1).2
            rcases hex with ⟨p, q, hp, hq, heq⟩
            refine ⟨p, q, hp, hq, ?_⟩
            have heq' : ((p + q : ℕ) : ℤ) = ((M * r ^ d : ℕ) : ℤ) := by
              push_cast at heq ⊢; linarith only [heq]
            exact Int.ofNat_inj.mp heq'
        have hstep := bad_ap_pow_bound hC_mom hMom hd (by omega) hm_pos hN3 hNM
          (by exact_mod_cast (show M ≠ 0 by omega)) (by omega) (by omega) hAP
          (by exact_mod_cast (show M ≠ 0 by omega)) (Sh t) hS
        have hSh_sub : Sh t ⊆ Finset.Icc 1 m := (Finset.filter_subset _ _).trans hBad1_sub
        have hprod := PrimePowerShift.product_bound d (2 * j) m b u C_big D_mom (Real.log (M : ℝ))
          (PrimePowerShift.moment (Sh t) d (2 * j)) hm_pos hlogM_nn hC_big_pos.le hD_mom.le
          hlog_abs (hvm (Sh t) hSh_sub)
        exact hstep.trans hprod
      · have h0 : (Sh t).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        rw [h0, Nat.cast_zero, zero_pow (by omega : 2 * j ≠ 0)]
        positivity
    have hmax_bd : ∀ t ∈ Finset.range K,
        ((Sh t).card : ℝ) ≤
          ((C_big * (2 : ℝ) ^ b * D_mom) *
            (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b)) ^ (1 / ((2 * j : ℕ) : ℝ)) := by
      intro t ht
      have h1 := hshell_bd t ht
      have h2j_pos : (0 : ℝ) < ((2 * j : ℕ) : ℝ) := by positivity
      have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / ((2 * j : ℕ) : ℝ))
      rwa [← Real.rpow_natCast ((Sh t).card : ℝ) (2 * j), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel h2j_pos.ne', Real.rpow_one] at hpow
    have hcard_sum : (Bad1.card : ℝ) ≤
        (K : ℝ) * ((C_big * (2 : ℝ) ^ b * D_mom) *
          (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b)) ^ (1 / ((2 * j : ℕ) : ℝ)) := by
      have h1 : Bad1.card ≤ ∑ t ∈ Finset.range K, (Sh t).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      have h1R : (Bad1.card : ℝ) ≤ ∑ t ∈ Finset.range K, ((Sh t).card : ℝ) := by exact_mod_cast h1
      calc
        (Bad1.card : ℝ) ≤ ∑ t ∈ Finset.range K, ((Sh t).card : ℝ) := h1R
        _ ≤ ∑ _t ∈ Finset.range K,
              ((C_big * (2 : ℝ) ^ b * D_mom) *
                (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b)) ^ (1 / ((2 * j : ℕ) : ℝ)) :=
          Finset.sum_le_sum hmax_bd
        _ = (K : ℝ) * ((C_big * (2 : ℝ) ^ b * D_mom) *
              (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b)) ^ (1 / ((2 * j : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcard_pow : (Bad1.card : ℝ) ^ (2 * j) ≤
        ((1 / 4 : ℝ) * (P.card : ℝ)) ^ (2 * j) := by
      have h2j_pos : (0 : ℝ) < ((2 * j : ℕ) : ℝ) := by positivity
      have hpow1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_sum (2 * j)
      rw [mul_pow] at hpow1
      have hrpow_cancel :
          (((C_big * (2 : ℝ) ^ b * D_mom) *
            (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b)) ^ (1 / ((2 * j : ℕ) : ℝ))) ^ (2 * j) =
          (C_big * (2 : ℝ) ^ b * D_mom) * (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b) := by
        rw [← Real.rpow_natCast _ (2 * j), ← Real.rpow_mul (by positivity),
          one_div_mul_cancel h2j_pos.ne', Real.rpow_one]
      rw [hrpow_cancel] at hpow1
      have hK_pow : (K : ℝ) ^ (2 * j) ≤ (m : ℝ) ^ (((2 * j : ℕ) : ℝ) * η) := by
        have h1 : (K : ℝ) ≤ (m : ℝ) ^ η := hshells_rpow
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg K) h1 (2 * j)
        rwa [← Real.rpow_natCast ((m : ℝ) ^ η) (2 * j), ← Real.rpow_mul hm_posR.le,
          mul_comm η] at h2
      have hcomb : (K : ℝ) ^ (2 * j) *
          ((C_big * (2 : ℝ) ^ b * D_mom) * (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b)) ≤
          (C_big * (2 : ℝ) ^ b * D_mom) *
            (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b + ((2 * j : ℕ) : ℝ) * η) := by
        calc
          _ ≤ (m : ℝ) ^ (((2 * j : ℕ) : ℝ) * η) *
              ((C_big * (2 : ℝ) ^ b * D_mom) * (m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b)) := by
            gcongr
          _ = (C_big * (2 : ℝ) ^ b * D_mom) *
              ((m : ℝ) ^ (((2 * j : ℕ) : ℝ) - (d : ℝ) / 2 + u + b) * (m : ℝ) ^ (((2 * j : ℕ) : ℝ) * η)) := by
            ring
          _ = _ := by rw [← Real.rpow_add hm_posR]
      exact (hpow1.trans hcomb).trans hbd_shell
    exact le_of_pow_le_pow_left₀ (by omega : 2 * j ≠ 0) (by positivity) hcard_pow
  -- Combine Bad1, Bad2, Bad3 to find a good prime r in P
  have hBad_union : ((Bad1 ∪ (Bad2 ∪ Bad3)).card : ℝ) < (P.card : ℝ) := by
    have hu1 : (Bad1 ∪ (Bad2 ∪ Bad3)).card ≤ Bad1.card + (Bad2.card + Bad3.card) := by
      have ha := Finset.card_union_le Bad1 (Bad2 ∪ Bad3)
      have hb := Finset.card_union_le Bad2 Bad3
      omega
    have hu1R : ((Bad1 ∪ (Bad2 ∪ Bad3)).card : ℝ) ≤
        (Bad1.card : ℝ) + ((Bad2.card : ℝ) + (Bad3.card : ℝ)) := by exact_mod_cast hu1
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hGood_ne : (P \ (Bad1 ∪ (Bad2 ∪ Bad3))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : P ⊆ Bad1 ∪ (Bad2 ∪ Bad3) := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (P.card : ℝ) ≤ ((Bad1 ∪ (Bad2 ∪ Bad3)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  rcases hGood_ne with ⟨r, hr⟩
  rw [Finset.mem_sdiff] at hr
  have hrP := hr.1
  have hrNot := hr.2
  have hr_prime : Nat.Prime r := (Finset.mem_filter.mp hrP).2
  have hr_le_m : r ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrP).1).2
  have hr_bound : (r : ℝ) ≤ 2 * (Real.log (3 * (M : ℝ))) ^ A := by
    have h1 : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_le_m
    have h2 : (m : ℝ) ≤ (Real.log (M : ℝ)) ^ A := Nat.floor_le (by positivity)
    have h3 : (Real.log (M : ℝ)) ^ A ≤ (Real.log (3 * (M : ℝ))) ^ A := by
      refine Real.rpow_le_rpow hlogM_nn ?_ hA_pos.le
      exact Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) (by
        have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
        linarith)
    have h4 : 0 ≤ (Real.log (3 * (M : ℝ))) ^ A := by
      have : 0 ≤ Real.log (3 * (M : ℝ)) := Real.log_nonneg (by
        have : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h16
        linarith)
      exact Real.rpow_nonneg this A
    linarith
  have hr1 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = M * r ^ d := by
    by_contra h
    exact hrNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrP, h⟩))
  have hr2 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) - 2 * (r : ℤ) ^ d := by
    by_contra h
    exact hrNot (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrP, h⟩)))
  have hr3 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) + 2 * (r : ℤ) ^ d := by
    by_contra h
    exact hrNot (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrP, h⟩)))
  exact ⟨r, hr_prime, hr_bound, hr1, hr2, hr3⟩
