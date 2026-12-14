import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFISlice
















namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectral

open Finset Filter Complex MeasureTheory
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.PolarDoubleH
open Conjectures.Goldbach.Maynard11over21.PointwiseRationalMass
open Conjectures.Goldbach.Maynard11over21.SingleLevelKloosterman
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIExp
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFISlice
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment Erdos287.DoubleHeight
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open scoped BigOperators Topology Classical ComplexConjugate SchwartzMap FourierTransform

noncomputable section



private lemma continuous_finset_sum_sp {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hadd : (fun y => ∑ i ∈ Finset.cons a s ha, f i y) = f a + fun y => ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_cons (f := fun i => f i y) ha
    rw [hadd]; exact hfa.add hfs

private lemma cont_const_mul_comp_sp (c₁ : ℂ) (c₂ : ℝ) (g : ℝ → ℂ) (hg : Continuous g) :
    Continuous (fun y : ℝ => c₁ * g (y * c₂)) := by fun_prop

private lemma integral_finset_sum_sp {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {μ : MeasureTheory.Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ y, ∑ i ∈ s, f i y ∂μ) = ∑ i ∈ s, ∫ y, f i y ∂μ := by
  suffices h : Integrable (fun y => ∑ i ∈ s, f i y) μ ∧ (∫ y, ∑ i ∈ s, f i y ∂μ) = ∑ i ∈ s, ∫ y, f i y ∂μ from h.2
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    obtain ⟨hfs, heq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hadd : (fun y => ∑ i ∈ Finset.cons a s ha, f i y) = f a + fun y => ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_cons (f := fun i => f i y) ha
    refine ⟨by rw [hadd]; exact hfa.add hfs, ?_⟩
    simp_rw [Finset.sum_cons]
    rw [MeasureTheory.integral_add hfa hfs, heq]

lemma h5TripleRoughBFISpectral_surfaceMass_congr_mod_sp {N₁ N₂ : ℕ} (h : N₁ = N₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    IntervalMean.surfaceMass hN₁ Y I a hn0 = IntervalMean.surfaceMass hN₂ Y I a hn0 := by
  subst h; rfl

lemma h5TripleRoughBFISpectral_surfaceMass_congr_coeff_sp {N : ℕ} (hN : 0 < N) (Y : ℝ) (I : Finset ℤ)
    (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hab : ∀ n ∈ I, a n = b n) :
    IntervalMean.surfaceMass hN Y I a hn0 = IntervalMean.surfaceMass hN Y I b hn0 := by
  have hvec : Erdos287.SpectralProbe.bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0 =
      Erdos287.SpectralProbe.bandCoefficientVector hN (1 / 4) I (fun n => star (b n)) hn0 := by
    unfold Erdos287.SpectralProbe.bandCoefficientVector
    exact Finset.sum_congr rfl fun n _ => by simp only [hab n.val n.property]
  unfold IntervalMean.surfaceMass
  rw [hvec]


theorem fixed_surface_mass_l_twist_varS {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (same : Bool) (r₂ S : ι → ℕ)
    (hr₂ : ∀ i ∈ Idx, 0 < r₂ i) (hS : ∀ i ∈ Idx, 0 < S i)
    (a : ι → ℕ → ℂ) {P M_lev E_A : ℝ} (hP : 0 < P) (hM_lev : 0 < M_lev)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S i : ℕ) : ℝ))
    (hEA_sum : (∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P, ‖a i m‖ ^ 2) ≤ E_A) (τ : ℝ) :
    (∑ i ∈ Idx.attach,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
        (max 1 (((r₂ i.val * S i.val : ℕ) : ℝ) / P))
        (natCarrier (DIMellin.frequencyWindow P))
        (fun n => if same
          then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
          else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
        (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))) ≤
      (1 + |τ|) ^ 2 * (100000000 * (1 + P / M_lev) * E_A) := by
  have hper : ∀ i : Idx,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
        (max 1 (((r₂ i.val * S i.val : ℕ) : ℝ) / P))
        (natCarrier (DIMellin.frequencyWindow P))
        (fun n => if same
          then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
          else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
        (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) ≤
      100000000 * (1 + P / M_lev) * (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) := by
    intro i
    have hfix := CorrectedBound.fixed_surface_mass_bound
      (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
      (natCarrier (DIMellin.frequencyWindow P))
      (fun n => if same
        then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
        else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
      hP (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))
      (fun n hn => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        simpa using (frequencyWindow_bounds hP.le hm).2)
    have hnorm_eq : (∑ n ∈ natCarrier (DIMellin.frequencyWindow P),
          ‖if same
            then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
            else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n)‖ ^ 2) =
        ∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2 := by
      unfold natCarrier
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun m _ => ?_
      cases same <;> simp only [Bool.false_eq_true, ↓reduceIte, norm_star, natCoefficient, norm_mul,
        geometricMellinPhase_norm, mul_one] <;> rfl
    rw [hnorm_eq] at hfix
    refine hfix.trans ?_
    have hlev : 1 + P / ((r₂ i.val * S i.val : ℕ) : ℝ) ≤ 1 + P / M_lev := add_le_add le_rfl (div_le_div_of_nonneg_left hP.le hM_lev (hmod_lo i.val i.property))

    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev (by norm_num))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htau1 : (1 : ℝ) ≤ (1 + |τ|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg τ])
  calc (∑ i ∈ Idx.attach, _)
      ≤ ∑ i ∈ Idx.attach, 100000000 * (1 + P / M_lev) * (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = 100000000 * (1 + P / M_lev) * ∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P, ‖a i m‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_attach Idx (fun i => ∑ m ∈ DIMellin.frequencyWindow P, ‖a i m‖ ^ 2)]
    _ ≤ 100000000 * (1 + P / M_lev) * E_A := mul_le_mul_of_nonneg_left hEA_sum (by positivity)
    _ ≤ (1 + |τ|) ^ 2 * (100000000 * (1 + P / M_lev) * E_A) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity)
          ((Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hEA_sum)) htau1


theorem fixed_surface_mass_m_twist_varS {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (r₂ S : ι → ℕ)
    (hr₂ : ∀ i ∈ Idx, 0 < r₂ i) (hS : ∀ i ∈ Idx, 0 < S i)
    (b : ι → ℕ → ℂ) {Q M_lev E_B : ℝ} (hQ : 0 < Q) (hM_lev : 0 < M_lev)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S i : ℕ) : ℝ))
    (hEB_sum : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2) ≤ E_B) (τ : ℝ) :
    (∑ i ∈ Idx.attach,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
        (max 1 (((r₂ i.val * S i.val : ℕ) : ℝ) / Q))
        (natCarrier (DIMellin.frequencyWindow Q))
        (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
      (1 + |τ|) ^ 6 * (100000000 * (1 + Q / M_lev) * E_B) := by
  have hper : ∀ i : Idx,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
        (max 1 (((r₂ i.val * S i.val : ℕ) : ℝ) / Q))
        (natCarrier (DIMellin.frequencyWindow Q))
        (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
      100000000 * (1 + Q / M_lev) * (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) := by
    intro i
    have hfix := CorrectedBound.fixed_surface_mass_bound
      (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
      (natCarrier (DIMellin.frequencyWindow Q))
      (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
      hQ (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
      (fun n hn => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        simpa using (frequencyWindow_bounds hQ.le hm).2)
    have hnorm_eq : (∑ n ∈ natCarrier (DIMellin.frequencyWindow Q),
          ‖conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n)‖ ^ 2) =
        ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2 := by
      unfold natCarrier
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [natCoefficient, RCLike.norm_conj, norm_mul, geometricMellinPhase_norm, mul_one]; rfl
    rw [hnorm_eq] at hfix
    refine hfix.trans ?_
    have hlev : 1 + Q / ((r₂ i.val * S i.val : ℕ) : ℝ) ≤ 1 + Q / M_lev := add_le_add le_rfl (div_le_div_of_nonneg_left hQ.le hM_lev (hmod_lo i.val i.property))

    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev (by norm_num))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htau1 : (1 : ℝ) ≤ (1 + |τ|) ^ 6 := one_le_pow₀ (by linarith [abs_nonneg τ])
  calc (∑ i ∈ Idx.attach, _)
      ≤ ∑ i ∈ Idx.attach, 100000000 * (1 + Q / M_lev) * (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = 100000000 * (1 + Q / M_lev) * ∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_attach Idx (fun i => ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2)]
    _ ≤ 100000000 * (1 + Q / M_lev) * E_B := mul_le_mul_of_nonneg_left hEB_sum (by positivity)
    _ ≤ (1 + |τ|) ^ 6 * (100000000 * (1 + Q / M_lev) * E_B) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity)
          ((Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hEB_sum)) htau1


theorem polar_double_H_m_twist_varS {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) {a : ℕ} (r₂ S : ι → ℕ)
    (hr₂ : ∀ i ∈ Idx, 0 < r₂ i) (hS : ∀ i ∈ Idx, 0 < S i)
    {G L H P_m D_p T Y_pol α β A_p B_p M_fib : ℝ}
    {V : Finset Triple} {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P_m D_p T V)
    (hY : 1 ≤ Y_pol) (hy : (a : ℝ) * Y_pol ≤ G * L * H) (hDH : 10 ^ 8 * P_m * H / L ≤ D_p)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P_m)
    (hA : 1 ≤ A_p) (hφ : ShortWeight s H α A_p B_p φ) (hψ : ShortWeight t H β A_p B_p ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h / H)‖ ≤ B_p) (hbψ : ∀ k ∈ t, ‖ψ (k / H)‖ ≤ B_p)
    (hzero : ψ 0 = 0)
    (π : ι → Triple) (hπ_mem : ∀ i ∈ Idx, π i ∈ V)
    (hπ_lev : ∀ i ∈ Idx, r₂ i * S i = level (π i))
    (hM_fib : 0 ≤ M_fib)
    (hfib_card : ∀ p ∈ V, ((Idx.filter (fun i => π i = p)).card : ℝ) ≤ M_fib) (τ : ℝ) :
    (∑ i ∈ Idx.attach,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property)) Y_pol
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
        (fun n => conj (natCoefficient (fun m =>
          polarColumn a s t (π i.val).2.1 (π i.val).2.2 H ((a : ℝ) * P_m) α β φ ψ m *
            geometricMellinPhase (τ / 2) ((m : ℝ) / ((a : ℝ) * P_m))) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
      (1 + |τ|) ^ 6 * (M_fib * columnBudget G L H P_m D_p A_p B_p T Y_pol) := by
  have hpol := polar_double_H_surfaceMass_twist b hY hy hDH hHL hPL hA hφ hψ hbφ hbψ hzero
    (Complex.I * (τ : ℂ))
  have htwist_cost : MellinBudget.distributionTwistCost (Complex.I * (τ : ℂ)) ^ 2 = (1 + |τ|) ^ 6 := by
    unfold MellinBudget.distributionTwistCost; simp; ring
  let F : Triple → ℝ := fun p =>
    if hp : p ∈ V then
      IntervalMean.surfaceMass (b.modulus_pos hp) Y_pol
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
        (fun n => conj (twistedColumn a s t p.2.1 p.2.2 H P_m α β φ ψ (Complex.I * (τ : ℂ)) 1 n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
    else 0
  have hF_nn : ∀ p : Triple, 0 ≤ F p := fun p => by
    dsimp only [F]; split_ifs with hp
    · exact IntervalMean.surfaceMass_nonneg (b.modulus_pos hp) (zero_le_one.trans hY) _ _ _
    · exact le_rfl
  have hpt : ∀ i : Idx,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property)) Y_pol
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
        (fun n => conj (natCoefficient (fun m =>
          polarColumn a s t (π i.val).2.1 (π i.val).2.2 H ((a : ℝ) * P_m) α β φ ψ m *
            geometricMellinPhase (τ / 2) ((m : ℝ) / ((a : ℝ) * P_m))) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) =
      F (π i.val) := by
    intro i
    have hmem := hπ_mem i.val i.property
    dsimp only [F]; simp only [hmem, ↓reduceDIte]
    rw [h5TripleRoughBFISpectral_surfaceMass_congr_mod_sp (hπ_lev i.val i.property) _ (b.modulus_pos hmem)]
    exact h5TripleRoughBFISpectral_surfaceMass_congr_coeff_sp (b.modulus_pos hmem) Y_pol
      (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m))) _ _
      (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
      (fun n _ => by unfold twistedColumn; simp [mul_one])
  have hfib_sum : (∑ i ∈ Idx.attach, F (π i.val)) =
      ∑ p ∈ V, ((Idx.filter (fun i => π i = p)).card : ℝ) * F p := by
    rw [Finset.sum_attach Idx (fun i => F (π i))]
    rw [← Finset.sum_fiberwise_of_maps_to hπ_mem (fun i => F (π i))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  calc (∑ i ∈ Idx.attach, _)
      = ∑ i ∈ Idx.attach, F (π i.val) := Finset.sum_congr rfl fun i _ => hpt i
    _ = ∑ p ∈ V, ((Idx.filter (fun i => π i = p)).card : ℝ) * F p := hfib_sum
    _ ≤ ∑ p ∈ V, M_fib * F p := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hfib_card p hp) (hF_nn p)
    _ = M_fib * ∑ p ∈ V.attach,
          IntervalMean.surfaceMass (b.modulus_pos p.property) Y_pol
            (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
            (fun n => conj (twistedColumn a s t p.val.2.1 p.val.2.2 H P_m α β φ ψ (Complex.I * (τ : ℂ)) 1 n))
            (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) := by
        rw [← Finset.mul_sum, ← Finset.sum_attach V F]
        congr 1; refine Finset.sum_congr rfl fun p _ => by dsimp only [F]; simp only [p.property, ↓reduceDIte]
    _ ≤ M_fib * (MellinBudget.distributionTwistCost (Complex.I * (τ : ℂ)) ^ 2 *
          columnBudget G L H P_m D_p A_p B_p T Y_pol) :=
        mul_le_mul_of_nonneg_left hpol hM_fib
    _ = (1 + |τ|) ^ 6 * (M_fib * columnBudget G L H P_m D_p A_p B_p T Y_pol) := by
        rw [htwist_cost]; ring



theorem stageB_family_spectral_bound_varS {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (σ_pos ρ_pos : Bool)
    (S B μ r₂ : ι → ℕ)
    (hS : ∀ i ∈ Idx, 0 < S i) (hB : ∀ i ∈ Idx, 0 < B i)
    (hr₂ : ∀ i ∈ Idx, 1 < r₂ i) (hcop_rS : ∀ i ∈ Idx, (r₂ i).Coprime (S i))
    (w_lbl : ι → ℂ) (g_m : ι → ℕ → ℂ)
    {C D P Q B_min M_w C_scale Y_max G M_lev E_A E_B E_M1 E_M2 : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q)
    (hB_min : 0 < B_min) (hM_w : 0 ≤ M_w)
    (hC_scale : 0 ≤ C_scale) (hY_max : 1 ≤ Y_max) (hG : 1 ≤ G) (hM_lev : 0 < M_lev)
    (hE_A : 0 ≤ E_A) (hE_B : 0 ≤ E_B) (hE_M1 : 0 ≤ E_M1) (hE_M2 : 0 ≤ E_M2)
    (hB_lo : ∀ i ∈ Idx, B_min ≤ (B i : ℝ))
    (hw_hi : ∀ i ∈ Idx, ‖w_lbl i‖ ≤ M_w)
    (Z₁ Z₂ : ι → ℝ) (hZ₁ : ∀ i ∈ Idx, 0 < Z₁ i) (hZ₂ : ∀ i ∈ Idx, 0 < Z₂ i)
    (hY_lo : ∀ i ∈ Idx, 100 * Real.exp 6 ≤ spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q)
    (hY_hi : ∀ i ∈ Idx, spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q ≤ Y_max)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S i : ℕ) : ℝ))
    (hC_hi : ∀ i ∈ Idx, Real.sqrt (r₂ i : ℝ) * (S i : ℝ) * (C / (S i : ℝ)) ≤ C_scale)
    (hscale : ∀ i ∈ Idx, spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q ^ 2 ≤ G ^ 4 * (Z₁ i * Z₂ i))
    (hEA_sum : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10,
      (∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P,
        ‖Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
          (((μ i : ℝ) / (B i : ℝ)) - D * y / ((B i : ℝ) * C)))‖ ^ 2) ≤ E_A)
    (hEB_sum : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖g_m i n‖ ^ 2) ≤ E_B)
    (hM1_sum : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10, ∀ τ : ℝ,
      (∑ i ∈ Idx.attach,
        IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property))
          (Z₁ i.val) (natCarrier (DIMellin.frequencyWindow P))
          (fun n => if (σ_pos == ρ_pos)
            then natCoefficient (fun m =>
              Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((μ i.val : ℝ) / (B i.val : ℝ)) - D * y / ((B i.val : ℝ) * C))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
            else star (natCoefficient (fun m =>
              Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((μ i.val : ℝ) / (B i.val : ℝ)) - D * y / ((B i.val : ℝ) * C))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
          (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))) ≤
        (1 + |τ|) ^ 2 * E_M1)
    (hM2_sum : ∀ τ : ℝ,
      (∑ i ∈ Idx.attach,
        IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property))
          (Z₂ i.val) (natCarrier (DIMellin.frequencyWindow Q))
          (fun n => conj (natCoefficient (fun m => g_m i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
          (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
        (1 + |τ|) ^ 6 * E_M2) :
    ‖∑ i ∈ Idx, w_lbl i * stageBSlicedSum σ_pos ρ_pos (S i) C D P Q (B i) (μ i) (r₂ i) (g_m i)‖ ≤
      (40 * M_w * D / (B_min * C)) *
        ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
          (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
           G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
               Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))) := by
  set same := (σ_pos == ρ_pos)
  have hCc : ∀ i ∈ Idx, 0 < C / (S i : ℝ) := fun i hi => div_pos hC (Nat.cast_pos.mpr (hS i hi))
  let a_fn (i : ι) (y : ℝ) (p : ℕ) : ℂ :=
    Additive.phase ((if σ_pos then (p : ℝ) else -(p : ℝ)) *
      (((μ i : ℝ) / (B i : ℝ)) - D * y / ((B i : ℝ) * C)))
  let F_i (i : Idx) (y : ℝ) : ℂ :=
    w_lbl i.val * ((4 * D / ((B i.val : ℝ) * C) : ℝ) : ℂ) *
      smoothKloostermanSum same (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property)
        hP hQ (hCc i.val i.property) y (a_fn i.val y) (g_m i.val)
  have hrew : (∑ i ∈ Idx, w_lbl i * stageBSlicedSum σ_pos ρ_pos (S i) C D P Q (B i) (μ i) (r₂ i) (g_m i)) =
      ∑ i ∈ Idx.attach, ∫ y in Set.Icc ((1 : ℝ) / 10) 10, F_i i y := by
    rw [← Finset.sum_attach Idx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stageBSlicedSum_eq_integral_smoothKloosterman σ_pos ρ_pos (hS i.val i.property) (hB i.val i.property)
      (zero_lt_one.trans (hr₂ i.val i.property)) (hcop_rS i.val i.property) hC hD hP hQ (g_m i.val)]
    rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
  have hcont_F : ∀ i : Idx, Continuous (F_i i) := by
    intro i
    dsimp only [F_i]
    refine continuous_const.mul ?_
    unfold smoothKloostermanSum
    refine continuous_finset_sum_sp _ _ fun m _ => continuous_finset_sum_sp _ _ fun n _ => ?_
    have hca : Continuous (fun y : ℝ => a_fn i.val y m.val) := by
      dsimp only [a_fn]; unfold Additive.phase; fun_prop
    have hYi : 0 < spectralHeight (r₂ i.val) (S i.val) (C / (S i.val : ℝ)) P Q := by
      have hr2i : (0 : ℝ) < (r₂ i.val : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (hr₂ i.val i.property))
      have hSi : (0 : ℝ) < (S i.val : ℝ) := Nat.cast_pos.mpr (hS i.val i.property)
      have hCci := hCc i.val i.property
      unfold spectralHeight; positivity
    have hΦ_cont : Continuous (fun t : ℝ => (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ) t) :=
      (DICutoff.schwartzPhi DICutoff.order).continuous
    have hcsum : Continuous (fun y : ℝ =>
        ∑ q ∈ mixedPhysicalModuli (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property) (n := (n.val : ℤ))
          (m := if same then (m.val : ℤ) else -(m.val : ℤ))
          (by exact_mod_cast (frequencyWindow_pos n.property).ne')
          (by have hm0 := frequencyWindow_pos m.property; cases same <;> simp [hm0.ne'])
          (div_pos (Real.exp_pos (-10)) hYi),
          star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
            ((C / (S i.val : ℝ) / (q.val : ℝ) : ℝ) : ℂ) *
            DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / (C / (S i.val : ℝ))) *
            DICutoff.schwartzPhi DICutoff.order (y * ((q.val : ℝ) / (C / (S i.val : ℝ))))) :=
      continuous_finset_sum_sp _ _ fun q _ =>
        cont_const_mul_comp_sp _ _ (fun t : ℝ => (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ) t) hΦ_cont
    exact (hca.mul continuous_const).mul hcsum
  have hint_F : ∀ i ∈ Idx.attach, IntegrableOn (F_i i) (Set.Icc ((1 : ℝ) / 10) 10) := fun i _ =>
    (hcont_F i).continuousOn.integrableOn_Icc
  set B_spec : ℝ :=
    (10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
      (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
       G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
           Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))
  have hB_spec_nn : 0 ≤ B_spec := by
    have hlogY : 0 ≤ 1 + Real.log (2 * Y_max) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y_max by linarith)]
    have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
    dsimp only [B_spec]; positivity
  have hpt_y : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10,
      ‖∑ i ∈ Idx.attach, F_i i y‖ ≤ (4 * M_w * D / (B_min * C)) * B_spec := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have hfam := family_smooth_kloosterman_bound Idx same r₂ S hr₂ hS
      hcop_rS (fun i => C / (S i : ℝ)) hCc (fun i => a_fn i y) g_m
      hP hQ hy_pos hC_scale hY_max hG hM_lev hE_A hE_B hE_M1 hE_M2
      Z₁ Z₂ hZ₁ hZ₂ hY_lo hY_hi hmod_lo hC_hi hscale (hEA_sum y hy) hEB_sum
      (hM1_sum y hy) hM2_sum
    calc ‖∑ i ∈ Idx.attach, F_i i y‖
        ≤ ∑ i ∈ Idx.attach, ‖F_i i y‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Idx.attach, (4 * M_w * D / (B_min * C)) *
            ‖smoothKloostermanSum same (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property)
              hP hQ (hCc i.val i.property) y (a_fn i.val y) (g_m i.val)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [F_i]
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hC.le))]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hB_le : 4 * D / ((B i.val : ℝ) * C) ≤ 4 * D / (B_min * C) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hB_min hC)
              (mul_le_mul_of_nonneg_right (hB_lo i.val i.property) hC.le)
          calc ‖w_lbl i.val‖ * (4 * D / ((B i.val : ℝ) * C))
              ≤ M_w * (4 * D / (B_min * C)) :=
                mul_le_mul (hw_hi i.val i.property) hB_le (div_nonneg (by positivity) (by positivity)) hM_w
            _ = 4 * M_w * D / (B_min * C) := by ring
      _ = (4 * M_w * D / (B_min * C)) * ∑ i ∈ Idx.attach,
            ‖smoothKloostermanSum same (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property)
              hP hQ (hCc i.val i.property) y (a_fn i.val y) (g_m i.val)‖ := by rw [← Finset.mul_sum]
      _ ≤ (4 * M_w * D / (B_min * C)) * B_spec := mul_le_mul_of_nonneg_left hfam (by positivity)
  rw [hrew, ← integral_finset_sum_sp _ _ hint_F]
  have hint_norm : IntegrableOn (fun y => ‖∑ i ∈ Idx.attach, F_i i y‖) (Set.Icc ((1 : ℝ) / 10) 10) :=
    ((continuous_finset_sum_sp _ _ fun i _ => hcont_F i).norm).continuousOn.integrableOn_Icc
  have hvol : volume.real (Set.Icc ((1 : ℝ) / 10) 10) ≤ 10 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  calc ‖∫ y in Set.Icc ((1 : ℝ) / 10) 10, ∑ i ∈ Idx.attach, F_i i y‖
      ≤ ∫ y in Set.Icc ((1 : ℝ) / 10) 10, ‖∑ i ∈ Idx.attach, F_i i y‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _y in Set.Icc ((1 : ℝ) / 10) 10, ((4 * M_w * D / (B_min * C)) * B_spec) :=
        MeasureTheory.setIntegral_mono_on hint_norm (integrableOn_const (by simp)) measurableSet_Icc hpt_y
    _ = volume.real (Set.Icc ((1 : ℝ) / 10) 10) * ((4 * M_w * D / (B_min * C)) * B_spec) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ ≤ 10 * ((4 * M_w * D / (B_min * C)) * B_spec) :=
        mul_le_mul_of_nonneg_right hvol (mul_nonneg (by positivity) hB_spec_nn)
    _ = (40 * M_w * D / (B_min * C)) * B_spec := by ring



lemma rpow_log_div {x y : ℝ} (hx : 1 < x) (hy : 0 < y) :
    x ^ (Real.log y / Real.log x) = y := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hlx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.rpow_def_of_pos hxpos, mul_div_cancel₀ _ hlx, Real.exp_log hy]

lemma log_le_rpow_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ∀ y : ℝ, 1 ≤ y → 1 + Real.log y ≤ (1 + 1 / δ) * y ^ δ := by
  intro y hy
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have h1 := Real.add_one_le_exp (δ * Real.log y)
  have hexp : Real.exp (δ * Real.log y) = y ^ δ := by
    rw [Real.rpow_def_of_pos hypos, mul_comm]
  rw [hexp] at h1
  have hlog : Real.log y ≤ (1 / δ) * y ^ δ := by
    have : δ * Real.log y ≤ y ^ δ := by linarith
    calc Real.log y = (1 / δ) * (δ * Real.log y) := by field_simp
      _ ≤ (1 / δ) * y ^ δ := mul_le_mul_of_nonneg_left this (by positivity)
  have hy1 : (1 : ℝ) ≤ y ^ δ := Real.one_le_rpow hy hδ.le
  nlinarith


lemma offDiagGm_eq_zero_of_large_Pm {a : ℤ} (ha : a ≠ 0) (ρ_pos : Bool) {H_cur : ℕ}
    (ω : ℝ) {P_m : ℝ} (hPm : 0 < P_m) {u v : ℕ}
    (hbig : 2 * (H_cur : ℝ) * max (u : ℝ) (v : ℝ) ≤ P_m) (n : ℕ) :
    offDiagGm a ρ_pos H_cur ω P_m u v n = 0 := by
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  by_cases hdvd : a.natAbs ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hkill : ∀ (u0 v0 : ℕ) (α0 β0 : ℝ), (u0 : ℝ) ≤ max (u : ℝ) (v : ℝ) →
        polarColumn a.natAbs (positiveFreq H_cur) (positiveFreq H_cur)
          u0 v0 (H_cur : ℝ) ((a.natAbs : ℝ) * P_m) α0 β0 positiveBand positiveBand (a.natAbs * k) = 0 := by
      intro u0 v0 α0 β0 hu0
      rw [polarColumn_at_mul ha_pos]
      by_cases hk : (k : ℝ) ≤ P_m
      · rw [χ_zero_left ((div_le_one hPm).mpr hk), Complex.ofReal_zero, zero_mul]
      · push Not at hk
        suffices hp : packet (positiveFreq H_cur) (positiveFreq H_cur) u0 v0 (H_cur : ℝ)
            α0 β0 positiveBand positiveBand (k : ℤ) = 0 by rw [hp, mul_zero]
        unfold packet step
        refine Finset.sum_eq_zero fun h₁ hh1 => Finset.sum_eq_zero fun h₂ hh2 => ?_
        have h1 := Finset.mem_Icc.mp hh1
        have h2 := Finset.mem_Icc.mp hh2
        have hlt : ((u0 : ℤ) * h₁ - (v0 : ℤ) * h₂ : ℝ) < (k : ℝ) := by
          have hh1R : (h₁ : ℝ) ≤ 2 * (H_cur : ℝ) := by exact_mod_cast h1.2
          have hh2R : (0 : ℝ) ≤ (h₂ : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ h₂ by omega)
          have h1' : (u0 : ℝ) * (h₁ : ℝ) ≤ 2 * (H_cur : ℝ) * max (u : ℝ) (v : ℝ) := by
            have := mul_le_mul hu0 hh1R (by exact_mod_cast (show (0 : ℤ) ≤ h₁ by omega))
              (le_trans (Nat.cast_nonneg u) (le_max_left _ _))
            linarith
          have h2' : 0 ≤ (v0 : ℝ) * (h₂ : ℝ) := mul_nonneg (Nat.cast_nonneg _) hh2R
          push_cast; linarith
        have hne : (u0 : ℤ) * h₁ - (v0 : ℤ) * h₂ ≠ (k : ℤ) := by
          intro heq
          have hR : ((u0 : ℤ) * h₁ - (v0 : ℤ) * h₂ : ℝ) = (k : ℝ) := by exact_mod_cast heq
          linarith
        exact ite_eq_right_iff.mpr fun h => absurd h hne
    unfold offDiagGm; split_ifs
    · exact hkill u v ω (-ω) (le_max_left _ _)
    · exact hkill v u (-ω) ω (le_max_right _ _)
  · unfold offDiagGm; split_ifs <;> exact polarColumn_of_not_dvd hdvd _ _ _ _ _ _ _ _ _ _

lemma stageBSlicedSum_eq_zero_of_zero_gm (σ_pos ρ_pos : Bool) (S : ℕ) (C D P Q : ℝ)
    (B μ r₂ : ℕ) (g_m : ℕ → ℂ) (hg : ∀ n, g_m n = 0) :
    stageBSlicedSum σ_pos ρ_pos S C D P Q B μ r₂ g_m = 0 := by
  unfold stageBSlicedSum
  refine Finset.sum_eq_zero fun c' _ => ?_
  dsimp only
  simp [hg]



structure LargeCtx (a a' : ℤ) (ε c₁ c₂ x Q K L M E T : ℝ) (R_cur H_cur : ℕ) (ω : ℝ) : Prop where
  ha : a ≠ 0
  ha' : a' ≠ 0
  ha'_le : a'.natAbs ≤ a.natAbs
  hε : 0 < ε
  hε_le : ε ≤ 1 / 1000
  hc₁ : 0 < c₁
  hc₁₂ : c₁ ≤ c₂
  hx : 16 ≤ x
  hKLM_lo : c₁ * x ≤ K * L * M
  hKLM_hi : K * L * M ≤ c₂ * x
  hK : x ^ ε ≤ K
  hL : x ^ ε ≤ L
  hM : x ^ ε ≤ M
  hQ_lo : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q
  hQ_hi : Q ≤ x ^ ((11 : ℝ) / 21)
  hQKL : Q * x ^ ε ≤ K * L
  hLK : L ≤ K
  hbranch :
    (K * L ≤ x ^ ((4 : ℝ) / 7 - ε) ∧ K ≤ (K * L) ^ ((3 : ℝ) / 4)) ∨
    (x ^ ((1 : ℝ) / 7) ≤ L ∧ K ≤ x ^ ((3 : ℝ) / 7 + ε) ∧
     K * L ≤ x ^ ((3 : ℝ) / 5 + ε) ∧ K * L ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 2 * ε))
  hE_eq : E = max 1 (K ^ 2 * L / x ^ (1 - ε / 2))
  hR1 : 1 ≤ R_cur
  hR_hi : (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * K * L / (Q * E)
  hH1 : 1 ≤ H_cur
  hH_hi : (H_cur : ℝ) ≤ 2 * (Q / M) * x ^ (ε / 100)
  hω : |ω| ≤ 5 * M / Q
  hT1 : 1 ≤ T
  htau : ∀ n : ℕ, (n : ℝ) ≤ x ^ (40 : ℝ) → (n.divisors.card : ℝ) ≤ T
  hx_c2 : max 1 c₂ ≤ x ^ (ε / 1000)
  hx_c1 : max 1 (1 / c₁) ≤ x ^ (ε / 1000)
  hx_a : 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) ≤ x ^ (ε / 2000)
  hx_Y : 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) ≤ x ^ ((2 : ℝ) / 5)
  hx_box : (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 ≤ x ^ (4 : ℝ)

lemma LargeCtx.x_gt_one {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : 1 < x := by linarith [C.hx]

lemma LargeCtx.K1 {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : 1 ≤ K :=
  (Real.one_le_rpow C.x_gt_one.le C.hε.le).trans C.hK

lemma LargeCtx.L1 {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : 1 ≤ L :=
  (Real.one_le_rpow C.x_gt_one.le C.hε.le).trans C.hL

lemma LargeCtx.M1 {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : 1 ≤ M :=
  (Real.one_le_rpow C.x_gt_one.le C.hε.le).trans C.hM

lemma LargeCtx.E1 {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : 1 ≤ E := by
  rw [C.hE_eq]; exact le_max_left _ _

lemma LargeCtx.Q_pos {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : 0 < Q :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans C.x_gt_one) _) C.hQ_lo


theorem LargeCtx.toLogRegime {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) :
    LogRegime ε (Real.log Q / Real.log x) (Real.log K / Real.log x)
      (Real.log L / Real.log x) (Real.log E / Real.log x)
      (Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x) := by
  have hx1 : 1 < x := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one C.M1
  have hQpos : 0 < Q := C.Q_pos
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
  have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
  have hlog_le : ∀ {u v : ℝ}, 0 < u → u ≤ v → Real.log u / Real.log x ≤ Real.log v / Real.log x :=
    fun hu huv => div_le_div_of_nonneg_right (Real.log_le_log hu huv) hlx.le
  have hlog_rpow : ∀ t : ℝ, Real.log (x ^ t) / Real.log x = t := fun t => by
    rw [Real.log_rpow hxpos]; field_simp [hlx.ne']
  have hlog_mul : ∀ {u v : ℝ}, 0 < u → 0 < v →
      Real.log (u * v) / Real.log x = Real.log u / Real.log x + Real.log v / Real.log x := fun hu hv => by
    rw [Real.log_mul hu.ne' hv.ne', add_div]
  have hlog_div : ∀ {u v : ℝ}, 0 < u → 0 < v →
      Real.log (u / v) / Real.log x = Real.log u / Real.log x - Real.log v / Real.log x := fun hu hv => by
    rw [Real.log_div hu.ne' hv.ne', sub_div]
  refine ⟨C.hε, C.hε_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hlog_rpow] using hlog_le (Real.rpow_pos_of_pos hxpos _) C.hQ_lo
  · simpa [hlog_rpow] using hlog_le hQpos C.hQ_hi
  · simpa [hlog_rpow] using hlog_le (Real.rpow_pos_of_pos hxpos _) C.hL
  · exact hlog_le hLpos C.hLK
  · have h1 := hlog_le (mul_pos hQpos (Real.rpow_pos_of_pos hxpos _)) C.hQKL
    rwa [hlog_mul hQpos (Real.rpow_pos_of_pos hxpos _), hlog_rpow, hlog_mul hKpos hLpos] at h1
  · rw [C.hE_eq]
    rcases le_total (1 : ℝ) (K ^ 2 * L / x ^ (1 - ε / 2)) with hle | hge
    · rw [max_eq_right hle, hlog_div (by positivity) (Real.rpow_pos_of_pos hxpos _),
        hlog_mul (by positivity) hLpos, Real.log_pow, hlog_rpow, Nat.cast_ofNat, mul_div_assoc]
      have h0 : 0 ≤ 2 * (Real.log K / Real.log x) + Real.log L / Real.log x - (1 - ε / 2) := by
        have h1 := hlog_le zero_lt_one hle
        rw [Real.log_one, zero_div, hlog_div (by positivity) (Real.rpow_pos_of_pos hxpos _),
          hlog_mul (by positivity) hLpos, Real.log_pow, hlog_rpow, Nat.cast_ofNat, mul_div_assoc] at h1
        exact h1
      exact (max_eq_right h0).symm
    · rw [max_eq_left hge, Real.log_one, zero_div]
      have h0 : 2 * (Real.log K / Real.log x) + Real.log L / Real.log x - (1 - ε / 2) ≤ 0 := by
        have h1 := hlog_le (by positivity) hge
        rw [Real.log_one, zero_div, hlog_div (by positivity) (Real.rpow_pos_of_pos hxpos _),
          hlog_mul (by positivity) hLpos, Real.log_pow, hlog_rpow, Nat.cast_ofNat, mul_div_assoc] at h1
        exact h1
      exact (max_eq_left h0).symm
  · exact div_nonneg (Real.log_nonneg (by nlinarith)) hlx.le
  · have hc1 := C.hc₁
    have hM_lo : c₁ * x / (K * L) ≤ M := (div_le_iff₀ (mul_pos hKpos hLpos)).mpr (by linarith [C.hKLM_lo])
    have hQM : Q / M ≤ (1 / c₁) * (Q * K * L / x) := by
      calc Q / M ≤ Q / (c₁ * x / (K * L)) := div_le_div_of_nonneg_left hQpos.le (by positivity) hM_lo
        _ = (1 / c₁) * (Q * K * L / x) := by field_simp [hc1.ne', hxpos.ne', hKpos.ne', hLpos.ne']
    have h64 : 64 * (a.natAbs : ℝ) * (H_cur : ℝ) ≤ (Q * K * L / x) * x ^ (ε / 50) := by
      have hxa : 128 * (a.natAbs : ℝ) / c₁ ≤ x ^ (ε / 100) := by
        have h1 : 128 * (a.natAbs : ℝ) / c₁ ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) := by
          have hc1_le : 1 / c₁ ≤ max 1 (1 / c₁) := le_max_right _ _
          have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
          calc 128 * (a.natAbs : ℝ) / c₁ = (128 * (a.natAbs : ℝ)) * (1 / c₁) := by ring
            _ ≤ (10000 * (a.natAbs : ℝ)) * max 1 (1 / c₁) :=
              mul_le_mul (by linarith) hc1_le (by positivity) (by positivity)
            _ = 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) := by ring
        exact (h1.trans C.hx_a).trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [C.hε]))
      calc 64 * (a.natAbs : ℝ) * (H_cur : ℝ)
          ≤ 64 * (a.natAbs : ℝ) * (2 * (Q / M) * x ^ (ε / 100)) :=
            mul_le_mul_of_nonneg_left C.hH_hi (by positivity)
        _ ≤ 64 * (a.natAbs : ℝ) * (2 * ((1 / c₁) * (Q * K * L / x)) * x ^ (ε / 100)) := by gcongr
        _ = (128 * (a.natAbs : ℝ) / c₁) * ((Q * K * L / x) * x ^ (ε / 100)) := by ring
        _ ≤ x ^ (ε / 100) * ((Q * K * L / x) * x ^ (ε / 100)) :=
            mul_le_mul_of_nonneg_right hxa (by positivity)
        _ = (Q * K * L / x) * (x ^ (ε / 100) * x ^ (ε / 100)) := by ring
        _ = (Q * K * L / x) * x ^ (ε / 50) := by
            rw [← Real.rpow_add hxpos]; congr 2; ring
    have h1 := hlog_le (by positivity) h64
    rw [hlog_mul (by positivity) (Real.rpow_pos_of_pos hxpos _), hlog_div (by positivity) hxpos,
      hlog_mul (by positivity) hLpos, hlog_mul hQpos hKpos, div_self hlx.ne', hlog_rpow] at h1
    linarith
  · rcases C.hbranch with ⟨hkl, hk34⟩ | ⟨hl17, hk37, hkl35, hkl4⟩
    · left; refine ⟨?_, ?_⟩
      · have h1 := hlog_le (mul_pos hKpos hLpos) hkl
        rwa [hlog_mul hKpos hLpos, hlog_rpow] at h1
      · have h1 := hlog_le hKpos hk34
        rw [Real.log_rpow (mul_pos hKpos hLpos), mul_div_assoc, hlog_mul hKpos hLpos] at h1
        exact h1
    · right; refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [hlog_rpow] using hlog_le (Real.rpow_pos_of_pos hxpos _) hl17
      · simpa [hlog_rpow] using hlog_le hKpos hk37
      · have h1 := hlog_le (mul_pos hKpos hLpos) hkl35
        rwa [hlog_mul hKpos hLpos, hlog_rpow] at h1
      · have h1 := hlog_le (mul_pos hKpos (pow_pos hLpos 4)) hkl4
        rw [hlog_mul hKpos (pow_pos hLpos 4), Real.log_pow, Nat.cast_ofNat, mul_div_assoc, hlog_rpow] at h1
        exact h1

lemma LargeCtx.KL_le_x {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : K * L ≤ x := by
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one C.M1
  have hc2 : c₂ ≤ x ^ ε := (le_max_right 1 c₂).trans
    (C.hx_c2.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [C.hε])))
  calc K * L ≤ c₂ * x / M := (le_div_iff₀ hMpos).mpr C.hKLM_hi
    _ ≤ (x ^ ε * x) / x ^ ε := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc2 hxpos.le)
        (Real.rpow_pos_of_pos hxpos ε) C.hM
    _ = x := by field_simp [(Real.rpow_pos_of_pos hxpos ε).ne']

lemma LargeCtx.QE_le_KL {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) :
    Q * E ≤ K * L * x ^ (-ε) := by
  have R := C.toLogRegime
  have hqe := logRegime_q_add_e_le R
  have hx1 := C.x_gt_one
  have hQpos := C.Q_pos
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  refine le_rpow_of_log_div_le hx1 (mul_pos hQpos hEpos) (mul_pos hKpos hLpos) ?_
  rw [Real.log_mul hQpos.ne' hEpos.ne', add_div, Real.log_mul hKpos.ne' hLpos.ne', add_div]
  linarith

lemma LargeCtx.E_le_x {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : E ≤ x := by
  have h1 := C.QE_le_KL
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow C.x_gt_one.le (by linarith [C.hε_le])).trans C.hQ_lo
  have hxneg : x ^ (-ε) ≤ 1 := by
    rw [Real.rpow_neg (zero_lt_one.trans C.x_gt_one).le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow C.x_gt_one.le C.hε.le)
  have hKL := C.KL_le_x
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  calc E ≤ Q * E := le_mul_of_one_le_left hEpos.le hQ1
    _ ≤ K * L * x ^ (-ε) := h1
    _ ≤ K * L * 1 := mul_le_mul_of_nonneg_left hxneg (by positivity)
    _ ≤ x := by linarith

lemma LargeCtx.R_le_x2 {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : (R_cur : ℝ) ≤ x ^ (2 : ℝ) := by
  have hxpos : 0 < x := zero_lt_one.trans C.x_gt_one
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow C.x_gt_one.le (by linarith [C.hε_le])).trans C.hQ_lo
  have hE1 : 1 ≤ E := C.E1
  have ha_le : 8 * (a.natAbs : ℝ) ≤ x := by
    have h1 : 8 * (a.natAbs : ℝ) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) := by
      have hge1 : (1 : ℝ) ≤ max 1 (1 / c₁) := le_max_left _ _
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hx1 := C.x_gt_one
    exact (h1.trans C.hx_a).trans
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [C.hε_le]) |>.trans_eq (Real.rpow_one x))
  calc (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * K * L / (Q * E) := C.hR_hi
    _ ≤ 8 * (a.natAbs : ℝ) * (K * L) / 1 := by
        rw [mul_assoc]; exact div_le_div_of_nonneg_left (by positivity) zero_lt_one (one_le_mul_of_one_le_of_one_le hQ1 hE1)
    _ ≤ x * x := by rw [div_one]; exact mul_le_mul ha_le C.KL_le_x (by positivity) (by positivity)
    _ = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]

lemma LargeCtx.H_le_x {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) : (H_cur : ℝ) ≤ x := by
  have h1 : 64 * (a.natAbs : ℝ) * (H_cur : ℝ) ≤ x := by
    have R := C.toLogRegime
    have hq := R.hq_hi
    have hh := R.hh_hi
    have hx1 := C.x_gt_one
    have hkl : Real.log K / Real.log x + Real.log L / Real.log x ≤ 1 := by
      have h := Real.log_le_log (mul_pos (lt_of_lt_of_le zero_lt_one C.K1) (lt_of_lt_of_le zero_lt_one C.L1)) C.KL_le_x
      rw [Real.log_mul (lt_of_lt_of_le zero_lt_one C.K1).ne' (lt_of_lt_of_le zero_lt_one C.L1).ne'] at h
      have hlx : 0 < Real.log x := Real.log_pos hx1
      rw [← add_div, div_le_one hlx]; exact h
    have hle1 : Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x ≤ 1 := by
      linarith [R.hε_le]
    have hlx : 0 < Real.log x := Real.log_pos hx1
    have h2 : Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) ≤ Real.log x := (div_le_one hlx).mp hle1
    have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
    have hH1 : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
    exact (Real.log_le_log_iff (by positivity) (zero_lt_one.trans hx1)).mp h2
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
  nlinarith



lemma greedy_clamp_triple {r0 e0 n0 l δ : ℝ}
    (hr : 0 ≤ r0) (he : 0 ≤ e0) (hn : 0 ≤ n0) (hl : 0 ≤ l) (hδ : 0 ≤ δ)
    (hsum : r0 + e0 + n0 ≤ l + δ) :
    ∃ r e n : ℝ,
      0 ≤ r ∧ r ≤ r0 ∧ r0 ≤ r + δ ∧
      0 ≤ e ∧ e ≤ e0 ∧ e0 ≤ e + δ ∧
      0 ≤ n ∧ n ≤ n0 ∧ n0 ≤ n + δ ∧
      r + e + n ≤ l := by
  let ex := max 0 (r0 + e0 + n0 - l)
  let n := max 0 (n0 - ex)
  let ex1 := max 0 (ex - n0)
  let e := max 0 (e0 - ex1)
  let ex2 := max 0 (ex1 - e0)
  let r := max 0 (r0 - ex2)
  have hex_nn : 0 ≤ ex := le_max_left _ _
  have hex_le : ex ≤ δ := max_le hδ (by linarith)
  have hex1_nn : 0 ≤ ex1 := le_max_left _ _
  have hex1_le : ex1 ≤ ex := max_le hex_nn (by linarith)
  have hex2_nn : 0 ≤ ex2 := le_max_left _ _
  have hex2_le : ex2 ≤ ex1 := max_le hex1_nn (by linarith)
  refine ⟨r, e, n, le_max_left _ _, max_le hr (by linarith), by linarith [le_max_right (0 : ℝ) (r0 - ex2)],
    le_max_left _ _, max_le he (by linarith), by linarith [le_max_right (0 : ℝ) (e0 - ex1)],
    le_max_left _ _, max_le hn (by linarith), by linarith [le_max_right (0 : ℝ) (n0 - ex)], ?_⟩
  rcases le_total (r0 + e0 + n0) l with hok | hgt
  · have h0 : ex = 0 := max_eq_left (by linarith)
    have h1 : ex1 = 0 := max_eq_left (by linarith)
    have h2 : ex2 = 0 := max_eq_left (by linarith)
    have hn' : n = n0 := by dsimp only [n]; rw [h0, sub_zero, max_eq_right hn]
    have he' : e = e0 := by dsimp only [e]; rw [h1, sub_zero, max_eq_right he]
    have hr' : r = r0 := by dsimp only [r]; rw [h2, sub_zero, max_eq_right hr]
    linarith
  · have hex_eq : ex = r0 + e0 + n0 - l := max_eq_right (by linarith)
    rcases le_total ex n0 with h1 | h1
    · have hn' : n = n0 - ex := max_eq_right (by linarith)
      have hex1' : ex1 = 0 := max_eq_left (by linarith)
      have he' : e = e0 := by dsimp only [e]; rw [hex1', sub_zero, max_eq_right he]
      have hex2' : ex2 = 0 := max_eq_left (by linarith)
      have hr' : r = r0 := by dsimp only [r]; rw [hex2', sub_zero, max_eq_right hr]
      linarith
    · have hn' : n = 0 := max_eq_left (by linarith)
      have hex1' : ex1 = ex - n0 := max_eq_right (by linarith)
      rcases le_total ex1 e0 with h2 | h2
      · have he' : e = e0 - ex1 := max_eq_right (by linarith)
        have hex2' : ex2 = 0 := max_eq_left (by linarith)
        have hr' : r = r0 := by dsimp only [r]; rw [hex2', sub_zero, max_eq_right hr]
        linarith
      · have he' : e = 0 := max_eq_left (by linarith)
        have hex2' : ex2 = ex1 - e0 := max_eq_right (by linarith)
        have hr' : r = r0 - ex2 := max_eq_right (by linarith)
        linarith



private lemma norm_positiveFreqWeight_le_two (H_cur : ℕ) (ω : ℝ) (h : ℤ) :
    ‖DistributionSwitch.positiveFreqWeight H_cur ω h‖ ≤ 2 := by
  unfold DistributionSwitch.positiveFreqWeight
  have he : ‖SwitchSqrt.eC ((h : ℝ) * ω)‖ = 1 := by
    rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _
  rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
  unfold DistributionSwitch.dyadPhi
  calc |DistributionSwitch.freqCutoff ((h : ℝ) / (H_cur : ℝ)) -
          DistributionSwitch.freqCutoff (2 * ((h : ℝ) / (H_cur : ℝ)))|
      ≤ |DistributionSwitch.freqCutoff ((h : ℝ) / (H_cur : ℝ))| +
          |DistributionSwitch.freqCutoff (2 * ((h : ℝ) / (H_cur : ℝ)))| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (DistributionSwitch.abs_freqCutoff_le_one _)
          (DistributionSwitch.abs_freqCutoff_le_one _)
    _ = 2 := by norm_num

private lemma stageAZero_single_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ} {R_cur H_cur : ℕ} {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    {lbl : OffLabel} (hlbl : lbl ∈ validLabels E L R_cur)
    {h₁ h₂ : ℤ} (hh1 : h₁ ∈ positiveFreq H_cur) (hh2 : h₂ ∈ positiveFreq H_cur)
    (hne : h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)) :
    ‖stageAZero a' K L lbl h₁ h₂‖ ≤ 400 * (K / (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ)) * T := by
  obtain ⟨hr, he1, he2, hl1, hl2, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hlbl
  have hB : 0 < B_crt lbl.1 lbl.2.1 lbl.2.2.1 := B_crt_pos hr he1 he2
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hm_ne : m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 ≠ 0 :=
    m_crt_ne_zero_of_ne C.ha' hne

  set S_all : Finset ℕ := (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter
    (fun c => c.Coprime (lbl.1 * e0_crt lbl.2.1 lbl.2.2.1) ∧ c.Coprime (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2))
  set S_c : Finset ℕ := S_all.filter (fun c : ℕ => K * L / 2 ≤ (c : ℝ))
  have hrew : stageAZero a' K L lbl h₁ h₂ =
      ∑ c ∈ S_c, (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 *
        klSum c 0 (m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
          (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2) := by
    unfold stageAZero
    have h1 : (∑ c ∈ S_all,
          (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
            ((𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 *
              klSum c 0 (m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
                (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2))) =
        ∑ c ∈ S_c,
          (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
            ((𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 *
              klSum c 0 (m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
                (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ S_all) fun c hc hnot => ?_
      have hlt : (c : ℝ) < K * L / 2 := by
        by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨hc, not_lt.mp hge⟩)
      have hdiv : (c : ℝ) / (K * L) ≤ 1 / 2 := by
        rw [div_le_iff₀ (mul_pos hKpos hLpos)]; linarith
      rw [cWeight_eq_zero_left hdiv, Complex.ofReal_zero, zero_mul, zero_mul]
    rw [h1]; refine Finset.sum_congr rfl fun c _ => by ring
  rw [hrew]
  have hSc : ∀ c ∈ S_c, 0 < c ∧ K * L / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * (K * L) ∧
      (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2).Coprime c := by
    intro c hc
    obtain ⟨hc_all, hc_lo⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc_Icc, _, hcr2⟩ := Finset.mem_filter.mp hc_all
    exact ⟨(Finset.mem_Icc.mp hc_Icc).1, hc_lo,
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hc_Icc).2).trans (Nat.floor_le (by positivity)), hcr2.symm⟩
  have hzf := zero_freq_c_sum_bound S_c hB (mul_pos hKpos hLpos) hKpos hSc hm_ne
  refine hzf.trans (mul_le_mul_of_nonneg_left (C.htau _ ?_) (by positivity))

  obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hlbl
  obtain ⟨_, h2⟩ := Finset.mem_product.mp hmb
  obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
  obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
  obtain ⟨hl1_m, hl2_m⟩ := Finset.mem_product.mp h4
  have he1_hi : (lbl.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
  have he2_hi : (lbl.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
  have hl1_hi : (lbl.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
  have hl2_hi : (lbl.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
  have hh1_hi : |(h₁ : ℝ)| ≤ 2 * (H_cur : ℝ) := by
    have hb := Finset.mem_Icc.mp hh1
    rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ h₁ by omega))]; exact_mod_cast hb.2
  have hh2_hi : |(h₂ : ℝ)| ≤ 2 * (H_cur : ℝ) := by
    have hb := Finset.mem_Icc.mp hh2
    rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ h₂ by omega))]; exact_mod_cast hb.2
  have hm_le : ((m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2).natAbs : ℝ) ≤
      (a.natAbs : ℝ) * (16 * (H_cur : ℝ) * E * L) := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    unfold m_crt; push_cast
    rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have ha'_R : (a'.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast C.ha'_le
    have hu_le : ((e1p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ)) ≤ 4 * E * L := by
      have a1 : (e1p_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans he1_hi
      have a2 : (l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hl2_hi
      have := mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity); linarith
    have hv_le : ((e2p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ)) ≤ 4 * E * L := by
      have a1 : (e2p_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans he2_hi
      have a2 : (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hl1_hi
      have := mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity); linarith
    have hsub : |(h₁ : ℝ) * ((e1p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ)) -
          (h₂ : ℝ) * ((e2p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ))| ≤
        16 * (H_cur : ℝ) * E * L := by
      calc _ ≤ |(h₁ : ℝ) * ((e1p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ))| +
              |(h₂ : ℝ) * ((e2p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ))| := abs_sub _ _
        _ = |(h₁ : ℝ)| * ((e1p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ)) +
            |(h₂ : ℝ)| * ((e2p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ)) := by
            have h1_nn : 0 ≤ (e1p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l2p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) := by positivity
            have h2_nn : 0 ≤ (e2p_crt lbl.2.1 lbl.2.2.1 : ℝ) * (l1p_crt lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) := by positivity
            rw [abs_mul (h₁ : ℝ), abs_mul (h₂ : ℝ), abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]
        _ ≤ (2 * (H_cur : ℝ)) * (4 * E * L) + (2 * (H_cur : ℝ)) * (4 * E * L) := add_le_add (mul_le_mul hh1_hi hu_le (by positivity) (by positivity))

              (mul_le_mul hh2_hi hv_le (by positivity) (by positivity))
        _ = 16 * (H_cur : ℝ) * E * L := by ring
    exact mul_le_mul ha'_R hsub (abs_nonneg _) (Nat.cast_nonneg _)
  have hx1 := C.x_gt_one
  have hE_x := C.E_le_x
  have hH_x := C.H_le_x
  have hL_x : L ≤ x := (le_mul_of_one_le_left (by linarith [C.L1]) C.K1).trans C.KL_le_x
  have ha_x4 : 16 * (a.natAbs : ℝ) ≤ x ^ (4 : ℝ) := by
    have : 16 * (a.natAbs : ℝ) ≤ (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 := by
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by linarith
      have h1 : (a.natAbs : ℝ) ≤ ((a.natAbs : ℝ) + 1) ^ 4 :=
        (show (a.natAbs : ℝ) ≤ ((a.natAbs : ℝ) + 1) ^ 1 by simp).trans (pow_le_pow_right₀ ha1 (by norm_num))
      nlinarith
    exact this.trans C.hx_box
  calc ((m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2).natAbs : ℝ)
      ≤ (16 * (a.natAbs : ℝ)) * ((H_cur : ℝ) * E * L) := hm_le.trans_eq (by ring)
    _ ≤ x ^ (4 : ℝ) * (x * x * x) := by gcongr
    _ = x ^ (7 : ℝ) := by rw [show x * x * x = x ^ (3 : ℝ) by norm_cast; ring, ← Real.rpow_add (zero_lt_one.trans hx1)]; norm_num
    _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)


theorem stageAZero_eq_block_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 : ℕ} {ω : ℝ} {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w) :
    (R_cur : ℝ) * ‖∑ lbl ∈ idxEq E L R_cur k_e0 1,
      w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤
      10 ^ 7 * (a.natAbs : ℝ) * M_w ^ 2 * T * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have hE0pos : (0 : ℝ) < ((2 ^ k_e0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one C.hT1
  have hper : ∀ lbl ∈ idxEq E L R_cur k_e0 1,
      ‖w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤
        6400 * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T := by
    intro lbl hlbl
    have hval := (Finset.mem_filter.mp hlbl).1
    have he0_m := (Finset.mem_filter.mp hlbl).2.2.1
    obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
    obtain ⟨hr_m, h2⟩ := Finset.mem_product.mp hmb
    obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
    obtain ⟨he2_m, _⟩ := Finset.mem_product.mp h3
    have hr_gt : (R_cur : ℝ) ≤ (lbl.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).1.le
    have he1_gt : E ≤ (lbl.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).1)
    have he2_gt : E ≤ (lbl.2.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).1)
    have he0_lt : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * ((2 ^ k_e0 : ℕ) : ℝ) := by
      have := (Finset.mem_Ico.mp he0_m).2; rw [pow_succ'] at this; exact_mod_cast (show e0_crt lbl.2.1 lbl.2.2.1 ≤ 2 * 2 ^ k_e0 by omega)
    have hB_lo : (R_cur : ℝ) * E ^ 2 / (2 * ((2 ^ k_e0 : ℕ) : ℝ)) ≤ (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) := by
      have hmul : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) =
          (lbl.1 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by
        have hnat : e0_crt lbl.2.1 lbl.2.2.1 * B_crt lbl.1 lbl.2.1 lbl.2.2.1 = lbl.1 * lbl.2.1 * lbl.2.2.1 := by
          unfold B_crt
          calc e0_crt lbl.2.1 lbl.2.2.1 * (lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 * e1p_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1)
              = lbl.1 * (e0_crt lbl.2.1 lbl.2.2.1 * e1p_crt lbl.2.1 lbl.2.2.1) * (e0_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1) := by ring
            _ = lbl.1 * lbl.2.1 * lbl.2.2.1 := by rw [e0_mul_e1p, e0_mul_e2p]
        exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]
      calc (R_cur : ℝ) * E ^ 2 = (R_cur : ℝ) * E * E := by ring
        _ ≤ (lbl.1 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by gcongr
        _ = (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) := hmul.symm
        _ ≤ (2 * ((2 ^ k_e0 : ℕ) : ℝ)) * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) := by gcongr
        _ = (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (2 * ((2 ^ k_e0 : ℕ) : ℝ)) := by ring
    have hKB : K / (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2) := by
      calc K / (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ)
          ≤ K / ((R_cur : ℝ) * E ^ 2 / (2 * ((2 ^ k_e0 : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_left hKpos.le (by positivity) hB_lo
        _ = 2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2) := by field_simp
    rw [norm_mul, norm_mul, norm_star]
    have hww : ‖w_rel lbl.1 lbl.2.1 lbl.2.2.2.1‖ * ‖w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2‖ ≤ M_w ^ 2 := by
      rw [sq]; exact mul_le_mul (hw _ _ _) (hw _ _ _) (norm_nonneg _) hMw
    have hHcard : ((positiveFreq H_cur).card : ℝ) = 2 * (H_cur : ℝ) := by
      unfold positiveFreq; rw [Int.card_Icc]; have : (2 * (H_cur : ℤ) + 1 - 1).toNat = 2 * H_cur := by omega
      rw [this]; push_cast; rfl
    have hinner : ‖∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤
        (2 * (H_cur : ℝ)) * (2 * (H_cur : ℝ)) * (4 * (400 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T)) := by
      have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one C.hT1
      set B0 : ℝ := 4 * (400 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T)
      have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
      have hrow : ∀ h₁ ∈ positiveFreq H_cur,
          ‖∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤ (2 * (H_cur : ℝ)) * B0 := by
        intro h₁ hh1
        calc ‖∑ h₂ ∈ (positiveFreq H_cur).filter _, _‖
            ≤ ∑ h₂ ∈ (positiveFreq H_cur).filter _,
                ‖positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                  stageAZero a' K L lbl h₁ h₂‖ := norm_sum_le _ _
          _ ≤ ∑ _h₂ ∈ (positiveFreq H_cur).filter _, B0 := by
              refine Finset.sum_le_sum fun h₂ hh2 => ?_
              rw [norm_mul, norm_mul, norm_star]
              have h1 := mul_le_mul (norm_positiveFreqWeight_le_two H_cur ω h₁)
                (norm_positiveFreqWeight_le_two H_cur ω h₂) (norm_nonneg _) (by norm_num)
              have h2 := (stageAZero_single_bound C hval hh1 (Finset.mem_filter.mp hh2).1
                (Finset.mem_filter.mp hh2).2).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hKB (by norm_num)) hTpos.le)
              exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans_eq (by dsimp only [B0]; ring)
          _ = (((positiveFreq H_cur).filter _).card : ℝ) * B0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (H_cur : ℝ)) * B0 :=
              mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans_eq hHcard) hB0_nn
      calc ‖∑ h₁ ∈ positiveFreq H_cur, _‖
          ≤ ∑ h₁ ∈ positiveFreq H_cur, ‖∑ h₂ ∈ _, _‖ := norm_sum_le _ _
        _ ≤ ∑ _h₁ ∈ positiveFreq H_cur, ((2 * (H_cur : ℝ)) * B0) := Finset.sum_le_sum hrow
        _ = (2 * (H_cur : ℝ)) * ((2 * (H_cur : ℝ)) * B0) := by rw [Finset.sum_const, nsmul_eq_mul, hHcard]
        _ = (2 * (H_cur : ℝ)) * (2 * (H_cur : ℝ)) * B0 := by ring
    exact (mul_le_mul hww hinner (norm_nonneg _) (sq_nonneg M_w)).trans_eq (by ring)
  have hcard := card_idxEq_le (E := E) (L := L) (R_cur := R_cur) (k_e0 := k_e0) (S := 1) C.E1 C.L1 C.hR1 one_pos
  simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, mul_one, div_one] at hcard
  have hsum_le : (R_cur : ℝ) * ‖∑ lbl ∈ idxEq E L R_cur k_e0 1,
      w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤
      409600 * M_w ^ 2 * T * ((R_cur : ℝ) * K * L * (H_cur : ℝ) ^ 2) := by
    calc (R_cur : ℝ) * ‖∑ lbl ∈ idxEq E L R_cur k_e0 1,
          w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
            ∑ h₁ ∈ positiveFreq H_cur,
              ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                  h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
                positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                  stageAZero a' K L lbl h₁ h₂‖
        ≤ (R_cur : ℝ) * ∑ _lbl ∈ idxEq E L R_cur k_e0 1,
            (6400 * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hper)) hRpos.le
      _ = (R_cur : ℝ) * (((idxEq E L R_cur k_e0 1).card : ℝ) *
            (6400 * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R_cur : ℝ) * ((32 * ((R_cur : ℝ) * ((2 ^ k_e0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 * L) *
            (6400 * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T)) := by
          gcongr
      _ = 409600 * M_w ^ 2 * T * ((R_cur : ℝ) * K * L * (H_cur : ℝ) ^ 2) := by
          field_simp [hRpos.ne', hEpos.ne', hE0pos.ne']; ring

  have R := C.toLogRegime
  set r := min (Real.log (R_cur : ℝ) / Real.log x) (Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x)
  have hR_le : (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * x ^ r := by
    rcases le_total (Real.log (R_cur : ℝ) / Real.log x)
        (Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x) with hle | hgt
    · rw [show r = Real.log (R_cur : ℝ) / Real.log x from min_eq_left hle, rpow_log_div hx1 hRpos]
      have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
      nlinarith
    · rw [show r = _ from min_eq_right hgt]
      have hxpow : x ^ (Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x) =
          K * L / (Q * E) := by
        rw [Real.rpow_sub hxpos, Real.rpow_sub hxpos, Real.rpow_add hxpos,
          rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos, rpow_log_div hx1 C.Q_pos, rpow_log_div hx1 hEpos]
        ring
      rw [hxpow]; exact C.hR_hi.trans_eq (by ring)
  have hr_hi : r ≤ Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x :=
    min_le_right _ _
  have hzf_exp := logRegime_zero_freq_eq R hr_hi
  have hmain : x ^ r * K * L * (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) ^ 2 ≤ K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by
    have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
    have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
    refine le_rpow_of_log_div_le hx1 (by positivity) (by positivity) ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hLpos.ne',
      Real.log_mul (Real.rpow_pos_of_pos hxpos r).ne' hKpos.ne', Real.log_rpow hxpos, Real.log_pow,
      Real.log_mul (pow_pos hKpos 2).ne' (pow_pos hLpos 3).ne', Real.log_pow, Real.log_pow]
    have hlx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    push_cast; simp only [add_div, mul_div_assoc, div_self hlx, mul_one] at hzf_exp ⊢
    linarith
  have hH_le : (H_cur : ℝ) ^ 2 ≤ (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) ^ 2 := by
    have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith) 2
  refine hsum_le.trans ?_
  calc 409600 * M_w ^ 2 * T * ((R_cur : ℝ) * K * L * (H_cur : ℝ) ^ 2)
      ≤ 409600 * M_w ^ 2 * T * ((8 * (a.natAbs : ℝ) * x ^ r) * K * L * (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) ^ 2) := by
        gcongr
    _ = (3276800 * (a.natAbs : ℝ) * M_w ^ 2 * T) * (x ^ r * K * L * (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) ^ 2) := by ring
    _ ≤ (3276800 * (a.natAbs : ℝ) * M_w ^ 2 * T) * (K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3)) := by gcongr
    _ ≤ 10 ^ 7 * (a.natAbs : ℝ) * M_w ^ 2 * T * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by
        have hnn : 0 ≤ (a.natAbs : ℝ) * M_w ^ 2 * T * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by positivity
        nlinarith


theorem stageAZero_ne_block_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 k_n0 : ℕ} {ω : ℝ} {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w) :
    (R_cur : ℝ) * ‖∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
      w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤
      10 ^ 7 * M_w ^ 2 * T ^ 3 * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have hE0pos : (0 : ℝ) < ((2 ^ k_e0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  have hN0pos : (0 : ℝ) < ((2 ^ k_n0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_n0 2 (by norm_num)
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one C.hT1
  have hper : ∀ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
      ‖w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤
        6400 * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T := by
    intro lbl hlbl
    have hval := (Finset.mem_filter.mp hlbl).1
    have he0_m := (Finset.mem_filter.mp hlbl).2.2.1
    obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
    obtain ⟨hr_m, h2⟩ := Finset.mem_product.mp hmb
    obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
    obtain ⟨he2_m, _⟩ := Finset.mem_product.mp h3
    have hr_gt : (R_cur : ℝ) ≤ (lbl.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).1.le
    have he1_gt : E ≤ (lbl.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).1)
    have he2_gt : E ≤ (lbl.2.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).1)
    have he0_lt : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * ((2 ^ k_e0 : ℕ) : ℝ) := by
      have := (Finset.mem_Ico.mp he0_m).2; rw [pow_succ'] at this; exact_mod_cast (show e0_crt lbl.2.1 lbl.2.2.1 ≤ 2 * 2 ^ k_e0 by omega)
    have hB_lo : (R_cur : ℝ) * E ^ 2 / (2 * ((2 ^ k_e0 : ℕ) : ℝ)) ≤ (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) := by
      have hmul : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) =
          (lbl.1 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by
        have hnat : e0_crt lbl.2.1 lbl.2.2.1 * B_crt lbl.1 lbl.2.1 lbl.2.2.1 = lbl.1 * lbl.2.1 * lbl.2.2.1 := by
          unfold B_crt
          calc e0_crt lbl.2.1 lbl.2.2.1 * (lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 * e1p_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1)
              = lbl.1 * (e0_crt lbl.2.1 lbl.2.2.1 * e1p_crt lbl.2.1 lbl.2.2.1) * (e0_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1) := by ring
            _ = lbl.1 * lbl.2.1 * lbl.2.2.1 := by rw [e0_mul_e1p, e0_mul_e2p]
        exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]
      calc (R_cur : ℝ) * E ^ 2 = (R_cur : ℝ) * E * E := by ring
        _ ≤ (lbl.1 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by gcongr
        _ = (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) := hmul.symm
        _ ≤ (2 * ((2 ^ k_e0 : ℕ) : ℝ)) * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) := by gcongr
        _ = (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (2 * ((2 ^ k_e0 : ℕ) : ℝ)) := by ring
    have hKB : K / (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) ≤ 2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2) := by
      calc K / (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ)
          ≤ K / ((R_cur : ℝ) * E ^ 2 / (2 * ((2 ^ k_e0 : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_left hKpos.le (by positivity) hB_lo
        _ = 2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2) := by field_simp
    rw [norm_mul, norm_mul, norm_star]
    have hww : ‖w_rel lbl.1 lbl.2.1 lbl.2.2.2.1‖ * ‖w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2‖ ≤ M_w ^ 2 := by
      rw [sq]; exact mul_le_mul (hw _ _ _) (hw _ _ _) (norm_nonneg _) hMw
    have hHcard : ((positiveFreq H_cur).card : ℝ) = 2 * (H_cur : ℝ) := by
      unfold positiveFreq; rw [Int.card_Icc]; have : (2 * (H_cur : ℤ) + 1 - 1).toNat = 2 * H_cur := by omega
      rw [this]; push_cast; rfl
    have hinner : ‖∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤
        (2 * (H_cur : ℝ)) * (2 * (H_cur : ℝ)) * (4 * (400 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T)) := by
      have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one C.hT1
      set B0 : ℝ := 4 * (400 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T)
      have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
      have hrow : ∀ h₁ ∈ positiveFreq H_cur,
          ‖∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤ (2 * (H_cur : ℝ)) * B0 := by
        intro h₁ hh1
        calc ‖∑ h₂ ∈ (positiveFreq H_cur).filter _, _‖
            ≤ ∑ h₂ ∈ (positiveFreq H_cur).filter _,
                ‖positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                  stageAZero a' K L lbl h₁ h₂‖ := norm_sum_le _ _
          _ ≤ ∑ _h₂ ∈ (positiveFreq H_cur).filter _, B0 := by
              refine Finset.sum_le_sum fun h₂ hh2 => ?_
              rw [norm_mul, norm_mul, norm_star]
              have h1 := mul_le_mul (norm_positiveFreqWeight_le_two H_cur ω h₁)
                (norm_positiveFreqWeight_le_two H_cur ω h₂) (norm_nonneg _) (by norm_num)
              have h2 := (stageAZero_single_bound C hval hh1 (Finset.mem_filter.mp hh2).1
                (Finset.mem_filter.mp hh2).2).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hKB (by norm_num)) hTpos.le)
              exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans_eq (by dsimp only [B0]; ring)
          _ = (((positiveFreq H_cur).filter _).card : ℝ) * B0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (H_cur : ℝ)) * B0 :=
              mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans_eq hHcard) hB0_nn
      calc ‖∑ h₁ ∈ positiveFreq H_cur, _‖
          ≤ ∑ h₁ ∈ positiveFreq H_cur, ‖∑ h₂ ∈ _, _‖ := norm_sum_le _ _
        _ ≤ ∑ _h₁ ∈ positiveFreq H_cur, ((2 * (H_cur : ℝ)) * B0) := Finset.sum_le_sum hrow
        _ = (2 * (H_cur : ℝ)) * ((2 * (H_cur : ℝ)) * B0) := by rw [Finset.sum_const, nsmul_eq_mul, hHcard]
        _ = (2 * (H_cur : ℝ)) * (2 * (H_cur : ℝ)) * B0 := by ring
    exact (mul_le_mul hww hinner (norm_nonneg _) (sq_nonneg M_w)).trans_eq (by ring)
  have hL_x40 : 2 * L ≤ x ^ (40 : ℝ) := by
    have hL_x : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
    have h2 : (2 : ℝ) ≤ x := by linarith [C.hx]
    calc 2 * L ≤ x * x := by gcongr
      _ = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
      _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hcard := card_idxNe_le (E := E) (L := L) (T := T) (R_cur := R_cur) (k_e0 := k_e0) (k_n0 := k_n0) (S := 1)
    C.E1 C.L1 C.hR1 one_pos C.hT1 (fun n _ hn => C.htau n (hn.trans hL_x40))
  simp only [Nat.cast_one, div_one] at hcard
  have hE0_1 : (1 : ℝ) ≤ ((2 ^ k_e0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  have hN0_1 : (1 : ℝ) ≤ ((2 ^ k_n0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_n0 2 (by norm_num)
  have hsum_le : (R_cur : ℝ) * ‖∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
      w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAZero a' K L lbl h₁ h₂‖ ≤
      819200 * M_w ^ 2 * T ^ 3 * (K * L ^ 2 * (H_cur : ℝ) ^ 2) := by
    calc (R_cur : ℝ) * ‖∑ lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
          w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
            ∑ h₁ ∈ positiveFreq H_cur,
              ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                  h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
                positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                  stageAZero a' K L lbl h₁ h₂‖
        ≤ (R_cur : ℝ) * ∑ _lbl ∈ idxNe E L R_cur k_e0 k_n0 1,
            (6400 * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hper)) hRpos.le
      _ = (R_cur : ℝ) * (((idxNe E L R_cur k_e0 k_n0 1).card : ℝ) *
            (6400 * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R_cur : ℝ) * ((64 * T ^ 2 * (L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2) *
            (6400 * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (2 * ((2 ^ k_e0 : ℕ) : ℝ) * K / ((R_cur : ℝ) * E ^ 2)) * T)) := by
          gcongr
      _ = 819200 * M_w ^ 2 * T ^ 3 * (K * L ^ 2 * (H_cur : ℝ) ^ 2) / (((2 ^ k_n0 : ℕ) : ℝ) * ((2 ^ k_e0 : ℕ) : ℝ)) := by
          field_simp [hRpos.ne', hEpos.ne', hE0pos.ne', hN0pos.ne']; ring
      _ ≤ 819200 * M_w ^ 2 * T ^ 3 * (K * L ^ 2 * (H_cur : ℝ) ^ 2) :=
          div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hN0_1 hE0_1)
  have R := C.toLogRegime
  have hzf_exp := logRegime_zero_freq_ne R
  have hmain : K * L ^ 2 * (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) ^ 2 ≤ K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by
    have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
    have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
    refine le_rpow_of_log_div_le hx1 (by positivity) (by positivity) ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hKpos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (pow_pos hKpos 2).ne' (pow_pos hLpos 3).ne',
      Real.log_pow, Real.log_pow]
    push_cast; simp only [add_div, mul_div_assoc] at hzf_exp ⊢; linarith
  have hH_le : (H_cur : ℝ) ^ 2 ≤ (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) ^ 2 := by
    have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith) 2
  refine hsum_le.trans ?_
  calc 819200 * M_w ^ 2 * T ^ 3 * (K * L ^ 2 * (H_cur : ℝ) ^ 2)
      ≤ 819200 * M_w ^ 2 * T ^ 3 * (K * L ^ 2 * (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) ^ 2) := by gcongr
    _ ≤ 819200 * M_w ^ 2 * T ^ 3 * (K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3)) := by gcongr
    _ ≤ 10 ^ 7 * M_w ^ 2 * T ^ 3 * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by
        have hnn : 0 ≤ M_w ^ 2 * T ^ 3 * K ^ 2 * L ^ 3 * x ^ (-(1 : ℝ) / 3) := by positivity
        nlinarith



theorem stageAHigh_slice_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_hi : ℝ, 0 < C_hi ∧
      ∀ {a a' : ℤ} {c₁ c₂ x Q K L M E T M_w : ℝ} {R_cur H_cur k_e0 : ℕ} {ω : ℝ}
        {w_rel : ℕ → ℕ → ℕ → ℂ} (S_lbl : Finset OffLabel),
        LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω →
        0 ≤ M_w → (∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w) →
        (∀ lbl ∈ S_lbl, lbl ∈ validLabels E L R_cur ∧ e0_crt lbl.2.1 lbl.2.2.1 ∈ dyadicIco k_e0) →
        let K_L : ℕ := Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1
        (R_cur : ℝ) * ‖∑ lbl ∈ S_lbl,
          w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
            ∑ h₁ ∈ positiveFreq H_cur,
              ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                  h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
                positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                  stageAHigh a' K L K_L lbl h₁ h₂‖ ≤
          C_hi * M_w ^ 2 * K ^ 2 * L ^ 3 * x ^ (-(2 : ℝ)) := by
  let j_tail : ℕ := ⌈40000 / ε⌉₊ + 10
  have hj2 : 2 ≤ j_tail := by dsimp only [j_tail]; omega
  obtain ⟨C_j, hCj, htail⟩ := high_freq_tail_any_j j_tail hj2
  refine ⟨10 ^ 6 * C_j, by positivity, ?_⟩
  intro a a' c₁ c₂ x Q K L M E T M_w R_cur H_cur k_e0 ω w_rel S_lbl C hMw hw hSlbl K_L
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have hE0pos : (0 : ℝ) < ((2 ^ k_e0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  set L_cut : ℝ := ((2 ^ (K_L + 1) : ℕ) : ℝ)
  have hLcut1 : 1 ≤ L_cut := by dsimp only [L_cut]; exact_mod_cast Nat.one_le_pow (K_L + 1) 2 (by norm_num)
  set M_cut : ℝ := 40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)
  have hLcut_gt : M_cut ≤ L_cut := by
    have hfl_lt : M_cut < ((⌊M_cut⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one M_cut
    have hpow : ⌊M_cut⌋₊ + 1 ≤ 2 ^ (K_L + 1) := by
      have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊M_cut⌋₊
      have h2 : 2 ^ (Nat.log 2 ⌊M_cut⌋₊ + 1) ≤ 2 ^ (K_L + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp only [K_L, M_cut]; omega)
      omega
    dsimp only [L_cut]; exact hfl_lt.le.trans (by exact_mod_cast hpow)
  have hper_lbl : ∀ lbl ∈ S_lbl,
      ‖w_rel lbl.1 lbl.2.1 lbl.2.2.2.1 * star (w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2) *
        ∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAHigh a' K L K_L lbl h₁ h₂‖ ≤
        3200 * C_j * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (K * L) * K * L * x ^ (-(20 : ℝ)) := by
    intro lbl hlbl
    obtain ⟨hval, he0_m⟩ := hSlbl lbl hlbl
    obtain ⟨hr, he1, he2, _, _, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval
    have hB_pos : 0 < B_crt lbl.1 lbl.2.1 lbl.2.2.1 := B_crt_pos hr he1 he2
    have hBR : (0 : ℝ) < (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) := by exact_mod_cast hB_pos
    obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
    obtain ⟨hr_m, h2⟩ := Finset.mem_product.mp hmb
    obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
    obtain ⟨he2_m, _⟩ := Finset.mem_product.mp h3
    have hr_le : (lbl.1 : ℝ) ≤ 2 * (R_cur : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).2
    have he1_le : (lbl.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
    have he2_le : (lbl.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
    have he0_lo : ((2 ^ k_e0 : ℕ) : ℝ) ≤ (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp he0_m).1
    have hB_hi : (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) ≤ 8 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) := by
      have hmul : (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) =
          (lbl.1 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := by
        have hnat : e0_crt lbl.2.1 lbl.2.2.1 * B_crt lbl.1 lbl.2.1 lbl.2.2.1 = lbl.1 * lbl.2.1 * lbl.2.2.1 := by
          unfold B_crt
          calc e0_crt lbl.2.1 lbl.2.2.1 * (lbl.1 * e0_crt lbl.2.1 lbl.2.2.1 * e1p_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1)
              = lbl.1 * (e0_crt lbl.2.1 lbl.2.2.1 * e1p_crt lbl.2.1 lbl.2.2.1) * (e0_crt lbl.2.1 lbl.2.2.1 * e2p_crt lbl.2.1 lbl.2.2.1) := by ring
            _ = lbl.1 * lbl.2.1 * lbl.2.2.1 := by rw [e0_mul_e1p, e0_mul_e2p]
        exact_mod_cast hnat
      rw [le_div_iff₀ hE0pos, mul_comm]
      calc ((2 ^ k_e0 : ℕ) : ℝ) * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ)
          ≤ (e0_crt lbl.2.1 lbl.2.2.1 : ℝ) * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) := by gcongr
        _ = (lbl.1 : ℝ) * (lbl.2.1 : ℝ) * (lbl.2.2.1 : ℝ) := hmul
        _ ≤ (2 * (R_cur : ℝ)) * (2 * E) * (2 * E) := by gcongr
        _ = 8 * (R_cur : ℝ) * E ^ 2 := by ring
    have hratio_x : 5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K / L_cut ≤ x ^ (-(ε / 2000)) := by
      have hnum : 5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K ≤
          40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L := by
        rw [show 5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K =
            5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * L by field_simp [hKpos.ne']]
        calc 5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * L
            ≤ 5 * (8 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ)) * L := by gcongr
          _ = 40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L := by ring
      rw [Real.rpow_neg hxpos.le, div_le_iff₀ (by positivity), mul_comm ((x ^ (ε / 2000))⁻¹),
        ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hxpos _)]
      calc 5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K * x ^ (ε / 2000)
          ≤ (40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L) * x ^ (ε / 2000) := by gcongr
        _ = M_cut := by dsimp only [M_cut]
        _ ≤ L_cut := hLcut_gt
    have hj_save : (x ^ (-(ε / 2000))) ^ (j_tail - 1) ≤ x ^ (-(20 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
      have hceil : 40000 / ε ≤ (⌈40000 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hj1 : ((j_tail - 1 : ℕ) : ℝ) ≥ 40000 / ε := by
        dsimp only [j_tail]; rw [Nat.cast_sub (by omega)]; push_cast; linarith
      have hmul : (ε / 2000) * (40000 / ε) = 20 := by field_simp [hε.ne']; norm_num
      have := mul_le_mul_of_nonneg_left hj1 (by positivity : 0 ≤ ε / 2000)
      linarith
    have hhi_inner : ∀ h₁ h₂ : ℤ, ‖stageAHigh a' K L K_L lbl h₁ h₂‖ ≤
        200 * C_j * (K * L) * K * L * x ^ (-(20 : ℝ)) := by
      intro h₁ h₂
      unfold stageAHigh
      refine (norm_sum_le _ _).trans ?_
      have hc_bd : ∀ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter
            (fun c => c.Coprime (lbl.1 * e0_crt lbl.2.1 lbl.2.2.1) ∧
              c.Coprime (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)),
          ‖(cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
            ∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then
              (Real.fourierChar ((ℓ : ℝ) * ((mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) /
                  (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ))) •
                (𝓕 (DICutoff.schwartzPhi DICutoff.order))
                  (((K / (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
              klSum c ℓ (m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
                (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
            else 0‖ ≤
          8 * C_j * (5 * K * L) * x ^ (-(20 : ℝ)) := by
        intro c hc
        have hcI := Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
        have hc_pos : 0 < c := hcI.1
        have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
        have hc_le : (c : ℝ) ≤ 5 * (K * L) := (Nat.cast_le.mpr hcI.2).trans (Nat.floor_le (by positivity))
        let : NeZero c := ⟨hc_pos.ne'⟩
        have hkl_rw : (∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then
              (Real.fourierChar ((ℓ : ℝ) * ((mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) /
                  (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ))) •
                (𝓕 (DICutoff.schwartzPhi DICutoff.order))
                  (((K / (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
              klSum c ℓ (m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
                (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2)
            else 0) =
            ∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then
              (Real.fourierChar ((ℓ : ℝ) * ((mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) /
                  (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ))) •
                (𝓕 (DICutoff.schwartzPhi DICutoff.order))
                  (((K / (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
              Kloosterman.sum c (ℓ : ZMod c)
                ((m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ZMod c) *
                  (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ZMod c)⁻¹)
            else 0 := tsum_congr fun ℓ => by split_ifs <;> simp [klSum_eq]
        rw [hkl_rw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (cWeight_nonneg _), Real.norm_of_nonneg (by positivity)]
        have ht := htail (c := c) (B := B_crt lbl.1 lbl.2.1 lbl.2.2.1) hB_pos (mul_pos hKpos hLpos)
          hKpos hLcut1 hc_le
          ((mu_crt lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ℝ) / (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ))
          ((m_crt a' h₁ h₂ lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ZMod c) *
            (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2 : ZMod c)⁻¹)
        have hpow_fac : ((5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K) ^ j_tail) *
            L_cut ^ (1 - (j_tail : ℝ)) =
            (5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K) *
              ((5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K / L_cut) ^ (j_tail - 1)) := by
          have hj_eq : j_tail = (j_tail - 1) + 1 := by omega
          have h1 : (1 - (j_tail : ℝ)) = -((j_tail - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h1, Real.rpow_neg (by positivity), Real.rpow_natCast]
          set X : ℝ := 5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K
          rw [show X ^ j_tail = X * X ^ (j_tail - 1) by conv_lhs => rw [hj_eq, pow_succ'], div_pow]
          ring
        rw [mul_assoc (C_j * (c : ℝ)), hpow_fac] at ht
        have ht2 : C_j * (c : ℝ) * ((5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K) *
              ((5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K / L_cut) ^ (j_tail - 1))) ≤
            C_j * (c : ℝ) * ((5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * L) * x ^ (-(20 : ℝ))) := by
          have h5 : 5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (K * L) / K = 5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * L := by
            field_simp [hKpos.ne']
          have hp := (pow_le_pow_left₀ (by positivity) hratio_x (j_tail - 1)).trans hj_save
          rw [h5] at hp ⊢; gcongr
        calc cWeight ((c : ℝ) / (K * L)) * (K / ((B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (c : ℝ))) * ‖_‖
            ≤ 8 * (K / ((B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * (c : ℝ))) *
                (C_j * (c : ℝ) * ((5 * (B_crt lbl.1 lbl.2.1 lbl.2.2.1 : ℝ) * L) * x ^ (-(20 : ℝ)))) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right (cWeight_le_eight _) (by positivity))
                (ht.trans ht2) (norm_nonneg _) (by positivity)
          _ = 8 * C_j * (5 * K * L) * x ^ (-(20 : ℝ)) := by field_simp [hBR.ne', hcR.ne']
      refine (Finset.sum_le_sum hc_bd).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_c : ((((Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
            c.Coprime (lbl.1 * e0_crt lbl.2.1 lbl.2.2.1) ∧
            c.Coprime (r2_crt lbl.2.1 lbl.2.2.1 lbl.2.2.2.1 lbl.2.2.2.2))).card : ℝ)) ≤ 5 * (K * L) :=
        (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))).trans (Nat.floor_le (by positivity))
      calc _ ≤ (5 * (K * L)) * (8 * C_j * (5 * K * L) * x ^ (-(20 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_c (by positivity)
        _ = 200 * C_j * (K * L) * K * L * x ^ (-(20 : ℝ)) := by ring
    rw [norm_mul, norm_mul, norm_star]
    have hww : ‖w_rel lbl.1 lbl.2.1 lbl.2.2.2.1‖ * ‖w_rel lbl.1 lbl.2.2.1 lbl.2.2.2.2‖ ≤ M_w ^ 2 := by
      rw [sq]; exact mul_le_mul (hw _ _ _) (hw _ _ _) (norm_nonneg _) hMw
    have hHcard : ((positiveFreq H_cur).card : ℝ) = 2 * (H_cur : ℝ) := by
      unfold positiveFreq; rw [Int.card_Icc]; have : (2 * (H_cur : ℤ) + 1 - 1).toNat = 2 * H_cur := by omega
      rw [this]; push_cast; rfl
    have hinner : ‖∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAHigh a' K L K_L lbl h₁ h₂‖ ≤
        (2 * (H_cur : ℝ)) * (2 * (H_cur : ℝ)) * (4 * (200 * C_j * (K * L) * K * L * x ^ (-(20 : ℝ)))) := by
      have hrow : ∀ h₁ ∈ positiveFreq H_cur,
          ‖∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              stageAHigh a' K L K_L lbl h₁ h₂‖ ≤
          (2 * (H_cur : ℝ)) * (4 * (200 * C_j * (K * L) * K * L * x ^ (-(20 : ℝ)))) := fun h₁ _ => by
        set Fh := (positiveFreq H_cur).filter (fun h₂ =>
          h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ))
        calc _ ≤ ∑ h₂ ∈ Fh,
              ‖positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAHigh a' K L K_L lbl h₁ h₂‖ := norm_sum_le _ _
          _ ≤ ∑ _h₂ ∈ Fh,
              (4 * (200 * C_j * (K * L) * K * L * x ^ (-(20 : ℝ)))) := by
              refine Finset.sum_le_sum fun h₂ _ => ?_
              rw [norm_mul, norm_mul, norm_star]
              have h1 := mul_le_mul (norm_positiveFreqWeight_le_two H_cur ω h₁)
                (norm_positiveFreqWeight_le_two H_cur ω h₂) (norm_nonneg _) (by norm_num)
              exact (mul_le_mul h1 (hhi_inner h₁ h₂) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
          _ = (Fh.card : ℝ) *
                (4 * (200 * C_j * (K * L) * K * L * x ^ (-(20 : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (H_cur : ℝ)) * (4 * (200 * C_j * (K * L) * K * L * x ^ (-(20 : ℝ)))) := by
              have hc : (Fh.card : ℝ) ≤ 2 * (H_cur : ℝ) :=
                (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans_eq hHcard
              exact mul_le_mul_of_nonneg_right hc (by positivity)
      calc _ ≤ ∑ h₁ ∈ positiveFreq H_cur,
            ‖∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (lbl.2.1 : ℤ) * (lbl.2.2.2.2 : ℤ) ≠ h₂ * (lbl.2.2.1 : ℤ) * (lbl.2.2.2.1 : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                stageAHigh a' K L K_L lbl h₁ h₂‖ := norm_sum_le _ _
        _ ≤ ∑ _h₁ ∈ positiveFreq H_cur,
              (2 * (H_cur : ℝ)) * (4 * (200 * C_j * (K * L) * K * L * x ^ (-(20 : ℝ)))) :=
            Finset.sum_le_sum hrow
        _ = (2 * (H_cur : ℝ)) * (2 * (H_cur : ℝ)) * (4 * (200 * C_j * (K * L) * K * L * x ^ (-(20 : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hHcard]; ring
    exact (mul_le_mul hww hinner (norm_nonneg _) (sq_nonneg M_w)).trans_eq (by ring)

  have hScard : (S_lbl.card : ℝ) ≤ 16 * (R_cur : ℝ) * E ^ 2 * L ^ 2 := by
    set Big := (Finset.Ioc R_cur (2 * R_cur)) ×ˢ
      ((sqfreeDyadic E) ×ˢ ((sqfreeDyadic E) ×ˢ ((dyadicIoc L) ×ˢ (dyadicIoc L))))
    have hsub : S_lbl ⊆ Big := fun lbl hlbl => (Finset.mem_filter.mp (hSlbl lbl hlbl).1).1
    have hRcard : ((Finset.Ioc R_cur (2 * R_cur)).card : ℝ) = (R_cur : ℝ) := by
      rw [Nat.card_Ioc]; have : 2 * R_cur - R_cur = R_cur := by omega
      rw [this]
    have hEcard : ((sqfreeDyadic E).card : ℝ) ≤ 2 * E := by
      have hs : sqfreeDyadic E ⊆ Finset.Icc 1 ⌊2 * E⌋₊ := fun e he => by
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1
        have hfl1 : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by exact_mod_cast C.E1)
        exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hs).trans (by simp))).trans (Nat.floor_le (by positivity))
    have hLcard : ((dyadicIoc L).card : ℝ) ≤ 2 * L := by
      have hs : dyadicIoc L ⊆ Finset.Icc 1 ⌊2 * L⌋₊ := fun ℓ hℓ => by
        have h1 := (Finset.mem_Ioc.mp hℓ).1
        have hfl1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast C.L1)
        exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Ioc.mp hℓ).2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hs).trans (by simp))).trans (Nat.floor_le (by positivity))
    calc (S_lbl.card : ℝ) ≤ (Big.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (R_cur : ℝ) * (((sqfreeDyadic E).card : ℝ) * (((sqfreeDyadic E).card : ℝ) *
            (((dyadicIoc L).card : ℝ) * ((dyadicIoc L).card : ℝ)))) := by
          dsimp only [Big]; simp only [Finset.card_product, Nat.cast_mul, hRcard]
      _ ≤ (R_cur : ℝ) * ((2 * E) * ((2 * E) * ((2 * L) * (2 * L)))) := by gcongr
      _ = 16 * (R_cur : ℝ) * E ^ 2 * L ^ 2 := by ring
  have hpoly : (R_cur : ℝ) ^ 2 * E ^ 2 * L * (H_cur : ℝ) ^ 2 ≤ x ^ (9 : ℝ) := by
    have hR2 := C.R_le_x2
    have hE_x := C.E_le_x
    have hH_x := C.H_le_x
    have hL_x : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
    calc (R_cur : ℝ) ^ 2 * E ^ 2 * L * (H_cur : ℝ) ^ 2
        ≤ (x ^ (2 : ℝ)) ^ 2 * x ^ 2 * x * x ^ 2 := by gcongr
      _ = x ^ (9 : ℝ) := by rw [Real.rpow_two]; norm_cast; ring
  have hsave : x ^ (9 : ℝ) * x ^ (-(20 : ℝ)) ≤ x ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  calc (R_cur : ℝ) * ‖∑ lbl ∈ S_lbl, _‖
      ≤ (R_cur : ℝ) * ∑ _lbl ∈ S_lbl, (3200 * C_j * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (K * L) * K * L * x ^ (-(20 : ℝ))) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hper_lbl)) hRpos.le
    _ = (R_cur : ℝ) * ((S_lbl.card : ℝ) * (3200 * C_j * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (K * L) * K * L * x ^ (-(20 : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R_cur : ℝ) * ((16 * (R_cur : ℝ) * E ^ 2 * L ^ 2) *
          (3200 * C_j * M_w ^ 2 * (H_cur : ℝ) ^ 2 * (K * L) * K * L * x ^ (-(20 : ℝ)))) := by gcongr
    _ = (51200 * C_j * M_w ^ 2 * K ^ 2 * L ^ 3) * (((R_cur : ℝ) ^ 2 * E ^ 2 * L * (H_cur : ℝ) ^ 2) * x ^ (-(20 : ℝ))) := by ring
    _ ≤ (51200 * C_j * M_w ^ 2 * K ^ 2 * L ^ 3) * (x ^ (9 : ℝ) * x ^ (-(20 : ℝ))) := by gcongr
    _ ≤ (51200 * C_j * M_w ^ 2 * K ^ 2 * L ^ 3) * x ^ (-(2 : ℝ)) := by gcongr
    _ ≤ 10 ^ 6 * C_j * M_w ^ 2 * K ^ 2 * L ^ 3 * x ^ (-(2 : ℝ)) := by
        have hnn : 0 ≤ C_j * M_w ^ 2 * K ^ 2 * L ^ 3 * x ^ (-(2 : ℝ)) := by positivity
        nlinarith





end
end Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectral
