import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RationalPhaseMassPart1
namespace Conjectures.Goldbach.Maynard11over21.RationalPhaseMass
open Finset MeasureTheory Filter
open DistributionSwitch
open DistributionSwitch.Additive
open DistributionSwitch.Double
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open Erdos287.PairPrimeMoment Erdos287.SpectralProbe.ExchangeBudget
open scoped ComplexConjugate
noncomputable section
theorem norm_dirichlet_Icc_le_peak {L : ℝ} (hL : 1 ≤ L) (a b : ℤ) (α : ℝ)
    (hlen : ((Finset.Icc a b).card : ℝ) ≤ 3 * L) :
    ‖∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α)‖ ≤ 6 * L / (1 + L * δ α) := by
  have hδ : 0 ≤ δ α := δ_nonneg α
  have hden : 0 < 1 + L * δ α := by positivity
  by_cases hsmall : L * δ α ≤ 1
  · have htriv : ‖∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α)‖ ≤ ((Finset.Icc a b).card : ℝ) := by
      calc
        ‖∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α)‖
          ≤ ∑ n ∈ Finset.Icc a b, ‖phase ((n : ℝ) * α)‖ := norm_sum_le _ _
        _ = ∑ _n ∈ Finset.Icc a b, (1 : ℝ) := by simp [norm_phase]
        _ = ((Finset.Icc a b).card : ℝ) := by simp
    refine (htriv.trans hlen).trans ?_
    rw [le_div_iff₀ hden]
    nlinarith
  · push Not at hsmall
    have hα : δ α ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsmall
      linarith
    refine (norm_dirichlet_Icc_le_inv a b α hα).trans ?_
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * δ α) hden]
    nlinarith


private theorem abel_Icc_norm_le {a b : ℤ} (hab : a ≤ b) (f g : ℤ → ℂ)
    {M : ℝ} (_hM : 0 ≤ M)
    (hS : ∀ k : ℤ, a ≤ k → k ≤ b → ‖∑ n ∈ Finset.Icc a k, g n‖ ≤ M) :
    ‖∑ n ∈ Finset.Icc a b, f n * g n‖ ≤
      (‖f b‖ + ∑ n ∈ Finset.Ico a b, ‖f (n + 1) - f n‖) * M := by
  set S : ℤ → ℂ := fun k => ∑ n ∈ Finset.Icc a k, g n
  have hstep (k : ℤ) (hk : a < k) : g k = S k - S (k - 1) := by
    dsimp only [S]
    have hsplit : Finset.Icc a k = insert k (Finset.Icc a (k - 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Icc a (k - 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    ring
  have hid :
      ∑ n ∈ Finset.Icc a b, f n * g n =
        f b * S b - ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) * S n := by
    set N : ℕ := (b - a).toNat
    have hb_eq : b = a + (N : ℤ) := by omega
    rw [hb_eq]
    clear hb_eq hab hS
    induction N with
    | zero =>
      simp [S]
    | succ m ih =>
      have hIcc_succ : Finset.Icc a (a + ((m + 1 : ℕ) : ℤ)) =
          insert (a + ((m + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (m : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hIco_succ : Finset.Ico a (a + ((m + 1 : ℕ) : ℤ)) =
          insert (a + (m : ℤ)) (Finset.Ico a (a + (m : ℤ))) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot1 : a + ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (m : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      have hnot2 : a + (m : ℤ) ∉ Finset.Ico a (a + (m : ℤ)) := by
        simp only [Finset.mem_Ico]; omega
      rw [hIcc_succ, Finset.sum_insert hnot1, ih, hIco_succ, Finset.sum_insert hnot2]
      have hgm := hstep (a + ((m + 1 : ℕ) : ℤ)) (by omega)
      have hsub : a + ((m + 1 : ℕ) : ℤ) - 1 = a + (m : ℤ) := by omega
      have hadd : a + (m : ℤ) + 1 = a + ((m + 1 : ℕ) : ℤ) := by omega
      rw [hsub] at hgm
      rw [hgm, hadd]
      ring
  rw [hid]
  calc
    ‖f b * S b - ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) * S n‖
      ≤ ‖f b * S b‖ + ‖∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) * S n‖ := norm_sub_le _ _
    _ ≤ ‖f b‖ * ‖S b‖ + ∑ n ∈ Finset.Ico a b, ‖(f (n + 1) - f n) * S n‖ := by
        rw [norm_mul]
        exact add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ ‖f b‖ * M + ∑ n ∈ Finset.Ico a b, ‖f (n + 1) - f n‖ * M := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hS b hab le_rfl) (norm_nonneg _)) ?_
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hS n hn.1 hn.2.le) (norm_nonneg _)
    _ = (‖f b‖ + ∑ n ∈ Finset.Ico a b, ‖f (n + 1) - f n‖) * M := by
        rw [← Finset.sum_mul, add_mul]


theorem norm_lineSum_phase_le {L : ℝ} (hL : 1 ≤ L) (θ r b : ℝ) :
    ‖lineSum (positiveBox L) (fun n => phase ((n : ℝ) * θ)) r b‖ ≤
      12 * (1 + |r|) * (L / (1 + L * δ (θ + b))) := by
  unfold lineSum
  have heq :
      ∑ n ∈ positiveBox L, phase ((n : ℝ) * θ) * logPhase r n * phase ((n : ℝ) * b) =
        ∑ n ∈ positiveBox L, logPhase r n * phase ((n : ℝ) * (θ + b)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_add, phase_add]
    ring
  rw [heq]
  set A : ℤ := ⌈L⌉
  set B : ℤ := ⌊2 * L⌋
  change ‖∑ n ∈ Finset.Icc A B, logPhase r n * phase ((n : ℝ) * (θ + b))‖ ≤ _
  by_cases hAB : A ≤ B
  · have hA_ge : L ≤ (A : ℝ) := Int.le_ceil L
    have hB_le : (B : ℝ) ≤ 2 * L := Int.floor_le (2 * L)
    have hM_nonneg : 0 ≤ 6 * L / (1 + L * δ (θ + b)) := by
      have := δ_nonneg (θ + b)
      positivity
    have hS : ∀ k : ℤ, A ≤ k → k ≤ B →
        ‖∑ n ∈ Finset.Icc A k, phase ((n : ℝ) * (θ + b))‖ ≤ 6 * L / (1 + L * δ (θ + b)) := by
      intro k hkA hkB
      apply norm_dirichlet_Icc_le_peak hL A k (θ + b)
      have hcard : ((Finset.Icc A k).card : ℝ) = (k : ℝ) - (A : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnonneg : (0 : ℤ) ≤ k + 1 - A := by omega
        have hcast : (((k + 1 - A).toNat : ℤ) : ℝ) = ((k + 1 - A : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnonneg
        simpa [Nat.cast_add, Int.cast_add, Int.cast_sub] using
          (show (((k + 1 - A).toNat : ℕ) : ℝ) = (k : ℝ) - (A : ℝ) + 1 by
            have := hcast
            push_cast at this ⊢
            linarith)
      rw [hcard]
      have hk_le : (k : ℝ) ≤ 2 * L := (Int.cast_le.mpr hkB).trans hB_le
      linarith
    have habel := abel_Icc_norm_le hAB (fun n => logPhase r n) (fun n => phase ((n : ℝ) * (θ + b)))
      hM_nonneg hS
    have hfb : ‖logPhase r B‖ = 1 := logPhase_norm r B
    have hvar : ∑ n ∈ Finset.Ico A B, ‖logPhase r ((n + 1 : ℤ) : ℝ) - logPhase r (n : ℝ)‖ ≤ |r| := by
      have hterm : ∀ n ∈ Finset.Ico A B,
          ‖logPhase r ((n + 1 : ℤ) : ℝ) - logPhase r (n : ℝ)‖ ≤
            |r| * (Real.log ((n + 1 : ℤ) : ℝ) - Real.log (n : ℝ)) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) :=
          lt_of_lt_of_le (by positivity) (hA_ge.trans (Int.cast_le.mpr hn.1))
        exact norm_logPhase_sub_le r hn_pos (by push_cast; linarith)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have htel : ∑ n ∈ Finset.Ico A B, (Real.log ((n + 1 : ℤ) : ℝ) - Real.log (n : ℝ)) =
          Real.log (B : ℝ) - Real.log (A : ℝ) := by
        set N : ℕ := (B - A).toNat
        have hBA : B = A + (N : ℤ) := by omega
        rw [hBA]
        clear hBA hterm hS habel hfb hB_le hAB
        induction N with
        | zero => simp
        | succ m ih =>
          have hIco_succ : Finset.Ico A (A + ((m + 1 : ℕ) : ℤ)) =
              insert (A + (m : ℤ)) (Finset.Ico A (A + (m : ℤ))) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : A + (m : ℤ) ∉ Finset.Ico A (A + (m : ℤ)) := by
            simp only [Finset.mem_Ico]; omega
          rw [hIco_succ, Finset.sum_insert hnot, ih]
          have hadd : (A + (m : ℤ) + 1 : ℤ) = A + ((m + 1 : ℕ) : ℤ) := by omega
          rw [hadd]
          ring
      rw [htel]
      have hlog_le : Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 1 := by
        have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (by positivity) (hA_ge.trans (Int.cast_le.mpr hAB))
        have hA_pos : (0 : ℝ) < (A : ℝ) := lt_of_lt_of_le (by positivity) hA_ge
        rw [← Real.log_div hB_pos.ne' hA_pos.ne']
        have hdiv : (B : ℝ) / (A : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hA_pos]
          linarith
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        exact (Real.log_le_log (div_pos hB_pos hA_pos) hdiv).trans hlog2
      calc
        |r| * (Real.log (B : ℝ) - Real.log (A : ℝ)) ≤ |r| * 1 :=
          mul_le_mul_of_nonneg_left hlog_le (abs_nonneg r)
        _ = |r| := mul_one _
    refine habel.trans ?_
    rw [hfb]
    have hcomb : (1 + ∑ n ∈ Finset.Ico A B, ‖logPhase r ↑(n + 1) - logPhase r ↑n‖) ≤ 1 + |r| := by
      linarith
    calc
      (1 + ∑ n ∈ Finset.Ico A B, ‖logPhase r ↑(n + 1) - logPhase r ↑n‖) *
          (6 * L / (1 + L * δ (θ + b)))
        ≤ (1 + |r|) * (6 * L / (1 + L * δ (θ + b))) :=
          mul_le_mul_of_nonneg_right hcomb hM_nonneg
      _ ≤ 12 * (1 + |r|) * (L / (1 + L * δ (θ + b))) := by
          have h1 : (0 : ℝ) ≤ (1 + |r|) * (L / (1 + L * δ (θ + b))) := by
            have := δ_nonneg (θ + b)
            positivity
          calc
            (1 + |r|) * (6 * L / (1 + L * δ (θ + b)))
              = 6 * ((1 + |r|) * (L / (1 + L * δ (θ + b)))) := by ring
            _ ≤ 12 * ((1 + |r|) * (L / (1 + L * δ (θ + b)))) := by linarith
            _ = _ := by ring
  · rw [Finset.Icc_eq_empty hAB, Finset.sum_empty, norm_zero]
    have := δ_nonneg (θ + b)
    positivity


theorem peak_shift_le {L W : ℝ} (hL : 0 < L) (hW : 0 ≤ W) (α w : ℝ) (hw : |w| ≤ W / L) :
    L / (1 + L * δ (α - w)) ≤ (1 + W) * (L / (1 + L * δ α)) := by
  have h1 : δ α ≤ δ (α - w) + W / L := by
    have ha : α = (α - w) + w := by ring
    calc
      δ α = δ ((α - w) + w) := by rw [← ha]
      _ ≤ δ (α - w) + δ w := δ_add_le _ _
      _ ≤ δ (α - w) + |w| := add_le_add le_rfl (δ_le_abs w)
      _ ≤ δ (α - w) + W / L := add_le_add le_rfl hw
  have h2 : 1 + L * δ α ≤ (1 + W) * (1 + L * δ (α - w)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hL.le
    rw [mul_add, mul_div_cancel₀ _ hL.ne'] at hmul
    have hδ' : 0 ≤ L * δ (α - w) := mul_nonneg hL.le (δ_nonneg _)
    nlinarith
  have hd1 : 0 < 1 + L * δ (α - w) := by have := δ_nonneg (α - w); positivity
  have hd2 : 0 < 1 + L * δ α := by have := δ_nonneg α; positivity
  rw [mul_div_assoc', div_le_div_iff₀ hd1 hd2]
  nlinarith




def phaseUnitSum (q : ℕ) (L Y θ : ℝ) : ℝ :=
  ∑ d ∈ divisorsAt q L Y,
    (1 / ((q * d : ℕ) : ℝ)) *
      ∑ z ∈ unitRange (q * d),
        (L / (1 + L * δ (θ + coordinate z))) * (L / (1 + L * δ (θ - coordinate z⁻¹)))

theorem phaseUnitSum_nonneg (q : ℕ) {L : ℝ} (hL : 0 ≤ L) (Y θ : ℝ) :
    0 ≤ phaseUnitSum q L Y θ := by
  unfold phaseUnitSum
  refine Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun z _ => mul_nonneg ?_ ?_
  · have := δ_nonneg (θ + coordinate z); positivity
  · have := δ_nonneg (θ - coordinate z⁻¹); positivity



theorem surfaceMass_phase_le_unitSum {L Y W : ℝ} (hL : 1 ≤ L) (hY : 1 ≤ Y) (hW : 0 ≤ W)
    (q : ℕ+) (θ w : ℝ) (hw : |w| ≤ W / L) :
    surfaceMass q.pos Y (positiveBox L) (fun n => phase ((n : ℝ) * (θ - w)))
      (fun _ hn => (positiveBox_pos (by positivity) hn).ne') ≤
      16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + L / (q : ℕ)) * (3 * L) +
        144 * density6Cost * (1 + W) ^ 2 * phaseUnitSum q L Y θ) := by
  let a : ℤ → ℂ := fun n => phase ((n : ℝ) * (θ - w))
  let B : ℤ → ℂ := fun n => conj (a n)
  have hLpos : 0 < L := by positivity
  have hn_pos : ∀ n ∈ positiveBox L, 0 < n := fun _ hn => positiveBox_pos hLpos hn
  have hn_len : ∀ n ∈ positiveBox L, (n.natAbs : ℝ) ≤ 2 * L := by
    intro n hn
    have h1 := mem_positiveBox.mp hn
    have hpos : 0 ≤ n := (hn_pos n hn).le
    have habs : (n.natAbs : ℝ) = (n : ℝ) := by
      have h1 : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hpos
      simpa using congrArg (Int.cast (R := ℝ)) h1
    rw [habs]
    exact h1.2
  have hmass := fixed_mass_le_physical hLpos hY q (positiveBox L) a hn_pos hn_len
  refine hmass.trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  ·
    have hcoeff : coefficientMass (positiveBox L) a ≤ 3 * L := by
      unfold coefficientMass
      have hcard : ((positiveBox L).card : ℝ) ≤ 3 * L := by
        unfold positiveBox
        by_cases hAB : ⌈L⌉ ≤ ⌊2 * L⌋
        · rw [Int.card_Icc]
          have hnonneg : (0 : ℤ) ≤ ⌊2 * L⌋ + 1 - ⌈L⌉ := by omega
          have hcast : (((⌊2 * L⌋ + 1 - ⌈L⌉).toNat : ℕ) : ℝ) = (⌊2 * L⌋ : ℝ) - (⌈L⌉ : ℝ) + 1 := by
            have h1 : (((⌊2 * L⌋ + 1 - ⌈L⌉).toNat : ℤ) : ℝ) = ((⌊2 * L⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hnonneg
            push_cast at h1 ⊢
            linarith
          rw [hcast]
          have h1 := Int.le_ceil L
          have h2 := Int.floor_le (2 * L)
          linarith
        · rw [Finset.Icc_eq_empty hAB, Finset.card_empty, Nat.cast_zero]
          positivity
      calc
        ∑ n ∈ positiveBox L, ‖a n‖ ^ 2
          = ∑ _n ∈ positiveBox L, (1 : ℝ) := by simp [a, norm_phase]
        _ = ((positiveBox L).card : ℝ) := by simp
        _ ≤ 3 * L := hcard
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    gcongr
  ·
    have hB_eq : B = fun (n : ℤ) => phase ((n : ℝ) * (-(θ - w))) := by
      funext n
      simp only [B, a, conj_phase]
      congr 1
      ring
    rw [physical_eq_tests hLpos hY q B (fun _ hn => (hn_pos _ hn).ne')]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ d ∈ active q L Y,
        ‖weightedTest (q * d) Y (positiveBox L) B‖ ≤
          144 * density6Cost * (1 + W) ^ 2 *
            ((1 / (((q : ℕ) * (d : ℕ) : ℕ) : ℝ)) *
              ∑ z ∈ unitRange ((q : ℕ) * (d : ℕ)),
                (L / (1 + L * δ (θ + coordinate z))) *
                  (L / (1 + L * δ (θ - coordinate z⁻¹)))) := by
      intro d _
      rw [weightedTest_fourier (q * d) (zero_lt_one.trans_le hY) (positiveBox L) B hn_pos]
      set C_d : ℝ := (1 / (((q : ℕ) * (d : ℕ) : ℕ) : ℝ)) *
        ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
          (L / (1 + L * δ (θ + coordinate z))) * (L / (1 + L * δ (θ - coordinate z⁻¹)))
      have hCd_nonneg : 0 ≤ C_d := by
        dsimp only [C_d]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg ?_ ?_)
        · have := δ_nonneg (θ + coordinate z); positivity
        · have := δ_nonneg (θ - coordinate z⁻¹); positivity
      have hpt : ∀ r : ℝ,
          ‖Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y (q * d)) *
            mixedRectangle (q * d) (positiveBox L) B (r / 2)‖ ≤
          (144 * (1 + W) ^ 2 * C_d) * density6 r := by
        intro r
        rw [norm_mul, norm_mul, unitPhase_norm, mul_one, mixedRectangle_expansion,
          norm_mul, norm_inv, Complex.norm_natCast]
        have hsum_z :
            ‖∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
              lineSum (positiveBox L) B (r / 2) (-coordinate z) *
                star (lineSum (positiveBox L) B (-(r / 2)) (coordinate z⁻¹))‖ ≤
            144 * (1 + |r|) ^ 2 * (1 + W) ^ 2 *
              ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                (L / (1 + L * δ (θ + coordinate z))) *
                  (L / (1 + L * δ (θ - coordinate z⁻¹))) := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_mul, norm_star, hB_eq]
          have h1 := norm_lineSum_phase_le hL (-(θ - w)) (r / 2) (-coordinate z)
          have h2 := norm_lineSum_phase_le hL (-(θ - w)) (-(r / 2)) (coordinate z⁻¹)
          have hδ1 : δ (-(θ - w) + -coordinate z) = δ ((θ + coordinate z) - w) := by
            rw [show -(θ - w) + -coordinate z = -((θ + coordinate z) - w) by ring, δ_neg]
          have hδ2 : δ (-(θ - w) + coordinate z⁻¹) = δ ((θ - coordinate z⁻¹) - w) := by
            rw [show -(θ - w) + coordinate z⁻¹ = -((θ - coordinate z⁻¹) - w) by ring, δ_neg]
          rw [hδ1] at h1
          rw [hδ2] at h2
          have hp1 := peak_shift_le hLpos hW (θ + coordinate z) w hw
          have hp2 := peak_shift_le hLpos hW (θ - coordinate z⁻¹) w hw
          have hr1 : 1 + |r / 2| ≤ 1 + |r| := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_nonneg r]
          have hr2 : 1 + |-(r / 2)| ≤ 1 + |r| := by
            rw [abs_neg]
            exact hr1
          have h1' : ‖lineSum (positiveBox L) (fun n => phase (↑n * -(θ - w))) (r / 2) (-coordinate z)‖ ≤
              12 * (1 + |r|) * (1 + W) * (L / (1 + L * δ (θ + coordinate z))) := by
            refine h1.trans ?_
            have := δ_nonneg ((θ + coordinate z) - w)
            calc
              12 * (1 + |r / 2|) * (L / (1 + L * δ ((θ + coordinate z) - w)))
                ≤ 12 * (1 + |r|) * ((1 + W) * (L / (1 + L * δ (θ + coordinate z)))) :=
                  mul_le_mul (by gcongr) hp1 (by positivity) (by positivity)
              _ = _ := by ring
          have h2' : ‖lineSum (positiveBox L) (fun n => phase (↑n * -(θ - w))) (-(r / 2)) (coordinate z⁻¹)‖ ≤
              12 * (1 + |r|) * (1 + W) * (L / (1 + L * δ (θ - coordinate z⁻¹))) := by
            refine h2.trans ?_
            have := δ_nonneg ((θ - coordinate z⁻¹) - w)
            calc
              12 * (1 + |-(r / 2)|) * (L / (1 + L * δ ((θ - coordinate z⁻¹) - w)))
                ≤ 12 * (1 + |r|) * ((1 + W) * (L / (1 + L * δ (θ - coordinate z⁻¹)))) :=
                  mul_le_mul (by gcongr) hp2 (by positivity) (by positivity)
              _ = _ := by ring
          have hprod := mul_le_mul h1' h2' (norm_nonneg _) (by
            have := δ_nonneg (θ + coordinate z); positivity)
          exact hprod.trans_eq (by ring)
        have hpow6 : (1 + |r|) ^ 2 ≤ (1 + |r|) ^ 6 :=
          pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by decide)
        have hqd_cast : (((q * d : ℕ+) : ℕ) : ℝ) = (((q : ℕ) * (d : ℕ) : ℕ) : ℝ) := by
          simp
        rw [hqd_cast]
        calc
          ‖Tests.densityFourierDensity r‖ *
              ((((q : ℕ) * (d : ℕ) : ℕ) : ℝ)⁻¹ *
                ‖∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                  lineSum (positiveBox L) B (r / 2) (-coordinate z) *
                    star (lineSum (positiveBox L) B (-(r / 2)) (coordinate z⁻¹))‖)
            ≤ ‖Tests.densityFourierDensity r‖ *
                ((((q : ℕ) * (d : ℕ) : ℕ) : ℝ)⁻¹ *
                  (144 * (1 + |r|) ^ 2 * (1 + W) ^ 2 *
                    ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                      (L / (1 + L * δ (θ + coordinate z))) *
                        (L / (1 + L * δ (θ - coordinate z⁻¹))))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_z (by positivity)) (norm_nonneg _)
          _ = (144 * (1 + W) ^ 2 * C_d) * ((1 + |r|) ^ 2 * ‖Tests.densityFourierDensity r‖) := by
              dsimp only [C_d]; ring
          _ ≤ (144 * (1 + W) ^ 2 * C_d) * density6 r := by
              unfold density6
              gcongr
      have hint_rhs : Integrable (fun r : ℝ => (144 * (1 + W) ^ 2 * C_d) * density6 r) :=
        density6_integrable.const_mul _
      calc
        ‖∫ r : ℝ, Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y (q * d)) *
            mixedRectangle (q * d) (positiveBox L) B (r / 2)‖
          ≤ ∫ r : ℝ, ‖Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y (q * d)) *
              mixedRectangle (q * d) (positiveBox L) B (r / 2)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r : ℝ, (144 * (1 + W) ^ 2 * C_d) * density6 r := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              hint_rhs (Eventually.of_forall hpt)
        _ = (144 * (1 + W) ^ 2 * C_d) * density6Cost := by
            rw [integral_const_mul, density6Cost]
        _ = 144 * density6Cost * (1 + W) ^ 2 * C_d := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hmap :
        ∑ d ∈ active q L Y,
            (1 / (((q : ℕ) * (d : ℕ) : ℕ) : ℝ)) *
              ∑ z ∈ unitRange ((q : ℕ) * (d : ℕ)),
                (L / (1 + L * δ (θ + coordinate z))) *
                  (L / (1 + L * δ (θ - coordinate z⁻¹))) =
          phaseUnitSum q L Y θ := by
      unfold phaseUnitSum
      rw [← active_eq q L Y, Finset.sum_image]
      intro d₁ _ d₂ _ h
      exact Subtype.ext h
    rw [hmap]



private theorem eight_pi_exp10_le : 8 * Real.pi * Real.exp 10 ≤ 10 ^ 7 := by
  have he := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 10
  norm_num [Real.exp_one_pow] at he
  calc
    8 * Real.pi * Real.exp 10 ≤ 8 * 4 * 59049 := by
      have := Real.pi_lt_four.le
      gcongr
    _ ≤ 10 ^ 7 := by norm_num


private theorem card_cong_Icc_le {q : ℕ} (hq : 0 < q) (u : ℤ) {B : ℝ} (hB : 0 ≤ B) :
    (((Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun v : ℤ => (q : ℤ) ∣ (u - v))).card : ℝ) ≤
      2 * B / (q : ℝ) + 1 := by
  let S := (Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun v : ℤ => (q : ℤ) ∣ (u - v))
  let lo : ℤ := ⌈((u - ⌊B⌋ : ℤ) : ℝ) / (q : ℝ)⌉
  let hi : ℤ := ⌊((u + ⌊B⌋ : ℤ) : ℝ) / (q : ℝ)⌋
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqZ : (q : ℤ) ≠ 0 := by omega
  have hmap : S.card ≤ (Finset.Icc lo hi).card := by
    refine Finset.card_le_card_of_injOn (fun v => (u - v) / (q : ℤ)) ?_ ?_
    · intro v hv
      rw [Finset.mem_coe] at hv
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hv
      obtain ⟨⟨hv1, hv2⟩, ⟨t, ht⟩⟩ := hv
      have hdiv : (u - v) / (q : ℤ) = t := by
        rw [ht, Int.mul_ediv_cancel_left t hqZ]
      dsimp only
      rw [hdiv, Finset.mem_coe, Finset.mem_Icc]
      have hlo : (u - ⌊B⌋ : ℤ) ≤ (q : ℤ) * t := by omega
      have hhi : (q : ℤ) * t ≤ (u + ⌊B⌋ : ℤ) := by omega
      constructor
      · refine Int.ceil_le.mpr ?_
        rw [div_le_iff₀ hqR]
        have : ((u - ⌊B⌋ : ℤ) : ℝ) ≤ ((q : ℤ) * t : ℤ) := by exact_mod_cast hlo
        push_cast at this ⊢
        linarith
      · refine Int.le_floor.mpr ?_
        rw [le_div_iff₀ hqR]
        have : (((q : ℤ) * t : ℤ) : ℝ) ≤ ((u + ⌊B⌋ : ℤ) : ℝ) := by exact_mod_cast hhi
        push_cast at this ⊢
        linarith
    · intro v₁ hv₁ v₂ hv₂ heq
      rw [Finset.mem_coe] at hv₁ hv₂
      simp only [S, Finset.mem_filter] at hv₁ hv₂
      obtain ⟨t₁, ht₁⟩ := hv₁.2
      obtain ⟨t₂, ht₂⟩ := hv₂.2
      dsimp only at heq
      rw [ht₁, ht₂, Int.mul_ediv_cancel_left _ hqZ, Int.mul_ediv_cancel_left _ hqZ] at heq
      have : (q : ℤ) * t₁ = (q : ℤ) * t₂ := by rw [heq]
      linarith
  refine (Nat.cast_le.mpr hmap).trans ?_
  by_cases hlh : lo ≤ hi
  · rw [Int.card_Icc]
    have hnn : (0 : ℤ) ≤ hi + 1 - lo := by omega
    have hcast : (((hi + 1 - lo).toNat : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      have h1 : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      push_cast at h1 ⊢
      linarith
    rw [hcast]
    have h1 : ((u - ⌊B⌋ : ℤ) : ℝ) / (q : ℝ) ≤ (lo : ℝ) := Int.le_ceil _
    have h2 : (hi : ℝ) ≤ ((u + ⌊B⌋ : ℤ) : ℝ) / (q : ℝ) := Int.floor_le _
    have hfl : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
    calc
      (hi : ℝ) - (lo : ℝ) + 1
        ≤ ((u + ⌊B⌋ : ℤ) : ℝ) / (q : ℝ) - ((u - ⌊B⌋ : ℤ) : ℝ) / (q : ℝ) + 1 := by linarith
      _ = 2 * (⌊B⌋ : ℝ) / (q : ℝ) + 1 := by push_cast; ring
      _ ≤ 2 * B / (q : ℝ) + 1 := by gcongr
  · rw [Finset.Icc_eq_empty hlh, Finset.card_empty, Nat.cast_zero]
    positivity


private theorem harmonic_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hm : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm2.ne' hm1.ne']
        have hinv : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hlog_neg := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
        have hlog_inv : Real.log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
            -Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hm1.ne' hm2.ne', Real.log_div hm2.ne' hm1.ne']; ring
        rw [hlog_inv, hinv] at hlog_neg
        linarith
      linarith [ih hm]


private theorem natLog2_add_one_le (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 + 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hmul : (Nat.log 2 n : ℝ) * (1 / 2) ≤ Real.log (n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)) hlog
  push_cast
  linarith


private theorem geom_half_sum_le (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (2 : ℝ) ^ k) ≤ 2 := by
  have h : ∑ k ∈ Finset.range (K + 1), ((1 / 2 : ℝ)) ^ k = 2 - 2 * ((1 / 2 : ℝ)) ^ (K + 1) := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    ring
  have heq : (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (2 : ℝ) ^ k) =
      ∑ k ∈ Finset.range (K + 1), ((1 / 2 : ℝ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow]
  rw [heq, h]
  have : 0 ≤ ((1 / 2 : ℝ)) ^ (K + 1) := by positivity
  linarith


private theorem geom_two_sum_le (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k) ≤ 2 * (2 : ℝ) ^ K := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  ring_nf
  linarith


structure PhaseFamily {ι : Type*} (Idx : Finset ι)
    (fVal q1Val nProd μVal : ι → ℕ)
    (L Y F Q₁ R' T M_fib C_q1 : ℝ) : Prop where
  hL : 1 ≤ L
  hY : 1 ≤ Y
  hF : 1 ≤ F
  hQ₁ : 1 ≤ Q₁
  hR' : 1 ≤ R'
  hT : 1 ≤ T
  hM_fib : 0 ≤ M_fib
  hC_q1 : 0 ≤ C_q1
  hf : ∀ i ∈ Idx, F ≤ (fVal i : ℝ) ∧ (fVal i : ℝ) ≤ 16 * F
  hq₁ : ∀ i ∈ Idx, Q₁ ≤ (q1Val i : ℝ) ∧ (q1Val i : ℝ) ≤ 4 * Q₁
  hn : ∀ i ∈ Idx, R' ≤ (nProd i : ℝ) ∧ (nProd i : ℝ) ≤ 8 * R'
  hμ_lt : ∀ i ∈ Idx, μVal i < fVal i * q1Val i
  hcop_n : ∀ i ∈ Idx, Nat.Coprime (nProd i) (q1Val i)
  hcop_μ : ∀ i ∈ Idx, Nat.Coprime (μVal i) (q1Val i)
  h_fib : ∀ f₀ q₁₀ n₀ : ℕ,
    ((Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀ ∧ nProd i = n₀)).card : ℝ) ≤ M_fib
  h_cong : ∀ q₁₀ : ℕ, ((Idx.filter (fun i => q1Val i = q₁₀)).card : ℝ) ≤ C_q1
  h_tau : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 10 ^ 24 * (Q₁ * L * Y) ^ 2 →
    (n.divisors.card : ℝ) ≤ T

namespace PhaseFamily

variable {ι : Type*} {Idx : Finset ι} {fVal q1Val nProd μVal : ι → ℕ}
variable {L Y F Q₁ R' T M_fib C_q1 : ℝ}

theorem fVal_pos (pf : PhaseFamily Idx fVal q1Val nProd μVal L Y F Q₁ R' T M_fib C_q1)
    {i : ι} (hi : i ∈ Idx) : 0 < fVal i := by
  have h : (0 : ℝ) < (fVal i : ℝ) := lt_of_lt_of_le (by linarith [pf.hF]) (pf.hf i hi).1
  exact_mod_cast h

theorem q1Val_pos (pf : PhaseFamily Idx fVal q1Val nProd μVal L Y F Q₁ R' T M_fib C_q1)
    {i : ι} (hi : i ∈ Idx) : 0 < q1Val i := by
  have h : (0 : ℝ) < (q1Val i : ℝ) := lt_of_lt_of_le (by linarith [pf.hQ₁]) (pf.hq₁ i hi).1
  exact_mod_cast h

theorem nProd_pos (pf : PhaseFamily Idx fVal q1Val nProd μVal L Y F Q₁ R' T M_fib C_q1)
    {i : ι} (hi : i ∈ Idx) : 0 < nProd i := by
  have h : (0 : ℝ) < (nProd i : ℝ) := lt_of_lt_of_le (by linarith [pf.hR']) (pf.hn i hi).1
  exact_mod_cast h

theorem level_pos (pf : PhaseFamily Idx fVal q1Val nProd μVal L Y F Q₁ R' T M_fib C_q1)
    {i : ι} (hi : i ∈ Idx) : 0 < fVal i * nProd i :=
  Nat.mul_pos (pf.fVal_pos hi) (pf.nProd_pos hi)


def uVal {c : ℕ} (z : (ZMod c)ˣ) : ℕ := (z : ZMod c).val


def uInvVal {c : ℕ} (z : (ZMod c)ˣ) : ℕ := ((z⁻¹ : (ZMod c)ˣ) : ZMod c).val


def peakU (f q₁ c' μ zVal : ℕ) : ℤ :=
  ((c' * μ + q₁ * zVal : ℕ) : ℤ) -
    round (((c' * μ + q₁ * zVal : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) * ((f * c' * q₁ : ℕ) : ℤ)


def peakV (f q₁ c' μ zInvVal : ℕ) : ℤ :=
  ((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) -
    round ((((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) *
      ((f * c' * q₁ : ℕ) : ℤ)


def peakM1 (f q₁ c' μ zVal : ℕ) : ℤ :=
  round (((c' * μ + q₁ * zVal : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ))


def peakM2 (f q₁ c' μ zInvVal : ℕ) : ℤ :=
  round ((((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ))

theorem peakM1_mem {f q₁ c' μ zVal : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (hμ : μ < f * q₁) (hz : zVal < f * c') :
    peakM1 f q₁ c' μ zVal ∈ Finset.Icc (0 : ℤ) 2 := by
  unfold peakM1
  set r : ℝ := ((c' * μ + q₁ * zVal : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)
  have hDpos : (0 : ℝ) < ((f * c' * q₁ : ℕ) : ℝ) := by positivity
  have hx0 : 0 ≤ r := by positivity
  have hx2 : r < 2 := by
    dsimp only [r]
    rw [div_lt_iff₀ hDpos]
    have h1 : c' * μ < c' * (f * q₁) := Nat.mul_lt_mul_of_pos_left hμ hc'
    have h2 : q₁ * zVal < q₁ * (f * c') := Nat.mul_lt_mul_of_pos_left hz hq₁
    have hsum : c' * μ + q₁ * zVal < 2 * (f * c' * q₁) := by
      have : c' * (f * q₁) + q₁ * (f * c') = 2 * (f * c' * q₁) := by ring
      omega
    exact_mod_cast hsum
  have hr := abs_le.mp (abs_sub_round r)
  rw [Finset.mem_Icc]
  constructor
  · have hgt : (-1 : ℝ) < (round r : ℝ) := by linarith
    have : (-1 : ℤ) < round r := by exact_mod_cast hgt
    omega
  · have hlt : (round r : ℝ) < (3 : ℝ) := by linarith
    have : round r < (3 : ℤ) := by exact_mod_cast hlt
    omega

theorem peakU_abs_le {f q₁ c' μ zVal : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c') :
    |(peakU f q₁ c' μ zVal : ℝ)| ≤ ((f * c' * q₁ : ℕ) : ℝ) / 2 := by
  unfold peakU
  set D : ℝ := ((f * c' * q₁ : ℕ) : ℝ)
  set x : ℝ := ((c' * μ + q₁ * zVal : ℕ) : ℝ)
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hr := abs_sub_round (x / D)
  have hcast : (((((c' * μ + q₁ * zVal : ℕ) : ℤ) -
      round (x / D) * ((f * c' * q₁ : ℕ) : ℤ)) : ℤ) : ℝ) = (x / D - round (x / D)) * D := by
    dsimp only [x, D]
    push_cast
    field_simp
  rw [hcast, abs_mul, abs_of_pos hDpos]
  nlinarith

theorem peakV_abs_le {f q₁ c' μ zInvVal : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c') :
    |(peakV f q₁ c' μ zInvVal : ℝ)| ≤ ((f * c' * q₁ : ℕ) : ℝ) / 2 := by
  unfold peakV
  set D : ℝ := ((f * c' * q₁ : ℕ) : ℝ)
  set x : ℝ := (((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) : ℝ)
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hr := abs_sub_round (x / D)
  have hcast : (((((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) -
      round (x / D) * ((f * c' * q₁ : ℕ) : ℤ)) : ℤ) : ℝ) = (x / D - round (x / D)) * D := by
    dsimp only [x, D]
    push_cast
    field_simp
  rw [hcast, abs_mul, abs_of_pos hDpos]
  nlinarith

theorem delta_add_eq_peakU {f q₁ c' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (z : (ZMod (f * c'))ˣ) :
    δ ((μ : ℝ) / ((f * q₁ : ℕ) : ℝ) + coordinate z) =
      |(peakU f q₁ c' μ (uVal z) : ℝ)| / ((f * c' * q₁ : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < ((f * c' * q₁ : ℕ) : ℝ) := by positivity
  have hfrac : (μ : ℝ) / ((f * q₁ : ℕ) : ℝ) + coordinate z =
      ((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) := by
    unfold coordinate uVal
    push_cast
    have hf0 : (f : ℝ) ≠ 0 := by positivity
    have hq0 : (q₁ : ℝ) ≠ 0 := by positivity
    have hc0 : (c' : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hfrac, δ, peakU]
  have hsub : ((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) -
      (round (((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) : ℝ) =
      ((((c' * μ + q₁ * uVal z : ℕ) : ℤ) -
        round (((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) *
          ((f * c' * q₁ : ℕ) : ℤ) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [hsub, abs_div, abs_of_pos hDpos]

theorem delta_sub_eq_peakV {f q₁ c' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (z : (ZMod (f * c'))ˣ) :
    δ ((μ : ℝ) / ((f * q₁ : ℕ) : ℝ) - coordinate z⁻¹) =
      |(peakV f q₁ c' μ (uInvVal z) : ℝ)| / ((f * c' * q₁ : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < ((f * c' * q₁ : ℕ) : ℝ) := by positivity
  have hfrac : (μ : ℝ) / ((f * q₁ : ℕ) : ℝ) - coordinate z⁻¹ =
      ((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) := by
    unfold coordinate uInvVal
    push_cast
    have hf0 : (f : ℝ) ≠ 0 := by positivity
    have hq0 : (q₁ : ℝ) ≠ 0 := by positivity
    have hc0 : (c' : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hfrac, δ, peakV]
  have hsub : ((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) -
      (round (((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) : ℝ) =
      ((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) -
        round (((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) *
          ((f * c' * q₁ : ℕ) : ℤ) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [hsub, abs_div, abs_of_pos hDpos]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]


theorem q1_dvd_peakU_sub_peakV (f q₁ c' μ zVal zInvVal : ℕ) :
    (q₁ : ℤ) ∣ (peakU f q₁ c' μ zVal - peakV f q₁ c' μ zInvVal) := by
  unfold peakU peakV
  refine ⟨(zVal : ℤ) + (zInvVal : ℤ) -
    (peakM1 f q₁ c' μ zVal - peakM2 f q₁ c' μ zInvVal) * ((f * c' : ℕ) : ℤ), ?_⟩
  unfold peakM1 peakM2
  push_cast
  ring


theorem c'_dvd_peakU_mul_peakV_add_sq {f q₁ c' μ : ℕ} (hf : 0 < f) (hc' : 0 < c')
    (z : (ZMod (f * c'))ˣ) :
    (c' : ℤ) ∣ (peakU f q₁ c' μ (uVal z) * peakV f q₁ c' μ (uInvVal z) + ((q₁ : ℤ) ^ 2)) := by
  have : NeZero (f * c') := ⟨(Nat.mul_pos hf hc').ne'⟩
  have hinv_zmod : ((uVal z : ℕ) : ZMod (f * c')) * ((uInvVal z : ℕ) : ZMod (f * c')) = 1 := by
    unfold uVal uInvVal
    simp only [ZMod.natCast_zmod_val]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc'_dvd_z : (c' : ℤ) ∣ ((uVal z : ℤ) * (uInvVal z : ℤ) - 1) := by
    have hz : ((((uVal z : ℤ) * (uInvVal z : ℤ) - 1 : ℤ)) : ZMod (f * c')) = 0 := by
      push_cast
      rw [hinv_zmod, sub_self]
    have hdvd : ((f * c' : ℕ) : ℤ) ∣ ((uVal z : ℤ) * (uInvVal z : ℤ) - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact (dvd_mul_left (c' : ℤ) (f : ℤ)).trans (by simpa [Nat.cast_mul] using hdvd)
  obtain ⟨k, hk⟩ := hc'_dvd_z
  unfold peakU peakV
  set m₁ := round (((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ))
  set m₂ := round ((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ))
  set a₁ : ℤ := (μ : ℤ) - m₁ * (f : ℤ) * (q₁ : ℤ)
  set a₂ : ℤ := (μ : ℤ) - m₂ * (f : ℤ) * (q₁ : ℤ)
  have hu : ((c' * μ + q₁ * uVal z : ℕ) : ℤ) - m₁ * ((f * c' * q₁ : ℕ) : ℤ) =
      (q₁ : ℤ) * (uVal z : ℤ) + (c' : ℤ) * a₁ := by
    dsimp only [a₁]; push_cast; ring
  have hv : ((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) - m₂ * ((f * c' * q₁ : ℕ) : ℤ) =
      -(q₁ : ℤ) * (uInvVal z : ℤ) + (c' : ℤ) * a₂ := by
    dsimp only [a₂]; push_cast; ring
  rw [hu, hv]
  have hprod :
      ((q₁ : ℤ) * (uVal z : ℤ) + (c' : ℤ) * a₁) *
        (-(q₁ : ℤ) * (uInvVal z : ℤ) + (c' : ℤ) * a₂) + (q₁ : ℤ) ^ 2 =
      -(q₁ : ℤ) ^ 2 * ((uVal z : ℤ) * (uInvVal z : ℤ) - 1) +
        (c' : ℤ) * ((q₁ : ℤ) * (uVal z : ℤ) * a₂ -
          (q₁ : ℤ) * (uInvVal z : ℤ) * a₁ + (c' : ℤ) * a₁ * a₂) := by ring
  rw [hprod, hk]
  exact ⟨-(q₁ : ℤ) ^ 2 * k + ((q₁ : ℤ) * (uVal z : ℤ) * a₂ -
    (q₁ : ℤ) * (uInvVal z : ℤ) * a₁ + (c' : ℤ) * a₁ * a₂), by ring⟩


theorem q1_dvd_d_sq_of_singular {f q₁ n₀ d μ zVal zInvVal : ℕ}
    (hcop_n : Nat.Coprime n₀ q₁) (hcop_μ : Nat.Coprime μ q₁)
    (hzero : peakU f q₁ (n₀ * d) μ zVal * peakV f q₁ (n₀ * d) μ zInvVal + ((q₁ : ℤ) ^ 2) = 0) :
    q₁ ∣ d ^ 2 := by
  have hu_mod : (q₁ : ℤ) ∣ (peakU f q₁ (n₀ * d) μ zVal - ((n₀ * d * μ : ℕ) : ℤ)) := by
    unfold peakU
    refine ⟨(zVal : ℤ) - peakM1 f q₁ (n₀ * d) μ zVal * ((f * (n₀ * d) : ℕ) : ℤ), ?_⟩
    unfold peakM1; push_cast; ring
  have hv_mod : (q₁ : ℤ) ∣ (peakV f q₁ (n₀ * d) μ zInvVal - ((n₀ * d * μ : ℕ) : ℤ)) := by
    unfold peakV
    refine ⟨-(zInvVal : ℤ) - peakM2 f q₁ (n₀ * d) μ zInvVal * ((f * (n₀ * d) : ℕ) : ℤ), ?_⟩
    unfold peakM2; push_cast; ring
  obtain ⟨k₁, hk₁⟩ := hu_mod
  obtain ⟨k₂, hk₂⟩ := hv_mod
  have h1 : peakU f q₁ (n₀ * d) μ zVal = ((n₀ * d * μ : ℕ) : ℤ) + (q₁ : ℤ) * k₁ := by linarith
  have h2 : peakV f q₁ (n₀ * d) μ zInvVal = ((n₀ * d * μ : ℕ) : ℤ) + (q₁ : ℤ) * k₂ := by linarith
  rw [h1, h2] at hzero
  have hdvdZ : (q₁ : ℤ) ∣ ((n₀ * d * μ : ℕ) : ℤ) ^ 2 := by
    refine ⟨-(k₁ * ((n₀ * d * μ : ℕ) : ℤ) + k₂ * ((n₀ * d * μ : ℕ) : ℤ) +
      (q₁ : ℤ) * k₁ * k₂ + (q₁ : ℤ)), ?_⟩
    linarith
  have hdvdN : q₁ ∣ (n₀ * d * μ) ^ 2 := by
    exact_mod_cast hdvdZ
  have hrew : (n₀ * d * μ) ^ 2 = (n₀ * μ) ^ 2 * d ^ 2 := by ring
  rw [hrew] at hdvdN
  have hcop : Nat.Coprime q₁ ((n₀ * μ) ^ 2) :=
    (hcop_n.symm.mul_right hcop_μ.symm).pow_right 2
  exact hcop.dvd_of_dvd_mul_left hdvdN


theorem z_eq_of_peakU_eq {f q₁ c' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (z₁ z₂ : (ZMod (f * c'))ˣ)
    (hu : peakU f q₁ c' μ (uVal z₁) = peakU f q₁ c' μ (uVal z₂))
    (hm : peakM1 f q₁ c' μ (uVal z₁) = peakM1 f q₁ c' μ (uVal z₂)) :
    z₁ = z₂ := by
  have : NeZero (f * c') := ⟨(Nat.mul_pos hf hc').ne'⟩
  unfold peakU at hu
  change (((c' * μ + q₁ * uVal z₁ : ℕ) : ℤ) -
      peakM1 f q₁ c' μ (uVal z₁) * ((f * c' * q₁ : ℕ) : ℤ)) =
    (((c' * μ + q₁ * uVal z₂ : ℕ) : ℤ) -
      peakM1 f q₁ c' μ (uVal z₂) * ((f * c' * q₁ : ℕ) : ℤ)) at hu
  rw [hm] at hu
  have hqZ : (q₁ : ℤ) ≠ 0 := by omega
  have hvalZ : (uVal z₁ : ℤ) = (uVal z₂ : ℤ) := by
    have : (q₁ : ℤ) * (uVal z₁ : ℤ) = (q₁ : ℤ) * (uVal z₂ : ℤ) := by
      push_cast at hu
      linarith
    exact mul_left_cancel₀ hqZ this
  have hval : uVal z₁ = uVal z₂ := by exact_mod_cast hvalZ
  ext
  exact (ZMod.val_injective (f * c')) hval


private theorem card_mul_dvd_le {N : ℕ} (hN : 0 < N) {T : ℝ}
    (h_tau : ∀ m : ℕ, 1 ≤ m → m ≤ N → (m.divisors.card : ℝ) ≤ T) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ N)).card : ℝ) ≤
      T ^ 2 := by
  have hsub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ N) ⊆
      N.divisors.biUnion (fun c => c.divisors.image (fun d => (c / d, d))) := by
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_image, Nat.mem_divisors] at hab ⊢
    refine ⟨a * b, ⟨hab.2, hN.ne'⟩, b, ⟨dvd_mul_left b a, (Nat.mul_pos hab.1.1.1 hab.1.2.1).ne'⟩, ?_⟩
    simp [Nat.mul_div_cancel a hab.1.2.1]
  have hcard :
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ N)).card : ℝ) ≤
        ∑ c ∈ N.divisors, (c.divisors.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := h1.trans Finset.card_biUnion_le
    have h3 : (∑ c ∈ N.divisors, (c.divisors.image (fun d => (c / d, d))).card) ≤
        ∑ c ∈ N.divisors, c.divisors.card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    exact_mod_cast h2.trans h3
  refine hcard.trans ?_
  have hbound : ∑ c ∈ N.divisors, (c.divisors.card : ℝ) ≤ ∑ _c ∈ N.divisors, T := by
    refine Finset.sum_le_sum fun c hc => ?_
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hc
    have hcpos : 1 ≤ c := Nat.pos_of_dvd_of_pos hdvd hN
    have hcle : c ≤ N := Nat.le_of_dvd hN hdvd
    exact h_tau c hcpos hcle
  refine hbound.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hNtau := h_tau N hN le_rfl
  have hT0 : 0 ≤ T := (Nat.cast_nonneg _).trans hNtau
  nlinarith



private theorem offSingular_fiber_sum_le
    (pf : PhaseFamily Idx fVal q1Val nProd μVal L Y F Q₁ R' T M_fib C_q1)
    (f₀ q₁₀ : ℕ) (u₀ v₀ m₁₀ : ℤ)
    (_hf₀ : 0 < f₀) (_hq₁₀ : 0 < q₁₀)
    (hnonzero : u₀ * v₀ + (q₁₀ : ℤ) ^ 2 ≠ 0)
    (hN_bound : ((u₀ * v₀ + (q₁₀ : ℤ) ^ 2).natAbs : ℝ) ≤ 10 ^ 24 * (Q₁ * L * Y) ^ 2)
    (D_top : ℕ) :
    (∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
      ∑ d ∈ Finset.Icc 1 D_top,
        (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
          peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
          peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
          peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)) ≤
      T ^ 2 * M_fib := by
  set N : ℕ := (u₀ * v₀ + (q₁₀ : ℤ) ^ 2).natAbs
  have hNpos : 0 < N := Int.natAbs_pos.mpr hnonzero

  have hinner : ∀ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀), ∀ d ∈ Finset.Icc 1 D_top,
      (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
        peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
        peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
        peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ) ≤
      if nProd i * d ∣ N then 1 else 0 := by
    intro i hi d hd
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Icc] at hd
    set Zf := (unitRange (fVal i * (nProd i * d))).filter (fun z =>
      peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
      peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
      peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)
    by_cases hne : Zf.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      simp only [Zf, Finset.mem_filter] at hz₀
      have hcdvd := c'_dvd_peakU_mul_peakV_add_sq (q₁ := q1Val i) (μ := μVal i)
        (pf.fVal_pos hi.1) (Nat.mul_pos (pf.nProd_pos hi.1) hd.1) z₀
      rw [hz₀.2.1, hz₀.2.2.1, hi.2.2] at hcdvd
      have hdvdN : nProd i * d ∣ N := Int.natCast_dvd.mp hcdvd
      rw [ite_eq_left hdvdN]
      have hcard1 : Zf.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
        simp only [Zf, Finset.mem_filter] at hz₁ hz₂
        exact z_eq_of_peakU_eq (pf.fVal_pos hi.1) (pf.q1Val_pos hi.1)
          (Nat.mul_pos (pf.nProd_pos hi.1) hd.1) z₁ z₂
          (hz₁.2.1.trans hz₂.2.1.symm) (hz₁.2.2.2.trans hz₂.2.2.2.symm)
      exact_mod_cast hcard1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun d hd => hinner i hi d hd).trans ?_

  set P := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ N)
  have hgroup :
      (∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
        ∑ d ∈ Finset.Icc 1 D_top, (if nProd i * d ∣ N then (1 : ℝ) else 0)) ≤
      ∑ p ∈ P, ((Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀ ∧ nProd i = p.1)).card : ℝ) := by
    rw [Finset.sum_comm]

    have h1 :
        ∑ d ∈ Finset.Icc 1 D_top,
          ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
            (if nProd i * d ∣ N then (1 : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 D_top,
          ∑ i ∈ (Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀)).filter (fun i => nProd i * d ∣ N),
            (1 : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
    rw [h1]
    have h2 :
        (∑ d ∈ Finset.Icc 1 D_top,
          ∑ i ∈ (Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀)).filter (fun i => nProd i * d ∣ N),
            (1 : ℝ)) =
        (((Finset.Icc 1 D_top).sigma fun d =>
          (Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀)).filter (fun i => nProd i * d ∣ N)).card : ℝ) := by
      simp [Finset.card_sigma]
    rw [h2]
    have h3 :
        (((Finset.Icc 1 D_top).sigma fun d =>
          (Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀)).filter (fun i => nProd i * d ∣ N)).card : ℝ) ≤
        ((P.sigma fun p => Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀ ∧ nProd i = p.1)).card : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun x => ⟨(nProd x.2, x.1), x.2⟩) ?_ ?_)
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, P,
          Finset.mem_product] at hx ⊢
        obtain ⟨⟨hd1, _⟩, ⟨⟨hiIdx, hf, hq⟩, hdvd⟩⟩ := hx
        have hn_pos : 1 ≤ nProd x.2 := pf.nProd_pos hiIdx
        have hle1 : nProd x.2 ≤ N := Nat.le_of_dvd hNpos ((dvd_mul_right _ _).trans hdvd)
        have hle2 : x.1 ≤ N := Nat.le_of_dvd hNpos ((dvd_mul_left _ _).trans hdvd)
        exact ⟨⟨⟨⟨hn_pos, hle1⟩, ⟨hd1, hle2⟩⟩, hdvd⟩, ⟨hiIdx, hf, hq, trivial⟩⟩
      · intro x₁ _ x₂ _ heq
        cases x₁; cases x₂
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
        obtain ⟨⟨_, rfl⟩, rfl⟩ := heq
        rfl
    exact h3.trans_eq (by simp [Finset.card_sigma])
  refine hgroup.trans ?_
  have hfib :
      ∑ p ∈ P, ((Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀ ∧ nProd i = p.1)).card : ℝ) ≤
        (P.card : ℝ) * M_fib := by
    calc
      _ ≤ ∑ _p ∈ P, M_fib := Finset.sum_le_sum fun p _ => pf.h_fib f₀ q₁₀ p.1
      _ = (P.card : ℝ) * M_fib := by simp
  refine hfib.trans ?_
  have hP : (P.card : ℝ) ≤ T ^ 2 := card_mul_dvd_le hNpos fun m hm1 hm2 =>
    pf.h_tau m hm1 ((Nat.cast_le.mpr hm2).trans hN_bound)
  exact mul_le_mul_of_nonneg_right hP pf.hM_fib

set_option maxHeartbeats 1200000 in



theorem sum_phaseUnitSum_le
    (pf : PhaseFamily Idx fVal q1Val nProd μVal L Y F Q₁ R' T M_fib C_q1) :
    (∑ i ∈ Idx, phaseUnitSum (fVal i * nProd i) L Y
      ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ))) ≤
      10 ^ 20 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 *
        (C_q1 * L ^ 2 / (F * R') +
         M_fib * (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R')) := by
  classical
  have hL := pf.hL
  have hY := pf.hY
  have hF := pf.hF
  have hQ₁ := pf.hQ₁
  have hR' := pf.hR'
  have hT := pf.hT
  have hlog_ge : 1 ≤ 1 + Real.log (10 ^ 8 * L * Y) := by
    have : (1 : ℝ) ≤ 10 ^ 8 * L * Y := by nlinarith
    linarith [Real.log_nonneg this]

  set D_top : ℕ := ⌊10 ^ 7 * L * Y / (F * R')⌋₊
  have hd_le_top : ∀ i ∈ Idx, ∀ d ∈ divisorsAt (fVal i * nProd i) L Y, 1 ≤ d ∧ d ≤ D_top := by
    intro i hi d hd
    obtain ⟨hd1, hd2⟩ := mem_divisorsAt.mp hd
    refine ⟨hd1, Nat.le_floor ?_⟩
    refine hd2.trans ?_
    have hFR_le : F * R' ≤ ((fVal i * nProd i : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul (pf.hf i hi).1 (pf.hn i hi).1 (by positivity) (by positivity)
    calc
      8 * Real.pi * Real.exp 10 * L * Y / ((fVal i * nProd i : ℕ) : ℝ)
        ≤ 10 ^ 7 * L * Y / ((fVal i * nProd i : ℕ) : ℝ) := by
          have := eight_pi_exp10_le
          gcongr
      _ ≤ 10 ^ 7 * L * Y / (F * R') :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hFR_le
  by_cases hD0 : D_top = 0
  · have hzero : ∀ i ∈ Idx,
        phaseUnitSum (fVal i * nProd i) L Y ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ)) = 0 := by
      intro i hi
      unfold phaseUnitSum
      refine Finset.sum_eq_zero fun d hd => ?_
      have h := hd_le_top i hi d hd
      omega
    rw [Finset.sum_eq_zero hzero]
    have hM := pf.hM_fib
    have hC := pf.hC_q1
    positivity
  have hD_pos : 1 ≤ D_top := Nat.pos_of_ne_zero hD0
  have hD_le_real : (D_top : ℝ) ≤ 10 ^ 7 * L * Y / (F * R') := Nat.floor_le (by positivity)
  have hD_le_LY : (D_top : ℝ) ≤ 10 ^ 7 * L * Y :=
    hD_le_real.trans (div_le_self (by positivity) (by nlinarith))

  let wTerm (i : ι) (d : ℕ) (z : (ZMod (fVal i * nProd i * d))ˣ) : ℝ :=
    (L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z))) *
    (L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹)))
  have hw_nonneg (i : ι) (d : ℕ) (z : (ZMod (fVal i * nProd i * d))ˣ) : 0 ≤ wTerm i d z := by
    dsimp only [wTerm]
    have h1 := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z)
    have h2 := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹)
    positivity
  have hrew_mod (i : ι) (d : ℕ) : fVal i * nProd i * d = fVal i * (nProd i * d) := mul_assoc _ _ _

  let isSing (i : ι) (d : ℕ) (z : (ZMod (fVal i * (nProd i * d)))ˣ) : Prop :=
    peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) *
      peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) +
        ((q1Val i : ℤ) ^ 2) = 0
  let wTerm' (i : ι) (d : ℕ) (z : (ZMod (fVal i * (nProd i * d)))ˣ) : ℝ :=
    (L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z))) *
    (L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹)))
  have hsplit_all :
      (∑ i ∈ Idx, phaseUnitSum (fVal i * nProd i) L Y
        ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ))) ≤
      (∑ i ∈ Idx, ∑ d ∈ Finset.Icc 1 D_top,
        (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
          ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (isSing i d), wTerm' i d z) +
      (∑ i ∈ Idx, ∑ d ∈ Finset.Icc 1 D_top,
        (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
          ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
            wTerm' i d z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    unfold phaseUnitSum
    have hsub_d : divisorsAt (fVal i * nProd i) L Y ⊆ Finset.Icc 1 D_top := fun d hd =>
      Finset.mem_Icc.mpr (hd_le_top i hi d hd)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun d _ _ => ?_).trans ?_
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hw_nonneg i d z)
    · refine Finset.sum_le_sum fun d _ => ?_
      have hcast : ∀ (n m : ℕ) (h : n = m),
          (1 / (n : ℝ)) * ∑ z ∈ unitRange n,
            (L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z))) *
            (L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹))) =
          (1 / (m : ℝ)) * ∑ z ∈ unitRange m,
            (L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z))) *
            (L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹))) := by
        intro n m h; subst h; rfl
      rw [hcast _ _ (hrew_mod i d), ← mul_add]
      refine le_of_eq (congrArg _ ?_)
      exact (Finset.sum_filter_add_sum_filter_not _ (isSing i d) (wTerm' i d)).symm

  have hSing :
      (∑ i ∈ Idx, ∑ d ∈ Finset.Icc 1 D_top,
        (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
          ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (isSing i d), wTerm' i d z) ≤
      6 * T ^ 2 * C_q1 * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / (F * R')) := by
    rw [Finset.sum_comm]



    have hd_bound : ∀ d ∈ Finset.Icc 1 D_top,
        (∑ i ∈ Idx, (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
          ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (isSing i d), wTerm' i d z) ≤
        (6 * T ^ 2 * C_q1 * (L ^ 2 / (F * R'))) * (1 / (d : ℝ)) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hi_bound : ∀ i ∈ Idx,
          (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
            ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (isSing i d), wTerm' i d z ≤
          if q1Val i ∣ d ^ 2 then (6 * T * (L ^ 2 / (F * R'))) * (1 / (d : ℝ)) else 0 := by
        intro i hi
        set Zs := (unitRange (fVal i * (nProd i * d))).filter (isSing i d)
        by_cases hne : Zs.Nonempty
        · obtain ⟨z₀, hz₀⟩ := hne
          rw [Finset.mem_filter] at hz₀
          have hdvd_sq : q1Val i ∣ d ^ 2 :=
            q1_dvd_d_sq_of_singular (pf.hcop_n i hi) (pf.hcop_μ i hi) hz₀.2
          rw [ite_eq_left hdvd_sq]
          have hw_le : ∀ z ∈ Zs, wTerm' i d z ≤ L ^ 2 := by
            intro z _
            dsimp only [wTerm']
            have h1 : L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z)) ≤ L := by
              have := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z)
              exact div_le_self (by positivity) (by nlinarith)
            have h2 : L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹)) ≤ L := by
              have := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹)
              exact div_le_self (by positivity) (by nlinarith)
            have := mul_le_mul h1 h2 (by
              have := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹); positivity) (by positivity)
            simpa [sq] using this

          have hcard_Zs : (Zs.card : ℝ) ≤ 6 * T := by
            let tgt := ((q1Val i ^ 2).divisors ×ˢ (Finset.univ : Finset Bool)) ×ˢ Finset.Icc (0 : ℤ) 2
            have hinj : Zs.card ≤ tgt.card := by
              refine Finset.card_le_card_of_injOn
                (fun z => (((peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z)).natAbs,
                  decide (peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) < 0)),
                  peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z))) ?_ ?_
              · intro z hz
                simp only [Zs, Finset.mem_coe, Finset.mem_filter] at hz
                have : NeZero (fVal i * (nProd i * d)) :=
                  ⟨(Nat.mul_pos (pf.fVal_pos hi) (Nat.mul_pos (pf.nProd_pos hi) hd.1)).ne'⟩
                have hm1 := peakM1_mem (pf.fVal_pos hi) (pf.q1Val_pos hi)
                  (Nat.mul_pos (pf.nProd_pos hi) hd.1) (pf.hμ_lt i hi) (ZMod.val_lt (z : ZMod _))
                have hu_dvd : (peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z)).natAbs ∣
                    q1Val i ^ 2 := by
                  have hmul : peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) *
                      peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) =
                      -((q1Val i : ℤ) ^ 2) := by linarith [hz.2]
                  have habs := congrArg Int.natAbs hmul
                  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast] at habs
                  exact ⟨_, habs.symm⟩
                simp only [tgt, Finset.mem_coe, Finset.mem_product, Nat.mem_divisors,
                  Finset.mem_univ, and_true]
                exact ⟨⟨hu_dvd, pow_ne_zero 2 (pf.q1Val_pos hi).ne'⟩, hm1⟩
              · intro z₁ hz₁ z₂ hz₂ heq
                simp only [Prod.mk.injEq, decide_eq_decide] at heq
                obtain ⟨⟨habs, hlt⟩, hm1⟩ := heq
                have hu_eq : peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z₁) =
                    peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z₂) := by
                  omega
                exact z_eq_of_peakU_eq (pf.fVal_pos hi) (pf.q1Val_pos hi)
                  (Nat.mul_pos (pf.nProd_pos hi) hd.1) z₁ z₂ hu_eq hm1
            have htgt : (tgt.card : ℝ) = 6 * (((q1Val i ^ 2).divisors.card : ℝ)) := by
              simp only [tgt, Finset.card_product, Finset.card_univ, Fintype.card_bool,
                Int.card_Icc]
              norm_num
              ring
            have hqsq : ((q1Val i ^ 2 : ℕ) : ℝ) ≤ 10 ^ 24 * (Q₁ * L * Y) ^ 2 := by
              have hq_le := (pf.hq₁ i hi).2
              push_cast
              have hLY1 : 1 ≤ (L * Y) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL hY)
              nlinarith [sq_nonneg Q₁, mul_le_mul_of_nonneg_left hLY1 (sq_nonneg Q₁)]
            have htau_q := pf.h_tau (q1Val i ^ 2) (pow_pos (pf.q1Val_pos hi) 2) hqsq
            calc
              (Zs.card : ℝ) ≤ (tgt.card : ℝ) := Nat.cast_le.mpr hinj
              _ = 6 * ((q1Val i ^ 2).divisors.card : ℝ) := htgt
              _ ≤ 6 * T := by linarith
          have hden_le : F * R' * (d : ℝ) ≤ ((fVal i * (nProd i * d) : ℕ) : ℝ) := by
            push_cast
            have hf1 := (pf.hf i hi).1
            have hn1 := (pf.hn i hi).1
            have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith [mul_le_mul hf1 hn1 (by positivity) (by positivity)]
          have hsum_le : ∑ z ∈ Zs, wTerm' i d z ≤ (Zs.card : ℝ) * L ^ 2 := by
            calc
              ∑ z ∈ Zs, wTerm' i d z ≤ ∑ _z ∈ Zs, L ^ 2 := Finset.sum_le_sum hw_le
              _ = (Zs.card : ℝ) * L ^ 2 := by simp
          calc
            (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) * ∑ z ∈ Zs, wTerm' i d z
              ≤ (1 / (F * R' * (d : ℝ))) * (6 * T * L ^ 2) := by
                refine mul_le_mul ?_ (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_Zs (by positivity)))
                  (Finset.sum_nonneg fun z _ => by
                    dsimp only [wTerm']
                    have := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z)
                    have := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹)
                    positivity)
                  (by positivity)
                have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.1
                exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
            _ = (6 * T * (L ^ 2 / (F * R'))) * (1 / (d : ℝ)) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
          split_ifs
          · positivity
          · exact le_rfl
      refine (Finset.sum_le_sum hi_bound).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

      have hcard_i : ((Idx.filter (fun i => q1Val i ∣ d ^ 2)).card : ℝ) ≤ T * C_q1 := by
        have hsub : Idx.filter (fun i => q1Val i ∣ d ^ 2) ⊆
            (d ^ 2).divisors.biUnion (fun q₀ => Idx.filter (fun i => q1Val i = q₀)) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors] at hi ⊢
          exact ⟨q1Val i, ⟨hi.2, pow_ne_zero 2 (Nat.pos_of_ne_zero (by omega)).ne'⟩, hi.1, rfl⟩
        have h1 : ((Idx.filter (fun i => q1Val i ∣ d ^ 2)).card : ℝ) ≤
            ∑ q₀ ∈ (d ^ 2).divisors, ((Idx.filter (fun i => q1Val i = q₀)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        refine h1.trans ?_
        have h2 : ∑ q₀ ∈ (d ^ 2).divisors, ((Idx.filter (fun i => q1Val i = q₀)).card : ℝ) ≤
            ((d ^ 2).divisors.card : ℝ) * C_q1 := by
          calc
            _ ≤ ∑ _q₀ ∈ (d ^ 2).divisors, C_q1 := Finset.sum_le_sum fun q₀ _ => pf.h_cong q₀
            _ = ((d ^ 2).divisors.card : ℝ) * C_q1 := by simp
        refine h2.trans ?_
        have hdsq : ((d ^ 2 : ℕ) : ℝ) ≤ 10 ^ 24 * (Q₁ * L * Y) ^ 2 := by
          have hd_le : (d : ℝ) ≤ 10 ^ 7 * L * Y := (Nat.cast_le.mpr hd.2).trans hD_le_LY
          push_cast
          have h1 : (d : ℝ) ^ 2 ≤ (10 ^ 7 * L * Y) ^ 2 := sq_le_sq' (by linarith) hd_le
          have hQsq : 1 ≤ Q₁ ^ 2 := one_le_pow₀ hQ₁
          calc
            (d : ℝ) ^ 2 ≤ 10 ^ 14 * (L * Y) ^ 2 := by linarith
            _ ≤ 10 ^ 24 * (Q₁ ^ 2 * (L * Y) ^ 2) := by
                have : 10 ^ 14 * (L * Y) ^ 2 ≤ 10 ^ 24 * (1 * (L * Y) ^ 2) := by nlinarith
                exact this.trans (by gcongr)
            _ = _ := by ring
        have htau_d := pf.h_tau (d ^ 2) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (by omega))) hdsq
        exact mul_le_mul_of_nonneg_right htau_d pf.hC_q1
      calc
        ((Idx.filter (fun i => q1Val i ∣ d ^ 2)).card : ℝ) *
            ((6 * T * (L ^ 2 / (F * R'))) * (1 / (d : ℝ)))
          ≤ (T * C_q1) * ((6 * T * (L ^ 2 / (F * R'))) * (1 / (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_i (by positivity)
        _ = (6 * T ^ 2 * C_q1 * (L ^ 2 / (F * R'))) * (1 / (d : ℝ)) := by ring
    refine (Finset.sum_le_sum hd_bound).trans ?_
    rw [← Finset.mul_sum]
    have hharm := harmonic_Icc_le D_top hD_pos
    have hlogD : 1 + Real.log (D_top : ℝ) ≤ 1 + Real.log (10 ^ 8 * L * Y) := by
      gcongr
      exact hD_le_LY.trans (by nlinarith)
    have hC0 := pf.hC_q1
    calc
      (6 * T ^ 2 * C_q1 * (L ^ 2 / (F * R'))) * ∑ d ∈ Finset.Icc 1 D_top, (1 : ℝ) / (d : ℝ)
        ≤ (6 * T ^ 2 * C_q1 * (L ^ 2 / (F * R'))) * (1 + Real.log (10 ^ 8 * L * Y)) :=
          mul_le_mul_of_nonneg_left (hharm.trans hlogD) (by positivity)
      _ = _ := by ring

  have hOffSing :
      (∑ i ∈ Idx, ∑ d ∈ Finset.Icc 1 D_top,
        (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
          ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
            wTerm' i d z) ≤
      10 ^ 19 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 *
        (M_fib * (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R')) := by
    set K_d : ℕ := Nat.log 2 D_top
    set J_max : ℕ := Nat.log 2 (⌊512 * L⌋₊ + 1)

    have hk_slice : ∀ k ∈ Finset.range (K_d + 1),
        (∑ i ∈ Idx,
          ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
            (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
              ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
                wTerm' i d z) ≤
        ((J_max + 1 : ℕ) : ℝ) ^ 2 * (10 ^ 10 * T ^ 2 * M_fib) *
          (F * Q₁ ^ 2 * (F * R' * (2 : ℝ) ^ k) + F * Q₁ ^ 2 * L +
            F * Q₁ * L ^ 2 / (F * R' * (2 : ℝ) ^ k)) := by
      intro k _
      set Dk : ℝ := (2 : ℝ) ^ k
      set Ck : ℝ := F * R' * Dk
      set U₀ : ℝ := Ck * Q₁ / L
      have hDk_pos : 0 < Dk := by positivity
      have hCk_pos : 0 < Ck := by positivity
      have hU0_pos : 0 < U₀ := by positivity

      let jU (i : ι) (d : ℕ) (z : (ZMod (fVal i * (nProd i * d)))ˣ) : ℕ :=
        Nat.log 2 (⌊|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀⌋₊ + 1)
      let jV (i : ι) (d : ℕ) (z : (ZMod (fVal i * (nProd i * d)))ˣ) : ℕ :=
        Nat.log 2 (⌊|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀⌋₊ + 1)
      have hj_le : ∀ i ∈ Idx, ∀ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
          ∀ z ∈ unitRange (fVal i * (nProd i * d)),
            jU i d z ≤ J_max ∧ jV i d z ≤ J_max := by
        intro i hi d hd z _
        rw [Finset.mem_filter, Finset.mem_Icc] at hd
        have hd_lt : (d : ℝ) ≤ 2 * Dk := by
          have : (d : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hd.2.2
          push_cast at this
          dsimp only [Dk]
          linarith [pow_succ (2 : ℝ) k]
        have hD_upper : ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ) ≤ 1024 * Ck * Q₁ := by
          push_cast
          have hf2 := (pf.hf i hi).2
          have hn2 := (pf.hn i hi).2
          have hq2 := (pf.hq₁ i hi).2
          have h1 : (fVal i : ℝ) * ((nProd i : ℝ) * (d : ℝ)) ≤ (16 * F) * ((8 * R') * (2 * Dk)) := by
            gcongr
          calc
            (fVal i : ℝ) * ((nProd i : ℝ) * (d : ℝ)) * (q1Val i : ℝ)
              ≤ (16 * F * (8 * R' * (2 * Dk))) * (4 * Q₁) := by gcongr
            _ = 1024 * Ck * Q₁ := by dsimp only [Ck]; ring
        have hu_div : |(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀ ≤ 512 * L := by
          have hu_le := peakU_abs_le (pf.fVal_pos hi) (pf.q1Val_pos hi)
            (Nat.mul_pos (pf.nProd_pos hi) hd.1.1) (μ := μVal i) (zVal := (uVal z))
          rw [div_le_iff₀ hU0_pos]
          refine hu_le.trans ?_
          calc
            ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ) / 2
              ≤ (1024 * Ck * Q₁) / 2 := by linarith
            _ = 512 * L * U₀ := by dsimp only [U₀]; field_simp; ring
        have hv_div : |(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀ ≤ 512 * L := by
          have hv_le := peakV_abs_le (pf.fVal_pos hi) (pf.q1Val_pos hi)
            (Nat.mul_pos (pf.nProd_pos hi) hd.1.1) (μ := μVal i) (zInvVal := (uInvVal z))
          rw [div_le_iff₀ hU0_pos]
          refine hv_le.trans ?_
          calc
            ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ) / 2
              ≤ (1024 * Ck * Q₁) / 2 := by linarith
            _ = 512 * L * U₀ := by dsimp only [U₀]; field_simp; ring
        constructor
        · exact Nat.log_mono_right (Nat.add_le_add_right (Nat.floor_mono hu_div) 1)
        · exact Nat.log_mono_right (Nat.add_le_add_right (Nat.floor_mono hv_div) 1)

      have hj_bound : ∀ j₁ ∈ Finset.range (J_max + 1), ∀ j₂ ∈ Finset.range (J_max + 1),
          (∑ i ∈ Idx,
            ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
              (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
                ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z =>
                  ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂), wTerm' i d z) ≤
          (10 ^ 10 * T ^ 2 * M_fib) *
            (F * Q₁ ^ 2 * Ck + F * Q₁ ^ 2 * L + F * Q₁ * L ^ 2 / Ck) := by
        intro j₁ _ j₂ _
        set R₁ : ℝ := (2 : ℝ) ^ j₁
        set R₂ : ℝ := (2 : ℝ) ^ j₂
        have hR1_pos : 0 < R₁ := by positivity
        have hR2_pos : 0 < R₂ := by positivity


        have hwt : ∀ i ∈ Idx,
            ∀ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
            ∀ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z =>
              ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂),
            (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) * wTerm' i d z ≤
              1024 ^ 2 * L ^ 2 / (R₁ * R₂ * Ck) := by
          intro i hi d hd z hz
          rw [Finset.mem_filter, Finset.mem_Icc] at hd
          rw [Finset.mem_filter] at hz
          have hCk_le : Ck ≤ ((fVal i * (nProd i * d) : ℕ) : ℝ) := by
            push_cast
            have hd1 : Dk ≤ (d : ℝ) := by dsimp only [Dk]; exact_mod_cast hd.2.1
            have h1 := mul_le_mul (pf.hf i hi).1 (pf.hn i hi).1 (by positivity) (by positivity)
            calc
              Ck = (F * R') * Dk := rfl
              _ ≤ ((fVal i : ℝ) * (nProd i : ℝ)) * (d : ℝ) :=
                  mul_le_mul h1 hd1 (by positivity) (by positivity)
              _ = _ := by ring
          have hD_upper : ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ) ≤ 1024 * Ck * Q₁ := by
            push_cast
            have hd_lt : (d : ℝ) ≤ 2 * Dk := by
              have : (d : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hd.2.2
              push_cast at this; dsimp only [Dk]; linarith [pow_succ (2 : ℝ) k]
            have hf2 := (pf.hf i hi).2
            have hn2 := (pf.hn i hi).2
            have hq2 := (pf.hq₁ i hi).2
            calc
              (fVal i : ℝ) * ((nProd i : ℝ) * (d : ℝ)) * (q1Val i : ℝ)
                ≤ (16 * F) * ((8 * R') * (2 * Dk)) * (4 * Q₁) := by gcongr
              _ = 1024 * Ck * Q₁ := by dsimp only [Ck]; ring
          have hdu := delta_add_eq_peakU (μ := μVal i) (pf.fVal_pos hi) (pf.q1Val_pos hi)
            (Nat.mul_pos (pf.nProd_pos hi) hd.1.1) z
          have hdv := delta_sub_eq_peakV (μ := μVal i) (pf.fVal_pos hi) (pf.q1Val_pos hi)
            (Nat.mul_pos (pf.nProd_pos hi) hd.1.1) z
          have hR1_le : R₁ ≤ 1 + |(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀ := by
            have hpow : 2 ^ j₁ ≤ ⌊|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀⌋₊ + 1 := by
              rw [← hz.2.2.1]
              exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
            have hpowR : R₁ ≤ (⌊|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀⌋₊ : ℝ) + 1 := by
              dsimp only [R₁]; exact_mod_cast hpow
            linarith [Nat.floor_le (div_nonneg (abs_nonneg _) hU0_pos.le :
              0 ≤ |(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀)]
          have hR2_le : R₂ ≤ 1 + |(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀ := by
            have hpow : 2 ^ j₂ ≤ ⌊|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀⌋₊ + 1 := by
              rw [← hz.2.2.2]
              exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
            have hpowR : R₂ ≤ (⌊|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀⌋₊ : ℝ) + 1 := by
              dsimp only [R₂]; exact_mod_cast hpow
            linarith [Nat.floor_le (div_nonneg (abs_nonneg _) hU0_pos.le :
              0 ≤ |(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀)]
          have hdenPos : (0 : ℝ) < ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (pf.fVal_pos hi)
              (Nat.mul_pos (pf.nProd_pos hi) hd.1.1)) (pf.q1Val_pos hi))
          have hden1 : R₁ / 1024 ≤ 1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z) := by
            rw [hdu]
            have hge : (|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀) / 1024 ≤
                L * (|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| /
                  ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ)) := by
              calc
                (|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀) / 1024
                  = (L * |(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)|) / (1024 * Ck * Q₁) := by
                    dsimp only [U₀]; field_simp
                _ ≤ (L * |(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)|) /
                      ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) hdenPos hD_upper
                _ = L * (|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| /
                      ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ)) := by ring
            linarith
          have hden2 : R₂ / 1024 ≤ 1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹) := by
            rw [hdv]
            have hge : (|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀) / 1024 ≤
                L * (|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| /
                  ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ)) := by
              calc
                (|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀) / 1024
                  = (L * |(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)|) / (1024 * Ck * Q₁) := by
                    dsimp only [U₀]; field_simp
                _ ≤ (L * |(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)|) /
                      ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) hdenPos hD_upper
                _ = L * (|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| /
                      ((fVal i * (nProd i * d) * q1Val i : ℕ) : ℝ)) := by ring
            linarith
          have hw1 : L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z)) ≤ 1024 * L / R₁ := by
            calc
              _ ≤ L / (R₁ / 1024) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden1
              _ = 1024 * L / R₁ := by ring
          have hw2 : L / (1 + L * δ ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹)) ≤ 1024 * L / R₂ := by
            calc
              _ ≤ L / (R₂ / 1024) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
              _ = 1024 * L / R₂ := by ring
          have hwt_le : wTerm' i d z ≤ (1024 * L / R₁) * (1024 * L / R₂) :=
            mul_le_mul hw1 hw2 (by
              have := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹); positivity)
              (by positivity)
          have hinv_le : 1 / ((fVal i * (nProd i * d) : ℕ) : ℝ) ≤ 1 / Ck :=
            div_le_div_of_nonneg_left (by norm_num) hCk_pos hCk_le
          calc
            (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) * wTerm' i d z
              ≤ (1 / Ck) * ((1024 * L / R₁) * (1024 * L / R₂)) :=
                mul_le_mul hinv_le hwt_le (by
                  dsimp only [wTerm']
                  have := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) + coordinate z)
                  have := δ_nonneg ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ) - coordinate z⁻¹)
                  positivity) (by positivity)
            _ = 1024 ^ 2 * L ^ 2 / (R₁ * R₂ * Ck) := by ring


        have hstep1 :
            (∑ i ∈ Idx,
              ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
                (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
                  ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z =>
                    ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂), wTerm' i d z) ≤
            (1024 ^ 2 * L ^ 2 / (R₁ * R₂ * Ck)) *
              (∑ i ∈ Idx,
                ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
                  (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                    ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂)).card : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mul_sum]
          calc
            ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z =>
                ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂),
                (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) * wTerm' i d z
              ≤ ∑ _z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z =>
                  ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂),
                  1024 ^ 2 * L ^ 2 / (R₁ * R₂ * Ck) :=
                Finset.sum_le_sum fun z hz => hwt i hi d hd z hz
            _ = _ := by simp [mul_comm]
        refine hstep1.trans ?_

        set B₁ : ℝ := 2 * R₁ * U₀
        set B₂ : ℝ := 2 * R₂ * U₀
        let Fbox := Finset.Icc ⌈F⌉₊ ⌊16 * F⌋₊
        let Qbox := Finset.Icc ⌈Q₁⌉₊ ⌊4 * Q₁⌋₊
        let Ubox := Finset.Icc (-⌊B₁⌋) ⌊B₁⌋
        let Mbox := Finset.Icc (0 : ℤ) 2
        let Vbox (q₁₀ : ℕ) (u₀ : ℤ) :=
          (Finset.Icc (-⌊B₂⌋) ⌊B₂⌋).filter (fun v₀ : ℤ =>
            (q₁₀ : ℤ) ∣ (u₀ - v₀) ∧ u₀ * v₀ + (q₁₀ : ℤ) ^ 2 ≠ 0)


        have hcount_bucket :
            (∑ i ∈ Idx,
              ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
                (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                  ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂)).card : ℝ)) ≤
            ∑ f₀ ∈ Fbox, ∑ q₁₀ ∈ Qbox, ∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox q₁₀ u₀, ∑ m₁₀ ∈ Mbox,
              (∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                ∑ d ∈ Finset.Icc 1 D_top,
                  (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                    peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                    peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                    peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)) := by

          have hrhs_eq :
              (∑ f₀ ∈ Fbox, ∑ q₁₀ ∈ Qbox, ∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox q₁₀ u₀, ∑ m₁₀ ∈ Mbox,
                ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                ∑ d ∈ Finset.Icc 1 D_top,
                  (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                    peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                    peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                    peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)) =
              ∑ i ∈ Idx.filter (fun i => fVal i ∈ Fbox ∧ q1Val i ∈ Qbox),
                ∑ d ∈ Finset.Icc 1 D_top,
                  ∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox (q1Val i) u₀, ∑ m₁₀ ∈ Mbox,
                    (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                      peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                      peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                      peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ) := by
            have hinner_swap (f₀ q₁₀ : ℕ) :
                (∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox q₁₀ u₀, ∑ m₁₀ ∈ Mbox,
                  ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                  ∑ d ∈ Finset.Icc 1 D_top,
                    (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                      peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                      peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                      peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)) =
                ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                  ∑ d ∈ Finset.Icc 1 D_top,
                    ∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox (q1Val i) u₀, ∑ m₁₀ ∈ Mbox,
                      (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                        peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                        peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                        peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ) := by
              rw [Finset.sum_comm]
              have h1 : ∀ u₀ ∈ Ubox,
                  (∑ v₀ ∈ Vbox q₁₀ u₀, ∑ m₁₀ ∈ Mbox,
                    ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                    ∑ d ∈ Finset.Icc 1 D_top,
                      (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                        peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                        peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                        peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)) =
                  ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                    ∑ d ∈ Finset.Icc 1 D_top,
                      ∑ v₀ ∈ Vbox (q1Val i) u₀, ∑ m₁₀ ∈ Mbox,
                        (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                          peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                          peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                          peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ) := by
                intro u₀ _
                have s1 : ∀ v₀ ∈ Vbox q₁₀ u₀,
                    (∑ m₁₀ ∈ Mbox,
                      ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                      ∑ d ∈ Finset.Icc 1 D_top,
                        (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                          peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                          peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                          peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)) =
                    ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                      ∑ d ∈ Finset.Icc 1 D_top, ∑ m₁₀ ∈ Mbox,
                        (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                          peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                          peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                          peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ) := by
                  intro v₀ _
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                rw [Finset.sum_congr rfl s1, Finset.sum_comm]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [Finset.mem_filter] at hi
                rw [hi.2.2, Finset.sum_comm]
              rw [Finset.sum_comm, Finset.sum_congr rfl h1, Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            simp_rw [hinner_swap]

            let g : ι → ℝ := fun i =>
              ∑ d ∈ Finset.Icc 1 D_top,
                ∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox (q1Val i) u₀, ∑ m₁₀ ∈ Mbox,
                  (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                    peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                    peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                    peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)
            change (∑ f₀ ∈ Fbox, ∑ q₁₀ ∈ Qbox,
              ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀), g i) =
              ∑ i ∈ Idx.filter (fun i => fVal i ∈ Fbox ∧ q1Val i ∈ Qbox), g i
            rw [← Finset.sum_product']
            symm
            refine (Finset.sum_fiberwise_of_maps_to (t := Fbox ×ˢ Qbox)
              (g := fun i => (fVal i, q1Val i)) ?_ g).symm.trans ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_product] at hi ⊢
              exact hi.2
            · refine Finset.sum_congr rfl fun p hp => ?_
              rw [Finset.mem_product] at hp
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext i
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨⟨hi, _, _⟩, h⟩
                exact ⟨hi, congrArg Prod.fst h, congrArg Prod.snd h⟩
              · rintro ⟨hi, h1, h2⟩
                exact ⟨⟨hi, h1 ▸ hp.1, h2 ▸ hp.2⟩, Prod.ext h1 h2⟩
          rw [hrhs_eq]
          have hIdx_eq : Idx.filter (fun i => fVal i ∈ Fbox ∧ q1Val i ∈ Qbox) = Idx := by
            ext i
            simp only [Finset.mem_filter, Fbox, Qbox, Finset.mem_Icc, and_iff_left_iff_imp]
            intro hi
            exact ⟨⟨Nat.ceil_le.mpr (pf.hf i hi).1, Nat.le_floor (pf.hf i hi).2⟩,
              ⟨Nat.ceil_le.mpr (pf.hq₁ i hi).1, Nat.le_floor (pf.hq₁ i hi).2⟩⟩
          rw [hIdx_eq]
          refine Finset.sum_le_sum fun i hi => ?_
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)) (Finset.Icc 1 D_top))
            fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_filter] at hd
          have hd_icc := hd.1
          set Zb := (unitRange (fVal i * (nProd i * d))).filter (fun z =>
            ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂)
          have hmap_z : ∀ z ∈ Zb,
              peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) ∈ Ubox ∧
              peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) ∈
                Vbox (q1Val i) (peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z)) ∧
              peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) ∈ Mbox := by
            intro z hz
            simp only [Zb, Finset.mem_filter] at hz
            rw [Finset.mem_Icc] at hd_icc
            have : NeZero (fVal i * (nProd i * d)) :=
              ⟨(Nat.mul_pos (pf.fVal_pos hi) (Nat.mul_pos (pf.nProd_pos hi) hd_icc.1)).ne'⟩
            have hu_lt : |(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| ≤ B₁ := by
              have hlt : ⌊|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀⌋₊ + 1 <
                  2 ^ (j₁ + 1) := by
                rw [← hz.2.2.1]
                exact Nat.lt_pow_succ_log_self (by norm_num) _
              have hltR : (⌊|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀⌋₊ : ℝ) + 1 ≤
                  2 * R₁ := by
                have h1 : ((⌊|(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀⌋₊ + 1 : ℕ) : ℝ) ≤
                    ((2 ^ (j₁ + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
                push_cast at h1
                dsimp only [R₁]
                linarith [pow_succ (2 : ℝ) j₁]
              have hdiv : |(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) : ℝ)| / U₀ ≤ 2 * R₁ :=
                (Nat.lt_floor_add_one _).le.trans hltR
              exact (div_le_iff₀ hU0_pos).mp hdiv
            have hv_lt : |(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| ≤ B₂ := by
              have hlt : ⌊|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀⌋₊ + 1 <
                  2 ^ (j₂ + 1) := by
                rw [← hz.2.2.2]
                exact Nat.lt_pow_succ_log_self (by norm_num) _
              have hltR : (⌊|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀⌋₊ : ℝ) + 1 ≤
                  2 * R₂ := by
                have h1 : ((⌊|(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀⌋₊ + 1 : ℕ) : ℝ) ≤
                    ((2 ^ (j₂ + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
                push_cast at h1
                dsimp only [R₂]
                linarith [pow_succ (2 : ℝ) j₂]
              have hdiv : |(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) : ℝ)| / U₀ ≤ 2 * R₂ :=
                (Nat.lt_floor_add_one _).le.trans hltR
              exact (div_le_iff₀ hU0_pos).mp hdiv
            refine ⟨?_, ?_, ?_⟩
            · rw [Finset.mem_Icc]
              have hu1 := abs_le.mp hu_lt
              have hu_lo : -⌊B₁⌋ ≤ peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) := by
                have hneg : -(peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z)) ≤ ⌊B₁⌋ :=
                  Int.le_floor.mpr (by push_cast; linarith)
                omega
              exact ⟨hu_lo, Int.le_floor.mpr hu1.2⟩
            · simp only [Vbox, Finset.mem_filter, Finset.mem_Icc]
              have hv1 := abs_le.mp hv_lt
              have hv_lo : -⌊B₂⌋ ≤ peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) := by
                have hneg : -(peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z)) ≤ ⌊B₂⌋ :=
                  Int.le_floor.mpr (by push_cast; linarith)
                omega
              refine ⟨⟨hv_lo, Int.le_floor.mpr hv1.2⟩,
                q1_dvd_peakU_sub_peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) _ _, hz.2.1⟩
            · exact peakM1_mem (pf.fVal_pos hi) (pf.q1Val_pos hi)
                (Nat.mul_pos (pf.nProd_pos hi) hd_icc.1) (pf.hμ_lt i hi)
                (ZMod.val_lt (z : ZMod (fVal i * (nProd i * d))))
          have hcard_le : (Zb.card : ℝ) ≤
              ∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox (q1Val i) u₀, ∑ m₁₀ ∈ Mbox,
                (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                  peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                  peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                  peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ) := by
            have hcast_eq :
                (∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox (q1Val i) u₀, ∑ m₁₀ ∈ Mbox,
                  (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                    peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                    peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                    peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)) =
                ∑ z ∈ unitRange (fVal i * (nProd i * d)),
                  ∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox (q1Val i) u₀, ∑ m₁₀ ∈ Mbox,
                    if peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                       peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                       peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀
                    then (1 : ℝ) else 0 := by
              simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
              have h1 : ∀ u₀ ∈ Ubox, ∀ v₀ ∈ Vbox (q1Val i) u₀,
                  (∑ m₁₀ ∈ Mbox, ∑ z ∈ unitRange (fVal i * (nProd i * d)),
                    if peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                       peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                       peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀
                    then (1 : ℝ) else 0) =
                  ∑ z ∈ unitRange (fVal i * (nProd i * d)), ∑ m₁₀ ∈ Mbox,
                    if peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                       peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                       peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀
                    then (1 : ℝ) else 0 := fun _ _ _ _ => Finset.sum_comm
              trans (∑ u₀ ∈ Ubox, ∑ z ∈ unitRange (fVal i * (nProd i * d)),
                ∑ v₀ ∈ Vbox (q1Val i) u₀, ∑ m₁₀ ∈ Mbox,
                  if peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                     peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                     peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀
                  then (1 : ℝ) else 0)
              · refine Finset.sum_congr rfl fun u₀ hu₀ => ?_
                rw [Finset.sum_congr rfl (h1 u₀ hu₀)]
                exact Finset.sum_comm
              · exact Finset.sum_comm
            rw [hcast_eq]
            have hcard_Zb : (Zb.card : ℝ) = ∑ _z ∈ Zb, (1 : ℝ) := by simp
            rw [hcard_Zb]
            refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset (fun z => ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂)
                (unitRange (fVal i * (nProd i * d))))
              fun z _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            refine Finset.sum_le_sum fun z hz => ?_
            obtain ⟨huM, hvM, hmM⟩ := hmap_z z hz
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) huM)
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hvM)
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) hmM)
            simp
          exact hcard_le

        have hfib_all :
            (∑ f₀ ∈ Fbox, ∑ q₁₀ ∈ Qbox, ∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox q₁₀ u₀, ∑ m₁₀ ∈ Mbox,
              ∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                ∑ d ∈ Finset.Icc 1 D_top,
                  (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                    peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                    peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                    peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)) ≤
            (Fbox.card : ℝ) * (Qbox.card : ℝ) * (Ubox.card : ℝ) * (2 * B₂ / Q₁ + 1) * 3 * (T ^ 2 * M_fib) := by
          have hstep : ∀ f₀ ∈ Fbox, ∀ q₁₀ ∈ Qbox, ∀ u₀ ∈ Ubox, ∀ v₀ ∈ Vbox q₁₀ u₀, ∀ m₁₀ ∈ Mbox,
              (∑ i ∈ Idx.filter (fun i => fVal i = f₀ ∧ q1Val i = q₁₀),
                ∑ d ∈ Finset.Icc 1 D_top,
                  (((unitRange (fVal i * (nProd i * d))).filter (fun z =>
                    peakU (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = u₀ ∧
                    peakV (fVal i) (q1Val i) (nProd i * d) (μVal i) (uInvVal z) = v₀ ∧
                    peakM1 (fVal i) (q1Val i) (nProd i * d) (μVal i) (uVal z) = m₁₀)).card : ℝ)) ≤
              T ^ 2 * M_fib := by
            intro f₀ hf₀ q₁₀ hq₁₀ u₀ hu₀ v₀ hv₀ m₁₀ _
            simp only [Fbox, Qbox, Ubox, Vbox, Finset.mem_filter, Finset.mem_Icc] at hf₀ hq₁₀ hu₀ hv₀
            have hf0_pos : 0 < f₀ := Nat.lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) hf₀.1
            have hq0_pos : 0 < q₁₀ := Nat.lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) hq₁₀.1

            have hR1_cap : R₁ ≤ 512 * L + 1 := by
              have hle : 2 ^ j₁ ≤ 2 ^ J_max := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp ‹_›))
              have h2 : 2 ^ J_max ≤ ⌊512 * L⌋₊ + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
              have h3 : (2 : ℝ) ^ j₁ ≤ ((⌊512 * L⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hle.trans h2
              push_cast at h3
              linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 512 * L)]
            have hR2_cap : R₂ ≤ 512 * L + 1 := by
              have hle : 2 ^ j₂ ≤ 2 ^ J_max := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp ‹_›))
              have h2 : 2 ^ J_max ≤ ⌊512 * L⌋₊ + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
              have h3 : (2 : ℝ) ^ j₂ ≤ ((⌊512 * L⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hle.trans h2
              push_cast at h3
              linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 512 * L)]
            have hCk_cap : Ck ≤ 10 ^ 7 * L * Y := by
              have hle : 2 ^ k ≤ 2 ^ K_d := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp ‹_›))
              have h2 : 2 ^ K_d ≤ D_top := Nat.pow_log_le_self 2 (by omega)
              have hDk_le : Dk ≤ (D_top : ℝ) := by dsimp only [Dk]; exact_mod_cast hle.trans h2
              calc
                Ck = F * R' * Dk := rfl
                _ ≤ F * R' * (10 ^ 7 * L * Y / (F * R')) :=
                    mul_le_mul_of_nonneg_left (hDk_le.trans hD_le_real) (by positivity)
                _ = 10 ^ 7 * L * Y := by field_simp
            have hU0_cap : U₀ ≤ 10 ^ 7 * Q₁ * Y := by
              dsimp only [U₀]
              calc
                Ck * Q₁ / L ≤ (10 ^ 7 * L * Y) * Q₁ / L := by gcongr
                _ = 10 ^ 7 * Q₁ * Y := by field_simp
            have hB1_cap : B₁ ≤ 10 ^ 11 * Q₁ * L * Y := by
              dsimp only [B₁]
              have hR1' : R₁ ≤ 513 * L := by linarith
              calc
                2 * R₁ * U₀ ≤ 2 * (513 * L) * (10 ^ 7 * Q₁ * Y) := by gcongr
                _ ≤ 10 ^ 11 * Q₁ * L * Y := by nlinarith [show 0 ≤ Q₁ * L * Y by positivity]
            have hB2_cap : B₂ ≤ 10 ^ 11 * Q₁ * L * Y := by
              dsimp only [B₂]
              have hR2' : R₂ ≤ 513 * L := by linarith
              calc
                2 * R₂ * U₀ ≤ 2 * (513 * L) * (10 ^ 7 * Q₁ * Y) := by gcongr
                _ ≤ 10 ^ 11 * Q₁ * L * Y := by nlinarith [show 0 ≤ Q₁ * L * Y by positivity]
            have hu_abs : |(u₀ : ℝ)| ≤ B₁ := by
              have hfl := Int.floor_le B₁
              exact abs_le.mpr ⟨by linarith [show (-⌊B₁⌋ : ℝ) ≤ (u₀ : ℝ) by exact_mod_cast hu₀.1],
                (Int.cast_le.mpr hu₀.2).trans hfl⟩
            have hv_abs : |(v₀ : ℝ)| ≤ B₂ := by
              have hfl := Int.floor_le B₂
              exact abs_le.mpr ⟨by linarith [show (-⌊B₂⌋ : ℝ) ≤ (v₀ : ℝ) by exact_mod_cast hv₀.1.1],
                (Int.cast_le.mpr hv₀.1.2).trans hfl⟩
            have hq_le : (q₁₀ : ℝ) ≤ 4 * Q₁ := (Nat.cast_le.mpr hq₁₀.2).trans (Nat.floor_le (by positivity))
            have hN_cap : ((u₀ * v₀ + (q₁₀ : ℤ) ^ 2).natAbs : ℝ) ≤ 10 ^ 24 * (Q₁ * L * Y) ^ 2 := by
              have hcast : ((u₀ * v₀ + (q₁₀ : ℤ) ^ 2).natAbs : ℝ) = |(u₀ : ℝ) * (v₀ : ℝ) + (q₁₀ : ℝ) ^ 2| := by
                have hm := Int.natCast_natAbs (u₀ * v₀ + (q₁₀ : ℤ) ^ 2)
                have h1 := congrArg (Int.cast (R := ℝ)) hm
                simp only [Int.cast_natCast, Int.cast_abs, Int.cast_add, Int.cast_mul, Int.cast_pow] at h1
                exact h1
              rw [hcast]
              have htri : |(u₀ : ℝ) * (v₀ : ℝ) + (q₁₀ : ℝ) ^ 2| ≤ |(u₀ : ℝ)| * |(v₀ : ℝ)| + (q₁₀ : ℝ) ^ 2 := by
                calc
                  |(u₀ : ℝ) * (v₀ : ℝ) + (q₁₀ : ℝ) ^ 2|
                    ≤ |(u₀ : ℝ) * (v₀ : ℝ)| + |(q₁₀ : ℝ) ^ 2| := abs_add_le _ _
                  _ = |(u₀ : ℝ)| * |(v₀ : ℝ)| + (q₁₀ : ℝ) ^ 2 := by
                      rw [abs_mul, abs_of_nonneg (sq_nonneg (q₁₀ : ℝ))]
              have hmul : |(u₀ : ℝ)| * |(v₀ : ℝ)| ≤ (10 ^ 11 * Q₁ * L * Y) ^ 2 := by
                calc
                  |(u₀ : ℝ)| * |(v₀ : ℝ)| ≤ B₁ * B₂ := mul_le_mul hu_abs hv_abs (abs_nonneg _) (by positivity)
                  _ ≤ (10 ^ 11 * Q₁ * L * Y) * (10 ^ 11 * Q₁ * L * Y) :=
                      mul_le_mul hB1_cap hB2_cap (by positivity) (by positivity)
                  _ = (10 ^ 11 * Q₁ * L * Y) ^ 2 := by ring
              have hq2 : (q₁₀ : ℝ) ^ 2 ≤ (4 * Q₁ * L * Y) ^ 2 := by
                have : (q₁₀ : ℝ) ≤ 4 * Q₁ * L * Y := hq_le.trans (by
                  have : 1 ≤ L * Y := one_le_mul_of_one_le_of_one_le hL hY
                  nlinarith)
                exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ (q₁₀ : ℝ) by positivity]) this
              calc
                |(u₀ : ℝ) * (v₀ : ℝ) + (q₁₀ : ℝ) ^ 2|
                  ≤ (10 ^ 11 * Q₁ * L * Y) ^ 2 + (4 * Q₁ * L * Y) ^ 2 := by linarith
                _ = (10 ^ 22 + 16) * (Q₁ * L * Y) ^ 2 := by ring
                _ ≤ 10 ^ 24 * (Q₁ * L * Y) ^ 2 := by
                    have : 0 ≤ (Q₁ * L * Y) ^ 2 := sq_nonneg _
                    nlinarith
            exact offSingular_fiber_sum_le pf f₀ q₁₀ u₀ v₀ m₁₀ hf0_pos hq0_pos hv₀.2.2 hN_cap D_top

          have hM0_fib : 0 ≤ M_fib := pf.hM_fib
          have hM_card : (Mbox.card : ℝ) = 3 := by simp [Mbox]
          have hV_card : ∀ q₁₀ ∈ Qbox, ∀ u₀ ∈ Ubox, ((Vbox q₁₀ u₀).card : ℝ) ≤ 2 * B₂ / Q₁ + 1 := by
            intro q₁₀ hq₁₀ u₀ _
            rw [Finset.mem_Icc] at hq₁₀
            have hq0_pos : 0 < q₁₀ := Nat.lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) hq₁₀.1
            have hq_ge : Q₁ ≤ (q₁₀ : ℝ) := Nat.ceil_le.mp hq₁₀.1
            have hsub : Vbox q₁₀ u₀ ⊆ (Finset.Icc (-⌊B₂⌋) ⌊B₂⌋).filter (fun v₀ : ℤ => (q₁₀ : ℤ) ∣ (u₀ - v₀)) := by
              intro v hv
              simp only [Vbox, Finset.mem_filter] at hv ⊢
              exact ⟨hv.1, hv.2.1⟩
            refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
            refine (card_cong_Icc_le hq0_pos u₀ (by positivity)).trans ?_
            gcongr
          calc
            ∑ f₀ ∈ Fbox, ∑ q₁₀ ∈ Qbox, ∑ u₀ ∈ Ubox, ∑ v₀ ∈ Vbox q₁₀ u₀, ∑ m₁₀ ∈ Mbox, _
              ≤ ∑ f₀ ∈ Fbox, ∑ q₁₀ ∈ Qbox, ∑ u₀ ∈ Ubox, ∑ _v₀ ∈ Vbox q₁₀ u₀,
                  (3 : ℝ) * (T ^ 2 * M_fib) := by
                refine Finset.sum_le_sum fun f₀ hf₀ => Finset.sum_le_sum fun q₁₀ hq₁₀ =>
                  Finset.sum_le_sum fun u₀ hu₀ => Finset.sum_le_sum fun v₀ hv₀ => ?_
                calc
                  ∑ m₁₀ ∈ Mbox, _ ≤ ∑ _m₁₀ ∈ Mbox, (T ^ 2 * M_fib) :=
                    Finset.sum_le_sum fun m₁₀ hm₁₀ => hstep f₀ hf₀ q₁₀ hq₁₀ u₀ hu₀ v₀ hv₀ m₁₀ hm₁₀
                  _ = (Mbox.card : ℝ) * (T ^ 2 * M_fib) := by simp
                  _ = 3 * (T ^ 2 * M_fib) := by rw [hM_card]
            _ ≤ ∑ f₀ ∈ Fbox, ∑ q₁₀ ∈ Qbox, ∑ _u₀ ∈ Ubox,
                  (2 * B₂ / Q₁ + 1) * (3 * (T ^ 2 * M_fib)) := by
                refine Finset.sum_le_sum fun f₀ _ => Finset.sum_le_sum fun q₁₀ hq₁₀ =>
                  Finset.sum_le_sum fun u₀ hu₀ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (hV_card q₁₀ hq₁₀ u₀ hu₀) (by positivity)
            _ = (Fbox.card : ℝ) * (Qbox.card : ℝ) * (Ubox.card : ℝ) *
                  (2 * B₂ / Q₁ + 1) * 3 * (T ^ 2 * M_fib) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
        refine (mul_le_mul_of_nonneg_left (hcount_bucket.trans hfib_all)
          (by positivity : 0 ≤ 1024 ^ 2 * L ^ 2 / (R₁ * R₂ * Ck))).trans ?_

        have hM0_fib2 : 0 ≤ M_fib := pf.hM_fib
        have hF_card : (Fbox.card : ℝ) ≤ 16 * F := by
          have : Fbox.card ≤ ⌊16 * F⌋₊ := by
            have h1 : Fbox ⊆ Finset.Icc 1 ⌊16 * F⌋₊ := by
              intro x hx; simp only [Fbox, Finset.mem_Icc] at hx ⊢
              exact ⟨le_trans (Nat.ceil_pos.mpr (by positivity)) hx.1, hx.2⟩
            exact (Finset.card_le_card h1).trans (by simp)
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
        have hQ_card : (Qbox.card : ℝ) ≤ 4 * Q₁ := by
          have : Qbox.card ≤ ⌊4 * Q₁⌋₊ := by
            have h1 : Qbox ⊆ Finset.Icc 1 ⌊4 * Q₁⌋₊ := by
              intro x hx; simp only [Qbox, Finset.mem_Icc] at hx ⊢
              exact ⟨le_trans (Nat.ceil_pos.mpr (by positivity)) hx.1, hx.2⟩
            exact (Finset.card_le_card h1).trans (by simp)
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
        have hU_card : (Ubox.card : ℝ) ≤ 2 * B₁ + 1 := by
          unfold Ubox
          have hfl0 : (0 : ℤ) ≤ ⌊B₁⌋ := Int.floor_nonneg.mpr (by positivity)
          rw [Int.card_Icc]
          have hnn : (0 : ℤ) ≤ ⌊B₁⌋ + 1 - (-⌊B₁⌋) := by omega
          have hcast : (((⌊B₁⌋ + 1 - (-⌊B₁⌋)).toNat : ℕ) : ℝ) = 2 * (⌊B₁⌋ : ℝ) + 1 := by
            have h1 : (((⌊B₁⌋ + 1 - (-⌊B₁⌋)).toNat : ℤ) : ℝ) = ((⌊B₁⌋ + 1 - (-⌊B₁⌋) : ℤ) : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hnn
            push_cast at h1 ⊢; linarith
          rw [hcast]
          linarith [Int.floor_le B₁]
        have hR1_ge : 1 ≤ R₁ := one_le_pow₀ (by norm_num)
        have hR2_ge : 1 ≤ R₂ := one_le_pow₀ (by norm_num)
        have hmul_boxes :
            (Fbox.card : ℝ) * (Qbox.card : ℝ) * (Ubox.card : ℝ) * (2 * B₂ / Q₁ + 1) * 3 * (T ^ 2 * M_fib) ≤
            192 * F * Q₁ * (4 * R₁ * U₀ + 1) * (4 * R₂ * U₀ / Q₁ + 1) * (T ^ 2 * M_fib) := by
          have h1 : (Fbox.card : ℝ) * (Qbox.card : ℝ) ≤ (16 * F) * (4 * Q₁) :=
            mul_le_mul hF_card hQ_card (Nat.cast_nonneg _) (by positivity)
          have h2 : (Ubox.card : ℝ) ≤ 4 * R₁ * U₀ + 1 := by dsimp only [B₁] at hU_card; linarith
          have h3 : 2 * B₂ / Q₁ + 1 = 4 * R₂ * U₀ / Q₁ + 1 := by dsimp only [B₂]; ring
          rw [h3]
          calc
            _ ≤ ((16 * F) * (4 * Q₁)) * (4 * R₁ * U₀ + 1) * (4 * R₂ * U₀ / Q₁ + 1) * 3 * (T ^ 2 * M_fib) := by
              gcongr
            _ = _ := by ring
        calc
          (1024 ^ 2 * L ^ 2 / (R₁ * R₂ * Ck)) *
              ((Fbox.card : ℝ) * (Qbox.card : ℝ) * (Ubox.card : ℝ) * (2 * B₂ / Q₁ + 1) * 3 * (T ^ 2 * M_fib))
            ≤ (1024 ^ 2 * L ^ 2 / (R₁ * R₂ * Ck)) *
                (192 * F * Q₁ * (4 * R₁ * U₀ + 1) * (4 * R₂ * U₀ / Q₁ + 1) * (T ^ 2 * M_fib)) :=
              mul_le_mul_of_nonneg_left hmul_boxes (by positivity)
          _ = (1024 ^ 2 * 192 * T ^ 2 * M_fib) *
                (16 * F * Q₁ ^ 2 * Ck +
                 4 * F * Q₁ ^ 2 * L / R₂ +
                 4 * F * Q₁ * L / R₁ +
                 F * Q₁ * L ^ 2 / (R₁ * R₂ * Ck)) := by
              dsimp only [U₀]; field_simp; ring
          _ ≤ (1024 ^ 2 * 192 * T ^ 2 * M_fib) *
                (16 * F * Q₁ ^ 2 * Ck + 4 * F * Q₁ ^ 2 * L + 4 * F * Q₁ ^ 2 * L + F * Q₁ * L ^ 2 / Ck) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h1 : 4 * F * Q₁ ^ 2 * L / R₂ ≤ 4 * F * Q₁ ^ 2 * L := div_le_self (by positivity) hR2_ge
              have h2 : 4 * F * Q₁ * L / R₁ ≤ 4 * F * Q₁ ^ 2 * L := by
                refine (div_le_self (by positivity) hR1_ge).trans ?_
                have : Q₁ ≤ Q₁ ^ 2 := by nlinarith
                nlinarith [show 0 ≤ 4 * F * L by positivity]
              have h3 : F * Q₁ * L ^ 2 / (R₁ * R₂ * Ck) ≤ F * Q₁ * L ^ 2 / Ck := by
                refine div_le_div_of_nonneg_left (by positivity) hCk_pos ?_
                have : 1 ≤ R₁ * R₂ := one_le_mul_of_one_le_of_one_le hR1_ge hR2_ge
                nlinarith
              linarith
          _ ≤ (10 ^ 10 * T ^ 2 * M_fib) * (F * Q₁ ^ 2 * Ck + F * Q₁ ^ 2 * L + F * Q₁ * L ^ 2 / Ck) := by
              have hA : 0 ≤ F * Q₁ ^ 2 * Ck := by positivity
              have hB : 0 ≤ F * Q₁ ^ 2 * L := by positivity
              have hC : 0 ≤ F * Q₁ * L ^ 2 / Ck := by positivity
              have hM0 : 0 ≤ T ^ 2 * M_fib := by positivity
              nlinarith

      have hdecomp_j :
          (∑ i ∈ Idx,
            ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
              (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
                ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
                  wTerm' i d z) =
          ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
            ∑ i ∈ Idx,
              ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
                (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
                  ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z =>
                    ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂), wTerm' i d z := by
        have hinner_j : ∀ i ∈ Idx,
            ∀ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
            (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
              ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
                wTerm' i d z =
            ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
              (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
                ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z =>
                  ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂), wTerm' i d z := by
          intro i hi d hd
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_product']
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z))
            (t := Finset.range (J_max + 1) ×ˢ Finset.range (J_max + 1))
            (g := fun z => (jU i d z, jV i d z))
            (fun z hz => by
              rw [Finset.mem_filter] at hz
              obtain ⟨h1, h2⟩ := hj_le i hi d hd z hz.1
              exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
                Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩)
            (wTerm' i d)
          rw [← hfib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rcases p with ⟨p1, p2⟩
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext z
          simp only [Finset.mem_filter, Prod.mk.injEq]
          tauto
        calc
          _ = ∑ i ∈ Idx,
                ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
                  ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
                    (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
                      ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z =>
                        ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂), wTerm' i d z :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun d hd => hinner_j i hi d hd
          _ = ∑ i ∈ Idx, ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
                ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
                  (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
                    ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z =>
                      ¬ isSing i d z ∧ jU i d z = j₁ ∧ jV i d z = j₂), wTerm' i d z := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
          _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      rw [hdecomp_j]
      calc
        _ ≤ ∑ _j₁ ∈ Finset.range (J_max + 1), ∑ _j₂ ∈ Finset.range (J_max + 1),
              (10 ^ 10 * T ^ 2 * M_fib) *
                (F * Q₁ ^ 2 * Ck + F * Q₁ ^ 2 * L + F * Q₁ * L ^ 2 / Ck) :=
          Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hj_bound j₁ hj₁ j₂ hj₂
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

    have hdecomp_k :
        (∑ i ∈ Idx, ∑ d ∈ Finset.Icc 1 D_top,
          (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
            ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
              wTerm' i d z) =
        ∑ k ∈ Finset.range (K_d + 1),
          ∑ i ∈ Idx,
            ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
              (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
                ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
                  wTerm' i d z := by
      have hi_k : ∀ i ∈ Idx,
          (∑ d ∈ Finset.Icc 1 D_top,
            (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
              ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
                wTerm' i d z) =
          ∑ k ∈ Finset.range (K_d + 1),
            ∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)),
              (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
                ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
                  wTerm' i d z := by
        intro i _
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Finset.Icc 1 D_top) (t := Finset.range (K_d + 1)) (g := fun d => Nat.log 2 d)
          (fun d hd => by
            rw [Finset.mem_Icc] at hd
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hd.2)))
          (fun d => (1 / ((fVal i * (nProd i * d) : ℕ) : ℝ)) *
            ∑ z ∈ (unitRange (fVal i * (nProd i * d))).filter (fun z => ¬ isSing i d z),
              wTerm' i d z)
        rw [← hfib]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hd, rfl⟩
          exact ⟨hd, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) d⟩
        · rintro ⟨hd, h1, h2⟩
          exact ⟨hd, (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨h1, h2⟩⟩
      rw [Finset.sum_congr rfl hi_k, Finset.sum_comm]
    rw [hdecomp_k]
    refine (Finset.sum_le_sum hk_slice).trans ?_
    have hsum_k :
        (∑ k ∈ Finset.range (K_d + 1),
          (F * Q₁ ^ 2 * (F * R' * (2 : ℝ) ^ k) + F * Q₁ ^ 2 * L +
            F * Q₁ * L ^ 2 / (F * R' * (2 : ℝ) ^ k))) ≤
        (2 * 10 ^ 7) * (F * Q₁ ^ 2 * L * Y) +
          ((K_d + 1 : ℕ) : ℝ) * (F * Q₁ ^ 2 * L) +
          2 * (Q₁ * L ^ 2 / R') := by
      simp_rw [Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · have hrew : ∀ k : ℕ, F * Q₁ ^ 2 * (F * R' * (2 : ℝ) ^ k) =
            (F * Q₁ ^ 2 * (F * R')) * (2 : ℝ) ^ k := fun k => by ring
        simp_rw [hrew, ← Finset.mul_sum]
        have hg := geom_two_sum_le K_d
        have h2K : (2 : ℝ) ^ K_d ≤ 10 ^ 7 * L * Y / (F * R') := by
          have : (2 : ℝ) ^ K_d ≤ (D_top : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          exact this.trans hD_le_real
        calc
          (F * Q₁ ^ 2 * (F * R')) * ∑ k ∈ Finset.range (K_d + 1), (2 : ℝ) ^ k
            ≤ (F * Q₁ ^ 2 * (F * R')) * (2 * (10 ^ 7 * L * Y / (F * R'))) :=
              mul_le_mul_of_nonneg_left (hg.trans (by linarith)) (by positivity)
          _ = (2 * 10 ^ 7) * (F * Q₁ ^ 2 * L * Y) := by field_simp
      · simp [Finset.sum_const]
      · have hrew : ∀ k : ℕ, F * Q₁ * L ^ 2 / (F * R' * (2 : ℝ) ^ k) =
            (Q₁ * L ^ 2 / R') * (1 / (2 : ℝ) ^ k) := fun k => by field_simp
        simp_rw [hrew, ← Finset.mul_sum]
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (geom_half_sum_le K_d) (by positivity)
    rw [← Finset.mul_sum]
    have hK_log : ((K_d + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (10 ^ 8 * L * Y)) := by
      refine (natLog2_add_one_le D_top hD_pos).trans ?_
      have : Real.log (D_top : ℝ) ≤ Real.log (10 ^ 8 * L * Y) := by
        gcongr
        exact hD_le_LY.trans (by nlinarith)
      linarith
    have hJ_log : ((J_max + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (10 ^ 8 * L * Y)) := by
      refine (natLog2_add_one_le (⌊512 * L⌋₊ + 1) (Nat.succ_pos _)).trans ?_
      have hle : ((⌊512 * L⌋₊ + 1 : ℕ) : ℝ) ≤ 10 ^ 8 * L * Y := by
        push_cast
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 512 * L)
        nlinarith
      have : Real.log ((⌊512 * L⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (10 ^ 8 * L * Y) :=
        Real.log_le_log (by positivity) hle
      linarith
    have hM0 := pf.hM_fib
    have hsum_le2 :
        (2 * 10 ^ 7) * (F * Q₁ ^ 2 * L * Y) + ((K_d + 1 : ℕ) : ℝ) * (F * Q₁ ^ 2 * L) +
          2 * (Q₁ * L ^ 2 / R') ≤
        (2 * 10 ^ 7) * (1 + Real.log (10 ^ 8 * L * Y)) *
          (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R') := by
      have hA : 0 ≤ F * Q₁ ^ 2 * L * Y := by positivity
      have hB : 0 ≤ F * Q₁ ^ 2 * L := by positivity
      have hC : 0 ≤ Q₁ * L ^ 2 / R' := by positivity
      have h1 : (2 * 10 ^ 7) * (F * Q₁ ^ 2 * L * Y) ≤
          (2 * 10 ^ 7) * (1 + Real.log (10 ^ 8 * L * Y)) * (F * Q₁ ^ 2 * L * Y) := by
        nlinarith [hlog_ge]
      have h2 : ((K_d + 1 : ℕ) : ℝ) * (F * Q₁ ^ 2 * L) ≤
          (2 * 10 ^ 7) * (1 + Real.log (10 ^ 8 * L * Y)) * (F * Q₁ ^ 2 * L) := by
        have : ((K_d + 1 : ℕ) : ℝ) ≤ (2 * 10 ^ 7) * (1 + Real.log (10 ^ 8 * L * Y)) := by
          linarith [hK_log, hlog_ge]
        exact mul_le_mul_of_nonneg_right this hB
      have h3 : 2 * (Q₁ * L ^ 2 / R') ≤
          (2 * 10 ^ 7) * (1 + Real.log (10 ^ 8 * L * Y)) * (Q₁ * L ^ 2 / R') := by
        exact mul_le_mul_of_nonneg_right (by linarith [hlog_ge]) hC
      calc
        (2 * 10 ^ 7) * (F * Q₁ ^ 2 * L * Y) + ((K_d + 1 : ℕ) : ℝ) * (F * Q₁ ^ 2 * L) +
            2 * (Q₁ * L ^ 2 / R')
          ≤ (2 * 10 ^ 7) * (1 + Real.log (10 ^ 8 * L * Y)) * (F * Q₁ ^ 2 * L * Y) +
            (2 * 10 ^ 7) * (1 + Real.log (10 ^ 8 * L * Y)) * (F * Q₁ ^ 2 * L) +
            (2 * 10 ^ 7) * (1 + Real.log (10 ^ 8 * L * Y)) * (Q₁ * L ^ 2 / R') := add_le_add (add_le_add h1 h2) h3

        _ = _ := by ring
    calc
      (((J_max + 1 : ℕ) : ℝ) ^ 2 * (10 ^ 10 * T ^ 2 * M_fib)) *
          ∑ k ∈ Finset.range (K_d + 1), _
        ≤ ((2 * (1 + Real.log (10 ^ 8 * L * Y))) ^ 2 * (10 ^ 10 * T ^ 2 * M_fib)) *
            ((2 * 10 ^ 7) * (1 + Real.log (10 ^ 8 * L * Y)) *
              (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R')) := by
          refine mul_le_mul ?_ (hsum_k.trans hsum_le2)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hJ_log) (by positivity)
      _ = (8 * 10 ^ 17) * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 *
            (M_fib * (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R')) := by ring
      _ ≤ 10 ^ 19 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 *
            (M_fib * (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R')) := by
          gcongr; norm_num

  refine hsplit_all.trans ((add_le_add hSing hOffSing).trans ?_)
  have hlog3 : 1 + Real.log (10 ^ 8 * L * Y) ≤ (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 :=
    le_self_pow₀ hlog_ge (by decide)
  have hC0 := pf.hC_q1
  have hM0 := pf.hM_fib
  have hA : 0 ≤ C_q1 * L ^ 2 / (F * R') := by positivity
  have hB : 0 ≤ M_fib * (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R') := by positivity
  have hSing' :
      6 * T ^ 2 * C_q1 * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / (F * R')) ≤
      10 ^ 19 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 * (C_q1 * L ^ 2 / (F * R')) := by
    calc
      6 * T ^ 2 * C_q1 * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / (F * R'))
        = 6 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) * (C_q1 * L ^ 2 / (F * R')) := by ring
      _ ≤ 10 ^ 19 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 * (C_q1 * L ^ 2 / (F * R')) := by
        gcongr; norm_num
  calc
    _ ≤ 10 ^ 19 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 * (C_q1 * L ^ 2 / (F * R')) +
        10 ^ 19 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 *
          (M_fib * (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R')) := add_le_add hSing' le_rfl

    _ = 10 ^ 19 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 *
          (C_q1 * L ^ 2 / (F * R') +
           M_fib * (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R')) := by ring
    _ ≤ _ := by gcongr <;> norm_num




theorem rational_phase_l_mass
    (pf : PhaseFamily Idx fVal q1Val nProd μVal L Y F Q₁ R' T M_fib C_q1)
    {W : ℝ} (hW : 0 ≤ W) (w : ℝ) (hw : |w| ≤ W / L) :
    (∑ i ∈ Idx.attach,
      surfaceMass (pf.level_pos i.property) Y (positiveBox L)
        (fun n => phase ((n : ℝ) * (((μVal i.val : ℝ) / ((fVal i.val * q1Val i.val : ℕ) : ℝ)) - w)))
        (fun _ hn => (positiveBox_pos (by linarith [pf.hL]) hn).ne')) ≤
      16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + L / (F * R')) * (3 * L) * (Idx.card : ℝ) +
        144 * density6Cost * (1 + W) ^ 2 *
          (10 ^ 20 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 3 *
            (C_q1 * L ^ 2 / (F * R') +
             M_fib * (F * Q₁ ^ 2 * L * Y + F * Q₁ ^ 2 * L + Q₁ * L ^ 2 / R')))) := by
  have hL := pf.hL
  have hY := pf.hY
  have hF := pf.hF
  have hR' := pf.hR'
  have hlogY : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hpt : ∀ i : Idx,
      surfaceMass (pf.level_pos i.property) Y (positiveBox L)
        (fun n => phase ((n : ℝ) * (((μVal i.val : ℝ) / ((fVal i.val * q1Val i.val : ℕ) : ℝ)) - w)))
        (fun _ hn => (positiveBox_pos (by linarith) hn).ne') ≤
      16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + L / (F * R')) * (3 * L) +
        144 * density6Cost * (1 + W) ^ 2 *
          phaseUnitSum (fVal i.val * nProd i.val) L Y
            ((μVal i.val : ℝ) / ((fVal i.val * q1Val i.val : ℕ) : ℝ))) := by
    intro i
    let q : ℕ+ := ⟨fVal i.val * nProd i.val, pf.level_pos i.property⟩
    have h1 := surfaceMass_phase_le_unitSum hL hY hW q
      ((μVal i.val : ℝ) / ((fVal i.val * q1Val i.val : ℕ) : ℝ)) w hw
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
    have hFR_le : F * R' ≤ ((q : ℕ) : ℝ) := by
      change F * R' ≤ ((fVal i.val * nProd i.val : ℕ) : ℝ)
      rw [Nat.cast_mul]
      exact mul_le_mul (pf.hf i.val i.property).1 (pf.hn i.val i.property).1
        (by positivity) (by positivity)
    have hdiv : L / ((q : ℕ) : ℝ) ≤ L / (F * R') :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hFR_le
    gcongr
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hunit := sum_phaseUnitSum_le pf
  have hattach :
      (∑ i ∈ Idx.attach, phaseUnitSum (fVal i.val * nProd i.val) L Y
        ((μVal i.val : ℝ) / ((fVal i.val * q1Val i.val : ℕ) : ℝ))) =
      ∑ i ∈ Idx, phaseUnitSum (fVal i * nProd i) L Y
        ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ)) :=
    Finset.sum_attach Idx (fun i => phaseUnitSum (fVal i * nProd i) L Y
      ((μVal i : ℝ) / ((fVal i * q1Val i : ℕ) : ℝ)))
  rw [hattach]
  have hd6 := density6Cost_nonneg
  refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq (by ring)) ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left hunit (by positivity)

end PhaseFamily

end
end Conjectures.Goldbach.Maynard11over21.RationalPhaseMass
