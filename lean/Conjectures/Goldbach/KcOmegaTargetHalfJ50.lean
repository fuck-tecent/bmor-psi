import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SmallTwists
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.TwistedPrimes
import Conjectures.Goldbach.KcTargetThm113Powers.TypeICenter
import Conjectures.Goldbach.KcOmegaTargetHalfJ50.TypeIChain

namespace KcOmegaHalfJ50.Glue

open Finset Filter

noncomputable section

private theorem glue_mertens : KcOmegaHalfJ50.mertensWindowStmt := by
  obtain ⟨C, hC, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨C, ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant, hC, fun x hx => ?_⟩
  have hset : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.one_le, h.2⟩, h.1⟩⟩
  rw [hset]
  exact hM x hx

private theorem glue_smallTwists : KcOmegaHalfJ50.SmallTwistsStmt := by
  intro δ A₀ A₁ G₀ ζ hδ hδ2 hA₀ hA₁ hG hζ hζ1
  filter_upwards [GoldbachPowers113.small_twists hδ hδ2 hA₀ hA₁ hG hζ hζ1] with N hN
  intro M a b hM hMN hMa hbM t ht
  have hc := hN M a b hM hMN hMa hbM t 0 ht le_rfl zero_le_one
  have hfun : GoldbachPowers113.roughMobiusCoeff N M a b
      (Real.exp ((Real.log (N : ℝ)) ^ ζ)) 0 t =
      KcOmegaHalfJ50.alphaModeZ ζ N a b t := by
    funext m
    unfold GoldbachPowers113.roughMobiusCoeff KcOmegaHalfJ50.alphaModeZ
      KcOmegaHalfJ50.clippedZ KcOmegaHalfJ50.supportedZ KcOmegaHalfJ50.sharpCutZ
      KcOmegaHalfJ50.muC KcOmegaHalfJ50.phase
    by_cases hh : a < m ∧ m ≤ b ∧ m.Coprime N ∧
        ∀ p ∈ m.primeFactors, Real.exp ((Real.log (N : ℝ)) ^ ζ) < (p : ℝ)
    · rw [ite_eq_left hh, ite_eq_left hh]
      simp [mul_comm Complex.I]
    · rw [ite_eq_right hh, ite_eq_right hh, zero_mul]
  rw [← hfun]
  exact hc

private theorem glue_primeTwist : KcOmegaHalfJ50.PrimeTwistStmt := by
  obtain ⟨C, hC, h⟩ := GoldbachPowers113.Twist.prime_twist_interval
  refine ⟨C, hC, fun {q} _ χ t a b hχ ha hab hl => ?_⟩
  refine le_trans (le_of_eq ?_) (h χ t a b hχ ha hab hl)
  refine congrArg (‖·‖) ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  exact Finset.mem_filter.trans Finset.mem_filter.symm

private def WsetWin (N a : ℕ) (η : ℝ) :=
  (Finset.Icc 1 N).filter (fun v =>
    (KcOmegaHalfJ50.loWin N η ≤ v ∧ v ≤ KcOmegaHalfJ50.hiWin N η) ∧
      a ∣ N - v ∧ ((N - v) / a).Prime)

private lemma image_window {N a : ℕ} {η : ℝ} (ha : 0 < a)
    (hord : 1 ≤ KcOmegaHalfJ50.loWin N η ∧ KcOmegaHalfJ50.loWin N η ≤ KcOmegaHalfJ50.hiWin N η ∧
      KcOmegaHalfJ50.hiWin N η + 1 ≤ N) :
    WsetWin N a η = (KcOmegaHalfJ50.sample (N / a)
      (KcOmegaHalfJ50.loSample N η a) (KcOmegaHalfJ50.hiSample N η a)).image (fun q => N - a * q) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hi, ⟨hv1, hv2⟩, had, hq⟩ := Finset.mem_filter.mp hv
    have vn := (Finset.mem_Icc.mp hi).2
    have eq := Nat.mul_div_cancel' had
    refine Finset.mem_image.mpr ⟨(N - v) / a,
      (KcOmegaHalfJ50.window_sample_iff ha hord).mpr ⟨hq, by omega, by omega, by omega⟩, ?_⟩
    omega
  · intro him
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp him
    obtain ⟨hp, hl, hh, hlt⟩ := (KcOmegaHalfJ50.window_sample_iff ha hord).mp hq
    have diff : N - (N - a * q) = a * q := by omega
    apply Finset.mem_filter.mpr
    rw [diff, Nat.mul_div_cancel_left _ ha]
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le ..⟩, ⟨hl, hh⟩, dvd_mul_right .., hp⟩

private theorem transpose_window (N : ℕ) (η : ℝ)
    (hord : 1 ≤ KcOmegaHalfJ50.loWin N η ∧ KcOmegaHalfJ50.loWin N η ≤ KcOmegaHalfJ50.hiWin N η ∧
      KcOmegaHalfJ50.hiWin N η + 1 ≤ N)
    (fam : Finset ℕ) (hA : ∀ a ∈ fam, 0 < a) (G : ℕ → ℝ) :
    ∑ v ∈ Finset.Icc 1 N, KcOmegaHalfJ50.primeWindowF N η fam v * G v =
    ∑ a ∈ fam, ∑ q ∈ KcOmegaHalfJ50.sample (N / a)
      (KcOmegaHalfJ50.loSample N η a) (KcOmegaHalfJ50.hiSample N η a),
        Real.log (q : ℝ) * G (N - a * q) := by
  have expr (v : ℕ) : KcOmegaHalfJ50.primeWindowF N η fam v * G v =
      ∑ a ∈ fam, if (KcOmegaHalfJ50.loWin N η ≤ v ∧ v ≤ KcOmegaHalfJ50.hiWin N η) ∧
        a ∣ N - v ∧ ((N - v) / a).Prime then Real.log (((N - v) / a : ℕ) : ℝ) * G v else 0 := by
    by_cases hv : KcOmegaHalfJ50.loWin N η ≤ v ∧ v ≤ KcOmegaHalfJ50.hiWin N η
    · simp only [KcOmegaHalfJ50.primeWindowF, hv, ite_true, true_and, Finset.sum_mul, ite_mul, zero_mul]
    · simp [KcOmegaHalfJ50.primeWindowF, hv]
  simp_rw [expr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_filter]
  change (∑ v ∈ WsetWin N a η, Real.log (((N - v) / a : ℕ) : ℝ) * G v) = _
  rw [image_window (hA a ha) hord]
  have facts (q) (hq : q ∈ KcOmegaHalfJ50.sample (N / a)
      (KcOmegaHalfJ50.loSample N η a) (KcOmegaHalfJ50.hiSample N η a)) : a * q ≤ N :=
    ((KcOmegaHalfJ50.window_sample_iff (hA a ha) hord).mp hq).2.2.2.le
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl; intro q hq
    simp only [Nat.sub_sub_self (facts q hq), Nat.mul_div_cancel_left _ (hA a ha)]
  · intro q hq t ht e
    change N - a * q = N - a * t at e
    have d : a * q = a * t := by have h₁ := facts q hq; have h₂ := facts t ht; omega
    exact Nat.eq_of_mul_eq_mul_left (hA a ha) d

private theorem glue_typeI : KcOmegaHalfJ50.TypeIWindowStmt := by
  intro ζ η hζ hζ1 hη0 hη4
  obtain ⟨C, hC, hcent⟩ := GoldbachPreparation.TypeICombined.central_typeI ζ 1 hζ hζ1 zero_lt_one
  refine ⟨C, hC, ?_⟩
  have hU_lo : ∀ᶠ N : ℕ in atTop, GoldbachPreparation.TypeICombined.Ucut N ≤ KcOmegaHalfJ50.loWin N η := by
    have hgr := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 47 / 50)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 / η)
    filter_upwards [hgr, eventually_ge_atTop (2 : ℕ)] with N h1 hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmul : 1 ≤ η * (N : ℝ) ^ (47 / 50 : ℝ) := by
      have := (div_le_iff₀ hη0).mp h1
      dsimp only [Function.comp_apply] at this
      linarith
    have hU : (GoldbachPreparation.TypeICombined.Ucut N : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) :=
      Nat.floor_le (by positivity)
    have hlo : η * (N : ℝ) ≤ (KcOmegaHalfJ50.loWin N η : ℝ) := Nat.le_ceil _
    have hprod : (N : ℝ) ^ (47 / 50 : ℝ) * (N : ℝ) ^ (3 / 50 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNp]; norm_num
    have hle : (GoldbachPreparation.TypeICombined.Ucut N : ℝ) ≤ (KcOmegaHalfJ50.loWin N η : ℝ) := by
      calc (GoldbachPreparation.TypeICombined.Ucut N : ℝ)
          ≤ (N : ℝ) ^ (3 / 50 : ℝ) := hU
        _ = 1 * (N : ℝ) ^ (3 / 50 : ℝ) := (one_mul _).symm
        _ ≤ (η * (N : ℝ) ^ (47 / 50 : ℝ)) * (N : ℝ) ^ (3 / 50 : ℝ) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = η * (N : ℝ) := by rw [mul_assoc, hprod]
        _ ≤ (KcOmegaHalfJ50.loWin N η : ℝ) := hlo
    exact_mod_cast hle
  have hord_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ KcOmegaHalfJ50.loWin N η ∧ KcOmegaHalfJ50.loWin N η ≤ KcOmegaHalfJ50.hiWin N η ∧
      KcOmegaHalfJ50.hiWin N η + 1 ≤ N := by
    filter_upwards [KcOmegaHalfJ50.eventually_nested_scales (j := 1) le_rfl 0 hη0 hη4] with N hS
    exact hS.hWin_ord
  filter_upwards [hcent, GoldbachPreparation.TypeICombined.vaughan_cutoffs, hU_lo, hord_ev]
    with N hrow hcut hUlo hord
  dsimp only
  intro fam hEven hfam
  let L := Real.log (N : ℝ)
  let Z := ⌊Real.exp (L ^ ζ)⌋₊
  have hhi_guard : ∀ a ∈ fam,
      GoldbachPreparation.TypeICombined.Ucut N ≤ N - a * KcOmegaHalfJ50.hiSample N η a ∧
      a * KcOmegaHalfJ50.hiSample N η a < N := by
    intro a ha
    have hle : a * KcOmegaHalfJ50.hiSample N η a ≤ N - KcOmegaHalfJ50.loWin N η := by
      unfold KcOmegaHalfJ50.hiSample
      exact Nat.mul_div_le (N - KcOmegaHalfJ50.loWin N η) a
    omega
  have hbound := hrow (GoldbachPreparation.TypeICombined.Ucut N)
    (GoldbachPreparation.TypeICombined.Vcut N) fam
    (KcOmegaHalfJ50.loSample N η)
    (KcOmegaHalfJ50.hiSample N η)
    hEven hcut.1 hcut.2.1 hcut.2.2.1 hcut.2.2.2.1 (fun a ha => by
      have h := hfam a ha
      have hg := hhi_guard a ha
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hg.1, hg.2⟩)
  have hsamp : ∀ a, KcOmegaHalfJ50.sample (N / a) (KcOmegaHalfJ50.loSample N η a) (KcOmegaHalfJ50.hiSample N η a) =
      GoldbachPreparation.TypeICombined.sample (N / a)
        (KcOmegaHalfJ50.loSample N η a) (KcOmegaHalfJ50.hiSample N η a) := by
    intro a
    unfold KcOmegaHalfJ50.sample GoldbachPreparation.TypeICombined.sample
    ext q; simp only [Finset.mem_filter]
  have hraw_eq : (∑ a ∈ fam,
      GoldbachPreparation.TypeICombined.rawI N a Z
        (GoldbachPreparation.TypeICombined.Ucut N) (GoldbachPreparation.TypeICombined.Vcut N)
        (KcOmegaHalfJ50.loSample N η a) (KcOmegaHalfJ50.hiSample N η a)) =
      ∑ v ∈ Finset.Icc 1 N,
        KcOmegaHalfJ50.primeWindowF N η fam v *
          (GoldbachPreparation.TypeICenter.roughInd Z v *
            GoldbachPreparation.TypeICenter.rowValue N Z
              (GoldbachPreparation.TypeICombined.Ucut N)
              (GoldbachPreparation.TypeICombined.Vcut N) v) := by
    rw [transpose_window N η hord fam (fun a ha => (hfam a ha).1)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hfa := hfam a ha
    have hg := hhi_guard a ha
    rw [GoldbachPreparation.TypeICenter.raw_sample hg.1, ← hsamp a]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_mem := Finset.mem_filter.mp hq
    have hqZ : Z < q := hfa.2.2.2.2 q hq_mem.2.2.1 hq_mem.2.2.2
    have hax : a * q ≤ N := ((KcOmegaHalfJ50.window_sample_iff hfa.1 hord).mp hq).2.2.2.le
    rw [GoldbachPreparation.TypeICenter.exact_sieve hfa.2.2.1 hq_mem.2.1 hqZ hax]
    ring
  rw [hraw_eq] at hbound
  have hdom : ∀ W, KcOmegaHalfJ50.domain N Z W = GoldbachPreparation.TypeIMain.domain N Z W := by
    classical
    intro W
    unfold KcOmegaHalfJ50.domain GoldbachPreparation.TypeIMain.domain
    ext d
    exact ⟨fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h),
           fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h)⟩
  have hpair : KcOmegaHalfJ50.pairSet N Z (KcOmegaHalfJ50.WindowBoxes.Ucut N) (KcOmegaHalfJ50.WindowBoxes.Vcut N) =
      GoldbachPreparation.TypeIWeights.pairSet N Z
        (GoldbachPreparation.TypeICombined.Ucut N) (GoldbachPreparation.TypeICombined.Vcut N) := by
    unfold KcOmegaHalfJ50.pairSet GoldbachPreparation.TypeIWeights.pairSet
    ext t
    simp only [Finset.mem_filter, Finset.mem_product, hdom]
    rfl
  have hhit : ∀ v h, KcOmegaHalfJ50.hit v h = GoldbachPreparation.TypeIBrun.hit v h := by
    intro v h
    unfold KcOmegaHalfJ50.hit GoldbachPreparation.TypeIBrun.hit
    by_cases hd : h ∣ v <;> simp [hd]
  have hrowVal : ∀ v, KcOmegaHalfJ50.rowValue N Z (KcOmegaHalfJ50.WindowBoxes.Ucut N) (KcOmegaHalfJ50.WindowBoxes.Vcut N) v =
      GoldbachPreparation.TypeICenter.rowValue N Z
        (GoldbachPreparation.TypeICombined.Ucut N) (GoldbachPreparation.TypeICombined.Vcut N) v := by
    intro v
    unfold KcOmegaHalfJ50.rowValue GoldbachPreparation.TypeICenter.rowValue
    rw [hdom, hpair]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact Finset.sum_congr rfl fun d _ => by rw [hhit]
    · exact Finset.sum_congr rfl fun t _ => by
        unfold GoldbachPreparation.TypeIWeights.product
        rw [hhit]
  have hrough : ∀ v, KcOmegaHalfJ50.roughInd Z v = GoldbachPreparation.TypeICenter.roughInd Z v := by
    intro v
    unfold KcOmegaHalfJ50.roughInd GoldbachPreparation.TypeICenter.roughInd
    have hiff : KcOmegaHalfJ50.Rough Z v ↔ GoldbachPreparation.TypeIBrun.Rough Z v := Iff.rfl
    by_cases hr : KcOmegaHalfJ50.Rough Z v
    · simp [hr, hiff.mp hr]
    · simp [hr, mt hiff.mpr hr]
  have hlhs : (∑ v ∈ Finset.Icc 1 N,
        KcOmegaHalfJ50.primeWindowF N η fam v *
          (KcOmegaHalfJ50.roughInd Z v *
            KcOmegaHalfJ50.rowValue N Z (KcOmegaHalfJ50.WindowBoxes.Ucut N) (KcOmegaHalfJ50.WindowBoxes.Vcut N) v)) =
      ∑ v ∈ Finset.Icc 1 N,
        KcOmegaHalfJ50.primeWindowF N η fam v *
          (GoldbachPreparation.TypeICenter.roughInd Z v *
            GoldbachPreparation.TypeICenter.rowValue N Z
              (GoldbachPreparation.TypeICombined.Ucut N) (GoldbachPreparation.TypeICombined.Vcut N) v) :=
    Finset.sum_congr rfl fun v _ => by rw [hrough, hrowVal]
  have hC2_eq : KcOmegaHalfJ50.C2 = KcOmegaTargetModmV2.PrincipalMuPhi.C2 := by
    unfold KcOmegaHalfJ50.C2 KcOmegaTargetModmV2.PrincipalMuPhi.C2
    refine tprod_congr fun p => ?_
    by_cases hp : Nat.Prime p ∧ 2 < p <;> simp [hp]
  have hS0_eq : ∀ K, KcOmegaHalfJ50.S0 K = KcOmegaTargetModmV2.PrincipalMuPhi.S0 K := by
    intro K
    unfold KcOmegaHalfJ50.S0 KcOmegaTargetModmV2.PrincipalMuPhi.S0
    refine congrArg₂ (fun x y => 2 * x * y) hC2_eq ?_
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    exact Finset.mem_filter.trans Finset.mem_filter.symm
  have hrhs : (∑ a ∈ fam, KcOmegaHalfJ50.S0 (N * a) *
        ∑ q ∈ KcOmegaHalfJ50.sample (N / a) (KcOmegaHalfJ50.loSample N η a) (KcOmegaHalfJ50.hiSample N η a),
          Real.log (q : ℝ)) =
      ∑ a ∈ fam, KcOmegaTargetModmV2.PrincipalMuPhi.S0 (N * a) *
        ∑ q ∈ GoldbachPreparation.TypeICombined.sample (N / a)
          (KcOmegaHalfJ50.loSample N η a) (KcOmegaHalfJ50.hiSample N η a), Real.log (q : ℝ) :=
    Finset.sum_congr rfl fun a _ => by rw [hS0_eq, hsamp]
  rw [hlhs, hrhs]
  exact hbound

end
end KcOmegaHalfJ50.Glue

theorem Conjectures.Goldbach.KcOmegaTargetHalfJ50 : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
    ∀ j : ℕ, 50 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (1/2 - ε) * H j N ≤ (piJb j N : ℝ)) :=
  KcOmegaHalfJ50.frozen_target_of_inputs
    KcOmegaHalfJ50.Glue.glue_mertens
    KcOmegaHalfJ50.Glue.glue_smallTwists
    KcOmegaHalfJ50.Glue.glue_primeTwist
    KcOmegaHalfJ50.Glue.glue_typeI
