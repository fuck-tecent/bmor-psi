import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem32
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem36
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.SharpDefs
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Wrap.ExciseS
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs

/-!
# Uniform-in-shift Block 1 (`ExciseShiftUStmt`): expansion and excision at the shift

Proves `ExciseShiftUStmt` from `UnifDefs.lean` uniformly for `0 < |N| ≤ (log x)^β`:
`‖Q_Y - Q^maj_Y - SminPrim‖ ≤ C' * V² * (M₁ * M₂) * Y * (log x)^(-E)`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftUnif

open KcShiftTII KcShiftTII.C2Red KcShiftSharp

open Classical

/-! ## Section 1: Uniform cores of Lemmas 3.2, 3.5, 3.6 -/

private lemma lem32_unif_core {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x θ₂ δ C E ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α βc : ℕ → ℂ}
    (hB₀ : 2 ≤ B₀) (hB₀E : E + 4 * C + 3 ≤ B₀) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hxpos : 0 < x) (hL20 : Real.exp 20 ≤ Real.log x)
    (hLN : 2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    {Y : ℕ} (hY : 1 ≤ Y) (_hne : (AY x N k lam Y).Nonempty) :
    (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b'),
        QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc a' b') ≤
      (1024 * C₃₁ * (8 : ℝ) ^ k * (576 : ℝ) ^ k) * Vmass x N k lam ^ 2 *
        ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  obtain ⟨hL1, hT3, hmn, hlogT, hAT, hmark, hα, hβ, _, _, _⟩ :=
    HA.data_setup hB₀ hδ hxpos hL20 hLN hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set T := 4 * M₁ * M₂ with hT
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  set Mp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hMp
  have hpair : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
      QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc a' b' ≤ Mp := by
    intro a' ha' b' hb'
    unfold QpairAbs
    have h4 := HA.sum4_le (fun u l => 0 < (u : ℤ) - N ∧ (a' : ℤ) ∣ (u : ℤ) - N ∧
        (b' : ℤ) ∣ (l : ℤ) - N ∧ ((u : ℤ) - N) / (a' : ℤ) = ((l : ℤ) - N) / (b' : ℤ))
      (Finset.Ioc a b) (Finset.Ioc c₂ d₂) T hmn (fun m => ‖α m‖) (fun n => ‖βc n‖) (L ^ C)
      (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
    refine le_trans h4 ?_
    obtain ⟨⟨haY, _⟩, hasq, hacard, _⟩ := HA.AY_facts hF hB0 hL1 ha'
    obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _⟩ := HA.AY_facts hF hB0 hL1 hb'
    have hp := HA.pair_tau_bound32 hC31 h31 T hT3 a' b' k hasq hacard hbsq hbcard
      (hAT Y a' ha') (hAT Y b' hb') N
    rw [HA.pow_C_four hLpos]
    have hLC : 0 ≤ L ^ (4 * C) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
    have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
    have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
    have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
      have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) haYR
      have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) hbYR
      linarith
    have hlogT0 : 0 ≤ Real.log (T : ℝ) := by
      apply Real.log_nonneg; exact_mod_cast (show 1 ≤ T by omega)
    have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
    have hTR : (T : ℝ) = 4 * X := by rw [hT, hX]; push_cast; ring
    have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
      rw [Real.rpow_add hLpos]; norm_num
    rw [hMp, hL43]
    calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 *
          ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
        ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (1 / (Y : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hLC
          apply mul_le_mul _ hinv (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = 32 * C₃₁ * 8 ^ k * X / (Y : ℝ) * (L ^ (4 * C) * L ^ 3) := by
          rw [hTR]; ring
  have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0.le
  have hcount := HA.noncop_pairs_le (AY x N k lam Y) Y (L ^ B₀) hQ1
    (fun a' ha' => by
      have := (HA.AY_facts hF hB0 hL1 ha').1
      exact ⟨le_trans hY this.1, this.2⟩)
    (fun a' ha' p hp hpa => (hmark Y a' p ha' hp hpa).1)
  have hMp0 : 0 ≤ Mp := by rw [hMp]; positivity
  have htot : (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter
      (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc a' b') ≤
      Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := by
    calc (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc a' b')
        ≤ ∑ a' ∈ AY x N k lam Y, ∑ _b' ∈ (AY x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), Mp := by
          refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
          exact hpair a' ha' b' (Finset.mem_filter.mp hb').1
      _ = Mp * ∑ a' ∈ AY x N k lam Y,
          (((AY x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := mul_le_mul_of_nonneg_left hcount hMp0
  refine le_trans htot ?_
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL20
  have h40 : 40 ≤ lam 1 :=
    calc (40 : ℝ) = 2 * 20 := by norm_num
      _ ≤ B₀ * Real.log L := mul_le_mul hB₀ hlogL (by norm_num) hB0.le
      _ ≤ lam 1 := hF.1
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hLθ : 0 ≤ L ^ θ₂ := by positivity
    have h2k : 2 * L ^ θ₂ ≤ 32 * (k : ℝ) * L ^ θ₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hLθ
    have h2 : 2 * lam k ≤ L := by linarith [hF.2.1, hLk]
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hV := HA.Vmass_lower (N := N) hF hB0 hL1 h40 hk5
  have hV2 : 1 ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 := by
    have h1 : (((1 : ℝ) / 24) ^ k) ^ 2 ≤ Vmass x N k lam ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    have h2 : (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    calc (1 : ℝ) = (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 := h2.symm
      _ ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hLexp : L ^ (4 * C + 3) / L ^ B₀ ≤ L ^ (-E) := by
    rw [← Real.rpow_sub hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hYpos : (0 : ℝ) < Y := by linarith
  calc Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀)
      = 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * (L ^ (4 * C + 3) / L ^ B₀) := by
        rw [hMp]; field_simp; ring
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLexp (by positivity)
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) *
          ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
        le_mul_of_one_le_right (by positivity) hV2
    _ = (1024 * C₃₁ * (8 : ℝ) ^ k * (576 : ℝ) ^ k) * Vmass x N k lam ^ 2 * X * (Y : ℝ) *
          L ^ (-E) := by ring

private lemma lem35_unif_core {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x θ₂ δ C ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α βc : ℕ → ℂ}
    (hB₀ : 2 ≤ B₀) (hδ : 0 < δ) (hN : N ≠ 0)
    (hxpos : 0 < x) (hL20 : Real.exp 20 ≤ Real.log x)
    (hLN : 2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    {Y : ℕ} (hY : 1 ≤ Y) {a' b' : ℕ} (ha' : a' ∈ AY x N k lam Y) (hb' : b' ∈ AY x N k lam Y)
    (t : ℤ) :
    ((∃ u l : ℤ, (b' : ℤ) * u - (a' : ℤ) * l = t * N) → ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t) ∧
    (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
        then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) ≤
      (32 * C₃₁ * (8 : ℝ) ^ k) * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) *
        Real.log x ^ (4 * C + 3) := by
  obtain ⟨_, _, _, _, _, hmark, _⟩ := HA.data_setup hB₀ hδ hxpos hL20 hLN hLk hD
  refine ⟨?_, ?_⟩
  · rintro ⟨u, l, hul⟩
    have hcop : Nat.Coprime (Nat.gcd a' b') N.natAbs :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left a' b')
        (HA.AY_coprime_N hN (fun p hp hpa => (hmark Y a' p ha' hp hpa).2))
    have hdvd : ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t * N := by
      rw [← hul]
      exact dvd_sub
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a' b')) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a' b')) _)
    have h1 : Nat.gcd a' b' ∣ t.natAbs * N.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hdvd
    exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right h1)
  · have := HA.fixed_pair_core hC31 h31 hB₀ hδ hxpos hL20 hLN hLk hD hY ha' hb' t
    refine le_trans this (le_of_eq ?_)
    ring

private lemma lem36_unif_core {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x θ₂ δ C ζ ζβ B₀ A₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α βc : ℕ → ℂ} {η ψ : ℝ → ℝ}
    (hB₀ : 2 ≤ B₀) (hA₀ : 0 < A₀) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hη : IsBump η) (hψ : IsCutoff ψ) (hN : N ≠ 0)
    (hxpos : 0 < x) (hL20 : Real.exp 20 ≤ Real.log x)
    (hLN : 2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x)
    (hLζ : 4 * Real.log x ^ θ₂ ≤ Real.log x ^ ζ)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    {Y : ℕ} (hY : 1 ≤ Y) :
    (∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y, Nat.Coprime a' b' →
      ∀ m ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, ∀ s ∈ Finset.Ioc c₂ d₂,
        α m ≠ 0 → α r ≠ 0 → βc n ≠ 0 → βc s ≠ 0 →
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N →
          Nat.gcd b' s = 1 ∧ Nat.gcd a' n = 1) ∧
        (b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n)) ∧
    QmajAbsSel x N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y
      (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) ≤
      (229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k) * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 + 3 * A₀ - B₀) := by
  obtain ⟨hL1, _, _, _, _, hmark, _, _, _, _, _⟩ := HA.data_setup hB₀ hδ hxpos hL20 hLN hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hθζ' : 2 * L ^ θ₂ < L ^ ζ := by
    have : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith
  have hαs := hD.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr _ _
    have hrough : ∀ q, α q ≠ 0 → (q = 1 ∨ Real.exp (L ^ ζ) < (q.minFac : ℝ)) := by
      intro q hq
      by_contra hcon
      exact hq (hαs q (fun h => hcon h.2.2))
    exact HA.lem36_parts hN hF hB0 hL1 hθζ'
      (fun p hp hpab => by
        rcases hpab with h | h
        · exact (hmark Y a' p ha' hp h).2
        · exact (hmark Y b' p hb' hp h).2) ha' hb' hcop (hrough m hαm) (hrough r hαr)
  · set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
    have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hYpos : (0 : ℝ) < Y := by linarith
    set Q : ℝ := L ^ B₀ with hQ
    have hQpos : 0 < Q := Real.rpow_pos_of_pos hLpos _
    set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ) with hH₀
    have hH₀0 : 0 ≤ H₀ := by positivity
    set Kp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hKp
    have hKp0 : 0 ≤ Kp := by positivity
    set D : ℝ := H₀ * Kp * (2 * (k : ℝ)) * (14 * (Y : ℝ) / Q) with hDdef
    have hD0 : 0 ≤ D := by positivity
    have hpp : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
        (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
          ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0) ≤ D := by
      intro a' ha' b' hb'
      by_cases hcop : Nat.Coprime a' b'
      · obtain ⟨⟨haY, ha4⟩, _, hacard, _⟩ := HA.AY_facts hF hB0 hL1 ha'
        obtain ⟨⟨hbY, hb4⟩, _, hbcard, _⟩ := HA.AY_facts hF hB0 hL1 hb'
        have hcore : ∀ t : ℤ, (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
            ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
            then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) ≤ Kp := by
          intro t
          have := HA.fixed_pair_core hC31 h31 hB₀ hδ hxpos hL20 hLN hLk hD hY ha' hb' t
          rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one, mul_one] at this
          exact this
        have hpbig : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') → Q < p ∧ ¬ (p : ℤ) ∣ N ∧ p ≤ 4 * Y := by
          intro p hp hpab
          have hm' : Q < p ∧ (N.natAbs : ℝ) < p := by
            rcases hpab with h | h
            · exact hmark Y a' p ha' hp h
            · exact hmark Y b' p hb' hp h
          refine ⟨hm'.1, fun hpN => ?_, ?_⟩
          · have h1 : p ∣ N.natAbs := Int.natCast_dvd.mp hpN
            have h2 : p ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h1
            have : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h2
            linarith [hm'.2]
          · rcases hpab with h | h
            · exact le_trans (Nat.le_of_dvd (by omega) h) ha4
            · exact le_trans (Nat.le_of_dvd (by omega) h) hb4
        exact HA.pair36 H₀ Kp Q hH₀0 hKp0 hQpos Y N a' b' k (by omega) (by omega)
          (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc
          (fun t' => ‖Hmaj x N ψ A₀ Y t' a' b'‖) (η ((a' : ℝ) / (Y : ℝ))) (η ((b' : ℝ) / (Y : ℝ)))
          (hη.2.2 _) (hη.2.2 _) (fun _ => norm_nonneg _)
          (fun t' => HA.norm_Hmaj_le hψ hN hY hL1.le hA₀ t' a' b')
          hacard hbcard hpbig hcore
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ =>
            if_neg (fun h => hcop h.1))) hD0
    have hcardAY : ((AY x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) := by
      have h1 : (AY x N k lam Y).card ≤ (Finset.Icc Y (4 * Y)).card := by
        unfold AY
        exact Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      have : (AY x N k lam Y).card ≤ 4 * Y := by omega
      exact_mod_cast this
    have hconv : QmajAbsSel x N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y
        (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) =
        ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y, ∑ m ∈ Finset.Ioc a b,
          ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0 := by
      unfold QmajAbsSel
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      beta_reduce
      by_cases hc : Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
    rw [hconv]
    calc (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y, ∑ m ∈ Finset.Ioc a b,
          ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0)
        ≤ ∑ _a' ∈ AY x N k lam Y, ∑ _b' ∈ AY x N k lam Y, D :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpp a' ha' b' hb'
      _ = ((AY x N k lam Y).card : ℝ) ^ 2 * D := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
      _ ≤ (4 * (Y : ℝ)) ^ 2 * D :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2) hD0
      _ = (229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k) * X * (Y : ℝ) *
            L ^ (4 * C + 3 + 3 * A₀ - B₀) := by
          rw [Real.rpow_sub hLpos, Real.rpow_add hLpos, hDdef, hH₀, hKp, hQ]
          field_simp
          ring

/-! ## Section 2: Algebraic and summation helpers -/

private lemma sum6_subU {R : Type*} [AddCommGroup R] (A B C : Finset ℕ)
    (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s) -
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, g a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C,
        (f a b m r n s - g a b m r n s) := by
  simp only [Finset.sum_sub_distrib]

private lemma norm_sum6_leU (A B C : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ‖∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s‖ ≤
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ‖f a b m r n s‖ := by
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
  exact norm_sum_le _ _

private lemma noncop_Qmaj_pair_leU {x A₀ C₃₅ C : ℝ} {N : ℤ} {ψ : ℝ → ℝ}
    {Y M₁ M₂ a' b' : ℕ} {I₁ I₂ : Finset ℕ} {α βc : ℕ → ℂ}
    (hψ : IsCutoff ψ) (hN : N ≠ 0) (hY : 1 ≤ Y) (hL : 1 ≤ Real.log x) (hA₀ : 0 < A₀)
    (hC35 : 0 < C₃₅) (ha'1 : 1 ≤ a') (ha'4 : a' ≤ 4 * Y)
    (h35 : ∀ t : ℤ,
      ((∃ u l : ℤ, (b' : ℤ) * u - (a' : ℤ) * l = t * N) → ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t) ∧
      (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
          then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) ≤
        C₃₅ * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3)) :
    (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
          ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
      224 * C₃₅ * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3 + 3 * A₀) := by
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  set d := Nat.gcd a' b' with hddef
  have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left b' (by omega)
  have hd4 : d ≤ 4 * Y := le_trans (Nat.gcd_le_left b' (by omega)) ha'4
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ) with hH₀def
  have hH₀0 : 0 ≤ H₀ := by positivity
  set Tset := (Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ)).filter
    (fun t : ℤ => (d : ℤ) ∣ t) with hTset
  set w : ℕ → ℕ → ℕ → ℕ → ℝ := fun m r n s => ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ with hwdef
  have hw0 : ∀ m r n s, 0 ≤ w m r n s := fun _ _ _ _ => by positivity
  have hpt : ∀ m r n s,
      w m r n s * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤
        H₀ * ∑ t ∈ Tset,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 := by
    intro m r n s
    set t' : ℤ := (b' : ℤ) * m * n - (a' : ℤ) * r * s
    have hH := HA.norm_Hmaj_le hψ hN hY hL hA₀ t' a' b'
    have hR0 : 0 ≤ H₀ * ∑ t ∈ Tset, if t' = t * N then w m r n s else 0 :=
      mul_nonneg hH₀0 (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw0])
    split_ifs at hH with hcond
    · obtain ⟨hNt, hsmall⟩ := hcond
      set t := t' / N
      have htN : t' = t * N := (Int.ediv_mul_cancel hNt).symm
      have htI : t ∈ Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ) := by
        rw [abs_lt] at hsmall
        refine Finset.mem_Ioo.mpr ⟨?_, ?_⟩
        · have : (-((5 * Y : ℕ) : ℤ) : ℝ) < ((t : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((t : ℤ) : ℝ) < (((5 * Y : ℕ) : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      have hdt : (d : ℤ) ∣ t := by
        apply (h35 t).1
        refine ⟨(m * n : ℕ), (r * s : ℕ), ?_⟩
        push_cast
        linarith [htN]
      have htmem : t ∈ Tset := Finset.mem_filter.mpr ⟨htI, hdt⟩
      have hsingle := Finset.single_le_sum
        (f := fun t₀ : ℤ => if t' = t₀ * N then w m r n s else 0)
        (fun _ _ => by split_ifs <;> simp [hw0]) htmem
      rw [if_pos htN] at hsingle
      calc w m r n s * ‖Hmaj x N ψ A₀ Y t' a' b'‖
          ≤ w m r n s * H₀ := mul_le_mul_of_nonneg_left hH (hw0 m r n s)
        _ = H₀ * w m r n s := mul_comm _ _
        _ ≤ H₀ * ∑ t₀ ∈ Tset, if t' = t₀ * N then w m r n s else 0 :=
            mul_le_mul_of_nonneg_left hsingle hH₀0
    · have : w m r n s * ‖Hmaj x N ψ A₀ Y t' a' b'‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hw0 m r n s) hH
      exact le_trans this hR0
  have h1 : (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      w m r n s * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
      H₀ * ∑ t ∈ Tset, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 := by
    calc _ ≤ ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            H₀ * ∑ t ∈ Tset,
              if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
            Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hpt m r n s
      _ = H₀ * ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, ∑ t ∈ Tset,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 := by
          simp only [← Finset.mul_sum]
      _ = _ := by
          congr 1
          exact HA.sum4_comm I₁ I₂ Tset
            (fun m r n s t => if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0)
  set Kp : ℝ := C₃₅ * (d : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3) with hKpdef
  have hKp0 : 0 ≤ Kp := by positivity
  have h2 : (∑ t ∈ Tset, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0) ≤
      (Tset.card : ℝ) * Kp := by
    calc _ ≤ ∑ _t ∈ Tset, Kp := Finset.sum_le_sum fun t _ => (h35 t).2
      _ = (Tset.card : ℝ) * Kp := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Tset.card : ℝ) ≤ 14 * (Y : ℝ) / (d : ℝ) := HA.card_mult_Ioo Y d hd1 hd4
  have hLadd : L ^ (4 * C + 3 + 3 * A₀) = L ^ (4 * C + 3) * L ^ (3 * A₀) :=
    Real.rpow_add hLpos (4 * C + 3) (3 * A₀)
  calc (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        w m r n s * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖)
      ≤ H₀ * ((Tset.card : ℝ) * Kp) := le_trans h1 (mul_le_mul_of_nonneg_left h2 hH₀0)
    _ ≤ H₀ * ((14 * (Y : ℝ) / (d : ℝ)) * Kp) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hKp0) hH₀0
    _ = 224 * C₃₅ * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * (L ^ (4 * C + 3) * L ^ (3 * A₀)) := by
        rw [hH₀def, hKpdef]
        field_simp [hYpos.ne', hdR.ne']
        ring
    _ = 224 * C₃₅ * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀) := by
        rw [hLadd]

private lemma Hmin_eq_zero_of_dvd_t'U {x ζ : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ} {Y : ℕ}
    {t' : ℤ} {a' b' p : ℕ}
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hψ : IsCutoff ψ)
    (ht'0 : t' ≠ 0) (hp : p.Prime) (hpt' : (p : ℤ) ∣ t')
    (hpN : (N.natAbs : ℝ) < (p : ℝ)) (hp5Y : 5 * (Y : ℝ) < (p : ℝ)) :
    Hmin x N ψ A₀ Y t' a' b' = 0 := by
  unfold Hmin
  by_cases hNt : N ∣ t'
  · rw [if_pos hNt]
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    set t := t' / N
    have htN : t' = t * N := (Int.ediv_mul_cancel hNt).symm
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, zero_mul] at htN; exact ht'0 htN
    have hpNotN : ¬ ((p : ℤ) ∣ N) := by
      intro hd
      have h1 : p ∣ N.natAbs := Int.natCast_dvd.mp hd
      have h2 : p ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h1
      have : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h2
      linarith
    have hpt : (p : ℤ) ∣ t := by
      rw [htN] at hpt'
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpt' with h | h
      · exact h
      · exact absurd h hpNotN
    have hp_le_t : (p : ℝ) ≤ |(t : ℝ)| := by
      have h1 : p ∣ t.natAbs := Int.natCast_dvd.mp hpt
      have h2 : p ≤ t.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) h1
      have h3 : (p : ℝ) ≤ (t.natAbs : ℝ) := by exact_mod_cast h2
      have h4 : (t.natAbs : ℝ) = |(t : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith
    have harg : (t' : ℝ) / ((N : ℝ) * (Y : ℝ)) = (t : ℝ) / (Y : ℝ) := by
      rw [htN]; push_cast; field_simp [hNR, hYpos.ne']
    have hψ0 : ψ ((t' : ℝ) / ((N : ℝ) * (Y : ℝ))) = 0 := by
      rw [harg]
      apply hψ.2.2.1
      rw [abs_div, abs_of_pos hYpos, le_div_iff₀ hYpos]
      linarith
    rw [hψ0]
    simp
  · rw [if_neg hNt]

private lemma Hmin_eq_zero_of_noncop_ms_rnU {x ζ : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ}
    {Y a' b' m r n s : ℕ}
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hψ : IsCutoff ψ)
    (_hm0 : m ≠ 0) (_hr0 : r ≠ 0) (hb1 : 1 < b')
    (hm_rough : m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
    (hr_rough : r = 1 ∨ Real.exp (Real.log x ^ ζ) < (r.minFac : ℝ))
    (hzero : b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n)
    (hbs : Nat.Coprime b' s)
    (hNexp : (N.natAbs : ℝ) < Real.exp (Real.log x ^ ζ))
    (h5Yexp : 5 * (Y : ℝ) ≤ Real.exp (Real.log x ^ ζ))
    (hnc : ¬ (Nat.Coprime m s ∧ Nat.Coprime r n)) :
    Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' = 0 := by
  set t' : ℤ := (b' : ℤ) * m * n - (a' : ℤ) * r * s
  have ht'0 : t' ≠ 0 := by
    intro h0
    have heqZ : (b' : ℤ) * m * n = (a' : ℤ) * r * s := sub_eq_zero.mp h0
    have heq : b' * m * n = a' * r * s := by exact_mod_cast heqZ
    have hbd : b' ∣ s := (hzero heq).1
    have hbg : b' ∣ Nat.gcd b' s := Nat.dvd_gcd dvd_rfl hbd
    rw [hbs.gcd_eq_one] at hbg
    have := Nat.dvd_one.mp hbg
    omega
  have hex : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ t' ∧ Real.exp (Real.log x ^ ζ) < (p : ℝ) := by
    by_cases hms : Nat.Coprime m s
    · have hrn : ¬ Nat.Coprime r n := fun h => hnc ⟨hms, h⟩
      set g := Nat.gcd r n
      have hg1 : g ≠ 1 := hrn
      have hp : g.minFac.Prime := Nat.minFac_prime hg1
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpr : g.minFac ∣ r := hpg.trans (Nat.gcd_dvd_left r n)
      have hpn : g.minFac ∣ n := hpg.trans (Nat.gcd_dvd_right r n)
      refine ⟨g.minFac, hp, ?_, ?_⟩
      · refine dvd_sub ?_ ?_
        · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpn) _
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpr) _) _
      · rcases hr_rough with rfl | hgt
        · exact absurd (Nat.dvd_one.mp hpr) hp.ne_one
        · have hle : r.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hp.two_le hpr
          have hleR : (r.minFac : ℝ) ≤ (g.minFac : ℝ) := by exact_mod_cast hle
          linarith
    · set g := Nat.gcd m s
      have hg1 : g ≠ 1 := hms
      have hp : g.minFac.Prime := Nat.minFac_prime hg1
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpm : g.minFac ∣ m := hpg.trans (Nat.gcd_dvd_left m s)
      have hps : g.minFac ∣ s := hpg.trans (Nat.gcd_dvd_right m s)
      refine ⟨g.minFac, hp, ?_, ?_⟩
      · refine dvd_sub ?_ ?_
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpm) _) _
        · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hps) _
      · rcases hm_rough with rfl | hgt
        · exact absurd (Nat.dvd_one.mp hpm) hp.ne_one
        · have hle : m.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hp.two_le hpm
          have hleR : (m.minFac : ℝ) ≤ (g.minFac : ℝ) := by exact_mod_cast hle
          linarith
  obtain ⟨p, hp, hpt', hpexp⟩ := hex
  exact Hmin_eq_zero_of_dvd_t'U (ζ := ζ) hN hY hψ ht'0 hp hpt' (lt_trans hNexp hpexp)
    (lt_of_le_of_lt h5Yexp hpexp)

private lemma coprime_PQ_iffU {x : ℝ} {N : ℤ} {a' b' m r n s : ℕ}
    (ha' : 1 ≤ a') (hcop : Nat.Coprime a' b')
    (hmn_pos : 0 < ((m * n : ℕ) : ℤ) - N) (hrs_pos : 0 < ((r * s : ℕ) : ℤ) - N)
    (hmn_le : (((m * n : ℕ) : ℤ) - N : ℝ) ≤ 5 * x) :
    (∃ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
        ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)) ↔
      (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N := by
  constructor
  · rintro ⟨q, _, h1, h2⟩
    have e1 : (b' : ℤ) * (((m * n : ℕ) : ℤ) - N) = (a' : ℤ) * (((r * s : ℕ) : ℤ) - N) := by
      rw [h1, h2]; ring
    push_cast at e1
    linarith
  · intro heq
    set u : ℕ := (((m * n : ℕ) : ℤ) - N).toNat
    set v : ℕ := (((r * s : ℕ) : ℤ) - N).toNat
    have hu : (u : ℤ) = ((m * n : ℕ) : ℤ) - N := Int.toNat_of_nonneg (le_of_lt hmn_pos)
    have hv : (v : ℤ) = ((r * s : ℕ) : ℤ) - N := Int.toNat_of_nonneg (le_of_lt hrs_pos)
    have hu_pos : 1 ≤ u := by omega
    have hbu_avZ : (b' : ℤ) * (u : ℤ) = (a' : ℤ) * (v : ℤ) := by
      rw [hu, hv]; push_cast; linarith
    have hbu_av : b' * u = a' * v := by exact_mod_cast hbu_avZ
    have ha_dvd_bu : a' ∣ b' * u := ⟨v, by rw [hbu_av]⟩
    have ha_dvd_u : a' ∣ u := hcop.dvd_of_dvd_mul_left ha_dvd_bu
    set q : ℕ := u / a'
    have haq : a' * q = u := Nat.mul_div_cancel' ha_dvd_u
    have hbq : b' * q = v := by
      have h1 : a' * (b' * q) = a' * v := by
        calc a' * (b' * q) = b' * (a' * q) := by ring
          _ = b' * u := by rw [haq]
          _ = a' * v := hbu_av
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a') h1
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · rw [hq0, mul_zero] at haq
        omega
      · exact hqpos
    have hq_le : q ≤ Nat.floor (5 * x) := by
      have hq_u : q ≤ u := by
        calc q = 1 * q := (one_mul q).symm
          _ ≤ a' * q := Nat.mul_le_mul_right q ha'
          _ = u := haq
      have hu_le : (u : ℝ) ≤ 5 * x := by
        have : ((u : ℤ) : ℝ) = (((m * n : ℕ) : ℤ) - N : ℝ) := by exact_mod_cast hu
        have hmn_le' := hmn_le
        push_cast at this hmn_le' ⊢
        linarith
      exact le_trans hq_u (Nat.le_floor hu_le)
    refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, ?_, ?_⟩
    · rw [← hu, ← haq]; push_cast; ring
    · rw [← hv, ← hbq]; push_cast; ring

private lemma param_ineqsU {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hP : ParamHypS θ₂ ζ ι ϱ δ C E ζβ k) :
    0 < A0parS C E ζ ζβ ι ϱ k ∧
    2 ≤ B0parS δ C E ζ ζβ ι ϱ k ∧
    E + 4 * C + 3 ≤ B0parS δ C E ζ ζβ ι ϱ k ∧
    3 * A0parS C E ζ ζβ ι ϱ k + 2 ≤ B0parS δ C E ζ ζβ ι ϱ k ∧
    E + 4 * C + 3 + 3 * A0parS C E ζ ζβ ι ϱ k ≤ B0parS δ C E ζ ζβ ι ϱ k := by
  have hP' := hP
  obtain ⟨_, _, _, _, _, hι, _, _, _, _, hC, hE, _, _hF, hk, _, _⟩ := hP'
  obtain ⟨_, _, _, _, hA0, _, _, hB50, _, _, _⟩ := paramHypS_facts hP
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  exact ⟨hA0, by linarith, by linarith, by linarith, by linarith⟩

/-! ## Section 3: Main theorem `excise_shiftU` -/

set_option maxHeartbeats 2000000 in
theorem excise_shiftU : ExciseShiftUStmt := by
  intro β θ₂ ζ ι ϱ δ C E ζβ k hPU η ψ hη hψ
  obtain ⟨hP, hβ0, hβ1, hβζ, _⟩ := hPU
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hδ, hδ2, hC, hE, _, _, hk, _, _⟩ := hP'
  obtain ⟨hA₀, hB2, hBE, _hBA, hBEA⟩ := param_ineqsU hP
  set A₀ := A0parS C E ζ ζβ ι ϱ k
  set B₀ := B0parS δ C E ζ ζβ ι ϱ k
  have hB0pos : 0 < B₀ := by linarith
  obtain ⟨C₃₁, hC31, h31⟩ := HA.tau_sq_prog
  set C32 : ℝ := 1024 * C₃₁ * (8 : ℝ) ^ k * (576 : ℝ) ^ k
  set C35 : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k
  set C36 : ℝ := 229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k
  have hC32 : 0 < C32 := by positivity
  have hC35 : 0 < C35 := by positivity
  have hC36 : 0 < C36 := by
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  obtain ⟨xL, hxL_3, hxL⟩ := x_large_unif (k := k) hβ0 hβ1 hθ (by linarith) hθζ hk
  obtain ⟨L_βζ, hL_βζ⟩ := Filter.eventually_atTop.mp
    (ev_mul_rpow_beta_add_one_le (c := 1) hβ0 hβζ one_pos)
  set L_extra : ℝ := max (((2 * (k : ℝ) + 5) : ℝ) ^ (1 / (ζ - θ₂))) L_βζ
  set x₀ : ℝ := max xL (Real.exp L_extra)
  have hx₀3 : 3 ≤ x₀ := le_trans hxL_3 (le_max_left _ _)
  refine ⟨C32 + (7168 * C35 + C36) * (576 : ℝ) ^ k, by positivity, x₀, hx₀3, fun x hx => ?_⟩
  have hxL' : xL ≤ x := le_trans (le_max_left _ _) hx
  have hxE' : Real.exp L_extra ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hxpos, hL20, _hL2b, hLζ, hLk, hLN_all⟩ := hxL x hxL'
  set L := Real.log x with hLdef
  have hL_extra : L_extra ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxE'
  have hL2_sq_le : (L + 2) ^ 2 ≤ x := by
    have he20 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ L / 2 by linarith)
    have h1 : L + 2 ≤ Real.exp (L / 2) := by nlinarith
    calc (L + 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (L / 2) * Real.exp (L / 2) := sq _
      _ = Real.exp (L / 2 + L / 2) := (Real.exp_add _ _).symm
      _ = Real.exp L := by congr 1; ring
      _ = x := Real.exp_log hxpos
  intro N hN hNβ lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY hne
  have hLN : 2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x := hLN_all N hNβ
  have hLNL : 2 * ((N.natAbs : ℝ) + 1) ≤ L := hLN_all N hNβ
  have hNβL : (N.natAbs : ℝ) ≤ L ^ β := by rw [hLdef]; exact hNβ
  obtain ⟨hL1, _, _, _, _, hmark, _, _, hXle, _hM1_1, _hM2_1⟩ :=
    HA.data_setup hB2 hδ hxpos hL20 hLN hLk hD
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hF := hD.1
  have hR := hD.2.1
  have hCo := hD.2.2
  -- Vmass lower bound: 1 ≤ 576^k * V^2
  have hV2 : 1 ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 := by
    have hlogL : 20 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hLpos]; exact hL20
    have h40 : 40 ≤ lam 1 :=
      calc (40 : ℝ) = 2 * 20 := by norm_num
        _ ≤ B₀ * Real.log L := mul_le_mul hB2 hlogL (by norm_num) hB0pos.le
        _ ≤ lam 1 := hF.1
    have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hLθ : 0 ≤ L ^ θ₂ := by positivity
      have h2k : 2 * L ^ θ₂ ≤ 32 * (k : ℝ) * L ^ θ₂ :=
        mul_le_mul_of_nonneg_right (by linarith) hLθ
      have h2 : 2 * lam k ≤ L := by linarith [hF.2.1, hLk]
      calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
        _ = x := Real.exp_log hxpos
        _ ≤ 5 * x := by linarith
    have hV := HA.Vmass_lower (N := N) hF hB0pos hL1 h40 hk5
    have h1 : (((1 : ℝ) / 24) ^ k) ^ 2 ≤ Vmass x N k lam ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    have h2 : (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    calc (1 : ℝ) = (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 := h2.symm
      _ ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  -- Size bounds for N and 5Y vs exp(L^ζ) and x^(3/4)
  have hxN' : ((N.natAbs : ℝ) + 2) ^ 2 ≤ x := by
    have h1 : (N.natAbs : ℝ) + 2 ≤ L + 2 := by linarith
    exact le_trans (pow_le_pow_left₀ (by positivity) h1 2) hL2_sq_le
  have hN_lt_x34 : (N.natAbs : ℝ) < x ^ (3 / 4 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ x := by linarith [le_trans hx₀3 hx]
    have h1 : (N.natAbs : ℝ) + 2 ≤ x ^ (1 / 2 : ℝ) := by
      have hsq : ((N.natAbs : ℝ) + 2) ^ (2 : ℝ) ≤ x := by
        simpa [Real.rpow_two] using hxN'
      have := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one] at this
    have h2 : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  have hN_le_x : (N.natAbs : ℝ) ≤ x := by
    have hN0 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ (N.natAbs : ℝ) + 2 := by linarith
    have hN2 : (N.natAbs : ℝ) ≤ ((N.natAbs : ℝ) + 2) ^ 2 :=
      calc (N.natAbs : ℝ) ≤ ((N.natAbs : ℝ) + 2) * 1 := by linarith
        _ ≤ ((N.natAbs : ℝ) + 2) * ((N.natAbs : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((N.natAbs : ℝ) + 2) ^ 2 := by ring
    exact le_trans hN2 hxN'
  have hNexp : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have h1 : L ^ β + 1 ≤ L ^ ζ := by
      simpa only [one_mul] using hL_βζ L (le_trans (le_max_right _ _) hL_extra)
    have h2 : (N.natAbs : ℝ) + 1 ≤ L ^ ζ := by linarith
    linarith [Real.add_one_le_exp (L ^ ζ)]
  have h5Yexp : 5 * (Y : ℝ) ≤ Real.exp (L ^ ζ) := by
    obtain ⟨a₀, ha₀⟩ := hne
    have hYa₀ : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (HA.AY_facts hF hB0pos hL1 ha₀).1.1
    have ha₀_exp : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      HA.AY_le_exp hF hB0pos hL1 ha₀
    have h5e4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hgap : (2 * (k : ℝ) + 5) * L ^ θ₂ ≤ L ^ ζ :=
      HA.rpow_gap hθζ (by positivity) hL1.le (le_trans (le_max_left _ _) hL_extra)
    have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1.le hθ.le
    have hexp_le : 2 * (k : ℝ) * L ^ θ₂ + 4 ≤ L ^ ζ := by
      have : 2 * (k : ℝ) * L ^ θ₂ + 5 * L ^ θ₂ = (2 * (k : ℝ) + 5) * L ^ θ₂ := by ring
      linarith
    calc 5 * (Y : ℝ) ≤ 5 * Real.exp (2 * (k : ℝ) * L ^ θ₂) := by linarith
      _ ≤ Real.exp 4 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul_of_nonneg_right h5e4 (Real.exp_nonneg _)
      _ = Real.exp (2 * (k : ℝ) * L ^ θ₂ + 4) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr hexp_le
  -- Set up the 6-fold sums
  set A := AY x N k lam Y
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  let W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a' b' m r n s =>
    ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
      α m * star (α r) * βc n * star (βc s)
  let PQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    ∃ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
      ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)
  let Pprim : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  -- Rewrite SminPrim over full I₁
  have hSmin_eq : SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if Pprim a' b' m r n s then
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        else 0 := by
    unfold SminPrim
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    set I₁r := I₁.filter (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))
    have hrm_zero : ∀ m ∈ I₁, m ∉ I₁r → α m = 0 := by
      intro m hm hmr
      apply hCo.2.2.1 m
      intro hcond
      apply hmr
      exact Finset.mem_filter.mpr ⟨hm, hcond.2.2⟩
    have hr_sum : ∀ m,
        (∑ r ∈ I₁r, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0) =
        ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0 := by
      intro m
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrr => ?_
      have hαr : α r = 0 := hrm_zero r hr hrr
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      simp [W, hαr]
    calc _ = ∑ m ∈ I₁r, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
              if Pprim a' b' m r n s then
                W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
              else 0 := Finset.sum_congr rfl fun m _ => hr_sum m
      _ = _ := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hmr => ?_
          have hαm : α m = 0 := hrm_zero m hm hmr
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
            Finset.sum_eq_zero fun s _ => ?_
          simp [W, hαm]
  -- Combine QY - QmajY - SminPrim into one 6-fold sum
  have hdiff : ((QY x N k lam η h I₁ I₂ α βc Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h I₁ I₂ α βc Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0)) := by
    rw [KcShiftSharp.Wrap.QY_expand_shift hY, hSmin_eq]
    unfold QmajY
    rw [sum6_subU A I₁ I₂, sum6_subU A I₁ I₂]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [W, PQ]
    split_ifs <;> rfl
  -- Define the three real majorant terms
  let T1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' ∧
        0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
        (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
        (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
    then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0
  let T2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' then
      ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  let T3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
      η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  have hT1_nonneg : ∀ a' b' m r n s, 0 ≤ T1 a' b' m r n s := fun _ _ _ _ _ _ => by
    dsimp [T1]; split_ifs <;> positivity
  have hT2_nonneg : ∀ a' b' m r n s, 0 ≤ T2 a' b' m r n s := fun _ _ _ _ _ _ => by
    dsimp [T2]; split_ifs <;> positivity
  have hT3_nonneg : ∀ a' b' m r n s, 0 ≤ T3 a' b' m r n s := fun a' b' _ _ _ _ => by
    dsimp [T3]
    split_ifs
    · have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
      have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
      positivity
    · exact le_rfl
  -- Helper: norm of W
  have hW_norm_η : ∀ a' b' m r n s,
      ‖W a' b' m r n s‖ ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ := by
    intro a' b' m r n s
    have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
    have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
    have hha := hh a'
    have hhb := hh b'
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
      abs_of_nonneg (mul_nonneg hηa hηb), abs_mul, abs_of_nonneg hηa, abs_of_nonneg hηb]
    have hhh : ‖h a'‖ * ‖h b'‖ ≤ 1 := mul_le_one₀ hha (norm_nonneg _) hhb
    have hrest : 0 ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖) := by positivity
    calc η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
          ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖
        = (‖h a'‖ * ‖h b'‖) * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖)) := by ring
      _ ≤ 1 * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖)) := mul_le_mul_of_nonneg_right hhh hrest
      _ = _ := by ring
  have hW_norm : ∀ a' b' m r n s, ‖W a' b' m r n s‖ ≤ ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ := by
    intro a' b' m r n s
    have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
    have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
    have hηη : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 :=
      mul_le_one₀ hηa.2 hηb.1 hηb.2
    have h1 := hW_norm_η a' b' m r n s
    have hrest : 0 ≤ ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ := by positivity
    calc ‖W a' b' m r n s‖
        ≤ (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ))) *
            (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖) := by linarith
      _ ≤ 1 * (‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖) := mul_le_mul_of_nonneg_right hηη hrest
      _ = _ := one_mul _
  -- Uniform Lem36 facts for this x, N, lam, Y
  obtain ⟨h36_alg, h36_sum⟩ :=
    lem36_unif_core hC31 h31 hB2 hA₀ hδ hk hη hψ hN hxpos hL20 hLN hLζ hLk hD hY
  -- Pointwise bound on each 6-tuple
  have hpt : ∀ a' ∈ A, ∀ b' ∈ A, ∀ m ∈ I₁, ∀ r ∈ I₁, ∀ n ∈ I₂, ∀ s ∈ I₂,
      ‖(if PQ a' b' m r n s then W a' b' m r n s else 0) -
        W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
        (if Pprim a' b' m r n s then
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        else 0)‖ ≤
      T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s := by
    intro a' ha' b' hb' m hm r hr n hn s hs
    have hnonneg : 0 ≤ T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s := by
      linarith [hT1_nonneg a' b' m r n s, hT2_nonneg a' b' m r n s, hT3_nonneg a' b' m r n s]
    by_cases hnz : α m ≠ 0 ∧ α r ≠ 0 ∧ βc n ≠ 0 ∧ βc s ≠ 0
    swap
    · have hW0 : W a' b' m r n s = 0 := by
        simp only [not_and_or, not_not] at hnz
        rcases hnz with h1 | h1 | h1 | h1 <;> simp [W, h1]
      simp [hW0]; exact hnonneg
    obtain ⟨hαm, hαr, hβn, hβs⟩ := hnz
    obtain ⟨⟨ha'Y, ha'4⟩, _, _ha'card, _⟩ := HA.AY_facts hF hB0pos hL1 ha'
    obtain ⟨⟨hb'Y, hb'4⟩, _, hb'card, _⟩ := HA.AY_facts hF hB0pos hL1 hb'
    have ha'1 : 1 ≤ a' := le_trans hY ha'Y
    have hb'1 : 1 ≤ b' := le_trans hY hb'Y
    by_cases hcop : Nat.Coprime a' b'
    · -- Coprime case
      have hmn_pos : 0 < ((m * n : ℕ) : ℤ) - N := by
        have hm1 : M₁ < m := lt_of_le_of_lt hR.2.2.2.2.1 (Finset.mem_Ioc.mp hm).1
        have hn1 : M₂ < n := lt_of_le_of_lt hR.2.2.2.2.2.2.1 (Finset.mem_Ioc.mp hn).1
        have hmnR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((m * n : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul (by exact_mod_cast hm1.le) (by exact_mod_cast hn1.le)
            (by positivity) (by positivity)
        have hNR : (N : ℝ) ≤ (N.natAbs : ℝ) := by
          have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [e]; exact le_abs_self _
        have : (N : ℝ) < ((m * n : ℕ) : ℝ) := lt_of_le_of_lt hNR (lt_of_lt_of_le hN_lt_x34
          (le_trans hR.2.2.1 hmnR))
        have : (N : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have hrs_pos : 0 < ((r * s : ℕ) : ℤ) - N := by
        have hr1 : M₁ < r := lt_of_le_of_lt hR.2.2.2.2.1 (Finset.mem_Ioc.mp hr).1
        have hs1 : M₂ < s := lt_of_le_of_lt hR.2.2.2.2.2.2.1 (Finset.mem_Ioc.mp hs).1
        have hrsR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((r * s : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul (by exact_mod_cast hr1.le) (by exact_mod_cast hs1.le)
            (by positivity) (by positivity)
        have hNR : (N : ℝ) ≤ (N.natAbs : ℝ) := by
          have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [e]; exact le_abs_self _
        have : (N : ℝ) < ((r * s : ℕ) : ℝ) := lt_of_le_of_lt hNR (lt_of_lt_of_le hN_lt_x34
          (le_trans hR.2.2.1 hrsR))
        have : (N : ℤ) < ((r * s : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have hmn_le : (((m * n : ℕ) : ℤ) - N : ℝ) ≤ 5 * x := by
        have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hR.2.2.2.2.2.1
        have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hR.2.2.2.2.2.2.2
        have hmn4 : ((m * n : ℕ) : ℝ) ≤ 4 * x := by
          have : m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
          have h1 : ((m * n : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by
            have : ((m * n : ℕ) : ℝ) ≤ (((2 * M₁) * (2 * M₂) : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at this ⊢; linarith
          linarith [hXle]
        have hNneg : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
          have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [e]; exact neg_le_abs _
        push_cast at hmn4 ⊢; linarith [hN_le_x]
      have hPQ_iff := coprime_PQ_iffU ha'1 hcop hmn_pos hrs_pos hmn_le
      have hab : |(b' : ℤ) - (a' : ℤ)| ≤ 4 * (Y : ℤ) := by
        rw [abs_le]; omega
      have hsplit := KcShiftSharp.Wrap.arc_split_shift (x := x) (A₀ := A₀) hN hY hψ.2.1
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' hab
      have hsub_eq : (if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' := by
        have h1 : (if PQ a' b' m r n s then W a' b' m r n s else 0) =
            W a' b' m r n s *
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N then 1 else 0) := by
          by_cases hq : PQ a' b' m r n s
          · rw [if_pos hq, if_pos (hPQ_iff.mp hq), mul_one]
          · rw [if_neg hq, if_neg (fun h => hq (hPQ_iff.mpr h)), mul_zero]
        rw [h1, ← hsplit]
        ring
      rw [hsub_eq]
      by_cases hpr : Pprim a' b' m r n s
      · rw [if_pos hpr, sub_self, norm_zero]; exact hnonneg
      · rw [if_neg hpr, sub_zero]
        by_cases hbn : Nat.Coprime b' s ∧ Nat.Coprime a' n
        · -- Subcase 2c: m⊥s ∧ r⊥n fails, so Hmin = 0
          have hnc : ¬ (Nat.Coprime m s ∧ Nat.Coprime r n) :=
            fun h => hpr ⟨hcop, hbn.1, hbn.2, h.1, h.2⟩
          have hm0 : m ≠ 0 := by
            have := (Finset.mem_Ioc.mp hm).1; omega
          have hr0 : r ≠ 0 := by
            have := (Finset.mem_Ioc.mp hr).1; omega
          have hb1 : 1 < b' := by
            by_contra hle1
            have hb_eq1 : b' = 1 := by omega
            rw [hb_eq1, Nat.primeFactors_one, Finset.card_empty] at hb'card
            omega
          have hm_rough : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) := by
            by_contra hc
            exact hαm (hCo.2.2.1 m (fun h => hc h.2.2))
          have hr_rough : r = 1 ∨ Real.exp (L ^ ζ) < (r.minFac : ℝ) := by
            by_contra hc
            exact hαr (hCo.2.2.1 r (fun h => hc h.2.2))
          have hzero : b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n :=
            (h36_alg a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr hβn hβs).2
          have hHmin0 := Hmin_eq_zero_of_noncop_ms_rnU (A₀ := A₀) hN hY hψ hm0 hr0 hb1
            hm_rough hr_rough hzero hbn.1 hNexp h5Yexp hnc
          rw [hHmin0, mul_zero, norm_zero]
          exact hnonneg
        · -- Subcase 2b: gcd(b',s) > 1 or gcd(a',n) > 1
          have hgt : 1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n := by
            have hgb0 : 0 < Nat.gcd b' s := Nat.gcd_pos_of_pos_left s (by omega)
            have hga0 : 0 < Nat.gcd a' n := Nat.gcd_pos_of_pos_left n (by omega)
            by_cases h1 : Nat.Coprime b' s
            · right
              have h2 : Nat.gcd a' n ≠ 1 := fun h => hbn ⟨h1, h⟩
              omega
            · left
              have h2 : Nat.gcd b' s ≠ 1 := h1
              omega
          have hne_t : (b' : ℤ) * m * n - (a' : ℤ) * r * s ≠ ((b' : ℤ) - (a' : ℤ)) * N := by
            intro heq
            have h1 := (h36_alg a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr hβn hβs).1 heq
            rcases hgt with h | h <;> omega
          rw [if_neg hne_t] at hsplit
          have hHmin_eq : Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
              - Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' :=
            eq_neg_of_add_eq_zero_right hsplit
          rw [hHmin_eq, norm_mul, norm_neg]
          have hle3 : ‖W a' b' m r n s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤
              T3 a' b' m r n s := by
            dsimp [T3]
            rw [if_pos ⟨hcop, hgt⟩]
            exact mul_le_mul_of_nonneg_right (hW_norm_η a' b' m r n s) (norm_nonneg _)
          linarith [hT1_nonneg a' b' m r n s, hT2_nonneg a' b' m r n s]
    · -- Non-coprime case
      have hpr_false : ¬ Pprim a' b' m r n s := fun h => hcop h.1
      rw [if_neg hpr_false, sub_zero]
      have htri := norm_sub_le (if PQ a' b' m r n s then W a' b' m r n s else 0)
        (W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b')
      have h1 : ‖if PQ a' b' m r n s then W a' b' m r n s else 0‖ ≤ T1 a' b' m r n s := by
        by_cases hq : PQ a' b' m r n s
        · rw [if_pos hq]
          obtain ⟨q, hqI, h1q, h2q⟩ := hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
          have ha0Z : (a' : ℤ) ≠ 0 := by exact_mod_cast (by omega : a' ≠ 0)
          have hb0Z : (b' : ℤ) ≠ 0 := by exact_mod_cast (by omega : b' ≠ 0)
          have hpos : 0 < ((m * n : ℕ) : ℤ) - N := by
            rw [h1q]; positivity
          have hda : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := ⟨q, h1q⟩
          have hdb : (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N := ⟨q, h2q⟩
          have hdiv : (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) =
              (((r * s : ℕ) : ℤ) - N) / (b' : ℤ) := by
            rw [h1q, h2q, Int.mul_ediv_cancel_left _ ha0Z, Int.mul_ediv_cancel_left _ hb0Z]
          dsimp [T1]
          rw [if_pos ⟨hcop, hpos, hda, hdb, hdiv⟩]
          exact hW_norm a' b' m r n s
        · rw [if_neg hq, norm_zero]
          exact hT1_nonneg a' b' m r n s
      have h2 : ‖W a' b' m r n s *
          Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤ T2 a' b' m r n s := by
        dsimp [T2]
        rw [if_pos hcop, norm_mul]
        exact mul_le_mul_of_nonneg_right (hW_norm a' b' m r n s) (norm_nonneg _)
      linarith [hT3_nonneg a' b' m r n s]
  -- Bound the three 6-fold sums
  have hS1 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      T1 a' b' m r n s) ≤
      C32 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have heq : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        T1 a' b' m r n s) =
        ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
          QpairAbs N I₁ I₂ α βc a' b' := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b' _ => ?_
      unfold QpairAbs
      by_cases hcop : Nat.Coprime a' b'
      · rw [if_neg (not_not.mpr hcop)]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
        dsimp [T1]; rw [if_neg (fun h => h.1 hcop)]
      · rw [if_pos hcop]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
        dsimp [T1]
        by_cases hc : 0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
            (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
            (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
        · rw [if_pos ⟨hcop, hc⟩]; push_cast at hc; rw [if_pos hc]
        · rw [if_neg (fun h => hc h.2)]; push_cast at hc; rw [if_neg hc]
    rw [heq]
    exact lem32_unif_core hC31 h31 hB2 hBE hδ hk hxpos hL20 hLN hLk hD hY hne
  have hS2 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      T2 a' b' m r n s) ≤
      7168 * C35 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        L ^ (-E) := by
    set Mp : ℝ := 224 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀) with hMp
    have hMp0 : 0 ≤ Mp := by positivity
    have h1 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        T2 a' b' m r n s) =
        ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
          ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b' _ => ?_
      by_cases hcop : Nat.Coprime a' b'
      · rw [if_neg (not_not.mpr hcop)]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
        dsimp [T2]; rw [if_neg (not_not.mpr hcop)]
      · rw [if_pos hcop]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
        dsimp [T2]; rw [if_pos hcop]
    rw [h1]
    have h2 : (∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
        ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
        Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
      calc _ ≤ ∑ a' ∈ A, ∑ _b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'), Mp := by
            refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
            have hb'A : b' ∈ A := (Finset.mem_filter.mp hb').1
            have ha'facts := (HA.AY_facts hF hB0pos hL1 ha').1
            exact noncop_Qmaj_pair_leU hψ hN hY hL1.le hA₀ hC35 (le_trans hY ha'facts.1) ha'facts.2
              (fun t => lem35_unif_core hC31 h31 hB2 hδ hN hxpos hL20 hLN hLk hD hY ha' hb'A t)
        _ = Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0pos.le
    have hcount := HA.noncop_pairs_le A Y (L ^ B₀) hQ1
      (fun a' ha' => by
        have := (HA.AY_facts hF hB0pos hL1 ha').1
        exact ⟨le_trans hY this.1, this.2⟩)
      (fun a' ha' p hp hpa => (hmark Y a' p ha' hp hpa).1)
    have hLexp : L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀ ≤ L ^ (-E) := by
      rw [← Real.rpow_sub hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    calc _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) :=
          le_trans h2 (mul_le_mul_of_nonneg_left hcount hMp0)
      _ = 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            (L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀) := by
          rw [hMp]; field_simp [hYpos.ne']; ring
      _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
          mul_le_mul_of_nonneg_left hLexp (by positivity)
      _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
          le_mul_of_one_le_right (by positivity) hV2
      _ = 7168 * C35 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (-E) := by ring
  have hS3 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      T3 a' b' m r n s) ≤
      C36 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have heq : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        T3 a' b' m r n s) =
        QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α βc Y
          (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) := by
      unfold QmajAbsSel
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp [T3]
      by_cases hc : Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
    rw [heq]
    have hLexp : L ^ (4 * C + 3 + 3 * A₀ - B₀) ≤ L ^ (-E) :=
      Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    calc QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α βc Y
          (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n))
        ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀ - B₀) := h36_sum
      _ ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
          mul_le_mul_of_nonneg_left hLexp (by positivity)
      _ ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
          le_mul_of_one_le_right (by positivity) hV2
      _ = C36 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (-E) := by ring
  -- Final assembly
  rw [hdiff]
  have hsum_add : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      (T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s)) =
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T1 a' b' m r n s) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T2 a' b' m r n s) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T3 a' b' m r n s) := by
    simp only [Finset.sum_add_distrib]
  calc ‖∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0))‖
      ≤ ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ‖(if PQ a' b' m r n s then W a' b' m r n s else 0) -
            W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
            (if Pprim a' b' m r n s then
              W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
            else 0)‖ := norm_sum6_leU A I₁ I₂ _
    _ ≤ ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          (T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s) :=
        Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' =>
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs =>
          hpt a' ha' b' hb' m hm r hr n hn s hs
    _ = (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T1 a' b' m r n s) +
        (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T2 a' b' m r n s) +
        (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T3 a' b' m r n s) :=
        hsum_add
    _ ≤ C32 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
        7168 * C35 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) +
        C36 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by linarith
    _ = (C32 + (7168 * C35 + C36) * (576 : ℝ) ^ k) * Vmass x N k lam ^ 2 *
          ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring

end KcShiftUnif
