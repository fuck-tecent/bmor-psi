import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P040
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P100
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P087

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise.
Source SHA256 20f0e3c59e590e57ac9ad8698e86db9886150b29febe29017c807ce85d13aeae; Git blob 4f6fb8e4fdeecf83f0288800b6656dce60620815.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001


/-!
# Block 1 (`ExciseShiftStmt`): expansion and excision at the shift

Proves `ExciseShiftStmt` from `TypeII/C2/Red/Interface.lean`:
`‖Q_Y - Q^maj_Y - SminPrim‖ ≤ C' * V² * (M₁ * M₂) * Y * (log x)^(-E)`.

Structure:
1. `arc_split`: `H^maj_N(t') + H^min_N(t') = 1_{t' = (b - a) N}` for `|b - a| ≤ 4Y`.
2. `QY_expand`: expands `Q_Y` into the 6-fold sum over `(a', b', m, r, n, s)`.
3. `noncop_Qmaj_le`: bounds the non-coprime `a', b'` part of `Q^maj_Y` via `Lem35`, `norm_Hmaj_le`,
   `card_mult_Ioo`, and `noncop_pairs_le`.
4. `Hmin_eq_zero_of_noncop_ms_rn`: shows `H^min_N(t'; a', b') = 0` when `a' ⊥ b'`, `b' ⊥ s`,
   `a' ⊥ n`, and `¬ (m ⊥ s ∧ r ⊥ n)` (using `Lem36` (iii) for `t' ≠ 0` and roughness of `m, r`).
5. `excise_shift`: combines `QY_expand`, `arc_split`, `lem32`, `noncop_Qmaj_le`, and `lem36`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII
namespace C2Red

open Classical

/-! ## Section 1: Arc split and expansion of `Q_Y` -/

private lemma majorArcs_meas (L A₀ : ℝ) (Y : ℕ) :
    MeasurableSet (majorArcs L A₀ Y) ∧ majorArcs L A₀ Y ⊆ Set.Icc (0 : ℝ) 1 ∧
      MeasureTheory.volume (majorArcs L A₀ Y) ≤
        ENNReal.ofReal ((⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) *
          (2 * (2 * L ^ A₀ / (Y : ℝ)))) := by
  by_cases hδ : 0 ≤ 2 * L ^ A₀ / (Y : ℝ)
  · exact KcThm26.MinRed.major_arc_measurable_and_vol ⌊L ^ A₀⌋₊ (2 * L ^ A₀ / (Y : ℝ)) hδ
  · have hempty : majorArcs L A₀ Y = ∅ := by
      ext θ
      simp only [majorArcs, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, q, _, j, _, _, hj⟩
      exact hδ ((abs_nonneg _).trans hj)
    rw [hempty]
    exact ⟨MeasurableSet.empty, Set.empty_subset _, by simp⟩

lemma arc_split_shift {x : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ} {Y : ℕ} (hN : N ≠ 0) (hY : 1 ≤ Y)
    (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1) (t : ℤ) (a b : ℕ)
    (hab : |(b : ℤ) - (a : ℤ)| ≤ 4 * (Y : ℤ)) :
    Hmaj x N ψ A₀ Y t a b + Hmin x N ψ A₀ Y t a b =
      if t = ((b : ℤ) - (a : ℤ)) * N then 1 else 0 := by
  obtain ⟨hmeas, hsub, _⟩ := majorArcs_meas (Real.log x) A₀ Y
  unfold Hmaj Hmin
  by_cases hNt : N ∣ t
  · simp only [hNt, ite_true]
    rw [← mul_add]
    set F : ℝ → ℂ := fun θ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
      (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))
    have hint : MeasureTheory.IntegrableOn F (Set.Icc (0 : ℝ) 1) := by
      apply Continuous.integrableOn_Icc
      fun_prop
    have hsplit := MeasureTheory.integral_inter_add_sdiff hmeas hint
    rw [Set.inter_eq_right.mpr hsub] at hsplit
    have hmin : minorArcs (Real.log x) A₀ Y = Set.Icc (0 : ℝ) 1 \ majorArcs (Real.log x) A₀ Y := rfl
    rw [hmin, hsplit, KcThm26.MinRed.fourier_orthogonality_Icc]
    obtain ⟨t₀, rfl⟩ := hNt
    rw [Int.mul_ediv_cancel_left _ hN]
    by_cases ht : t₀ - (b : ℤ) + (a : ℤ) = 0
    · have ht' : N * t₀ = ((b : ℤ) - (a : ℤ)) * N := by
        have : t₀ = (b : ℤ) - (a : ℤ) := by linarith
        rw [this]; ring
      simp only [ht, ite_true, ht', mul_one]
      have hval : ((((b : ℤ) - (a : ℤ)) * N : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)) =
          (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) / (Y : ℝ) := by
        have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
        push_cast; field_simp
      rw [hval, hψ1]
      · simp
      · have hY' : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
        rw [abs_div, abs_of_pos hY', div_le_iff₀ hY']
        have h2 : ((|(b : ℤ) - (a : ℤ)| : ℤ) : ℝ) ≤ ((4 * (Y : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hab
        push_cast at h2 ⊢; linarith
    · have ht' : ¬ (N * t₀ = ((b : ℤ) - (a : ℤ)) * N) := by
        intro h
        apply ht
        have : t₀ = (b : ℤ) - (a : ℤ) := by
          have h2 : N * t₀ = N * ((b : ℤ) - (a : ℤ)) := by rw [h]; ring
          exact mul_left_cancel₀ hN h2
        linarith
      simp [ht, ht']
  · simp only [hNt, ite_false, add_zero]
    have : ¬ (t = ((b : ℤ) - (a : ℤ)) * N) := fun h => hNt ⟨(b : ℤ) - (a : ℤ), by rw [h]; ring⟩
    simp [this]

private lemma sum3_mul_sum3 {R : Type*} [Semiring R] (A B C : Finset ℕ) (f g : ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ m ∈ B, ∑ n ∈ C, f a m n) * (∑ b ∈ A, ∑ r ∈ B, ∑ s ∈ C, g b r s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a m n * g b r s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]

private lemma sum_comm7 {R : Type*} [AddCommMonoid R] (Q A B C : Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ q ∈ Q, ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f q a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ∑ q ∈ Q, f q a b m r n s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]

private lemma sum6_sub {R : Type*} [AddCommGroup R] (A B C : Finset ℕ)
    (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s) -
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, g a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C,
        (f a b m r n s - g a b m r n s) := by
  simp only [Finset.sum_sub_distrib]

private lemma norm_sum6_le (A B C : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ‖∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s‖ ≤
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ‖f a b m r n s‖ := by
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
  exact norm_sum_le _ _

/-- Expansion of `Q_Y` as a 6-fold sum over `(a, b, m, r, n, s)`. -/
lemma QY_expand_shift {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η : ℝ → ℝ} {h : ℕ → ℂ}
    {I₁ I₂ : Finset ℕ} {α β : ℕ → ℂ} {Y : ℕ} (hY : 1 ≤ Y) :
    ((QY x N k lam η h I₁ I₂ α β Y : ℝ) : ℂ) =
      ∑ a ∈ AY x N k lam Y, ∑ b ∈ AY x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if (∃ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
            ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ) ∧ ((r * s : ℕ) : ℤ) - N = (b : ℤ) * (q : ℤ))
        then ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
          α m * star (α r) * β n * star (β s)
        else 0 := by
  set A := AY x N k lam Y
  set Qs := Finset.Icc 1 (Nat.floor (5 * x))
  let F : ℕ → ℕ → ℕ → ℕ → Prop := fun a m n q => ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ)
  let w : ℕ → ℕ → ℕ → ℂ := fun a m n => ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n
  have hS : ∀ q, SY x N k lam η h I₁ I₂ α β Y q =
      ∑ a ∈ A, ∑ m ∈ I₁, ∑ n ∈ I₂, if F a m n q then w a m n else 0 := by
    intro q
    unfold SY
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter]
  have hterm_q : ∀ q, ((‖SY x N k lam η h I₁ I₂ α β Y q‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if F a m n q then w a m n else 0) * star (if F b r s q then w b r s else 0) := by
    intro q
    have hsq : ((‖SY x N k lam η h I₁ I₂ α β Y q‖ ^ 2 : ℝ) : ℂ) =
        SY x N k lam η h I₁ I₂ α β Y q * star (SY x N k lam η h I₁ I₂ α β Y q) := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
    rw [hsq, hS q]
    have hstar : star (∑ b ∈ A, ∑ r ∈ I₁, ∑ s ∈ I₂, if F b r s q then w b r s else 0) =
        ∑ b ∈ A, ∑ r ∈ I₁, ∑ s ∈ I₂, star (if F b r s q then w b r s else 0) := by
      simp only [star_sum]
    rw [hstar]
    exact sum3_mul_sum3 A I₁ I₂ (fun a m n => if F a m n q then w a m n else 0)
      (fun b r s => star (if F b r s q then w b r s else 0))
  unfold QY
  rw [Complex.ofReal_sum]
  rw [Finset.sum_congr rfl fun q _ => hterm_q q]
  rw [sum_comm7 Qs A I₁ I₂]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
  have ha1 : 1 ≤ a := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    omega
  have hprod : ∀ q, (if F a m n q then w a m n else 0) * star (if F b r s q then w b r s else 0) =
      if F a m n q ∧ F b r s q then w a m n * star (w b r s) else 0 := by
    intro q; by_cases h1 : F a m n q <;> by_cases h2 : F b r s q <;> simp [h1, h2]
  simp_rw [hprod]
  rw [← Finset.sum_filter]
  have hw : w a m n * star (w b r s) =
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
        α m * star (α r) * β n * star (β s) := by
    simp only [w, star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hw]
  by_cases hex : ∃ q ∈ Qs, F a m n q ∧ F b r s q
  · rw [if_pos hex]
    obtain ⟨q₀, hq₀, hF⟩ := hex
    have hone : Qs.filter (fun q => F a m n q ∧ F b r s q) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, _⟩
        by_contra hne
        have e : (a : ℤ) * (q : ℤ) = (a : ℤ) * (q₀ : ℤ) := by
          have := hF.1; simp only [F] at h1 this; rw [← h1, ← this]
        have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        have : (q : ℤ) = (q₀ : ℤ) := mul_left_cancel₀ ha0 e
        exact hne (by exact_mod_cast this)
      · rintro rfl; exact ⟨hq₀, hF⟩
    rw [hone, Finset.sum_singleton]
  · rw [if_neg hex]
    apply Finset.sum_eq_zero
    intro q hq
    exact absurd ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩ hex

/-! ## Section 2: Non-coprime major-arc bound via Lem35 -/

private lemma noncop_Qmaj_pair_le {x A₀ C₃₅ C : ℝ} {N : ℤ} {ψ : ℝ → ℝ}
    {Y M₁ M₂ a' b' : ℕ} {I₁ I₂ : Finset ℕ} {α β : ℕ → ℂ}
    (hψ : IsCutoff ψ) (hN : N ≠ 0) (hY : 1 ≤ Y) (hL : 1 ≤ Real.log x) (hA₀ : 0 < A₀)
    (hC35 : 0 < C₃₅) (ha'1 : 1 ≤ a') (ha'4 : a' ≤ 4 * Y)
    (h35 : ∀ t : ℤ,
      ((∃ u l : ℤ, (b' : ℤ) * u - (a' : ℤ) * l = t * N) → ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t) ∧
      (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
          then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤
        C₃₅ * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3)) :
    (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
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
  set w : ℕ → ℕ → ℕ → ℕ → ℝ := fun m r n s => ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ with hwdef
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

/-! ## Section 3: Vanishing of `Hmin` when `m, s` or `r, n` share a factor -/

private lemma Hmin_eq_zero_of_dvd_t' {x ζ : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ} {Y : ℕ}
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

private lemma Hmin_eq_zero_of_noncop_ms_rn {x ζ : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ}
    {Y a' b' m r n s : ℕ}
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hψ : IsCutoff ψ)
    (hm0 : m ≠ 0) (hr0 : r ≠ 0) (hb1 : 1 < b')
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
  exact Hmin_eq_zero_of_dvd_t' (ζ := ζ) hN hY hψ ht'0 hp hpt' (lt_trans hNexp hpexp)
    (lt_of_le_of_lt h5Yexp hpexp)

/-! ## Section 4: Equivalence of the cofactor condition for coprime `a', b'` -/

private lemma coprime_PQ_iff {x : ℝ} {N : ℤ} {a' b' m r n s : ℕ}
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

/-! ## Section 5: Main theorem `excise_shift` -/

private lemma param_ineqs {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hP : ParamHyp θ₂ ζ ι ϱ δ C E ζβ k) :
    0 < A0par C E ζ ζβ ι ϱ k ∧
    2 ≤ B0par δ C E ζ ζβ ι ϱ k ∧
    E + 4 * C + 3 ≤ B0par δ C E ζ ζβ ι ϱ k ∧
    3 * A0par C E ζ ζβ ι ϱ k + 2 ≤ B0par δ C E ζ ζβ ι ϱ k ∧
    E + 4 * C + 3 + 3 * A0par C E ζ ζβ ι ϱ k ≤ B0par δ C E ζ ζβ ι ϱ k := by
  obtain ⟨_, _, _, _, _, hι, _, _, _, _, hC, hE, _, hF, hk, hιk⟩ := hP
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by linarith)
  have hA0 : 0 < A0par C E ζ ζβ ι ϱ k := by
    unfold A0par tpar; linarith
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  exact ⟨hA0, by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
theorem excise_shift : ExciseShiftStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hδ, hδ2, hC, hE, _, _, hk, _⟩ := hP'
  obtain ⟨hA₀, hB2, hBE, hBA, hBEA⟩ := param_ineqs hP
  set A₀ := A0par C E ζ ζβ ι ϱ k
  set B₀ := B0par δ C E ζ ζβ ι ϱ k
  have hB0pos : 0 < B₀ := by linarith
  obtain ⟨C32, hC32, x32, hx32_3, hlem32⟩ :=
    HA.lem32 θ₂ ζ δ C E ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hE hB2 hBE hk N hN
  obtain ⟨C35, hC35, x35, hx35_3, hlem35⟩ :=
    HA.lem35 θ₂ ζ δ C ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hB2 hk N hN
  obtain ⟨C36, hC36, x36, hx36_3, hlem36⟩ :=
    HA.lem36 θ₂ ζ δ C ζβ B₀ A₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hA₀ hBA hk η ψ hη hψ N hN
  obtain ⟨xL, hxL_3, hxL⟩ := HA.x_large (ζ := ζ) N hθ (by linarith) hθζ hk
  have hζpos : 0 < ζ := lt_trans hθ hθζ
  set L_extra : ℝ := max (((2 * (k : ℝ) + 5) : ℝ) ^ (1 / (ζ - θ₂)))
    (((N.natAbs : ℝ) + 1) ^ (1 / ζ))
  set xN : ℝ := ((N.natAbs : ℝ) + 2) ^ 2
  set x₀ : ℝ := max (max x32 x35) (max (max x36 xL) (max xN (Real.exp L_extra)))
  have hx₀3 : 3 ≤ x₀ :=
    le_trans hx32_3 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C32 + (7168 * C35 + C36) * (576 : ℝ) ^ k, by positivity, x₀, hx₀3, fun x hx => ?_⟩
  have hx32 : x32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx35 : x35 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx36 : x36 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxL' : xL ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxN' : xN ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hxE' : Real.exp L_extra ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hxpos, hL20, hLN, _, hLk⟩ := hxL x hxL'
  set L := Real.log x with hLdef
  have hL_extra : L_extra ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxE'
  intro lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hne
  obtain ⟨hL1, _, _, _, _, hmark, _, _, hXle, hM1_1, hM2_1⟩ :=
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
  have hN_lt_x34 : (N.natAbs : ℝ) < x ^ (3 / 4 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ x := by linarith [le_trans hx₀3 hx]
    have h1 : (N.natAbs : ℝ) + 2 ≤ x ^ (1 / 2 : ℝ) := by
      have hsq : ((N.natAbs : ℝ) + 2) ^ (2 : ℝ) ≤ x := by
        simpa [xN, Real.rpow_two] using hxN'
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
    have h1 : ((N.natAbs : ℝ) + 1) ^ (1 / ζ) ≤ L := le_trans (le_max_right _ _) hL_extra
    have h2 : (N.natAbs : ℝ) + 1 ≤ L ^ ζ := by
      have := Real.rpow_le_rpow (by positivity) h1 hζpos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hζpos.ne', Real.rpow_one] at this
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
      α m * star (α r) * β n * star (β s)
  let PQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    ∃ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
      ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)
  let Pprim : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  -- Rewrite SminPrim over full I₁
  have hSmin_eq : SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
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
  have hdiff : ((QY x N k lam η h I₁ I₂ α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h I₁ I₂ α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0)) := by
    rw [QY_expand_shift hY, hSmin_eq]
    unfold QmajY
    rw [sum6_sub A I₁ I₂, sum6_sub A I₁ I₂]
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
    then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0
  let T2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' then
      ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  let T3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
      η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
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
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
    have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
    have hha := hh a'
    have hhb := hh b'
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
      abs_of_nonneg (mul_nonneg hηa hηb), abs_mul, abs_of_nonneg hηa, abs_of_nonneg hηb]
    have hhh : ‖h a'‖ * ‖h b'‖ ≤ 1 := mul_le_one₀ hha (norm_nonneg _) hhb
    have hrest : 0 ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by positivity
    calc η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖
        = (‖h a'‖ * ‖h b'‖) * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := by ring
      _ ≤ 1 * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := mul_le_mul_of_nonneg_right hhh hrest
      _ = _ := by ring
  have hW_norm : ∀ a' b' m r n s, ‖W a' b' m r n s‖ ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
    have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
    have hηη : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 :=
      mul_le_one₀ hηa.2 hηb.1 hηb.2
    have h1 := hW_norm_η a' b' m r n s
    have hrest : 0 ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by positivity
    calc ‖W a' b' m r n s‖
        ≤ (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ))) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by linarith
      _ ≤ 1 * (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := mul_le_mul_of_nonneg_right hηη hrest
      _ = _ := one_mul _
  -- Lem36 facts for this x, lam, Y
  obtain ⟨h36_alg, h36_sum⟩ := hlem36 x hx36 lam M₁ M₂ a b c₂ d₂ α β hD Y hY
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
    by_cases hnz : α m ≠ 0 ∧ α r ≠ 0 ∧ β n ≠ 0 ∧ β s ≠ 0
    swap
    · have hW0 : W a' b' m r n s = 0 := by
        simp only [not_and_or, not_not] at hnz
        rcases hnz with h1 | h1 | h1 | h1 <;> simp [W, h1]
      simp [hW0]; exact hnonneg
    obtain ⟨hαm, hαr, hβn, hβs⟩ := hnz
    obtain ⟨⟨ha'Y, ha'4⟩, _, ha'card, _⟩ := HA.AY_facts hF hB0pos hL1 ha'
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
      have hPQ_iff := coprime_PQ_iff ha'1 hcop hmn_pos hrs_pos hmn_le
      have hab : |(b' : ℤ) - (a' : ℤ)| ≤ 4 * (Y : ℤ) := by
        rw [abs_le]; omega
      have hsplit := arc_split_shift (x := x) (A₀ := A₀) hN hY hψ.2.1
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
          have hHmin0 := Hmin_eq_zero_of_noncop_ms_rn (A₀ := A₀) hN hY hψ hm0 hr0 hb1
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
          QpairAbs N I₁ I₂ α β a' b' := by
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
    exact hlem32 x hx32 lam M₁ M₂ a b c₂ d₂ α β hD Y hY hne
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
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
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
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
        Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
      calc _ ≤ ∑ a' ∈ A, ∑ _b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'), Mp := by
            refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
            have hb'A : b' ∈ A := (Finset.mem_filter.mp hb').1
            have ha'facts := (HA.AY_facts hF hB0pos hL1 ha').1
            exact noncop_Qmaj_pair_le hψ hN hY hL1.le hA₀ hC35 (le_trans hY ha'facts.1) ha'facts.2
              (fun t => hlem35 x hx35 lam M₁ M₂ a b c₂ d₂ α β hD Y hY a' ha' b' hb'A t)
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
        QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α β Y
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
    calc QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α β Y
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
            else 0)‖ := norm_sum6_le A I₁ I₂ _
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

/- Uniform excision with geometric shift gates supplied at the current x. -/
set_option maxHeartbeats 1000000 in
theorem excise_shift_uniformN : (∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ H : ℝ, 0 ≤ H →
  ∃ B₂ : ℝ, 2 ≤ B₂ ∧ B0par δ C E ζ ζβ ι ϱ k ≤ B₂ ∧ ∀ B : ℝ, B₂ ≤ B →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ H →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)) := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ H hH
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hδ, hδ2, hC, hE, _, _, hk, _⟩ := hP'
  obtain ⟨hA₀, hB2, hBE, hBA, hBEA⟩ := param_ineqs hP
  set A₀ := A0par C E ζ ζβ ι ϱ k
  set B₀ := B0par δ C E ζ ζβ ι ϱ k
  have hB0pos : 0 < B₀ := by linarith
  obtain ⟨C32, hC32, x32, hx32_3, hlem32⟩ :=
    HA.lem32_uniform_geometric θ₂ ζ δ C E ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hE hB2 hBE hk
  obtain ⟨C35, hC35, x35, hx35_3, hlem35⟩ :=
    HA.lem35_uniform_geometric θ₂ ζ δ C ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hB2 hk
  obtain ⟨C36, hC36, x36, hx36_3, hlem36⟩ :=
    HA.lem36_uniform_geometric θ₂ ζ δ C ζβ B₀ A₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hA₀ hBA hk η ψ hη hψ
  obtain ⟨xL, hxL_3, hxL⟩ := HA.x_large (ζ := ζ) (0 : ℤ) hθ (by linarith) hθζ hk
  let B₂ := max B₀ (H + 1)
  have hbase : B₀ ≤ B₂ := le_max_left _ _
  refine ⟨B₂, hB2.trans hbase, hbase, ?_⟩
  intro B hBB
  have hBH : H < B := by
    have := (le_max_right B₀ (H + 1)).trans hBB
    linarith
  obtain ⟨xr, hxr3, hr⟩ := KcCor82Uniform.uniform_shift_ranges H (ζ / 2) B hH (by linarith) hBH
  have hζpos : 0 < ζ := lt_trans hθ hθζ
  set L_extra : ℝ := max (((2 * (k : ℝ) + 5) : ℝ) ^ (1 / (ζ - θ₂)))
    1
  set xN : ℝ := xr
  set x₀ : ℝ := max (max x32 x35) (max (max x36 xL) (max xN (Real.exp L_extra)))
  have hx₀3 : 3 ≤ x₀ :=
    le_trans hx32_3 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C32 + (7168 * C35 + C36) * (576 : ℝ) ^ k, by positivity, x₀, hx₀3, fun x hx N hN hNlog => ?_⟩
  have hx32 : x32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx35 : x35 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx36 : x36 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxL' : xL ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxN' : xN ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hxE' : Real.exp L_extra ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hxpos, hL20, _hzeroN, _, hLk⟩ := hxL x hxL'
  set L := Real.log x with hLdef
  have hL_extra : L_extra ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxE'
  intro lam M₁ M₂ a b c₂ d₂ α β hDstrong h hh Y hY hne
  have hL1pre : 1 < Real.log x := by
    have := Real.add_one_le_exp (20 : ℝ)
    linarith
  have hD : TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β :=
    ⟨⟨(mul_le_mul_of_nonneg_right (hbase.trans hBB) (Real.log_nonneg hL1pre.le)).trans hDstrong.1.1,
      hDstrong.1.2⟩, hDstrong.2⟩
  have hshift := hr x hxN' N hNlog (lam 1) hDstrong.1.1
  have hNlam := hshift.1
  obtain ⟨hL1, _, _, _, _, hmark, _, _, hXle, hM1_1, hM2_1⟩ :=
    HA.data_setup_geometric hB2 hδ hxpos hL20 hNlam hLk hD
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
  have hxgt1 : 1 < x := by linarith [le_trans hx₀3 hx]
  have hN_lt_x34 : (N.natAbs : ℝ) < x ^ (3 / 4 : ℝ) :=
    hshift.2.2.1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hxgt1 (by norm_num : (1 / 10 : ℝ) < 3 / 4))
  have hN_le_x : (N.natAbs : ℝ) ≤ x :=
    hshift.2.2.1.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hxgt1.le (by norm_num : (1 / 10 : ℝ) ≤ 1))
  have hNexp : (N.natAbs : ℝ) < Real.exp (L ^ ζ) :=
    hshift.2.1.trans_lt (Real.exp_lt_exp.mpr
      (Real.rpow_lt_rpow_of_exponent_lt hL1pre (by linarith : ζ / 2 < ζ)))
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
      α m * star (α r) * β n * star (β s)
  let PQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    ∃ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
      ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)
  let Pprim : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  -- Rewrite SminPrim over full I₁
  have hSmin_eq : SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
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
  have hdiff : ((QY x N k lam η h I₁ I₂ α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h I₁ I₂ α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0)) := by
    rw [QY_expand_shift hY, hSmin_eq]
    unfold QmajY
    rw [sum6_sub A I₁ I₂, sum6_sub A I₁ I₂]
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
    then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0
  let T2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' then
      ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  let T3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
      η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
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
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
    have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
    have hha := hh a'
    have hhb := hh b'
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
      abs_of_nonneg (mul_nonneg hηa hηb), abs_mul, abs_of_nonneg hηa, abs_of_nonneg hηb]
    have hhh : ‖h a'‖ * ‖h b'‖ ≤ 1 := mul_le_one₀ hha (norm_nonneg _) hhb
    have hrest : 0 ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by positivity
    calc η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖
        = (‖h a'‖ * ‖h b'‖) * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := by ring
      _ ≤ 1 * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := mul_le_mul_of_nonneg_right hhh hrest
      _ = _ := by ring
  have hW_norm : ∀ a' b' m r n s, ‖W a' b' m r n s‖ ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
    have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
    have hηη : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 :=
      mul_le_one₀ hηa.2 hηb.1 hηb.2
    have h1 := hW_norm_η a' b' m r n s
    have hrest : 0 ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by positivity
    calc ‖W a' b' m r n s‖
        ≤ (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ))) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by linarith
      _ ≤ 1 * (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := mul_le_mul_of_nonneg_right hηη hrest
      _ = _ := one_mul _
  -- Lem36 facts for this x, lam, Y
  obtain ⟨h36_alg, h36_sum⟩ := hlem36 x hx36 N hN lam M₁ M₂ a b c₂ d₂ α β hNlam hD Y hY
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
    by_cases hnz : α m ≠ 0 ∧ α r ≠ 0 ∧ β n ≠ 0 ∧ β s ≠ 0
    swap
    · have hW0 : W a' b' m r n s = 0 := by
        simp only [not_and_or, not_not] at hnz
        rcases hnz with h1 | h1 | h1 | h1 <;> simp [W, h1]
      simp [hW0]; exact hnonneg
    obtain ⟨hαm, hαr, hβn, hβs⟩ := hnz
    obtain ⟨⟨ha'Y, ha'4⟩, _, ha'card, _⟩ := HA.AY_facts hF hB0pos hL1 ha'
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
      have hPQ_iff := coprime_PQ_iff ha'1 hcop hmn_pos hrs_pos hmn_le
      have hab : |(b' : ℤ) - (a' : ℤ)| ≤ 4 * (Y : ℤ) := by
        rw [abs_le]; omega
      have hsplit := arc_split_shift (x := x) (A₀ := A₀) hN hY hψ.2.1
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
          have hHmin0 := Hmin_eq_zero_of_noncop_ms_rn (A₀ := A₀) hN hY hψ hm0 hr0 hb1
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
          QpairAbs N I₁ I₂ α β a' b' := by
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
    exact hlem32 x hx32 N hN lam M₁ M₂ a b c₂ d₂ α β hNlam hD Y hY hne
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
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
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
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
        Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
      calc _ ≤ ∑ a' ∈ A, ∑ _b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'), Mp := by
            refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
            have hb'A : b' ∈ A := (Finset.mem_filter.mp hb').1
            have ha'facts := (HA.AY_facts hF hB0pos hL1 ha').1
            exact noncop_Qmaj_pair_le hψ hN hY hL1.le hA₀ hC35 (le_trans hY ha'facts.1) ha'facts.2
              (fun t => hlem35 x hx35 N hN lam M₁ M₂ a b c₂ d₂ α β hNlam hD Y hY a' ha' b' hb'A t)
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
        QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α β Y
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
    calc QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α β Y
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
            else 0)‖ := norm_sum6_le A I₁ I₂ _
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

end C2Red
end KcShiftTII

end
end SourcePart001

