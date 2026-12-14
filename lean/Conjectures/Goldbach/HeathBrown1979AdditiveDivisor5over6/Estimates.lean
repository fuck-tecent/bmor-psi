import Mathlib
import Conjectures.Goldbach.HeathBrown1979AdditiveDivisor5over6.Discrepancy
import Conjectures.Goldbach.HeathBrown1979AdditiveDivisor5over6.Completion
import Conjectures.Goldbach.HeathBrown1979AdditiveDivisor5over6.Counting
import Conjectures.Goldbach.HeathBrown1979AdditiveDivisor5over6.MainTerm
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

open Finset

namespace HBAdditiveDivisor

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  have he : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
  rw [phase, he]
  simp [Complex.norm_exp]

private theorem phase_dist (x y : ℝ) : ‖phase x - phase y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : phase x - phase y = (phase (x - y) - 1) * phase y := by
    rw [sub_mul, one_mul, ← phase_add]
    ring_nf
  have he : phase (x - y) = Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold phase
    push_cast
    congr 1
    ring
  rw [h, norm_mul, phase_norm, mul_one, he]
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y)))

private theorem phase_nat_mul_val_div {q : ℕ} [NeZero q] (h : ℤ) (u : ZMod q) :
    phase ((h : ℝ) * (u.val : ℝ) / (q : ℝ)) = ZMod.stdAddChar ((h : ZMod q) * u) := by
  have hc : ((h : ZMod q) * u) = ((h * (u.val : ℤ) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hc, ZMod.stdAddChar_coe, phase]
  push_cast
  congr 1
  ring

private theorem sum_inv_sqrt_le (N : ℕ) :
    (∑ q ∈ Icc 1 N, 1 / Real.sqrt (q : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
      ext i; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
    have hp : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hm : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hh : 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
      apply (div_le_iff₀ hp).2
      nlinarith only [Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity),
        Real.sq_sqrt (Nat.cast_nonneg n),
        mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm)]
    push_cast
    linarith

/-- Group each modulus by its gcd with the reciprocal frequency. -/
private theorem sum_gcd_ratio_le (r N : ℕ) (hr : r ≠ 0) :
    (∑ q ∈ Icc 1 N, Real.sqrt (q.gcd r : ℝ) / Real.sqrt (q : ℝ)) ≤
      2 * (r.divisors.card : ℝ) * Real.sqrt (N : ℝ) := by
  classical
  let mapToDivisor (q : ℕ) := (q.gcd r, q / q.gcd r)
  have hd (q : ℕ) (hq : q ∈ Icc 1 N) : (q / q.gcd r) * q.gcd r = q :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hmap : ∀ q ∈ Icc 1 N, mapToDivisor q ∈ r.divisors ×ˢ Icc 1 N := by
    intro q hq
    have hqpos : 0 < q := (mem_Icc.1 hq).1
    refine mem_product.2 ⟨Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hr⟩, mem_Icc.2 ⟨?_, ?_⟩⟩
    · exact Nat.div_pos (Nat.gcd_le_left _ hqpos) (Nat.gcd_pos_of_pos_left _ hqpos)
    · exact (Nat.div_le_self _ _).trans (mem_Icc.1 hq).2
  have hinj : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, mapToDivisor a = mapToDivisor b → a = b := by
    intro a ha b hb he
    simpa [mapToDivisor, hd a ha, hd b hb] using congrArg (fun p : ℕ × ℕ => p.2 * p.1) he
  have hweight : ∀ q ∈ Icc 1 N,
      Real.sqrt (q.gcd r : ℝ) / Real.sqrt (q : ℝ) =
      1 / Real.sqrt ((mapToDivisor q).2 : ℝ) := by
    intro q hq
    have hqpos : 0 < q := (mem_Icc.1 hq).1
    have hg : 0 < Real.sqrt (q.gcd r : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.gcd_pos_of_pos_left r hqpos)
    have hb : 0 < Real.sqrt ((mapToDivisor q).2 : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast (mem_Icc.1 (mem_product.1 (hmap q hq)).2).1)
    have he : (q : ℝ) = ((mapToDivisor q).2 : ℝ) * (q.gcd r : ℝ) := by
      exact_mod_cast (hd q hq).symm
    rw [he, Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  calc
    _ ≤ ∑ p ∈ r.divisors ×ˢ Icc 1 N, 1 / Real.sqrt (p.2 : ℝ) := by
      exact Finset.sum_le_sum_of_injOn mapToDivisor hinj
        (fun p hp => by obtain ⟨q, hq, rfl⟩ := mem_image.1 hp; exact hmap q hq)
        (fun q hq => (hweight q hq).le) (fun _ _ _ => by positivity)
    _ = (r.divisors.card : ℝ) * (∑ q ∈ Icc 1 N, 1 / Real.sqrt (q : ℝ)) := by
      rw [Finset.sum_product]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) (Nat.cast_nonneg _)

private theorem bounded_block_sum (F : ℕ → ℂ) (W : ℕ → ℝ) (a l : ℕ)
    (hl : 0 < l) (hw : ∀ n, 0 ≤ W n)
    (hblock : ∀ A L, a ≤ A → L ≤ l →
      ‖∑ j ∈ Ico A (A + L), F j‖ ≤ ∑ j ∈ Ico A (A + l), W j) :
    ∀ A L, a ≤ A →
      ‖∑ j ∈ Ico A (A + L), F j‖ ≤ ∑ j ∈ Ico A (A + L + l), W j := by
  intro A L
  induction L using Nat.strong_induction_on generalizing A with
  | ind L ih =>
    intro hA
    by_cases hL : L ≤ l
    · exact (hblock A L hA hL).trans (sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_Ico.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)
        (fun j _ _ => hw j))
    · have lhs := sum_Ico_consecutive F (show A ≤ A + l by omega)
        (show A + l ≤ A + L by omega)
      have rhs := sum_Ico_consecutive W (show A ≤ A + l by omega)
        (show A + l ≤ A + L + l by omega)
      rw [← lhs, ← rhs]
      have hb := ih (L - l) (by omega) (A + l) (by omega)
      rw [show A + l + (L - l) = A + L by omega] at hb
      exact (norm_add_le _ _).trans (add_le_add (hblock A l hA le_rfl) hb)

private theorem sum_inv_le (N : ℕ) :
    (∑ j ∈ Icc 1 N, 1 / (j : ℝ)) ≤ 1 + Real.log N := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    using harmonic_le_one_add_log N

private theorem reciprocal_step {β : ℝ} (hβ : 0 ≤ β) {q A u : ℕ}
    (hq : 0 < q) (hA : 0 < A) (hu : A ≤ u) :
    ‖phase (β / (q : ℝ) / (u + 1 : ℕ)) - phase (β / (q : ℝ) / (u : ℝ))‖ ≤
      (1 + 2 * Real.pi * β / (A : ℝ) ^ 2) / (q : ℝ) := by
  have qpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have apos : 0 < (A : ℝ) := by exact_mod_cast hA
  have hAu : (A : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have upos := apos.trans_le hAu
  push_cast
  apply (phase_dist _ _).trans
  have hd : β / (q : ℝ) / ((u : ℝ) + 1) - β / (q : ℝ) / (u : ℝ) =
      -(β / ((q : ℝ) * (u : ℝ) * ((u : ℝ) + 1))) := by
    field_simp
    ring
  rw [hd, abs_neg, abs_of_nonneg (by positivity)]
  have hdenom : (A : ℝ) ^ 2 ≤ (u : ℝ) * ((u : ℝ) + 1) := by
    nlinarith only [sq_nonneg ((u : ℝ) - (A : ℝ)), hAu, upos,
      mul_nonneg (sub_nonneg.mpr hAu) (show 0 ≤ (u : ℝ) + (A : ℝ) by positivity)]
  have hh := div_le_div_of_nonneg_left hβ
    (show 0 < (q : ℝ) * (A : ℝ) ^ 2 by positivity)
    (mul_le_mul_of_nonneg_left hdenom qpos.le)
  calc
    _ = 2 * Real.pi * (β / ((q : ℝ) * ((u : ℝ) * ((u : ℝ) + 1)))) := by ring
    _ ≤ 2 * Real.pi * (β / ((q : ℝ) * (A : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (2 * Real.pi * β / (A : ℝ) ^ 2) / (q : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) qpos.le

private theorem sqrt_block_le {β : ℝ} (hβ : 0 ≤ β) {A : ℕ} (hA : 0 < A) :
    Real.sqrt (1 + 2 * Real.pi * β / (A : ℝ) ^ 2) ≤
      1 + 3 * Real.sqrt β / (A : ℝ) := by
  have ha : 0 < (A : ℝ) := by exact_mod_cast hA
  have hpos : 0 ≤ 1 + 3 * Real.sqrt β / (A : ℝ) := by positivity
  apply (Real.sqrt_le_iff).2
  refine ⟨hpos, ?_⟩
  have hs : (Real.sqrt β / (A : ℝ)) ^ 2 = β / (A : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hβ]
  have hh : 0 ≤ Real.sqrt β / (A : ℝ) := by positivity
  have hm : 2 * Real.pi * (β / (A : ℝ) ^ 2) ≤ 9 * (β / (A : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
  rw [show 2 * Real.pi * β / (A : ℝ) ^ 2 = 2 * Real.pi * (β / (A : ℝ) ^ 2) by ring]
  rw [show 3 * Real.sqrt β / (A : ℝ) = 3 * (Real.sqrt β / (A : ℝ)) by ring]
  calc
    _ ≤ 1 + 9 * (β / (A : ℝ) ^ 2) := add_le_add_right hm 1
    _ = 1 + 9 * (Real.sqrt β / (A : ℝ)) ^ 2 := by rw [hs]
    _ ≤ _ := by nlinarith only [hh]

/-- On blocks of length half the modulus, the square root of the weight bound
is controlled by a constant plus a reciprocal of the block start. -/
private theorem bound_lipschitz_blocks (F : ℕ → ℂ) (N q : ℕ) (hq : 2 ≤ q)
    (hqN : q ≤ N) (β : ℝ) (hβ : 0 ≤ β) (B : ℝ) (hB : 0 ≤ B)
    (hsmall : ∀ A L : ℕ, q + 1 ≤ A → 2 * L ≤ q →
      ‖∑ u ∈ Ico A (A + L), F u‖ ≤ B * Real.sqrt (1 + 2 * Real.pi * β / (A : ℝ) ^ 2)) :
    ‖∑ u ∈ Ico (q + 1) (N + 1), F u‖ ≤
      (3 * B / (q : ℝ)) *
        (2 * (N : ℝ) + 6 * Real.sqrt β * (1 + Real.log (2 * (N : ℝ)))) := by
  let l := q / 2
  let W (u : ℕ) := B / (l : ℝ) * (1 + 6 * Real.sqrt β / (u : ℝ))
  have hl : 0 < l := by dsimp [l]; omega
  have lp : 0 < (l : ℝ) := by exact_mod_cast hl
  have hq3 : (q : ℝ) ≤ 3 * (l : ℝ) := by
    exact_mod_cast (show q ≤ 3 * l by dsimp [l]; omega)
  have hW (u : ℕ) : 0 ≤ W u := by dsimp [W]; positivity
  have hb (A L : ℕ) (hA : q + 1 ≤ A) (hL : L ≤ l) :
      ‖∑ u ∈ Ico A (A + L), F u‖ ≤ ∑ u ∈ Ico A (A + l), W u := by
    have h2L : 2 * L ≤ q := by dsimp [l] at hL; omega
    have ha : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    calc
      _ ≤ B * Real.sqrt (1 + 2 * Real.pi * β / (A : ℝ) ^ 2) := hsmall A L hA h2L
      _ ≤ B * (1 + 3 * Real.sqrt β / (A : ℝ)) :=
        mul_le_mul_of_nonneg_left (sqrt_block_le hβ (by omega)) hB
      _ = ∑ _ ∈ Ico A (A + l), B / (l : ℝ) * (1 + 3 * Real.sqrt β / (A : ℝ)) := by
        simp [Nat.card_Ico, nsmul_eq_mul]
        field_simp
      _ ≤ _ := by
        refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have huA : (u : ℝ) ≤ 2 * (A : ℝ) := by
          exact_mod_cast (show u ≤ 2 * A by
            have hh := (mem_Ico.1 hu).2
            dsimp [l] at hh
            omega)
        have hu0 : 0 < (u : ℝ) := by
          exact_mod_cast (show 0 < u from (Nat.zero_lt_of_lt hA).trans_le (mem_Ico.1 hu).1)
        have hinv := div_le_div_of_nonneg_left (show 0 ≤ 6 * Real.sqrt β by positivity)
          hu0 huA
        calc
          _ = 1 + 6 * Real.sqrt β / (2 * (A : ℝ)) := by ring
          _ ≤ _ := add_le_add_right hinv _
  have hs := bounded_block_sum F W (q + 1) l hl hW hb (q + 1) (N - q) le_rfl
  rw [show q + 1 + (N - q) = N + 1 by omega] at hs
  apply hs.trans
  have hsmallSet : Ico (q + 1) (N + 1 + l) ⊆ Icc 1 (2 * N) := by
    intro j hj
    have h := mem_Ico.1 hj
    dsimp [l] at h
    exact mem_Icc.2 ⟨by omega, by omega⟩
  apply (sum_le_sum_of_subset_of_nonneg hsmallSet (fun u _ _ => hW u)).trans
  have hsum : (∑ u ∈ Icc 1 (2 * N), W u) =
      B / (l : ℝ) * (2 * (N : ℝ) + 6 * Real.sqrt β *
        ∑ u ∈ Icc 1 (2 * N), 1 / (u : ℝ)) := by
    simp only [W, ← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    congr 1
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hsum]
  apply mul_le_mul
  · rw [div_le_div_iff₀ lp (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hq3 hB]
  · have he := sum_inv_le (2 * N)
    push_cast at he
    gcongr
  · positivity
  · positivity

open HeathBrown1979 Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

private noncomputable def curveWeight (q : ℕ) [NeZero q] (d m : ℤ) (β : ℝ) (u : ℕ) : ℂ :=
  phase (β / (q : ℝ) / (u : ℝ)) *
    (ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)) * reciprocalPhase q d (u : ZMod q))

private theorem norm_curveWeight_le (q : ℕ) [NeZero q] (d m : ℤ) (β : ℝ) (u : ℕ) :
    ‖curveWeight q d m β u‖ ≤ 1 := by
  simp only [curveWeight, norm_mul, phase_norm, one_mul, ZMod.stdAddChar_apply,
    Circle.norm_coe]
  rw [reciprocalPhase]
  split_ifs <;> simp [ZMod.stdAddChar_apply]

private theorem curve_sum (q N : ℕ) [NeZero q] (hq : 1 ≤ q) (hqN : q ≤ N)
    (d m : ℤ) (β Y : ℝ) (hβ : 0 ≤ β) (hY : (N : ℝ) ≤ Y)
    (hβY : Real.sqrt β ≤ Y) :
    ‖∑ u ∈ Ico (q + 1) (N + 1), curveWeight q d m β u‖ ≤
      288 * (1 + Real.log (2 * (N : ℝ))) ^ 2 * (q.divisors.card : ℝ) *
        (Real.sqrt (q.gcd d.natAbs : ℝ) / Real.sqrt (q : ℝ)) * Y := by
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast hq.trans hqN
  have hlog : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  by_cases hq1 : q = 1
  · subst q
    have hh : ‖∑ u ∈ Ico (1 + 1) (N + 1), curveWeight 1 d m β u‖ ≤ (N : ℝ) := by
      calc
        _ ≤ ∑ u ∈ Ico (1 + 1) (N + 1), ‖curveWeight 1 d m β u‖ := norm_sum_le _ _
        _ ≤ ∑ _u ∈ Ico (1 + 1) (N + 1), (1 : ℝ) :=
          sum_le_sum fun u _ => norm_curveWeight_le _ _ _ _ u
        _ ≤ _ := by simp [Nat.card_Ico]
    apply hh.trans (hY.trans ?_)
    simp only [Nat.divisors_one, card_singleton, Nat.cast_one, Nat.gcd_one_left, Real.sqrt_one,
      div_one, mul_one]
    have hy : 0 ≤ Y := by linarith
    nlinarith only [sq_nonneg (Real.log (2 * (N : ℝ))),
      mul_nonneg hlog hy, mul_nonneg (sq_nonneg (Real.log (2 * (N : ℝ)))) hy, hy]
  have hq2 : 2 ≤ q := by omega
  let B := 4 * (3 + 2 * Real.log (q : ℝ)) * weilEnvelope q d
  have qpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlogq := Real.log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast hq)
  have hB : 0 ≤ B := by unfold B weilEnvelope; positivity
  have hsmall (A L : ℕ) (hA : q + 1 ≤ A) (hL : 2 * L ≤ q) :
      ‖∑ u ∈ Ico A (A + L), curveWeight q d m β u‖ ≤
        B * Real.sqrt (1 + 2 * Real.pi * β / (A : ℝ) ^ 2) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have hb := norm_weighted_modulated_reciprocal_le q d (m : ZMod q) A L hL
      (fun u => phase (β / (q : ℝ) / (u : ℝ))) (1 + 2 * Real.pi * β / (A : ℝ) ^ 2)
      (by
        have h : 0 ≤ 2 * Real.pi * β / (A : ℝ) ^ 2 := by positivity
        linarith)
      (fun j _ => (phase_norm _).le)
      (fun j _ => by
        simpa only [Nat.add_assoc] using
          reciprocal_step hβ (by omega : 0 < q) (by omega : 0 < A) (Nat.le_add_right A j))
    convert hb using 1
    · simp [curveWeight]
    · dsimp [B]
      ring
  apply (bound_lipschitz_blocks _ N q hq2 hqN β hβ B hB hsmall).trans
  have hlog_le : Real.log (q : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log qpos (by
      have h : (q : ℝ) ≤ N := by exact_mod_cast hqN
      linarith)
  have hmod :
      3 * B / (q : ℝ) ≤
        36 * (1 + Real.log (2 * (N : ℝ))) * (q.divisors.card : ℝ) *
          (Real.sqrt (q.gcd d.natAbs : ℝ) / Real.sqrt (q : ℝ)) := by
    have hs : Real.sqrt ((q.gcd d.natAbs : ℝ) * (q : ℝ)) / (q : ℝ) =
        Real.sqrt (q.gcd d.natAbs : ℝ) / Real.sqrt (q : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      field_simp
      nlinarith only [Real.sq_sqrt qpos.le]
    unfold B weilEnvelope
    rw [show 3 * (4 * (3 + 2 * Real.log (q : ℝ)) *
        ((q.divisors.card : ℝ) * Real.sqrt ((q.gcd d.natAbs : ℝ) * (q : ℝ)))) / (q : ℝ) =
        (12 * (3 + 2 * Real.log (q : ℝ)) * (q.divisors.card : ℝ)) *
          (Real.sqrt ((q.gcd d.natAbs : ℝ) * (q : ℝ)) / (q : ℝ)) by ring, hs]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hlen : 2 * (N : ℝ) + 6 * Real.sqrt β * (1 + Real.log (2 * (N : ℝ))) ≤
      8 * Y * (1 + Real.log (2 * (N : ℝ))) := by
    have h₁ := mul_le_mul_of_nonneg_right hβY (show 0 ≤ 1 + Real.log (2 * (N : ℝ)) by linarith)
    have h₂ := mul_nonneg (show 0 ≤ Y by linarith) hlog
    linarith
  calc
    _ ≤ (36 * (1 + Real.log (2 * (N : ℝ))) * (q.divisors.card : ℝ) *
        (Real.sqrt (q.gcd d.natAbs : ℝ) / Real.sqrt (q : ℝ))) *
        (8 * Y * (1 + Real.log (2 * (N : ℝ)))) :=
      mul_le_mul hmod hlen (by positivity) (by positivity)
    _ = _ := by ring

private theorem phase_int_nat_div {q : ℕ} [NeZero q] (m : ℤ) (u : ℕ) :
    phase ((m : ℝ) * (u : ℝ) / (q : ℝ)) =
      ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)) := by
  have hm : ((m : ZMod q) * (u : ZMod q)) = ((m * (u : ℤ) : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [hm, ZMod.stdAddChar_coe, phase]
  push_cast
  congr 1
  ring

private noncomputable def pairPhase (d m b : ℤ) (β : ℝ) (p : ℕ × ℕ) : ℂ :=
  phase (β / (p.1 : ℝ) / (p.2 : ℝ) +
    ((m : ℝ) * (p.2 : ℝ) + (b : ℝ) *
      (((d : ZMod p.1) * (p.2 : ZMod p.1)⁻¹).val : ℝ)) / (p.1 : ℝ))

private theorem pairPhase_eq_curveWeight (q u : ℕ) [NeZero q] (d m b : ℤ) (β : ℝ)
    (hqu : q.Coprime u) :
    pairPhase d m b β (q, u) = curveWeight q (b * d) m β u := by
  dsimp only [pairPhase, curveWeight, Prod.fst, Prod.snd]
  rw [phase_add, add_div, phase_add, phase_int_nat_div, phase_nat_mul_val_div,
    reciprocalPhase, ite_eq_left ((ZMod.isUnit_iff_coprime u q).2 hqu.symm)]
  push_cast
  rw [mul_assoc]

private theorem sum_pairs_phase (R : ℕ) (d m b : ℤ) (β Y : ℝ)
    (hβ : 0 ≤ β) (hY : (R : ℝ) ≤ Y) (hβY : Real.sqrt β ≤ Y)
    (hd : (b * d).natAbs ≠ 0) (T δ Z : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hZ : (R : ℝ) ≤ Z) (hZ0 : 0 ≤ Z)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ T * (n : ℝ) ^ δ) :
    ‖∑ p ∈ (Icc 1 R ×ˢ Icc 1 R).filter
        (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.1.Coprime p.2), pairPhase d m b β p‖ ≤
      576 * (1 + Real.log (2 * (R : ℝ))) ^ 2 * T * Z ^ δ *
        Real.sqrt (R : ℝ) * ((b * d).natAbs.divisors.card : ℝ) * Y := by
  classical
  rw [sum_filter, sum_product]
  have hY0 : 0 ≤ Y := (Nat.cast_nonneg R).trans hY
  have hcomp (q : ℕ) (hq : q ∈ Icc 1 R) :
      ‖∑ u ∈ Icc 1 R, if q < u ∧ q.Coprime u then pairPhase d m b β (q, u) else 0‖ ≤
        288 * (1 + Real.log (2 * (R : ℝ))) ^ 2 * (q.divisors.card : ℝ) *
          (Real.sqrt (q.gcd (b * d).natAbs : ℝ) / Real.sqrt (q : ℝ)) * Y := by
    have hq1 := (mem_Icc.1 hq).1
    let : NeZero q := ⟨by omega⟩
    have he : (∑ u ∈ Icc 1 R, if q < u ∧ q.Coprime u then pairPhase d m b β (q, u) else 0) =
        ∑ u ∈ Ico (q + 1) (R + 1), curveWeight q (b * d) m β u := by
      rw [← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not
        (s := Ico (q + 1) (R + 1)) (p := fun u => q.Coprime u)]
      have hset : (Icc 1 R).filter (fun u => q < u ∧ q.Coprime u) =
          (Ico (q + 1) (R + 1)).filter (fun u => q.Coprime u) := by
        ext u
        simp only [mem_filter, mem_Icc, mem_Ico]
        omega
      rw [hset]
      have hzero :
          (∑ u ∈ (Ico (q + 1) (R + 1)).filter (fun u => ¬q.Coprime u),
            curveWeight q (b * d) m β u) = 0 := by
        refine sum_eq_zero fun u hu => ?_
        have hnu : ¬IsUnit (u : ZMod q) := by
          simpa [ZMod.isUnit_iff_coprime, Nat.coprime_comm] using (mem_filter.1 hu).2
        simp [curveWeight, reciprocalPhase, hnu]
      rw [hzero, add_zero]
      exact sum_congr rfl fun u hu => pairPhase_eq_curveWeight q u d m b β (mem_filter.1 hu).2
    rw [he]
    exact curve_sum q R hq1 (mem_Icc.1 hq).2 (b * d) m β Y hβ hY hβY
  let L := 288 * (1 + Real.log (2 * (R : ℝ))) ^ 2 * T * Z ^ δ * Y
  have hL : 0 ≤ L := by dsimp [L]; positivity
  calc
    _ ≤ ∑ q ∈ Icc 1 R, ‖∑ u ∈ Icc 1 R,
        if q < u ∧ q.Coprime u then pairPhase d m b β (q, u) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 R, L * (Real.sqrt (q.gcd (b * d).natAbs : ℝ) / Real.sqrt (q : ℝ)) := by
      refine sum_le_sum fun q hq => (hcomp q hq).trans ?_
      have hqZ : (q : ℝ) ≤ Z :=
        (show (q : ℝ) ≤ R by exact_mod_cast (mem_Icc.1 hq).2).trans hZ
      have hdq := (hτ q (mem_Icc.1 hq).1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hqZ hδ.le) hT)
      dsimp [L]
      calc
        _ ≤ 288 * (1 + Real.log (2 * (R : ℝ))) ^ 2 * (T * Z ^ δ) *
            (Real.sqrt (q.gcd (b * d).natAbs : ℝ) / Real.sqrt (q : ℝ)) * Y := by
          gcongr
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_gcd_ratio_le _ R hd) hL).trans_eq ?_
      dsimp [L]
      ring

private theorem log_bound {X : ℝ} (hX : 1 ≤ X) (δ : ℝ) (hδ : 0 < δ) :
    1 + Real.log (2 * X) ≤ (1 + Real.log 2 + 1 / δ) * X ^ δ := by
  have hx : 0 < X := by linarith
  have hpow : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ.le
  have hb := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at hb
  have hc : Real.log X ≤ X ^ δ / δ := (le_div_iff₀ hδ).2 (by nlinarith)
  have hd : 0 ≤ 1 + Real.log 2 := by positivity
  rw [Real.log_mul (by norm_num) hx.ne']
  calc
    _ ≤ (1 + Real.log 2) * X ^ δ + X ^ δ / δ := by
      have h := mul_le_mul_of_nonneg_left hpow hd
      linarith
    _ = _ := by ring

private theorem pair_frequency_bound (d : ℤ) (hd : d ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M R h : ℕ) (m : ℤ) (β : ℝ), 2 ≤ M → R ≤ M.sqrt →
      1 ≤ h → 0 ≤ β → β ≤ (h : ℝ) * (M : ℝ) →
      ‖∑ p ∈ pairs R, pairPhase d m (-(h : ℤ)) β p‖ ≤
        K * (M : ℝ) ^ (3 / 4 + 3 * δ) * (h : ℝ) ^ (1 / 2 + δ) := by
  classical
  obtain ⟨T, hT, hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow δ hδ
  let L := 1 + Real.log 2 + 1 / δ
  let K := 576 * L ^ 2 * T ^ 2 * (d.natAbs : ℝ) ^ δ
  have hL : 0 ≤ L := by unfold L; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K, hK, fun M R h m β hM hR hh hβ hβM => ?_⟩
  by_cases hR0 : R = 0
  · subst R
    simp [pairs]
    positivity
  have hM1 : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hMpos : 0 < (M : ℝ) := by linarith
  have hh1 : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hhpos : 0 < (h : ℝ) := by linarith
  have hRp : 0 < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
  have hR1 : 1 ≤ (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
  have hRM : (R : ℝ) ≤ Real.sqrt (M : ℝ) := by
    refine (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2 ?_
    exact_mod_cast (Nat.pow_le_pow_left hR 2).trans (Nat.sqrt_le' M)
  have hRM' : (R : ℝ) ≤ M := by
    apply hRM.trans
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩
  have hlog : 0 ≤ 1 + Real.log (2 * (R : ℝ)) := by
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hLog : (1 + Real.log (2 * (R : ℝ))) ^ 2 ≤ (L * (M : ℝ) ^ δ) ^ 2 := by
    have he := (Real.log_le_log (show 0 < 2 * (R : ℝ) by positivity)
      (mul_le_mul_of_nonneg_left hRM' zero_le_two))
    exact pow_le_pow_left₀ hlog ((add_le_add_right he 1).trans (log_bound hM1 δ hδ)) 2
  have hsqrt : Real.sqrt (R : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    apply (Real.sqrt_le_sqrt hRM).trans_eq
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg M)]
    norm_num
  have hMul : (M : ℝ) ≤ (h : ℝ) * (M : ℝ) := le_mul_of_one_le_left hMpos.le hh1
  have hY := hRM.trans (Real.sqrt_le_sqrt hMul)
  have habs : ((-(h : ℤ)) * d).natAbs = h * d.natAbs := by simp [Int.natAbs_mul]
  have hbd : ((-(h : ℤ)) * d).natAbs ≠ 0 := by
    rw [habs]
    exact mul_ne_zero (by omega) (fun e => hd (Int.natAbs_eq_zero.mp e))
  have hdiv := hτ ((-(h : ℤ)) * d).natAbs (Nat.pos_of_ne_zero hbd)
  rw [habs, Nat.cast_mul, Real.mul_rpow hhpos.le (Nat.cast_nonneg _)] at hdiv
  have hb := sum_pairs_phase R d m (-(h : ℤ)) β (Real.sqrt ((h : ℝ) * (M : ℝ)))
    hβ hY (Real.sqrt_le_sqrt hβM) hbd T δ M (by linarith) hδ hRM' hMpos.le hτ
  unfold pairs
  apply hb.trans
  calc
    _ ≤ 576 * (L * (M : ℝ) ^ δ) ^ 2 * T * (M : ℝ) ^ δ * (M : ℝ) ^ (1 / 4 : ℝ) *
        (T * ((h : ℝ) ^ δ * (d.natAbs : ℝ) ^ δ)) * Real.sqrt ((h : ℝ) * (M : ℝ)) := by
      gcongr
      simpa only [habs] using hdiv
    _ = K * ((M : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) *
        ((M : ℝ) ^ δ * (M : ℝ) ^ δ * (M : ℝ) ^ δ)) *
        (Real.sqrt (h : ℝ) * (h : ℝ) ^ δ) := by
      rw [Real.sqrt_mul hhpos.le]
      dsimp [K]
      ring
    _ = _ := by
      simp only [Real.sqrt_eq_rpow, ← Real.rpow_add hMpos, ← Real.rpow_add hhpos]
      congr 2
      ring_nf

private noncomputable def hbEndpoint (M g : ℕ) (d : ℤ) (upper : Bool) (p : ℕ × ℕ) : ℝ :=
  ((if upper then (M : ℝ) / ((g : ℝ) * (p.2 : ℝ)) else (g : ℝ) * (p.2 : ℝ)) -
    (((d : ZMod p.1) * (p.2 : ZMod p.1)⁻¹).val : ℝ)) / (p.1 : ℝ)

private theorem endpoint_exponential_bound (g : ℕ) (hg : 0 < g) (d : ℤ) (hd : d ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M h : ℕ), 2 ≤ M → 1 ≤ h → ∀ upper : Bool,
      ‖∑ p ∈ pairs (M.sqrt / g), phase ((h : ℝ) * hbEndpoint M g d upper p)‖ ≤
        K * (M : ℝ) ^ (3 / 4 + 3 * (ε / 8)) * (h : ℝ) ^ (1 / 2 + ε / 8) := by
  obtain ⟨K, hK, hB⟩ := pair_frequency_bound d hd (ε / 8) (by positivity)
  refine ⟨K, hK, fun M h hM hh upper => ?_⟩
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hR := Nat.div_le_self M.sqrt g
  let β : ℝ := if upper then (h : ℝ) * (M : ℝ) / (g : ℝ) else 0
  let m : ℤ := if upper then 0 else (h : ℤ) * (g : ℤ)
  have hp : 0 ≤ (h : ℝ) * (M : ℝ) := by positivity
  have hβ : 0 ≤ β := by dsimp [β]; split <;> positivity
  have hβM : β ≤ (h : ℝ) * (M : ℝ) := by
    dsimp [β]
    split
    · exact div_le_self hp hg1
    · exact hp
  have he : (∑ p ∈ pairs (M.sqrt / g), phase ((h : ℝ) * hbEndpoint M g d upper p)) =
      ∑ p ∈ pairs (M.sqrt / g), pairPhase d m (-(h : ℤ)) β p := by
    refine sum_congr rfl fun p _ => ?_
    unfold hbEndpoint pairPhase m β
    cases upper <;> simp <;> congr 1 <;> ring
  rw [he]
  exact hB M (M.sqrt / g) h m β hM hR hh hβ hβM

private lemma hb_pairs_card_le (M g : ℕ) : (pairs (M.sqrt/g)).card ≤ M := by
  have h : (pairs (M.sqrt/g)).card ≤
      (Icc 1 (M.sqrt/g) ×ˢ Icc 1 (M.sqrt/g)).card :=
    card_le_card (filter_subset _ _)
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [← pow_two] at h
  exact h.trans ((Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans (Nat.sqrt_le' M))

private lemma hb_endpoints_diff (M g : ℕ) (d : ℤ) (p : ℕ × ℕ)
    (hg : 0 < g) (hp : p ∈ pairs (M.sqrt/g)) :
    hbEndpoint M g d true p - hbEndpoint M g d false p =
      ((M : ℝ) - ((g : ℝ) * p.2) ^ 2) / ((g : ℝ) * p.2 * p.1) := by
  have hmem := mem_product.mp (mem_filter.mp hp).1
  have hq : (p.1 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ((mem_Icc.mp hmem.1).1 : 0 < p.1))
  have hu : (p.2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ((mem_Icc.mp hmem.2).1 : 0 < p.2))
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  simp only [hbEndpoint, Bool.false_eq_true, ite_true, ite_false]
  field_simp [hq, hu, hg']
  ring

private lemma hb_floor_error (M g : ℕ) (d : ℤ) (hg : 0 < g) :
    alignedCount M g d - hbDensity g M =
      (∑ p ∈ pairs (M.sqrt/g), (Int.fract (hbEndpoint M g d false p) - 1 / 2)) -
      (∑ p ∈ pairs (M.sqrt/g), (Int.fract (hbEndpoint M g d true p) - 1 / 2)) := by
  unfold alignedCount hbDensity
  change
    (∑ p ∈ pairs (M.sqrt/g), (countFloors M g p.1 p.2 d : ℝ)) -
      (∑ p ∈ pairs (M.sqrt/g),
        ((M : ℝ) - ((g : ℝ) * p.2) ^ 2) / ((g : ℝ) * p.2 * p.1)) = _
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← hb_endpoints_diff M g d p hg hp]
  have hFloors : countFloors M g p.1 p.2 d =
      ⌊hbEndpoint M g d true p⌋ - ⌊hbEndpoint M g d false p⌋ := rfl
  rw [hFloors, Int.cast_sub]
  simp only [Int.fract]
  ring

theorem aligned_count_estimate (g : ℕ) (hg : 0 < g) (d : ℤ) (hd : d ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      |alignedCount M g d - hbDensity g M| ≤ C * (M : ℝ) ^ ((5 : ℝ) / 6 + ε) := by
  obtain ⟨K, hK, hExp⟩ := endpoint_exponential_bound g hg d hd ε hε
  obtain ⟨C, hC, hFrac⟩ := fractional_error_bound ε K hε hK
  refine ⟨2 * C, by positivity, fun M hM => ?_⟩
  have hb (upper : Bool) :
      |∑ p ∈ pairs (M.sqrt/g), (Int.fract (hbEndpoint M g d upper p) - 1 / 2)| ≤
        C * (M : ℝ) ^ ((5 : ℝ) / 6 + ε) :=
    hFrac M hM _ (hbEndpoint M g d upper) (hb_pairs_card_le M g)
      (fun h hh => hExp M h hM hh upper)
  rw [hb_floor_error M g d hg]
  calc
    _ ≤ (|∑ p ∈ pairs (M.sqrt/g), (Int.fract (hbEndpoint M g d false p) - 1 / 2)|) +
        |∑ p ∈ pairs (M.sqrt/g), (Int.fract (hbEndpoint M g d true p) - 1 / 2)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (∑ p ∈ pairs (M.sqrt/g), (Int.fract (hbEndpoint M g d false p) - 1 / 2))
          (-(∑ p ∈ pairs (M.sqrt/g), (Int.fract (hbEndpoint M g d true p) - 1 / 2)))
    _ ≤ C * (M : ℝ) ^ ((5 : ℝ) / 6 + ε) + C * (M : ℝ) ^ ((5 : ℝ) / 6 + ε) := by
      exact add_le_add (hb false) (hb true)
    _ = _ := by ring

end HBAdditiveDivisor
