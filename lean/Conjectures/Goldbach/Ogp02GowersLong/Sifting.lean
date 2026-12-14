import Conjectures.Goldbach.Ogp02GowersLong.Window
import Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit
import Conjectures.Goldbach.Ogp02GowersLong.Bilinear

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

/- The range of primes has adjustable lower and upper cutoffs. -/
def initialPrimes (t : ℝ) : Finset ℕ := (Icc 2 ⌊Real.exp t⌋₊).filter Nat.Prime

def band (D : ℝ) := initialPrimes (D ^ 24) \ initialPrimes D

def mass (D : ℝ) := ∑ p ∈ band D, 1 / (p : ℝ)

theorem band_mem {D : ℝ} {p : ℕ} (hp : p ∈ band D) :
    p.Prime ∧ Real.exp D < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (D ^ 24) := by
  obtain ⟨ht, hb⟩ := mem_sdiff.mp hp
  obtain ⟨ht, hp'⟩ := mem_filter.mp ht
  obtain ⟨h₂, hu⟩ := mem_Icc.mp ht
  refine ⟨hp', ?_, (Nat.le_floor_iff (Real.exp_pos _).le).mp hu⟩
  by_contra! hn
  exact hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂, Nat.le_floor hn⟩, hp'⟩)

theorem band_size (D : ℝ) : ((band D).card : ℝ) ≤ Real.exp (D ^ 24) := by
  have h : band D ⊆ Ioc 0 ⌊Real.exp (D ^ 24)⌋₊ := by
    intro p hp
    obtain ⟨h, -, hu⟩ := band_mem hp
    exact mem_Ioc.mpr ⟨h.pos, Nat.le_floor hu⟩
  have hc := card_le_card h
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)

theorem mass_estimate : ∃ d : ℝ, 128 ≤ d ∧ ∀ D : ℝ, d ≤ D →
    12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2 := by
  obtain ⟨M, C, _, h⟩ := OAI.JointDickman.primeReciprocalMertensInput
  refine ⟨max 128 C, le_max_left _ _, ?_⟩
  intro D hD
  obtain ⟨hd, hc⟩ := max_le_iff.mp hD
  have h1 : 1 ≤ D := by linarith
  have hl : 1 ≤ Real.log D := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_three])
  have hm : ∀ t : ℝ, D ≤ t →
      |(∑ p ∈ initialPrimes t, 1 / (p : ℝ)) - Real.log t - M| ≤ 1 := by
    intro t ht
    have hh := h (Real.exp t) (by linarith [Real.add_one_le_exp t])
    rw [Real.log_exp] at hh
    exact hh.trans ((div_le_one (by linarith : 0 < t)).mpr (hc.trans ht))
  have h24 := le_self_pow₀ h1 (by decide : (24 : ℕ) ≠ 0)
  have hsub : initialPrimes D ⊆ initialPrimes (D ^ 24) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr h24)))
  have hL := abs_le.mp (hm D le_rfl)
  have hR := hm _ h24
  rw [Real.log_pow] at hR
  norm_num only at hR
  have hR' := abs_le.mp hR
  unfold mass band
  rw [sum_sdiff_eq_sub hsub]
  constructor
  · linarith
  · nlinarith [Real.log_le_self (by linarith : 0 ≤ D)]

theorem mass_nonneg (D : ℝ) : 0 ≤ mass D := by
  unfold mass
  exact sum_nonneg fun _ _ => by positivity

theorem sieve_product {D : ℝ} (hd : 128 ≤ D) (h : 12 * Real.log D ≤ mass D) :
    (∏ p ∈ band D, (1 - 1 / (p : ℝ))) ≤ 1 / D ^ 12 := by
  calc
    _ ≤ ∏ p ∈ band D, Real.exp (-(1 / (p : ℝ))) := by
      apply prod_le_prod₀
      · intro p hp
        have hf : (2 : ℝ) ≤ p := by exact_mod_cast (band_mem hp).1.two_le
        exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))
      · intro p _
        linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    _ = Real.exp (-(mass D)) := by rw [← Real.exp_sum, sum_neg_distrib]; rfl
    _ ≤ Real.exp (-(Real.log (D ^ 12))) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, Real.log_pow]
      norm_num
      exact h
    _ = _ := by
      have : 0 < D := by linarith
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

theorem reserve {D : ℝ} (hd : 128 ≤ D) {i j : ℕ} (hij : i < j) :
    128 * D ^ i ≤ D ^ j := by
  have h : 1 ≤ D := by linarith
  calc
    _ ≤ D ^ i * D := by rw [mul_comm]; gcongr
    _ = D ^ (i + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h hij

theorem sieve_tail {D : ℝ} (hd : 128 ≤ D) {m : ℕ} (hm : D ^ 3 ≤ (m : ℝ))
    (hmass : mass D ≤ D ^ 2) :
    ∑ j ∈ Ioc (2 * m) (band D).card, mass D ^ j / (j.factorial : ℝ) ≤ 1 / D ^ 12 := by
  have h0 : 0 < D := by linarith
  have h1 : 1 ≤ D := by linarith
  have hs := mass_nonneg D
  have he : (2 : ℝ) ^ (2 * m) *
      ∑ j ∈ Ioc (2 * m) (band D).card, mass D ^ j / (j.factorial : ℝ)
        ≤ Real.exp (2 * mass D) := by
    rw [mul_sum]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * mass D)
      ((band D).card + 1))
    refine le_trans (b := ∑ j ∈ Ioc (2 * m) (band D).card,
        (2 * mass D) ^ j / (j.factorial : ℝ)) (sum_le_sum fun j hj => ?_) ?_
    · rw [mul_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (mem_Ioc.mp hj).1.le)
        (by positivity)) (by positivity)
    · refine sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr
        (Nat.lt_succ_of_le (mem_Ioc.mp hj).2)) (fun _ _ _ => by positivity)
  have ht : Real.exp (2 * mass D) * D ^ 12 ≤ (2 : ℝ) ^ (2 * m) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < D ^ 12), ← Real.exp_add,
      ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (2 * m)), Real.exp_le_exp,
      Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_le_self h0.le, le_self_pow₀ h1 (by decide : (2 : ℕ) ≠ 0),
      reserve hd (by decide : (2 : ℕ) < 3),
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m)]
  exact (le_div_iff₀' (by positivity : 0 < (2 : ℝ) ^ (2 * m))).mpr he |>.trans
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rwa [one_mul]))

theorem sieve_rounding {D X : ℝ} (hd : 128 ≤ D) (hx : 0 < X) (hl : D ^ 50 ≤ Real.log X)
    {m : ℕ} (hm : (m : ℝ) ≤ D ^ 4) :
    ∑ j ∈ Icc 0 (2 * m), ((band D).card.choose j : ℝ) ≤ X / D ^ 12 := by
  have h0 : 0 < D := by linarith
  have hr : ∀ j ∈ Icc 0 (2 * m), ((band D).card.choose j : ℝ) ≤ Real.exp (D ^ 29) := by
    intro j hj
    have hjm : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (mem_Icc.mp hj).2
    calc
      _ ≤ ((band D).card : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow _ _
      _ ≤ Real.exp (D ^ 24) ^ j := pow_le_pow_left₀ (by positivity) (band_size _) _
      _ = Real.exp (j * D ^ 24) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ 2 * D ^ 4 by linarith)
          (show (0 : ℝ) ≤ D ^ 24 by positivity), reserve hd (by decide : (28 : ℕ) < 29),
          (show 0 ≤ D ^ 28 by positivity)]
  calc
    _ ≤ ∑ _j ∈ Icc 0 (2 * m), Real.exp (D ^ 29) := sum_le_sum hr
    _ = (2 * (m : ℝ) + 1) * Real.exp (D ^ 29) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.sub_zero]
      push_cast
      rfl
    _ ≤ Real.exp (D ^ 5) * Real.exp (D ^ 29) := by
      gcongr
      linarith [reserve hd (by decide : (4 : ℕ) < 5), Real.add_one_le_exp (D ^ 5)]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity), ← Real.exp_add,
        ← Real.exp_log (by positivity : (0 : ℝ) < D ^ 12), ← Real.exp_add,
        ← Real.le_log_iff_exp_le hx, Real.log_pow]
      push_cast
      linarith [reserve hd (by decide : (29 : ℕ) < 50), reserve hd (by decide : (5 : ℕ) < 29),
        reserve hd (by decide : (1 : ℕ) < 5), Real.log_le_self h0.le]

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

theorem sum_multiples {M : Type} [AddCommMonoid M] (Z : ℕ) {p : ℕ} (hp : 0 < p)
    (F : ℕ → M) :
    ∑ n ∈ (Ioc Z (2 * Z)).filter (fun n => p ∣ n), F n =
      ∑ b ∈ Ioc (Z / p) (2 * Z / p), F (p * b) := by
  symm
  refine sum_bij (fun b _ => p * b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hb
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ?_, dvd_mul_right _ _⟩
    rw [mul_comm p b]
    exact ⟨(Nat.div_lt_iff_lt_mul hp).mp hl, (Nat.le_div_iff_mul_le hp).mp hu⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    refine ⟨n / p, mem_Ioc.mpr ?_, Nat.mul_div_cancel' hd⟩
    rw [Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp, Nat.div_mul_cancel hd]
    exact mem_Ioc.mp hn

theorem square_error {X Z : ℕ} (hz : 2 * Z ≤ X)
    {D : ℝ} (hd : 128 ≤ D) (hmass : mass D ≤ D ^ 2) (he : D ^ 14 ≤ Real.exp D) :
    (∑ p ∈ band D, (((Ioc Z (2 * Z)).filter (fun n => p ^ 2 ∣ n)).card : ℝ)) ≤
      (X : ℝ) / D ^ 12 := by
  have h0 : 0 < D := by linarith
  calc
    _ ≤ ∑ p ∈ band D, ((X : ℝ) / Real.exp D) * (1 / (p : ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp', he', -⟩ := band_mem hp
      have hpos := hp'.pos
      have hs := sum_multiples Z (pow_pos hpos 2) (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc] at hs
      rw [hs]
      calc
        _ ≤ ((X / p ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sub_le _ _).trans (Nat.div_le_div_right hz)
        _ ≤ (X : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ _ := by
          rw [Nat.cast_pow, sq, div_mul_div_comm, mul_one]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right he'.le (by positivity))
    _ = ((X : ℝ) / Real.exp D) * mass D := by rw [← mul_sum]; rfl
    _ ≤ ((X : ℝ) / D ^ 14) * D ^ 2 := by gcongr; exact mass_nonneg D
    _ = _ := by field_simp

theorem choose_sieve {D : ℝ} (hd : 128 ≤ D) :
    ∃ m : ℕ, D ^ 3 ≤ (m : ℝ) ∧ (m : ℝ) ≤ D ^ 4 := by
  have h1 : 1 ≤ D := by linarith
  refine ⟨⌈D ^ 3⌉₊, Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ D ^ 3),
    reserve hd (by decide : (3 : ℕ) < 4), one_le_pow₀ h1 (n := 3)]

def rweight (P : Finset ℕ) (f : ℕ → ℂ) (b : ℕ) : ℂ :=
  f b / ((1 + (P.filter (fun p => p ∣ b)).card : ℕ) : ℂ)

theorem rweight_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (P : Finset ℕ) (b : ℕ) :
    ‖rweight P f b‖ ≤ 1 := by
  rw [rweight, norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.le_add_right 1 _)).trans (hf b)

def lifted (P : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P.filter (fun p => p ∣ n), f p * rweight P f (n / p)

theorem combined_error {X Z : ℕ} (hz : 2 * Z ≤ X) (hz' : 1 ≤ Z)
    {D : ℝ} (hd : 128 ≤ D) (hl : D ^ 50 ≤ Real.log X) (he : D ^ 14 ≤ Real.exp D)
    (hmass : 12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2)
    {f F : ℕ → ℂ} (hf : B f) (hF : ∀ n, ‖F n‖ ≤ 1) :
    ‖(∑ n ∈ Ioc Z (2 * Z), f n * F n) -
      ∑ n ∈ Ioc Z (2 * Z), lifted (band D) f n * F n‖ ≤ 5 * ((X : ℝ) / D ^ 12) := by
  obtain ⟨m, hm, hm'⟩ := choose_sieve hd
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h := Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit Z m (band D) hz'
    (fun _ hp => (band_mem hp).1)
  dsimp only at h
  have hr := h.2 f F hf.2 (fun n hn => ⟨hf.1 n hn, hF n⟩)
  have ha := h.1
  have hs := sieve_product hd hmass.1
  have ht := sieve_tail hd hm hmass.2
  have hc := sieve_rounding hd hx hl hm'
  have hq := square_error hz hd hmass.2 he
  have hzX : (Z : ℝ) ≤ X := by exact_mod_cast (show Z ≤ X by omega)
  have ha' : (Z : ℝ) * ((∏ p ∈ band D, (1 - 1 / (p : ℝ))) +
      ∑ j ∈ Ioc (2 * m) (band D).card, mass D ^ j / (j.factorial : ℝ))
      ≤ 2 * ((X : ℝ) / D ^ 12) := by
    calc
      _ ≤ (Z : ℝ) * (1 / D ^ 12 + 1 / D ^ 12) :=
        mul_le_mul_of_nonneg_left (add_le_add hs ht) (by positivity)
      _ ≤ (X : ℝ) * (1 / D ^ 12 + 1 / D ^ 12) := by gcongr
      _ = _ := by ring
  have hv := ha.trans (add_le_add ha' hc)
  refine le_trans (le_of_eq ?_) (hr.trans ?_)
  · apply congrArg norm
    apply congrArg (fun v => (∑ n ∈ Ioc Z (2 * Z), f n * F n) - v)
    refine sum_congr rfl fun n _ => ?_
    apply congrArg (fun v => v * F n)
    unfold lifted
    refine sum_congr (by ext p; simp only [mem_filter]) fun p _ => ?_
    unfold rweight
    apply congrArg (fun s : Finset ℕ => f p * (f (n / p) / ((1 + s.card : ℕ) : ℂ)))
    ext q
    simp only [mem_filter]
  · refine le_trans (add_le_add hv (mul_le_mul_of_nonneg_left
        (le_trans (le_of_eq ?_) hq) (by norm_num))) ?_
    · apply sum_congr rfl
      intro p _
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
      ext n
      simp only [mem_filter]
    · exact le_of_eq (by ring)

def rowSum (Z : ℕ) (β F : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑ b ∈ Ioc (Z / p) (2 * Z / p), β b * F (p * b)

theorem lifted_sum (D : ℝ) (Z : ℕ) (f F : ℕ → ℂ) :
    ∑ n ∈ Ioc Z (2 * Z), lifted (band D) f n * F n =
      ∑ p ∈ band D, f p * rowSum Z (rweight (band D) f) F p := by
  simp only [lifted, sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, sum_multiples Z (band_mem hp).1.pos, rowSum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.mul_div_cancel_left _ (band_mem hp).1.pos, mul_assoc]

theorem rows_large {X Z : ℕ} (hz : 2 * Z ≤ X) (hz' : 1 ≤ Z)
    {D : ℝ} (hd : 128 ≤ D) (hl : D ^ 50 ≤ Real.log X) (he : D ^ 14 ≤ Real.exp D)
    (hmass : 12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2)
    {f F : ℕ → ℂ} (hf : B f) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hc : (X : ℝ) / D ^ 4 ≤ ‖∑ n ∈ Ioc Z (2 * Z), f n * F n‖) :
    (X : ℝ) / D ^ 6 ≤ ∑ p ∈ band D, ‖rowSum Z (rweight (band D) f) F p‖ := by
  have h0 : 0 < D := by linarith
  have h1 : 1 ≤ D := by linarith
  have hr := combined_error hz hz' hd hl he hmass hf hF
  have hsub := (norm_sub_norm_le _ _).trans hr
  rw [lifted_sum] at hsub
  have hs : (X : ℝ) / D ^ 6 + 5 * ((X : ℝ) / D ^ 12) ≤ (X : ℝ) / D ^ 4 := by
    have hh : D ^ 6 + 5 ≤ D ^ 8 := by
      linarith [reserve hd (by decide : (6 : ℕ) < 8), one_le_pow₀ h1 (n := 6)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) X)]
  refine le_trans (b := ‖∑ p ∈ band D, f p * rowSum Z (rweight (band D) f) F p‖)
    (by linarith only [hsub, hc, hs]) ((norm_sum_le _ _).trans <| sum_le_sum fun p hp => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf.1 p (band_mem hp).1.pos)

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

theorem threshold {K : ℕ} (hk : 1 ≤ K) :
    ∃ d : ℝ, 128 ≤ d ∧ ∀ D : ℝ, d ≤ D → (K : ℝ) ≤ D ∧
      (12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2) ∧
      D ^ 14 ≤ Real.exp D ∧ 2 * (D ^ 70) ^ K ≤ Real.exp D := by
  obtain ⟨d, hd, hm⟩ := mass_estimate
  obtain ⟨d', ht⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop (70 * K)).eventually_ge_atTop 2)
  refine ⟨max d (max d' K), hd.trans (le_max_left _ _), ?_⟩
  intro D hD
  obtain ⟨hd1, hd2⟩ := max_le_iff.mp hD
  obtain ⟨he, hk'⟩ := max_le_iff.mp hd2
  have h1 : 1 ≤ D := by linarith
  have h := (le_div_iff₀ (by positivity : 0 < D ^ (70 * K))).mp (ht D he)
  refine ⟨hk', hm D hd1, ?_, ?_⟩
  · have hh := pow_le_pow_right₀ h1 (by omega : 14 ≤ 70 * K)
    linarith [show 0 ≤ D ^ (70 * K) by positivity]
  · rw [← pow_mul]
    exact h

theorem shape {K A M X : ℕ} {D : ℝ} (hd : 128 ≤ D)
    (hX : 1 ≤ X) (hl : D ^ 50 ≤ Real.log X)
    (hk : (K : ℝ) ≤ D) (he : 2 * (D ^ 70) ^ K ≤ Real.exp D)
    (hm : X ≤ A * M) (ha : Real.exp D < 2 * (A : ℝ)) (hu : (A : ℝ) ≤ Real.exp (D ^ 24)) :
    ((5 * X : ℕ) : ℝ) ≤ 16 * ((A : ℝ) * M) ∧ (D ^ 70) ^ K ≤ A ∧
      (A : ℝ) ^ K ≤ ((5 * X : ℕ) : ℝ) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : 1 ≤ D := by linarith
  refine ⟨?_, by linarith, ?_⟩
  · exact_mod_cast (by omega : 5 * X ≤ 16 * (A * M))
  calc
    _ ≤ Real.exp (D ^ 24) ^ K := pow_le_pow_left₀ (by positivity) hu _
    _ = Real.exp ((K : ℝ) * D ^ 24) := (Real.exp_nat_mul _ _).symm
    _ ≤ (X : ℝ) := by
      rw [← Real.le_log_iff_exp_le hx]
      refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ D ^ 24)).trans ?_
      rw [← pow_succ']
      exact (pow_le_pow_right₀ h1 (by decide : (24 + 1 : ℕ) ≤ 50)).trans hl
    _ ≤ _ := by exact_mod_cast (by omega : X ≤ 5 * X)

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

theorem last_half {g : ℕ → ℂ} (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) {y Z : ℕ} (hz : Z = y / 2) :
    ‖∑ n ∈ Ioc Z y, g n‖ ≤ ‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1 := by
  rcases (show y = 2 * Z ∨ y = 2 * Z + 1 by omega) with h | h
  · rw [h]; linarith
  · rw [h, sum_Ioc_succ_top (by omega : Z ≤ 2 * Z)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hg _ (by omega)))

/- Maximize a penalized initial sum and compare with the sum at half the length. -/
theorem find_interval {g : ℕ → ℂ} (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    {D : ℝ} {X : ℕ} (hd : 128 ≤ D) (hl : D ^ 50 ≤ Real.log X)
    (hh : (X : ℝ) / D ≤ ‖∑ n ∈ Ioc 0 X, g n‖) :
    ∃ Z : ℕ, 1 ≤ Z ∧ 2 * Z ≤ X ∧ (X : ℝ) / D ^ 4 ≤ ‖∑ n ∈ Ioc Z (2 * Z), g n‖ := by
  have h0 : 0 < D := by linarith
  have hX : 16 * D ^ 2 ≤ (X : ℝ) := by
    linarith [reserve hd (by decide : (2 : ℕ) < 50), Real.log_le_self (Nat.cast_nonneg (α := ℝ) X),
      sq_nonneg D]
  let S := fun t => ∑ n ∈ Ioc 0 t, g n
  obtain ⟨y, hy, hmax⟩ := exists_max_image (Icc 0 X) (fun t => 2 * D * ‖S t‖ - (t : ℝ))
    ⟨X, mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩
  have hys : ‖S y‖ ≤ (y : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hv := sum_le_card_nsmul (Ioc 0 y) (fun n => ‖g n‖) 1
      (fun n hn => hg n (mem_Ioc.mp hn).1)
    simpa only [Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] using hv
  have hxy : (X : ℝ) ≤ 2 * D * y := by
    have hmx := hmax X (mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)
    change (X : ℝ) / D ≤ ‖S X‖ at hh
    have hw := (div_le_iff₀ h0).mp hh
    linarith [mul_le_mul_of_nonneg_left hys (by positivity : 0 ≤ 2 * D), Nat.cast_nonneg (α := ℝ) y]
  let Z := y / 2
  have hy2 : 2 ≤ y := by
    by_contra! hy'
    have h : (y : ℝ) ≤ 1 := by exact_mod_cast (show y ≤ 1 by omega)
    nlinarith
  have hyX := (mem_Icc.mp hy).2
  have hz : 2 * Z ≤ y := by unfold Z; omega
  refine ⟨Z, (by unfold Z; omega), hz.trans hyX, ?_⟩
  have hmy := hmax Z (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hsplit : S y = S Z + ∑ n ∈ Ioc Z y, g n :=
    (sum_Ioc_consecutive g (Nat.zero_le _) (by omega : Z ≤ y)).symm
  have hdif : (y : ℝ) ≤ 4 * D * (‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1) := by
    have hnorm : ‖S y‖ ≤ ‖S Z‖ + (‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (last_half hg rfl))
    linarith only [hmy, mul_le_mul_of_nonneg_left hnorm h0.le,
      (show 2 * (Z : ℝ) ≤ y by exact_mod_cast hz)]
  have hlarge : (X : ℝ) / (8 * D ^ 2) ≤ ‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hxy, mul_le_mul_of_nonneg_left hdif h0.le]
  have hsmall := (one_le_div (by positivity : 0 < 16 * D ^ 2)).mpr hX
  have hnum : (X : ℝ) / D ^ 4 ≤ (X : ℝ) / (16 * D ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [reserve hd (by decide : (2 : ℕ) < 4), sq_nonneg D])
  rw [show (X : ℝ) / (8 * D ^ 2) = 2 * ((X : ℝ) / (16 * D ^ 2)) by ring] at hlarge
  linarith only [hsmall, hnum, hlarge]

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

def partialSum (g : ℕ → ℂ) (c : ℕ) := ∑ b ∈ range c, g b

theorem partial_sq {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (c : ℕ) :
    ‖partialSum g c‖ ^ 2 + ‖partialSum g c‖ ≤
      2 * ∑ i ∈ range c, ‖partialSum g (i + 1)‖ := by
  induction c with
  | zero => simp [partialSum]
  | succ c ih =>
    have hd : ‖partialSum g (c + 1)‖ - ‖partialSum g c‖ ≤ 1 := by
      unfold partialSum
      rw [sum_range_succ]
      linarith [hg c, norm_add_le (∑ b ∈ range c, g b) (g c)]
    rw [sum_range_succ]
    linarith [mul_le_mul_of_nonneg_right hd (add_nonneg (norm_nonneg (partialSum g (c + 1)))
      (norm_nonneg (partialSum g c)))]

theorem partial_bound {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {c M : ℕ} (h : c ≤ M) :
    ‖partialSum g c‖ ^ 2 ≤ 2 * ∑ i ∈ range M, ‖partialSum g (i + 1)‖ := by
  refine (le_add_of_nonneg_right (norm_nonneg _)).trans ((partial_sq hg c).trans ?_)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => norm_nonneg _)) (by norm_num)

theorem variable_ends {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {a b M : ℕ} (hab : a ≤ b) (hb : b < M) :
    ‖∑ i ∈ Ioc a b, g i‖ ^ 2 ≤ 8 * ∑ i ∈ range M, ‖partialSum g (i + 1)‖ := by
  have he : Ioc a b = Ico (a + 1) (b + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [he, sum_Ico_eq_sub g (by omega : a + 1 ≤ b + 1)]
  change ‖partialSum g (b + 1) - partialSum g (a + 1)‖ ^ 2 ≤ _
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2) ?_
  linarith [partial_bound hg (show a + 1 ≤ M by omega), partial_bound hg (show b + 1 ≤ M by omega),
    sq_nonneg (‖partialSum g (b + 1)‖ - ‖partialSum g (a + 1)‖)]

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

theorem block_index {D : ℝ} {p : ℕ} (hp : p ∈ band D) :
    Nat.log 2 p ∈ Icc 0 ⌊2 * D ^ 24⌋₊ := by
  obtain ⟨hp', -, hu⟩ := band_mem hp
  have h : (2 : ℝ) ^ Nat.log 2 p ≤ (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hp'.ne_zero
  have he := Real.log_le_log (by positivity) (h.trans hu)
  rw [Real.log_exp, Real.log_pow] at he
  refine mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ?_⟩
  have hj := Nat.cast_nonneg (α := ℝ) (Nat.log 2 p)
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hj]

theorem prime_block {p : ℕ} (hp : p.Prime) : mark (2 ^ Nat.log 2 p) p := by
  refine ⟨hp, Nat.pow_log_le_self 2 hp.ne_zero, ?_⟩
  rw [mul_comm, ← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) p

theorem block_choice {D X : ℝ} (hd : 128 ≤ D) (hx : 0 < X) (v : ℕ → ℝ)
    (hv : ∀ p, 0 ≤ v p) (hs : X / D ^ 6 ≤ ∑ p ∈ band D, v p) :
    ∃ A : ℕ, 0 < A ∧ Real.exp D < 2 * (A : ℝ) ∧ (A : ℝ) ≤ Real.exp (D ^ 24) ∧
      X / D ^ 32 ≤ ∑ p ∈ (range (2 * A)).filter (mark A), v p := by
  let J := Icc 0 ⌊2 * D ^ 24⌋₊
  let S := fun j => (band D).filter (fun p => Nat.log 2 p = j)
  let V := fun j => ∑ p ∈ S j, v p
  have h0 : 0 < D := by linarith
  have hc : (J.card : ℝ) ≤ D ^ 26 := by
    unfold J
    rw [Nat.card_Icc, Nat.sub_zero]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * D ^ 24), reserve hd (by decide : (24 : ℕ) < 26),
      one_le_pow₀ (show 1 ≤ D by linarith) (n := 24)]
  obtain ⟨j, _, hm⟩ := exists_max_image J V ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  have hsum : ∑ j ∈ J, V j = ∑ p ∈ band D, v p :=
    sum_fiberwise_of_maps_to (g := Nat.log 2) (fun _ hp => block_index hp) v
  have hxv : X / D ^ 6 ≤ D ^ 26 * V j := by
    rw [← hsum] at hs
    refine hs.trans ((sum_le_card_nsmul J V (V j) hm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sum_nonneg fun p _ => hv p)
  have hlow : X / D ^ 32 ≤ V j := by
    rw [show X / D ^ 32 = X / D ^ 6 / D ^ 26 by field_simp]
    exact (div_le_iff₀' (by positivity)).mpr hxv
  obtain ⟨p, hp⟩ : (S j).Nonempty := by
    by_contra hn
    have hz : V j = 0 := by simp [V, not_nonempty_iff_eq_empty.mp hn]
    exact (show 0 < X / D ^ 32 by positivity).not_ge (hlow.trans hz.le)
  have hm' : ∀ q ∈ S j, mark (2 ^ j) q := by
    intro q hq
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    rw [← he]
    exact prime_block (band_mem hq).1
  obtain ⟨_, hA, hA'⟩ := hm' p hp
  obtain ⟨_, hlo, hup⟩ := band_mem (mem_filter.mp hp).1
  refine ⟨2 ^ j, by positivity, hlo.trans (by exact_mod_cast hA'),
    le_trans (by exact_mod_cast hA : ((2 ^ j : ℕ) : ℝ) ≤ p) hup, hlow.trans ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (fun q hq => mem_filter.mpr ⟨mem_range.mpr (hm' q hq).2.2, hm' q hq⟩)
    (fun q _ _ => hv q)

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

def cut (β : ℕ → ℂ) (i b : ℕ) : ℂ := if b < i + 1 then β b else 0

theorem cut_one {β : ℕ → ℂ} (h : ∀ b, ‖β b‖ ≤ 1) (i b : ℕ) : ‖cut β i b‖ ≤ 1 := by
  by_cases hb : b < i + 1
  · simpa [cut, hb] using h b
  · simp [cut, hb]

variable {N : ℕ} [NeZero N]

def sampled (s : ℕ) (g : ZMod N → ℂ) (n : ℕ) : ℂ := dual s g (n : ZMod N)

theorem inner_cut {M i : ℕ} (hi : i < M) (s p : ℕ) (g : ZMod N → ℂ) (β : ℕ → ℂ) :
    ‖innerBi M s p g (cut β i)‖ =
      ‖partialSum (fun b => β b * sampled s g (p * b)) (i + 1)‖ / M := by
  rw [innerBi, expect_eq_sum_div_card, card_range, norm_div, Complex.norm_natCast]
  congr 2
  simp only [cut, ite_mul, zero_mul, ← sum_filter, partialSum, sampled, Nat.cast_mul]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext b
  simp only [mem_filter, mem_range]
  omega

theorem single_row {M Z p : ℕ} (h : 2 * Z / p < M)
    (s : ℕ) {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) :
    (‖rowSum Z β (sampled s g) p‖ / (M : ℝ)) ^ 2 ≤
      8 * 𝔼 i ∈ range M, ‖innerBi M s p g (cut β i)‖ := by
  let v := fun b => β b * sampled s g (p * b)
  have hv : ∀ b, ‖v b‖ ≤ 1 := fun _ => bound_mul (hb _) (dual_one hg _ _)
  have hw := variable_ends hv (Nat.div_le_div_right (by omega : Z ≤ 2 * Z)) h
  have he : (𝔼 i ∈ range M, ‖innerBi M s p g (cut β i)‖) =
      (∑ i ∈ range M, ‖partialSum v (i + 1)‖) / (M : ℝ) ^ 2 := by
    rw [expect_eq_sum_div_card, card_range, sq, ← div_div]
    apply congrArg (· / (M : ℝ))
    rw [sum_div]
    exact sum_congr rfl (fun i hi => inner_cut (mem_range.mp hi) _ _ _ _)
  rw [he, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hw (by positivity)

theorem rows_norm {D X : ℝ} (hd : 128 ≤ D) (hx : 0 < X)
    {A M : ℕ} (hA : 0 < A) (hM : 0 < M) (hm : (A : ℝ) * M ≤ 2 * X)
    (v : ℕ → ℝ) (hs : X / D ^ 32 ≤ ∑ p ∈ (range (2 * A)).filter (mark A), v p) :
    1 / D ^ 34 ≤ meanA A (fun p => v p / (M : ℝ)) := by
  have h0 : 0 < D := by linarith
  rw [meanA, expect_eq_sum_div_card, card_range, ← sum_filter, ← sum_div, Nat.cast_mul,
    Nat.cast_ofNat]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hs (by positivity)) (by positivity))
  have ht : 4 ≤ D ^ 2 := by nlinarith
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht hx.le]

theorem choose_end {D : ℝ} (hd : 128 ≤ D) {A M Z : ℕ} (hM : 0 < M)
    (hL : ∀ p, mark A p → 2 * Z / p < M) (s : ℕ)
    {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1)
    (hs : 1 / D ^ 34 ≤ meanA A (fun p => ‖rowSum Z β (sampled s g) p‖ / M)) :
    ∃ γ : ℕ → ℂ, (∀ b, ‖γ b‖ ≤ 1) ∧ 1 / D ^ 70 ≤ bi A M s (fun _ => g) γ := by
  have h0 : 0 < D := by linarith
  have he : (1 / D ^ 34) ^ 2 ≤ 8 * 𝔼 i ∈ range M, bi A M s (fun _ => g) (cut β i) := by
    refine (pow_le_pow_left₀ (by positivity) hs 2).trans ((meanA_sq _ _).trans ?_)
    have heq := meanA_comm A (range M) (fun p i => ‖innerBi M s p g (cut β i)‖)
    unfold bi
    rw [← heq, ← meanA_mul]
    exact meanA_mono (fun p hp => single_row (hL p hp) s hg hb)
  have hv : 8 * (1 / D ^ 70) ≤ (1 / D ^ 34) ^ 2 := by
    field_simp
    nlinarith
  obtain ⟨i, _, hi⟩ := exists_le_of_le_expect (nonempty_range_iff.mpr hM.ne')
    (le_of_mul_le_mul_left (hv.trans he) (by norm_num : (0 : ℝ) < 8))
  exact ⟨cut β i, cut_one hb i, hi⟩

theorem rectangle {A X : ℕ} (ha : 0 < A) (hX : A ≤ X) :
    X ≤ A * (X / A + 1) ∧ A * (X / A + 1) ≤ 2 * X := by
  have he := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (X / A))
  rw [mul_comm A, add_mul, one_mul]
  rw [Nat.succ_mul] at he
  have := Nat.div_mul_le_self X A
  exact ⟨he.le, by omega⟩

theorem anchored {D : ℝ} {X : ℕ} (hd : 128 ≤ D) (hX : 1 ≤ X) (hl : D ^ 50 ≤ Real.log X)
    (he : D ^ 14 ≤ Real.exp D) (hmass : 12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2)
    (s : ℕ) {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {f : ℕ → ℂ} (hf : B f) (hf' : ∀ n, ‖f n‖ ≤ 1)
    (hc : (X : ℝ) / D ≤ ‖∑ n ∈ Ioc 0 X, f n * sampled s g n‖) :
    ∃ (A M : ℕ) (γ : ℕ → ℂ), 0 < M ∧ X ≤ A * M ∧ Real.exp D < 2 * (A : ℝ) ∧
      (A : ℝ) ≤ Real.exp (D ^ 24) ∧ (∀ b, ‖γ b‖ ≤ 1) ∧
      1 / D ^ 70 ≤ bi A M s (fun _ => g) γ := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hF : ∀ n, ‖sampled s g n‖ ≤ 1 := fun _ => dual_one hg _ _
  obtain ⟨Z, hz, hzX, ht⟩ := find_interval (fun n _ => bound_mul (hf' n) (hF n)) hd hl hc
  have hs := rows_large hzX hz hd hl he hmass hf hF ht
  obtain ⟨A, ha, hlow, hup, hv⟩ := block_choice hd hx _ (fun _ => norm_nonneg _) hs
  have hax : A ≤ X := by
    have hsmall := pow_le_pow_right₀ (by linarith : 1 ≤ D) (by decide : (24 : ℕ) ≤ 50)
    exact_mod_cast hup.trans ((Real.le_log_iff_exp_le hx).mp (hsmall.trans hl))
  let M := X / A + 1
  have hm : 0 < M := Nat.succ_pos _
  have hr := rectangle ha hax
  have hL : ∀ p, mark A p → 2 * Z / p < M := by
    intro p hp
    exact Nat.lt_succ_of_le ((Nat.div_le_div_right hzX).trans (Nat.div_le_div_left hp.2.1 ha))
  have hv' := rows_norm hd hx ha hm (by exact_mod_cast hr.2) _ hv
  obtain ⟨γ, hγ, hh⟩ := choose_end hd hm hL s hg (rweight_one hf' _) hv'
  exact ⟨A, M, γ, hm, hr.1, hlow, hup, hγ, hh⟩

end OGPLongProof.High

end
