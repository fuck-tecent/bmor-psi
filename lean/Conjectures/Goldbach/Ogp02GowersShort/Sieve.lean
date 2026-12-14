import Conjectures.Goldbach.Ogp02GowersShort.Band
import Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit

noncomputable section
namespace OGPWindow.High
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

end OGPWindow.High
