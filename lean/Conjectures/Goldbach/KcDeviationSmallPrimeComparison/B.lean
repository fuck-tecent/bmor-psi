import Mathlib
import Main
import Conjectures.Goldbach.DynShiftSieve
import Conjectures.Goldbach.FourthEnergy
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.A

namespace KcSPC

open Finset

open Conjectures.Goldbach.ShiftPairSieve Conjectures.Goldbach.ShiftPairSieve.Foundation
open Filter Conjectures.Goldbach.ShiftPairSieve Conjectures.Goldbach.ShiftPairSieve.Foundation

-- @@ major

lemma major_eF_norm (x : ℝ) : ‖eF x‖ = 1 := by
  unfold eF
  rw [Complex.norm_exp]
  simp

lemma major_eF_add (x y : ℝ) : eF (x + y) = eF x * eF y := by
  unfold eF
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma major_eF_int (n : ℤ) : eF (n : ℝ) = 1 := by
  unfold eF
  have h : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma major_eF_add_int (x : ℝ) (n : ℤ) : eF (x + n) = eF x := by
  rw [major_eF_add, major_eF_int, mul_one]

lemma major_eF_sub_le (x y : ℝ) : ‖eF x - eF y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : eF x - eF y = eF y * (eF (x - y) - 1) := by
    rw [mul_sub, ← major_eF_add, mul_one]
    congr 2
    ring
  rw [h1, norm_mul, major_eF_norm, one_mul]
  have h2 : eF (x - y) = Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold eF
    rw [mul_comm]
  rw [h2]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- sine lower bound away from integers -/
lemma major_sin_lower (θ δ : ℝ) (hδ : 0 < δ) (hθ : ∀ k : ℤ, δ ≤ |θ - k|) :
    2 * δ ≤ |Real.sin (Real.pi * θ)| := by
  set f := Int.fract θ with hf
  have hθf : θ - (⌊θ⌋ : ℝ) = f := by rw [hf, Int.self_sub_floor]
  have hs : Real.sin (Real.pi * θ) = (-1) ^ ⌊θ⌋ * Real.sin (Real.pi * f) := by
    have : Real.pi * θ = Real.pi * f + (⌊θ⌋ : ℝ) * Real.pi := by rw [← hθf]; ring
    rw [this, Real.sin_add_int_mul_pi]
  have hs' : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * f)| := by
    rw [hs, abs_mul]
    rcases Int.even_or_odd ⌊θ⌋ with he | ho
    · rw [he.neg_one_zpow]; simp
    · rw [ho.neg_one_zpow]; simp
  rw [hs']
  have h1 := hθ ⌊θ⌋
  have h2 := hθ (⌊θ⌋ + 1)
  have hf0 : 0 ≤ f := Int.fract_nonneg θ
  have hf1 : f < 1 := Int.fract_lt_one θ
  have hd1 : |θ - (⌊θ⌋ : ℝ)| = f := by
    rw [hθf, abs_of_nonneg hf0]
  have hd2 : |θ - ((⌊θ⌋ + 1 : ℤ) : ℝ)| = 1 - f := by
    push_cast
    rw [show θ - ((⌊θ⌋ : ℝ) + 1) = (θ - (⌊θ⌋ : ℝ)) - 1 by ring, hθf]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hd1] at h1
  rw [hd2] at h2
  have hleft : δ ≤ f := h1
  have hright : f ≤ 1 - δ := by linarith
  have hf0' : 0 ≤ f := hf0
  have hx1 : 0 ≤ 1 - f := by linarith
  have key : 2 * δ ≤ Real.sin (Real.pi * f) := by
    by_cases hx : f ≤ 1 / 2
    · have hs := Real.mul_le_sin (x := Real.pi * f)
        (mul_nonneg Real.pi_pos.le hf0') (by nlinarith [Real.pi_pos])
      have heq : 2 / Real.pi * (Real.pi * f) = 2 * f := by field_simp
      rw [heq] at hs
      linarith
    · have hs := Real.mul_le_sin (x := Real.pi * (1 - f))
        (mul_nonneg Real.pi_pos.le hx1)
        (by nlinarith [Real.pi_pos])
      have heq : 2 / Real.pi * (Real.pi * (1 - f)) = 2 * (1 - f) := by field_simp
      rw [heq, show Real.pi * (1 - f) = Real.pi - Real.pi * f by ring,
        Real.sin_pi_sub] at hs
      linarith
  exact le_trans key (le_abs_self _)

/-- geometric sum bound away from integers -/
lemma major_geom (θ δ : ℝ) (hδ : 0 < δ) (hθ : ∀ k : ℤ, δ ≤ |θ - k|) (M : ℕ) :
    ‖∑ m ∈ range M, eF (((m : ℝ) + 1) * θ)‖ ≤ 1 / (2 * δ) := by
  set z := eF θ with hz
  have hpow : ∀ m : ℕ, eF (((m : ℝ) + 1) * θ) = z * z ^ m := by
    intro m
    induction m with
    | zero => simp [hz]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← ih, hz, ← major_eF_add]
      congr 1
      push_cast
      ring
  simp_rw [hpow]
  rw [← Finset.mul_sum, norm_mul, hz, major_eF_norm, one_mul]
  have hzn : ‖z‖ = 1 := major_eF_norm θ
  have hsin := major_sin_lower θ δ hδ hθ
  have hchord : ‖z - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    have : z = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
      rw [hz]; unfold eF; rw [mul_comm]
    rw [this, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show 2 * Real.pi * θ / 2 = Real.pi * θ by ring, Real.norm_eq_abs, abs_mul]
    norm_num
  have hne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hchord
    linarith
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖z ^ M - 1‖ ≤ 2 := by
    calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hzn]; norm_num
  rw [hchord]
  have hpos : 0 < 2 * |Real.sin (Real.pi * θ)| := by linarith
  rw [div_le_div_iff₀ hpos (by linarith)]
  nlinarith
lemma major_block_split (g : ℕ → ℂ) (M e : ℕ) :
    ∑ k ∈ range (M * e), g k = ∑ m ∈ range M, ∑ i ∈ range e, g (m * e + i) := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * e = n * e + e by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma major_Kf_range (x : ℕ) (β : ℝ) :
    Kf x β = ∑ k ∈ range x, eF (((k : ℝ) + 1) * β) := by
  unfold Kf
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico]
  have h := Finset.sum_Ico_add' (f := fun k : ℕ => eF ((k : ℝ) * β)) 0 x 1
  simp only [zero_add] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  rfl

lemma major_block (e x : ℕ) (he : 1 ≤ e) (β : ℝ) :
    ‖∑ m ∈ range (x / e), eF (((m : ℝ) + 1) * ((e : ℝ) * β)) - (1 / (e : ℂ)) * Kf x β‖ ≤
      1 + 2 * Real.pi * (x : ℝ) * |β| := by
  set M := x / e with hM
  have hMe : M * e ≤ x := Nat.div_mul_le_self x e
  have hrem : x - M * e < e := by
    have := Nat.lt_div_mul_add (a := x) (by omega : 0 < e)
    rw [← hM] at this
    omega
  set f : ℕ → ℂ := fun k => eF ((k : ℝ) * β) with hf
  have hK : Kf x β = (∑ m ∈ range M, ∑ i ∈ range e, f (m * e + i + 1)) +
      ∑ j ∈ range (x - M * e), f (M * e + j + 1) := by
    rw [major_Kf_range]
    have : x = M * e + (x - M * e) := by omega
    conv_lhs => rw [this]
    rw [Finset.sum_range_add, major_block_split (fun k => eF (((k : ℝ) + 1) * β))]
    simp only [hf]
    push_cast
    rfl
  have heR : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hG : ∑ m ∈ range M, eF (((m : ℝ) + 1) * ((e : ℝ) * β)) =
      (1 / (e : ℂ)) * ∑ m ∈ range M, ∑ i ∈ range e, f ((m + 1) * e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [hf]
    field_simp
    congr 1
    push_cast
    ring
  rw [hG, hK, mul_add, ← sub_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have h1 : ‖∑ m ∈ range M, ∑ i ∈ range e, (f ((m + 1) * e) - f (m * e + i + 1))‖ ≤
      (M : ℝ) * e * (2 * Real.pi * |β| * e) := by
    refine le_trans (norm_sum_le _ _) ?_
    have : ∀ m ∈ range M, ‖∑ i ∈ range e, (f ((m + 1) * e) - f (m * e + i + 1))‖ ≤
        (e : ℝ) * (2 * Real.pi * |β| * e) := by
      intro m _
      refine le_trans (norm_sum_le _ _) ?_
      have : ∀ i ∈ range e, ‖f ((m + 1) * e) - f (m * e + i + 1)‖ ≤ 2 * Real.pi * |β| * e := by
        intro i hi
        rw [Finset.mem_range] at hi
        simp only [hf]
        refine le_trans (major_eF_sub_le _ _) ?_
        have hd : |(((m + 1) * e : ℕ) : ℝ) * β - ((m * e + i + 1 : ℕ) : ℝ) * β| ≤ |β| * e := by
          have hie : ((i : ℝ) + 1) ≤ e := by exact_mod_cast hi
          push_cast
          rw [show ((m : ℝ) + 1) * e * β - ((m : ℝ) * e + i + 1) * β = β * ((e : ℝ) - (i + 1)) by ring,
            abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (e : ℝ) - (i + 1) by linarith)]
          have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          nlinarith [abs_nonneg β]
        nlinarith [Real.pi_pos]
      refine le_trans (Finset.sum_le_sum this) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans (Finset.sum_le_sum this) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring_nf
    rfl
  have h2 : ‖∑ j ∈ range (x - M * e), f (M * e + j + 1)‖ ≤ (e : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    simp only [hf, major_eF_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast hrem.le
  have hMeR : (M : ℝ) * e ≤ x := by exact_mod_cast hMe
  calc ‖1 / (e : ℂ) * (∑ m ∈ range M, ∑ i ∈ range e, (f ((m + 1) * e) - f (m * e + i + 1))) -
        1 / (e : ℂ) * ∑ j ∈ range (x - M * e), f (M * e + j + 1)‖
      = (1 / (e : ℝ)) * ‖(∑ m ∈ range M, ∑ i ∈ range e, (f ((m + 1) * e) - f (m * e + i + 1))) -
          ∑ j ∈ range (x - M * e), f (M * e + j + 1)‖ := by
        rw [← mul_sub, norm_mul]
        congr 1
        rw [norm_div, norm_one, Complex.norm_natCast]
    _ ≤ (1 / (e : ℝ)) * ((M : ℝ) * e * (2 * Real.pi * |β| * e) + e) := by
        gcongr
        exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
    _ = 1 + 2 * Real.pi * ((M : ℝ) * e) * |β| := by
        field_simp
        ring
    _ ≤ 1 + 2 * Real.pi * (x : ℝ) * |β| := by
        gcongr
lemma major_moebius_sum (n : ℕ) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

lemma major_coprime_ind (V t : ℕ) (hV : V ≠ 0) :
    ∑ e ∈ V.divisors, (if e ∣ t then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0) =
      if Nat.Coprime t V then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hset : V.divisors.filter (fun e => e ∣ t) = (Nat.gcd t V).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨Nat.dvd_gcd h3 h1, Nat.gcd_ne_zero_right hV⟩
    · rintro ⟨h1, _⟩
      exact ⟨⟨h1.trans (Nat.gcd_dvd_right t V), hV⟩, h1.trans (Nat.gcd_dvd_left t V)⟩
  rw [hset, major_moebius_sum]

lemma major_mult_image (e x : ℕ) (he : 1 ≤ e) :
    (Icc 1 x).filter (fun t => e ∣ t) = (range (x / e)).image (fun m => (m + 1) * e) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    refine ⟨k - 1, ?_, ?_⟩
    · have : k ≤ x / e := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h2)
      omega
    · rw [Nat.sub_add_cancel hk, mul_comm]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨m + 1, by ring⟩⟩
    · nlinarith
    · have : m + 1 ≤ x / e := hm
      exact (Nat.le_div_iff_mul_le (by omega)).mp this

lemma major_mobius_expand (V x : ℕ) (hV : V ≠ 0) (g : ℕ → ℂ) :
    ∑ t ∈ (Icc 1 x).filter (fun t => Nat.Coprime t V), g t =
      ∑ e ∈ V.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ∑ m ∈ range (x / e), g ((m + 1) * e) := by
  rw [Finset.sum_filter]
  have h1 : ∀ t ∈ Icc 1 x, (if Nat.Coprime t V then g t else 0) =
      ∑ e ∈ V.divisors, (if e ∣ t then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * g t else 0) := by
    intro t _
    have := major_coprime_ind V t hV
    simp_rw [← ite_zero_mul]
    rw [← Finset.sum_mul, this]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
  rw [← Finset.sum_filter, ← Finset.mul_sum, major_mult_image e x he1, Finset.sum_image]
  intro m1 _ m2 _ h
  have : (m1 + 1) * e = (m2 + 1) * e := h
  have := Nat.eq_of_mul_eq_mul_right (by omega) this
  omega

lemma major_expo_split (V x : ℕ) (α : ℝ) :
    expo x (A V x) α = (∑ k ∈ range (x + 1), (w k : ℂ) * eF ((k : ℝ) * α)) -
      (kap V : ℂ) * ∑ t ∈ (Icc 1 x).filter (fun t => Nat.Coprime t V), eF ((t : ℝ) * α) := by
  unfold expo
  have hset : (Icc 1 x).filter (fun t => Nat.Coprime t V) =
      (range (x + 1)).filter (fun t => 1 ≤ t ∧ Nat.Coprime t V) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hset, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hw0 : w 0 = 0 := by simp [w, Nat.not_prime_zero]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp [A, hw0]
  · simp only [A, show 1 ≤ k ∧ k ≤ x by omega, true_and, ite_true]
    by_cases hc : Nat.Coprime k V
    · rw [if_pos hc, if_pos hc]
      push_cast
      ring
    · rw [if_neg hc, if_neg hc]
      push_cast
      ring
/-- the arithmetic function d to 1/d -/
noncomputable def major_invF : ArithmeticFunction ℝ := ⟨fun d => ((d : ℝ))⁻¹, by simp⟩

lemma major_invF_mult : major_invF.IsMultiplicative := by
  refine ⟨by simp [major_invF], ?_⟩
  intro m n _
  simp only [major_invF, ArithmeticFunction.coe_mk]
  push_cast
  rw [mul_inv]

lemma major_sum_mu_div (W : ℕ) (hW : W ≠ 0) :
    ∑ f ∈ W.divisors, ((ArithmeticFunction.moebius f : ℤ) : ℝ) / (f : ℝ) =
      (Nat.totient W : ℝ) / (W : ℝ) := by
  have h1 := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub major_invF
    major_invF_mult hW
  have h2 := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors W)
  simp only [major_invF, ArithmeticFunction.coe_mk] at h1
  push_cast at h2
  have hWR : (W : ℝ) ≠ 0 := by exact_mod_cast hW
  rw [h2, mul_div_assoc, mul_div_cancel₀ _ hWR]
  rw [h1]
  apply Finset.sum_congr rfl
  intro f _
  rw [div_eq_mul_inv]

lemma major_coef (V q : ℕ) (hV : Squarefree V) (hq : 1 ≤ q) :
    kap V * ∑ e ∈ V.divisors.filter (fun e => q ∣ e),
        ((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) =
      if q ∣ V then ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) else 0 := by
  have hV0 : V ≠ 0 := hV.ne_zero
  split_ifs with hqV
  · obtain ⟨W, hW⟩ := hqV
    have hW0 : W ≠ 0 := by rintro rfl; simp at hW; exact hV0 hW
    have hcop : Nat.Coprime q W := Nat.coprime_of_squarefree_mul (hW ▸ hV)
    have hset : V.divisors.filter (fun e => q ∣ e) = W.divisors.image (fun f => q * f) := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hev, _⟩, ⟨f, rfl⟩⟩
        refine ⟨f, ⟨?_, hW0⟩, rfl⟩
        rw [hW] at hev
        exact Nat.dvd_of_mul_dvd_mul_left (by omega) hev
      · rintro ⟨f, ⟨hfW, _⟩, rfl⟩
        exact ⟨⟨hW ▸ Nat.mul_dvd_mul_left q hfW, hV0⟩, dvd_mul_right q f⟩
    rw [hset, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    have hterm : ∀ f ∈ W.divisors, ((ArithmeticFunction.moebius (q * f) : ℤ) : ℝ) / ((q * f : ℕ) : ℝ) =
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q : ℝ)) *
          (((ArithmeticFunction.moebius f : ℤ) : ℝ) / (f : ℝ)) := by
      intro f hf
      have hcf : Nat.Coprime q f := Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hf) hcop
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcf]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, major_sum_mu_div W hW0]
    unfold kap
    rw [hW, Nat.totient_mul hcop]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hW0' : (W : ℝ) ≠ 0 := by exact_mod_cast hW0
    have hpq : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    have hpW : (Nat.totient W : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hW0)).ne'
    push_cast
    field_simp
  · rw [Finset.sum_eq_zero, mul_zero]
    intro e he
    exfalso
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    exact hqV (he.2.trans he.1.1)
lemma major_far (e q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) (hqe : ¬ q ∣ e) (β : ℝ)
    (hβ : (e : ℝ) * |β| ≤ 1 / (2 * (q : ℝ))) (k : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |(e : ℝ) * ((a : ℝ) / (q : ℝ) + β) - k| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hne : (e : ℤ) * a - k * q ≠ 0 := by
    intro h
    apply hqe
    have h1 : (q : ℤ) ∣ (e : ℤ) * a := ⟨k, by linarith⟩
    have h2 : q ∣ e * a := by exact_mod_cast h1
    exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm ha) h2)
  have h1 : (1 : ℝ) ≤ |(e : ℝ) * a - k * q| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have h2 : (1 : ℝ) / q ≤ |(e : ℝ) * ((a : ℝ) / (q : ℝ)) - k| := by
    have : (e : ℝ) * ((a : ℝ) / (q : ℝ)) - k = ((e : ℝ) * a - k * q) / q := by
      field_simp
    rw [this, abs_div, abs_of_pos hqR]
    exact div_le_div_of_nonneg_right h1 hqR.le
  have h3 : |(e : ℝ) * β| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, Nat.abs_cast]; exact hβ
  have h4 : |(e : ℝ) * ((a : ℝ) / (q : ℝ)) - k| ≤
      |(e : ℝ) * ((a : ℝ) / (q : ℝ) + β) - k| + |(e : ℝ) * β| := by
    have := abs_sub (((e : ℝ) * ((a : ℝ) / (q : ℝ) + β) - k)) ((e : ℝ) * β)
    rw [show (e : ℝ) * ((a : ℝ) / (q : ℝ) + β) - k - (e : ℝ) * β =
      (e : ℝ) * ((a : ℝ) / (q : ℝ)) - k by ring] at this
    exact this
  have h5 : (1 : ℝ) / q = 1 / (2 * q) + 1 / (2 * q) := by field_simp; ring
  linarith

lemma major_Ge_bound (e q a x : ℕ) (he : 1 ≤ e) (hq : 1 ≤ q) (ha : Nat.Coprime a q) (β : ℝ)
    (hβ : (e : ℝ) * |β| ≤ 1 / (2 * (q : ℝ))) :
    ‖∑ m ∈ range (x / e), eF ((((m + 1) * e : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) -
        (if q ∣ e then (1 / (e : ℂ)) else 0) * Kf x β‖ ≤
      1 + 2 * Real.pi * (x : ℝ) * |β| + q := by
  have hpi : 0 ≤ 2 * Real.pi * (x : ℝ) * |β| := by positivity
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  by_cases hqe : q ∣ e
  · rw [if_pos hqe]
    obtain ⟨c, rfl⟩ := hqe
    have hrw : ∀ m : ℕ, eF ((((m + 1) * (q * c) : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
        eF (((m : ℝ) + 1) * (((q * c : ℕ) : ℝ) * β)) := by
      intro m
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have : (((m + 1) * (q * c) : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β) =
          ((m : ℝ) + 1) * (((q * c : ℕ) : ℝ) * β) + (((m + 1) * c * a : ℕ) : ℤ) := by
        push_cast
        field_simp
        ring
      rw [this, major_eF_add_int]
    simp_rw [hrw]
    have := major_block (q * c) x he β
    linarith
  · rw [if_neg hqe, zero_mul, sub_zero]
    have hrw : ∀ m : ℕ, eF ((((m + 1) * e : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
        eF (((m : ℝ) + 1) * ((e : ℝ) * ((a : ℝ) / (q : ℝ) + β))) := by
      intro m
      congr 1
      push_cast
      ring
    simp_rw [hrw]
    have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have := major_geom ((e : ℝ) * ((a : ℝ) / (q : ℝ) + β)) (1 / (2 * (q : ℝ))) (by positivity)
      (major_far e q a hq ha hqe β hβ) (x / e)
    rw [show (1 : ℝ) / (2 * (1 / (2 * (q : ℝ)))) = q by field_simp] at this
    linarith

lemma major_model (V q a x : ℕ) (hV : Squarefree V) (hq : 1 ≤ q) (ha : Nat.Coprime a q) (β : ℝ)
    (hβ : (V : ℝ) * |β| ≤ 1 / (2 * (q : ℝ))) :
    ‖(kap V : ℂ) * ∑ t ∈ (Icc 1 x).filter (fun t => Nat.Coprime t V),
          eF ((t : ℝ) * ((a : ℝ) / (q : ℝ) + β)) -
        ((if q ∣ V then ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) else 0 : ℝ) : ℂ) *
          Kf x β‖ ≤
      kap V * V * (1 + 2 * Real.pi * (x : ℝ) * |β| + q) := by
  have hV0 : V ≠ 0 := hV.ne_zero
  rw [major_mobius_expand V x hV0, ← major_coef V q hV hq]
  set B := 1 + 2 * Real.pi * (x : ℝ) * |β| + q with hB
  have hkap : 0 ≤ kap V := by unfold kap; positivity
  have hcoef : (((kap V * ∑ e ∈ V.divisors.filter (fun e => q ∣ e),
        ((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ)) : ℝ) : ℂ) * Kf x β =
      (kap V : ℂ) * ∑ e ∈ V.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ((if q ∣ e then (1 / (e : ℂ)) else 0) * Kf x β) := by
    push_cast
    rw [mul_assoc]
    congr 1
    rw [Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [hcoef, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hkap, mul_assoc]
  gcongr
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ e ∈ V.divisors, ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) *
      ∑ m ∈ range (x / e), eF ((((m + 1) * e : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) -
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((if q ∣ e then (1 / (e : ℂ)) else 0) * Kf x β)‖ ≤ B := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heV : (e : ℝ) ≤ V := by exact_mod_cast Nat.divisor_le he
    have hβe : (e : ℝ) * |β| ≤ 1 / (2 * (q : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right heV (abs_nonneg β)) hβ
    rw [← mul_sub, norm_mul]
    have hmu : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hG := major_Ge_bound e q a x he1 hq ha β hβe
    have hB0 : 0 ≤ B := by positivity
    calc _ ≤ 1 * B := mul_le_mul hmu hG (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((V.divisors.card : ℕ) : ℝ) ≤ V := by exact_mod_cast Nat.card_divisors_le_self V
  have hB0 : 0 ≤ B := by positivity
  nlinarith
/-- non-prime prime powers up to N -/
def major_pp (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)

lemma major_pp_card (N : ℕ) : (major_pp N).card ≤ Nat.sqrt N * Nat.log 2 N := by
  classical
  have hsub : ∀ m ∈ major_pp N, (m.minFac, m.factorization m.minFac) ∈
      (Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, hpp, hnpr⟩
    have hm1 : m ≠ 1 := fun h => by rw [h] at hpp; exact not_isPrimePow_one hpp
    have hmk : m.minFac ^ m.factorization m.minFac = m := hpp.minFac_pow_factorization_eq
    have hp : m.minFac.Prime := Nat.minFac_prime hm1
    have hk0 : m.factorization m.minFac ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hmk
      exact hm1 hmk.symm
    have hk1 : m.factorization m.minFac ≠ 1 := by
      intro h1
      rw [h1, pow_one] at hmk
      exact hnpr (hmk ▸ hp)
    have hk2 : 2 ≤ m.factorization m.minFac := by omega
    have hmN : m ≤ N := (Finset.mem_Icc.mp hmIcc).2
    have hp2 : m.minFac * m.minFac ≤ N := by
      calc m.minFac * m.minFac = m.minFac ^ 2 := by ring
        _ ≤ m.minFac ^ m.factorization m.minFac :=
            pow_le_pow_right₀ (Nat.Prime.one_lt hp).le hk2
        _ = m := hmk
        _ ≤ N := hmN
    have hklog : m.factorization m.minFac ≤ Nat.log 2 N := by
      refine Nat.le_log_of_pow_le (by decide) ?_
      calc 2 ^ m.factorization m.minFac ≤ m.minFac ^ m.factorization m.minFac :=
            Nat.pow_le_pow_left (Nat.Prime.two_le hp) _
        _ = m := hmk
        _ ≤ N := hmN
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.Prime.two_le hp, Nat.le_sqrt.mpr hp2⟩,
       Finset.mem_Icc.mpr ⟨hk2, hklog⟩⟩
  have hinj : ((major_pp N : Finset ℕ) : Set ℕ).InjOn
      (fun m => (m.minFac, m.factorization m.minFac)) := by
    intro a ha b hb hab
    have hka : a.minFac ^ a.factorization a.minFac = a :=
      (Finset.mem_filter.mp ha).2.1.minFac_pow_factorization_eq
    have hkb : b.minFac ^ b.factorization b.minFac = b :=
      (Finset.mem_filter.mp hb).2.1.minFac_pow_factorization_eq
    have e1 : a.minFac = b.minFac := (Prod.mk.inj hab).1
    have e2 : a.factorization a.minFac = b.factorization b.minFac := (Prod.mk.inj hab).2
    calc a = a.minFac ^ a.factorization a.minFac := hka.symm
      _ = b.minFac ^ b.factorization b.minFac := by rw [e2, e1]
      _ = b := hkb
  have hcard : (major_pp N).card ≤
      ((Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).card :=
    Finset.card_le_card_of_injOn _ hsub hinj
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hcard
  have hs1 : Nat.sqrt N + 1 - 2 ≤ Nat.sqrt N := by omega
  have hs2 : Nat.log 2 N + 1 - 2 ≤ Nat.log 2 N := by omega
  exact le_trans hcard (Nat.mul_le_mul hs1 hs2)

lemma major_pp_card_real {N : ℕ} (hN : 1 ≤ N) :
    ((major_pp N).card : ℝ) ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := by
  have hcard := major_pp_card N
  have hsqrt : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.le_sqrt.mp (le_refl (Nat.sqrt N))
    have hsq' : ((Nat.sqrt N : ℕ) : ℝ) * ((Nat.sqrt N : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hsq
    rw [sq]
    exact hsq'
  have hlog : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hN0 : N ≠ 0 := by omega
    have hpow : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hN0
    have hlg : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep : ((Nat.log 2 N : ℕ) : ℝ) * (1 / 2) ≤ ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2 hk
    linarith
  calc ((major_pp N).card : ℝ) ≤ ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = ((Nat.sqrt N : ℕ) : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) := by push_cast; ring
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) :=
        mul_le_mul hsqrt hlog (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

lemma major_lam_sub_w (k m : ℕ) (hk : k ≤ m) :
    0 ≤ (ArithmeticFunction.vonMangoldt k : ℝ) - w k ∧
      (ArithmeticFunction.vonMangoldt k : ℝ) - w k ≤
        if k ∈ major_pp m then Real.log (m : ℝ) else 0 := by
  by_cases hp : k.Prime
  · have : (ArithmeticFunction.vonMangoldt k : ℝ) = w k := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; simp [w, hp]
    rw [this, sub_self]
    refine ⟨le_refl _, ?_⟩
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (le_trans hp.one_lt.le hk))
    · exact le_refl _
  · have hw : w k = 0 := by simp [w, hp]
    rw [hw, sub_zero]
    refine ⟨ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
    by_cases hpp : IsPrimePow k
    · have hk1 : 1 ≤ k := hpp.one_lt.le
      have hmem : k ∈ major_pp m := by
        simp only [major_pp, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk1, hk⟩, hpp, hp⟩
      rw [if_pos hmem]
      refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
      exact Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hk)
    · have : (ArithmeticFunction.vonMangoldt k : ℝ) = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
      rw [this]
      split_ifs
      · exact Real.log_nonneg (by
          have : 1 ≤ m := by
            rename_i h
            simp only [major_pp, Finset.mem_filter, Finset.mem_Icc] at h
            omega
          exact_mod_cast this)
      · exact le_refl _

lemma major_ap_err (C : ℝ) (hC : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (q r m : ℕ) (hq : 1 ≤ q) (hr : r < q) (hrq : Nat.Coprime r q) (hm : 2 ≤ m) :
    |(∑ k ∈ (range (m + 1)).filter (fun k => k % q = r), w k) - (m : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 +
        Real.sqrt (m : ℝ) * (2 * Real.log (m : ℝ)) * Real.log (m : ℝ) := by
  have h1 := hC q r m (by omega) hrq hm
  rw [Nat.mod_eq_of_lt hr] at h1
  set F := (range (m + 1)).filter (fun k => k % q = r) with hF
  have hd0 : 0 ≤ ∑ k ∈ F, ((ArithmeticFunction.vonMangoldt k : ℝ) - w k) := by
    apply Finset.sum_nonneg
    intro k hk
    have hk' : k ≤ m := by
      have := (Finset.mem_filter.mp hk).1; rw [Finset.mem_range] at this; omega
    exact (major_lam_sub_w k m hk').1
  have hd1 : ∑ k ∈ F, ((ArithmeticFunction.vonMangoldt k : ℝ) - w k) ≤
      Real.sqrt (m : ℝ) * (2 * Real.log (m : ℝ)) * Real.log (m : ℝ) := by
    have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    calc ∑ k ∈ F, ((ArithmeticFunction.vonMangoldt k : ℝ) - w k)
        ≤ ∑ k ∈ F, (if k ∈ major_pp m then Real.log (m : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : k ≤ m := by
            have := (Finset.mem_filter.mp hk).1; rw [Finset.mem_range] at this; omega
          exact (major_lam_sub_w k m hk').2
      _ ≤ ∑ k ∈ major_pp m, (if k ∈ major_pp m then Real.log (m : ℝ) else 0) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_filter] at hk ⊢
            exact ⟨hk.2, hk.2⟩
          · intro _ _ _; exact hlog0
      _ = ((major_pp m).card : ℝ) * Real.log (m : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt (m : ℝ) * (2 * Real.log (m : ℝ)) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right (major_pp_card_real (by omega)) hlog0
  have hsplit : (∑ k ∈ F, w k) = (∑ k ∈ F, (ArithmeticFunction.vonMangoldt k : ℝ)) -
      ∑ k ∈ F, ((ArithmeticFunction.vonMangoldt k : ℝ) - w k) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have := abs_sub (((∑ k ∈ F, (ArithmeticFunction.vonMangoldt k : ℝ))) - (m : ℝ) / (Nat.totient q : ℝ))
    (∑ k ∈ F, ((ArithmeticFunction.vonMangoldt k : ℝ) - w k))
  rw [abs_of_nonneg hd0] at this
  calc _ = |((∑ k ∈ F, (ArithmeticFunction.vonMangoldt k : ℝ))) - (m : ℝ) / (Nat.totient q : ℝ) -
        ∑ k ∈ F, ((ArithmeticFunction.vonMangoldt k : ℝ) - w k)| := by ring_nf
    _ ≤ _ := this
    _ ≤ _ := add_le_add h1 hd1
lemma major_asymp (K : ℝ) (_hK : 0 ≤ K) : ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x →
    3 ≤ x ∧ K * (Real.log (x : ℝ)) ^ 146 ≤ Real.sqrt (x : ℝ) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (146 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1)
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop K
  have h3 : ∀ᶠ y : ℝ in Filter.atTop, 3 ≤ y := Filter.eventually_ge_atTop 3
  have h := (h1.and (h2.and h3))
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hN
  refine ⟨X0, fun x hx => ?_⟩
  obtain ⟨ha, hb, hc⟩ := hX0 x hx
  have hx3 : (3 : ℝ) ≤ x := hc
  refine ⟨by exact_mod_cast hx3, ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hL0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0 _),
    abs_of_nonneg (Real.rpow_nonneg hx0 _), one_mul] at ha
  have hpow : (Real.log (x : ℝ)) ^ (146 : ℕ) = (Real.log (x : ℝ)) ^ (146 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [hpow]
  have hsq : Real.sqrt (x : ℝ) = (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add' hx0 (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  rw [hsq]
  have hr0 : 0 ≤ (x : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0 _
  calc K * Real.log (x : ℝ) ^ (146 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) * Real.log (x : ℝ) ^ (146 : ℝ) :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hL0 _)
    _ ≤ (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left ha hr0

lemma major_Qp_le (x : ℕ) (hx : 3 ≤ x) :
    (Qp x : ℝ) ≤ (3 * Real.log (x : ℝ)) ^ 22 := by
  unfold Qp
  push_cast
  have hn : ((Nat.log 2 (x + 2) : ℕ) : ℝ) ≤ 3 * Real.log (x : ℝ) := by
    have hpow : ((2 : ℝ) ^ (Nat.log 2 (x + 2))) ≤ ((x + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : x + 2 ≠ 0)
    have hxx : ((x + 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 := by
      have : x + 2 ≤ x ^ 2 := by nlinarith
      exact_mod_cast this
    have hlg := Real.log_le_log (by positivity) (le_trans hpow hxx)
    rw [Real.log_pow, Real.log_pow] at hlg
    have h2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk : (0 : ℝ) ≤ ((Nat.log 2 (x + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hlg
    nlinarith
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn 22
set_option maxRecDepth 20000 in
lemma major_num (C L s Q x K A : ℝ) (hC : 0 < C) (hL1 : 1 ≤ L) (hs1 : 1 ≤ s) (hss : s * s = x)
    (hA : 1 ≤ A) (hQ1 : 1 ≤ Q) (hQ' : Q ≤ A * L ^ 22)
    (hK : K = A + 8 * (A * A) * (4 * C + 3) + 36 * A + 4 * A)
    (hKs : K * L ^ 146 ≤ s) :
    4 * L * Q ≤ x ∧
      Q + Q * (s * L ^ 2 * (4 * C + 3)) * (8 * Q) + (2 * L) * (2 * L) * (9 * Q) ≤
        x / L ^ 100 := by
  have hL0 : 0 ≤ L := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hC3 : 0 ≤ 4 * C + 3 := by linarith
  have hsx : s ≤ x := by
    rw [← hss]
    exact le_mul_of_one_le_right hs0 hs1
  have hL100 : 0 < L ^ 100 := by positivity
  have hL22 : L ^ 22 ≤ L ^ 46 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL23 : L ^ 23 ≤ L ^ 146 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL24 : L ^ 24 ≤ L ^ 46 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL46 : 0 ≤ L ^ 46 := by positivity
  have hL23' : 0 ≤ L ^ 23 := by positivity
  have hKge : 4 * A ≤ K := by
    rw [hK]
    have : 0 ≤ 8 * (A * A) * (4 * C + 3) := by positivity
    linarith
  have hK0 : 0 ≤ K := by linarith
  constructor
  · have h1 : 4 * L * Q ≤ 4 * A * L ^ 23 := by
      have := mul_le_mul_of_nonneg_left hQ' (by linarith : 0 ≤ 4 * L)
      calc 4 * L * Q ≤ 4 * L * (A * L ^ 22) := this
        _ = 4 * A * L ^ 23 := by ring
    have h2 : 4 * A * L ^ 23 ≤ K * L ^ 146 :=
      le_trans (mul_le_mul_of_nonneg_right hKge hL23') (mul_le_mul_of_nonneg_left hL23 hK0)
    linarith
  · have hQQ : Q * Q ≤ (A * A) * L ^ 44 := by
      calc Q * Q ≤ (A * L ^ 22) * (A * L ^ 22) := mul_le_mul hQ' hQ' hQ0 (by positivity)
        _ = (A * A) * L ^ 44 := by ring
    have t1 : Q ≤ A * L ^ 46 * s := by
      have a1 : A * L ^ 22 ≤ A * L ^ 46 := mul_le_mul_of_nonneg_left hL22 hA0
      have a2 : A * L ^ 46 ≤ A * L ^ 46 * s := le_mul_of_one_le_right (by positivity) hs1
      linarith
    have t2 : Q * (s * L ^ 2 * (4 * C + 3)) * (8 * Q) ≤
        8 * (A * A) * (4 * C + 3) * L ^ 46 * s := by
      have hc : 0 ≤ 8 * (4 * C + 3) * L ^ 2 * s := by positivity
      calc Q * (s * L ^ 2 * (4 * C + 3)) * (8 * Q) = 8 * (4 * C + 3) * L ^ 2 * s * (Q * Q) := by ring
        _ ≤ 8 * (4 * C + 3) * L ^ 2 * s * ((A * A) * L ^ 44) := mul_le_mul_of_nonneg_left hQQ hc
        _ = 8 * (A * A) * (4 * C + 3) * L ^ 46 * s := by ring
    have t3 : (2 * L) * (2 * L) * (9 * Q) ≤ 36 * A * L ^ 46 * s := by
      have b1 : (2 * L) * (2 * L) * (9 * Q) ≤ (2 * L) * (2 * L) * (9 * (A * L ^ 22)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have b2 : (2 * L) * (2 * L) * (9 * (A * L ^ 22)) = 36 * A * L ^ 24 := by ring
      have b3 : 36 * A * L ^ 24 ≤ 36 * A * L ^ 46 := mul_le_mul_of_nonneg_left hL24 (by positivity)
      have b4 : 36 * A * L ^ 46 ≤ 36 * A * L ^ 46 * s := le_mul_of_one_le_right (by positivity) hs1
      linarith
    have t4 : 0 ≤ 4 * A * L ^ 46 * s := by positivity
    have hsum : Q + Q * (s * L ^ 2 * (4 * C + 3)) * (8 * Q) + (2 * L) * (2 * L) * (9 * Q) ≤
        K * L ^ 46 * s := by
      have : K * L ^ 46 * s = A * L ^ 46 * s + 8 * (A * A) * (4 * C + 3) * L ^ 46 * s +
          36 * A * L ^ 46 * s + 4 * A * L ^ 46 * s := by rw [hK]; ring
      linarith
    have hlast : K * L ^ 46 * s ≤ x / L ^ 100 := by
      apply (le_div_iff₀ hL100).mpr
      calc K * L ^ 46 * s * L ^ 100 = (K * L ^ 146) * s := by ring
        _ ≤ s * s := mul_le_mul_of_nonneg_right hKs hs0
        _ = x := hss
    linarith
lemma major_hap (C : ℝ) (hC : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hC0 : 0 < C) (x q : ℕ) (Q : ℝ) (hx3 : 3 ≤ x) (hq1 : 1 ≤ q) (hqQR : (q : ℝ) ≤ Q)
    (_hlog2Q0 : 0 ≤ Real.log (2 * Q * (x : ℝ))) :
    ∀ m : ℕ, 1 ≤ m → m ≤ x → ∀ r < q, Nat.Coprime r q →
      |(∑ k ∈ (range (m + 1)).filter (fun k => k % q = r), w k) -
        (m : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (x : ℝ) * (Real.log (2 * Q * (x : ℝ))) ^ 2 +
        Real.sqrt (x : ℝ) * (2 * Real.log (x : ℝ)) * Real.log (x : ℝ) + 1 := by
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set s := Real.sqrt (x : ℝ) with hsdef
  set L := Real.log (x : ℝ) with hLdef
  have hQ0 : 0 ≤ 2 * Q := by linarith
  intro m hm1 hmx r hr hrq
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm : m = 1 := by omega
    subst hm
    have hz : (∑ k ∈ (range (1 + 1)).filter (fun k => k % q = r), w k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk1, _⟩ := hk
      have : ¬ k.Prime := by
        interval_cases k
        · exact Nat.not_prime_zero
        · exact Nat.not_prime_one
      simp [w, this]
    rw [hz, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have : (((1 : ℕ) : ℝ)) / (Nat.totient q : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; push_cast; linarith
    have : (0 : ℝ) ≤ C * s * (Real.log (2 * Q * (x : ℝ))) ^ 2 + s * (2 * L) * L := by positivity
    linarith
  · have h := major_ap_err C hC q r m hq1 hr hrq hm2
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hmxR : (m : ℝ) ≤ x := by exact_mod_cast hmx
    have hsm : Real.sqrt (m : ℝ) ≤ s := Real.sqrt_le_sqrt hmxR
    have hlm : Real.log (m : ℝ) ≤ L := Real.log_le_log (by linarith) hmxR
    have hlm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    have hl2 : Real.log (2 * (q : ℝ) * (m : ℝ)) ≤ Real.log (2 * Q * (x : ℝ)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hqm : (1 : ℝ) ≤ 2 * (q : ℝ) * (m : ℝ) := by
      have h := mul_le_mul (by linarith : (1 : ℝ) ≤ 2 * (q : ℝ)) hmR (by norm_num) (by linarith)
      linarith
    have hl20 : 0 ≤ Real.log (2 * (q : ℝ) * (m : ℝ)) := Real.log_nonneg hqm
    have hsm0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    have b1 : C * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 ≤
        C * s * (Real.log (2 * Q * (x : ℝ))) ^ 2 := by gcongr
    have b2 : Real.sqrt (m : ℝ) * (2 * Real.log (m : ℝ)) * Real.log (m : ℝ) ≤
        s * (2 * L) * L := by gcongr
    linarith

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
lemma major_approx_main : ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → ∀ y : ℕ, 2 ≤ y →
    ((primorial y : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) →
    ∀ q a : ℕ, 1 ≤ q → q ≤ Qp x → Nat.Coprime a q → ∀ β : ℝ,
      |β| ≤ (Qp x : ℝ) / ((q : ℝ) * (x : ℝ)) →
      ‖expo x (A (primorial y) x) ((a : ℝ) / (q : ℝ) + β) - mcoef (primorial y) q * Kf x β‖ ≤
        (x : ℝ) / (Real.log (x : ℝ)) ^ 100 := by
  obtain ⟨C, hC0, hC⟩ := Conjectures.Goldbach.GrhProgressionError
    (fun Q _ χ s h1 h2 h3 => LFunction_eq_zero_re Q χ s h1 h2 h3)
  have hP := Conjectures.Goldbach.MajorArcAbelApproximation
  dsimp only at hP
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 3 ^ 22 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hAdef]; exact one_le_pow₀ (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A + 8 * (A * A) * (4 * C + 3) + 36 * A + 4 * A := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨X0, hX0⟩ := major_asymp K hK0
  refine ⟨X0, ?_⟩
  intro x hx y hy hVL q a hq1 hqQ ha β hβ
  obtain ⟨hx3, hKx⟩ := hX0 x hx
  set V := primorial y with hVdef
  set L := Real.log (x : ℝ) with hLdef
  set s := Real.sqrt (x : ℝ) with hsdef
  set Q : ℝ := (Qp x : ℝ) with hQdef
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hs1 : 1 ≤ s := by
    rw [hsdef, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hss : s * s = x := Real.mul_self_sqrt (by linarith)
  have hQP : Q ≤ (3 * L) ^ 22 := major_Qp_le x hx3
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqQR : (q : ℝ) ≤ Q := by rw [hQdef]; exact_mod_cast hqQ
  have hQ1 : 1 ≤ Q := le_trans hq1R hqQR
  have hQ' : Q ≤ A * L ^ 22 := by rw [hAdef, ← mul_pow]; exact hQP
  obtain ⟨h4LQ, hnum⟩ := major_num C L s Q (x : ℝ) K A hC0 hL1 hs1 hss hA1 hQ1 hQ' hK hKx
  -- primorial facts
  have hVsq : Squarefree V := squarefree_primorial y
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast primorial_pos y
  have hkapV : kap V ≤ V := by
    unfold kap
    have : (1 : ℝ) ≤ Nat.totient V := by
      exact_mod_cast Nat.totient_pos.mpr (primorial_pos y)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hkap0 : 0 ≤ kap V := by unfold kap; positivity
  -- beta facts
  have hxpos : (0 : ℝ) < x := by linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hxβ : (x : ℝ) * |β| ≤ Q := by
    have : (x : ℝ) * |β| ≤ (x : ℝ) * (Q / ((q : ℝ) * (x : ℝ))) :=
      mul_le_mul_of_nonneg_left hβ hxpos.le
    rw [show (x : ℝ) * (Q / ((q : ℝ) * (x : ℝ))) = Q / q by field_simp] at this
    have h2 : Q / q ≤ Q := div_le_self (by linarith) hq1R
    linarith
  have hβV : (V : ℝ) * |β| ≤ 1 / (2 * (q : ℝ)) := by
    have h1 : (V : ℝ) * |β| ≤ (2 * L) * (Q / ((q : ℝ) * (x : ℝ))) :=
      mul_le_mul hVL hβ (abs_nonneg β) (by linarith)
    rw [le_div_iff₀ (by positivity)]
    have h2 : (2 * L) * (Q / ((q : ℝ) * (x : ℝ))) * (2 * q) = 4 * L * Q / x := by
      field_simp
      ring
    have h3 : 4 * L * Q / x ≤ 1 := by rw [div_le_one hxpos]; exact h4LQ
    nlinarith
  -- prime part
  set e : ℝ := C * s * (Real.log (2 * Q * (x : ℝ))) ^ 2 + s * (2 * L) * L + 1 with he
  have hlog2Q : Real.log (2 * Q * (x : ℝ)) ≤ 2 * L := by
    have : 2 * Q * (x : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
    calc Real.log (2 * Q * (x : ℝ)) ≤ Real.log ((x : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) this
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hlog2Q0 : 0 ≤ Real.log (2 * Q * (x : ℝ)) := Real.log_nonneg (by nlinarith)
  have he0 : 0 ≤ e := by positivity
  have hap := major_hap C hC hC0 x q Q hx3 hq1 hqQR hlog2Q0
  have hPP : ‖(∑ k ∈ range (x + 1), (w k : ℂ) * eF ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) -
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) * Kf x β‖ ≤
      Real.log (q : ℝ) + (Nat.totient q : ℝ) * e * (1 + 2 * Real.pi * (x : ℝ) * |β|) :=
    hP x q a β e hq1 ha he0 hap
  -- model part
  have hM := major_model V q a x hVsq hq1 ha β hβV
  -- combine
  rw [major_expo_split]
  have hmc : mcoef V q = (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) -
      ((if q ∣ V then ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) else 0 : ℝ) : ℂ) := by
    unfold mcoef
    split_ifs <;> push_cast <;> ring
  rw [hmc]
  have hsplit : ∀ S T Kc m1 c : ℂ, S - T - (m1 - c) * Kc = (S - m1 * Kc) - (T - c * Kc) := by
    intros; ring
  rw [hsplit]
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add hPP hM) ?_
  -- numeric part
  have hφq : (Nat.totient q : ℝ) ≤ Q := le_trans (by exact_mod_cast Nat.totient_le q) hqQR
  have hlogq : Real.log (q : ℝ) ≤ Q := by
    have := Real.log_le_sub_one_of_pos hqpos; linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hπQ : Real.pi * Q ≤ 3.15 * Q := mul_le_mul_of_nonneg_right hpi.le (by linarith)
  have hmβ : 2 * Real.pi * (x : ℝ) * |β| ≤ 2 * (Real.pi * Q) := by
    rw [mul_assoc (2 * Real.pi), mul_assoc 2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxβ Real.pi_pos.le) (by norm_num)
  have he' : e ≤ s * L ^ 2 * (4 * C + 3) := by
    have h1 : C * s * (Real.log (2 * Q * (x : ℝ))) ^ 2 ≤ C * s * (2 * L) ^ 2 := by gcongr
    have h2 : (1 : ℝ) ≤ s * L ^ 2 := by nlinarith
    nlinarith
  have hEP : Real.log (q : ℝ) + (Nat.totient q : ℝ) * e * (1 + 2 * Real.pi * (x : ℝ) * |β|) ≤
      Q + Q * (s * L ^ 2 * (4 * C + 3)) * (8 * Q) := by
    have h1 : 1 + 2 * Real.pi * (x : ℝ) * |β| ≤ 8 * Q := by linarith
    have h2 : 0 ≤ 1 + 2 * Real.pi * (x : ℝ) * |β| := by positivity
    have h3 : (Nat.totient q : ℝ) * e ≤ Q * (s * L ^ 2 * (4 * C + 3)) :=
      mul_le_mul hφq he' he0 (by linarith)
    have h4 : (Nat.totient q : ℝ) * e * (1 + 2 * Real.pi * (x : ℝ) * |β|) ≤
        Q * (s * L ^ 2 * (4 * C + 3)) * (8 * Q) :=
      mul_le_mul h3 h1 h2 (by positivity)
    linarith
  have hEM : kap V * V * (1 + 2 * Real.pi * (x : ℝ) * |β| + q) ≤ (2 * L) * (2 * L) * (9 * Q) := by
    have h1 : 1 + 2 * Real.pi * (x : ℝ) * |β| + q ≤ 9 * Q := by linarith
    have h2 : kap V * V ≤ (2 * L) * (2 * L) := mul_le_mul (le_trans hkapV hVL) hVL
      (by linarith) (by linarith)
    have h3 : 0 ≤ 1 + 2 * Real.pi * (x : ℝ) * |β| + q := by positivity
    calc _ ≤ (2 * L) * (2 * L) * (1 + 2 * Real.pi * (x : ℝ) * |β| + q) := by gcongr
      _ ≤ _ := by gcongr
  linarith


lemma major_approx : ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → ∀ y : ℕ, 2 ≤ y →
    ((primorial y : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) →
    ∀ q a : ℕ, 1 ≤ q → q ≤ Qp x → Nat.Coprime a q → ∀ β : ℝ,
      |β| ≤ (Qp x : ℝ) / ((q : ℝ) * (x : ℝ)) →
      ‖expo x (A (primorial y) x) ((a : ℝ) / (q : ℝ) + β) - mcoef (primorial y) q * Kf x β‖ ≤
        (x : ℝ) / (Real.log (x : ℝ)) ^ 100 :=
  major_approx_main

-- @@ majint

lemma majint_eF_shift (t : ℝ) (n : ℕ) : eF (t + n) = eF t := by
  unfold eF
  rw [show (((2 * Real.pi * (t + n) : ℝ)) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma majint_Kf_cont (x : ℕ) : Continuous (Kf x) := by
  unfold Kf eF
  fun_prop

lemma majint_Kf_per (x : ℕ) : Function.Periodic (fun β => ‖Kf x β‖ ^ 4) 1 := by
  intro β
  have : Kf x (β + 1) = Kf x β := by
    simp only [Kf]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show (k : ℝ) * (β + 1) = (k : ℝ) * β + (k : ℕ) by ring, majint_eF_shift]
  simp only [this]

lemma majint_Kf_expo (x : ℕ) (β : ℝ) :
    Kf x β = expo x (fun k => if 1 ≤ k then (1 : ℝ) else 0) β := by
  have hs : Icc 1 x = (range (x + 1)).filter (fun k => 1 ≤ k) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  simp only [Kf, expo]
  rw [hs, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> simp

lemma majint_Kf_fourth (x : ℕ) :
    ∫ β in (0 : ℝ)..1, ‖Kf x β‖ ^ 4 ≤ (x : ℝ) ^ 3 := by
  have h := fourth_trivial x (fun k => if 1 ≤ k then (1 : ℝ) else 0)
  have hs : Icc 1 x = (range (x + 1)).filter (fun k => 1 ≤ k) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  have h1 : ∑ k ∈ range (x + 1), |(if 1 ≤ k then (1 : ℝ) else 0)| = x := by
    have : ∀ k, |(if 1 ≤ k then (1 : ℝ) else 0)| = (if 1 ≤ k then (1 : ℝ) else 0) := by
      intro k; split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_filter, ← hs]
    simp
  have h2 : ∑ k ∈ range (x + 1), (if 1 ≤ k then (1 : ℝ) else 0) ^ 2 = x := by
    have : ∀ k, (if 1 ≤ k then (1 : ℝ) else 0) ^ 2 = (if 1 ≤ k then (1 : ℝ) else 0) := by
      intro k; split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_filter, ← hs]
    simp
  rw [h1, h2] at h
  simp only [majint_Kf_expo]
  calc _ ≤ _ := h
    _ = (x : ℝ) ^ 3 := by ring

lemma majint_Kf_arc (x : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    ∫ β in (-δ)..δ, ‖Kf x β‖ ^ 4 ≤ (x : ℝ) ^ 3 := by
  have hc : Continuous (fun β => ‖Kf x β‖ ^ 4) := (majint_Kf_cont x).norm.pow 4
  calc ∫ β in (-δ)..δ, ‖Kf x β‖ ^ 4 ≤ ∫ β in (-(1 / 2 : ℝ))..(-(1 / 2 : ℝ) + 1), ‖Kf x β‖ ^ 4 := by
        apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        · exact Filter.Eventually.of_forall (fun β => by positivity)
        · exact hc.intervalIntegrable _ _
    _ = ∫ β in (0 : ℝ)..(0 + 1), ‖Kf x β‖ ^ 4 :=
        (majint_Kf_per x).intervalIntegral_add_eq _ _
    _ ≤ (x : ℝ) ^ 3 := by rw [zero_add]; exact majint_Kf_fourth x

lemma majint_qp : ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → (Qp x : ℝ) ≤ x := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 22 (r := (2:ℝ)) (by norm_num)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n:ℝ) ^ 22 / 2 ^ n ≤ 1 / 4 :=
    ht.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨2 ^ L0 + 1, fun x hx => ?_⟩
  set L := Nat.log 2 (x + 2) with hL
  have hLL : L0 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h1 := hL0 L hLL
  have h2 : 2 ^ L ≤ x + 2 := Nat.pow_log_le_self 2 (by omega)
  have h2' : (2:ℝ) ^ L ≤ (x:ℝ) + 2 := by exact_mod_cast h2
  have hp : (0:ℝ) < 2 ^ L := by positivity
  rw [div_le_iff₀ hp] at h1
  have hx1 : (1:ℝ) ≤ x := by
    have : 1 ≤ x := by have := Nat.one_le_two_pow (n := L0); omega
    exact_mod_cast this
  simp only [Qp, Nat.cast_pow]
  rw [← hL]
  nlinarith


lemma majint_step (j : ℝ) (hj : 1 ≤ j) :
    1 / j ^ 3 ≤ 2 / j ^ 2 - 2 / (j + 1) ^ 2 := by
  have h0 : 0 < j := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (3 * j ^ 2 - 1) * j ^ 2 := by
    apply mul_nonneg _ (by positivity); nlinarith
  nlinarith [this]

lemma majint_tel (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∑ k ∈ Ico (m + 1) (m + 1 + N), 1 / ((k : ℝ) - 1) ^ 3 ≤
      2 / (m : ℝ) ^ 2 - 2 / ((m : ℝ) + N) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have hst := majint_step ((m : ℝ) + n) (by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : (0 : ℝ) ≤ n := by positivity
      linarith)
    have hc : (((m + 1 + n : ℕ) : ℝ) - 1) = (m : ℝ) + n := by push_cast; ring
    rw [hc]
    push_cast
    have : ((m : ℝ) + n + 1) = (m : ℝ) + (n + 1) := by ring
    rw [this] at hst
    linarith

lemma majint_tail (m : ℕ) (hm : 1 ≤ m) (S : Finset ℕ) (hS : ∀ k ∈ S, m < k) :
    ∑ k ∈ S, 1 / ((k : ℝ) - 1) ^ 3 ≤ 2 / (m : ℝ) ^ 2 := by
  have hsub : S ⊆ Ico (m + 1) (m + 1 + S.sup id) := by
    intro k hk
    have h1 := hS k hk
    have h2 : k ≤ S.sup id := Finset.le_sup (f := id) hk
    simp only [Finset.mem_Ico]; omega
  have hnn : ∀ k ∈ Ico (m + 1) (m + 1 + S.sup id), k ∉ S → 0 ≤ 1 / ((k : ℝ) - 1) ^ 3 := by
    intro k hk _
    have : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast this
      push_cast at this
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    positivity
  calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    _ ≤ 2 / (m : ℝ) ^ 2 - 2 / ((m : ℝ) + (S.sup id : ℕ)) ^ 2 := majint_tel m hm _
    _ ≤ 2 / (m : ℝ) ^ 2 := by
      have : 0 ≤ 2 / ((m : ℝ) + (S.sup id : ℕ)) ^ 2 := by positivity
      linarith

lemma majint_totient_sqf (q : ℕ) (hq : Squarefree q) :
    (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hq] at h
  have hq0 : q ≠ 0 := hq.ne_zero
  have h2 : Nat.totient q = ∏ p ∈ q.primeFactors, (p - 1) := by
    have : q * Nat.totient q = q * ∏ p ∈ q.primeFactors, (p - 1) := by rw [mul_comm]; exact h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq0) this
  rw [h2, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have := (Nat.prime_of_mem_primeFactors hp).one_le
  push_cast [this]
  ring

lemma majint_nt : ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 2 ≤ y → ∀ Q : ℕ,
    ∑ q ∈ Icc 1 Q, (if q ∣ primorial y ∨ ¬ Squarefree q then (0 : ℝ)
      else 1 / (Nat.totient q : ℝ) ^ 3) ≤ C / (y : ℝ) ^ 2 := by
  classical
  refine ⟨2 * Real.exp 2, by positivity, fun y hy Q => ?_⟩
  set f : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) ^ 3 with hf
  set P := (range (Q + 1)).filter Nat.Prime with hP
  set A := (Icc 1 Q).filter (fun q => ¬ (q ∣ primorial y ∨ ¬ Squarefree q)) with hA
  have hf0 : ∀ p, Nat.Prime p → 0 ≤ f p := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    simp only [hf]; positivity
  have hpfP : ∀ q ∈ Icc 1 Q, q.primeFactors ⊆ P := by
    intro q hq p hp
    have := Nat.le_of_mem_primeFactors hp
    simp only [hP, Finset.mem_filter, Finset.mem_range]
    exact ⟨by simp only [Finset.mem_Icc] at hq; omega, Nat.prime_of_mem_primeFactors hp⟩
  -- term rewriting
  have hterm : ∀ q ∈ A, 1 / (Nat.totient q : ℝ) ^ 3 = ∏ p ∈ q.primeFactors, f p := by
    intro q hq
    have hsq : Squarefree q := by
      simp only [hA, Finset.mem_filter] at hq; tauto
    rw [majint_totient_sqf q hsq, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
    simp only [hf, one_div]
  -- existence of a large prime factor
  have hbig : ∀ q ∈ A, ∃ p ∈ q.primeFactors, y < p := by
    intro q hq
    simp only [hA, Finset.mem_filter, not_or, not_not] at hq
    obtain ⟨_, hnd, hsq⟩ := hq
    by_contra hcon
    push Not at hcon
    apply hnd
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    unfold primorial
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hcon p hp; omega, Nat.prime_of_mem_primeFactors hp⟩
  have hsum1 : ∑ q ∈ Icc 1 Q, (if q ∣ primorial y ∨ ¬ Squarefree q then (0 : ℝ)
      else 1 / (Nat.totient q : ℝ) ^ 3) = ∑ q ∈ A, ∏ p ∈ q.primeFactors, f p := by
    rw [hA, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    by_cases h1 : q ∣ primorial y ∨ ¬ Squarefree q
    · simp only [h1, not_true_eq_false, ite_true, ite_false]
    · simp only [h1, not_false_eq_true, ite_true, ite_false]
      exact hterm q (by simp only [hA, Finset.mem_filter]; exact ⟨hq, h1⟩)
  have hAsub : ∀ q ∈ A, q ∈ Icc 1 Q := fun q hq => (Finset.mem_filter.mp hq).1
  have hAsq : ∀ q ∈ A, Squarefree q := by
    intro q hq; simp only [hA, Finset.mem_filter] at hq; tauto
  have hprod0 : ∀ T ⊆ P, 0 ≤ ∏ p ∈ T, f p := by
    intro T hT
    exact Finset.prod_nonneg (fun p hp => hf0 p (Finset.mem_filter.mp (hT hp)).2)
  have hper : ∀ p ∈ P, ∑ q ∈ A.filter (fun q => p ∈ q.primeFactors), ∏ r ∈ q.primeFactors, f r ≤
      f p * ∏ r ∈ P, (1 + f r) := by
    intro p hp
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have e1 : ∑ q ∈ A.filter (fun q => p ∈ q.primeFactors), ∏ r ∈ q.primeFactors, f r =
        f p * ∑ q ∈ A.filter (fun q => p ∈ q.primeFactors), ∏ r ∈ (q.primeFactors).erase p, f r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      exact (Finset.mul_prod_erase _ _ (Finset.mem_filter.mp hq).2).symm
    have hinj : Set.InjOn (fun q : ℕ => (q.primeFactors).erase p)
        (↑(A.filter (fun q => p ∈ q.primeFactors)) : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq1 hq2
      have h1 : q1.primeFactors = q2.primeFactors := by
        rw [← Finset.insert_erase hq1.2, ← Finset.insert_erase hq2.2]
        simp only at heq
        rw [heq]
      rw [← Nat.prod_primeFactors_of_squarefree (hAsq q1 hq1.1),
        ← Nat.prod_primeFactors_of_squarefree (hAsq q2 hq2.1), h1]
    rw [e1, prod_one_add, ← Finset.sum_image (f := fun T => ∏ r ∈ T, f r) hinj]
    apply mul_le_mul_of_nonneg_left _ (hf0 p hpp)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T hT
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
      rw [Finset.mem_powerset]
      exact (Finset.erase_subset _ _).trans (hpfP q (hAsub q (Finset.mem_filter.mp hq).1))
    · intro T hT _
      exact hprod0 T (Finset.mem_powerset.mp hT)
  have hsP : ∑ p ∈ P, f p ≤ 2 := by
    calc ∑ p ∈ P, f p = ∑ p ∈ P, 1 / ((p : ℝ) - 1) ^ 3 := rfl
      _ ≤ 2 / ((1 : ℕ) : ℝ) ^ 2 :=
          majint_tail 1 le_rfl P (fun k hk => (Finset.mem_filter.mp hk).2.one_lt)
      _ = 2 := by norm_num
  have hsPy : ∑ p ∈ P.filter (fun p => y < p), f p ≤ 2 / (y : ℝ) ^ 2 :=
    majint_tail y (by omega) _ (fun k hk => (Finset.mem_filter.mp hk).2)
  have hexp : ∏ r ∈ P, (1 + f r) ≤ Real.exp 2 := by
    calc ∏ r ∈ P, (1 + f r) ≤ ∏ r ∈ P, Real.exp (f r) := by
          apply Finset.prod_le_prod₀
          · intro r hr; linarith [hf0 r (Finset.mem_filter.mp hr).2]
          · intro r _; linarith [Real.add_one_le_exp (f r)]
      _ = Real.exp (∑ r ∈ P, f r) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hsP
  rw [hsum1]
  calc ∑ q ∈ A, ∏ p ∈ q.primeFactors, f p ≤
        ∑ q ∈ A, ∑ p ∈ (q.primeFactors).filter (fun p => y < p), ∏ r ∈ q.primeFactors, f r := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨p, hp, hyp⟩ := hbig q hq
        have hpos : 0 ≤ ∏ r ∈ q.primeFactors, f r := hprod0 _ (hpfP q (hAsub q hq))
        exact Finset.single_le_sum (f := fun _ => ∏ r ∈ q.primeFactors, f r) (fun _ _ => hpos)
          (Finset.mem_filter.mpr ⟨hp, hyp⟩)
    _ = ∑ p ∈ P.filter (fun p => y < p), ∑ q ∈ A.filter (fun q => p ∈ q.primeFactors),
          ∏ r ∈ q.primeFactors, f r := by
        apply Finset.sum_comm'
        intro q p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hq, hp, hyp⟩
          exact ⟨⟨hq, hp⟩, ⟨hpfP q (hAsub q hq) hp, hyp⟩⟩
        · rintro ⟨⟨hq, hp⟩, ⟨_, hyp⟩⟩
          exact ⟨hq, hp, hyp⟩
    _ ≤ ∑ p ∈ P.filter (fun p => y < p), f p * ∏ r ∈ P, (1 + f r) :=
        Finset.sum_le_sum (fun p hp => hper p (Finset.mem_filter.mp hp).1)
    _ = (∑ p ∈ P.filter (fun p => y < p), f p) * ∏ r ∈ P, (1 + f r) := by rw [Finset.sum_mul]
    _ ≤ (2 / (y : ℝ) ^ 2) * Real.exp 2 := by
        apply mul_le_mul hsPy hexp
        · exact Finset.prod_nonneg (fun r hr => by linarith [hf0 r (Finset.mem_filter.mp hr).2])
        · positivity
    _ = 2 * Real.exp 2 / (y : ℝ) ^ 2 := by ring


lemma majint_coef_norm (V q : ℕ) (hV : ¬ q ∣ V) (hsq : Squarefree q) :
    ‖mcoef V q‖ = 1 / (Nat.totient q : ℝ) := by
  have hmu : |(ArithmeticFunction.moebius q : ℤ)| = 1 :=
    ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
  simp only [mcoef, hV, ite_false, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  rw [← Int.cast_abs, hmu]
  simp

lemma majint_coef_zero (V q : ℕ) (h : q ∣ V ∨ ¬ Squarefree q) : mcoef V q = 0 := by
  rcases h with h | h
  · simp [mcoef, h]
  · simp [mcoef, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

lemma majint_card (q : ℕ) (hq : 2 ≤ q) :
    ((range (q + 1)).filter (fun a => Nat.Coprime a q)).card ≤ Nat.totient q := by
  rw [Nat.totient]
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
  refine ⟨?_, ha.2.symm⟩
  rcases Nat.lt_or_ge a q with h | h
  · exact h
  · exfalso
    have : a = q := by omega
    rw [this, Nat.coprime_self] at ha
    omega

lemma majint_ii_sum (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume 0 1 := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  ext x
  simp [Finset.sum_apply]


lemma major_integral : ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → ∀ y : ℕ, 2 ≤ y →
    ∑ q ∈ Icc 1 (Qp x), ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      ∫ β in (-((Qp x : ℝ) / ((q : ℝ) * (x : ℝ))))..((Qp x : ℝ) / ((q : ℝ) * (x : ℝ))),
        ‖mcoef (primorial y) q * Kf x β‖ ^ 4 ≤ C * (x : ℝ) ^ 3 / (y : ℝ) ^ 2 := by
  classical
  obtain ⟨C, hC, hnt⟩ := majint_nt
  obtain ⟨X0, hX0⟩ := majint_qp
  refine ⟨C, hC, max X0 1, fun x hx y hy => ?_⟩
  have hQx : (Qp x : ℝ) ≤ x := hX0 x (le_of_max_le_left hx)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_of_max_le_right hx
  have hterm : ∀ q ∈ Icc 1 (Qp x), ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      ∫ β in (-((Qp x : ℝ) / ((q : ℝ) * (x : ℝ))))..((Qp x : ℝ) / ((q : ℝ) * (x : ℝ))),
        ‖mcoef (primorial y) q * Kf x β‖ ^ 4 ≤
      (x : ℝ) ^ 3 * (if q ∣ primorial y ∨ ¬ Squarefree q then (0 : ℝ)
        else 1 / (Nat.totient q : ℝ) ^ 3) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    by_cases h1 : q ∣ primorial y ∨ ¬ Squarefree q
    · rw [majint_coef_zero _ _ h1]
      simp [h1]
    · simp only [h1, ite_false]
      have hnd : ¬ q ∣ primorial y := fun h => h1 (Or.inl h)
      have hsq : Squarefree q := by by_contra h; exact h1 (Or.inr h)
      have hq2 : 2 ≤ q := by
        by_contra h
        have : q = 1 := by omega
        exact hnd (this ▸ one_dvd _)
      have hphi : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      set δ := (Qp x : ℝ) / ((q : ℝ) * (x : ℝ)) with hδ
      have hδ0 : 0 ≤ δ := by positivity
      have hδ1 : δ ≤ 1 / 2 := by
        rw [hδ, div_le_iff₀ (by positivity)]
        nlinarith
      have hint : ∫ β in (-δ)..δ, ‖mcoef (primorial y) q * Kf x β‖ ^ 4 ≤
          (1 / (Nat.totient q : ℝ)) ^ 4 * (x : ℝ) ^ 3 := by
        have : ∀ β, ‖mcoef (primorial y) q * Kf x β‖ ^ 4 =
            (1 / (Nat.totient q : ℝ)) ^ 4 * ‖Kf x β‖ ^ 4 := by
          intro β
          rw [norm_mul, majint_coef_norm _ _ hnd hsq, mul_pow]
        simp only [this, intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (majint_Kf_arc x δ hδ0 hδ1) (by positivity)
      calc _ ≤ ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
            (1 / (Nat.totient q : ℝ)) ^ 4 * (x : ℝ) ^ 3 := Finset.sum_le_sum (fun a _ => hint)
        _ = (((range (q + 1)).filter (fun a => Nat.Coprime a q)).card : ℝ) *
            ((1 / (Nat.totient q : ℝ)) ^ 4 * (x : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.totient q : ℝ) * ((1 / (Nat.totient q : ℝ)) ^ 4 * (x : ℝ) ^ 3) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast majint_card q hq2
        _ = (x : ℝ) ^ 3 * (1 / (Nat.totient q : ℝ) ^ 3) := by
          field_simp
  calc _ ≤ ∑ q ∈ Icc 1 (Qp x), (x : ℝ) ^ 3 * (if q ∣ primorial y ∨ ¬ Squarefree q then (0 : ℝ)
        else 1 / (Nat.totient q : ℝ) ^ 3) := Finset.sum_le_sum hterm
    _ = (x : ℝ) ^ 3 * ∑ q ∈ Icc 1 (Qp x), (if q ∣ primorial y ∨ ¬ Squarefree q then (0 : ℝ)
        else 1 / (Nat.totient q : ℝ) ^ 3) := by rw [Finset.mul_sum]
    _ ≤ (x : ℝ) ^ 3 * (C / (y : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hnt y hy (Qp x)) (by positivity)
    _ = C * (x : ℝ) ^ 3 / (y : ℝ) ^ 2 := by ring

lemma arc_split (F : ℝ → ℂ) (hF : Continuous F) (Q : ℕ) (δ : ℕ → ℝ) (hδ : ∀ q, 0 ≤ δ q)
    (M : ℝ) (hM : 0 ≤ M)
    (hminor : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧ |α - (a : ℝ) / (q : ℝ)| ≤ δ q) →
      ‖F α‖ ≤ M) :
    ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 4 ≤
      M ^ 2 * (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2) +
        ∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ β in (-(δ q))..(δ q), ‖F ((a : ℝ) / (q : ℝ) + β)‖ ^ 4 := by
  classical
  set G : ℝ → ℝ := fun α => ‖F α‖ ^ 4 with hGdef
  have hGc : Continuous G := hF.norm.pow 4
  have hG0 : ∀ x, 0 ≤ G x := fun x => by positivity
  set E : ℕ → ℕ → Set ℝ := fun q a => Set.Icc ((a:ℝ)/q - δ q) ((a:ℝ)/q + δ q) with hEdef
  have hEm : ∀ q a, MeasurableSet (E q a) := fun q a => measurableSet_Icc
  have hint : ∀ q a, IntervalIntegrable ((E q a).indicator G) MeasureTheory.volume 0 1 := by
    intro q a
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hGc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (hEm q a)
  have hI0 : ∀ q a α, 0 ≤ (E q a).indicator G α := fun q a α => Set.indicator_nonneg (fun x _ => hG0 x) α
  have hpt : ∀ α ∈ Set.Icc (0:ℝ) 1, G α ≤ M ^ 2 * ‖F α‖ ^ 2 + ∑ q ∈ Icc 1 Q,
      ∑ a ∈ (range (q+1)).filter (fun a => Nat.Coprime a q), (E q a).indicator G α := by
    intro α hα
    have hs : ∀ q, 0 ≤ ∑ a ∈ (range (q+1)).filter (fun a => Nat.Coprime a q), (E q a).indicator G α :=
      fun q => Finset.sum_nonneg (fun a _ => hI0 q a α)
    by_cases h : ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧ |α - (a : ℝ) / (q : ℝ)| ≤ δ q
    · obtain ⟨q, a, hq1, hqQ, haq, hco, hab⟩ := h
      have hmem : α ∈ E q a := by
        rw [abs_sub_le_iff] at hab
        simp only [hEdef, Set.mem_Icc]
        constructor <;> linarith
      have ha : a ∈ (range (q+1)).filter (fun a => Nat.Coprime a q) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hco⟩
      have h1 := Finset.single_le_sum (f := fun a' => (E q a').indicator G α)
        (fun i _ => hI0 q i α) ha
      have h2 := Finset.single_le_sum (f := fun q' => ∑ a ∈ (range (q'+1)).filter
        (fun a => Nat.Coprime a q'), (E q' a).indicator G α) (fun i _ => hs i)
        (show q ∈ Icc 1 Q by simp only [Finset.mem_Icc]; omega)
      simp only [Set.indicator_of_mem hmem] at h1
      have : 0 ≤ M ^ 2 * ‖F α‖ ^ 2 := by positivity
      linarith
    · have hb := hminor α hα h
      have hn0 := norm_nonneg (F α)
      have h2 : ‖F α‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hn0 hb 2
      have hss : 0 ≤ ∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q+1)).filter (fun a => Nat.Coprime a q),
          (E q a).indicator G α := Finset.sum_nonneg (fun q _ => hs q)
      calc G α = ‖F α‖ ^ 2 * ‖F α‖ ^ 2 := by simp only [hGdef]; ring
        _ ≤ M ^ 2 * ‖F α‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ _ := le_add_of_nonneg_right hss
  have hind : ∀ q a, ∫ α in (0:ℝ)..1, (E q a).indicator G α ≤
      ∫ β in (-(δ q))..(δ q), ‖F ((a:ℝ)/q + β)‖ ^ 4 := by
    intro q a
    rw [intervalIntegral.integral_comp_add_left (fun α => ‖F α‖ ^ 4) ((a:ℝ)/q)]
    rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le (by linarith [hδ q])]
    rw [MeasureTheory.setIntegral_indicator (hEm q a)]
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
    apply MeasureTheory.setIntegral_mono_set
    · exact hGc.integrableOn_Icc
    · exact Filter.Eventually.of_forall (fun x => hG0 x)
    · refine Filter.Eventually.of_forall (fun x hx => ?_)
      have hx2 := hx.2
      simp only [hEdef, Set.mem_Icc] at hx2
      simp only [Set.mem_Icc]
      constructor <;> linarith [hx2.1, hx2.2]
  have hF2 : IntervalIntegrable (fun α => ‖F α‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hF.norm.pow 2).intervalIntegrable 0 1
  have hS : IntervalIntegrable (fun α => ∑ q ∈ Icc 1 Q,
      ∑ a ∈ (range (q+1)).filter (fun a => Nat.Coprime a q), (E q a).indicator G α)
      MeasureTheory.volume 0 1 :=
    majint_ii_sum _ _ (fun q _ => majint_ii_sum _ _ (fun a _ => hint q a))
  calc ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 4 = ∫ α in (0 : ℝ)..1, G α := rfl
    _ ≤ ∫ α in (0 : ℝ)..1, (M ^ 2 * ‖F α‖ ^ 2 + ∑ q ∈ Icc 1 Q,
      ∑ a ∈ (range (q+1)).filter (fun a => Nat.Coprime a q), (E q a).indicator G α) :=
        intervalIntegral.integral_mono_on zero_le_one (hGc.intervalIntegrable 0 1)
          (hF2.const_mul _ |>.add hS) hpt
    _ = M ^ 2 * (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2) + ∑ q ∈ Icc 1 Q,
      ∑ a ∈ (range (q+1)).filter (fun a => Nat.Coprime a q),
        ∫ α in (0 : ℝ)..1, (E q a).indicator G α := by
        rw [intervalIntegral.integral_add (hF2.const_mul _) hS, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun q _ => majint_ii_sum _ _ (fun a _ => hint q a))]
        congr 1
        refine Finset.sum_congr rfl (fun q _ => ?_)
        exact intervalIntegral.integral_finsetSum (fun a _ => hint q a)
    _ ≤ _ := by
        gcongr with q _ a _
        exact hind q a

-- @@ circle

lemma circle_primorial_ge (n : ℕ) (hn : 2 ≤ n) : n ≤ primorial n := by
  by_cases h3 : n ≤ 3
  · interval_cases n <;> decide
  · rw [not_le] at h3
    obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
    have hpn : p ≤ n := by omega
    have hpne : (2 : ℕ) ≠ p := by omega
    have hsub : ({2, p} : Finset ℕ) ⊆ (range (n + 1)).filter Nat.Prime := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, hp⟩
    have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hsub
    rw [Finset.prod_pair hpne] at hdvd
    have h2p : 2 * p ≤ primorial n := Nat.le_of_dvd (primorial_pos n) hdvd
    omega

lemma circle_pow4 (u k E : ℝ) (hu : 0 ≤ u) (hk : 0 ≤ k) (hE : 0 ≤ E) (h : u ≤ k + E) :
    u ^ 4 ≤ 8 * (k ^ 4 + E ^ 4) := by
  have h1 : u ^ 4 ≤ (k + E) ^ 4 := pow_le_pow_left₀ hu h 4
  have h2 : 0 ≤ (k - E) ^ 2 * (7 * k ^ 2 + 10 * k * E + 7 * E ^ 2) := by positivity
  nlinarith [h1, h2]

lemma circle_Q_le (x : ℕ) (hx : 8 ≤ x) :
    1 ≤ Qp x ∧ ((Qp x : ℕ) : ℝ) ≤ (4 * Real.log (x : ℝ)) ^ 22 := by
  have hk1 : 0 < Nat.log 2 (x + 2) := Nat.log_pos (by norm_num) (by omega)
  refine ⟨Nat.one_le_iff_ne_zero.mpr (pow_pos hk1 22).ne', ?_⟩
  have hpow : 2 ^ Nat.log 2 (x + 2) ≤ x + 2 := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 (x + 2) ≤ (x : ℝ) + 2 := by exact_mod_cast hpow
  have hx8 : (8 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog1 : ((Nat.log 2 (x + 2) : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((x : ℝ) + 2) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  have hlog2 : Real.log ((x : ℝ) + 2) ≤ 2 * Real.log (x : ℝ) := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [show ((x : ℝ) ^ (2 : ℝ)) = (x : ℝ) ^ 2 by norm_cast]
    nlinarith
  have hL0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
  have hk0 : (0 : ℝ) ≤ ((Nat.log 2 (x + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hl2 := Real.log_two_gt_d9
  have hk : ((Nat.log 2 (x + 2) : ℕ) : ℝ) ≤ 4 * Real.log (x : ℝ) := by nlinarith
  unfold Qp
  push_cast
  exact pow_le_pow_left₀ hk0 hk 22

lemma circle_bigpow (L Q : ℝ) (hL : 2 ≤ L) (hQ0 : 0 ≤ Q) (hQ : Q ≤ (4 * L) ^ 22) :
    32 * Q ^ 3 ≤ L ^ 395 := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  calc 32 * Q ^ 3 ≤ 32 * ((4 * L) ^ 22) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0 hQ 3) (by norm_num)
    _ = 2 ^ 137 * L ^ 66 := by ring
    _ ≤ L ^ 137 * L ^ 66 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 137) (pow_nonneg hL0 66)
    _ = L ^ 203 := by ring
    _ ≤ L ^ 395 := pow_le_pow_right₀ hL1 (by norm_num)

lemma circle_err (Q x L : ℝ) (hQ1 : 1 ≤ Q) (hx : 0 < x) (hL : 2 ≤ L) (hQL : Q ≤ (4 * L) ^ 22) :
    Q * (Q + 1) * (16 * (Q / x) * (x / L ^ 100) ^ 4) ≤ x ^ 3 / L ^ 5 := by
  have hL0 : 0 < L := by linarith
  have hb := circle_bigpow L Q hL (by linarith) hQL
  have hQQ : 16 * (Q * (Q + 1) * Q) ≤ 32 * Q ^ 3 := by
    have := mul_le_mul_of_nonneg_left (show Q + 1 ≤ 2 * Q by linarith) (sq_nonneg Q)
    nlinarith
  have heq : Q * (Q + 1) * (16 * (Q / x) * (x / L ^ 100) ^ 4) =
      (16 * (Q * (Q + 1) * Q)) * (x ^ 3 / L ^ 400) := by
    field_simp
  have hs : x ^ 3 / L ^ 5 = L ^ 395 * (x ^ 3 / L ^ 400) := by
    rw [show L ^ 400 = L ^ 395 * L ^ 5 by ring]
    field_simp
  rw [heq, hs]
  exact mul_le_mul_of_nonneg_right (le_trans hQQ hb) (by positivity)

lemma circle_sr (y L x : ℝ) (hy : 2 ≤ y) (hyL : y ≤ 2 * L) (hx : 0 ≤ x) :
    x ^ 3 / L ^ 5 ≤ 4 * (x ^ 3 / y ^ 2) := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hL0 : 0 < L := by linarith
  have h5 : y ^ 5 ≤ (2 * L) ^ 5 := pow_le_pow_left₀ hy0 hyL 5
  have h3 : (2 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy 3
  have h23 := mul_le_mul_of_nonneg_left h3 (sq_nonneg y)
  have hyy : y ^ 2 ≤ 4 * L ^ 5 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  rw [show 4 * (x ^ 3 / y ^ 2) * L ^ 5 = x ^ 3 * (4 * L ^ 5) / y ^ 2 by ring]
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hyy (by positivity)

lemma circle_prefix : ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → ∀ y : ℕ, 2 ≤ y →
    ((primorial y : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) →
    ∫ α in (0 : ℝ)..1, ‖expo x (A (primorial y) x) α‖ ^ 4 ≤ C * (x : ℝ) ^ 3 / (y : ℝ) ^ 2 := by
  obtain ⟨Cd, hCd, hdiag⟩ := diag_A
  obtain ⟨X1, hX1⟩ := minor_sup
  obtain ⟨X2, hX2⟩ := major_approx
  obtain ⟨Cm, hCm, X3, hX3⟩ := major_integral
  refine ⟨4 * (4 * Cd + 1) + 8 * Cm, by positivity, max (max X1 X2) (max X3 8), ?_⟩
  intro x hx y hy hP
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx8n : 8 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx8 : (8 : ℝ) ≤ x := by exact_mod_cast hx8n
  have hx0 : (0 : ℝ) < x := by linarith
  have hL2 : 2 ≤ Real.log (x : ℝ) := by
    have h1 : Real.log 8 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hx8
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  obtain ⟨hQ1, hQL⟩ := circle_Q_le x hx8n
  have hyP : (y : ℝ) ≤ ((primorial y : ℕ) : ℝ) := by exact_mod_cast circle_primorial_ge y hy
  have hV1 : 1 ≤ primorial y := primorial_pos y
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  set L := Real.log (x : ℝ) with hL
  have hL0 : 0 < L := by linarith
  have hyL : (y : ℝ) ≤ 2 * L := le_trans hyP hP
  set V := primorial y with hV
  have hFc : Continuous (expo x (A V x)) := by
    unfold expo eF
    fun_prop
  set F : ℝ → ℂ := expo x (A V x) with hF
  set Q := Qp x with hQ
  have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  set M : ℝ := 2 * (x : ℝ) / L ^ 3 with hM
  have hsplit := arc_split F hFc Q (fun q => (Q : ℝ) / ((q : ℝ) * (x : ℝ)))
    (fun q => by positivity) M (by positivity)
    (fun α hα hn => hX1 x hx1 V hV1 hP α hα hn)
  clear_value M
  -- minor part
  set s : ℝ := (x : ℝ) ^ 3 / L ^ 5 with hs
  set r : ℝ := (x : ℝ) ^ 3 / (y : ℝ) ^ 2 with hr
  clear_value s r
  have hminorT : M ^ 2 * (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2) ≤ 4 * Cd * s := by
    rw [parseval x (A V x)]
    have hdg := hdiag x V (by omega) hV1 hP
    calc M ^ 2 * ∑ k ∈ range (x + 1), (A V x k) ^ 2 ≤ M ^ 2 * (Cd * (x : ℝ) * L) :=
          mul_le_mul_of_nonneg_left hdg (by positivity)
      _ = 4 * Cd * s := by
          simp only [hM, hs]
          field_simp
          ring
  -- major part
  set E : ℝ := (x : ℝ) / L ^ 100 with hE
  have hE0 : 0 ≤ E := by positivity
  clear_value E
  set T : ℝ := 16 * ((Q : ℝ) / (x : ℝ)) * E ^ 4 with hT
  have hT0 : 0 ≤ T := by positivity
  clear_value T
  have hmaj : ∀ q ∈ Icc 1 Q, ∀ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      (∫ β in (-((Q : ℝ) / ((q : ℝ) * (x : ℝ))))..((Q : ℝ) / ((q : ℝ) * (x : ℝ))),
        ‖F ((a : ℝ) / (q : ℝ) + β)‖ ^ 4) ≤
      8 * (∫ β in (-((Q : ℝ) / ((q : ℝ) * (x : ℝ))))..((Q : ℝ) / ((q : ℝ) * (x : ℝ))),
        ‖mcoef V q * Kf x β‖ ^ 4) + T := by
    intro q hq a ha
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_filter] at ha
    have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
    set δ : ℝ := (Q : ℝ) / ((q : ℝ) * (x : ℝ)) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hδQ : δ ≤ (Q : ℝ) / (x : ℝ) := by
      rw [hδ]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hx0
      have := mul_le_mul_of_nonneg_right hq1R hx0.le
      linarith
    have hKc : Continuous fun β => 8 * ‖mcoef V q * Kf x β‖ ^ 4 := by
      simp only [Kf, eF]
      fun_prop
    have hFc' : Continuous fun β : ℝ => ‖F ((a : ℝ) / (q : ℝ) + β)‖ ^ 4 := by
      rw [hF]; unfold expo eF; fun_prop
    have hG : Continuous fun β => 8 * ‖mcoef V q * Kf x β‖ ^ 4 + 8 * E ^ 4 := by
      unfold Kf eF; fun_prop
    have hpt : ∀ β ∈ Set.Icc (-δ) δ,
        ‖F ((a : ℝ) / (q : ℝ) + β)‖ ^ 4 ≤ 8 * ‖mcoef V q * Kf x β‖ ^ 4 + 8 * E ^ 4 := by
      intro β hβ
      have hb : |β| ≤ δ := abs_le.mpr ⟨hβ.1, hβ.2⟩
      have h1 := hX2 x hx2 y hy hP q a hq.1 hq.2 ha.2 β hb
      rw [← hE] at h1
      have h2 := norm_sub_norm_le (F ((a : ℝ) / (q : ℝ) + β)) (mcoef V q * Kf x β)
      have h3 := circle_pow4 ‖F ((a : ℝ) / (q : ℝ) + β)‖ ‖mcoef V q * Kf x β‖ E
        (norm_nonneg _) (norm_nonneg _) hE0 (by linarith)
      linarith
    calc (∫ β in (-δ)..δ, ‖F ((a : ℝ) / (q : ℝ) + β)‖ ^ 4)
        ≤ ∫ β in (-δ)..δ, (8 * ‖mcoef V q * Kf x β‖ ^ 4 + 8 * E ^ 4) :=
          intervalIntegral.integral_mono_on (by linarith) (hFc'.intervalIntegrable _ _)
            (hG.intervalIntegrable _ _)
            hpt
      _ = 8 * (∫ β in (-δ)..δ, ‖mcoef V q * Kf x β‖ ^ 4) + 2 * δ * (8 * E ^ 4) := by
          rw [intervalIntegral.integral_add (hKc.intervalIntegrable _ _)
            intervalIntegrable_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ 8 * (∫ β in (-δ)..δ, ‖mcoef V q * Kf x β‖ ^ 4) + T := by
          have : 2 * δ * (8 * E ^ 4) ≤ 2 * ((Q : ℝ) / (x : ℝ)) * (8 * E ^ 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          rw [hT]; linarith
  have hsum1 := Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (hmaj q hq))
  rw [show (∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      (8 * (∫ β in (-((Q : ℝ) / ((q : ℝ) * (x : ℝ))))..((Q : ℝ) / ((q : ℝ) * (x : ℝ))),
        ‖mcoef V q * Kf x β‖ ^ 4) + T)) =
      8 * (∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
        ∫ β in (-((Q : ℝ) / ((q : ℝ) * (x : ℝ))))..((Q : ℝ) / ((q : ℝ) * (x : ℝ))),
          ‖mcoef V q * Kf x β‖ ^ 4) +
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q), T by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]] at hsum1
  have hmi := hX3 x hx3 y hy
  have hTsum : ∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q), T ≤
      (Q : ℝ) * ((Q : ℝ) + 1) * T := by
    have hin : ∀ q ∈ Icc 1 Q,
        ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q), T ≤ ((Q : ℝ) + 1) * T := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hT0
      have hc := Finset.card_filter_le (range (q + 1)) (fun a => Nat.Coprime a q)
      rw [Finset.card_range] at hc
      have : (((range (q + 1)).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ (q : ℝ) + 1 := by
        exact_mod_cast hc
      have : (q : ℝ) ≤ Q := by exact_mod_cast hq.2
      linarith
    calc _ ≤ ∑ q ∈ Icc 1 Q, ((Q : ℝ) + 1) * T := Finset.sum_le_sum hin
      _ = (Q : ℝ) * ((Q : ℝ) + 1) * T := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [Nat.add_sub_cancel]
          ring
  have herr : (Q : ℝ) * ((Q : ℝ) + 1) * T ≤ s := by
    rw [hT, hE, hs]
    exact circle_err (Q : ℝ) (x : ℝ) L hQ1R hx0 hL2 hQL
  have hsr : s ≤ 4 * r := by
    rw [hs, hr]
    exact circle_sr (y : ℝ) L (x : ℝ) hy2 hyL hx0.le
  have hmi' : (∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      ∫ β in (-((Q : ℝ) / ((q : ℝ) * (x : ℝ))))..((Q : ℝ) / ((q : ℝ) * (x : ℝ))),
        ‖mcoef V q * Kf x β‖ ^ 4) ≤ Cm * r := by
    rw [hr, ← mul_div_assoc]; exact hmi
  rw [mul_div_assoc, ← hr]
  have hCs := mul_le_mul_of_nonneg_left hsr hCd.le
  linarith [hsplit, hminorT, hsum1, hTsum, herr, hmi']

-- @@ initseg

lemma initseg_w_bd (t x : ℕ) (ht1 : 1 ≤ t) (htx : t ≤ x) : 0 ≤ w t ∧ w t ≤ Real.log (x : ℝ) := by
  have hx0 : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  unfold w
  split_ifs
  · refine ⟨Real.log_natCast_nonneg t, ?_⟩
    have : (0 : ℝ) < t := by exact_mod_cast ht1
    exact Real.log_le_log this (by exact_mod_cast htx)
  · exact ⟨le_refl 0, hx0⟩

lemma initseg_kap_bd (V : ℕ) (hV : 1 ≤ V) : 0 ≤ kap V ∧ kap V ≤ (V : ℝ) := by
  have hphi : 1 ≤ Nat.totient V := Nat.totient_pos.2 (by omega)
  have hphi' : (1 : ℝ) ≤ (Nat.totient V : ℝ) := by exact_mod_cast hphi
  unfold kap
  refine ⟨by positivity, ?_⟩
  exact div_le_self (Nat.cast_nonneg _) hphi'

lemma initseg_A_abs (V x t : ℕ) (L : ℝ) (hV : 1 ≤ V) (hx : Real.log (x : ℝ) ≤ L)
    (hVL : (V : ℝ) ≤ L) : |A V x t| ≤ L := by
  have hk := initseg_kap_bd V hV
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  unfold A
  split_ifs with h1 h2
  · have hw := initseg_w_bd t x h1.1 h1.2
    rw [abs_sub_le_iff]
    constructor <;> linarith [hw.1, hw.2, hk.1, hk.2]
  · have hw := initseg_w_bd t x h1.1 h1.2
    rw [sub_zero, abs_of_nonneg hw.1]
    linarith [hw.2]
  · rw [abs_zero]; linarith

lemma initseg_trivial (V x : ℕ) (L : ℝ) (hA : ∀ t, |A V x t| ≤ L) :
    ∫ α in (0 : ℝ)..1, ‖expo x (A V x) α‖ ^ 4 ≤ ((x : ℝ) + 1) ^ 3 * L ^ 4 := by
  have hL : 0 ≤ L := le_trans (abs_nonneg _) (hA 0)
  have h1 : ∑ k ∈ range (x + 1), |A V x k| ≤ ((x : ℝ) + 1) * L := by
    calc ∑ k ∈ range (x + 1), |A V x k| ≤ ∑ k ∈ range (x + 1), L :=
          Finset.sum_le_sum (fun k _ => hA k)
      _ = ((x : ℝ) + 1) * L := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h2 : ∑ k ∈ range (x + 1), (A V x k) ^ 2 ≤ ((x : ℝ) + 1) * L ^ 2 := by
    calc ∑ k ∈ range (x + 1), (A V x k) ^ 2 ≤ ∑ k ∈ range (x + 1), L ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hA k) 2
      _ = ((x : ℝ) + 1) * L ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h0 : 0 ≤ ∑ k ∈ range (x + 1), |A V x k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have h3 : (∑ k ∈ range (x + 1), |A V x k|) ^ 2 ≤ (((x : ℝ) + 1) * L) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  have h4 : 0 ≤ ∑ k ∈ range (x + 1), (A V x k) ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  calc _ ≤ _ := fourth_trivial x (A V x)
    _ ≤ (((x : ℝ) + 1) * L) ^ 2 * (((x : ℝ) + 1) * L ^ 2) :=
        mul_le_mul h3 h2 h4 (sq_nonneg _)
    _ = ((x : ℝ) + 1) ^ 3 * L ^ 4 := by ring

lemma initseg_y_lt (y : ℕ) (hy : 2 ≤ y) : y < 2 * primorial y := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (y / 2) (by omega)
  have hpy : p ≤ y := by omega
  have hdvd : p ∣ primorial y := by
    unfold primorial
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp⟩
  have := Nat.le_of_dvd (primorial_pos y) hdvd
  omega


lemma prefix_fourth : ∃ C : ℝ, 0 < C ∧ ∀ (h z : ℝ) (x : ℕ), 16 ≤ h → 2 ≤ z →
    ((primorial ⌊z⌋₊ : ℕ) : ℝ) ≤ Real.log h → x ≤ ⌊h⌋₊ →
    ∫ α in (0 : ℝ)..1, ‖expo x (A (primorial ⌊z⌋₊) x) α‖ ^ 4 ≤ C * h ^ 3 / z ^ 2 := by
  obtain ⟨C1, hC1, X0, hcirc⟩ := circle_prefix
  set D : ℝ := 8 + (X0 : ℝ) ^ 3 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨4 * C1 + 65536 * D, by positivity, ?_⟩
  intro h z x hh hz hVh hxh
  set y := ⌊z⌋₊ with hy
  set V := primorial y with hVdef
  have hy2 : 2 ≤ y := Nat.le_floor (by exact_mod_cast hz)
  have hzy : z < (y : ℝ) + 1 := Nat.lt_floor_add_one z
  have hy2r : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
  have hz2y : z ≤ 2 * (y : ℝ) := by linarith
  have hyV : (y : ℝ) < 2 * (V : ℝ) := by exact_mod_cast initseg_y_lt y hy2
  have hz4 : z ≤ 4 * Real.log h := by linarith
  have hV1 : 1 ≤ V := primorial_pos y
  have hh0 : 0 < h := by linarith
  have hlog0 : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hxr : (x : ℝ) ≤ h := le_trans (Nat.cast_le.2 hxh) (Nat.floor_le hh0.le)
  have hz0 : 0 < z := by linarith
  have hlogx : Real.log (x : ℝ) ≤ Real.log h := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact hlog0
    · exact Real.log_le_log (by exact_mod_cast h0) hxr
  have hR : 0 ≤ (4 * C1 + 65536 * D) * h ^ 3 / z ^ 2 := by positivity
  by_cases hc : X0 ≤ x ∧ h ≤ (x : ℝ) ^ 2
  · have hx1 : (1 : ℝ) ≤ x := by nlinarith
    have hV2 : (V : ℝ) ≤ 2 * Real.log (x : ℝ) := by
      have : Real.log h ≤ Real.log ((x : ℝ) ^ 2) := Real.log_le_log hh0 hc.2
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hci := hcirc x hc.1 y hy2 hV2
    have hstep : C1 * (x : ℝ) ^ 3 / (y : ℝ) ^ 2 ≤ 4 * C1 * h ^ 3 / z ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hx3 : (x : ℝ) ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ (by positivity) hxr 3
      have hzz : z ^ 2 ≤ 4 * (y : ℝ) ^ 2 := by nlinarith
      have e1 : C1 * (x : ℝ) ^ 3 * z ^ 2 ≤ C1 * h ^ 3 * (4 * (y : ℝ) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hx3 hC1.le) hzz (by positivity) (by positivity)
      linarith
    have hm : 4 * C1 * h ^ 3 / z ^ 2 ≤ (4 * C1 + 65536 * D) * h ^ 3 / z ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ 65536 * D * h ^ 3 := by positivity
      nlinarith
    linarith
  · have hA : ∀ t, |A V x t| ≤ Real.log h := fun t => initseg_A_abs V x t _ hV1 hlogx hVh
    have htr := initseg_trivial V x (Real.log h) hA
    set r := Real.sqrt h with hr
    set q := Real.sqrt r with hq
    have hr0 : 0 ≤ r := Real.sqrt_nonneg h
    have hrr : r ^ 2 = h := Real.sq_sqrt hh0.le
    have hqq : q ^ 2 = r := Real.sq_sqrt hr0
    have hr4 : (4 : ℝ) ≤ r := by
      rw [hr, show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hh
    have hq0 : 0 < q := by
      rw [hq]; exact Real.sqrt_pos.2 (by linarith)
    have hxD : ((x : ℝ) + 1) ^ 3 ≤ D * r ^ 3 := by
      rcases not_and_or.1 hc with h1 | h1
      · have hx' : (x : ℝ) + 1 ≤ X0 := by
          have : x + 1 ≤ X0 := by omega
          exact_mod_cast this
        have e1 : ((x : ℝ) + 1) ^ 3 ≤ (X0 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hx' 3
        have e2 : (1 : ℝ) ≤ r ^ 3 := one_le_pow₀ (by linarith)
        have e3 : (X0 : ℝ) ^ 3 ≤ (X0 : ℝ) ^ 3 * r ^ 3 := by
          nlinarith [pow_nonneg (Nat.cast_nonneg X0 : (0 : ℝ) ≤ X0) 3]
        have e4 : 0 ≤ 8 * r ^ 3 := by positivity
        rw [hD]; nlinarith
      · have h1 : h > (x : ℝ) ^ 2 := lt_of_not_ge h1
        have hxr2 : (x : ℝ) < r := by
          rw [hr]; exact Real.lt_sqrt (Nat.cast_nonneg x) |>.2 h1
        have e1 : (x : ℝ) + 1 ≤ 2 * r := by linarith
        have e2 : ((x : ℝ) + 1) ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ (by positivity) e1 3
        have e3 : 0 ≤ (X0 : ℝ) ^ 3 * r ^ 3 := by positivity
        rw [hD]; nlinarith
    have hlq : Real.log h ≤ 4 * q := by
      have hh4 : h = q ^ 4 := by rw [← hrr, ← hqq]; ring
      rw [hh4, Real.log_pow]
      have := Real.log_le_sub_one_of_pos hq0
      push_cast; linarith
    have hl6 : (Real.log h) ^ 6 ≤ 4096 * r ^ 3 := by
      have := pow_le_pow_left₀ hlog0 hlq 6
      have e : (4 * q) ^ 6 = 4096 * r ^ 3 := by rw [← hqq]; ring
      linarith
    have hzz : z ^ 2 ≤ 16 * (Real.log h) ^ 2 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    have hI0 : 0 ≤ ∫ α in (0 : ℝ)..1, ‖expo x (A V x) α‖ ^ 4 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
    have s1 : (∫ α in (0 : ℝ)..1, ‖expo x (A V x) α‖ ^ 4) ≤ D * r ^ 3 * (Real.log h) ^ 4 := by
      have := mul_le_mul_of_nonneg_right hxD (pow_nonneg hlog0 4)
      linarith
    have s2 : (∫ α in (0 : ℝ)..1, ‖expo x (A V x) α‖ ^ 4) * z ^ 2 ≤
        D * r ^ 3 * (Real.log h) ^ 4 * (16 * (Real.log h) ^ 2) :=
      mul_le_mul s1 hzz (sq_nonneg _) (by positivity)
    have s3 : D * r ^ 3 * (Real.log h) ^ 4 * (16 * (Real.log h) ^ 2) =
        16 * D * r ^ 3 * (Real.log h) ^ 6 := by ring
    have s4 : 16 * D * r ^ 3 * (Real.log h) ^ 6 ≤ 16 * D * r ^ 3 * (4096 * r ^ 3) :=
      mul_le_mul_of_nonneg_left hl6 (by positivity)
    have s5 : 16 * D * r ^ 3 * (4096 * r ^ 3) = 65536 * D * h ^ 3 := by rw [← hrr]; ring
    have s6 : 0 ≤ 4 * C1 * h ^ 3 := by positivity
    have s7 : (4 * C1 + 65536 * D) * h ^ 3 = 4 * C1 * h ^ 3 + 65536 * D * h ^ 3 := by ring
    rw [s7]
    linarith

lemma energy_interval : ∃ C : ℝ, 0 < C ∧ ∀ (h z : ℝ), 16 ≤ h → 2 ≤ z →
    ((primorial ⌊z⌋₊ : ℕ) : ℝ) ≤ Real.log h → ∀ x1 x2 : ℕ, x1 ≤ x2 → x2 ≤ ⌊h⌋₊ →
    ∑ d ∈ Icc 1 ⌊h⌋₊,
        (corr ⌊h⌋₊ (fun t => A (primorial ⌊z⌋₊) x2 t - A (primorial ⌊z⌋₊) x1 t) d) ^ 2 ≤
      C * h ^ 3 / z ^ 2 := by
  obtain ⟨C, hC, hpf⟩ := prefix_fourth
  refine ⟨8 * C, by positivity, ?_⟩
  intro h z hh hz hVh x1 x2 hx12 hx2
  set H := ⌊h⌋₊ with hH
  set V := primorial ⌊z⌋₊ with hV
  have ha : ∀ t, H < t → (fun t => A V x2 t - A V x1 t) t = 0 := by
    intro t ht
    have e2 : A V x2 t = 0 := by unfold A; simp only [ite_eq_right_iff]; intro hc; omega
    have e1 : A V x1 t = 0 := by unfold A; simp only [ite_eq_right_iff]; intro hc; omega
    simp only [e1, e2, sub_zero]
  have hE := energy_le_integral H (fun t => A V x2 t - A V x1 t) ha
  have hS := fourth_sub H (A V x2) (A V x1)
  rw [expo_prefix V x2 H hx2, expo_prefix V x1 H (le_trans hx12 hx2)] at hS
  have p2 := hpf h z x2 hh hz hVh hx2
  have p1 := hpf h z x1 hh hz hVh (le_trans hx12 hx2)
  rw [← hV] at p1 p2
  have e : 8 * C * h ^ 3 / z ^ 2 = 8 * (C * h ^ 3 / z ^ 2) := by ring
  rw [e]
  linarith

end KcSPC
