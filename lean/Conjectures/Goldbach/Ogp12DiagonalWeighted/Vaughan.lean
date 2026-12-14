import Conjectures.Goldbach.Ogp12DiagonalWeighted.Weights

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ArithmeticFunction
noncomputable section

def largePart (V : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if V < d then f d else 0, by simp⟩

def smallPart (V : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ≤ V then f d else 0, by simp⟩

lemma conv_large (V : ℕ) (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (largePart V f * g) n = ∑ d ∈ n.divisors with V < d, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => largePart V f a * g b), sum_filter]
  exact sum_congr rfl fun d _ => by by_cases h : V < d <;> simp [largePart, h]

lemma conv_small (V : ℕ) (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (smallPart V f * g) n = ∑ d ∈ n.divisors with d ≤ V, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => smallPart V f a * g b), sum_filter]
  exact sum_congr rfl fun d _ => by by_cases h : d ≤ V <;> simp [smallPart, h]

def beta (U n : ℕ) : ℝ := ∑ d ∈ n.divisors with U < d, vonMangoldt d

theorem beta_bounds (U n : ℕ) : 0 ≤ beta U n ∧ beta U n ≤ Real.log n := by
  rw [beta, ← vonMangoldt_sum]
  exact ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg,
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)⟩

theorem beta_zero {n U : ℕ} (hn : n ≤ U) : beta U n = 0 := by
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hd, hlt⟩ := mem_filter.mp hd
  exact ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.dvd_of_mem_divisors hd)).trans hn |>.not_gt hlt).elim

def shortCoeff (U V : ℕ) : ArithmeticFunction ℝ :=
  smallPart U vonMangoldt * smallPart V (moebius : ArithmeticFunction ℝ)

lemma shortCoeff_bound (U V n : ℕ) : |shortCoeff U V n| ≤ Real.log n := by
  rw [shortCoeff, conv_small, ← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset (fun d => d ≤ U) n.divisors)
      (fun _ _ _ => vonMangoldt_nonneg)))
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  apply mul_le_of_le_one_right vonMangoldt_nonneg
  by_cases h : n / d ≤ V
  · change |if n / d ≤ V then (moebius (n / d) : ℝ) else 0| ≤ 1
    rw [ite_eq_left h]
    exact_mod_cast (abs_moebius_le_one (n := n / d))
  · simp [smallPart, h]

lemma shortCoeff_zero {U V n : ℕ} (hn : U * V < n) : shortCoeff U V n = 0 := by
  rw [shortCoeff, conv_small]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hd, hdU⟩ := mem_filter.mp hd
  have h : ¬ n / d ≤ V := fun h => hn.not_ge (calc
    n = d * (n / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
    _ ≤ U * V := Nat.mul_le_mul hdU h)
  simp [smallPart, h]

def typeI (U V n : ℕ) : ℝ :=
  (∑ d ∈ n.divisors with d ≤ V, (moebius d : ℝ) * Real.log (n / d : ℕ)) -
    ∑ d ∈ n.divisors with d ≤ U * V, shortCoeff U V d

def typeII (U V n : ℕ) : ℝ :=
  ∑ b ∈ n.divisors with V < b, (moebius b : ℝ) * beta U (n / b)

lemma large_zeta (V : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (largePart V f * (zeta : ArithmeticFunction ℝ)) n = ∑ d ∈ n.divisors with V < d, f d := by
  rw [coe_mul_zeta_apply, sum_filter]
  rfl

lemma small_zeta (V : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (smallPart V f * (zeta : ArithmeticFunction ℝ)) n = ∑ d ∈ n.divisors with d ≤ V, f d := by
  rw [coe_mul_zeta_apply, sum_filter]
  rfl

lemma switch_large (U V n : ℕ) :
    (∑ m ∈ n.divisors with U < m, vonMangoldt m *
      ∑ d ∈ (n / m).divisors with V < d, (moebius d : ℝ)) = typeII U V n := by
  have he : largePart U vonMangoldt * (largePart V (moebius : ArithmeticFunction ℝ) *
      (zeta : ArithmeticFunction ℝ)) = largePart V (moebius : ArithmeticFunction ℝ) *
      (largePart U vonMangoldt * (zeta : ArithmeticFunction ℝ)) := mul_left_comm _ _ _
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) he
  rw [conv_large, conv_large] at h
  simp only [large_zeta, intCoe_apply] at h
  exact h

lemma switch_small (U V n : ℕ) :
    (∑ d ∈ n.divisors with d ≤ V, (moebius d : ℝ) *
      ∑ m ∈ (n / d).divisors with m ≤ U, vonMangoldt m) =
    ∑ d ∈ n.divisors with d ≤ U * V, shortCoeff U V d := by
  have he : (shortCoeff U V * (zeta : ArithmeticFunction ℝ)) n =
      (smallPart V (moebius : ArithmeticFunction ℝ) *
        (smallPart U vonMangoldt * (zeta : ArithmeticFunction ℝ))) n := by
    rw [shortCoeff, mul_comm (smallPart U _), mul_assoc]
  rw [coe_mul_zeta_apply, conv_small] at he
  refine Eq.trans (b := ∑ d ∈ n.divisors, shortCoeff U V d) ?_ ?_
  · rw [he]
    simp only [small_zeta, intCoe_apply]
  · symm
    refine sum_subset (filter_subset _ _) fun d hd hn => shortCoeff_zero ?_
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hd, h⟩)

private lemma largePart_eq_sub (V : ℕ) (f : ArithmeticFunction ℝ) :
    largePart V f = f - smallPart V f := by
  ext d
  change (if V < d then f d else 0) = f d - (if d ≤ V then f d else 0)
  by_cases h : d ≤ V
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

theorem vaughan {U V n : ℕ} (_hu : 1 ≤ U) (_hv : 1 ≤ V) (hn : U < n) :
    vonMangoldt n = typeI U V n + typeII U V n := by
  let L : ArithmeticFunction ℝ := vonMangoldt
  let M : ArithmeticFunction ℝ := moebius
  let Z : ArithmeticFunction ℝ := zeta
  have hM : M * Z = 1 := coe_moebius_mul_coe_zeta
  have hL : L * Z = ArithmeticFunction.log := vonMangoldt_mul_zeta
  have hid : L = smallPart U L + smallPart V M * ArithmeticFunction.log -
      smallPart V M * (smallPart U L * Z) + largePart U L * (largePart V M * Z) := by
    rw [← hL, largePart_eq_sub U L, largePart_eq_sub V M]
    linear_combination (smallPart U L - L) * hM
  have H := congrArg (fun f : ArithmeticFunction ℝ => f n) hid
  change L n = (smallPart U L n + (smallPart V M * ArithmeticFunction.log) n -
    (smallPart V M * (smallPart U L * Z)) n) + (largePart U L * (largePart V M * Z)) n at H
  have hb : smallPart U L n = 0 := ite_eq_right (by omega)
  rw [hb, zero_add] at H
  rw [conv_small V M ArithmeticFunction.log n, conv_small V M (smallPart U L * Z) n,
    conv_large U L (largePart V M * Z) n] at H
  simp only [Z, small_zeta, large_zeta, L, M, ArithmeticFunction.log_apply, intCoe_apply] at H
  rw [typeI, ← switch_small, ← switch_large]
  exact H

def smallCut (X θ : ℝ) : ℕ := ⌊X ^ (1 / 8 - θ)⌋₊

def largeCut (X : ℝ) : ℕ := ⌊X ^ (5 / 8 : ℝ)⌋₊

def primitivePairs (a b : ℕ) (X : ℝ) (q c : ℕ) : Finset (ℕ × ℤ) :=
  (retained a b X q c).filter fun z =>
    z.1.Coprime z.2.natAbs ∧ Odd (normSq a b z) ∧ (normSq a b z).Coprime (a * b)

def firstSum (a b : ℕ) (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ primitivePairs a b X q c,
    Real.log z.1 * typeI (smallCut X θ) (largeCut X) (normSq a b z)

def secondSum (a b : ℕ) (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ primitivePairs a b X q c,
    Real.log z.1 * typeII (smallCut X θ) (largeCut X) (normSq a b z)

lemma prime_primitive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {z : ℕ × ℤ}
    (hp : z.1.Prime) (hn : (normSq a b z).Prime) :
    z.1.Coprime z.2.natAbs ∧ Odd (normSq a b z) ∧ (normSq a b z).Coprime (a * b) := by
  have hu := hp.two_le
  have h : z.1 < normSq a b z := by rw [normSq_eq]; nlinarith
  have hcop_uv : z.1.Coprime z.2.natAbs := by
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    refine (Nat.not_prime_of_dvd_of_lt ?_ hu h) hn
    rw [normSq_eq]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) a)
      (dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) b)
  have hodd : Odd (normSq a b z) := hn.odd_of_ne_two (by omega)
  have hu2 : 4 ≤ z.1 ^ 2 := by nlinarith
  have hcop_a : (normSq a b z).Coprime a := by
    refine hn.coprime_iff_not_dvd.mpr fun hd => ?_
    have hle : normSq a b z ≤ a := Nat.le_of_dvd ha hd
    rw [normSq_eq] at hle
    nlinarith
  have hv_pos : 0 < z.2.natAbs := by
    by_contra hv0
    have hvz : z.2.natAbs = 0 := by omega
    have hd : z.1 ∣ normSq a b z := by
      rw [normSq_eq, hvz]
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) a
    exact Nat.not_prime_of_dvd_of_lt hd hu h hn
  have hv2 : 1 ≤ z.2.natAbs ^ 2 := by nlinarith
  have hcop_b : (normSq a b z).Coprime b := by
    refine hn.coprime_iff_not_dvd.mpr fun hd => ?_
    have hle : normSq a b z ≤ b := Nat.le_of_dvd hb hd
    rw [normSq_eq] at hle
    nlinarith
  exact ⟨hcop_uv, hodd, hcop_a.mul_right hcop_b⟩

lemma retained_size {a b : ℕ} (ha : 0 < a) {X θ : ℝ} {q c : ℕ} {z : ℕ × ℤ}
    (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hz : z ∈ retained a b X q c) :
    smallCut X θ < normSq a b z := by
  obtain ⟨_, hp, hz'⟩ := mem_filter.mp hz
  have hx0 : 0 < X := by linarith
  have he : X ^ (1 / 8 - θ) ≤ X ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hl : smallCut X θ < z.1 :=
    (Nat.floor_lt (by positivity : 0 ≤ X ^ (1 / 8 - θ))).mpr (he.trans_lt hz')
  rw [normSq_eq]
  nlinarith [hp.two_le]

theorem primitive_split {a b : ℕ} (ha : 0 < a) {X θ : ℝ}
    (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (q c : ℕ) :
    ∑ z ∈ primitivePairs a b X q c, weight a b z =
      firstSum a b X θ q c + secondSum a b X θ q c := by
  have hu : 1 ≤ smallCut X θ :=
    Nat.le_floor (by simpa using Real.one_le_rpow hx (sub_nonneg.mpr hθ'.le))
  have hv : 1 ≤ largeCut X :=
    Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 5 / 8))
  rw [firstSum, secondSum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hr := (mem_filter.mp hz).1
  rw [weight, vonMangoldt_apply_prime (mem_filter.mp hr).2.1,
    vaughan hu hv (retained_size ha hx hθ hr), mul_add]

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
