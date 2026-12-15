import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsTau3Shift

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Core multiplicative arithmetic for the AP main-term Dirichlet series `B_{h, k}(d)` and
strict positivity `0 < c₃ h` (`ScsMainTermCore`).

Provides:
1. Truncated Taylor 3-tuple ring `ScsT3` (`x₀ + x₁ t + (x₂/2) t² mod t³`) with strictly
   submultiplicative norm `t3Norm (t3Mul x y) ≤ t3Norm x * t3Norm y`.
2. `scsApSum`, `scsFqT3 h q`, and Möbius transform `scsBhT3 h d`:
   - `scsFqT3_mul_of_coprime` & `scsBhT3_mul_of_coprime`,
   - `scsFqT3_eq_sum_scsBhT3` (exact Möbius inversion `q * A_k(q, h) = ∑_{d ∣ q} B_{h, k}(d)`),
   - `scsBhT3_prime_pow_eq_zero` (`B_h(p^v) = 0` for all `v ≥ v_p(h) + 2`),
   - Exact prime-power evaluation at `p ∤ h` and `p ∣ h`,
   - `tsum_t3Norm_scsBhT3_le`: `∀ δ > 0, ∃ C_δ > 0, ∀ h ≥ 1, ∑' d, t3Norm (scsBhT3 h d) / d^(5/12) ≤ C_δ * h^δ`.
3. `scsC0`, `scsC1`, `scsC2`, `scsC3` and **`scsC3_pos`**: `∀ h ≥ 1, 0 < scsC3 h`!
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology

theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))

theorem real_prod_le_prod_of_subset_of_one_le {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    {f : ι → ℝ} (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : (1 : ℝ) ≤ ∏ i ∈ t \ s, f i := by
    have := real_prod_le_prod (t \ s) (f := fun _ => (1 : ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun i hi => hf i (Finset.sdiff_subset hi))
    simpa only [Finset.prod_const_one] using this
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun i hi => zero_le_one.trans (hf i (hst hi))) h1

theorem real_finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ### 1. Truncated Taylor 3-tuple algebra `ScsT3` (`x.1 + x.2.1 t + (x.2.2/2) t² mod t³`) -/

abbrev ScsT3 := ℝ × ℝ × ℝ

def t3One : ScsT3 := (1, 0, 0)
def t3Zero : ScsT3 := (0, 0, 0)

def t3Mul (x y : ScsT3) : ScsT3 :=
  (x.1 * y.1,
   x.1 * y.2.1 + x.2.1 * y.1,
   x.1 * y.2.2 + 2 * x.2.1 * y.2.1 + x.2.2 * y.1)

def t3Log (m : ℕ) : ScsT3 :=
  (1, Real.log (m : ℝ), (Real.log (m : ℝ)) ^ 2)

def t3Norm (x : ScsT3) : ℝ :=
  |x.1| + |x.2.1| + (1 / 2 : ℝ) * |x.2.2|

theorem t3Norm_nonneg (x : ScsT3) : 0 ≤ t3Norm x := by
  unfold t3Norm; positivity

theorem t3Norm_zero : t3Norm t3Zero = 0 := by
  simp [t3Norm, t3Zero]

theorem t3Norm_one : t3Norm t3One = 1 := by
  simp [t3Norm, t3One]

theorem t3Mul_one_left (x : ScsT3) : t3Mul t3One x = x := by
  rcases x with ⟨a, b, c⟩; simp [t3Mul, t3One]

theorem t3Mul_one_right (x : ScsT3) : t3Mul x t3One = x := by
  rcases x with ⟨a, b, c⟩; simp [t3Mul, t3One]

theorem t3Mul_comm (x y : ScsT3) : t3Mul x y = t3Mul y x := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩
  ext <;> simp [t3Mul] <;> ring

theorem t3Mul_assoc (x y z : ScsT3) : t3Mul (t3Mul x y) z = t3Mul x (t3Mul y z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩; rcases z with ⟨g, h, i⟩
  ext <;> simp [t3Mul] <;> ring

theorem t3Log_one : t3Log 1 = t3One := by
  simp [t3Log, t3One]

theorem t3Log_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    t3Log (a * b) = t3Mul (t3Log a) (t3Log b) := by
  have ha0 : ((a : ℝ)) ≠ 0 := by positivity
  have hb0 : ((b : ℝ)) ≠ 0 := by positivity
  ext <;> simp only [t3Log, t3Mul, Nat.cast_mul, Real.log_mul ha0 hb0] <;> ring

theorem t3Norm_mul_le (x y : ScsT3) : t3Norm (t3Mul x y) ≤ t3Norm x * t3Norm y := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩
  unfold t3Norm t3Mul
  dsimp only
  have h1 : |a * d| = |a| * |d| := abs_mul a d
  have h2 : |a * e + b * d| ≤ |a| * |e| + |b| * |d| := by
    calc |a * e + b * d| ≤ |a * e| + |b * d| := abs_add_le _ _
      _ = |a| * |e| + |b| * |d| := by rw [abs_mul, abs_mul]
  have h3 : |a * f + 2 * b * e + c * d| ≤ |a| * |f| + 2 * |b| * |e| + |c| * |d| := by
    calc |a * f + 2 * b * e + c * d| ≤ |a * f + 2 * b * e| + |c * d| := abs_add_le _ _
      _ ≤ |a * f| + |2 * b * e| + |c * d| := by linarith only [abs_add_le (a * f) (2 * b * e)]
      _ = |a| * |f| + 2 * |b| * |e| + |c| * |d| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg c,
    abs_nonneg d, abs_nonneg e, abs_nonneg f]

theorem abs_fst_le_t3Norm (x : ScsT3) : |x.1| ≤ t3Norm x := by
  unfold t3Norm; linarith only [abs_nonneg x.2.1, abs_nonneg x.2.2]

theorem abs_snd_fst_le_t3Norm (x : ScsT3) : |x.2.1| ≤ t3Norm x := by
  unfold t3Norm; linarith only [abs_nonneg x.1, abs_nonneg x.2.2]

theorem abs_snd_snd_le_two_t3Norm (x : ScsT3) : |x.2.2| ≤ 2 * t3Norm x := by
  unfold t3Norm; linarith only [abs_nonneg x.1, abs_nonneg x.2.1]

/-! ### 2. `scsApSum`, `scsFqT3`, `scsBhT3`, multiplicativity, and prime-power formulas -/

/-- Weighted main-term sum for `τ₃(n)` in `n ≡ -h (mod q)`:
`(1 / φ(q/g)) * ∑_{d ∣ q/g} μ(d) * ∑_{j ∣ rad(g*d)^2} scsShiftCoeff (g*d) j * w(g*d*j) / (g*d*j)`. -/
def scsApSum (q h : ℕ) (w : ℕ → ℝ) : ℝ :=
  if q = 0 then 0 else
  let g := Nat.gcd h q
  let r := q / g
  (1 / ((Nat.totient r : ℕ) : ℝ)) *
    ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
      ∑ j ∈ (scsRadSq (g * d)).divisors,
        scsShiftCoeff (g * d) j * (w (g * d * j) / ((g * d * j : ℕ) : ℝ))

/-- The 3-tuple `(q * A_0^(raw), q * A_1^(raw), q * A_2^(raw))` (log-moment weights `1, log m, (log m)^2`). -/
def scsFqT3 (h q : ℕ) : ScsT3 :=
  ((q : ℝ) * scsApSum q h (fun _ => 1),
   (q : ℝ) * scsApSum q h (fun m => Real.log (m : ℝ)),
   (q : ℝ) * scsApSum q h (fun m => (Real.log (m : ℝ)) ^ 2))

/-- Möbius transform `B_h(d) = ∑_{e ∣ d} μ(d / e) * F_h(e)` in `ScsT3`. -/
def scsBhT3 (h d : ℕ) : ScsT3 :=
  if d = 0 then t3Zero else
  (∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (scsFqT3 h e).1,
   ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (scsFqT3 h e).2.1,
   ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (scsFqT3 h e).2.2)

/-- Multiplicativity of `scsRadSq` on coprime inputs. -/
theorem scsRadSq_mul_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) :
    scsRadSq (a * b) = scsRadSq a * scsRadSq b := by
  unfold scsRadSq
  rw [Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))

theorem scsRadSq_pos (k : ℕ) : 0 < scsRadSq k :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos 2

theorem scsRadSq_coprime_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    (scsRadSq a).Coprime (scsRadSq b) := by
  unfold scsRadSq
  refine Nat.coprime_prod_left_iff.mpr fun p hpa => Nat.coprime_prod_right_iff.mpr fun q hqb => ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hqb
  have hne : p ≠ q := fun heq => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa)
    (heq ▸ Nat.dvd_of_mem_primeFactors hqb))
  exact ((Nat.coprime_primes hp hq).mpr hne).pow 2 2

/-- Multiplicativity of `scsShiftCoeff` on coprime `(a, b)` and `(j₁, j₂)` dividing `scsRadSq a, scsRadSq b`. -/
theorem scsShiftCoeff_mul_of_coprime {a b j₁ j₂ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b)
    (hj₁ : j₁ ∣ scsRadSq a) (hj₂ : j₂ ∣ scsRadSq b) :
    scsShiftCoeff (a * b) (j₁ * j₂) = scsShiftCoeff a j₁ * scsShiftCoeff b j₂ := by
  have hj1_pos : 0 < j₁ := Nat.pos_of_dvd_of_pos hj₁ (scsRadSq_pos a)
  have hj2_pos : 0 < j₂ := Nat.pos_of_dvd_of_pos hj₂ (scsRadSq_pos b)
  have hcop_rad := scsRadSq_coprime_of_coprime hcop
  have hrad := scsRadSq_mul_of_coprime ha hb hcop
  unfold scsShiftCoeff
  rw [hrad, ite_eq_left (mul_dvd_mul hj₁ hj₂), ite_eq_left hj₁, ite_eq_left hj₂,
    Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union]
  · congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
      have hnj2 : ¬ p ∣ j₂ := fun h => hp_pr.not_dvd_one
        (hcop_rad.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (by decide : 2 ≠ 0) |>.trans
          (Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp)) (h.trans hj₂))
      rw [Nat.factorization_mul (by omega) (by omega), Nat.factorization_mul hj1_pos.ne' hj2_pos.ne',
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnj2, add_zero, add_zero]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))
      have hnj1 : ¬ p ∣ j₁ := fun h => hp_pr.not_dvd_one
        (hcop_rad.gcd_eq_one ▸ Nat.dvd_gcd (h.trans hj₁)
          (dvd_pow_self p (by decide : 2 ≠ 0) |>.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp)))
      rw [Nat.factorization_mul (by omega) (by omega), Nat.factorization_mul hj1_pos.ne' hj2_pos.ne',
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnj1, zero_add, zero_add]
  · rw [Finset.disjoint_left]
    intro p hpa hpb
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))

theorem scsFqT3_one (h : ℕ) : scsFqT3 h 1 = t3One := by
  simp [scsFqT3, scsApSum, scsRadSq, scsShiftCoeff, t3One]

/-- Bijection `(a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)` for coprime `a, b`. -/
theorem divisors_mul_eq_image_product {a b : ℕ} (hcop : a.Coprime b) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
  ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hd, hab⟩
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
    refine ⟨Nat.gcd d a, Nat.gcd d b, ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, ?_⟩
    have hd1 : d.gcd a * d.gcd b ∣ d :=
      ((hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)).mul_dvd_of_dvd_of_dvd
        (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    have hd2 : d ∣ d.gcd a * d.gcd b := by
      have hga_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
      have hcop_q : (d / d.gcd a).Coprime (a / d.gcd a) := Nat.coprime_div_gcd_div_gcd hga_pos
      have hd_mul : d / d.gcd a ∣ a / d.gcd a * b := by
        obtain ⟨k, hk⟩ := hd
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hga_pos
        calc d.gcd a * (a / d.gcd a * b) = (d.gcd a * (a / d.gcd a)) * b := by ring
          _ = a * b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
          _ = d * k := hk
          _ = d.gcd a * (d / d.gcd a) * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)]
          _ = d.gcd a * (d / d.gcd a * k) := by ring
      have hdb : d / d.gcd a ∣ d.gcd b :=
        Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)) (hcop_q.dvd_of_dvd_mul_left hd_mul)
      calc d = d.gcd a * (d / d.gcd a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
        _ ∣ d.gcd a * d.gcd b := mul_dvd_mul_left _ hdb
    exact Nat.dvd_antisymm hd1 hd2
  · rintro ⟨d₁, d₂, ⟨⟨h1, ha0⟩, ⟨h2, hb0⟩⟩, rfl⟩
    exact ⟨mul_dvd_mul h1 h2, mul_ne_zero ha0 hb0⟩

theorem divisors_mul_injOn {a b : ℕ} (hcop : a.Coprime b) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only at heq
  obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁
  obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂
  have hc1 : p₁.1.Coprime p₂.2 := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h1a)).coprime_dvd_right (Nat.dvd_of_mem_divisors h2b)
  have hc2 : p₂.1.Coprime p₁.2 := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h2a)).coprime_dvd_right (Nat.dvd_of_mem_divisors h1b)
  have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm (hc1.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩)
    (hc2.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩)
  exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h1a) (hfst ▸ heq))

/-- Exact multiplicativity of `scsFqT3 h` in `ScsT3` on coprime `q₁, q₂ ≥ 1`! -/
theorem scsFqT3_mul_of_coprime {h q₁ q₂ : ℕ} (hh : 1 ≤ h) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : q₁.Coprime q₂) :
    scsFqT3 h (q₁ * q₂) = t3Mul (scsFqT3 h q₁) (scsFqT3 h q₂) := by
  set g₁ := Nat.gcd h q₁; set g₂ := Nat.gcd h q₂
  set r₁ := q₁ / g₁; set r₂ := q₂ / g₂
  have hg1_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_right h hq₁
  have hg2_pos : 1 ≤ g₂ := Nat.gcd_pos_of_pos_right h hq₂
  have hr1_pos : 1 ≤ r₁ := Nat.div_pos (Nat.le_of_dvd hq₁ (Nat.gcd_dvd_right h q₁)) hg1_pos
  have hr2_pos : 1 ≤ r₂ := Nat.div_pos (Nat.le_of_dvd hq₂ (Nat.gcd_dvd_right h q₂)) hg2_pos
  have hg_mul : Nat.gcd h (q₁ * q₂) = g₁ * g₂ := Nat.Coprime.gcd_mul h hcop
  have hr_mul : q₁ * q₂ / (g₁ * g₂) = r₁ * r₂ := by
    have hd1 : g₁ ∣ q₁ := Nat.gcd_dvd_right h q₁
    have hd2 : g₂ ∣ q₂ := Nat.gcd_dvd_right h q₂
    refine (Nat.div_eq_iff_eq_mul_left (Nat.mul_pos hg1_pos hg2_pos) (mul_dvd_mul hd1 hd2)).mpr ?_
    calc q₁ * q₂ = (g₁ * r₁) * (g₂ * r₂) := by rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
      _ = r₁ * r₂ * (g₁ * g₂) := by ring
  have hcop_r : r₁.Coprime r₂ :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right h q₁))).coprime_dvd_right
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right h q₂))
  have hphi_mul : Nat.totient (r₁ * r₂) = Nat.totient r₁ * Nat.totient r₂ :=
    Nat.totient_mul hcop_r
  -- Helper: compute `q * scsApSum q h w` cleanly!
  have hrew : ∀ (q : ℕ) (hq : 1 ≤ q) (w : ℕ → ℝ),
      (q : ℝ) * scsApSum q h w =
        ((q : ℝ) / ((Nat.totient (q / Nat.gcd h q) : ℕ) : ℝ)) *
          ∑ d ∈ (q / Nat.gcd h q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ j ∈ (scsRadSq (Nat.gcd h q * d)).divisors,
              scsShiftCoeff (Nat.gcd h q * d) j * (w (Nat.gcd h q * d * j) / ((Nat.gcd h q * d * j : ℕ) : ℝ)) := by
    intro q hq w; unfold scsApSum; rw [if_neg (by omega)]; ring
  -- Define the per-`(d, j)` scalar weight `c₁ d₁ j₁`, `c₂ d₂ j₂` and express `scsFqT3` via `t3Log`!
  let c_wt (g : ℕ) (d j : ℕ) : ℝ :=
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * scsShiftCoeff (g * d) j / ((g * d * j : ℕ) : ℝ)
  have hsplit_sum : ∀ (w : ℕ → ℝ),
      (∑ d ∈ (r₁ * r₂).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ j ∈ (scsRadSq (g₁ * g₂ * d)).divisors,
          scsShiftCoeff (g₁ * g₂ * d) j * (w (g₁ * g₂ * d * j) / ((g₁ * g₂ * d * j : ℕ) : ℝ))) =
      ∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
        ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
          c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * w ((g₁ * d₁ * j₁) * (g₂ * d₂ * j₂)) := by
    intro w
    rw [divisors_mul_eq_image_product hcop_r,
      Finset.sum_image (fun x hx y hy h' => divisors_mul_injOn hcop_r hx hy h'), Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hd1_dvd : d₁ ∣ r₁ := Nat.dvd_of_mem_divisors hd₁
    have hd2_dvd : d₂ ∣ r₂ := Nat.dvd_of_mem_divisors hd₂
    have hd1_pos : 1 ≤ d₁ := Nat.pos_of_mem_divisors hd₁
    have hd2_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors hd₂
    have hcop_d : d₁.Coprime d₂ := (hcop_r.coprime_dvd_left hd1_dvd).coprime_dvd_right hd2_dvd
    have hgd1_dvd : g₁ * d₁ ∣ q₁ := by
      have : g₁ * r₁ = q₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right h q₁)
      exact this ▸ mul_dvd_mul_left g₁ hd1_dvd
    have hgd2_dvd : g₂ * d₂ ∣ q₂ := by
      have : g₂ * r₂ = q₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right h q₂)
      exact this ▸ mul_dvd_mul_left g₂ hd2_dvd
    have hcop_gd : (g₁ * d₁).Coprime (g₂ * d₂) := (hcop.coprime_dvd_left hgd1_dvd).coprime_dvd_right hgd2_dvd
    have hmul_gd : g₁ * g₂ * (d₁ * d₂) = (g₁ * d₁) * (g₂ * d₂) := by ring
    rw [hmul_gd, scsRadSq_mul_of_coprime (Nat.mul_pos hg1_pos hd1_pos) (Nat.mul_pos hg2_pos hd2_pos) hcop_gd,
      divisors_mul_eq_image_product (scsRadSq_coprime_of_coprime hcop_gd),
      Finset.sum_image (fun x hx y hy h' => divisors_mul_injOn (scsRadSq_coprime_of_coprime hcop_gd) hx hy h'),
      Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
    have hmu : ArithmeticFunction.moebius (d₁ * d₂) = ArithmeticFunction.moebius d₁ * ArithmeticFunction.moebius d₂ :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d
    have hsc := scsShiftCoeff_mul_of_coprime (Nat.mul_pos hg1_pos hd1_pos) (Nat.mul_pos hg2_pos hd2_pos) hcop_gd
      (Nat.dvd_of_mem_divisors hj₁) (Nat.dvd_of_mem_divisors hj₂)
    have hprod_arg : (g₁ * d₁) * (g₂ * d₂) * (j₁ * j₂) = (g₁ * d₁ * j₁) * (g₂ * d₂ * j₂) := by ring
    rw [hmu, hsc, hprod_arg]
    dsimp only [c_wt]
    push_cast; ring
  have h1_rew : ∀ (w : ℕ → ℝ),
      (q₁ : ℝ) * scsApSum q₁ h w =
        ((q₁ : ℝ) / ((Nat.totient r₁ : ℕ) : ℝ)) *
          ∑ d₁ ∈ r₁.divisors, ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, c_wt g₁ d₁ j₁ * w (g₁ * d₁ * j₁) := fun w => by
    rw [hrew q₁ hq₁ w]; congr 1
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => by dsimp only [c_wt]; ring
  have h2_rew : ∀ (w : ℕ → ℝ),
      (q₂ : ℝ) * scsApSum q₂ h w =
        ((q₂ : ℝ) / ((Nat.totient r₂ : ℕ) : ℝ)) *
          ∑ d₂ ∈ r₂.divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors, c_wt g₂ d₂ j₂ * w (g₂ * d₂ * j₂) := fun w => by
    rw [hrew q₂ hq₂ w]; congr 1
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by dsimp only [c_wt]; ring
  have h12_rew : ∀ (w : ℕ → ℝ),
      ((q₁ * q₂ : ℕ) : ℝ) * scsApSum (q₁ * q₂) h w =
        (((q₁ : ℝ) / ((Nat.totient r₁ : ℕ) : ℝ)) * ((q₂ : ℝ) / ((Nat.totient r₂ : ℕ) : ℝ))) *
          ∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
            ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
              c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * w ((g₁ * d₁ * j₁) * (g₂ * d₂ * j₂)) := fun w => by
    rw [hrew (q₁ * q₂) (Nat.mul_pos hq₁ hq₂) w, hg_mul, hr_mul, hphi_mul, hsplit_sum w]
    push_cast; ring
  -- Compare each of the 3 coordinates using `t3Log_mul`!
  set P₁ := (q₁ : ℝ) / ((Nat.totient r₁ : ℕ) : ℝ)
  set P₂ := (q₂ : ℝ) / ((Nat.totient r₂ : ℕ) : ℝ)
  have hprod_bi : ∀ (f₁ f₂ : ℕ → ℝ),
      (∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
        ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
          c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * (f₁ (g₁ * d₁ * j₁) * f₂ (g₂ * d₂ * j₂))) =
      (∑ d₁ ∈ r₁.divisors, ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, c_wt g₁ d₁ j₁ * f₁ (g₁ * d₁ * j₁)) *
      (∑ d₂ ∈ r₂.divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors, c_wt g₂ d₂ j₂ * f₂ (g₂ * d₂ * j₂)) := fun f₁ f₂ => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
  unfold scsFqT3 t3Mul
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [h12_rew, h1_rew, h2_rew]
    have := hprod_bi (fun _ => 1) (fun _ => 1)
    simp only [mul_one] at this ⊢; rw [this]; ring
  · dsimp only
    rw [h12_rew, h1_rew, h2_rew, h1_rew, h2_rew]
    have hcongr :
        (∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
          ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
            c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * Real.log (((g₁ * d₁ * j₁) * (g₂ * d₂ * j₂) : ℕ) : ℝ)) =
        (∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
          ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
            c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * ((1 : ℝ) * Real.log ((g₂ * d₂ * j₂ : ℕ) : ℝ))) +
        (∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
          ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
            c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * (Real.log ((g₁ * d₁ * j₁ : ℕ) : ℝ) * (1 : ℝ))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ =>
        Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun j₂ hj₂ => ?_
      have hpos1 : (0 : ℝ) < ((g₁ * d₁ * j₁ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hg1_pos (Nat.pos_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hj₁)
      have hpos2 : (0 : ℝ) < ((g₂ * d₂ * j₂ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hg2_pos (Nat.pos_of_mem_divisors hd₂)) (Nat.pos_of_mem_divisors hj₂)
      rw [Nat.cast_mul, Real.log_mul hpos1.ne' hpos2.ne']; ring
    rw [hcongr, hprod_bi (fun _ => 1) (fun m => Real.log (m : ℝ)),
      hprod_bi (fun m => Real.log (m : ℝ)) (fun _ => 1)]
    ring
  · dsimp only
    rw [h12_rew, h1_rew, h2_rew, h1_rew, h2_rew, h1_rew, h2_rew]
    have hcongr :
        (∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
          ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
            c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * (Real.log (((g₁ * d₁ * j₁) * (g₂ * d₂ * j₂) : ℕ) : ℝ)) ^ 2) =
        (∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
          ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
            c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * ((1 : ℝ) * (Real.log ((g₂ * d₂ * j₂ : ℕ) : ℝ)) ^ 2)) +
        2 * (∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
          ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
            c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * (Real.log ((g₁ * d₁ * j₁ : ℕ) : ℝ) * Real.log ((g₂ * d₂ * j₂ : ℕ) : ℝ))) +
        (∑ d₁ ∈ r₁.divisors, ∑ d₂ ∈ r₂.divisors,
          ∑ j₁ ∈ (scsRadSq (g₁ * d₁)).divisors, ∑ j₂ ∈ (scsRadSq (g₂ * d₂)).divisors,
            c_wt g₁ d₁ j₁ * c_wt g₂ d₂ j₂ * ((Real.log ((g₁ * d₁ * j₁ : ℕ) : ℝ)) ^ 2 * (1 : ℝ))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ =>
        Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun j₂ hj₂ => ?_
      have hpos1 : (0 : ℝ) < ((g₁ * d₁ * j₁ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hg1_pos (Nat.pos_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hj₁)
      have hpos2 : (0 : ℝ) < ((g₂ * d₂ * j₂ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hg2_pos (Nat.pos_of_mem_divisors hd₂)) (Nat.pos_of_mem_divisors hj₂)
      rw [Nat.cast_mul, Real.log_mul hpos1.ne' hpos2.ne']; ring
    rw [hcongr, hprod_bi (fun _ => 1) (fun m => (Real.log (m : ℝ)) ^ 2),
      hprod_bi (fun m => Real.log (m : ℝ)) (fun m => Real.log (m : ℝ)),
      hprod_bi (fun m => (Real.log (m : ℝ)) ^ 2) (fun _ => 1)]
    ring

/-- Exact Möbius inversion `scsFqT3 h q = ∑_{d ∣ q} scsBhT3 h d` (componentwise)! -/
theorem scsFqT3_eq_sum_scsBhT3 {h q : ℕ} (hq : 1 ≤ q) :
    (scsFqT3 h q).1 = (∑ d ∈ q.divisors, (scsBhT3 h d).1) ∧
    (scsFqT3 h q).2.1 = (∑ d ∈ q.divisors, (scsBhT3 h d).2.1) ∧
    (scsFqT3 h q).2.2 = (∑ d ∈ q.divisors, (scsBhT3 h d).2.2) := by
  have hmob : ∀ (F : ℕ → ℝ),
      F q = ∑ d ∈ q.divisors, ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * F e := fun F => by
    -- Direct elementary proof via swapping `(d, e)` with `e ∣ d ∣ q`: `d = e * k`, `k ∣ q / e`!
    have hswap : (∑ d ∈ q.divisors, ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * F e) =
        ∑ e ∈ q.divisors, F e * ∑ k ∈ (q / e).divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ) := by
      have h1 : (∑ d ∈ q.divisors, ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * F e) =
          ∑ p ∈ (q.divisors ×ˢ q.divisors).filter (fun p => p.2 ∣ p.1),
            ((ArithmeticFunction.moebius (p.1 / p.2) : ℤ) : ℝ) * F p.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e; simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨he, _⟩ => ⟨⟨he.trans hd_dvd, by omega⟩, he⟩, fun ⟨_, he⟩ => ⟨he, hd_pos.ne'⟩⟩
      rw [h1]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (q.divisors ×ˢ q.divisors).filter (fun p => p.2 ∣ p.1))
        (t := q.divisors) (g := Prod.snd)
        (f := fun p : ℕ × ℕ => ((ArithmeticFunction.moebius (p.1 / p.2) : ℤ) : ℝ) * F p.2)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
      rw [← hfib]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => p.1 / e) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        (fun k hk => ?_) (fun p hp => ?_)
      · obtain ⟨hp1, hpe⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpr, hdvd⟩ := Finset.mem_filter.mp hp1
        rw [hpe] at hdvd
        have hp1_dvd : p.1 ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hpr).1
        have hq_div_pos : 0 < q / e := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) he_pos
        refine Nat.mem_divisors.mpr ⟨?_, hq_div_pos.ne'⟩
        obtain ⟨c, hc⟩ := hp1_dvd
        refine ⟨c, ?_⟩
        refine Nat.eq_of_mul_eq_mul_left he_pos ?_
        calc e * (q / e) = q := Nat.mul_div_cancel' he_dvd
          _ = p.1 * c := hc
          _ = (e * (p.1 / e)) * c := by rw [Nat.mul_div_cancel' hdvd]
          _ = e * (p.1 / e * c) := by ring
      · obtain ⟨hp1, hpe1⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp2, hpe2⟩ := Finset.mem_filter.mp hp₂
        have hd1 : e ∣ p₁.1 := hpe1 ▸ (Finset.mem_filter.mp hp1).2
        have hd2 : e ∣ p₂.1 := hpe2 ▸ (Finset.mem_filter.mp hp2).2
        exact Prod.ext (by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]) (hpe1.trans hpe2.symm)
      · have hk_dvd : k ∣ q / e := Nat.dvd_of_mem_divisors hk
        have hek_dvd : e * k ∣ q := by
          have := mul_dvd_mul_left e hk_dvd; rwa [Nat.mul_div_cancel' he_dvd] at this
        refine ⟨(e * k, e), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hek_dvd, by omega⟩, he⟩, dvd_mul_right e k⟩, rfl⟩,
          Nat.mul_div_cancel_left k he_pos⟩
      · rw [(Finset.mem_filter.mp hp).2]; ring
    rw [hswap]
    have hsum_mu : ∀ e ∈ q.divisors,
        (∑ k ∈ (q / e).divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) = if e = q then 1 else 0 := fun e he => by
      have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have hqe_pos : 1 ≤ q / e := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) he_pos
      have h1 : (∑ k ∈ (q / e).divisors, (ArithmeticFunction.moebius k : ℤ)) = if q / e = 1 then 1 else 0 := by
        have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (q / e)
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        exact h
      have h1R : (∑ k ∈ (q / e).divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) = if q / e = 1 then 1 else 0 := by
        have : ((∑ k ∈ (q / e).divisors, (ArithmeticFunction.moebius k : ℤ) : ℤ) : ℝ) = ((if q / e = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
          exact_mod_cast h1
        push_cast at this; split_ifs at this ⊢ <;> exact this
      rw [h1R]
      have hiff : q / e = 1 ↔ e = q := by
        constructor
        · intro h1'; have := Nat.mul_div_cancel' he_dvd; rw [h1', mul_one] at this; exact this
        · intro heq; subst heq; exact Nat.div_self he_pos
      simp [hiff]
    rw [Finset.sum_congr rfl fun e he => by rw [hsum_mu e he]]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [Nat.mem_divisors.mpr ⟨dvd_refl q, by omega⟩]
  have hbh : ∀ d ∈ q.divisors, scsBhT3 h d =
      (∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (scsFqT3 h e).1,
       ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (scsFqT3 h e).2.1,
       ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (scsFqT3 h e).2.2) := fun d hd => by
    unfold scsBhT3; rw [if_neg (Nat.pos_of_mem_divisors hd).ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun d hd => congrArg Prod.fst (hbh d hd)]; exact hmob (fun n => (scsFqT3 h n).1)
  · rw [Finset.sum_congr rfl fun d hd => congrArg (fun x => x.2.1) (hbh d hd)]; exact hmob (fun n => (scsFqT3 h n).2.1)
  · rw [Finset.sum_congr rfl fun d hd => congrArg (fun x => x.2.2) (hbh d hd)]; exact hmob (fun n => (scsFqT3 h n).2.2)

/-- Exact multiplicativity of `scsBhT3 h` in `ScsT3` on coprime `d₁, d₂ ≥ 1`! -/
theorem scsBhT3_mul_of_coprime {h d₁ d₂ : ℕ} (hh : 1 ≤ h) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hcop : d₁.Coprime d₂) :
    scsBhT3 h (d₁ * d₂) = t3Mul (scsBhT3 h d₁) (scsBhT3 h d₂) := by
  have hd12 : 1 ≤ d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  have hdiv_split : ∀ (f : ℕ → ℝ),
      (∑ e ∈ (d₁ * d₂).divisors, ((ArithmeticFunction.moebius ((d₁ * d₂) / e) : ℤ) : ℝ) * f e) =
      ∑ e₁ ∈ d₁.divisors, ∑ e₂ ∈ d₂.divisors,
        ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) * f (e₁ * e₂) := fun f => by
    rw [divisors_mul_eq_image_product hcop,
      Finset.sum_image (fun x hx y hy h' => divisors_mul_injOn hcop hx hy h'), Finset.sum_product]
    refine Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => ?_
    have h1 : e₁ ∣ d₁ := Nat.dvd_of_mem_divisors he₁
    have h2 : e₂ ∣ d₂ := Nat.dvd_of_mem_divisors he₂
    have hp1 : 0 < e₁ := Nat.pos_of_mem_divisors he₁
    have hp2 : 0 < e₂ := Nat.pos_of_mem_divisors he₂
    have hq_eq : d₁ * d₂ / (e₁ * e₂) = (d₁ / e₁) * (d₂ / e₂) := by
      refine (Nat.div_eq_iff_eq_mul_left (Nat.mul_pos hp1 hp2) (mul_dvd_mul h1 h2)).mpr ?_
      calc d₁ * d₂ = (e₁ * (d₁ / e₁)) * (e₂ * (d₂ / e₂)) := by rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
        _ = (d₁ / e₁) * (d₂ / e₂) * (e₁ * e₂) := by ring
    have hcop_q : (d₁ / e₁).Coprime (d₂ / e₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1)).coprime_dvd_right (Nat.div_dvd_of_dvd h2)
    rw [hq_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q]; push_cast; ring
  have hprod_bi : ∀ (f₁ f₂ : ℕ → ℝ),
      (∑ e₁ ∈ d₁.divisors, ∑ e₂ ∈ d₂.divisors,
        ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) * (f₁ e₁ * f₂ e₂)) =
      (∑ e₁ ∈ d₁.divisors, ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * f₁ e₁) *
      (∑ e₂ ∈ d₂.divisors, ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) * f₂ e₂) := fun f₁ f₂ => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₂ _ => by ring
  unfold scsBhT3 t3Mul
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [hdiv_split]
    have hc : ∀ e₁ ∈ d₁.divisors, ∀ e₂ ∈ d₂.divisors,
        (scsFqT3 h (e₁ * e₂)).1 = (scsFqT3 h e₁).1 * (scsFqT3 h e₂).1 := fun e₁ he₁ e₂ he₂ => by
      have hce : e₁.Coprime e₂ := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he₁)).coprime_dvd_right (Nat.dvd_of_mem_divisors he₂)
      rw [scsFqT3_mul_of_coprime hh (Nat.pos_of_mem_divisors he₁) (Nat.pos_of_mem_divisors he₂) hce]; rfl
    rw [Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => by rw [hc e₁ he₁ e₂ he₂]]
    exact hprod_bi _ _
  · dsimp only; rw [hdiv_split]
    have hc : ∀ e₁ ∈ d₁.divisors, ∀ e₂ ∈ d₂.divisors,
        (scsFqT3 h (e₁ * e₂)).2.1 = (scsFqT3 h e₁).1 * (scsFqT3 h e₂).2.1 + (scsFqT3 h e₁).2.1 * (scsFqT3 h e₂).1 := fun e₁ he₁ e₂ he₂ => by
      have hce : e₁.Coprime e₂ := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he₁)).coprime_dvd_right (Nat.dvd_of_mem_divisors he₂)
      rw [scsFqT3_mul_of_coprime hh (Nat.pos_of_mem_divisors he₁) (Nat.pos_of_mem_divisors he₂) hce]; rfl
    rw [Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => by rw [hc e₁ he₁ e₂ he₂]]
    have hsplit : (∑ e₁ ∈ d₁.divisors, ∑ e₂ ∈ d₂.divisors,
        ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) *
          ((scsFqT3 h e₁).1 * (scsFqT3 h e₂).2.1 + (scsFqT3 h e₁).2.1 * (scsFqT3 h e₂).1)) =
      (∑ e₁ ∈ d₁.divisors, ∑ e₂ ∈ d₂.divisors,
        ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) *
          ((scsFqT3 h e₁).1 * (scsFqT3 h e₂).2.1)) +
      (∑ e₁ ∈ d₁.divisors, ∑ e₂ ∈ d₂.divisors,
        ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) *
          ((scsFqT3 h e₁).2.1 * (scsFqT3 h e₂).1)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, hprod_bi, hprod_bi]
  · dsimp only; rw [hdiv_split]
    have hc : ∀ e₁ ∈ d₁.divisors, ∀ e₂ ∈ d₂.divisors,
        (scsFqT3 h (e₁ * e₂)).2.2 =
          (scsFqT3 h e₁).1 * (scsFqT3 h e₂).2.2 + 2 * (scsFqT3 h e₁).2.1 * (scsFqT3 h e₂).2.1 + (scsFqT3 h e₁).2.2 * (scsFqT3 h e₂).1 := fun e₁ he₁ e₂ he₂ => by
      have hce : e₁.Coprime e₂ := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he₁)).coprime_dvd_right (Nat.dvd_of_mem_divisors he₂)
      rw [scsFqT3_mul_of_coprime hh (Nat.pos_of_mem_divisors he₁) (Nat.pos_of_mem_divisors he₂) hce]; rfl
    rw [Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => by rw [hc e₁ he₁ e₂ he₂]]
    have hsplit : (∑ e₁ ∈ d₁.divisors, ∑ e₂ ∈ d₂.divisors,
        ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) *
          ((scsFqT3 h e₁).1 * (scsFqT3 h e₂).2.2 + 2 * (scsFqT3 h e₁).2.1 * (scsFqT3 h e₂).2.1 + (scsFqT3 h e₁).2.2 * (scsFqT3 h e₂).1)) =
      (∑ e₁ ∈ d₁.divisors, ∑ e₂ ∈ d₂.divisors,
        ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) *
          ((scsFqT3 h e₁).1 * (scsFqT3 h e₂).2.2)) +
      2 * (∑ e₁ ∈ d₁.divisors, ∑ e₂ ∈ d₂.divisors,
        ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) *
          ((scsFqT3 h e₁).2.1 * (scsFqT3 h e₂).2.1)) +
      (∑ e₁ ∈ d₁.divisors, ∑ e₂ ∈ d₂.divisors,
        ((ArithmeticFunction.moebius (d₁ / e₁) : ℤ) : ℝ) * ((ArithmeticFunction.moebius (d₂ / e₂) : ℤ) : ℝ) *
          ((scsFqT3 h e₁).2.2 * (scsFqT3 h e₂).1)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, hprod_bi, hprod_bi, hprod_bi]; ring

theorem scsBhT3_one (h : ℕ) : scsBhT3 h 1 = t3One := by
  simp [scsBhT3, scsFqT3_one, t3One]

/-- At any prime power `p^v` (`v ≥ 1`), `scsBhT3 h (p^v) = scsFqT3 h (p^v) - scsFqT3 h (p^(v-1))`! -/
theorem scsBhT3_prime_pow {h p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    scsBhT3 h (p ^ v) =
      ((scsFqT3 h (p ^ v)).1 - (scsFqT3 h (p ^ (v - 1))).1,
       (scsFqT3 h (p ^ v)).2.1 - (scsFqT3 h (p ^ (v - 1))).2.1,
       (scsFqT3 h (p ^ v)).2.2 - (scsFqT3 h (p ^ (v - 1))).2.2) := by
  have hsum : ∀ (F : ℕ → ℝ),
      (∑ e ∈ (p ^ v).divisors, ((ArithmeticFunction.moebius (p ^ v / e) : ℤ) : ℝ) * F e) =
        F (p ^ v) - F (p ^ (v - 1)) := fun F => by
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ i ∈ Finset.range (v + 1),
        ((ArithmeticFunction.moebius (p ^ v / p ^ i) : ℤ) : ℝ) * F (p ^ i) =
          if i = v then F (p ^ v) else if i = v - 1 then -F (p ^ (v - 1)) else 0 := fun i hi => by
      have hiv : i ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdiv : p ^ v / p ^ i = p ^ (v - i) := by
        rw [← Nat.pow_sub_mul_pow p hiv, Nat.mul_div_cancel _ (pow_pos hp.pos i)]
      rw [hdiv]
      by_cases h1 : i = v
      · subst h1; simp
      · rw [if_neg h1]
        by_cases h2 : i = v - 1
        · subst h2
          have : v - (v - 1) = 1 := by omega
          rw [if_pos rfl, this, pow_one, ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
        · rw [if_neg h2]
          have hge2 : 2 ≤ v - i := by omega
          have hnsq : ¬ Squarefree (p ^ (v - i)) := fun hsf => by
            have hd : p * p ∣ p ^ (v - i) := by rw [← sq]; exact Nat.pow_dvd_pow p hge2
            exact hp.not_isUnit (hsf p hd)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    rw [Finset.sum_congr rfl hterm]
    have hsplit : Finset.range (v + 1) = insert v (insert (v - 1) (Finset.range (v - 1))) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have hrest : (∑ i ∈ Finset.range (v - 1),
        if i = v then F (p ^ v) else if i = v - 1 then -F (p ^ (v - 1)) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := Finset.mem_range.mp hi
        rw [if_neg (by omega), if_neg (by omega)]
    rw [if_pos rfl, if_neg (by omega), if_pos rfl, hrest]; ring
  unfold scsBhT3; rw [if_neg (pow_pos hp.pos v).ne']
  exact Prod.ext (hsum _) (Prod.ext (hsum _) (hsum _))

/-- Local shift polynomial for prime `p`, valuation `e`, weight `w`:
`scsLocalP p e w = ∑_{j ∈ {0, 1, 2}} scsShiftLocal e j * w (p^(e + j)) / p^j`. -/
def scsLocalP (p e : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range 3, scsShiftLocal e j * w (p ^ (e + j)) / (p : ℝ) ^ j

/-- Exact formula for `(p^v) * scsApSum (p^v) h w` for prime `p`, `v ≥ 1`, `h ≥ 1`:
- if `v ≤ v_p(h)`: equals `scsLocalP p v w`,
- if `v > v_p(h)`: equals `(1 / (1 - 1/p)) * (scsLocalP p a w - (1/p) * scsLocalP p (a + 1) w)` (INDEPENDENT of `v`!!). -/
theorem scsApSum_prime_pow {h p v : ℕ} (hh : 1 ≤ h) (hp : p.Prime) (hv : 1 ≤ v) (w : ℕ → ℝ) :
    let a := h.factorization p
    ((p ^ v : ℕ) : ℝ) * scsApSum (p ^ v) h w =
      if v ≤ a then scsLocalP p v w
      else ((p : ℝ) / ((p : ℝ) - 1)) * (scsLocalP p a w - (1 / (p : ℝ)) * scsLocalP p (a + 1) w) := by
  intro a
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hgcd : Nat.gcd h (p ^ v) = p ^ min a v := by
    have h1 := Nat.factorization_gcd (by omega : h ≠ 0) (pow_pos hp.pos v).ne'
    have hpos : 0 < Nat.gcd h (p ^ v) := Nat.gcd_pos_of_pos_left _ hh
    apply Nat.eq_of_factorization_eq hpos.ne' (pow_pos hp.pos _).ne'
    intro q
    rw [h1, Finsupp.inf_apply, hp.factorization_pow, hp.factorization_pow]
    by_cases hqp : q = p
    · subst hqp; simp [a, Finsupp.single_eq_same]
    · simp [Finsupp.single_eq_of_ne hqp]
  have hinner : ∀ e : ℕ,
      (∑ j ∈ (scsRadSq (p ^ e)).divisors,
        scsShiftCoeff (p ^ e) j * (w (p ^ e * j) / ((p ^ e * j : ℕ) : ℝ))) =
      scsLocalP p e w / (p : ℝ) ^ e := fun e => by
    rcases e with _ | e'
    · simp only [pow_zero, one_mul, scsRadSq, Nat.primeFactors_one, Finset.prod_empty, Nat.divisors_one,
        Finset.sum_singleton, scsShiftCoeff, one_dvd, ↓reduceIte, Nat.cast_one, div_one, scsLocalP,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, scsShiftLocal]
      norm_num
    · have he1 : 1 ≤ e' + 1 := by omega
      have hpf : (p ^ (e' + 1)).primeFactors = {p} := by
        rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
      have hrad : scsRadSq (p ^ (e' + 1)) = p ^ 2 := by
        unfold scsRadSq; rw [hpf, Finset.prod_singleton]
      rw [hrad, Nat.divisors_prime_pow hp, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      unfold scsLocalP; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj2 : j ≤ 2 := by have := Finset.mem_range.mp hj; omega
      have hcoeff : scsShiftCoeff (p ^ (e' + 1)) (p ^ j) = scsShiftLocal (e' + 1) j := by
        unfold scsShiftCoeff
        rw [hrad, ite_eq_left (Nat.pow_dvd_pow p hj2), hpf, Finset.prod_singleton,
          hp.factorization_pow, hp.factorization_pow, Finsupp.single_eq_same, Finsupp.single_eq_same]
      rw [hcoeff, ← pow_add]
      have hcast : ((p ^ (e' + 1 + j) : ℕ) : ℝ) = (p : ℝ) ^ (e' + 1) * (p : ℝ) ^ j := by
        rw [Nat.cast_pow, pow_add]
      rw [hcast]; field_simp [hp_pos.ne']
  unfold scsApSum; rw [ite_eq_right (pow_pos hp.pos v).ne', hgcd]; dsimp only
  by_cases hva : v ≤ a
  · rw [ite_eq_left hva, min_eq_right hva, Nat.div_self (pow_pos hp.pos v), Nat.totient_one,
      Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, mul_one, hinner v]
    push_cast; field_simp [hp_pos.ne']
  · rw [ite_eq_right hva]
    have hav : a < v := by omega
    rw [min_eq_left hav.le]
    have hdiv : p ^ v / p ^ a = p ^ (v - a) := by
      rw [← Nat.pow_sub_mul_pow p hav.le, Nat.mul_div_cancel _ (pow_pos hp.pos a)]
    rw [hdiv, Nat.totient_prime_pow hp (by omega : 0 < v - a), Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ i ∈ Finset.range (v - a + 1),
        ((ArithmeticFunction.moebius (p ^ i) : ℤ) : ℝ) *
          (∑ j ∈ (scsRadSq (p ^ a * p ^ i)).divisors,
            scsShiftCoeff (p ^ a * p ^ i) j * (w (p ^ a * p ^ i * j) / ((p ^ a * p ^ i * j : ℕ) : ℝ))) =
        if i = 0 then scsLocalP p a w / (p : ℝ) ^ a
        else if i = 1 then -(scsLocalP p (a + 1) w / (p : ℝ) ^ (a + 1)) else 0 := fun i hi => by
      by_cases h0 : i = 0
      · subst h0; simp only [pow_zero, mul_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, ↓reduceIte]
        exact hinner a
      · rw [if_neg h0]
        by_cases h1 : i = 1
        · subst h1; simp only [pow_one, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one, ↓reduceIte]
          rw [show p ^ a * p = p ^ (a + 1) by rw [pow_succ], hinner (a + 1)]; ring
        · rw [if_neg h1]
          have hnsq : ¬ Squarefree (p ^ i) := fun hsf => by
            have hd : p * p ∣ p ^ i := by rw [← sq]; exact Nat.pow_dvd_pow p (by omega)
            exact hp.not_isUnit (hsf p hd)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    rw [Finset.sum_congr rfl hterm]
    have hsplit : Finset.range (v - a + 1) = insert 0 (insert 1 ((Finset.range (v - a + 1)).filter (fun i => 2 ≤ i))) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : (∑ i ∈ (Finset.range (v - a + 1)).filter (fun i => 2 ≤ i),
        if i = 0 then scsLocalP p a w / (p : ℝ) ^ a
        else if i = 1 then -(scsLocalP p (a + 1) w / (p : ℝ) ^ (a + 1)) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := (Finset.mem_filter.mp hi).2; rw [if_neg (by omega), if_neg (by omega)]
    rw [if_pos rfl, if_neg (by decide), if_pos rfl, hrest, add_zero]
    have hpow_v : (p : ℝ) ^ v = (p : ℝ) ^ a * (p : ℝ) ^ (v - a - 1) * (p : ℝ) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have hphi_cast : ((p ^ (v - a - 1) * (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ (v - a - 1) * ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    rw [Nat.cast_pow, hphi_cast, hpow_v, pow_succ]
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hp_ge2]
    field_simp [hp_pos.ne', hpm1]; ring

/-- **`scsBhT3 h (p^v) = 0` for ALL `v ≥ h.factorization p + 2`**!! -/
theorem scsBhT3_prime_pow_eq_zero {h p v : ℕ} (hh : 1 ≤ h) (hp : p.Prime)
    (hv : h.factorization p + 2 ≤ v) : scsBhT3 h (p ^ v) = t3Zero := by
  rw [scsBhT3_prime_pow hp (by omega)]
  have h1 : ¬ v ≤ h.factorization p := by omega
  have h2 : ¬ v - 1 ≤ h.factorization p := by omega
  have heq : ∀ w : ℕ → ℝ, ((p ^ v : ℕ) : ℝ) * scsApSum (p ^ v) h w =
      ((p ^ (v - 1) : ℕ) : ℝ) * scsApSum (p ^ (v - 1)) h w := fun w => by
    rw [scsApSum_prime_pow hh hp (by omega) w, scsApSum_prime_pow hh hp (by omega) w, if_neg h1, if_neg h2]
  unfold scsFqT3 t3Zero
  simp only [heq, sub_self]

/-- Exact value of `scsBhT3 h p` for prime `p ∤ h`:
`(-2/p + 1/p^2, -(3 log p / p) * (1 - 1/p), -((log p)^2 / p) * (3 - 9/p))`! -/
theorem scsBhT3_prime_not_dvd {h p : ℕ} (hh : 1 ≤ h) (hp : p.Prime) (hndvd : ¬ p ∣ h) :
    scsBhT3 h p =
      (-2 / (p : ℝ) + 1 / (p : ℝ) ^ 2,
       -(3 * Real.log (p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)),
       -((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * (3 - 9 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hp_ge2]
  have ha0 : h.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  have hbh := scsBhT3_prime_pow (h := h) (p := p) (v := 1) hp le_rfl
  simp only [pow_one, Nat.sub_self, pow_zero, scsFqT3_one, t3One] at hbh
  rw [hbh]
  have hloc : ∀ w : ℕ → ℝ, ((p : ℝ) / ((p : ℝ) - 1)) * (scsLocalP p 0 w - (1 / (p : ℝ)) * scsLocalP p 1 w) =
      ((p : ℝ) / ((p : ℝ) - 1)) *
        (w 1 - (1 / (p : ℝ)) * (3 * w p - 3 * w (p ^ 2) / (p : ℝ) + w (p ^ 3) / (p : ℝ) ^ 2)) := fun w => by
    congr 1; unfold scsLocalP
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, scsShiftLocal, zero_add, pow_zero, pow_one,
      Nat.reduceAdd, Nat.cast_pow, Nat.cast_one, Nat.cast_zero]
    field_simp [hp_pos.ne']; ring
  have hap : ∀ w : ℕ → ℝ, (p : ℝ) * scsApSum p h w =
      ((p : ℝ) / ((p : ℝ) - 1)) *
        (w 1 - (1 / (p : ℝ)) * (3 * w p - 3 * w (p ^ 2) / (p : ℝ) + w (p ^ 3) / (p : ℝ) ^ 2)) := fun w => by
    have := scsApSum_prime_pow hh hp (v := 1) le_rfl w
    simp only [pow_one, ha0, show ¬ (1 ≤ 0) by omega, ↓reduceIte] at this
    exact this.trans (hloc w)
  unfold scsFqT3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [hap]; field_simp [hp_pos.ne', hpm1]; ring
  · dsimp only; rw [hap, Nat.cast_one, Real.log_one, sub_zero]
    push_cast; rw [Real.log_pow, Real.log_pow]; push_cast
    field_simp [hp_pos.ne', hpm1]; ring
  · dsimp only; rw [hap, Nat.cast_one, Real.log_one, sub_zero]
    push_cast; rw [Real.log_pow, Real.log_pow]; push_cast
    field_simp [hp_pos.ne', hpm1]; ring

/-- Uniform bound on `t3Norm (scsBhT3 h p)` for `p ∤ h`: `≤ 5 * (1 + log p)^2 / p`! -/
theorem t3Norm_scsBhT3_prime_not_dvd {h p : ℕ} (hh : 1 ≤ h) (hp : p.Prime) (hndvd : ¬ p ∣ h) :
    t3Norm (scsBhT3 h p) ≤ 5 * (1 + Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
  rw [scsBhT3_prime_not_dvd hh hp hndvd]
  unfold t3Norm; dsimp only
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_ge2]
  have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith only [hp_ge2])
  have h1 : |-2 / (p : ℝ) + 1 / (p : ℝ) ^ 2| ≤ 2 / (p : ℝ) := by
    have hinv : 1 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hp_pos]; nlinarith only [hp_ge2]
    have hinv2 : 1 / (p : ℝ) ^ 2 ≤ 4 / (p : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      have h4 : 4 / (p : ℝ) = 4 * (1 / (p : ℝ)) := by ring
      linarith only [hinv, this, h4]
    have hneg2 : -2 / (p : ℝ) = -2 * (1 / (p : ℝ)) := by ring
    have hpos2 : 2 / (p : ℝ) = 2 * (1 / (p : ℝ)) := by ring
    rw [abs_le, hneg2, hpos2]
    constructor <;> linarith only [hinv, show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity, show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  have h2 : |-(3 * Real.log (p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ))| ≤ 3 * Real.log (p : ℝ) / (p : ℝ) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 3 * Real.log (p : ℝ) / (p : ℝ))]
    have h1p : |1 - 1 / (p : ℝ)| ≤ 1 := by
      have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith only [hp_ge2])
      rw [abs_le]; constructor <;> linarith only [this, show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    exact (mul_le_of_le_one_right (by positivity) h1p)
  have h3 : |-(Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (3 - 9 / (p : ℝ))| ≤ 3 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
    have hrew : -((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * (3 - 9 / (p : ℝ)) =
        -(Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (3 - 9 / (p : ℝ)) := by ring
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos hp_pos]
    have h39 : |3 - 9 / (p : ℝ)| ≤ 3 := by
      have : 9 / (p : ℝ) ≤ 9 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp_ge2
      rw [abs_le]; constructor <;> linarith only [this, show (0 : ℝ) ≤ 9 / (p : ℝ) by positivity]
    calc (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * |3 - 9 / (p : ℝ)|
        ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * 3 := mul_le_mul_of_nonneg_left h39 (by positivity)
      _ = 3 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by ring
  have h3' : |-((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * (3 - 9 / (p : ℝ))| ≤ 3 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
    simpa only [neg_div] using h3
  have hrhs : 5 * (1 + Real.log (p : ℝ)) ^ 2 / (p : ℝ) =
      5 * (1 / (p : ℝ)) + 10 * (Real.log (p : ℝ) / (p : ℝ)) + 5 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by ring
  have h1' : |-2 / (p : ℝ) + 1 / (p : ℝ) ^ 2| ≤ 2 * (1 / (p : ℝ)) := by
    refine h1.trans (le_of_eq (by ring))
  have h2' : |-(3 * Real.log (p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ))| ≤ 3 * (Real.log (p : ℝ) / (p : ℝ)) := by
    refine h2.trans (le_of_eq (by ring))
  have h3'' : |-((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * (3 - 9 / (p : ℝ))| ≤ 3 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
    refine h3'.trans (le_of_eq (by ring))
  rw [hrhs]
  linarith only [h1', h2', h3'', show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity,
    show (0 : ℝ) ≤ Real.log (p : ℝ) / (p : ℝ) by positivity,
    show (0 : ℝ) ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) by positivity]

/-- Crude polynomial bound on `t3Norm (scsBhT3 h (p^v))` at `p ∣ h`, `1 ≤ v ≤ v_p(h) + 1`! -/
theorem t3Norm_scsBhT3_prime_pow_le {h p v : ℕ} (hh : 1 ≤ h) (hp : p.Prime) (hv : 1 ≤ v)
    (hva : v ≤ h.factorization p + 1) :
    t3Norm (scsBhT3 h (p ^ v)) ≤ 64 * ((h.factorization p : ℝ) + 4) ^ 4 * (1 + Real.log (p : ℝ)) ^ 2 := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_ge2]
  have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith only [hp_ge2])
  -- Bound `t3Norm (scsFqT3 h (p^k))` for any `k ≤ a + 1`!
  have hloc_bd : ∀ (e : ℕ) (he : e ≤ h.factorization p + 1),
      |scsLocalP p e (fun _ => 1)| + |scsLocalP p e (fun m => Real.log (m : ℝ))| +
        (1 / 2 : ℝ) * |scsLocalP p e (fun m => (Real.log (m : ℝ)) ^ 2)| ≤
        8 * ((h.factorization p : ℝ) + 4) ^ 4 * (1 + Real.log (p : ℝ)) ^ 2 := fun e he => by
    have hshift_bd : ∀ j ∈ Finset.range 3, |scsShiftLocal e j| ≤ ((e : ℝ) + 2) ^ 2 := fun j hj => by
      have hj3 := Finset.mem_range.mp hj
      have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      interval_cases j <;> simp only [scsShiftLocal]
      · rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith only [he_nn]
      · rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; nlinarith only [he_nn]
      · rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith only [he_nn]
    have hpt : ∀ (w : ℕ → ℝ) (M : ℝ), 0 ≤ M → (∀ j ∈ Finset.range 3, |w (p ^ (e + j))| ≤ M) →
        |scsLocalP p e w| ≤ 3 * ((e : ℝ) + 2) ^ 2 * M := fun w M hM hw => by
      unfold scsLocalP
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ j ∈ Finset.range 3, |scsShiftLocal e j * w (p ^ (e + j)) / (p : ℝ) ^ j|)
          ≤ ∑ _j ∈ Finset.range 3, (((e : ℝ) + 2) ^ 2 * M) := Finset.sum_le_sum fun j hj => by
              rw [abs_div, abs_mul, abs_of_pos (pow_pos hp_pos j)]
              have hpj1 : (1 : ℝ) ≤ (p : ℝ) ^ j := one_le_pow₀ (by linarith only [hp_ge2])
              exact (div_le_self (by positivity) hpj1).trans
                (mul_le_mul (hshift_bd j hj) (hw j hj) (abs_nonneg _) (by positivity))
        _ = 3 * ((e : ℝ) + 2) ^ 2 * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have he_le : (e : ℝ) + 2 ≤ (h.factorization p : ℝ) + 4 := by
      have : (e : ℝ) ≤ (h.factorization p : ℝ) + 1 := by exact_mod_cast he
      linarith only [this]
    have hlog_bd : ∀ j ∈ Finset.range 3, |Real.log ((p ^ (e + j) : ℕ) : ℝ)| ≤ ((h.factorization p : ℝ) + 4) * Real.log (p : ℝ) := fun j hj => by
      push_cast; rw [Real.log_pow, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlp_nn)]
      have : ((e + j : ℕ) : ℝ) ≤ (h.factorization p : ℝ) + 4 := by
        have := Finset.mem_range.mp hj; have : e + j ≤ h.factorization p + 4 := by omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right this hlp_nn
    have hb0 := hpt (fun _ => 1) 1 zero_le_one (fun _ _ => by simp)
    have hb1 := hpt (fun m => Real.log (m : ℝ)) (((h.factorization p : ℝ) + 4) * Real.log (p : ℝ)) (by positivity) hlog_bd
    have hb2 := hpt (fun m => (Real.log (m : ℝ)) ^ 2) ((((h.factorization p : ℝ) + 4) * Real.log (p : ℝ)) ^ 2) (by positivity)
      (fun j hj => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlog_bd j hj) 2)
    have hsq_le : ((e : ℝ) + 2) ^ 2 ≤ ((h.factorization p : ℝ) + 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) he_le 2
    set A : ℝ := (h.factorization p : ℝ) + 4
    have hA1 : (1 : ℝ) ≤ A := by dsimp only [A]; linarith only [Nat.cast_nonneg (α := ℝ) (h.factorization p)]
    have hA2 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
    have hA2_le4 : A ^ 2 ≤ A ^ 4 := by nlinarith only [hA2]
    have hA3_le4 : A ^ 3 ≤ A ^ 4 := by
      have hA3 : 0 ≤ A ^ 3 := by positivity
      nlinarith only [hA1, hA3]
    have h1' : 3 * ((e : ℝ) + 2) ^ 2 * 1 ≤ 3 * A ^ 4 := by nlinarith only [hsq_le, hA2_le4]
    have h2' : 3 * ((e : ℝ) + 2) ^ 2 * (A * Real.log (p : ℝ)) ≤ 3 * A ^ 4 * Real.log (p : ℝ) := by
      have : ((e : ℝ) + 2) ^ 2 * A ≤ A ^ 3 := by nlinarith only [hsq_le, hA1]
      nlinarith only [this, hA3_le4, hlp_nn]
    have h3' : (1 / 2 : ℝ) * (3 * ((e : ℝ) + 2) ^ 2 * (A * Real.log (p : ℝ)) ^ 2) ≤
        2 * A ^ 4 * (Real.log (p : ℝ)) ^ 2 := by
      have : ((e : ℝ) + 2) ^ 2 * A ^ 2 ≤ A ^ 4 := by nlinarith only [hsq_le, hA1]
      nlinarith only [this, sq_nonneg (Real.log (p : ℝ))]
    nlinarith only [hb0, hb1, hb2, h1', h2', h3', hA1, hlp_nn]
  have hfq_bd : ∀ k : ℕ, k ≤ h.factorization p + 1 →
      t3Norm (scsFqT3 h (p ^ k)) ≤ 32 * ((h.factorization p : ℝ) + 4) ^ 4 * (1 + Real.log (p : ℝ)) ^ 2 := fun k hk => by
    rcases k with _ | k'
    · rw [pow_zero, scsFqT3_one, t3Norm_one]
      have hA1 : (1 : ℝ) ≤ (h.factorization p : ℝ) + 4 := by linarith only [Nat.cast_nonneg (α := ℝ) (h.factorization p)]
      have h1 : (1 : ℝ) ≤ ((h.factorization p : ℝ) + 4) ^ 4 := one_le_pow₀ hA1
      have h2 : (1 : ℝ) ≤ (1 + Real.log (p : ℝ)) ^ 2 := one_le_pow₀ (by linarith only [hlp_nn])
      nlinarith only [h1, h2]
    · unfold t3Norm scsFqT3; dsimp only
      rw [scsApSum_prime_pow hh hp (by omega : 1 ≤ k' + 1),
        scsApSum_prime_pow hh hp (by omega : 1 ≤ k' + 1),
        scsApSum_prime_pow hh hp (by omega : 1 ≤ k' + 1)]
      by_cases hle : k' + 1 ≤ h.factorization p
      · simp only [if_pos hle]
        exact (hloc_bd (k' + 1) hk).trans (by nlinarith only [hloc_bd (k' + 1) hk,
          show (0 : ℝ) ≤ ((h.factorization p : ℝ) + 4) ^ 4 * (1 + Real.log (p : ℝ)) ^ 2 by positivity])
      · simp only [if_neg hle]
        have hfac : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith only [hp_ge2])]; linarith only [hp_ge2]
        have hfac_pos : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos hp_pos (by linarith only [hp_ge2])
        have h1p : (1 / (p : ℝ)) ≤ 1 := (div_le_one hp_pos).mpr (by linarith only [hp_ge2])
        have hcomb : ∀ w : ℕ → ℝ,
            |((p : ℝ) / ((p : ℝ) - 1)) * (scsLocalP p (h.factorization p) w - (1 / (p : ℝ)) * scsLocalP p (h.factorization p + 1) w)| ≤
            2 * (|scsLocalP p (h.factorization p) w| + |scsLocalP p (h.factorization p + 1) w|) := fun w => by
          rw [abs_mul, abs_of_pos hfac_pos]
          have hsub := abs_sub (scsLocalP p (h.factorization p) w) ((1 / (p : ℝ)) * scsLocalP p (h.factorization p + 1) w)
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ))] at hsub
          have hmul : (1 / (p : ℝ)) * |scsLocalP p (h.factorization p + 1) w| ≤ |scsLocalP p (h.factorization p + 1) w| :=
            mul_le_of_le_one_left (abs_nonneg _) h1p
          have hsum_le : |scsLocalP p (h.factorization p) w - (1 / (p : ℝ)) * scsLocalP p (h.factorization p + 1) w| ≤
              |scsLocalP p (h.factorization p) w| + |scsLocalP p (h.factorization p + 1) w| := by
            linarith only [hsub, hmul]
          exact mul_le_mul hfac hsum_le (abs_nonneg _) (by norm_num)
        have hb_a := hloc_bd (h.factorization p) (Nat.le_succ _)
        have hb_a1 := hloc_bd (h.factorization p + 1) le_rfl
        linarith only [hcomb (fun _ => 1), hcomb (fun m => Real.log (m : ℝ)), hcomb (fun m => (Real.log (m : ℝ)) ^ 2), hb_a, hb_a1]
  rw [scsBhT3_prime_pow hp hv]
  unfold t3Norm; dsimp only
  have htri : ∀ x y : ScsT3,
      |x.1 - y.1| + |x.2.1 - y.2.1| + (1 / 2 : ℝ) * |x.2.2 - y.2.2| ≤ t3Norm x + t3Norm y := fun x y => by
    unfold t3Norm; linarith only [abs_sub x.1 y.1, abs_sub x.2.1 y.2.1, abs_sub x.2.2 y.2.2]
  exact (htri _ _).trans (by linarith only [hfq_bd v hva, hfq_bd (v - 1) (by omega)])

/-! ### 3. Absolute convergence `∑' d, t3Norm (scsBhT3 h d) / d^(5/12) ≤ C_δ * h^δ` -/

/-- Prime-factorization multiplicativity of `t3Norm (scsBhT3 h d)`:
bounded by `∏_{p ∣ d} t3Norm (scsBhT3 h (p^(v_p(d))))` and `= 0` if `∃ p, v_p(d) ≥ v_p(h) + 2`! -/
theorem t3Norm_scsBhT3_le_prod_primeFactors {h d : ℕ} (hh : 1 ≤ h) (hd : 1 ≤ d) :
    t3Norm (scsBhT3 h d) ≤ ∏ p ∈ d.primeFactors, t3Norm (scsBhT3 h (p ^ d.factorization p)) := by
  suffices hgen : ∀ (n d : ℕ), d.primeFactors.card = n → 1 ≤ d →
      t3Norm (scsBhT3 h d) ≤ ∏ p ∈ d.primeFactors, t3Norm (scsBhT3 h (p ^ d.factorization p)) from
    hgen d.primeFactors.card d rfl hd
  intro n
  induction n with
  | zero =>
    intro d hcard hd1
    have hd_eq : d = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have := Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩; omega
    subst hd_eq; simp [scsBhT3_one, t3Norm_one]
  | succ n ih =>
    intro d hcard hd1
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < d.primeFactors.card)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    set e := d.factorization p
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ hp_mem))
    set d' := ordCompl[p] d
    have hd_eq : p ^ e * d' = d := Nat.ordProj_mul_ordCompl_eq_self d p
    have hd'1 : 1 ≤ d' := Nat.pos_of_ne_zero (Nat.ordCompl_pos p (by omega)).ne'
    have hcop : (p ^ e).Coprime d' := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left e
    have hpf : d.primeFactors = insert p d'.primeFactors := by
      rw [← hd_eq, Nat.primeFactors_mul (pow_pos hp.pos e).ne' (by omega),
        Nat.primeFactors_pow p (by omega), hp.primeFactors]; ext q; simp
    have hp_notin : p ∉ d'.primeFactors := fun h => Nat.not_dvd_ordCompl hp (by omega) (Nat.dvd_of_mem_primeFactors h)
    have hcard' : d'.primeFactors.card = n := by rw [hpf, Finset.card_insert_of_notMem hp_notin] at hcard; omega
    rw [← hd_eq, scsBhT3_mul_of_coprime hh (pow_pos hp.pos e) hd'1 hcop]
    refine (t3Norm_mul_le _ _).trans ?_
    rw [hd_eq, hpf, Finset.prod_insert hp_notin]
    refine mul_le_mul_of_nonneg_left ((ih d' hcard' hd'1).trans_eq ?_) (t3Norm_nonneg _)
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : q ≠ p := fun heq => hp_notin (heq ▸ hq)
    have hfq : d.factorization q = d'.factorization q := by
      rw [← hd_eq, Nat.factorization_mul (pow_pos hp.pos e).ne' (by omega), Finsupp.coe_add, Pi.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
    rw [hfq]

set_option maxHeartbeats 1200000 in
/-- Uniform `h^δ` bound on the `5/12`-weighted series `∑' d, t3Norm (scsBhT3 h d) / d^(5/12)`! -/
theorem summable_and_tsum_t3Norm_scsBhT3 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ h : ℕ, 1 ≤ h →
      Summable (fun d : ℕ => t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) ∧
      (∑' d : ℕ, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) ≤ C_B * (h : ℝ) ^ δ := by
  -- Step 1: Uniform bound for `p ∤ h`: `5 (1 + log p)^2 / p^(17/12) ≤ 2000 / p^(5/4)`!
  have hlog_rpow : ∀ t : ℝ, 1 ≤ t → 1 + Real.log t ≤ 12 * t ^ ((1 : ℝ) / 12) := fun t ht => by
    have ht_pos : 0 < t := by linarith only [ht]
    have h1 : Real.log t / 12 ≤ t ^ ((1 : ℝ) / 12) - 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < t ^ ((1 : ℝ) / 12) by positivity)
      rw [Real.log_rpow ht_pos] at this; linarith only [this]
    have ht12 : (1 : ℝ) ≤ t ^ ((1 : ℝ) / 12) := Real.one_le_rpow ht (by norm_num)
    linarith only [h1, ht12]
  have hp_not_dvd_bd : ∀ (h p : ℕ), 1 ≤ h → p.Prime → ¬ p ∣ h →
      t3Norm (scsBhT3 h p) / (p : ℝ) ^ ((5 : ℝ) / 12) ≤ 720 / (p : ℝ) ^ ((5 : ℝ) / 4) := fun h p hh hp hndvd => by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp1]
    have h1 := t3Norm_scsBhT3_prime_not_dvd hh hp hndvd
    have h2 : (1 + Real.log (p : ℝ)) ^ 2 ≤ 144 * (p : ℝ) ^ ((1 : ℝ) / 6) := by
      calc (1 + Real.log (p : ℝ)) ^ 2 ≤ (12 * (p : ℝ) ^ ((1 : ℝ) / 12)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [Real.log_nonneg hp1]) (hlog_rpow (p : ℝ) hp1) 2
        _ = 144 * ((p : ℝ) ^ ((1 : ℝ) / 12)) ^ 2 := by ring
        _ = 144 * (p : ℝ) ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le]; congr 2; norm_num
    calc t3Norm (scsBhT3 h p) / (p : ℝ) ^ ((5 : ℝ) / 12)
        ≤ (5 * (1 + Real.log (p : ℝ)) ^ 2 / (p : ℝ)) / (p : ℝ) ^ ((5 : ℝ) / 12) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ (5 * (144 * (p : ℝ) ^ ((1 : ℝ) / 6)) / (p : ℝ)) / (p : ℝ) ^ ((5 : ℝ) / 12) := by gcongr
      _ = 720 * ((p : ℝ) ^ ((1 : ℝ) / 6) / ((p : ℝ) * (p : ℝ) ^ ((5 : ℝ) / 12))) := by ring
      _ = 720 / (p : ℝ) ^ ((5 : ℝ) / 4) := by
          have hexp : (p : ℝ) * (p : ℝ) ^ ((5 : ℝ) / 12) = (p : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) ^ ((5 : ℝ) / 4) := by
            calc (p : ℝ) * (p : ℝ) ^ ((5 : ℝ) / 12) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ ((5 : ℝ) / 12) := by rw [Real.rpow_one]
              _ = (p : ℝ) ^ ((1 : ℝ) + (5 : ℝ) / 12) := (Real.rpow_add hp_pos _ _).symm
              _ = (p : ℝ) ^ ((1 : ℝ) / 6 + (5 : ℝ) / 4) := by congr 1; norm_num
              _ = (p : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) ^ ((5 : ℝ) / 4) := Real.rpow_add hp_pos _ _
          rw [hexp]; field_simp [hp_pos.ne', (show (p : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 by positivity),
            (show (p : ℝ) ^ ((5 : ℝ) / 4) ≠ 0 by positivity)]
  -- Step 2: Uniform `p^δ` bound at `p ∣ h`!
  -- For `p ≥ 2`, `a ≥ 1`: `1 + ∑_{v=1}^{a+1} 64 (a+4)^4 (1 + log p)^2 / p^(5v/12) ≤ 200 (a+4)^5 (1 + log p)^2`.
  -- Choose `δ₀ = min δ 1 > 0` and finite cutoff `P₀` so for `p ≥ P₀`, `200 (a+4)^5 (1 + log p)^2 ≤ (p^a)^δ₀`!
  set δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
  have hev_p : ∀ᶠ x : ℝ in atTop, 200 * (1 + Real.log x) ^ 2 * (1 + 5 / δ₀) ^ 5 ≤ x ^ (δ₀ / 2) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show 0 < δ₀ / 2 by positivity)).bound
      (show (0 : ℝ) < 1 / (800 * (1 + 5 / δ₀) ^ 5 + 1) by positivity)
    filter_upwards [ho, eventually_ge_atTop (Real.exp 2)] with x hx hx2
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx2
    have hlog1 : 1 ≤ Real.log x := by
      have : Real.exp 1 ≤ x := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans hx2
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith only [hlog1]) 2),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx
    have h1 : (1 + Real.log x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by nlinarith only [hlog1]
    have h2 : (800 * (1 + 5 / δ₀) ^ 5 + 1) * (Real.log x) ^ 2 ≤ x ^ (δ₀ / 2) := by
      have hpos : (0 : ℝ) < 800 * (1 + 5 / δ₀) ^ 5 + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hx hpos.le
      rwa [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at this
    nlinarith only [h1, h2, show (0 : ℝ) ≤ (1 + 5 / δ₀) ^ 5 by positivity, sq_nonneg (Real.log x)]
  obtain ⟨P₀_real, hP₀⟩ := Filter.eventually_atTop.mp hev_p
  set P₀ : ℕ := max 2 ⌈P₀_real⌉₊
  -- Elementary inequality: `(a + 4)^5 ≤ (1 + 5 / (δ₀ / 2 * log 2))^5 * 2^(a * δ₀ / 2)` for ALL `a ≥ 1`,
  -- Wait: even simpler! `∀ t > 0, (t + 4) ≤ (1 + 4/t) * t ≤ 5 * t` for `t ≥ 1`, and `∀ u ≥ 0, u ≤ exp(u)`,
  -- so for `α = δ₀ * log 2 / 10 > 0`: `a + 4 ≤ (1 + 4) * a = 5 * a ≤ (5 / α) * exp(α * a) = (5 / α) * 2^(a * δ₀ / 10)`!
  -- Raising to the 5th power: `(a + 4)^5 ≤ (5 / α)^5 * 2^(a * δ₀ / 2) ≤ (5 / α)^5 * (p^a)^(δ₀ / 2)` for ALL `p ≥ 2, a ≥ 1`!!
  set α : ℝ := δ₀ * Real.log 2 / 10
  have hα_pos : 0 < α := by dsimp only [α]; exact div_pos (mul_pos hδ₀_pos (Real.log_pos one_lt_two)) (by norm_num)
  have ha4_bound : ∀ (p a : ℕ), p.Prime → 1 ≤ a →
      ((a : ℝ) + 4) ^ 5 ≤ (5 / α) ^ 5 * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) := fun p a hp ha => by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have h1 : (a : ℝ) + 4 ≤ (5 / α) * Real.exp (α * (a : ℝ)) := by
      have hexp : α * (a : ℝ) ≤ Real.exp (α * (a : ℝ)) := by linarith only [Real.add_one_le_exp (α * (a : ℝ))]
      have h5a : (a : ℝ) + 4 ≤ 5 * (a : ℝ) := by linarith only [ha1]
      calc (a : ℝ) + 4 ≤ 5 * (a : ℝ) := h5a
        _ = (5 / α) * (α * (a : ℝ)) := by field_simp [hα_pos.ne']
        _ ≤ (5 / α) * Real.exp (α * (a : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
    have h2 : (Real.exp (α * (a : ℝ))) ^ 5 ≤ ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) := by
      rw [← Real.exp_nat_mul]
      have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hexp_eq : Real.exp ((5 : ℕ) * (α * (a : ℝ))) = ((2 : ℝ) ^ a) ^ (δ₀ / 2) := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ a), Real.log_pow]
        congr 1; dsimp only [α]; push_cast; ring
      rw [hexp_eq, Nat.cast_pow]
      exact Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by norm_num) h2p a) (by positivity)
    calc ((a : ℝ) + 4) ^ 5 ≤ ((5 / α) * Real.exp (α * (a : ℝ))) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      _ = (5 / α) ^ 5 * (Real.exp (α * (a : ℝ))) ^ 5 := mul_pow _ _ 5
      _ ≤ (5 / α) ^ 5 * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  -- Pick `P₁` so that `∀ p ≥ P₁, 200 * (1 + log p)^2 * (5 / α)^5 ≤ p^(δ₀ / 2)`!
  have hev_p1 : ∀ᶠ x : ℝ in atTop, 200 * (1 + Real.log x) ^ 2 * (5 / α) ^ 5 ≤ x ^ (δ₀ / 2) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show 0 < δ₀ / 2 by positivity)).bound
      (show (0 : ℝ) < 1 / (800 * (5 / α) ^ 5 + 1) by positivity)
    filter_upwards [ho, eventually_ge_atTop (Real.exp 2)] with x hx hx2
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx2
    have hlog1 : 1 ≤ Real.log x := by
      have : Real.exp 1 ≤ x := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans hx2
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith only [hlog1]) 2),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx
    have h1 : (1 + Real.log x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by nlinarith only [hlog1]
    have h2 : (800 * (5 / α) ^ 5 + 1) * (Real.log x) ^ 2 ≤ x ^ (δ₀ / 2) := by
      have hpos : (0 : ℝ) < 800 * (5 / α) ^ 5 + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hx hpos.le
      rwa [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at this
    nlinarith only [h1, h2, show (0 : ℝ) ≤ (5 / α) ^ 5 by positivity, sq_nonneg (Real.log x)]
  obtain ⟨P₁_real, hP₁⟩ := Filter.eventually_atTop.mp hev_p1
  set P₁ : ℕ := max 2 ⌈P₁_real⌉₊
  -- Summability of `1 / (n + 1)^(5/4)` gives the convergent tail constant `C_sf`!
  have hsum54 : Summable (fun n : ℕ => (720 : ℝ) / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4)) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ ((5 : ℝ) / 4))) :=
      (Real.summable_one_div_nat_rpow (p := (5 : ℝ) / 4)).mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4))) :=
      h1.comp_injective Nat.succ_injective
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using h2.mul_left (720 : ℝ)
  set C_sf : ℝ := Real.exp (∑' n : ℕ, (720 : ℝ) / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4))
  set C_small : ℝ := (200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5 + 1) ^ P₁
  have hCsf_pos : 0 < C_sf := Real.exp_pos _
  have hCsmall_pos : 0 < C_small := by dsimp only [C_small]; positivity
  refine ⟨C_small * C_sf, mul_pos hCsmall_pos hCsf_pos, fun h hh => ?_⟩
  -- For any finite `S ⊆ ℕ`, prove `∑ d ∈ S, t3Norm (scsBhT3 h d) / d^(5/12) ≤ C_small * C_sf * h^δ`!
  have hfin_bd : ∀ S : Finset ℕ,
      (∑ d ∈ S, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) ≤ C_small * C_sf * (h : ℝ) ^ δ := by
    intro S
    -- Filter out `d = 0` and any `d` with `∃ p, v_p(d) ≥ v_p(h) + 2` (all contribute 0)!
    set N := max 1 (S.sup id)
    set Pr := (Finset.Icc 1 N).filter Nat.Prime
    -- Define the finite product over `p ∈ Pr`:
    let f_p (p : ℕ) : ℝ :=
      1 + ∑ v ∈ Finset.Icc 1 (h.factorization p + 1), t3Norm (scsBhT3 h (p ^ v)) / ((p ^ v : ℕ) : ℝ) ^ ((5 : ℝ) / 12)
    have hfp_ge1 : ∀ p, 1 ≤ f_p p := fun p => by
      dsimp only [f_p]
      have hnn : 0 ≤ ∑ v ∈ Finset.Icc 1 (h.factorization p + 1),
          t3Norm (scsBhT3 h (p ^ v)) / ((p ^ v : ℕ) : ℝ) ^ ((5 : ℝ) / 12) :=
        Finset.sum_nonneg fun v _ => div_nonneg (t3Norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith only [hnn]
    -- Step A: `∑_{d ∈ S} t3Norm (scsBhT3 h d) / d^(5/12) ≤ ∏_{p ∈ Pr} f_p p`!
    -- Expand `∏_{p ∈ Pr} (∑_{v ∈ range (h.factorization p + 2)} g p v)` over functions `e : Pr → ℕ`!
    let g_p (p v : ℕ) : ℝ :=
      if v = 0 then 1 else t3Norm (scsBhT3 h (p ^ v)) / ((p ^ v : ℕ) : ℝ) ^ ((5 : ℝ) / 12)
    have hfp_eq : ∀ p, f_p p = ∑ v ∈ Finset.range (h.factorization p + 2), g_p p v := fun p => by
      have hsplit : Finset.range (h.factorization p + 2) = insert 0 (Finset.Icc 1 (h.factorization p + 1)) := by
        ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      dsimp only [f_p, g_p]; rw [if_pos rfl]; congr 1
      refine Finset.sum_congr rfl fun v hv => by rw [if_neg (by have := (Finset.mem_Icc.mp hv).1; omega)]
    have hS_le_prod : (∑ d ∈ S, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) ≤ ∏ p ∈ Pr, f_p p := by
      -- Restrict `S` to `S' := S.filter (fun d => 1 ≤ d ∧ ∀ p ∈ d.primeFactors, d.factorization p ≤ h.factorization p + 1)`!
      set S' := S.filter (fun d => 1 ≤ d ∧ ∀ p ∈ d.primeFactors, d.factorization p ≤ h.factorization p + 1)
      have hS_eq : (∑ d ∈ S, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) =
          ∑ d ∈ S', t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
        by_cases hd0 : d = 0
        · rw [hd0]; simp [scsBhT3, t3Norm_zero]
        · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hex : ∃ p ∈ d.primeFactors, h.factorization p + 2 ≤ d.factorization p := by
            by_contra hall; push Not at hall
            exact hnot (Finset.mem_filter.mpr ⟨hd, hd1, fun p hp => by have := hall p hp; omega⟩)
          obtain ⟨p, hpm, hge⟩ := hex
          have h0 : t3Norm (scsBhT3 h d) = 0 := by
            have hle := t3Norm_scsBhT3_le_prod_primeFactors hh hd1
            have hfac0 : t3Norm (scsBhT3 h (p ^ d.factorization p)) = 0 := by
              rw [scsBhT3_prime_pow_eq_zero hh (Nat.prime_of_mem_primeFactors hpm) hge, t3Norm_zero]
            have hprod0 : (∏ q ∈ d.primeFactors, t3Norm (scsBhT3 h (q ^ d.factorization q))) = 0 :=
              Finset.prod_eq_zero hpm hfac0
            rw [hprod0] at hle; exact le_antisymm hle (t3Norm_nonneg _)
          rw [h0, zero_div]
      rw [hS_eq]
      -- Expand `∏ p ∈ Pr, f_p p = ∑ e ∈ Fintype.piFinset (fun p : Pr => Finset.range (h.factorization p.1 + 2)), ∏ p : Pr, g_p p.1 (e p)`!
      have hprod_exp : (∏ p ∈ Pr, f_p p) =
          ∑ e ∈ Fintype.piFinset (fun p : Pr => Finset.range (h.factorization p.1 + 2)),
            ∏ p : Pr, g_p p.1 (e p) := by
        have h1 : (∏ p ∈ Pr, f_p p) = ∏ p : Pr, ∑ v ∈ Finset.range (h.factorization p.1 + 2), g_p p.1 v := by
          rw [← Finset.prod_coe_sort Pr f_p]; exact Finset.prod_congr rfl fun p _ => hfp_eq p.1
        rw [h1, Finset.prod_univ_sum]
      rw [hprod_exp]
      -- Inject `d ∈ S'` into `e_d : Pr → ℕ` via `e_d p = d.factorization p.1`!
      let emb (d : ℕ) : (p : Pr) → ℕ := fun p => d.factorization p.1
      have hmaps : ∀ d ∈ S', emb d ∈ Fintype.piFinset (fun p : Pr => Finset.range (h.factorization p.1 + 2)) := fun d hd => by
        obtain ⟨_, hd1, hvp⟩ := Finset.mem_filter.mp hd
        refine Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr ?_
        dsimp only [emb]
        by_cases hmem : p.1 ∈ d.primeFactors
        · have := hvp p.1 hmem; omega
        · have h0 : d.factorization p.1 = 0 := by
            by_contra hne; exact hmem (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne)
          omega
      have hinj : Set.InjOn emb (S' : Set ℕ) := fun d₁ hd₁ d₂ hd₂ heq => by
        obtain ⟨hd1S, hd1_1, _⟩ := Finset.mem_filter.mp hd₁
        obtain ⟨hd2S, hd2_1, _⟩ := Finset.mem_filter.mp hd₂
        apply Nat.eq_of_factorization_eq (by omega) (by omega)
        intro q
        by_cases hq_mem : q ∈ Pr
        · exact congrFun heq ⟨q, hq_mem⟩
        · have h1 : d₁.factorization q = 0 := by
            by_contra hne
            have hqm : q ∈ d₁.primeFactors := Nat.support_factorization d₁ ▸ Finsupp.mem_support_iff.mpr hne
            have hqN : q ≤ N := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqm)).trans
              ((Finset.le_sup (f := id) hd1S).trans (le_max_right 1 _))
            exact hq_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hqm).pos, hqN⟩,
              Nat.prime_of_mem_primeFactors hqm⟩)
          have h2 : d₂.factorization q = 0 := by
            by_contra hne
            have hqm : q ∈ d₂.primeFactors := Nat.support_factorization d₂ ▸ Finsupp.mem_support_iff.mpr hne
            have hqN : q ≤ N := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqm)).trans
              ((Finset.le_sup (f := id) hd2S).trans (le_max_right 1 _))
            exact hq_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hqm).pos, hqN⟩,
              Nat.prime_of_mem_primeFactors hqm⟩)
          rw [h1, h2]
      have hterm_le : ∀ d ∈ S',
          t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12) ≤ ∏ p : Pr, g_p p.1 (emb d p) := fun d hd => by
        obtain ⟨hdS, hd1, _⟩ := Finset.mem_filter.mp hd
        have hpf_sub : d.primeFactors ⊆ Pr := fun p hp => by
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hpN : p ≤ N := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans
            ((Finset.le_sup (f := id) hdS).trans (le_max_right 1 _))
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, hpN⟩, hp_pr⟩
        have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℝ) := by
          have hnat : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
            have := Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0)
            rw [Finsupp.prod, Nat.support_factorization] at this; exact this.symm
          conv_lhs => rw [hnat]
          rw [Nat.cast_prod]
        have hrpow_prod : (d : ℝ) ^ ((5 : ℝ) / 12) = ∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℝ) ^ ((5 : ℝ) / 12) := by
          rw [hd_prod]
          have haux : ∀ (T : Finset ℕ) (φ : ℕ → ℝ), (∀ p ∈ T, 0 ≤ φ p) →
              (∏ p ∈ T, φ p) ^ ((5 : ℝ) / 12) = ∏ p ∈ T, (φ p) ^ ((5 : ℝ) / 12) := by
            intro T φ
            induction T using Finset.induction with
            | empty => intro _; simp
            | insert q T hq ih =>
              intro hnn
              rw [Finset.prod_insert hq, Finset.prod_insert hq,
                Real.mul_rpow (hnn q (Finset.mem_insert_self _ _))
                  (Finset.prod_nonneg fun r hr => hnn r (Finset.mem_insert_of_mem hr)),
                ih (fun r hr => hnn r (Finset.mem_insert_of_mem hr))]
          exact haux d.primeFactors _ (fun _ _ => Nat.cast_nonneg _)
        have hprod_eq : (∏ p : Pr, g_p p.1 (emb d p)) =
            ∏ p ∈ d.primeFactors, t3Norm (scsBhT3 h (p ^ d.factorization p)) / ((p ^ d.factorization p : ℕ) : ℝ) ^ ((5 : ℝ) / 12) := by
          rw [Finset.prod_coe_sort Pr (fun p => g_p p (d.factorization p))]
          have hsub_eq : (∏ p ∈ d.primeFactors, g_p p (d.factorization p)) = ∏ p ∈ Pr, g_p p (d.factorization p) :=
            Finset.prod_subset hpf_sub fun p _ hnot => by
              have h0 : d.factorization p = 0 := by
                by_contra hne; exact hnot (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne)
              show g_p p (d.factorization p) = 1
              dsimp only [g_p]; rw [ite_eq_left h0]
          rw [← hsub_eq]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hne : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ hp)
          dsimp only [g_p]; rw [ite_eq_right hne]
        rw [hprod_eq, Finset.prod_div_distrib, ← hrpow_prod]
        exact div_le_div_of_nonneg_right (t3Norm_scsBhT3_le_prod_primeFactors hh hd1) (by positivity)
      calc (∑ d ∈ S', t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12))
          ≤ ∑ d ∈ S', ∏ p : Pr, g_p p.1 (emb d p) := Finset.sum_le_sum hterm_le
        _ = ∑ e ∈ S'.image emb, ∏ p : Pr, g_p p.1 (e p) :=
            (Finset.sum_image (f := fun e : (p : Pr) → ℕ => ∏ p : Pr, g_p p.1 (e p)) (fun x hx y hy h' => hinj hx hy h')).symm
        _ ≤ ∑ e ∈ Fintype.piFinset (fun p : Pr => Finset.range (h.factorization p.1 + 2)),
              ∏ p : Pr, g_p p.1 (e p) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun e _ _ =>
              Finset.prod_nonneg fun p _ => by
                dsimp only [g_p]; split_ifs
                · exact zero_le_one
                · exact div_nonneg (t3Norm_nonneg _) (by positivity)
    -- Step B: Split `∏_{p ∈ Pr} f_p p` into `p ∣ h` and `p ∤ h`!
    refine hS_le_prod.trans ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Pr (fun p => p ∣ h)]
    have hpart_h : (∏ p ∈ Pr.filter (fun p => p ∣ h), f_p p) ≤ C_small * (h : ℝ) ^ δ := by
      have hsub_h : Pr.filter (fun p => p ∣ h) ⊆ h.primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2, by omega⟩
      have hle_all : (∏ p ∈ Pr.filter (fun p => p ∣ h), f_p p) ≤ ∏ p ∈ h.primeFactors, f_p p :=
        real_prod_le_prod_of_subset_of_one_le hsub_h fun p _ => hfp_ge1 p
      refine hle_all.trans ?_
      have hpt_h : ∀ p ∈ h.primeFactors, f_p p ≤
          (if p < P₁ then 200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5 + 1 else 1) *
            ((p ^ h.factorization p : ℕ) : ℝ) ^ δ₀ := fun p hp => by
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
        set a := h.factorization p
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization h ▸ hp))
        have hfp_ub : f_p p ≤ 200 * ((a : ℝ) + 4) ^ 5 * (1 + Real.log (p : ℝ)) ^ 2 := by
          dsimp only [f_p]
          have hsum_le : (∑ v ∈ Finset.Icc 1 (a + 1), t3Norm (scsBhT3 h (p ^ v)) / ((p ^ v : ℕ) : ℝ) ^ ((5 : ℝ) / 12)) ≤
              ((a : ℝ) + 1) * (64 * ((a : ℝ) + 4) ^ 4 * (1 + Real.log (p : ℝ)) ^ 2) := by
            calc _ ≤ ∑ _v ∈ Finset.Icc 1 (a + 1), (64 * ((a : ℝ) + 4) ^ 4 * (1 + Real.log (p : ℝ)) ^ 2) :=
                  Finset.sum_le_sum fun v hv =>
                    (div_le_self (t3Norm_nonneg _) (Real.one_le_rpow (by exact_mod_cast pow_pos hp_pr.pos v) (by norm_num))).trans
                      (t3Norm_scsBhT3_prime_pow_le hh hp_pr (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hv).2)
              _ = ((a + 1 : ℕ) : ℝ) * (64 * ((a : ℝ) + 4) ^ 4 * (1 + Real.log (p : ℝ)) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
              _ = _ := by push_cast; ring
          have hA1 : (1 : ℝ) ≤ (a : ℝ) + 4 := by linarith only [Nat.cast_nonneg (α := ℝ) a]
          have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
          have h1_le : (1 : ℝ) ≤ ((a : ℝ) + 4) ^ 5 * (1 + Real.log (p : ℝ)) ^ 2 :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ (by linarith only [hlp_nn]))
          nlinarith only [hsum_le, h1_le, show (0 : ℝ) ≤ ((a : ℝ) + 4) ^ 4 * (1 + Real.log (p : ℝ)) ^ 2 by positivity]
        have hpa_ge_p : (p : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_self_pow (by omega : a ≠ 0) p
        have hsplit_pa : ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) = ((p ^ a : ℕ) : ℝ) ^ δ₀ := by
          rw [← Real.rpow_add (by exact_mod_cast pow_pos hp_pr.pos a)]; congr 1; ring
        have h2 := ha4_bound p a hp_pr ha1
        by_cases hlt : p < P₁
        · rw [if_pos hlt]
          have hlog_le : Real.log (p : ℝ) ≤ Real.log (P₁ : ℝ) :=
            Real.log_le_log (by exact_mod_cast hp_pr.pos) (by exact_mod_cast hlt.le)
          have h1pa : (1 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) :=
            Real.one_le_rpow (by exact_mod_cast pow_pos hp_pr.pos a) (by positivity)
          calc f_p p ≤ 200 * ((a : ℝ) + 4) ^ 5 * (1 + Real.log (p : ℝ)) ^ 2 := hfp_ub
            _ ≤ 200 * ((5 / α) ^ 5 * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2)) * (1 + Real.log (P₁ : ℝ)) ^ 2 := by
                have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
                have hsq : (1 + Real.log (p : ℝ)) ^ 2 ≤ (1 + Real.log (P₁ : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (by linarith only [hlp_nn]) (by linarith only [hlog_le]) 2
                exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hsq (by positivity) (by positivity)
            _ = (200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5) * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) := by ring
            _ ≤ (200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5 + 1) * (((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2)) := by
                have hA0 : 0 ≤ 200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5 := by positivity
                have hB0 : 0 ≤ ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) := by positivity
                have hBsq : ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) ≤ ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) :=
                  le_mul_of_one_le_right hB0 h1pa
                exact mul_le_mul (by linarith) hBsq hB0 (by linarith)
            _ = _ := by rw [hsplit_pa]
        · rw [if_neg hlt, one_mul]
          have hp_ge : P₁_real ≤ (p : ℝ) :=
            (Nat.le_ceil P₁_real).trans (by exact_mod_cast (le_max_right 2 ⌈P₁_real⌉₊).trans (by omega : P₁ ≤ p))
          have hbig := hP₁ (p : ℝ) hp_ge
          have hp_rpow : (p : ℝ) ^ (δ₀ / 2) ≤ ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) :=
            Real.rpow_le_rpow (by exact_mod_cast hp_pr.pos.le) hpa_ge_p (by positivity)
          calc f_p p ≤ 200 * ((a : ℝ) + 4) ^ 5 * (1 + Real.log (p : ℝ)) ^ 2 := hfp_ub
            _ ≤ 200 * ((5 / α) ^ 5 * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2)) * (1 + Real.log (p : ℝ)) ^ 2 := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
            _ = (200 * (1 + Real.log (p : ℝ)) ^ 2 * (5 / α) ^ 5) * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) := by ring
            _ ≤ (p : ℝ) ^ (δ₀ / 2) * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) := mul_le_mul_of_nonneg_right hbig (by positivity)
            _ ≤ ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) * ((p ^ a : ℕ) : ℝ) ^ (δ₀ / 2) := mul_le_mul_of_nonneg_right hp_rpow (by positivity)
            _ = ((p ^ a : ℕ) : ℝ) ^ δ₀ := hsplit_pa
      calc (∏ p ∈ h.primeFactors, f_p p)
          ≤ ∏ p ∈ h.primeFactors,
              ((if p < P₁ then 200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5 + 1 else 1) *
                ((p ^ h.factorization p : ℕ) : ℝ) ^ δ₀) :=
            real_prod_le_prod _ (fun p _ => by linarith only [hfp_ge1 p]) hpt_h
        _ = (∏ p ∈ h.primeFactors, if p < P₁ then 200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5 + 1 else 1) *
            (∏ p ∈ h.primeFactors, ((p ^ h.factorization p : ℕ) : ℝ) ^ δ₀) := Finset.prod_mul_distrib
        _ ≤ C_small * (h : ℝ) ^ δ := by
            have hleft : (∏ p ∈ h.primeFactors, if p < P₁ then 200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5 + 1 else 1) ≤ C_small := by
              rw [← Finset.prod_filter]
              have hcard : (h.primeFactors.filter (fun p => p < P₁)).card ≤ P₁ :=
                (Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans_eq (Finset.card_range P₁)
              rw [Finset.prod_const]
              have hbase1 : 1 ≤ 200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5 + 1 := by
                have h0 : 0 ≤ 200 * (1 + Real.log (P₁ : ℝ)) ^ 2 * (5 / α) ^ 5 := by positivity
                linarith only [h0]
              exact pow_le_pow_right₀ hbase1 hcard
            have hright : (∏ p ∈ h.primeFactors, ((p ^ h.factorization p : ℕ) : ℝ) ^ δ₀) ≤ (h : ℝ) ^ δ := by
              rw [← real_finset_prod_rpow _ _ _ (fun _ _ => Nat.cast_nonneg _), ← Nat.cast_prod]
              have hprod_h : (∏ p ∈ h.primeFactors, p ^ h.factorization p) = h := by
                have := Nat.prod_factorization_pow_eq_self (by omega : h ≠ 0)
                rw [Finsupp.prod, Nat.support_factorization] at this; exact this
              rw [hprod_h]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh) hδ₀_le
            exact mul_le_mul hleft hright (Finset.prod_nonneg fun _ _ => by positivity) hCsmall_pos.le
    have hpart_sf : (∏ p ∈ Pr.filter (fun p => ¬ p ∣ h), f_p p) ≤ C_sf := by
      have hpt_sf : ∀ p ∈ Pr.filter (fun p => ¬ p ∣ h), f_p p ≤ Real.exp (720 / (p : ℝ) ^ ((5 : ℝ) / 4)) := fun p hp => by
        have hp_pr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hndvd : ¬ p ∣ h := (Finset.mem_filter.mp hp).2
        have ha0 : h.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
        have hfp1 : f_p p = 1 + t3Norm (scsBhT3 h p) / (p : ℝ) ^ ((5 : ℝ) / 12) := by
          dsimp only [f_p]; rw [ha0, zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one]
        rw [hfp1]
        have hbd := hp_not_dvd_bd h p hh hp_pr hndvd
        have hexp := Real.add_one_le_exp (720 / (p : ℝ) ^ ((5 : ℝ) / 4))
        linarith only [hbd, hexp]
      calc (∏ p ∈ Pr.filter (fun p => ¬ p ∣ h), f_p p)
          ≤ ∏ p ∈ Pr.filter (fun p => ¬ p ∣ h), Real.exp (720 / (p : ℝ) ^ ((5 : ℝ) / 4)) :=
            real_prod_le_prod _ (fun p _ => by linarith only [hfp_ge1 p]) hpt_sf
        _ = Real.exp (∑ p ∈ Pr.filter (fun p => ¬ p ∣ h), 720 / (p : ℝ) ^ ((5 : ℝ) / 4)) := (Real.exp_sum _ _).symm
        _ ≤ C_sf := by
            apply Real.exp_le_exp.mpr
            have hshift : (∑ p ∈ Pr.filter (fun p => ¬ p ∣ h), (720 : ℝ) / (p : ℝ) ^ ((5 : ℝ) / 4)) =
                ∑ k ∈ (Pr.filter (fun p => ¬ p ∣ h)).image (fun p : ℕ => p - 1), (720 : ℝ) / ((k : ℝ) + 1) ^ ((5 : ℝ) / 4) := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun p hp => ?_
                have hp1 : 1 ≤ p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
                have hpeq : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by rw [Nat.cast_sub hp1, Nat.cast_one]; ring
                rw [hpeq]
              · intro x hx y hy heq
                dsimp only at heq
                have hx1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.pos
                have hy1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.pos
                omega
            rw [hshift]
            exact hsum54.sum_le_tsum _ (fun k _ => by positivity)
    calc (∏ p ∈ Pr.filter (fun p => p ∣ h), f_p p) * (∏ p ∈ Pr.filter (fun p => ¬ p ∣ h), f_p p)
        ≤ (C_small * (h : ℝ) ^ δ) * C_sf :=
          mul_le_mul hpart_h hpart_sf (Finset.prod_nonneg fun p _ => by linarith only [hfp_ge1 p]) (by positivity)
      _ = C_small * C_sf * (h : ℝ) ^ δ := by ring
  have hsumm : Summable (fun d : ℕ => t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) :=
    summable_of_sum_le (fun d => div_nonneg (t3Norm_nonneg _) (by positivity)) hfin_bd
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bd⟩

/-! ### 4. Main-term coefficients `scsC0`, `scsC1`, `scsC2`, `scsC3` and strict positivity `0 < scsC3 h` -/

/-- The 3 Möbius-inverted coefficients `B_{h, 2}(d)`, `B_{h, 1}(d)`, `B_{h, 0}(d)` matching `scsApA2`, `scsApA1`, `scsApA0`. -/
def scsBh2 (h d : ℕ) : ℝ := scsTau3A2 * (scsBhT3 h d).1
def scsBh1 (h d : ℕ) : ℝ := scsTau3A1 * (scsBhT3 h d).1 - 2 * scsTau3A2 * (scsBhT3 h d).2.1
def scsBh0 (h d : ℕ) : ℝ :=
  scsTau3A2 * (scsBhT3 h d).2.2 - scsTau3A1 * (scsBhT3 h d).2.1 + scsTau3A0 * (scsBhT3 h d).1

def scsI2 (h : ℕ) : ℝ := ∑' d : ℕ, scsBh2 h d / (d : ℝ)
def scsI1 (h : ℕ) : ℝ := ∑' d : ℕ, scsBh1 h d / (d : ℝ)
def scsI0 (h : ℕ) : ℝ := ∑' d : ℕ, scsBh0 h d / (d : ℝ)

def scsJ2 (h : ℕ) : ℝ := ∑' d : ℕ, scsBh2 h d * Real.log (d : ℝ) / (d : ℝ)
def scsJ1 (h : ℕ) : ℝ := ∑' d : ℕ, scsBh1 h d * Real.log (d : ℝ) / (d : ℝ)
def scsJ0 (h : ℕ) : ℝ := ∑' d : ℕ, scsBh0 h d * Real.log (d : ℝ) / (d : ℝ)

/-- Exact polynomial coefficients `c₃ h, c₂ h, c₁ h, c₀ h` for `∑_{n ≤ x} τ₃(n) d(n + h)`. -/
def scsC3 (h : ℕ) : ℝ := scsI2 h
def scsC2 (h : ℕ) : ℝ := scsI1 h + (2 * scsGamma0 - 1) * scsI2 h - 2 * scsJ2 h
def scsC1 (h : ℕ) : ℝ := scsI0 h + (2 * scsGamma0 - 1) * scsI1 h + 2 * scsI2 h - 2 * scsJ1 h
def scsC0 (h : ℕ) : ℝ := (2 * scsGamma0 - 1) * scsI0 h + scsI1 h - 2 * scsI2 h - 2 * scsJ0 h

/-- Summability of `|(scsBhT3 h d).1| / d` for every `h ≥ 1`. -/
theorem summable_scsBhT3_fst_div {h : ℕ} (hh : 1 ≤ h) :
    Summable (fun d : ℕ => (scsBhT3 h d).1 / (d : ℝ)) := by
  obtain ⟨_, _, hsum⟩ := summable_and_tsum_t3Norm_scsBhT3 (δ := 1 / 10) (by norm_num)
  refine Summable.of_norm_bounded (hsum h hh).1 fun d => ?_
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [scsBhT3, t3Zero, t3Norm_zero]
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ))]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hpow : (d : ℝ) ^ ((5 : ℝ) / 12) ≤ (d : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _)
    exact div_le_div₀ (t3Norm_nonneg _) (abs_fst_le_t3Norm _) (by positivity) hpow

/-- **Strict positivity `0 < scsC3 h` for EVERY `h ≥ 1`**!
Proved via the finite Euler product over primes `p ≤ N`: every local factor is strictly positive
(`≥ 1 - 1/p ≥ 1/2` for `p ∣ h`, `= 5/8` for `p = 2 ∤ h`, `≥ exp(-4/p^2)` for `p ≥ 3, p ∤ h`). -/
theorem scsC3_pos {h : ℕ} (hh : 1 ≤ h) : 0 < scsC3 h := by
  unfold scsC3 scsI2 scsBh2 scsTau3A2
  simp_rw [mul_div_assoc]
  rw [tsum_mul_left]
  refine mul_pos (by norm_num : (0 : ℝ) < 1 / 2) ?_
  -- Define local Euler factor `L_p := 1 + ∑_{v=1}^{v_p(h)+1} (scsBhT3 h (p^v)).1 / p^v`!
  let L_p (p : ℕ) : ℝ :=
    1 + ∑ v ∈ Finset.Icc 1 (h.factorization p + 1), (scsBhT3 h (p ^ v)).1 / (p : ℝ) ^ v
  -- Step 1: Lower bound `L_p p` for every prime `p`!
  have hLp_pos : ∀ p : ℕ, p.Prime →
      (if p ∣ h then (1 / 2 : ℝ) else if p = 2 then (5 / 8 : ℝ) else Real.exp (-4 / (p : ℝ) ^ 2)) ≤ L_p p := by
    intro p hp
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_ge2]
    by_cases hph : p ∣ h
    · rw [if_pos hph]
      -- Exact telescoping identity for `L_p p`:
      -- `1 + ∑_{v=1}^{a+1} (F(v) - F(v-1)) / p^v = (1 - 1/p) * ∑_{v=0}^a F(v) / p^v + F(a+1) / p^(a+1)`!
      set a := h.factorization p
      have htel : L_p p =
          (1 - 1 / (p : ℝ)) * (∑ v ∈ Finset.range (a + 1), (scsFqT3 h (p ^ v)).1 / (p : ℝ) ^ v) +
          (scsFqT3 h (p ^ (a + 1))).1 / (p : ℝ) ^ (a + 1) := by
        dsimp only [L_p]
        have hrew : ∀ v ∈ Finset.Icc 1 (a + 1), (scsBhT3 h (p ^ v)).1 / (p : ℝ) ^ v =
            (scsFqT3 h (p ^ v)).1 / (p : ℝ) ^ v - (1 / (p : ℝ)) * ((scsFqT3 h (p ^ (v - 1))).1 / (p : ℝ) ^ (v - 1)) := fun v hv => by
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
          rw [scsBhT3_prime_pow hp hv1]; dsimp only
          have hpv : (p : ℝ) ^ v = (p : ℝ) * (p : ℝ) ^ (v - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hpv]; field_simp [hp_pos.ne']
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hshift1 : (∑ v ∈ Finset.Icc 1 (a + 1), (scsFqT3 h (p ^ v)).1 / (p : ℝ) ^ v) =
            (∑ v ∈ Finset.range (a + 1), (scsFqT3 h (p ^ v)).1 / (p : ℝ) ^ v) - 1 +
              (scsFqT3 h (p ^ (a + 1))).1 / (p : ℝ) ^ (a + 1) := by
          have h1 : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
            ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h2 : Finset.range (a + 1) = insert 0 (Finset.Icc 1 a) := by
            ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp), pow_zero, scsFqT3_one]
          simp [t3One]; ring
        have hshift2 : (∑ v ∈ Finset.Icc 1 (a + 1), (scsFqT3 h (p ^ (v - 1))).1 / (p : ℝ) ^ (v - 1)) =
            ∑ v ∈ Finset.range (a + 1), (scsFqT3 h (p ^ v)).1 / (p : ℝ) ^ v := by
          refine Finset.sum_bij (fun v _ => v - 1) (fun v hv => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hv; omega))
            (fun v₁ hv₁ v₂ hv₂ heq => by have := (Finset.mem_Icc.mp hv₁).1; have := (Finset.mem_Icc.mp hv₂).1; omega)
            (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
            (fun _ _ => rfl)
        rw [hshift1, hshift2]; ring
      -- Every term `(scsFqT3 h (p^v)).1` is `≥ 0` (and `= 1` at `v = 0`)!
      have hFq_nn : ∀ v : ℕ, v ≤ a + 1 → 0 ≤ (scsFqT3 h (p ^ v)).1 := fun v hv => by
        rcases v with _ | v'
        · rw [pow_zero, scsFqT3_one]; norm_num [t3One]
        · unfold scsFqT3; dsimp only; rw [scsApSum_prime_pow hh hp (by omega : 1 ≤ v' + 1)]
          by_cases hle : v' + 1 ≤ a
          · rw [ite_eq_left hle]; unfold scsLocalP
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, scsShiftLocal, mul_one, pow_zero, pow_one, div_one, zero_add]
            have h1 : (0 : ℝ) ≤ (((v' + 1 + 1) * (v' + 1) : ℕ) : ℝ) / 2 / (p : ℝ) ^ 2 := by positivity
            have h2 : (((v' + 1) * (v' + 1 + 2) : ℕ) : ℝ) / (p : ℝ) ≤ (((v' + 1 + 2) * (v' + 1 + 1) : ℕ) : ℝ) / 2 := by
              rw [div_le_div_iff₀ hp_pos (by norm_num)]
              have hv' : (0 : ℝ) ≤ (v' : ℝ) := Nat.cast_nonneg v'
              have hsq : (0 : ℝ) ≤ ((v' : ℝ) + 1) * ((v' : ℝ) + 3) := by positivity
              push_cast; nlinarith only [hp_ge2, hv', hsq]
            have hneg : -(((v' + 1) * (v' + 1 + 2) : ℕ) : ℝ) / (p : ℝ) = -((((v' + 1) * (v' + 1 + 2) : ℕ) : ℝ) / (p : ℝ)) := by ring
            rw [hneg]; linarith only [h1, h2]
          · rw [ite_eq_right hle]
            -- Exact identity: `scsLocalP p a 1 - (1/p) scsLocalP p (a+1) 1 = ((a+2)(a+1)/2) * (1 - 1/p)^3 ≥ 0`!
            have hpos_fac : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos hp_pos (by linarith only [hp_ge2])
            refine mul_nonneg hpos_fac.le ?_
            unfold scsLocalP
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, scsShiftLocal, mul_one, pow_zero, pow_one, div_one, zero_add]
            have hfactor :
                ((((a + 2) * (a + 1) : ℕ) : ℝ) / 2 + -(((a * (a + 2) : ℕ) : ℝ)) / (p : ℝ) +
                  (((a + 1) * a : ℕ) : ℝ) / 2 / (p : ℝ) ^ 2) -
                1 / (p : ℝ) * ((((a + 1 + 2) * (a + 1 + 1) : ℕ) : ℝ) / 2 +
                  -((((a + 1) * (a + 1 + 2) : ℕ) : ℝ)) / (p : ℝ) +
                  (((a + 1 + 1) * (a + 1) : ℕ) : ℝ) / 2 / (p : ℝ) ^ 2) =
                (((a + 2) * (a + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (p : ℝ)) ^ 3 := by
              push_cast; field_simp [hp_pos.ne']; ring
            rw [hfactor]
            exact mul_nonneg (by positivity) (pow_nonneg (by have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith only [hp_ge2]); linarith only [this]) 3)
      rw [htel]
      have hsum_ge1 : (1 : ℝ) ≤ ∑ v ∈ Finset.range (a + 1), (scsFqT3 h (p ^ v)).1 / (p : ℝ) ^ v := by
        have h0mem : (0 : ℕ) ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.succ_pos a)
        have hle := Finset.single_le_sum (f := fun v => (scsFqT3 h (p ^ v)).1 / (p : ℝ) ^ v)
          (fun v hv => div_nonneg (hFq_nn v (by have := Finset.mem_range.mp hv; omega)) (by positivity)) h0mem
        rw [pow_zero, scsFqT3_one, pow_zero, div_one] at hle; exact hle
      have h1p : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp_ge2
        linarith only [this]
      have hlast : 0 ≤ (scsFqT3 h (p ^ (a + 1))).1 / (p : ℝ) ^ (a + 1) := div_nonneg (hFq_nn (a + 1) le_rfl) (by positivity)
      nlinarith only [hsum_ge1, h1p, hlast]
    · rw [if_neg hph]
      have ha0 : h.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hph
      have hLp_eq : L_p p = 1 - 2 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 := by
        dsimp only [L_p]; rw [ha0, zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one,
          scsBhT3_prime_not_dvd hh hp hph]; dsimp only; ring
      rw [hLp_eq]
      by_cases hp2 : p = 2
      · rw [if_pos hp2, hp2]; norm_num
      · rw [if_neg hp2]
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have : 3 ≤ p := by have := hp.two_le; omega
          exact_mod_cast this
        -- Elementary: for `u = 2/p^2 ≤ 2/9 < 1/2`, `exp(-2u) ≤ 1 - u ≤ 1 - u + 1/p^3`!
        set u : ℝ := 2 / (p : ℝ) ^ 2
        have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
        have hu_le : u ≤ 1 / 2 := by
          dsimp only [u]; rw [div_le_iff₀ (by positivity)]; nlinarith only [hp3]
        have hexp : Real.exp (-2 * u) ≤ 1 - u := by
          have h1 : 1 ≤ Real.exp (2 * u) * (1 - u) := by
            have hge : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith only [Real.add_one_le_exp (2 * u)]
            nlinarith only [hge, hu_nn, hu_le]
          calc Real.exp (-2 * u) = Real.exp (-2 * u) * 1 := (mul_one _).symm
            _ ≤ Real.exp (-2 * u) * (Real.exp (2 * u) * (1 - u)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ = (Real.exp (-2 * u) * Real.exp (2 * u)) * (1 - u) := by ring
            _ = 1 - u := by rw [← Real.exp_add]; simp
        have h2u : -4 / (p : ℝ) ^ 2 = -2 * u := by dsimp only [u]; ring
        rw [h2u]; linarith only [hexp, show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 3 by positivity]
  -- Step 2: Uniform positive lower bound `c_lb > 0` for `∏_{p ∈ Pr_N} L_p p` across ALL `N ≥ 2`!
  have hsum_sq : Summable (fun n : ℕ => (4 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ (2 : ℕ))) := by
      simpa only [Real.rpow_two] using (Real.summable_one_div_nat_rpow (p := 2)).mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := h1.comp_injective Nat.succ_injective
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using h2.mul_left (4 : ℝ)
  set c_lb : ℝ := (1 / 2 : ℝ) ^ h.primeFactors.card * (5 / 8 : ℝ) * Real.exp (-(∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2))
  have hclb_pos : 0 < c_lb := by dsimp only [c_lb]; positivity
  -- Step 3: For every `N`, `c_lb ≤ ∏_{p ∈ Pr_N} L_p p`, and `∏_{p ∈ Pr_N} L_p p → ∑' d, (scsBhT3 h d).1 / d` as `N → ∞`!
  have hprod_ge : ∀ N : ℕ, c_lb ≤ ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, L_p p := fun N => by
    set Pr := (Finset.Icc 1 N).filter Nat.Prime
    have hlow : ∀ p ∈ Pr,
        (if p ∣ h then (1 / 2 : ℝ) else if p = 2 then (5 / 8 : ℝ) else Real.exp (-4 / (p : ℝ) ^ 2)) ≤ L_p p :=
      fun p hp => hLp_pos p (Finset.mem_filter.mp hp).2
    have hnn : ∀ p ∈ Pr, 0 ≤ (if p ∣ h then (1 / 2 : ℝ) else if p = 2 then (5 / 8 : ℝ) else Real.exp (-4 / (p : ℝ) ^ 2)) :=
      fun _ _ => by split_ifs <;> positivity
    refine le_trans ?_ (real_prod_le_prod Pr hnn hlow)
    rw [← Finset.prod_filter_mul_prod_filter_not Pr (fun p => p ∣ h)]
    have h1 : (1 / 2 : ℝ) ^ h.primeFactors.card ≤ ∏ p ∈ Pr.filter (fun p => p ∣ h),
        (if p ∣ h then (1 / 2 : ℝ) else if p = 2 then (5 / 8 : ℝ) else Real.exp (-4 / (p : ℝ) ^ 2)) := by
      have hcongr : (∏ p ∈ Pr.filter (fun p => p ∣ h),
          (if p ∣ h then (1 / 2 : ℝ) else if p = 2 then (5 / 8 : ℝ) else Real.exp (-4 / (p : ℝ) ^ 2))) =
          (1 / 2 : ℝ) ^ (Pr.filter (fun p => p ∣ h)).card := by
        rw [Finset.prod_congr rfl fun p hp => if_pos (Finset.mem_filter.mp hp).2, Finset.prod_const]
      rw [hcongr]
      have hsub : Pr.filter (fun p => p ∣ h) ⊆ h.primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2, by omega⟩
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_card hsub)
    have h2 : (5 / 8 : ℝ) * Real.exp (-(∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2)) ≤
        ∏ p ∈ Pr.filter (fun p => ¬ p ∣ h),
          (if p ∣ h then (1 / 2 : ℝ) else if p = 2 then (5 / 8 : ℝ) else Real.exp (-4 / (p : ℝ) ^ 2)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Pr.filter (fun p => ¬ p ∣ h)) (fun p => p = 2)]
      have h2a : (5 / 8 : ℝ) ≤ ∏ p ∈ (Pr.filter (fun p => ¬ p ∣ h)).filter (fun p => p = 2),
          (if p ∣ h then (1 / 2 : ℝ) else if p = 2 then (5 / 8 : ℝ) else Real.exp (-4 / (p : ℝ) ^ 2)) := by
        by_cases h2m : 2 ∈ Pr.filter (fun p => ¬ p ∣ h)
        · have heq : (Pr.filter (fun p => ¬ p ∣ h)).filter (fun p => p = 2) = {2} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hx ▸ Finset.mem_filter.mp h2m, hx⟩⟩
          rw [heq, Finset.prod_singleton, if_neg (Finset.mem_filter.mp h2m).2, if_pos rfl]
        · have heq : (Pr.filter (fun p => ¬ p ∣ h)).filter (fun p => p = 2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x hx hx2; exact h2m (hx2 ▸ hx)
          rw [heq, Finset.prod_empty]; norm_num
      have h2b : Real.exp (-(∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2)) ≤
          ∏ p ∈ (Pr.filter (fun p => ¬ p ∣ h)).filter (fun p => ¬ p = 2),
            (if p ∣ h then (1 / 2 : ℝ) else if p = 2 then (5 / 8 : ℝ) else Real.exp (-4 / (p : ℝ) ^ 2)) := by
        set Q := (Pr.filter (fun p => ¬ p ∣ h)).filter (fun p => ¬ p = 2)
        have hcongr : (∏ p ∈ Q, (if p ∣ h then (1 / 2 : ℝ) else if p = 2 then (5 / 8 : ℝ) else Real.exp (-4 / (p : ℝ) ^ 2))) =
            Real.exp (-(∑ p ∈ Q, (4 : ℝ) / (p : ℝ) ^ 2)) := by
          rw [Finset.prod_congr rfl fun p hp => by
            rw [if_neg (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, if_neg (Finset.mem_filter.mp hp).2],
            ← Real.exp_sum, ← Finset.sum_neg_distrib]
          congr 1; refine Finset.sum_congr rfl fun p _ => by ring
        rw [hcongr]
        apply Real.exp_le_exp.mpr; apply neg_le_neg
        have hshift : (∑ p ∈ Q, (4 : ℝ) / (p : ℝ) ^ 2) =
            ∑ k ∈ Q.image (fun p : ℕ => p - 1), (4 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have hp1 : 1 ≤ p := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.pos
            have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by rw [Nat.cast_sub hp1, Nat.cast_one]; ring
            rw [hcast]
          · intro x hx y hy heq
            dsimp only at heq
            have hx1 : 1 ≤ x := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.pos
            have hy1 : 1 ≤ y := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2.pos
            omega
        rw [hshift]; exact hsum_sq.sum_le_tsum _ (fun k _ => by positivity)
      exact mul_le_mul h2a h2b (Real.exp_pos _).le (Finset.prod_nonneg fun p hp => hnn p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    dsimp only [c_lb]; rw [mul_assoc]
    exact mul_le_mul h1 h2 (by positivity) (Finset.prod_nonneg fun p hp => hnn p (Finset.mem_filter.mp hp).1)
  -- Step 4: Expand `∏_{p ∈ Pr_N} L_p p` as a finite sum over `D_N` containing `Icc 1 N` (up to zeros) and pass `N → ∞`!
  have hsum_abs : Summable (fun d : ℕ => |(scsBhT3 h d).1 / (d : ℝ)|) := (summable_scsBhT3_fst_div hh).abs
  have hdiff_tend : Tendsto (fun N : ℕ => ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, L_p p) atTop
      (𝓝 (∑' d : ℕ, (scsBhT3 h d).1 / (d : ℝ))) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    -- Pick `N₀` so tail `∑_{d ∉ range (N₀ + 1)} |(scsBhT3 h d).1 / d| < η`!
    have htend := hsum_abs.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₀, hN₀⟩ := htend η hη
    refine ⟨N₀, fun N hN => ?_⟩
    set Pr := (Finset.Icc 1 N).filter Nat.Prime
    -- Exact expansion of `∏_{p ∈ Pr} L_p p` into `∑ d ∈ D_N, (scsBhT3 h d).1 / d`!
    let g₁ (p v : ℕ) : ℝ := if v = 0 then 1 else (scsBhT3 h (p ^ v)).1 / (p : ℝ) ^ v
    let D_N : Finset ℕ := (Fintype.piFinset (fun p : Pr => Finset.range (h.factorization p.1 + 2))).image
      (fun e => ∏ p : Pr, p.1 ^ e p)
    have hprod_eq_DN : (∏ p ∈ Pr, L_p p) = ∑ d ∈ D_N, (scsBhT3 h d).1 / (d : ℝ) := by
      have hLp_g : ∀ p, L_p p = ∑ v ∈ Finset.range (h.factorization p + 2), g₁ p v := fun p => by
        have hsplit : Finset.range (h.factorization p + 2) = insert 0 (Finset.Icc 1 (h.factorization p + 1)) := by
          ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        dsimp only [L_p, g₁]; rw [if_pos rfl]; congr 1
        refine Finset.sum_congr rfl fun v hv => by rw [if_neg (by have := (Finset.mem_Icc.mp hv).1; omega)]
      have h1 : (∏ p ∈ Pr, L_p p) =
          ∑ e ∈ Fintype.piFinset (fun p : Pr => Finset.range (h.factorization p.1 + 2)),
            ∏ p : Pr, g₁ p.1 (e p) := by
        rw [← Finset.prod_coe_sort Pr L_p, Finset.prod_congr rfl fun p _ => hLp_g p.1, Finset.prod_univ_sum]
      rw [h1]
      symm
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun e _ => ?_
        -- By multiplicativity of `(scsBhT3 h ·).1`, `(scsBhT3 h (∏ p^e p)).1 / ∏ p^e p = ∏ g₁ p (e p)`!
        have hmult : ∀ (T : Finset Pr),
            (scsBhT3 h (∏ p ∈ T, p.1 ^ e p)).1 / ((∏ p ∈ T, p.1 ^ e p : ℕ) : ℝ) = ∏ p ∈ T, g₁ p.1 (e p) := fun T => by
          induction T using Finset.induction with
          | empty => simp [scsBhT3_one, t3One]
          | insert q T hq ih =>
            rw [Finset.prod_insert hq, Finset.prod_insert hq]
            have hq_pr : q.1.Prime := (Finset.mem_filter.mp q.2).2
            have hcop : (q.1 ^ e q).Coprime (∏ p ∈ T, p.1 ^ e p) := by
              refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
              have hp_pr : p.1.Prime := (Finset.mem_filter.mp p.2).2
              have hne : q.1 ≠ p.1 := fun heq => hq (Subtype.ext heq ▸ hp)
              exact ((Nat.coprime_primes hq_pr hp_pr).mpr hne).pow _ _
            have hpos1 : 1 ≤ q.1 ^ e q := pow_pos hq_pr.pos _
            have hpos2 : 1 ≤ ∏ p ∈ T, p.1 ^ e p :=
              Finset.prod_pos fun (p : Pr) _ => pow_pos (Finset.mem_filter.mp p.2).2.pos _
            rw [scsBhT3_mul_of_coprime hh hpos1 hpos2 hcop]; dsimp only [t3Mul]
            rw [Nat.cast_mul, mul_div_mul_comm, ih]
            congr 1; dsimp only [g₁]; by_cases h0 : e q = 0
            · rw [ite_eq_left h0, h0, pow_zero, scsBhT3_one]; simp [t3One]
            · rw [ite_eq_right h0, Nat.cast_pow]
        exact hmult Finset.univ
      · intro e₁ _ e₂ _ heq
        dsimp only at heq
        ext q
        have hq_pr : q.1.Prime := (Finset.mem_filter.mp q.2).2
        have hpos : ∀ e : Pr → ℕ, 0 < ∏ p : Pr, p.1 ^ e p := fun e =>
          Finset.prod_pos fun (p : Pr) _ => pow_pos (Finset.mem_filter.mp p.2).2.pos _
        have hfac : ∀ e : Pr → ℕ, (∏ p : Pr, p.1 ^ e p).factorization q.1 = e q := fun e => by
          rw [Nat.factorization_prod (fun (p : Pr) _ => (pow_pos (Finset.mem_filter.mp p.2).2.pos _).ne')]
          have hsum_app : ∀ (T : Finset Pr) (F : Pr → ℕ →₀ ℕ), (∑ p ∈ T, F p) q.1 = ∑ p ∈ T, F p q.1 := fun T F => by
            induction T using Finset.induction with
            | empty => simp
            | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
          rw [hsum_app, Finset.sum_eq_single q]
          · rw [hq_pr.factorization_pow, Finsupp.single_eq_same]
          · intro p _ hpq
            rw [(Finset.mem_filter.mp p.2).2.factorization_pow, Finsupp.single_eq_of_ne (fun h' => hpq (Subtype.ext h'.symm))]
          · intro h'; exact absurd (Finset.mem_univ q) h'
        rw [← hfac e₁, ← hfac e₂, heq]
    -- Every `d ∈ Finset.range N₀` with `(scsBhT3 h d).1 ≠ 0` belongs to `D_N`!
    have hDN_contains : ∀ d ∈ Finset.range N₀, (scsBhT3 h d).1 / (d : ℝ) ≠ 0 → d ∈ D_N := fun d hd hne => by
      have hd0 : d ≠ 0 := fun h0 => hne (by rw [h0]; simp [scsBhT3, t3Zero])
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hd_leN : d ≤ N := (Nat.lt_of_lt_of_le (Finset.mem_range.mp hd) hN).le
      have hvp : ∀ p ∈ d.primeFactors, d.factorization p ≤ h.factorization p + 1 := fun p hp => by
        by_contra hgt; push Not at hgt
        have hle := t3Norm_scsBhT3_le_prod_primeFactors hh hd1
        have h0 : t3Norm (scsBhT3 h (p ^ d.factorization p)) = 0 := by
          rw [scsBhT3_prime_pow_eq_zero hh (Nat.prime_of_mem_primeFactors hp) (by omega), t3Norm_zero]
        rw [Finset.prod_eq_zero hp h0] at hle
        have hnorm0 : t3Norm (scsBhT3 h d) = 0 := le_antisymm hle (t3Norm_nonneg _)
        have hfst0 : (scsBhT3 h d).1 = 0 := abs_eq_zero.mp (le_antisymm ((abs_fst_le_t3Norm _).trans_eq hnorm0) (abs_nonneg _))
        exact hne (by rw [hfst0, zero_div])
      refine Finset.mem_image.mpr ⟨fun p : Pr => d.factorization p.1, ?_, ?_⟩
      · refine Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr ?_
        by_cases hmem : p.1 ∈ d.primeFactors
        · have := hvp p.1 hmem; omega
        · have h0 : d.factorization p.1 = 0 := by
            by_contra hne0; exact hmem (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne0)
          omega
      · have hsub : d.primeFactors ⊆ Pr := fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
            (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hd_leN⟩,
            Nat.prime_of_mem_primeFactors hp⟩
        rw [Finset.prod_coe_sort Pr (fun p => p ^ d.factorization p)]
        have h1 : (∏ p ∈ Pr, p ^ d.factorization p) = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
          symm; refine Finset.prod_subset hsub fun p _ hnot => ?_
          have h0 : d.factorization p = 0 := by
            by_contra hne0; exact hnot (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne0)
          rw [h0, pow_zero]
        rw [h1]
        have := Nat.prod_factorization_pow_eq_self hd0
        rwa [Finsupp.prod, Nat.support_factorization] at this
    -- Bound `|∑_{d ∈ D_N} f d - ∑' d, f d| ≤ ∑' d, |f d| - ∑_{d ∈ range N₀} |f d| < η`!
    rw [Real.dist_eq, hprod_eq_DN]
    set f : ℕ → ℝ := fun d => (scsBhT3 h d).1 / (d : ℝ)
    have hsum_f : Summable f := summable_scsBhT3_fst_div hh
    have hsum_abs_f : Summable (fun d => |f d|) := hsum_abs
    have hsplit_tsum : (∑' d : ℕ, f d) - ∑ d ∈ D_N, f d = ∑' d : ↑(D_N : Set ℕ)ᶜ, f d.1 := by
      have h1 := hsum_f.sum_add_tsum_compl (s := D_N)
      linarith only [h1]
    rw [abs_sub_comm, hsplit_tsum]
    have hle1 : |∑' d : ↑(D_N : Set ℕ)ᶜ, f d.1| ≤ ∑' d : ↑(D_N : Set ℕ)ᶜ, |f d.1| := by
      have hsub_s : Summable (fun d : ↑(D_N : Set ℕ)ᶜ => ‖f d.1‖) :=
        (hsum_f.subtype (fun x : ℕ => x ∈ (D_N : Set ℕ)ᶜ)).norm
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_s
    have hle2 : (∑' d : ↑(D_N : Set ℕ)ᶜ, |f d.1|) ≤ (∑' d : ℕ, |f d|) - ∑ d ∈ Finset.range N₀, |f d| := by
      have h1 := hsum_abs_f.sum_add_tsum_compl (s := D_N)
      have hsub_le : (∑ d ∈ Finset.range N₀, |f d|) ≤ ∑ d ∈ D_N, |f d| := by
        have h2 : (∑ d ∈ Finset.range N₀, |f d|) = ∑ d ∈ (Finset.range N₀).filter (fun d => f d ≠ 0), |f d| := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
          have hf0 : f d = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hd, hne⟩)
          rw [hf0, abs_zero]
        rw [h2]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun d hd =>
          hDN_contains d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2) fun _ _ _ => abs_nonneg _
      linarith only [h1, hsub_le]
    have hN0_bd := hN₀ N₀ le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsum_abs.sum_le_tsum _ fun _ _ => abs_nonneg _))] at hN0_bd
    exact (hle1.trans hle2).trans_lt hN0_bd
  have hge_lb : c_lb ≤ ∑' d : ℕ, (scsBhT3 h d).1 / (d : ℝ) :=
    ge_of_tendsto hdiff_tend (Eventually.of_forall hprod_ge)
  exact lt_of_lt_of_le hclb_pos hge_lb

end Bfi47Scs
