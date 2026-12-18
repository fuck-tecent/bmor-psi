import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- A Selberg upper bound, differencing log phases, short arcs, and two prime bands.

noncomputable section
namespace Scan.Sv
open Finset

def levels (m z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime m)

def density (m z : ℕ) : ℝ :=
  ∑ d ∈ levels m z, (d : ℝ)⁻¹

theorem mem_level {m z d : ℕ} :
    d ∈ levels m z ↔ (1 ≤ d ∧ d ≤ z) ∧ Squarefree d ∧ d.Coprime m := by
  simp only [levels, mem_filter, mem_Icc]

theorem level_div {m z d c : ℕ} (hd : d ∈ levels m z) (hc : c ∣ d) :
    c ∈ levels m z := by
  obtain ⟨⟨h1, h2⟩, hs, hp⟩ := mem_level.mp hd
  exact mem_level.mpr ⟨⟨Nat.pos_of_dvd_of_pos hc h1, (Nat.le_of_dvd h1 hc).trans h2⟩,
    hs.squarefree_of_dvd hc, hp.of_dvd_left hc⟩

theorem levels_card (m z : ℕ) : (levels m z).card ≤ z :=
  (card_filter_le _ _).trans (by simp)

theorem density_ge_one (m : ℕ) {z : ℕ} (hz : 1 ≤ z) : 1 ≤ density m z := by
  have h : 1 ∈ levels m z := mem_level.mpr (by simp [hz])
  have he := single_le_sum (f := fun d : ℕ => (d : ℝ)⁻¹) (fun _ _ => by positivity) h
  simpa [density] using he

private def mux (p : ℕ × ℕ × ℕ) := p.1 ^ 2 * (p.2.1 * p.2.2)

private theorem cover {m z : ℕ} (hm : 1 ≤ m) :
    Icc 1 z ⊆ ((Icc 1 z) ×ˢ (Icc 1 m) ×ˢ levels m z).image mux := by
  intro n hn
  obtain ⟨h1, hz⟩ := mem_Icc.mp hn
  obtain ⟨r, d, h, hs⟩ := exists_sq_mul_squarefree n
  let b := Nat.gcd d m
  have hb : b ∣ d := Nat.gcd_dvd_left _ _
  have hb' : b ∣ m := Nat.gcd_dvd_right _ _
  have hd : d ∣ n := h ▸ dvd_mul_left _ _
  have hd1 : 0 < d := Nat.pos_of_dvd_of_pos hd h1
  have hr : r ∣ n := by rw [← h, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have he : d / b ∣ d := Nat.div_dvd_of_dvd hb
  refine mem_image.mpr ⟨(r, b, d / b), ?_, ?_⟩
  · rw [mem_product, mem_product, mem_Icc, mem_Icc, mem_level]
    exact ⟨⟨Nat.pos_of_dvd_of_pos hr h1, (Nat.le_of_dvd h1 hr).trans hz⟩,
      ⟨Nat.pos_of_dvd_of_pos hb' hm, Nat.le_of_dvd hm hb'⟩,
      ⟨Nat.pos_of_dvd_of_pos he hd1, (Nat.le_of_dvd h1 (he.trans hd)).trans hz⟩,
      hs.squarefree_of_dvd he, Nat.coprime_div_gcd_of_squarefree hs⟩
  · simpa only [mux, Nat.mul_div_cancel' hb] using h

private theorem harm_le (m : ℕ) (hm : 1 ≤ m) :
    (∑ b ∈ Icc 1 m, (b : ℝ)⁻¹) ≤ 2 * Real.sqrt m := by
  have h := harmonic_le_one_add_log m
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  have h' := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0 < (m : ℝ) by positivity))
  rw [Real.log_sqrt (Nat.cast_nonneg m)] at h'
  linarith

set_option maxHeartbeats 500000 in
theorem density_lower (m : ℕ) (hm : 1 ≤ m) (y : ℝ) (hy : 0 ≤ y) :
    Real.log y ≤ 4 * Real.sqrt m * density m ⌊y⌋₊ := by
  let z := ⌊y⌋₊
  let F := (Icc 1 z) ×ˢ (Icc 1 m) ×ˢ levels m z
  have h := log_le_harmonic_floor y hy
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  have h2 : (∑ r ∈ Icc 1 z, ((r : ℝ)^2)⁻¹) ≤ 2 := by
    have hs : Icc 1 z = Ioo 0 (z+1) := by ext; simp; omega
    rw [hs]
    simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (z+1)
  have h0 : 0 ≤ density m z := by unfold density; positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := h
    _ ≤ ∑ n ∈ F.image mux, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (cover hm) (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ F, (mux p : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ r ∈ Icc 1 z, ((r : ℝ)^2)⁻¹) *
        ((∑ b ∈ Icc 1 m, (b : ℝ)⁻¹) * density m z) := by
      simp only [F, sum_product, mux, Nat.cast_mul, Nat.cast_pow, mul_inv, density, sum_mul]
      simp_rw [mul_sum]
    _ ≤ 2 * (2 * Real.sqrt m * density m z) := by
      gcongr
      exact harm_le m hm
    _ = _ := by dsimp [z]; ring

end Scan.Sv
end

noncomputable section
namespace Scan.Sv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def coef (m z c : ℕ) : ℝ :=
  ∑ d ∈ levels m z, if c ∣ d then (μ (d / c) : ℝ) * ((μ d : ℝ) / d) else 0

theorem coef_one (m z : ℕ) : coef m z 1 = density m z := by
  apply sum_congr rfl
  intro d hd
  have hs := (mem_level.mp hd).2.1
  have hh : (μ d : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
  simp only [one_dvd, ite_true, Nat.div_one, ← mul_div_assoc, ← sq, hh, one_div]

theorem coef_abs (m z c : ℕ) : |coef m z c| ≤ z := by
  calc
    _ ≤ ∑ d ∈ levels m z, |if c ∣ d then (μ (d/c) : ℝ) * ((μ d : ℝ)/d) else 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ levels m z, (1 : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (mem_level.mp hd).1.1
      have hu (i : ℕ) : |(μ i : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := i))
      split
      · rw [abs_mul, abs_div, abs_of_nonneg (show (0:ℝ) ≤ d from Nat.cast_nonneg d)]
        exact (mul_le_mul (hu _) ((div_le_one (by linarith)).mpr ((hu _).trans hd1))
          (by positivity) zero_le_one).trans (one_mul (1 : ℝ)).le
      · simp
    _ ≤ _ := by simpa using (show ((levels m z).card : ℝ) ≤ z by exact_mod_cast levels_card m z)

private theorem invert (r : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ c ∈ d.divisors, if r ∣ c then (μ (d/c) : ℝ) else 0) = if r = d then 1 else 0 := by
  have h : ∀ n > 0, (∑ i ∈ n.divisors, if r = i then (1 : ℝ) else 0) =
      if r ∣ n then 1 else 0 := by
    intro n hn
    simp [Nat.mem_divisors, hn.ne']
  have hi := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => if r = i then (1 : ℝ) else 0)
    (g := fun n => if r ∣ n then (1 : ℝ) else 0)).mp h d hd
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (μ i : ℝ) * (if r ∣ j then (1 : ℝ) else 0))] at hi
  simpa only [mul_ite, mul_one, mul_zero] using hi

private theorem diag_coef {m z r : ℕ} (hr : r ∈ levels m z) :
    (∑ c ∈ levels m z, if r ∣ c then coef m z c else 0) = (μ r : ℝ)/r := by
  simp only [coef, ite_sum_zero]
  rw [sum_comm]
  refine (sum_congr rfl (g := fun d => (if r = d then (1 : ℝ) else 0)*((μ d : ℝ)/d)) ?_).trans ?_
  · intro d hd
    rw [← invert r (mem_level.mp hd).1.1, sum_mul]
    have hs : d.divisors ⊆ levels m z :=
      fun _ h => level_div hd (Nat.dvd_of_mem_divisors h)
    refine Eq.trans (sum_subset hs ?_).symm (sum_congr rfl ?_)
    · intro c _ h
      have hn : ¬c ∣ d := fun h' => h (Nat.mem_divisors.mpr ⟨h', (mem_level.mp hd).2.1.ne_zero⟩)
      simp [hn]
    · intro c hc
      simp [Nat.dvd_of_mem_divisors hc, ite_mul]
  · simp [ite_mul, hr]

private theorem gcd_levels {m z c d : ℕ} (hc : c ∈ levels m z) (_hd : d ∈ levels m z) :
    (Nat.gcd c d : ℝ) = ∑ r ∈ levels m z,
      if r ∣ c ∧ r ∣ d then (r.totient : ℝ) else 0 := by
  rw [← sum_filter]
  have hg : Nat.gcd c d ≠ 0 :=
    Nat.gcd_ne_zero_left (mem_level.mp hc).2.1.ne_zero
  have he : (levels m z).filter (fun r => r ∣ c ∧ r ∣ d) = (Nat.gcd c d).divisors := by
    ext r
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2, hg⟩, fun h => ⟨level_div hc h.1.1, h.1⟩⟩
  rw [he, ← Nat.cast_sum, Nat.sum_totient]

set_option maxHeartbeats 600000 in
theorem diagonal (m z : ℕ) :
    (∑ c ∈ levels m z, ∑ d ∈ levels m z,
        coef m z c * coef m z d * Nat.gcd c d) ≤ density m z := by
  let L := levels m z
  let V (r c : ℕ) := if r ∣ c then coef m z c else 0
  calc
    _ = ∑ c ∈ L, ∑ d ∈ L, ∑ r ∈ L, (r.totient : ℝ) * V r c * V r d := by
      refine sum_congr rfl fun c hc => sum_congr rfl fun d hd => ?_
      rw [gcd_levels hc hd, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases h : r ∣ c <;> by_cases h' : r ∣ d <;> simp [V, h, h']
      ring
    _ = ∑ r ∈ L, (r.totient : ℝ) * (∑ c ∈ L, V r c) ^ 2 := by
      simp_rw [show ∀ c : ℕ, (∑ d ∈ L, ∑ r ∈ L, (r.totient : ℝ) * V r c * V r d) =
          ∑ r ∈ L, ∑ d ∈ L, (r.totient : ℝ) * V r c * V r d from fun _ => sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      simp_rw [← mul_sum, ← sum_mul, ← mul_sum, sq, mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun r hr => ?_
      have hr' : 0 < (r : ℝ) := by exact_mod_cast (mem_level.mp hr).1.1
      have hmo : (μ r : ℝ)^2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree (mem_level.mp hr).2.1
      have hh : (∑ c ∈ L, V r c) = (μ r : ℝ)/r := diag_coef hr
      rw [hh, div_pow, hmo]
      have ht : (r.totient : ℝ) ≤ r := by exact_mod_cast r.totient_le
      field_simp
      exact ht

end Scan.Sv
end

noncomputable section
namespace Scan.Sv
open Finset

def term (m z c n : ℕ) : ℝ :=
  if c ∣ n then (c : ℝ) * coef m z c else 0

private theorem term_prime {m z n : ℕ} (hz : 1 ≤ z) (hp : n.Prime) (hn : z < n) :
    (∑ c ∈ levels m z, term m z c n) = density m z := by
  have h1 : 1 ∈ levels m z := mem_level.mpr (by simp [hz])
  rw [sum_eq_single_of_mem 1 h1]
  · simp [term, coef_one]
  · intro c hc h
    have hd : ¬ c ∣ n := by
      intro h'
      have hcn := (hp.eq_one_or_self_of_dvd c h').resolve_left h
      exact (Nat.ne_of_lt ((mem_level.mp hc).1.2.trans_lt hn)) hcn
    simp [term, hd]

private theorem expand {m z : ℕ} (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ S, w n * (∑ c ∈ levels m z, term m z c n)^2) =
      ∑ c ∈ levels m z, ∑ d ∈ levels m z,
        ((c : ℝ) * coef m z c * (d * coef m z d)) *
          ∑ n ∈ S.filter (fun n => Nat.lcm c d ∣ n), w n := by
  simp_rw [sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hc : c ∣ n <;> by_cases hd : d ∣ n <;> simp [term, hc, hd, Nat.lcm_dvd_iff]
  ring

private theorem pair_le {m z c d : ℕ} (hc : c ∈ levels m z) (hd : d ∈ levels m z)
    {M E X : ℝ} (h : |X - M / Nat.lcm c d| ≤ E) :
    (c : ℝ) * coef m z c * (d * coef m z d) * X ≤
      M * (coef m z c * coef m z d * Nat.gcd c d) + (z : ℝ)^4 * E := by
  let K := (c : ℝ) * coef m z c * (d * coef m z d)
  have hK : |K| ≤ (z : ℝ)^4 := by
    have hc' : (c : ℝ) ≤ z := by exact_mod_cast (mem_level.mp hc).1.2
    have hd' : (d : ℝ) ≤ z := by exact_mod_cast (mem_level.mp hd).1.2
    dsimp [K]
    simp only [abs_mul, Nat.abs_cast]
    calc
      _ ≤ (z : ℝ) * z * (z * z) :=
        mul_le_mul (mul_le_mul hc' (coef_abs m z c) (abs_nonneg _) (by positivity))
          (mul_le_mul hd' (coef_abs m z d) (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring
  have hm : ((Nat.gcd c d : ℕ) : ℝ) * Nat.lcm c d = (c : ℝ) * d := by
    exact_mod_cast Nat.gcd_mul_lcm c d
  have hn : (Nat.lcm c d : ℝ) ≠ 0 := by
    exact_mod_cast Nat.lcm_ne_zero (mem_level.mp hc).2.1.ne_zero (mem_level.mp hd).2.1.ne_zero
  have he : K * (M / Nat.lcm c d) = M * (coef m z c * coef m z d * Nat.gcd c d) := by
    dsimp [K]
    field_simp
    linear_combination -M * coef m z c * coef m z d * hm
  have hX : K * (X - M / Nat.lcm c d) ≤ (z : ℝ)^4 * E := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hK h (abs_nonneg _) (by positivity)
  rw [mul_sub, he] at hX
  exact sub_le_iff_le_add'.mp hX

set_option maxHeartbeats 900000 in
theorem sieve {m z : ℕ} (hz : 1 ≤ z) (S : Finset ℕ) (hS : ∀ n ∈ S, z < n)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h : ∀ d : ℕ, 1 ≤ d → d ≤ z^2 → d.Coprime m →
        |(∑ n ∈ S.filter (fun n => d ∣ n), w n) - M/d| ≤ E) :
    (∑ n ∈ S.filter Nat.Prime, w n) ≤ M / density m z + (z : ℝ)^6 * E := by
  let J := levels m z
  have hJ : (J.card : ℝ) ≤ z := by exact_mod_cast levels_card m z
  have hD := density_ge_one m hz
  have hD' : 0 < density m z := by linarith
  have hD2 : 1 ≤ density m z ^ 2 := one_le_pow₀ hD
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hD')
  calc
    _ ≤ ∑ n ∈ S, w n * (∑ c ∈ J, term m z c n)^2 := by
      rw [sum_mul, sum_filter]
      refine sum_le_sum fun n hn => ?_
      by_cases hp : n.Prime
      · rw [ite_eq_left hp, term_prime hz hp (hS n hn)]
      · rw [ite_eq_right hp]
        exact mul_nonneg (hw n) (sq_nonneg _)
    _ = _ := expand (m := m) (z := z) S w
    _ ≤ ∑ c ∈ J, ∑ d ∈ J,
        (M * (coef m z c * coef m z d * Nat.gcd c d) + (z : ℝ)^4 * E) := by
      refine sum_le_sum fun c hc => sum_le_sum fun d hd => pair_le hc hd (h _ ?_ ?_ ?_)
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero
          (mem_level.mp hc).2.1.ne_zero (mem_level.mp hd).2.1.ne_zero)
      · rw [sq]
        exact (Nat.le_of_dvd (Nat.mul_pos (mem_level.mp hc).1.1 (mem_level.mp hd).1.1)
          (Nat.lcm_dvd_mul c d)).trans (Nat.mul_le_mul (mem_level.mp hc).1.2 (mem_level.mp hd).1.2)
      · exact ((mem_level.mp hc).2.2.mul_left (mem_level.mp hd).2.2).of_dvd_left
          (Nat.lcm_dvd_mul c d)
    _ = M * (∑ c ∈ J, ∑ d ∈ J, coef m z c * coef m z d * Nat.gcd c d) +
        (J.card : ℝ) * (J.card * ((z : ℝ)^4 * E)) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ M * density m z + (z : ℝ) * (z * ((z : ℝ)^4 * E)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (diagonal m z) hM)
        (mul_le_mul hJ (mul_le_mul_of_nonneg_right hJ (by positivity))
          (by positivity) (by positivity))
    _ = M / density m z * density m z ^ 2 + (z : ℝ)^6 * E := by
      field_simp
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hD2)

end Scan.Sv
end

noncomputable section
namespace Scan.Sv
open Finset

private theorem residue_count {A B m : ℕ} (hab : A ≤ B) (hm : 1 ≤ m) (a : ℕ) :
    |(((Icc A B).filter fun n => Nat.ModEq m n a).card : ℝ) -
      ((B:ℝ)-A+1)/m| ≤ 1 := by
  let x := ((B + 1 : ℕ) - (a : ℚ)) / m
  let y := ((A : ℚ) - a) / m
  have hxy : y ≤ x := by
    unfold x y
    gcongr
    omega
  have hh : |((⌈x⌉ : ℤ) : ℚ) - ⌈y⌉ - (x-y)| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [Int.le_ceil x, Int.ceil_lt_add_one y]
    · linarith [Int.le_ceil y, Int.ceil_lt_add_one x]
  have hxy' : x-y = ((B : ℚ)-A+1)/m := by
    unfold x y
    push_cast
    ring
  rw [hxy'] at hh
  have hc : ((((Icc A B).filter fun n => Nat.ModEq m n a).card : ℕ) : ℤ) = ⌈x⌉ - ⌈y⌉ := by
    rw [← Ico_add_one_right_eq_Icc, Nat.Ico_filter_modEq_card _ _ hm a]
    exact max_eq_left (sub_nonneg.mpr (Int.ceil_mono hxy))
  have hcr : (((Icc A B).filter fun n => Nat.ModEq m n a).card : ℝ) =
      ((⌈x⌉ : ℤ) : ℝ) - ⌈y⌉ := by exact_mod_cast hc
  rw [hcr]
  rw [← Rat.cast_le (K := ℝ)] at hh
  push_cast at hh
  exact hh

theorem prog_count {m d A B : ℕ} (a : ℕ) (hab : A ≤ B)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hc : d.Coprime m) :
    |((((Icc A B).filter fun n => Nat.ModEq m n a).filter fun n => d ∣ n).card : ℝ) -
      ((B:ℝ)-A+1)/m/d| ≤ 1 := by
  let r := Nat.chineseRemainder hc.symm a 0
  have he : ((Icc A B).filter fun n => Nat.ModEq m n a).filter (fun n => d ∣ n) =
      (Icc A B).filter (fun n => Nat.ModEq (m*d) n r.val) := by
    ext n
    rw [mem_filter, mem_filter, mem_filter, and_assoc, ← Nat.modEq_and_modEq_iff_modEq_mul hc.symm]
    have h1 : Nat.ModEq m n a ↔ Nat.ModEq m n r.val :=
      ⟨fun h => h.trans r.prop.1.symm, fun h => h.trans r.prop.1⟩
    have h2 : d ∣ n ↔ Nat.ModEq d n r.val := by
      rw [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => h.trans r.prop.2.symm, fun h => h.trans r.prop.2⟩
    rw [h1, h2]
  rw [he, div_div, ← Nat.cast_mul]
  exact residue_count hab (Nat.mul_pos hm hd) _

end Scan.Sv
end

noncomputable section
namespace Scan
open Finset Filter

namespace Sv

set_option maxHeartbeats 600000 in
theorem sieve_pow {P m : ℕ} (hP : 1 < P) (hm : 1 ≤ m)
    {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1)
    (S : Finset ℕ) (hS : ∀ n ∈ S, P ≤ n) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h : ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (P:ℝ)^(2*κ) → d.Coprime m →
        |(∑ n ∈ S.filter (fun n => d ∣ n), w n) - M/d| ≤ E) :
    (∑ n ∈ S.filter Nat.Prime, w n) ≤
      (4/κ) * M * Real.sqrt m / Real.log P + (P:ℝ)^(6*κ) * E := by
  have hp : 1 < (P:ℝ) := by exact_mod_cast hP
  have hp0 : 0 < (P:ℝ) := by linarith
  have hl := Real.log_pos hp
  let y := (P:ℝ)^κ
  let z := ⌊y⌋₊
  have hy : 1 ≤ y := Real.one_le_rpow hp.le hk.le
  have hy' : 0 ≤ y := zero_le_one.trans hy
  have hz : 1 ≤ z := Nat.floor_pos.mpr hy
  have hz' : (z:ℝ) ≤ y := Nat.floor_le hy'
  have hzP : z < P := by exact_mod_cast hz'.trans_lt (Real.rpow_lt_self_of_one_lt hp hk')
  have hg : (∑ n ∈ S.filter Nat.Prime, w n) ≤ M / density m z + (z:ℝ)^6*E := by
    refine sieve hz S (fun n hn => hzP.trans_le (hS n hn)) w hw hM hE (fun d hd he => h d hd ?_)
    calc
      _ ≤ (z:ℝ)^2 := by exact_mod_cast he
      _ ≤ y^2 := by gcongr
      _ = _ := by
        unfold y
        rw [← Real.rpow_mul_natCast hp0.le]
        norm_num
        rw [mul_comm]
  apply hg.trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hE)
  · have hb := density_lower m hm y hy'
    unfold y at hb
    rw [Real.log_rpow hp0] at hb
    have hD : 0 < density m z := zero_lt_one.trans_le (density_ge_one m hz)
    field_simp
    change κ * Real.log P ≤ 4 * Real.sqrt m * density m z at hb
    nlinarith [mul_le_mul_of_nonneg_left hb hM]
  · calc
      _ ≤ y^6 := by gcongr
      _ = _ := by
        unfold y
        rw [← Real.rpow_mul_natCast hp0.le]
        norm_num
        rw [mul_comm]

end Sv

set_option maxHeartbeats 600000 in
theorem ix_weight : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ P : ℕ in atTop,
    ∀ (w : ℕ → ℝ) (M : ℝ), (∀ n, 0 ≤ w n) → 0 ≤ M →
      (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (P:ℝ)^δ →
        |(∑ n ∈ (Icc P (2*P)).filter (fun n => d ∣ n), w n) - M/d| ≤ (P:ℝ)^(1-δ)) →
      (∑ n ∈ (Icc P (2*P)).filter Nat.Prime, w n) ≤ C * M / Real.log P + (P:ℝ)^(1-δ/2) := by
  intro δ hδ
  let κ := min (δ/12) (1/12)
  have hk : 0 < κ := by unfold κ; positivity
  have hd : κ ≤ δ/12 := min_le_left _ _
  have h1 : κ ≤ 1/12 := min_le_right _ _
  refine ⟨4/κ, (le_div_iff₀ hk).mpr (by linarith), ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with P hP
  intro w M hw hM h
  have hp : 1 < (P:ℝ) := by exact_mod_cast hP
  have hp0 : 0 < (P:ℝ) := by linarith
  have hg := Sv.sieve_pow hP (m := 1) le_rfl hk (by linarith) (Icc P (2*P))
    (fun _ hn => (mem_Icc.mp hn).1) w hw hM (E := (P:ℝ)^(1-δ)) (by positivity)
    (fun d hd' he _ => h d hd' (he.trans <| Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)))
  rw [Nat.cast_one, Real.sqrt_one, mul_one, ← Real.rpow_add hp0] at hg
  exact hg.trans (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)))

set_option maxHeartbeats 600000 in
theorem ix_ap : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ P : ℕ in atTop,
    ∀ (m a A B : ℕ), 1 ≤ m → P ≤ A → A ≤ B → B ≤ 2*P →
      (((Icc A B).filter fun q => q.Prime ∧ Nat.ModEq m q a).card : ℝ) ≤
        C * ((B:ℝ)-A+1) / (Real.sqrt m * Real.log P) + (P:ℝ)^(1/2:ℝ) := by
  refine ⟨48, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with P hP
  intro m a A B hm hA hab _
  have hM : 0 ≤ ((B:ℝ)-A+1)/m := by
    have h' : (A:ℝ) ≤ B := by exact_mod_cast hab
    exact div_nonneg (by linarith) (by positivity)
  let S := (Icc A B).filter fun n => Nat.ModEq m n a
  have hs (n) (hn : n ∈ S) : P ≤ n := hA.trans (mem_Icc.mp (mem_filter.mp hn).1).1
  have hg := Sv.sieve_pow hP hm (κ := 1/12) (by norm_num) (by norm_num) S hs
    (fun _ => 1) (fun _ => zero_le_one) hM (E := 1) zero_le_one (by
      intro d hd _ hc
      simpa only [S, sum_const, nsmul_eq_mul, mul_one] using Sv.prog_count a hab hm hd hc)
  have hq : S.filter Nat.Prime = (Icc A B).filter (fun q => q.Prime ∧ Nat.ModEq m q a) := by
    ext q
    simp only [S, mem_filter]
    tauto
  rw [hq, sum_const, nsmul_eq_mul, mul_one, mul_one, show (6:ℝ)*(1/12)=1/2 by norm_num] at hg
  refine hg.trans (add_le_add (le_of_eq ?_) le_rfl)
  have hmr : 0 < (m:ℝ) := by positivity
  have hlog := Real.log_pos (show 1 < (P:ℝ) by exact_mod_cast hP)
  have hsqr := Real.sq_sqrt hmr.le
  field_simp
  nlinarith [congrArg (fun x : ℝ => (B-A+1:ℝ)*x) hsqr]

end Scan
end

noncomputable section
namespace Scan.Vdc

def diff (h : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - f (x+h)

structure Good (P A B k : ℕ) (L Z : ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) : Prop where
  df : ∀ x ∈ Set.Icc (A:ℝ) B, HasDerivAt f (g 0 x) x
  dg : ∀ j ≤ k, ∀ x ∈ Set.Icc (A:ℝ) B, HasDerivAt (g j) (-g (j+1) x) x
  bound : ∀ j ≤ k+1, ∀ x ∈ Set.Icc (A:ℝ) B,
    L/Z ≤ g j x * (P:ℝ)^(j+1) ∧ g j x * (P:ℝ)^(j+1) ≤ L*Z

lemma mean {u v : ℝ} {f g : ℝ → ℝ} (hu : u < v)
    (h : ∀ x ∈ Set.Icc u v, HasDerivAt f (g x) x) :
    ∃ t ∈ Set.Icc u v, f v - f u = g t * (v-u) := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hu
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Set.Ioo_subset_Icc_self hx))
  exact ⟨t, Set.Ioo_subset_Icc_self ht, ((eq_div_iff (sub_pos.mpr hu).ne').mp he).symm⟩

variable {P A B k : ℕ} {L Z : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

lemma Good.shift (hf : Good P A B (k+1) L Z f g) (hP : 0 < (P:ℝ))
    {h : ℕ} (hh : 0 < h) (hb : h ≤ B) :
    Good P A (B-h) k (L*h/P) Z (diff h f) (fun j => diff h (g j)) := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have sub {x : ℝ} (hx : x ∈ Set.Icc (A:ℝ) (↑(B-h))) :
      Set.Icc x (x+h) ⊆ Set.Icc (A:ℝ) B := by
    rw [Nat.cast_sub hb] at hx
    exact Set.Icc_subset_Icc hx.1 (by linarith [hx.2])
  have he {x : ℝ} (hx : x ∈ Set.Icc (A:ℝ) (↑(B-h))) :
      x ∈ Set.Icc (A:ℝ) B ∧ x+h ∈ Set.Icc (A:ℝ) B :=
    ⟨sub hx ⟨le_rfl, by linarith⟩,sub hx ⟨by linarith,le_rfl⟩⟩
  constructor
  · intro x hx
    exact (hf.df x (he hx).1).sub ((hf.df _ (he hx).2).comp_add_const x h)
  · intro j hj x hx
    have h₁ := hf.dg j (by omega) x (he hx).1
    have h₂ := hf.dg j (by omega) (x+h) (he hx).2
    change HasDerivAt _ (-(g (j+1) x - g (j+1) (x+h))) _
    rw [neg_sub']
    exact h₁.sub (h₂.comp_add_const x h)
  · intro j hj x hx
    obtain ⟨t,ht,het⟩ := mean (f := g j) (g := fun t => -g (j+1) t)
      (show x < x+h by linarith) (fun t ht => hf.dg j hj t (sub hx ht))
    have hc : diff h (g j) x = g (j+1) t * h := by
      unfold diff
      linarith
    obtain ⟨hlo,hhi⟩ := hf.bound (j+1) (by omega) t (sub hx ht)
    have hh' : 0 ≤ (h:ℝ) / P := by positivity
    change _ ≤ diff h (g j) x * _ ∧ diff h (g j) x * _ ≤ _
    rw [hc,show g (j+1) t * h * (P:ℝ)^(j+1) =
      g (j+1) t * (P:ℝ)^(j+1+1) * (h/P) by rw [pow_succ _ (j+1)]; field_simp,
      show L*h/P/Z = L/Z*(h/P) by ring,
      show L*h/P*Z = L*Z*(h/P) by ring]
    exact ⟨mul_le_mul_of_nonneg_right hlo hh',mul_le_mul_of_nonneg_right hhi hh'⟩

end Scan.Vdc
end

noncomputable section
namespace Scan.Vdc

def logJet (T : ℝ) (j : ℕ) (x : ℝ) : ℝ := T*j.factorial/x^(j+1)

private lemma dlogJet (T : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logJet T j) (-logJet T (j+1) x) x := by
  have h₁ := (hasDerivAt_pow (j+1) x).inv (by positivity)
  have h₂ := h₁.const_mul (T*(j.factorial:ℝ))
  simp only [Nat.add_sub_cancel] at h₂
  unfold logJet
  convert h₂ using 1
  · funext t
    exact div_eq_mul_inv _ _
  rw [Nat.factorial_succ]
  push_cast
  simp only [pow_succ]
  field_simp

theorem log_good {P A B : ℕ} {T Z : ℝ}
    (hp : 0 < (P:ℝ)) (ha : P ≤ A) (hb : B ≤ 2*P)
    (ht : 0 < T) (hz : (Nat.factorial 17:ℝ) ≤ Z) :
    Good P A B 16 T Z (fun x => T*Real.log x) (logJet T) := by
  have hr {x : ℝ} (hx : x ∈ Set.Icc (A:ℝ) B) :
      0 < x ∧ (P:ℝ) ≤ x ∧ x ≤ 2*P := by
    have hx₁ := (Nat.cast_le.mpr ha : (P:ℝ) ≤ A).trans hx.1
    exact ⟨hp.trans_le hx₁,hx₁,hx.2.trans (by exact_mod_cast hb)⟩
  constructor
  · intro x hx
    simpa [logJet, div_eq_mul_inv] using (Real.hasDerivAt_log (hr hx).1.ne').const_mul T
  · intro j _ x hx
    exact dlogJet T j (hr hx).1
  · intro j hj x hx
    obtain ⟨hx₀,hx₁,hx₂⟩ := hr hx
    have he : logJet T j x * (P:ℝ)^(j+1) =
        T*(j.factorial:ℝ)*((P:ℝ)/x)^(j+1) := by
      rw [logJet,div_pow]
      ring
    have hq : (1:ℝ) / 2 ≤ (P:ℝ)/x := by rw [le_div_iff₀ hx₀]; linarith
    have hq' : (P:ℝ)/x ≤ 1 := by rw [div_le_iff₀ hx₀]; linarith
    have hfl : (1:ℝ) ≤ j.factorial := by
      exact_mod_cast Nat.factorial_pos j
    have hfu : (j.factorial:ℝ) ≤ Z :=
      le_trans (by exact_mod_cast Nat.factorial_le (show j ≤ 17 from hj)) hz
    have hw : (2:ℝ)^18 ≤ Z := by
      refine le_trans ?_ hz
      norm_num [Nat.factorial]
    have hw' : (2:ℝ)^(j+1) ≤ Z :=
      le_trans (pow_le_pow_right₀ (by norm_num) (show j+1 ≤ 18 by omega)) hw
    rw [he]
    constructor
    · calc
        _ ≤ T / (2:ℝ)^(j+1) := div_le_div_of_nonneg_left ht.le (by positivity) hw'
        _ = T * 1 * ((1:ℝ)/2)^(j+1) := by rw [div_pow,one_pow]; ring
        _ ≤ _ := by
          gcongr
    · calc
        _ ≤ T * Z * (1:ℝ)^(j+1) := by gcongr
        _ = _ := by simp

end Scan.Vdc
end

noncomputable section
namespace Scan.Vdc
open Finset
open scoped ComplexConjugate

def E (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))

lemma E_norm (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

lemma E_sub (x y : ℝ) : E x * conj (E y) = E (x-y) := by
  rw [E,E,E, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp
  ring

def block (A B d : ℕ) := (Icc A B).filter (fun n => d ∣ n)

lemma mem_block {A B d n : ℕ} : n ∈ block A B d ↔ (A ≤ n ∧ n ≤ B) ∧ d ∣ n :=
  by simp [block]

lemma block_le {P A B d : ℕ} (hP : 1 ≤ P) (hb : B ≤ 2*P) :
    ((block A B d).card : ℝ) ≤ 3*(P:ℝ) := by
  have hsub : block A B d ⊆ range (2*P+1) := by
    intro i hi
    exact mem_range.mpr (by have h := (mem_block.mp hi).1.2; omega)
  have hc := card_le_card hsub
  rw [card_range] at hc
  exact_mod_cast (show (block A B d).card ≤ 3*P by omega)

def total (A B d : ℕ) (f : ℝ → ℝ) : ℂ :=
  ∑ n ∈ block A B d, E (f n)

lemma E_err {x y : ℝ} (h : x < y) (hu : y-x ≤ 1) :
    ‖Complex.I * E x - (((y-x)⁻¹:ℝ):ℂ) * (E y - E x)‖ ≤ y-x := by
  let θ := y-x
  have ht : 0 < θ := sub_pos.mpr h
  have hn : ‖Complex.I * (θ:ℂ)‖ = θ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have he := Complex.exp_bound_sq (Complex.I * (x:ℂ)) (Complex.I * (θ:ℂ)) (hn.le.trans hu)
  rw [hn, Complex.norm_exp_I_mul_ofReal, one_mul, smul_eq_mul,
    show Complex.I * (x:ℂ) + Complex.I * (θ:ℂ) = Complex.I * (y:ℂ) by
      unfold θ; push_cast; ring] at he
  change ‖E y - E x - Complex.I * (θ:ℂ) * E x‖ ≤ θ^2 at he
  apply le_of_mul_le_mul_left _ ht
  change θ * ‖Complex.I * E x - ((θ⁻¹:ℝ):ℂ) * (E y - E x)‖ ≤ θ*θ
  nth_rw 1 [← show ‖(θ:ℂ)‖ = θ by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]]
  rw [← norm_mul]
  have hw : (θ:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [show (θ:ℂ)*(Complex.I * E x - ((θ⁻¹:ℝ):ℂ)*(E y - E x)) =
      -(E y - E x - Complex.I * (θ:ℂ) * E x) by push_cast; field_simp; ring, norm_neg]
  simpa only [sq] using he

end Scan.Vdc
end

noncomputable section
namespace Scan.Vdc
open Finset

private lemma scale_diff {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    ‖(((a-b:ℝ):ℂ)) * E x‖ = b-a := by
  rw [norm_mul, E_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

private lemma step_aux {S : ℂ} {x y a b ε D : ℝ}
    (h : x < y) (hu : y-x ≤ ε) (hε : ε ≤ 1)
    (ha : a ≤ (y-x)⁻¹) (hb : (y-x)⁻¹ ≤ b)
    (hS : ‖Complex.I * S - (Complex.I+(a:ℂ))*E x‖ ≤ a + D) :
    ‖Complex.I * (E y + S) - (Complex.I+(b:ℂ))*E y‖ ≤ b + (D+ε) := by
  let w := (y-x)⁻¹
  have he : ‖Complex.I*E x - (w:ℂ)*(E y-E x)‖ ≤ ε := (E_err h (hu.trans hε)).trans hu
  calc
    _ = ‖(Complex.I*S - (Complex.I+(a:ℂ))*E x) +
      (Complex.I*E x - (w:ℂ)*(E y-E x)) + ((a-w:ℝ):ℂ)*E x + ((w-b:ℝ):ℂ)*E y‖ := by
        congr 1
        push_cast
        ring
    _ ≤ a+D+ε + (w-a) + (b-w) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add hS he))
          (scale_diff ha x).le))
        (scale_diff hb y).le)
    _ = _ := by ring

private def chain (f u : ℕ → ℝ) (ε : ℝ) (s : Finset ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → (∀ k ∈ s, i < k → j ≤ k) →
    f i < f j ∧ f j - f i ≤ ε ∧ u i ≤ (f j - f i)⁻¹ ∧ (f j - f i)⁻¹ ≤ u j

private lemma iterate (f u : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (h₁ : ε ≤ 1)
    (s : Finset ℕ) (hs : chain f u ε s) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hn : s.Nonempty) : ∃ j ∈ s, (∀ i ∈ s, i ≤ j) ∧
    ‖Complex.I * (∑ i ∈ s, E (f i)) - (Complex.I+(u j:ℂ))*E (f j)‖ ≤
       u j + s.card*ε := by
  induction s using Finset.induction_on_max with
  | empty => simp at hn
  | insert j s hj ih =>
    have hn' : j ∉ s := fun hj' => (hj j hj').false
    have hj' : j ∈ insert j s := mem_insert_self j s
    refine ⟨j, hj', ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (hj i hi).le
    rw [sum_insert hn',card_insert_of_notMem hn',Nat.cast_add,
      Nat.cast_one,add_mul _ _ ε,one_mul]
    rcases s.eq_empty_or_nonempty with he | he
    · subst s
      rw [sum_empty,add_zero,card_empty,Nat.cast_zero,zero_mul,zero_add,
        show Complex.I*E (f j) - (Complex.I+(u j:ℂ))*E (f j) = -((u j:ℂ)*E (f j)) by ring,
        norm_neg,norm_mul,E_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (hu j hj')]
      exact le_add_of_nonneg_right hε
    have hs' : chain f u ε s := by
      intro a ha b hb hab hgap
      apply hs _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb) hab
      intro k hk hk'
      rcases mem_insert.mp hk with rfl | hk
      · exact (hj b hb).le
      exact hgap k hk hk'
    obtain ⟨i,hi,hm,hS⟩ := ih hs' (fun k hk => hu k (mem_insert_of_mem hk)) he
    have hnext : ∀ k ∈ insert j s, i < k → j ≤ k := by
      intro k hk hk'
      rcases mem_insert.mp hk with rfl | hk
      · exact le_rfl
      exact False.elim ((hm k hk).not_gt hk')
    obtain ⟨hij,he',hi',hj''⟩ := hs i (mem_insert_of_mem hi) j hj' (hj i hi) hnext
    exact step_aux hij he' h₁ hi' hj'' hS

lemma first_test {A B d : ℕ} (hd : 1 ≤ d) (f : ℝ → ℝ) (u : ℕ → ℝ)
    {ε D : ℝ} (hε : 0 ≤ ε) (h₁ : ε ≤ 1) (hD : 0 ≤ D)
    (hu : ∀ i ∈ block A B d, 0 ≤ u i ∧ u i ≤ D)
    (hs : ∀ i ∈ block A B d, ∀ j ∈ block A B d, j = i+d →
      f i < f j ∧ f j - f i ≤ ε ∧ u i ≤ (f j - f i)⁻¹ ∧ (f j - f i)⁻¹ ≤ u j) :
    ‖total A B d f‖ ≤ 1 + 2*D + (block A B d).card*ε := by
  have hc : chain (fun n => f n) u ε (block A B d) := by
    intro i hi j hj hij hgap
    apply hs i hi j hj
    obtain ⟨⟨ha,_⟩,hdi⟩ := mem_block.mp hi
    obtain ⟨⟨_,hb⟩,hdj⟩ := mem_block.mp hj
    have hsub : d ≤ j-i := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdj hdi)
    have hn : i+d ∈ block A B d := mem_block.mpr ⟨⟨by omega,by omega⟩,dvd_add hdi dvd_rfl⟩
    have := hgap _ hn (by omega)
    omega
  rcases (block A B d).eq_empty_or_nonempty with he | he
  · rw [total,he,sum_empty,norm_zero]
    positivity
  obtain ⟨j,hj,_,hj'⟩ := iterate (fun n => f n) u hε h₁ _ hc
    (fun i hi => (hu i hi).1) he
  have hj'' := hu j hj
  calc
    _ = ‖Complex.I * total A B d f‖ := by rw [norm_mul,Complex.norm_I,one_mul]
    _ ≤ ‖Complex.I * total A B d f - (Complex.I+(u j:ℂ))*E (f j)‖ +
        ‖(Complex.I+(u j:ℂ))*E (f j)‖ := norm_le_norm_sub_add _ _
    _ ≤ u j + (block A B d).card * ε + (1 + u j) := by
      refine add_le_add hj' ?_
      rw [norm_mul,E_norm,mul_one]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj''.1]
    _ ≤ _ := by linarith only [hj''.2]

end Scan.Vdc
end

noncomputable section
namespace Scan.Vdc
open Finset

variable {P A B d k : ℕ} {L Z : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

private lemma slope_bounds (hg : Good P A B k L Z f g) (hp : 0 < (P:ℝ))
    (hz : 6 ≤ Z) (he : (P:ℝ) = Z^40) (hl : Z^4 ≤ L) (hu : L ≤ Z^32)
    (hd : 1 ≤ (d:ℝ)) (hd' : (d:ℝ) ≤ Z) {x : ℝ} (hx : x ∈ Set.Icc (A:ℝ) B) :
    Z^2 / (P:ℝ) ≤ g 0 x * d ∧ g 0 x * d ≤ 1 / Z^2 := by
  have hz' : 1 ≤ Z := by linarith
  have hz₀ : 0 < Z := by linarith
  obtain ⟨h₁,h₂⟩ := hg.bound 0 (by omega) x hx
  rw [pow_one] at h₁ h₂
  have hh : Z^2 ≤ g 0 x * P := by
    apply le_trans _ h₁
    rw [le_div_iff₀ hz₀, ← pow_succ]
    exact (pow_le_pow_right₀ hz' (by decide : 3 ≤ 4)).trans hl
  constructor
  · rw [div_le_iff₀ hp,mul_right_comm]
    exact hh.trans (le_mul_of_one_le_right (by linarith [sq_nonneg Z]) hd)
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul]
    calc
      _ = (g 0 x * P) * d * Z^2 := by ring
      _ ≤ (Z^32 * Z) * Z * Z^2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (h₂.trans (mul_le_mul_of_nonneg_right hu hz₀.le)) hd'
            (by positivity) (by positivity)) (sq_nonneg _)
      _ = Z^36 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hz' (by decide : 36 ≤ 40)).trans he.ge

private lemma curve (hg : Good P A B k L Z f g) (hp : 0 < (P:ℝ))
    (hz : 0 < Z) (hl : 0 < L) :
    AntitoneOn (g 0) (Set.Icc (A:ℝ) B) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  have hs := Set.Icc_subset_Icc hx.1 hy.2
  obtain ⟨t,ht,he⟩ := mean (f := g 0) (g := fun t => -g 1 t) h
    (fun z h' => hg.dg 0 (Nat.zero_le _) _ (hs h'))
  have ht' := (hg.bound 1 (by omega) t (hs ht)).1
  have hpos : 0 < g 1 t :=
    pos_of_mul_pos_left ((div_pos hl hz).trans_le ht') (by positivity)
  exact sub_nonpos.mp (he.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hpos.le) (sub_nonneg.mpr h.le)))

lemma first (hg : Good P A B k L Z f g) (hp : 0 < (P:ℝ))
    (hz : 6 ≤ Z) (he : (P:ℝ) = Z^40) (hl : Z^4 ≤ L) (hu : L ≤ Z^32)
    (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ Z) (hb : B ≤ 2*P) :
    ‖total A B d f‖ ≤ (P:ℝ)/Z := by
  have hz' : 1 ≤ Z := by linarith
  have hz₀ : 0 < Z := by linarith
  have hl₀ : 0 < L := lt_of_lt_of_le (by positivity) hl
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₂ : 0 < (d:ℝ) := by linarith
  have h₃ : 0 < Z^2 / (P:ℝ) := by positivity
  have bd := @slope_bounds P A B d k L Z f g hg hp hz he hl hu h₁ hd'
  have ha := curve hg hp hz₀ hl₀
  have mm (i : ℕ) (hi : i ∈ block A B d) : (i:ℝ) ∈ Set.Icc (A:ℝ) B := by
    obtain ⟨⟨l,u⟩,_⟩ := mem_block.mp hi
    exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩
  have hp₁ : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
  have he₁ : 1/Z^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ hz'
  have he₂ : (Z^2:ℝ) ≤ P :=
    (pow_le_pow_right₀ hz' (by decide : 2 ≤ 40)).trans he.ge
  refine le_trans (first_test hd f (fun i => (g 0 i * d)⁻¹)
    (ε := 1/Z^2) (D := P/Z^2) (by positivity) he₁ (by positivity) ?_ ?_) ?_
  · intro i hi
    have hge := (bd (mm i hi)).1
    refine ⟨inv_nonneg.mpr (h₃.le.trans hge), ?_⟩
    simpa only [one_div,inv_div] using one_div_le_one_div_of_le h₃ hge
  · intro i hi j hj h
    have hi' := mm i hi
    have hj' := mm j hj
    have hij : (i:ℝ) < j := by exact_mod_cast (show i < j by omega)
    have hs := Set.Icc_subset_Icc hi'.1 hj'.2
    obtain ⟨t,ht,ht'⟩ := mean (f := f) (g := g 0) hij (fun z hz => hg.df z (hs hz))
    rw [show (j:ℝ) - i = d by rw [h,Nat.cast_add]; ring] at ht'
    have hp' := h₃.trans_le (bd (hs ht)).1
    have hq' := h₃.trans_le (bd hj').1
    have h₄ := mul_le_mul_of_nonneg_right (ha hi' (hs ht) ht.1) h₂.le
    have h₅ := mul_le_mul_of_nonneg_right (ha (hs ht) hj' ht.2) h₂.le
    rw [ht']
    exact ⟨sub_pos.mp (ht'.trans_gt hp'), (bd (hs ht)).2,
      (inv_le_inv₀ (hp'.trans_le h₄) hp').mpr h₄,
      (inv_le_inv₀ hp' hq').mpr h₅⟩
  · have hc := block_le (A := A) (d := d) hp₁ hb
    calc
      _ ≤ 1 + 2*((P:ℝ)/Z^2) + (3*(P:ℝ))*(1/Z^2) := by gcongr
      _ ≤ _ := by
        field_simp
        linarith only [he₂, mul_le_mul_of_nonneg_left hz hp.le]

end Scan.Vdc
end

noncomputable section
namespace Scan.Vdc
open Finset
open scoped Classical ComplexConjugate

def par (a b : ℂ) : ℝ := (a * conj b).re

lemma par_self (a : ℂ) : par a a = ‖a‖^2 := by
  rw [par, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma par_swap (a b : ℂ) : par a b = par b a := by
  simp [par,Complex.mul_re,mul_comm]

def corr (P : ℕ) (F : ℕ → ℂ) (u v : ℕ) : ℝ :=
  ∑ n ∈ range (2*P+1), par (F (n+u)) (F (n+v))

lemma corr_swap (P : ℕ) (F : ℕ → ℂ) (u v : ℕ) : corr P F u v = corr P F v u :=
  sum_congr rfl fun _ _ => par_swap _ _

def mask (A B d : ℕ) (f : ℝ → ℝ) (n : ℕ) : ℂ :=
  if n ∈ block A B d then E (f n) else 0

variable {P A B d : ℕ}

lemma sweep (ha : P ≤ A) (hb : B ≤ 2*P) (d : ℕ)
    (f : ℝ → ℝ) {u : ℕ} (hu : u ≤ P) :
    ∑ n ∈ range (2*P+1), mask A B d f (n+u) = total A B d f := by
  unfold mask total
  rw [← sum_filter]
  apply sum_bij' (fun n _ => n+u) (fun n _ => n-u)
  · exact fun _ h => (mem_filter.mp h).2
  · intro n hn
    have h := (mem_block.mp hn).1
    rw [mem_filter,mem_range,Nat.sub_add_cancel (by omega : u ≤ n)]
    exact ⟨by omega,hn⟩
  · intro n _
    omega
  · intro n hn
    have h := (mem_block.mp hn).1
    omega
  · intro _ _
    rfl

lemma diagonal (hp : 1 ≤ P) (A B d : ℕ) (f : ℝ → ℝ) (u : ℕ) :
    corr P (mask A B d f) u u ≤ 3*(P:ℝ) := by
  calc
    _ ≤ ∑ _n ∈ range (2*P+1), (1:ℝ) := by
      apply sum_le_sum
      intro n _
      rw [par_self,mask]
      split
      · rw [E_norm,one_pow]
      · simp
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_one]
      exact_mod_cast (show 2*P+1 ≤ 3*P by omega)

private lemma shifted {h : ℕ} (hh : h ≤ B) (hd : d ∣ h) (f : ℝ → ℝ) (n : ℕ) :
    mask A B d f n * conj (mask A B d f (n+h)) = mask A (B-h) d (diff h f) n := by
  have he : n ∈ block A (B-h) d ↔ n ∈ block A B d ∧ n+h ∈ block A B d := by
    simp only [mem_block]
    constructor
    · rintro ⟨⟨ha,hb⟩,hi⟩
      exact ⟨⟨⟨ha,by omega⟩,hi⟩,⟨⟨by omega,by omega⟩,dvd_add hi hd⟩⟩
    · rintro ⟨⟨⟨ha,_⟩,hi⟩,⟨⟨_,hb⟩,_⟩⟩
      exact ⟨⟨ha,by omega⟩,hi⟩
  simp only [mask,he]
  by_cases hi : n ∈ block A B d
  · by_cases hj : n+h ∈ block A B d
    · rw [ite_eq_left hi,ite_eq_left hj,ite_eq_left ⟨hi,hj⟩,E_sub,diff,Nat.cast_add]
    · simp [hj]
  · simp [hi]

lemma corr_bound (ha : P ≤ A) (hb : B ≤ 2*P) (f : ℝ → ℝ)
    {u v : ℕ} (hu : u ≤ P) (huv : u ≤ v) (hh : v-u ≤ B) (hd : d ∣ v-u) :
    corr P (mask A B d f) u v ≤ ‖total A (B-(v-u)) d (diff (v-u) f)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [← sweep ha (Nat.sub_le B (v-u) |>.trans hb) d _ hu, Complex.re_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro n _
  rw [par,← shifted hh hd,add_assoc,Nat.add_sub_of_le huv]

end Scan.Vdc
end

noncomputable section
namespace Scan.Vdc
open Finset
open scoped ComplexConjugate Classical

private lemma par_sum {H : ℕ} (G : ℕ → ℂ) :
    ‖∑ u ∈ range H, G u‖^2 = ∑ u ∈ range H, ∑ v ∈ range H, par (G u) (G v) := by
  rw [← par_self,par,map_sum,sum_mul]
  simp only [mul_sum, Complex.re_sum, par]

private lemma expand {P H : ℕ} (F : ℕ → ℂ) (l : ℕ → ℕ) :
    ∑ n ∈ range (2*P+1), ‖∑ i ∈ range H, F (n+l i)‖^2 =
      ∑ i ∈ range H, ∑ j ∈ range H, corr P F (l i) (l j) := by
  simp_rw [par_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]
  rfl

private lemma cs {P H : ℕ} (F : ℕ → ℂ) (l : ℕ → ℕ) {s : ℂ}
    (he : ∀ i ∈ range H, ∑ n ∈ range (2*P+1), F (n+l i) = s) :
    ((H:ℝ)*‖s‖)^2 ≤ ((2*P+1:ℕ):ℝ) *
      (∑ i ∈ range H, ∑ j ∈ range H, corr P F (l i) (l j)) := by
  let g := fun n => ∑ i ∈ range H, F (n+l i)
  let D := range (2*P+1)
  have hw : (H:ℝ)*‖s‖ = ‖∑ n ∈ D, g n‖ := by
    unfold g D
    rw [sum_comm,sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  rw [hw, ← expand]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le D g) 2) ?_
  have hb := sq_sum_le_card_mul_sum_sq (s := D) (f := fun n => ‖g n‖)
  simpa only [D,g,card_range] using hb

variable {H P A B d : ℕ} {w : ℝ}

private lemma row_bound (hp : 1 ≤ P) (A B d : ℕ) (f : ℝ → ℝ) (l : ℕ → ℕ)
    (hw : 12 ≤ w) (hH : w^3 ≤ (H:ℝ))
    (hr : ∀ i ∈ range H, ∀ j ∈ range H, i < j →
      corr P (mask A B d f) (l i) (l j) ≤ (P:ℝ)/w^3) (i : ℕ) (hi : i ∈ range H) :
    (∑ j ∈ range H, corr P (mask A B d f) (l i) (l j)) ≤
      4 * ((H:ℝ) * ((P:ℝ)/w^3)) := by
  have hw₀ : 0 < w := by linarith
  calc
    _ ≤ ∑ j ∈ range H, ((if j = i then 3*(P:ℝ) else 0) + (P:ℝ)/w^3) := by
      refine sum_le_sum fun j hj => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp only [ite_eq_right h.ne',zero_add]
        exact hr i hi j hj h
      · subst j
        rw [ite_eq_left rfl]
        exact (diagonal hp A B d f (l i)).trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right h.ne,zero_add,corr_swap]
        exact hr j hj i hi h
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left hi,sum_const,card_range,nsmul_eq_mul]
      have ha := mul_le_mul_of_nonneg_right hH (show 0 ≤ (P:ℝ)/w^3 by positivity)
      rw [mul_div_cancel₀ _ (by positivity : (w:ℝ)^3 ≠ 0)] at ha
      linarith only [ha]

theorem vdc (hp : 1 ≤ P) (ha : P ≤ A) (hb : B ≤ 2*P) (f : ℝ → ℝ)
    (l : ℕ → ℕ) (hl : ∀ i ∈ range H, l i ≤ P) (hw : 12 ≤ w) (hH : w^3 ≤ (H:ℝ))
    (hr : ∀ i ∈ range H, ∀ j ∈ range H, i < j →
      corr P (mask A B d f) (l i) (l j) ≤ (P:ℝ)/w^3) :
    ‖total A B d f‖ ≤ (P:ℝ)/w := by
  have hw₀ : 0 < w := by linarith
  have hH₀ : 0 < (H:ℝ) := (by positivity : 0 < w^3).trans_le hH
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hD : ((2*P+1:ℕ):ℝ) ≤ 3*(P:ℝ) :=
    by exact_mod_cast (show 2*P+1 ≤ 3*P by omega)
  apply le_of_mul_le_mul_left _ hH₀
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := cs (H := H) (mask A B d f) l (fun i hi => sweep ha hb d f (hl i hi))
    _ ≤ ((2*P+1:ℕ):ℝ) *
        (∑ _i ∈ range H, 4 * ((H:ℝ) * ((P:ℝ)/w^3))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (row_bound hp A B d f l hw hH hr)) (by positivity)
    _ ≤ 3 * (P:ℝ) * ((H:ℝ) * (4 * ((H:ℝ)*((P:ℝ)/w^3)))) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hD (by positivity)
    _ ≤ _ := by
      field_simp
      linarith

end Scan.Vdc
end

noncomputable section
namespace Scan.Vdc
open Finset

def move (Z : ℝ) (d i : ℕ) := i*(d*⌈Z^20⌉₊)

variable {P d k : ℕ} {Z w L : ℝ}

lemma move_bound (hz : 12 ≤ Z) (hd : (d:ℝ) ≤ Z) (i : ℕ) (hi : i ∈ range ⌈Z⌉₊) :
    (move Z d i : ℝ) ≤ Z^24 := by
  have hz₁ : 1 ≤ Z := by linarith
  have hz₂ : 2 ≤ Z := by linarith
  have hi' := (Nat.lt_ceil.mp (mem_range.mp hi)).le
  have hc : (⌈Z^20⌉₊:ℝ) ≤ Z^21 := by
    have ht : (1:ℝ) ≤ Z^20 := one_le_pow₀ hz₁
    calc
      _ ≤ Z^20 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Z^20)).le
      _ ≤ Z^20 * 2 := by linarith
      _ ≤ Z^20 * Z := mul_le_mul_of_nonneg_left hz₂ (by positivity)
      _ = _ := by ring
  rw [move,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ Z * (Z * Z^21) := by gcongr
    _ = Z^23 := by ring
    _ ≤ Z^24 := pow_le_pow_right₀ hz₁ (by decide)

lemma move_gap (hz : 12 ≤ Z) (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ Z)
    {i j : ℕ} (hj : j ∈ range ⌈Z⌉₊) (hij : i < j) :
    move Z d i < move Z d j ∧ d ∣ move Z d j - move Z d i ∧
    Z^20 ≤ ((move Z d j - move Z d i : ℕ):ℝ) ∧
    ((move Z d j - move Z d i : ℕ):ℝ) ≤ Z^24 := by
  have hz₀ : 0 < Z := by linarith
  have hc : 0 < ⌈Z^20⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  refine ⟨Nat.mul_lt_mul_of_pos_right hij (Nat.mul_pos hd hc), ?_, ?_, ?_⟩
  · exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  · apply le_trans (Nat.le_ceil (Z^20))
    apply Nat.cast_le.mpr
    rw [move,move,← Nat.sub_mul]
    exact le_trans (Nat.le_mul_of_pos_left _ hd)
      (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hij))
  · exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (move_bound hz hd' j hj)

lemma new_bounds {h : ℕ} (hp : 0 < (P:ℝ)) (he : (P:ℝ) = Z^40) (hz : 12 ≤ Z)
    (hl : Z^32 < L) (hu : L ≤ Z^32 * (Z^16)^(k+1)) (ha : Z^20 ≤ (h:ℝ))
    (hb : (h:ℝ) ≤ Z^24) : Z^4 ≤ L*h/P ∧ L*h/P ≤ Z^32 * (Z^16)^k := by
  have hz₀ : 1 ≤ Z := by linarith
  have hz' : 0 < Z := by linarith
  rw [le_div_iff₀ hp,div_le_iff₀ hp,he]
  constructor
  · calc
      _ = Z^44 := by ring
      _ ≤ Z^52 := pow_le_pow_right₀ hz₀ (by decide)
      _ = Z^32*Z^20 := by ring
      _ ≤ _ := mul_le_mul hl.le ha (by positivity) (lt_trans (by positivity) hl).le
  · calc
      _ ≤ Z^32 * (Z^16)^(k+1) * Z^24 := mul_le_mul hu hb (by positivity) (by positivity)
      _ = _ := by rw [pow_succ (Z^16) k]; ring

lemma power_base (hw : 12 ≤ w) (he : w^(3^k:ℕ) = Z) : w ≤ Z := by
  rw [←he]
  exact le_self_pow₀ (by linarith : 1 ≤ w) (by positivity)

lemma power_step (he : w^(3^(k+1):ℕ) = Z) : (w^3)^(3^k:ℕ) = Z := by
  rw [← pow_mul, ← pow_succ', he]

end Scan.Vdc
end

noncomputable section
namespace Scan.Vdc
open Finset

theorem boot {P A d k : ℕ} {Z : ℝ} (hp : 1 ≤ P) (ha : P ≤ A)
    (hz : 12 ≤ Z) (he : (P:ℝ) = Z^40) (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ Z)
    {B : ℕ} {w L : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hb : B ≤ 2*P) (hw : 12 ≤ w) (hw' : w^(3^k:ℕ) = Z)
    (hl : Z^4 ≤ L) (hu : L ≤ Z^32 * (Z^16)^k) (hg : Good P A B k L Z f g) :
    ‖total A B d f‖ ≤ (P:ℝ)/w := by
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast hp
  have hz₁ : 1 ≤ Z := by linarith
  have hz₀ : 0 < Z := by linarith
  have hZ : Z^24 ≤ (P:ℝ) :=
    (pow_le_pow_right₀ hz₁ (by decide : 24 ≤ 40)).trans he.ge
  induction k generalizing B w L f g with
  | zero =>
    have hwz := power_base hw hw'
    have hu' : L ≤ Z^32 := by simpa using hu
    refine (first hg hp₀ (by linarith) he hl hu' hd hd' hb).trans ?_
    exact div_le_div_of_nonneg_left hp₀.le (by linarith) hwz
  | succ k ih =>
    by_cases hx : L ≤ Z^32
    · refine (first hg hp₀ (by linarith) he hl hx hd hd' hb).trans ?_
      exact div_le_div_of_nonneg_left hp₀.le (by linarith) (power_base hw hw')
    by_cases hpb : P ≤ B
    · have hw₃ : 12 ≤ w^3 := by
        exact hw.trans (le_self_pow₀ (by linarith) (by decide : (3:ℕ) ≠ 0))
      have hwz := power_step hw'
      have hH : w^3 ≤ (⌈Z⌉₊:ℝ) := (power_base hw₃ hwz).trans (Nat.le_ceil Z)
      have hm (i : ℕ) (hi : i ∈ range ⌈Z⌉₊) : move Z d i ≤ P :=
        Nat.cast_le.mp ((move_bound hz hd' i hi).trans hZ)
      apply vdc hp ha hb f (move Z d) hm hw hH
      intro i hi j hj hij
      obtain ⟨hij',hdv,hl',hu'⟩ := move_gap hz hd hd' hj hij
      have hp' := Nat.sub_pos_of_lt hij'
      have hB := (Nat.sub_le (move Z d j) (move Z d i)).trans ((hm j hj).trans hpb)
      obtain ⟨hl'',hu''⟩ := new_bounds hp₀ he hz (lt_of_not_ge hx) hu hl' hu'
      exact (corr_bound ha hb f (hm i hi) hij'.le hB hdv).trans
        (ih ((Nat.sub_le _ _).trans hb) hw₃ hwz hl'' hu'' (hg.shift hp₀ hp' hB))
    · have hs : block A B d = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        have ht := (mem_block.mp hn).1
        omega
      rw [total,hs,sum_empty,norm_zero]
      exact div_nonneg hp₀.le (by linarith)

end Scan.Vdc
end

noncomputable section
namespace Scan
open Filter

namespace Vdc

lemma ratio (P m : ℕ) (hm : 0 < m) :
    ((P:ℝ)^((1/40:ℝ)/m))^m = (P:ℝ)^(1/40:ℝ) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ _ (by positivity)]

lemma apply_boot {P : ℕ} (hp : 1 ≤ P) {w Z : ℝ}
    (hw : (Nat.factorial 17:ℝ) ≤ w) (hwz : w^(3^16:ℕ) = Z) (he : (P:ℝ) = Z^40)
    {d : ℕ} (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ w) {T : ℝ} (hl : Z^4 ≤ T) (hu : T ≤ (P:ℝ)^7)
    {A B : ℕ} (ha : P ≤ A) (hb : B ≤ 2*P) :
    ‖total A B d (fun x => T*Real.log x)‖ ≤ (P:ℝ)/w := by
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast hp
  have hw₀ : 12 ≤ w := le_trans (by norm_num [Nat.factorial]) hw
  have hW := power_base (k := 16) hw₀ hwz
  have hz : 12 ≤ Z := hw₀.trans hW
  have hz₀ : 1 ≤ Z := by linarith
  have ht₀ : 0 < T := lt_of_lt_of_le (by positivity) hl
  have hu' : T ≤ Z^32 * (Z^16)^16 := by
    refine hu.trans ?_
    rw [he, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hz₀ (by decide)
  have hg := log_good hp₀ ha hb ht₀ (hw.trans hW)
  exact boot (k := 16) hp ha hz he hd (hd'.trans hW) hb hw₀ hwz hl hu' hg

end Vdc

open Vdc in
theorem ix_vdc : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (P:ℝ)^δ →
    ∀ T : ℝ, (P:ℝ)^(1/10:ℝ) ≤ T → T ≤ (P:ℝ)^(7:ℕ) →
    ∀ A B : ℕ, P ≤ A → B ≤ 2*P →
    ‖∑ n ∈ (Finset.Icc A B).filter (fun n => d ∣ n),
      Complex.exp (Complex.I * ((T * Real.log n : ℝ) : ℂ))‖ ≤ (P:ℝ)^(1-δ) := by
  let δ : ℝ := (1/40) / (↑(3^16:ℕ):ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun P : ℕ => (P:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    ht.eventually (eventually_ge_atTop (Nat.factorial 17:ℝ))] with P hp hw
  let w := (P:ℝ)^δ
  let Z := (P:ℝ)^(1/40:ℝ)
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast hp
  have h₁ : (Nat.factorial 17:ℝ) ≤ w := hw
  have hwz : w^(3^16:ℕ) = Z := Vdc.ratio P (3^16) (by positivity)
  have he : (P:ℝ) = Z^40 := by
    unfold Z
    rw [← Real.rpow_mul_natCast hp₀.le]
    norm_num
  intro d hd hd' T hl hu A B ha hb
  have hl' : Z^4 ≤ T := by
    unfold Z
    rw [← Real.rpow_mul_natCast hp₀.le,
      show (1/40:ℝ) * ↑(4:ℕ) = (1/10:ℝ) by norm_num]
    exact hl
  rw [Real.rpow_sub hp₀, Real.rpow_one]
  exact apply_boot hp h₁ hwz he hd hd' hl' hu ha hb

end Scan
end

noncomputable section
namespace Scan
open Finset Filter

def VBound : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (P:ℝ)^δ →
    ∀ T : ℝ, (P:ℝ)^(1/10:ℝ) ≤ T → T ≤ (P:ℝ)^(7:ℕ) →
      ∀ A B : ℕ, P ≤ A → B ≤ 2*P →
        ‖∑ n ∈ (Icc A B).filter (fun n => d ∣ n),
          Complex.exp (Complex.I * ((T * Real.log n : ℝ) : ℂ))‖ ≤ (P:ℝ)^(1-δ)

namespace Fq

def phase (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

def arc (P : ℕ) (T : ℝ) (z : ℂ) (c : ℝ) : Finset ℕ :=
  (Icc P (2*P)).filter (fun n => n.Prime ∧ ‖phase (T * Real.log n) - z‖ ≤ c)

lemma mem_arc {P n : ℕ} {T c : ℝ} {z : ℂ} :
    n ∈ arc P T z c ↔ (P ≤ n ∧ n ≤ 2*P) ∧ n.Prime ∧ ‖phase (T * Real.log n) - z‖ ≤ c := by
  simp only [arc, mem_filter, mem_Icc]

lemma arc_mono (P : ℕ) (T : ℝ) (z : ℂ) {c d : ℝ} (h : c ≤ d) :
    ((arc P T z c).card : ℝ) ≤ (arc P T z d).card := by
  apply Nat.cast_le.mpr
  refine card_le_card fun n hn => ?_
  obtain ⟨hi,hp,he⟩ := mem_arc.mp hn
  exact mem_arc.mpr ⟨hi,hp,he.trans h⟩

lemma decay {r c : ℝ} (hr : r < 1) (hc : 0 < c) :
    ∀ᶠ P : ℕ in atTop, (P : ℝ)^r ≤ c * P / Real.log P := by
  have ht := (isLittleO_log_rpow_atTop (sub_pos.mpr hr)).def hc
  filter_upwards [eventually_gt_atTop (1 : ℕ), tendsto_natCast_atTop_atTop.eventually ht]
    with P hP hh
  have hp : 1 < (P:ℝ) := by exact_mod_cast hP
  have hp0 : 0 < (P:ℝ) := by linarith
  have hl := Real.log_pos hp
  simp only [Real.norm_eq_abs, abs_of_pos hl, abs_of_pos (Real.rpow_pos_of_pos hp0 _)] at hh
  rw [le_div_iff₀ hl]
  calc
    _ ≤ (P:ℝ)^r * (c * (P:ℝ)^(1-r)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = c * (P:ℝ) := by rw [mul_left_comm, ← Real.rpow_add hp0, add_sub_cancel, Real.rpow_one]

lemma phase_lower {x y : ℝ} (h : x ≤ y) (hu : y-x ≤ 1/2) :
    y-x ≤ 2*‖phase y - phase x‖ := by
  let t := Complex.I * ((y-x : ℝ):ℂ)
  have hn : ‖t‖ = y-x := by
    simp only [t, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h)]
  have he := Complex.exp_bound_sq (Complex.I * (x:ℂ)) t (hn.le.trans (by linarith))
  rw [show Complex.I * (x:ℂ) + t = Complex.I * (y:ℂ) by unfold t; push_cast; ring,
    smul_eq_mul, hn, Complex.norm_exp_I_mul_ofReal, one_mul] at he
  change ‖phase y - phase x - t * phase x‖ ≤ (y-x)^2 at he
  have hb := norm_sub_norm_le (t * phase x) (phase y - phase x)
  rw [norm_mul, hn, phase_norm, mul_one, norm_sub_rev (t * phase x)] at hb
  nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)]

lemma log_gap {P a b : ℕ} (hp : 0 < P) (ha : P ≤ a) (hab : a ≤ b) (hb : b ≤ 2*P) :
    (b:ℝ)-a ≤ 2*P * (Real.log b - Real.log a) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast hp.trans_le ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb' : 0 < (b:ℝ) := ha'.trans_le hab'
  have h := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at h
  have hh : (b:ℝ) ≤ 2*P := by exact_mod_cast hb
  calc
    _ ≤ (b:ℝ) * (Real.log b - Real.log a) := by
      have hs := mul_le_mul_of_nonneg_right h hb'.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hb'.ne'] at hs
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (Real.log_le_log ha' hab'))

end Fq
end Scan
end

noncomputable section
namespace Scan.Fq
open Finset Filter

private def tag (P : ℕ) (T : ℝ) (n : ℕ) :=
  ⌊2*T*(Real.log n - Real.log P)⌋₊

private lemma tag_mem {P n : ℕ} {T : ℝ} (hp : 1 < P) (ht : 100 ≤ T)
    (hn : P ≤ n ∧ n ≤ 2*P) : tag P T n ∈ range (⌊2*T⌋₊+1) := by
  have hpr : 0 < (P : ℝ) := by positivity
  have hnr : 0 < (n : ℝ) := hpr.trans_le (by exact_mod_cast hn.1)
  have htr : 0 ≤ 2*T := by linarith
  have hu : Real.log n - Real.log P ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hnr hpr)
    rw [Real.log_div hnr.ne' hpr.ne'] at h
    have h2 : (n:ℝ)/P ≤ 2 := (div_le_iff₀ hpr).mpr (by exact_mod_cast hn.2)
    linarith
  rw [mem_range, Nat.lt_succ_iff]
  exact Nat.floor_mono (mul_le_of_le_one_right htr hu)

private lemma width {P a b : ℕ} {T c : ℝ} {z : ℂ}
    (hp : 1 < P) (ht : 100 ≤ T)
    (ha : a ∈ arc P T z c) (hb : b ∈ arc P T z c)
    (hab : a ≤ b) (he : tag P T a = tag P T b) :
    (b:ℝ) - a ≤ 8*c*P/T := by
  obtain ⟨⟨hpa,_⟩,_,h1⟩ := mem_arc.mp ha
  obtain ⟨⟨_,hpb⟩,_,h2⟩ := mem_arc.mp hb
  have ht' : 0 < T := by linarith
  have hP : 0 < P := by omega
  have hl := Real.log_le_log (show 0 < (P:ℝ) by positivity)
    (show (P:ℝ) ≤ a by exact_mod_cast hpa)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast hP.trans_le hpa
  have hl' := Real.log_le_log ha' (show (a:ℝ) ≤ b by exact_mod_cast hab)
  have hlow : (tag P T a : ℝ) ≤ 2*T*(Real.log a - Real.log P) :=
    Nat.floor_le (mul_nonneg (by positivity) (sub_nonneg.mpr hl))
  have hu : 2*T*(Real.log b - Real.log P) < (tag P T b : ℝ)+1 := Nat.lt_floor_add_one _
  rw [he] at hlow
  have hphase := phase_lower (mul_le_mul_of_nonneg_left hl' ht'.le)
    (by linarith)
  have htri := dist_triangle (phase (T*Real.log b)) z (phase (T*Real.log a))
  simp only [dist_eq_norm] at htri
  rw [norm_sub_rev z] at htri
  have hg : T * (Real.log b - Real.log a) ≤ 4*c := by linarith
  rw [le_div_iff₀ ht']
  calc
    _ ≤ (2*P * (Real.log b - Real.log a)) * T :=
      mul_le_mul_of_nonneg_right (log_gap hP hpa hab hpb) ht'.le
    _ = 2*P * (T * (Real.log b - Real.log a)) := by ring
    _ ≤ 2*P * (4*c) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 500000 in
private lemma small_count {P : ℕ} {T c C : ℝ} (z : ℂ)
    (hp : 1 < P) (ht : 100 ≤ T) (hc : 0 < c) (hC : 1 ≤ C)
    (h : ∀ m a A B : ℕ, 1 ≤ m → P ≤ A → A ≤ B → B ≤ 2*P →
      (((Icc A B).filter fun q => q.Prime ∧ Nat.ModEq m q a).card : ℝ) ≤
        C * ((B:ℝ)-A+1) / (Real.sqrt m * Real.log P) + (P:ℝ)^(1/2:ℝ)) :
    ((arc P T z c).card : ℝ) ≤
      3*T * (C * (8*c*P/T+1) / Real.log P + (P:ℝ)^(1/2:ℝ)) := by
  have hp' : 1 < (P:ℝ) := by exact_mod_cast hp
  have hl := Real.log_pos hp'
  have ht' : 0 < T := by linarith
  have hC' : 0 < C := by linarith
  let I := range (⌊2*T⌋₊+1)
  let F := fun k => (arc P T z c).filter (fun n => tag P T n = k)
  let W := C * (8*c*P/T+1) / Real.log P + (P:ℝ)^(1/2:ℝ)
  have hw : 0 ≤ W := by unfold W; positivity
  have hi : (I.card : ℝ) ≤ 3*T := by
    unfold I
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*T by positivity)]
  have hk (k : ℕ) : ((F k).card : ℝ) ≤ W := by
    rcases (F k).eq_empty_or_nonempty with he|he
    · simpa [he] using hw
    let a := (F k).min' he
    let b := (F k).max' he
    have ha : a ∈ F k := min'_mem _ _
    have hb : b ∈ F k := max'_mem _ _
    have hab : a ≤ b := le_max' _ _ ha
    obtain ⟨ha', ha''⟩ := mem_filter.mp ha
    obtain ⟨hb', hb''⟩ := mem_filter.mp hb
    have hd := width hp ht ha' hb' hab (ha''.trans hb''.symm)
    have hs : F k ⊆ (Icc a b).filter (fun q => q.Prime ∧ Nat.ModEq 1 q 0) := by
      intro n hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩,
        (mem_arc.mp (mem_filter.mp hn).1).2.1, Nat.modEq_one⟩
    have hg := h 1 0 a b le_rfl (mem_arc.mp ha').1.1 hab (mem_arc.mp hb').1.2
    rw [Nat.cast_one, Real.sqrt_one, one_mul] at hg
    refine ((Nat.cast_le.mpr (card_le_card hs)).trans hg).trans ?_
    unfold W
    gcongr
  have hs : (arc P T z c).card = ∑ k ∈ I, (F k).card :=
    card_eq_sum_card_fiberwise (f := tag P T) (t := I)
      (fun n hn => tag_mem hp ht (mem_arc.mp hn).1)
  rw [hs, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ I, W := sum_le_sum (fun k _ => hk k)
    _ = (I.card:ℝ) * W := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hi hw

set_option maxHeartbeats 800000 in
theorem low : ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop,
    ∀ (T : ℝ) (z : ℂ), 100 ≤ T → T ≤ (P:ℝ)^(1/10:ℝ) →
      ((arc P T z c).card : ℝ) ≤ (P:ℝ)/(1000000*Real.log P) := by
  obtain ⟨C,hC,h⟩ := ix_ap
  have hCp : 0 < C := by linarith
  let c := 1/(100000000*C)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  have hlog : ∀ᶠ P : ℕ in atTop, 1 ≤ Real.log P :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [h, hlog, decay (r := 3/5) (by norm_num) hc, eventually_gt_atTop (1:ℕ)]
    with P hp hl hsmall hP
  intro T z ht ht'
  have hp' : 1 < (P:ℝ) := by exact_mod_cast hP
  have hp0 : 0 < (P:ℝ) := by linarith
  have hl' : 0 < Real.log P := by linarith
  have ht0 : 0 < T := by linarith
  have h1 : C / Real.log P ≤ C := div_le_self hCp.le hl
  have h2 : C / Real.log P + (P:ℝ)^(1/2:ℝ) ≤ 2*C*(P:ℝ)^(1/2:ℝ) := by
    have hh := Real.one_le_rpow hp'.le (show (0:ℝ) ≤ 1/2 by norm_num)
    nlinarith
  apply (small_count z hP ht hc hC hp).trans
  calc
    _ = 24*C*c*P/Real.log P + 3*T*(C / Real.log P + (P:ℝ)^(1/2:ℝ)) := by
      field_simp
      ring
    _ ≤ 24*C*c*P/Real.log P + 3*(P:ℝ)^(1/10:ℝ)*(2*C*(P:ℝ)^(1/2:ℝ)) := by
      gcongr
    _ = 24*C*c*P/Real.log P + 6*C*(P:ℝ)^(3/5:ℝ) := by
      rw [show (3/5:ℝ) = 1/10 + 1/2 by norm_num, Real.rpow_add hp0]
      ring
    _ ≤ 24*C*c*P/Real.log P + 6*C*(c*P/Real.log P) := by gcongr
    _ ≤ _ := by
      unfold c
      field_simp
      nlinarith

end Scan.Fq
end

noncomputable section
namespace Scan.Fq
open Finset Filter
open scoped ComplexConjugate

def turn (T : ℝ) (z : ℂ) (n : ℕ) := phase (T * Real.log n) * conj z

def kernel (K : ℕ) (x : ℂ) : ℝ := ‖∑ j ∈ range K, x ^ j‖ ^ 2

lemma turn_norm {z : ℂ} (hz : ‖z‖ = 1) (T : ℝ) (n : ℕ) : ‖turn T z n‖ = 1 := by
  simp [turn, phase_norm, hz]

lemma abs_sq (x : ℂ) : x * conj x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma phase_pow (x : ℝ) (j : ℕ) : (phase x)^j = phase (j*x) := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma pow_gap {x : ℂ} (hx : ‖x‖ = 1) (j : ℕ) : ‖x^j - 1‖ ≤ j*‖x-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show x^(j+1)-1 = x^j*(x-1)+(x^j-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, hx, one_pow, one_mul, Nat.cast_add, Nat.cast_one]
    linarith

lemma kernel_lower {x : ℂ} {K : ℕ} (hk : 0 < K) (hx : ‖x‖ = 1)
    (h : ‖x-1‖ ≤ 1/(2*K)) : (K:ℝ)^2/4 ≤ kernel K x := by
  have ht : ‖(∑ j ∈ range K, x^j) - (K:ℂ)‖ ≤ (K:ℝ)/2 := by
    calc
      _ = ‖∑ j ∈ range K, (x^j-1)‖ := by simp [sum_sub_distrib]
      _ ≤ ∑ _ ∈ range K, (1:ℝ)/2 := by
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro j hj
        refine (pow_gap hx j).trans ?_
        calc
          _ ≤ (K:ℝ) * (1/(2*K)) :=
            mul_le_mul (Nat.cast_le.mpr (mem_range.mp hj).le) h (norm_nonneg _) (by positivity)
          _ = _ := by field_simp
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hg := norm_sub_norm_le (K:ℂ) (∑ j ∈ range K, x^j)
  rw [norm_sub_rev, Complex.norm_natCast] at hg
  unfold kernel
  nlinarith

lemma arc_weight {P K : ℕ} {T : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (hk : 0 < K) :
    ((arc P T z (1/(2*K))).card : ℝ) * ((K:ℝ)^2/4) ≤
      ∑ n ∈ (Icc P (2*P)).filter Nat.Prime, kernel K (turn T z n) := by
  let A := arc P T z (1/(2*K))
  have hs : A ⊆ (Icc P (2*P)).filter Nat.Prime := by
    intro n hn
    exact mem_filter.mpr ⟨mem_Icc.mpr (mem_arc.mp hn).1, (mem_arc.mp hn).2.1⟩
  have ht (n : ℕ) (hn : n ∈ A) : ‖turn T z n - 1‖ ≤ 1/(2*K) := by
    have he : z * conj z = 1 := by simp [abs_sq, hz]
    rw [show turn T z n - 1 = (phase (T * Real.log n) - z) * conj z by
      rw [sub_mul, he]; rfl, norm_mul]
    simpa [hz] using (mem_arc.mp hn).2.2
  calc
    _ = ∑ _ ∈ A, ((K:ℝ)^2/4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ A, kernel K (turn T z n) :=
      sum_le_sum fun n hn => kernel_lower hk (turn_norm hz T n) (ht n hn)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

lemma turn_bound {z : ℂ} (hz : ‖z‖ = 1) (T : ℝ) (j : ℕ) (I : Finset ℕ) :
    ‖∑ n ∈ I, (turn T z n)^j‖ = ‖∑ n ∈ I, phase ((j*T)*Real.log n)‖ := by
  simp_rw [turn, mul_pow, phase_pow, ← mul_assoc]
  rw [← sum_mul, norm_mul, norm_pow]
  simp [hz]

end Scan.Fq
end

noncomputable section
namespace Scan.Fq
open Finset Filter
open scoped ComplexConjugate

lemma mixed_bound {K : ℕ} {x : ℕ → ℂ} {I : Finset ℕ} {E : ℝ}
    (hx : ∀ n, ‖x n‖ = 1) (h : ∀ j : ℕ, 0 < j → j < K → ‖∑ n ∈ I, x n ^ j‖ ≤ E)
    {j k : ℕ} (hj : j < K) (hk : k < j) :
    ‖∑ n ∈ I, (x n ^ j * conj (x n ^ k))‖ ≤ E := by
  have he (n : ℕ) : x n ^ j * conj (x n ^ k) = x n ^ (j-k) := by
    calc
      _ = x n ^ (j-k) * (x n ^ k * conj (x n ^ k)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le]
      _ = _ := by rw [abs_sq, norm_pow, hx]; simp
  simp_rw [he]
  exact h (j-k) (by omega) (by omega)

lemma pair_bound {K : ℕ} {x : ℕ → ℂ} {I : Finset ℕ} {M E : ℝ}
    (hx : ∀ n, ‖x n‖ = 1) (h : ∀ j : ℕ, 0 < j → j < K → ‖∑ n ∈ I, x n ^ j‖ ≤ E)
    (hc : |(I.card:ℝ)-M| ≤ E)
    {j k : ℕ} (hj : j < K) (hk : k < K) :
    ‖(∑ n ∈ I, x n ^ j * conj (x n ^ k)) - (if j=k then (M:ℂ) else 0)‖ ≤ E := by
  split_ifs with he
  · subst k
    simp_rw [abs_sq, norm_pow, hx, one_pow]
    simpa [← Complex.ofReal_sub, ← Complex.ofReal_natCast, Complex.norm_real] using
      (show ‖(((I.card:ℝ)-M:ℝ):ℂ)‖ ≤ E by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc)
  rw [sub_zero]
  rcases ne_iff_lt_or_gt.mp he with h' | h'
  · have hb := mixed_bound hx h hk h'
    have hh : (∑ n ∈ I, x n ^ j * conj (x n ^ k)) =
        conj (∑ n ∈ I, x n ^ k * conj (x n ^ j)) := by
      rw [map_sum]
      exact sum_congr rfl (fun n _ => by rw [map_mul, starRingEnd_self_apply, mul_comm])
    rwa [hh, RCLike.norm_conj]
  · exact mixed_bound hx h hj h'

lemma kernel_sum {K : ℕ} {x : ℕ → ℂ} {I : Finset ℕ} :
    (((∑ n ∈ I, kernel K (x n)):ℝ):ℂ) =
      ∑ j ∈ range K, ∑ k ∈ range K, ∑ n ∈ I, x n ^ j * conj (x n ^ k) := by
  rw [Complex.ofReal_sum]
  simp_rw [kernel, ← abs_sq, map_sum, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma kernel_est {K : ℕ} {x : ℕ → ℂ} {I : Finset ℕ} {M E : ℝ}
    (hx : ∀ n, ‖x n‖ = 1) (h : ∀ j : ℕ, 0 < j → j < K → ‖∑ n ∈ I, x n ^ j‖ ≤ E)
    (hc : |(I.card:ℝ)-M| ≤ E) :
    |(∑ n ∈ I, kernel K (x n)) - K*M| ≤ (K:ℝ)^2*E := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, kernel_sum]
  have hM : (((K:ℝ) * M : ℝ):ℂ) =
      ∑ j ∈ range K, ∑ k ∈ range K, (if j=k then (M:ℂ) else 0) := by
    simp only [sum_ite_eq]
    rw [sum_congr (s₂ := range K) (g := fun _ => (M:ℂ)) rfl
      (fun j hj => ite_eq_left hj), sum_const, card_range, nsmul_eq_mul]
    push_cast
    rfl
  rw [hM, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range K, ∑ _ ∈ range K, E := by
      refine sum_le_sum fun j hj => (norm_sum_le _ _).trans ?_
      exact sum_le_sum fun k hk => pair_bound hx h hc (mem_range.mp hj) (mem_range.mp hk)
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

end Scan.Fq
end

noncomputable section
namespace Scan.Fq
open Finset Filter

lemma timer {P K j : ℕ} {T : ℝ} (hp : 1 < (P:ℝ)) (hK : (K:ℝ) ≤ (P:ℝ)^(1/2:ℝ))
    (hj : 0 < j) (hjk : j < K)
    (ht : (P:ℝ)^(1/10:ℝ) ≤ T) (ht' : T ≤ (P:ℝ)^(13/2:ℝ)) :
    (P:ℝ)^(1/10:ℝ) ≤ j*T ∧ j*T ≤ (P:ℝ)^(7:ℕ) := by
  have hp' : 0 < (P:ℝ) := by linarith
  have ht0 : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  constructor
  · exact ht.trans (le_mul_of_one_le_left ht0.le hj')
  calc
    _ ≤ (P:ℝ)^(1/2:ℝ) * (P:ℝ)^(13/2:ℝ) :=
      mul_le_mul ((Nat.cast_le.mpr hjk.le).trans hK) ht' ht0.le (by positivity)
    _ = _ := by rw [← Real.rpow_add hp']; norm_num

lemma multiple_count {P d : ℕ} (hd : 1 ≤ d) :
    |(((Icc P (2*P)).filter (fun n => d ∣ n)).card:ℝ) - ((P:ℝ)+1)/d| ≤ 1 := by
  have hc := Sv.prog_count (m:=1) 0 (show P ≤ 2*P by omega) le_rfl hd
    (Nat.coprime_one_right d)
  rw [filter_true_of_mem (fun _ _ => Nat.modEq_one), Nat.cast_one, div_one] at hc
  convert hc using 4
  push_cast
  ring

set_option maxHeartbeats 650000 in
lemma gross {P K d : ℕ} {κ δ T : ℝ} {z : ℂ}
    (hp : 1 < (P:ℝ)) (hκ : κ ≤ 1/4) (hδ : 2*κ ≤ δ)
    (hK : (K:ℝ) ≤ (P:ℝ)^(1/2:ℝ)) (hK' : (K:ℝ)^2 ≤ (P:ℝ)^κ)
    (ht : (P:ℝ)^(1/10:ℝ) ≤ T) (ht' : T ≤ (P:ℝ)^(13/2:ℝ))
    (hz : ‖z‖ = 1) (hd : 1 ≤ d)
    (hv : ∀ u : ℝ, (P:ℝ)^(1/10:ℝ) ≤ u → u ≤ (P:ℝ)^(7:ℕ) →
      ‖∑ n ∈ (Icc P (2*P)).filter (fun n => d ∣ n), phase (u * Real.log n)‖ ≤
        (P:ℝ)^(1-δ)) :
    |(∑ n ∈ (Icc P (2*P)).filter (fun n => d ∣ n), kernel K (turn T z n)) -
      K*((P:ℝ)+1)/d| ≤ (P:ℝ)^(1-κ) := by
  have hp' : 0 < (P:ℝ) := by linarith
  let I := (Icc P (2*P)).filter (fun n => d ∣ n)
  have hE : 1 ≤ (P:ℝ)^(1-2*κ) :=
    Real.one_le_rpow hp.le (by linarith)
  have h (j : ℕ) (hj : 0 < j) (hj' : j < K) :
      ‖∑ n ∈ I, (turn T z n)^j‖ ≤ (P:ℝ)^(1-2*κ) := by
    rw [turn_bound hz]
    obtain ⟨ha,hb⟩ := timer hp hK hj hj' ht ht'
    exact (hv _ ha hb).trans (Real.rpow_le_rpow_of_exponent_le hp.le (by linarith))
  rw [mul_div_assoc]
  refine (kernel_est (turn_norm hz T) h ((multiple_count hd).trans hE)).trans ?_
  calc
    _ ≤ (P:ℝ)^κ * (P:ℝ)^(1-2*κ) := mul_le_mul_of_nonneg_right hK' (by positivity)
    _ = _ := by rw [← Real.rpow_add hp', show κ + (1-2*κ) = 1-κ by ring]

set_option maxHeartbeats 500000 in
lemma finish_large {P K : ℕ} {C X : ℝ}
    (hp : 1 < (P:ℝ)) (hC : 1 ≤ C) (hK : 100000000*C < K)
    (h : X * ((K:ℝ)^2/4) ≤
      C*((K:ℝ)*(P+1))/Real.log P + (1/100000000)*P/Real.log P) :
    X ≤ (P:ℝ)/(1000000*Real.log P) := by
  have hp' : 0 < (P:ℝ) := by linarith
  have hc : 0 < C := by linarith
  have hk : 1 ≤ (K:ℝ) := by linarith
  have hk' : 0 < (K:ℝ) := by linarith
  have hl := Real.log_pos hp
  apply le_of_mul_le_mul_right _ (show 0 < (K:ℝ)^2/4 by positivity)
  apply h.trans
  field_simp
  have h1 := mul_le_mul_of_nonneg_left (show (P:ℝ)+1 ≤ 2*P by linarith)
    (show 0 ≤ C*K by positivity)
  have h2 := mul_le_mul_of_nonneg_right hK.le (show 0 ≤ (K:ℝ)*P by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ (K:ℝ)^2 by nlinarith) hp'.le
  linarith

set_option maxHeartbeats 800000 in
theorem high (hv : VBound) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop,
    ∀ (T : ℝ) (z : ℂ), (P:ℝ)^(1/10:ℝ) ≤ T → T ≤ (P:ℝ)^(13/2:ℝ) → ‖z‖ = 1 →
      ((arc P T z c).card : ℝ) ≤ (P:ℝ)/(1000000*Real.log P) := by
  obtain ⟨δ,hδ,hv⟩ := hv
  let κ := min (δ / 2) (1/4)
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₁ : 2*κ ≤ δ := by unfold κ; linarith [min_le_left (δ/2) (1/4)]
  have hκ₂ : κ ≤ 1/4 := min_le_right _ _
  obtain ⟨C,hC,hs⟩ := ix_weight κ hκ
  obtain ⟨K,hK⟩ := exists_nat_gt (100000000*C)
  have hk : 0 < K := by exact_mod_cast (show (0:ℝ) < K by linarith)
  refine ⟨1/(2*K), by positivity, ?_⟩
  have htend (a b : ℝ) (ha : 0 < a) : ∀ᶠ P : ℕ in atTop, b ≤ (P:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop b)
  filter_upwards [hv, hs, htend (1/2) K (by norm_num), htend κ ((K:ℝ)^2) hκ,
    decay (r:=1-κ/2) (c:=1/100000000) (by linarith) (by norm_num), eventually_gt_atTop (1:ℕ)]
    with P hv' hs' h1 h2 he hp
  intro T z ht ht' hz
  have hp' : 1 < (P:ℝ) := by exact_mod_cast hp
  apply finish_large hp' hC hK
  apply (arc_weight hz hk).trans
  refine (hs' (fun n => kernel K (turn T z n)) ((K:ℝ)*(P+1))
    (fun _ => sq_nonneg _) (by positivity) ?_).trans (add_le_add le_rfl he)
  intro d hd hd'
  have hdδ : (d:ℝ) ≤ (P:ℝ)^δ :=
    hd'.trans (Real.rpow_le_rpow_of_exponent_le hp'.le (by linarith))
  exact gross hp' hκ₂ hκ₁ h1 h2 ht ht' hz hd (fun u hu hu' =>
    hv' d hd hdδ u hu hu' P (2*P) le_rfl le_rfl)

end Scan.Fq
end

namespace Scan
open Finset Filter

set_option maxHeartbeats 550000 in
theorem ix_arc (hv : VBound) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop,
    ∀ (T : ℝ) (z : ℂ), 100 ≤ T → T ≤ (P:ℝ)^(13/2:ℝ) → ‖z‖ = 1 →
      (((Icc P (2*P)).filter (fun n : ℕ => n.Prime ∧
        ‖Complex.exp (Complex.I * ((T * Real.log n : ℝ) : ℂ)) - z‖ ≤ c)).card : ℝ) ≤
          (P:ℝ)/(1000000*Real.log P) := by
  obtain ⟨c,hc,h1⟩ := Fq.low
  obtain ⟨d,hd,h2⟩ := Fq.high hv
  refine ⟨min c d, lt_min hc hd, ?_⟩
  filter_upwards [h1, h2] with P hl hh
  intro T z ht ht' hz
  rcases le_total T ((P:ℝ)^(1/10:ℝ)) with h | h
  · exact (Fq.arc_mono P T z (min_le_left c d)).trans (hl T z ht h)
  · exact (Fq.arc_mono P T z (min_le_right c d)).trans (hh T z h ht' hz)

end Scan

noncomputable section
namespace Scan.Primes
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


/-! We take primes well below the square root, to allow a long stencil
inside a range on which the phase is approximated by its tangent.
The selection by averaging the costs over dyadic bands is inspired by
Conjectures.TriangleLogSaving.Ix1. -/

def band (P : ℕ) (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b*P⌋₊) \ (Nat.primesLE ⌊a*P⌋₊)

lemma mem_band {P : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    p ∈ band P a b ↔ p.Prime ∧ a*P < p ∧ (p:ℝ) ≤ b*P := by
  unfold band
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff
    (mul_nonneg ha (Nat.cast_nonneg P)),Nat.le_floor_iff (mul_nonneg hb (Nat.cast_nonneg P))]
  rw [← not_le (a := (p:ℝ)) (b := a*P)]
  tauto

lemma rescaled (a : ℝ) (ha : 0 < a) :
    Tendsto (fun P : ℕ => (Nat.primeCounting ⌊a*P⌋₊:ℝ)*Real.log P/P) atTop (𝓝 a) := by
  have ht : Tendsto (fun P : ℕ => a*(P:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hden : ∀ᶠ t : ℝ in atTop, t/Real.log t ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with t h
    exact div_ne_zero (by linarith) (Real.log_pos h).ne'
  have h₀ := ((Asymptotics.isEquivalent_iff_tendsto_one hden).mp
    Nat.isEquivalent_primeCounting).comp ht
  have h₁ : Tendsto (fun P : ℕ => Real.log a/Real.log P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (h₀.mul_const a).div (h₁.add (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)
  rw [one_mul,zero_add,div_one] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 1,eventually_gt_atTop 1] with P ht' hP
  have hP' : 1 < (P:ℝ) := by exact_mod_cast hP
  have hp := Real.log_pos hP'
  have hp' := Real.log_pos ht'
  change (Nat.primeCounting ⌊a*P⌋₊:ℝ) / (a*P/Real.log (a*P)) * a /
    (Real.log a/Real.log P+1) = _
  rw [div_add_one hp.ne',← Real.log_mul ha.ne' (by positivity)]
  field_simp

lemma plentiful (a b : ℝ) (ha : 0 < a) (hab : 1/1000 < b-a) :
    ∀ᶠ P : ℕ in atTop, (P:ℝ)/(1000*Real.log P) ≤ (band P a b).card := by
  have h₁ := ((rescaled b (by linarith)).sub (rescaled a ha)).eventually_const_lt hab
  filter_upwards [h₁,eventually_gt_atTop 1] with P h hP
  have hc : Nat.primesLE ⌊a*P⌋₊ ⊆ Nat.primesLE ⌊b*P⌋₊ := by
    intro q hq
    rw [Nat.mem_primesLE] at hq ⊢
    exact ⟨hq.1.trans (Nat.floor_mono (by gcongr; linarith)), hq.2⟩
  have ht := card_sdiff_add_card_eq_card hc
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at ht
  have he : ((band P a b).card:ℝ) + Nat.primeCounting ⌊a*P⌋₊ =
      Nat.primeCounting ⌊b*P⌋₊ := by unfold band; exact_mod_cast ht
  have hl : 0 < Real.log P := Real.log_pos (by exact_mod_cast hP)
  change 1/1000 < (Nat.primeCounting ⌊b*P⌋₊:ℝ)*Real.log P/P -
    (Nat.primeCounting ⌊a*P⌋₊:ℝ)*Real.log P/P at h
  rw [← sub_div,← sub_mul,← he,add_sub_cancel_right,lt_div_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

def pool (P : ℕ) := band P 1 2
def box (X : ℕ) := Icc X (5*X/4)
def cost (X p : ℕ) (z : ℕ → ℝ) := ∑ k ∈ (box X).filter (fun k => p ∣ k), z k

lemma pool_mem {p P : ℕ} : p ∈ pool P ↔ p.Prime ∧ P < p ∧ p ≤ 2*P := by
  unfold pool
  rw [mem_band (by norm_num) (by norm_num),one_mul]
  norm_cast

end Scan.Primes
end

noncomputable section
namespace Scan.Primes
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


lemma scale_exists (P₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ (n : ℕ) (U : ℕ → ℕ),
      0 < n ∧ Real.log X ≤ 100*n ∧
      (∀ i < n, P₀ ≤ U i ∧ U i ^5 ≤ X ∧ X ≤ U i ^6) ∧
      ∀ i < n, ∀ j < n, i < j → 2*U i ≤ U j := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 200, eventually_ge_atTop (P₀^6), eventually_gt_atTop 1]
    with X hX hbig hx
  let L := Real.log X
  let c := Real.log 2
  let j₀ := ⌈L/(6*c)⌉₊
  let n := ⌈L/100⌉₊
  have hL : 200 ≤ L := hX
  have hL0 : 0 < L := by linarith
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hc1 : c ≤ 1 := by unfold c; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hn := Nat.le_ceil (L/100)
  have hn' : (n:ℝ) < L/100+1 := Nat.ceil_lt_add_one (by linarith)
  have hj : L ≤ 6*c*j₀ := by
    have := (div_le_iff₀ (by positivity : 0 < 6*c)).mp (Nat.le_ceil (L/(6*c)))
    unfold j₀; linarith
  have hj' : (j₀:ℝ)*c < L/6+c := by
    have hi : (j₀:ℝ) < L/(6*c)+1 := Nat.ceil_lt_add_one (by positivity)
    have hh := mul_lt_mul_of_pos_right hi hc
    rwa [add_mul,one_mul,show L/(6*c)*c=L/6 by field_simp] at hh
  refine ⟨n, fun i => 2^(j₀+i), Nat.ceil_pos.mpr (by linarith),
    show L ≤ 100*n by unfold n; linarith, ?_, ?_⟩
  · intro i hi
    have hi' : (i:ℝ) < n := by exact_mod_cast hi
    have h0 : 0 < (X:ℝ) := by positivity
    have hh : X ≤ (2^(j₀+i))^6 := by
      suffices (X:ℝ) ≤ ((2:ℝ)^(j₀+i))^6 by exact_mod_cast this
      rw [← Real.log_le_log_iff h0 (by positivity),Real.log_pow,Real.log_pow]
      push_cast
      change L ≤ 6*((j₀+i:ℝ)*c)
      linarith only [hj, show 0 ≤ (i:ℝ)*c by positivity]
    refine ⟨?_, ?_,hh⟩
    · by_contra! huv
      exact (Nat.pow_lt_pow_left huv (by decide : 6 ≠ 0)).not_ge (hbig.trans hh)
    · suffices ((2:ℝ)^(j₀+i))^5 ≤ X by exact_mod_cast this
      rw [← Real.log_le_log_iff (by positivity) h0,Real.log_pow,Real.log_pow]
      push_cast
      change 5*((j₀+i:ℝ)*c) ≤ L
      have h₂ := mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg i)
      linarith only [hj',hi',hL,hc1,h₂,hn']
  · intro i _ j _ h
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma overlap {X : ℕ} (hx : 16 ≤ X) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ X ≤ p^6) {k : ℕ} (hk : k ∈ box X) :
    (S.filter (fun p => p ∣ k)).card ≤ 12 := by
  let d := S.filter (fun p => p ∣ k)
  change d.card ≤ 12
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
  have hk0 : 0 < k := by omega
  have hd : d ⊆ k.primeFactors := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hS p h).1,h',hk0.ne'⟩
  have hpk : (∏ p ∈ d, p) ≤ k :=
    Nat.le_of_dvd hk0 ((prod_dvd_prod_of_subset d k.primeFactors (fun p => p) hd).trans
      (Nat.prod_primeFactors_dvd k))
  have hlt : X^d.card < X^12 := by
    calc
      _ ≤ ∏ p ∈ d, p^6 := by
        apply Finset.pow_card_le_prod
        intro p hp
        exact (hS p (mem_filter.mp hp).1).2
      _ = (∏ p ∈ d, p)^6 := prod_pow d 6 _
      _ ≤ k^6 := Nat.pow_le_pow_left hpk _
      _ < (X^2)^6 := Nat.pow_lt_pow_left (by nlinarith [show k ≤ 5*X by omega]) (by decide)
      _ = _ := by rw [← pow_mul]
  exact le_of_not_gt (fun h => hlt.not_ge (Nat.pow_le_pow_right (by omega) h.le))

end Scan.Primes
end

noncomputable section
namespace Scan.Primes
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


lemma sum_cost {X : ℕ} (hx : 16 ≤ X) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ X ≤ p^6) (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k) :
    ∑ p ∈ S, cost X p z ≤ 12 * ∑ k ∈ box X, z k := by
  simp only [cost,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum (fun k hk => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap hx hS hk) (hz k)

lemma choose_scale {X n : ℕ} {U : ℕ → ℕ} (hx : 16 ≤ X) (hn : 0 < n)
    (hU : ∀ i < n, X ≤ U i ^6)
    (hgap : ∀ i < n, ∀ j < n, i < j → 2*U i ≤ U j)
    (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k) {E : ℝ} (he : ∑ k ∈ box X, z k ≤ E) :
    ∃ i < n, (∑ p ∈ pool (U i), cost X p z) * n ≤ 12 * E := by
  have hd : Set.PairwiseDisjoint (↑(range n) : Set ℕ) (fun i => pool (U i)) := by
    intro i hi j hj hne
    rw [mem_coe,mem_range] at hi hj
    rw [Function.onFun, disjoint_left]
    intro p hp hq
    obtain ⟨_,ha,hb⟩ := pool_mem.mp hp
    obtain ⟨_,hc,hd⟩ := pool_mem.mp hq
    rcases lt_or_gt_of_ne hne with h|h
    · exact hc.not_ge (hb.trans (hgap i hi j hj h))
    · exact ha.not_ge (hd.trans (hgap j hj i hi h))
  let S := (range n).biUnion (fun i => pool (U i))
  have hc : ∀ p ∈ S, p.Prime ∧ X ≤ p^6 := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    obtain ⟨h₁,h₂,_⟩ := pool_mem.mp hp
    exact ⟨h₁, (hU i (mem_range.mp hi)).trans (Nat.pow_le_pow_left h₂.le _)⟩
  have hh := (sum_cost hx hc z hz).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  unfold S at hh
  rw [sum_biUnion hd] at hh
  by_contra! hc'
  have hlt : (∑ _ ∈ range n, 12*E) <
      ∑ i ∈ range n, (∑ p ∈ pool (U i), cost X p z)*n := by
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne')
      (fun i hi => hc' i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,← sum_mul] at hlt
  linarith only [hlt,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)]

def light (X : ℕ) (z : ℕ → ℝ) (E : ℝ) (p : ℕ) : Prop :=
  (p:ℝ)*cost X p z ≤ 10000000 * E

lemma enough {X P n : ℕ} {z : ℕ → ℝ} {E : ℝ} (hp : 1 < P)
    (hlog : Real.log P ≤ 100*n) (hz : ∀ k, 0 ≤ z k) (he : 0 < E)
    (hs : (∑ p ∈ pool P, cost X p z) * n ≤ 12 * E)
    (S : Finset ℕ) (hS : S ⊆ pool P)
    (hbig : (P:ℝ)/(1000*Real.log P) ≤ S.card) :
    (P:ℝ)/(10000*Real.log P) ≤ (S.filter (light X z E)).card := by
  let d := S.filter (fun p => ¬light X z E p)
  have hl : 0 < Real.log P := Real.log_pos (by exact_mod_cast hp)
  have hs₁ : (d.card:ℝ)*(10000000*E) ≤ 2*P*∑ p ∈ pool P, cost X p z := by
    have hx : ∀ p, 0 ≤ cost X p z := fun _ => sum_nonneg (fun q _ => hz q)
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (b := ∑ p ∈ d, 2*(P:ℝ)*cost X p z) (sum_le_sum ?_) ?_
    · intro p hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      have hpp : (p:ℝ) ≤ 2*P := by exact_mod_cast (pool_mem.mp (hS ha)).2.2
      exact (lt_of_not_ge hb).le.trans (mul_le_mul_of_nonneg_right hpp (hx p))
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (fun _ h => hS (mem_filter.mp h).1)
          (fun p _ _ => hx p)) (by positivity)
  have hs₂ : (d.card:ℝ) * Real.log P ≤ (P:ℝ)/2000 := by
    apply le_of_mul_le_mul_right _ he
    have h₁ := mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg n)
    have h₂ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg P)
    have h₃ := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (d.card:ℝ)*E)
    linarith only [h₁,h₂,h₃,show 0 ≤ (P:ℝ)*E by positivity]
  have hcnt : ((S.filter (light X z E)).card:ℝ) + d.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (light X z E)
  rw [div_le_iff₀ (by positivity)] at hbig ⊢
  linarith only [hs₂,hbig,congrArg (fun w : ℝ => w * Real.log P) hcnt, Nat.cast_nonneg (α := ℝ) P]

end Scan.Primes
end

noncomputable section
namespace Scan.Primes
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


structure Pair (P X : ℕ) (A B : Finset ℕ) (z : ℕ → ℝ) (E : ℝ) : Prop where
  small : P^5 ≤ X
  large : X ≤ P^6
  cardA : (P:ℝ)/(10000*Real.log P) ≤ A.card
  cardB : (P:ℝ)/(10000*Real.log P) ≤ B.card
  left : ∀ p ∈ A, p.Prime ∧ P ≤ p ∧ p ≤ 2*P ∧ light X z E p
  right : ∀ q ∈ B, q.Prime ∧ P ≤ q ∧ q ≤ 2*P ∧ light X z E q
  span : ∀ p ∈ A, ∀ q ∈ B, p < q ∧
    1/200 ≤ Real.log ((q:ℝ)/p) ∧ Real.log ((q:ℝ)/p) ≤ 1/50

lemma refine_pool {P : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    band P a b ⊆ pool P := by
  intro p hp
  unfold pool
  rw [mem_band (by norm_num) (by norm_num)]
  obtain ⟨h,h₁,h₂⟩ := (mem_band (by linarith : 0 ≤ a) (by linarith : 0 ≤ b) _).mp hp
  exact ⟨h, lt_of_le_of_lt (by gcongr) h₁,h₂.trans (by gcongr)⟩

lemma spacing {p q P : ℕ} (hP : 1 < P) (hp : p ∈ band P 1 (1003/1000))
    (hq : q ∈ band P (1012/1000) (1016/1000)) :
    p < q ∧ 1/200 ≤ Real.log ((q:ℝ)/p) ∧ Real.log ((q:ℝ)/p) ≤ 1/50 := by
  rw [mem_band (by norm_num) (by norm_num)] at hp
  rw [mem_band (by norm_num) (by norm_num)] at hq
  obtain ⟨_,hp₁,hp₂⟩ := hp
  obtain ⟨_,hq₁,hq₂⟩ := hq
  have hP' : 0 < (P:ℝ) := by positivity
  have hp0 : 0 < (p:ℝ) := by linarith
  have hq0 : 0 < (q:ℝ) := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  rw [Real.log_div hp0.ne' hq0.ne'] at hl
  have hu := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have ht : (p:ℝ)/q ≤ 199/200 := (div_le_iff₀ hq0).mpr (by linarith)
  have ht' : (q:ℝ)/p ≤ 51/50 := (div_le_iff₀ hp0).mpr (by linarith)
  refine ⟨by exact_mod_cast (show (p:ℝ)<q by linarith), ?_,by linarith⟩
  rw [Real.log_div hq0.ne' hp0.ne']
  linarith

theorem pick (M : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (z : ℕ → ℝ) (E : ℝ),
      0 < E → (∀ n, 0 ≤ z n) → (∑ k ∈ box X, z k) ≤ E →
      ∃ (P : ℕ) (A B : Finset ℕ), M ≤ P ∧ Pair P X A B z E := by
  have hmain := ((plentiful 1 (1003/1000) (by norm_num) (by norm_num)).and
    (plentiful (1012/1000) (1016/1000) (by norm_num) (by norm_num))).and
    ((eventually_gt_atTop 1).and (eventually_ge_atTop M))
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.1 hmain
  filter_upwards [scale_exists P₀, eventually_ge_atTop 16] with X he hx
  obtain ⟨n,U,hn,hlog,hb,hg⟩ := he
  intro z E hE hz hmass
  obtain ⟨i,hi,ht⟩ := choose_scale hx hn (fun i h => (hb i h).2.2) hg z hz hmass
  let P := U i
  obtain ⟨h₀,h₁,h₂⟩ := hb i hi
  obtain ⟨⟨hA,hB⟩,hP,hM⟩ := hP₀ P h₀
  have hp5 : P ≤ X := le_trans (Nat.le_self_pow (by decide : 5 ≠ 0) P) h₁
  have hs : Real.log P ≤ 100*n :=
    (Real.log_le_log (by positivity) (by exact_mod_cast hp5)).trans hlog
  have hu : band P 1 (1003/1000) ⊆ pool P :=
    refine_pool (by norm_num) (by norm_num) (by norm_num)
  have hv : band P (1012/1000) (1016/1000) ⊆ pool P :=
    refine_pool (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P,_,_,hM,h₁,h₂,enough hP hs hz hE ht _ hu hA,enough hP hs hz hE ht _ hv hB,?_,?_,?_⟩
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    obtain ⟨ha,h₃,h₄⟩ := pool_mem.mp (hu ha)
    exact ⟨ha,h₃.le,h₄,hb⟩
  · intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    obtain ⟨ha,h₃,h₄⟩ := pool_mem.mp (hv ha)
    exact ⟨ha,h₃.le,h₄,hb⟩
  · intro p hp q hq
    exact spacing hP (mem_filter.mp hp).1 (mem_filter.mp hq).1

end Scan.Primes
end
