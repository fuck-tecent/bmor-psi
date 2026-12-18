import Mathlib.LinearAlgebra.Matrix.PosDef
import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P002
import Conjectures.QuantumProblems.SicAllDimensions.P007

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
namespace SIC
open Finset
private lemma sum_range_id_cast (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
private lemma sum_range_sq (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
private lemma sum_range_quadratic (k : ℕ) (A B C : ℚ) :
    ∑ i ∈ Finset.range k, (A * (i : ℚ) ^ 2 + B * (i : ℚ) + C) =
      A * ((k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) / 6) + B * ((k : ℚ) * ((k : ℚ) - 1) / 2) +
        C * (k : ℚ) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_sq, sum_range_id_cast, Finset.sum_const, Finset.card_range]
  ring
private lemma sum_Ico_quadratic (a b : ℕ) (hab : a ≤ b) (A B C : ℚ) :
    ∑ r ∈ Finset.Ico a b, (A * (r : ℚ) ^ 2 + B * (r : ℚ) + C) =
      A * (∑ i ∈ Finset.range b, (i : ℚ) ^ 2 - ∑ i ∈ Finset.range a, (i : ℚ) ^ 2) +
        B * (∑ i ∈ Finset.range b, (i : ℚ) - ∑ i ∈ Finset.range a, (i : ℚ)) +
        C * ((b : ℚ) - (a : ℚ)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_Ico_eq_sub (fun i => (i : ℚ) ^ 2) hab, Finset.sum_Ico_eq_sub (fun i => (i : ℚ)) hab,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
  ring
section Shift
variable (k : ℕ) (g : ℤ → ℚ)
private lemma sum_range_succ_shift_of_periodic (hg : ∀ n : ℤ, g (n + k) = g n) :
    ∑ i ∈ range k, g ((i : ℤ) + 1) = ∑ i ∈ range k, g (i : ℤ) := by
  have h1 : ∑ i ∈ range (k + 1), g (i : ℤ) = ∑ i ∈ range k, g ((i : ℤ) + 1) + g 0 := by
    rw [Finset.sum_range_succ' (fun i => g (i : ℤ)) k]
    push_cast
    ring_nf
  have h2 : ∑ i ∈ range (k + 1), g (i : ℤ) = ∑ i ∈ range k, g (i : ℤ) + g (k : ℤ) := by
    rw [Finset.sum_range_succ]
  rw [show g (k : ℤ) = g 0 by simpa using hg 0, h1] at h2
  exact add_right_cancel h2
private lemma sum_range_shift_of_periodic (hg : ∀ n : ℤ, g (n + k) = g n) (m : ℤ) :
    ∑ i ∈ range k, g ((i : ℤ) + m) = ∑ i ∈ range k, g (i : ℤ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ j ih =>
      have key := sum_range_succ_shift_of_periodic k (fun n => g (n + j))
        (fun n => by simpa [add_right_comm] using hg (n + j))
      calc ∑ i ∈ range k, g ((i : ℤ) + (j + 1))
          = ∑ i ∈ range k, g ((i : ℤ) + 1 + j) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring_nf
        _ = ∑ i ∈ range k, g ((i : ℤ) + j) := key
        _ = ∑ i ∈ range k, g (i : ℤ) := ih
  | pred j ih =>
      have key := sum_range_succ_shift_of_periodic k (fun n => g (n + (-j - 1)))
        (fun n => by simpa [add_right_comm] using hg (n + (-j - 1)))
      calc ∑ i ∈ range k, g ((i : ℤ) + (-j - 1))
          = ∑ i ∈ range k, g ((i : ℤ) + 1 + (-j - 1)) := key.symm
        _ = ∑ i ∈ range k, g ((i : ℤ) + -j) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring_nf
        _ = ∑ i ∈ range k, g (i : ℤ) := ih
end Shift
private lemma dedekindSawtooth_natCast_div_natCast {k i : ℕ} (hi0 : 0 < i) (hik : i < k) :
    dedekindSawtooth ((i : ℚ) / (k : ℚ)) = (i : ℚ) / (k : ℚ) - 1 / 2 := by
  simpa using dedekindSawtooth_natCast_div_of_bounds (a := i) (b := k) (j := 0)
    (hi0.trans hik) (by omega) (by omega) (by omega)
private lemma dedekindSawtooth_sum_range_div_self (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range k, dedekindSawtooth ((i : ℚ) / (k : ℚ)) = 0 := by
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk]
  have h0 : dedekindSawtooth (((0 : ℕ) : ℚ) / (k : ℚ)) = 0 := by simp [dedekindSawtooth]
  have hstep : ∑ i ∈ Finset.Ico 1 k, dedekindSawtooth ((i : ℚ) / (k : ℚ)) =
      ∑ i ∈ Finset.Ico 1 k, ((0 : ℚ) * (i : ℚ) ^ 2 + (1 / (k : ℚ)) * (i : ℚ) + (-(1 / 2))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    rw [dedekindSawtooth_natCast_div_natCast hi1 hi2]
    ring
  rw [h0, zero_add, hstep, sum_Ico_quadratic 1 k hk]
  simp only [sum_range_sq, sum_range_id_cast]
  push_cast
  field_simp
  ring
private lemma dedekindSawtooth_sum_div_of_pos_of_lt_one (k : ℕ) (hk : 0 < k) {x : ℚ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∑ i ∈ range k, dedekindSawtooth (((i : ℚ) + x) / (k : ℚ)) = dedekindSawtooth x := by
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hstep : ∑ i ∈ range k, dedekindSawtooth (((i : ℚ) + x) / (k : ℚ)) =
      ∑ i ∈ range k, ((0 : ℚ) * (i : ℚ) ^ 2 + (1 / (k : ℚ)) * (i : ℚ) + (x / (k : ℚ) - 1 / 2)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 : (0 : ℚ) ≤ (i : ℚ) := by positivity
    have hib1 : (i : ℚ) + 1 ≤ (k : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hz0 : 0 < ((i : ℚ) + x) / (k : ℚ) := div_pos (by linarith) hkQ
    have hf : Int.fract (((i : ℚ) + x) / (k : ℚ)) = ((i : ℚ) + x) / (k : ℚ) :=
      Int.fract_eq_self.mpr ⟨hz0.le, (div_lt_one hkQ).mpr (by linarith)⟩
    rw [dedekindSawtooth_of_fract_ne_zero (by rw [hf]; exact hz0.ne'), hf]
    ring
  have hxf : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩
  rw [hstep, sum_range_quadratic,
    dedekindSawtooth_of_fract_ne_zero (by rw [hxf]; exact hx0.ne'), hxf]
  field_simp
  ring
lemma dedekindSawtooth_sum_div (k : ℕ) (hk : 0 < k) (x : ℚ) :
    ∑ i ∈ range k, dedekindSawtooth (((i : ℚ) + x) / (k : ℚ)) = dedekindSawtooth x := by
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  set y : ℚ := Int.fract x with hy
  set m : ℤ := ⌊x⌋ with hm
  have hsaw : dedekindSawtooth y = dedekindSawtooth x := by
    have h := dedekindSawtooth_add_intCast x (-m)
    rw [show x + ((-m : ℤ) : ℚ) = y by rw [hy, Int.fract]; push_cast; ring] at h
    exact h
  set g : ℤ → ℚ := fun n => dedekindSawtooth (((n : ℚ) + y) / (k : ℚ)) with hg
  have hgper : ∀ n : ℤ, g (n + k) = g n := by
    intro n
    change dedekindSawtooth ((((n + k : ℤ) : ℚ) + y) / (k : ℚ)) = _
    rw [show (((n + k : ℤ) : ℚ) + y) / (k : ℚ) = ((n : ℚ) + y) / (k : ℚ) + ((1 : ℤ) : ℚ) by
      push_cast; field_simp; ring]
    exact dedekindSawtooth_add_intCast _ 1
  have hlhs : ∑ i ∈ range k, dedekindSawtooth (((i : ℚ) + x) / (k : ℚ)) =
      ∑ i ∈ range k, g ((i : ℤ) + m) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = dedekindSawtooth (((((i : ℤ) + m : ℤ)) + y : ℚ) / (k : ℚ))
    congr 2
    rw [hy, Int.fract]
    push_cast
    ring
  rw [hlhs, sum_range_shift_of_periodic k g hgper m, ← hsaw]
  rcases eq_or_lt_of_le (Int.fract_nonneg x) with h | h
  · have hy0 : y = 0 := by rw [hy]; exact h.symm
    rw [hy0]
    have hz : ∑ i ∈ range k, g (i : ℤ) =
        ∑ i ∈ range k, dedekindSawtooth ((i : ℚ) / (k : ℚ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change dedekindSawtooth ((((i : ℕ) : ℚ) + y) / (k : ℚ)) = _
      rw [hy0, add_zero]
    rw [hz, dedekindSawtooth_sum_range_div_self k hk,
      dedekindSawtooth_of_den_eq_one (by norm_num)]
  · have hz : ∑ i ∈ range k, g (i : ℤ) =
        ∑ i ∈ range k, dedekindSawtooth (((i : ℚ) + y) / (k : ℚ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change dedekindSawtooth ((((i : ℕ) : ℚ) + y) / (k : ℚ)) = _
      norm_num
    rw [hz]
    exact dedekindSawtooth_sum_div_of_pos_of_lt_one k hk h (Int.fract_lt_one x)
private lemma dedekindSum_one_eq_sum_range (n : ℕ) (hn0 : 0 < n) :
    dedekindSum 1 (n : ℤ) = ∑ r ∈ range n, dedekindSawtooth ((r : ℚ) / (n : ℚ)) ^ 2 := by
  rw [dedekindSum_eq_sum_range 1 n hn0]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (r : ℚ) * ((1 : ℤ) : ℚ) / (n : ℚ) = (r : ℚ) / (n : ℚ) by push_cast; ring]
  ring
lemma dedekindSum_one_left (n : ℕ) (hn0 : 0 < n) :
    dedekindSum 1 (n : ℤ) = -1 / 4 + 1 / (6 * (n : ℚ)) + (n : ℚ) / 12 := by
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn0
  rw [dedekindSum_eq_sum_Ico]
  have hstep : ∑ r ∈ Finset.Ico 1 n,
      dedekindSawtooth ((r : ℚ) / (n : ℚ)) * dedekindSawtooth ((r : ℚ) * ((1 : ℤ) : ℚ) / (n : ℚ)) =
      ∑ r ∈ Finset.Ico 1 n,
        ((1 / (n : ℚ) ^ 2) * (r : ℚ) ^ 2 + (-(1 / (n : ℚ))) * (r : ℚ) + 1 / 4) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
    rw [show (r : ℚ) * ((1 : ℤ) : ℚ) / (n : ℚ) = (r : ℚ) / (n : ℚ) by push_cast; ring,
      dedekindSawtooth_natCast_div_natCast hr1 hr2]
    field_simp
    ring
  rw [hstep, sum_Ico_quadratic 1 n hn0]
  simp only [sum_range_sq, sum_range_id_cast]
  push_cast
  field_simp
  ring
private lemma crt_sum {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (hcop : Nat.Coprime h k)
    (F : ℚ → ℚ) (hF : ∀ (x : ℚ) (n : ℤ), F (x + (n : ℚ)) = F x) :
    ∑ ρ ∈ range (h * k), F ((ρ : ℚ) / ((h : ℚ) * (k : ℚ))) =
      ∑ μ ∈ range k, ∑ v ∈ range h, F ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) := by
  classical
  have hhk : 0 < h * k := Nat.mul_pos hh hk
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  set φ : ℕ × ℕ → ℕ := fun p => (h * p.1 + k * p.2) % (h * k) with hφ
  have hinj : Set.InjOn φ ↑(range k ×ˢ range h) := by
    rintro ⟨μ₁, v₁⟩ hp₁ ⟨μ₂, v₂⟩ hp₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp₁ hp₂
    obtain ⟨hμ₁, hv₁⟩ := hp₁
    obtain ⟨hμ₂, hv₂⟩ := hp₂
    have hmod : Nat.ModEq (h * k) (h * μ₁ + k * v₁) (h * μ₂ + k * v₂) := heq
    have hdvd : ((h * k : ℕ) : ℤ) ∣ ((h * μ₂ + k * v₂ : ℕ) : ℤ) - ((h * μ₁ + k * v₁ : ℕ) : ℤ) :=
      Nat.modEq_iff_dvd.mp hmod
    push_cast at hdvd
    have hcopZ : IsCoprime (k : ℤ) (h : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    have hd2 : (k : ℤ) ∣ (h : ℤ) * ((μ₂ : ℤ) - (μ₁ : ℤ)) + (k : ℤ) * ((v₂ : ℤ) - (v₁ : ℤ)) := by
      have hd := (Dvd.intro_left (h : ℤ) rfl : (k : ℤ) ∣ (h : ℤ) * (k : ℤ)).trans hdvd
      rwa [show (h : ℤ) * (μ₂ : ℤ) + (k : ℤ) * (v₂ : ℤ) -
        ((h : ℤ) * (μ₁ : ℤ) + (k : ℤ) * (v₁ : ℤ)) =
        (h : ℤ) * ((μ₂ : ℤ) - (μ₁ : ℤ)) + (k : ℤ) * ((v₂ : ℤ) - (v₁ : ℤ)) by ring] at hd
    have hkA : (k : ℤ) ∣ (h : ℤ) * ((μ₂ : ℤ) - (μ₁ : ℤ)) := by
      simpa using dvd_sub hd2 (Dvd.intro ((v₂ : ℤ) - (v₁ : ℤ)) rfl)
    have hμ₁Z : (μ₁ : ℤ) < (k : ℤ) := by exact_mod_cast hμ₁
    have hμ₂Z : (μ₂ : ℤ) < (k : ℤ) := by exact_mod_cast hμ₂
    have hA : (μ₂ : ℤ) - (μ₁ : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd (hcopZ.dvd_of_dvd_mul_left hkA) (by rw [abs_lt]; omega)
    have hμeq : μ₁ = μ₂ := by omega
    subst hμeq
    have hkB : ((k : ℤ) * (h : ℤ)) ∣ (k : ℤ) * ((v₂ : ℤ) - (v₁ : ℤ)) := by
      rw [show (h : ℤ) * (μ₁ : ℤ) + (k : ℤ) * (v₂ : ℤ) -
        ((h : ℤ) * (μ₁ : ℤ) + (k : ℤ) * (v₁ : ℤ)) = (k : ℤ) * ((v₂ : ℤ) - (v₁ : ℤ)) by ring,
        mul_comm (h : ℤ) (k : ℤ)] at hdvd
      exact hdvd
    have hv₁Z : (v₁ : ℤ) < (h : ℤ) := by exact_mod_cast hv₁
    have hv₂Z : (v₂ : ℤ) < (h : ℤ) := by exact_mod_cast hv₂
    have hB : (v₂ : ℤ) - (v₁ : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd
        ((mul_dvd_mul_iff_left (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne')).mp hkB)
        (by rw [abs_lt]; omega)
    have hveq : v₁ = v₂ := by omega
    subst hveq
    rfl
  have hsub : Finset.image φ (range k ×ˢ range h) ⊆ range (h * k) := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hhk)
  have hcard : (range (h * k)).card ≤ (Finset.image φ (range k ×ˢ range h)).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
      Finset.card_range, Finset.card_range]
    exact le_of_eq (Nat.mul_comm h k)
  rw [← Finset.eq_of_subset_of_card_le hsub hcard, Finset.sum_image hinj, Finset.sum_product]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun v _ => ?_
  set q : ℕ := (h * μ + k * v) / (h * k) with hq
  have hmd : φ (μ, v) + (h * k) * q = h * μ + k * v := Nat.mod_add_div _ _
  have hcastQ : ((φ (μ, v) : ℕ) : ℚ) =
      (h : ℚ) * (μ : ℚ) + (k : ℚ) * (v : ℚ) - (h : ℚ) * (k : ℚ) * (q : ℚ) := by
    have hc := congrArg (fun n : ℕ => (n : ℚ)) hmd
    simp only [Nat.cast_add, Nat.cast_mul] at hc
    linarith
  rw [hcastQ, show ((h : ℚ) * (μ : ℚ) + (k : ℚ) * (v : ℚ) - (h : ℚ) * (k : ℚ) * (q : ℚ)) /
      ((h : ℚ) * (k : ℚ)) = ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) + ((-(q : ℤ) : ℤ) : ℚ) by
    push_cast
    field_simp
    ring, hF]
section Sums
variable {h k : ℕ}
private lemma lattice_fract_ne_zero {μ v : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hcop : Nat.Coprime h k) (hμ : μ < k) (hv : v < h) (hne : ¬(μ = 0 ∧ v = 0)) :
    Int.fract ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) ≠ 0 := by
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  intro hfr
  obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.mp hfr
  have hZ : (h : ℤ) * (μ : ℤ) + (k : ℤ) * (v : ℤ) = n * ((h : ℤ) * (k : ℤ)) := by
    have hQ : (h : ℚ) * (μ : ℚ) + (k : ℚ) * (v : ℚ) = (n : ℚ) * ((h : ℚ) * (k : ℚ)) := by
      field_simp at hn
      linarith [hn]
    exact_mod_cast hQ
  have hhZ : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hμZ : (μ : ℤ) < (k : ℤ) := by exact_mod_cast hμ
  have hvZ : (v : ℤ) < (h : ℤ) := by exact_mod_cast hv
  have hμ0 : (0 : ℤ) ≤ (μ : ℤ) := Int.natCast_nonneg μ
  have hv0 : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
  have hpos : 0 < (h : ℤ) * (μ : ℤ) + (k : ℤ) * (v : ℤ) := by
    rcases Nat.eq_zero_or_pos μ with rfl | hμp
    · have hvp : (0 : ℤ) < (v : ℤ) := by exact_mod_cast (by omega : 0 < v)
      positivity
    · have : (0 : ℤ) < (μ : ℤ) := by exact_mod_cast hμp
      nlinarith
  have hlt : (h : ℤ) * (μ : ℤ) + (k : ℤ) * (v : ℤ) < 2 * ((h : ℤ) * (k : ℤ)) := by nlinarith
  have hn1 : n = 1 := by nlinarith
  rw [hn1, one_mul] at hZ
  have hdvd : (k : ℤ) ∣ (h : ℤ) * (μ : ℤ) := ⟨(h : ℤ) - (v : ℤ), by linarith [hZ]⟩
  have hcopZ : IsCoprime (k : ℤ) (h : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hμ0' : (μ : ℤ) = 0 :=
    Int.eq_zero_of_abs_lt_dvd (hcopZ.dvd_of_dvd_mul_left hdvd) (by rw [abs_lt]; omega)
  have hvh : (v : ℤ) = (h : ℤ) :=
    mul_left_cancel₀ hkZ.ne' (by rw [hμ0'] at hZ; linarith : (k : ℤ) * (v : ℤ) = (k : ℤ) * (h : ℤ))
  omega
private lemma lattice_sub_sawtooth_sq {μ v : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hcop : Nat.Coprime h k) (hμ : μ < k) (hv : v < h) (hne : ¬(μ = 0 ∧ v = 0)) :
    ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1 -
      dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ))) ^ 2 = 1 / 4 := by
  have hhQ : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hμQ : (μ : ℚ) < (k : ℚ) := by exact_mod_cast hμ
  have hvQ : (v : ℚ) < (h : ℚ) := by exact_mod_cast hv
  set z : ℚ := (μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) with hzdef
  have hz0 : 0 ≤ z := by rw [hzdef]; positivity
  have hz2 : z < 2 := by
    have h1 : (μ : ℚ) / (k : ℚ) < 1 := (div_lt_one hkQ).mpr hμQ
    have h2 : (v : ℚ) / (h : ℚ) < 1 := (div_lt_one hhQ).mpr hvQ
    rw [hzdef]; linarith
  rw [dedekindSawtooth_of_fract_ne_zero (lattice_fract_ne_zero hh hk hcop hμ hv hne), Int.fract]
  have hfl0 : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz0
  have hfl2 : ⌊z⌋ < 2 := Int.floor_lt.mpr (by exact_mod_cast hz2)
  have hfl : ⌊z⌋ = 0 ∨ ⌊z⌋ = 1 := by omega
  rcases hfl with h1 | h1 <;> rw [h1, hzdef] <;> push_cast <;> ring
private lemma reciprocity_sumT (hh : 0 < h) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    ∑ μ ∈ range k, ∑ v ∈ range h,
        ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1 -
          dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ))) ^ 2 =
      (h : ℚ) * (k : ℚ) / 4 + 3 / 4 := by
  have hpt : ∀ μ ∈ range k,
      ∑ v ∈ range h, ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1 -
          dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ))) ^ 2 =
        (h : ℚ) / 4 + (if μ = 0 then 3 / 4 else 0) := by
    intro μ hμ
    have hμk : μ < k := Finset.mem_range.mp hμ
    rcases eq_or_ne μ 0 with rfl | hμ0
    · rw [ite_eq_left rfl, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hh]
      have h00 : (((0 : ℕ) : ℚ) / (k : ℚ) + ((0 : ℕ) : ℚ) / (h : ℚ) - 1 -
          dedekindSawtooth (((0 : ℕ) : ℚ) / (k : ℚ) + ((0 : ℕ) : ℚ) / (h : ℚ))) ^ 2 = 1 := by
        norm_num [dedekindSawtooth]
      have hrest : ∑ v ∈ Finset.Ico 1 h, (((0 : ℕ) : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1 -
          dedekindSawtooth (((0 : ℕ) : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ))) ^ 2 =
          ((h : ℚ) - 1) / 4 := by
        rw [Finset.sum_congr rfl (fun v hv => lattice_sub_sawtooth_sq hh hk hcop hμk
            (Finset.mem_Ico.mp hv).2 (by have h1v := (Finset.mem_Ico.mp hv).1; omega)),
          Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hh]
        push_cast
        ring
      rw [h00, hrest]
      ring
    · rw [ite_eq_right hμ0,
        Finset.sum_congr rfl (fun v hv => lattice_sub_sawtooth_sq hh hk hcop hμk
          (Finset.mem_range.mp hv) (by simp [hμ0])),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_ite_eq' (range k) 0 (fun _ => (3 : ℚ) / 4),
    ite_eq_left (Finset.mem_range.mpr hk)]
  ring
private lemma reciprocity_sumS1 (hh : 0 < h) (hk : 0 < k) :
    ∑ μ ∈ range k, ∑ v ∈ range h, ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1) ^ 2 =
      (h : ℚ) * (k : ℚ) / 6 + (h : ℚ) / (6 * (k : ℚ)) + (k : ℚ) / (6 * (h : ℚ)) + 1 / 2 := by
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have inner : ∀ μ ∈ range k,
      ∑ v ∈ range h, ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1) ^ 2 =
        ((h : ℚ) / (k : ℚ) ^ 2) * (μ : ℚ) ^ 2 + (-(((h : ℚ) + 1) / (k : ℚ))) * (μ : ℚ) +
          (((h : ℚ) - 1) * (2 * (h : ℚ) - 1) / (6 * (h : ℚ)) + 1) := by
    intro μ _
    rw [show (∑ v ∈ range h, ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1) ^ 2) =
        ∑ v ∈ range h, ((1 / (h : ℚ) ^ 2) * (v : ℚ) ^ 2 +
          (2 * ((μ : ℚ) / (k : ℚ) - 1) / (h : ℚ)) * (v : ℚ) + ((μ : ℚ) / (k : ℚ) - 1) ^ 2)
      from Finset.sum_congr rfl fun v _ => by ring, sum_range_quadratic]
    field_simp
    ring
  rw [Finset.sum_congr rfl inner, sum_range_quadratic]
  field_simp
  ring
private lemma reciprocity_sumS3 (hh : 0 < h) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    ∑ μ ∈ range k, ∑ v ∈ range h,
        dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) ^ 2 =
      -1 / 4 + 1 / (6 * ((h : ℚ) * (k : ℚ))) + (h : ℚ) * (k : ℚ) / 12 := by
  have hhk : 0 < h * k := Nat.mul_pos hh hk
  have hcrt := crt_sum hh hk hcop (fun z => dedekindSawtooth z ^ 2)
    (fun x n => by rw [dedekindSawtooth_add_intCast])
  rw [← hcrt, show ((h : ℚ) * (k : ℚ)) = ((h * k : ℕ) : ℚ) by push_cast; ring,
    ← dedekindSum_one_eq_sum_range (h * k) hhk, dedekindSum_one_left (h * k) hhk]
end Sums
section Reciprocity
variable {h k : ℕ}
private lemma reciprocity_sumS (hh : 0 < h) (hk : 0 < k) :
    dedekindSum (h : ℤ) (k : ℤ) + dedekindSum (k : ℤ) (h : ℤ) =
      ∑ μ ∈ range k, ∑ v ∈ range h,
        dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
          ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1) := by
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hfirst : dedekindSum (h : ℤ) (k : ℤ) =
      ∑ μ ∈ range k, ∑ v ∈ range h,
        dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
          dedekindSawtooth ((μ : ℚ) / (k : ℚ)) := by
    rw [dedekindSum_eq_sum_range (h : ℤ) k hk]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [show (μ : ℚ) * (((h : ℕ) : ℤ) : ℚ) / (k : ℚ) = (μ : ℚ) * (h : ℚ) / (k : ℚ) by
        push_cast; ring,
      ← dedekindSawtooth_sum_div h hh ((μ : ℚ) * (h : ℚ) / (k : ℚ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show ((v : ℚ) + (μ : ℚ) * (h : ℚ) / (k : ℚ)) / (h : ℚ) =
      (μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) by field_simp; ring]
    ring
  have hsecond : dedekindSum (k : ℤ) (h : ℤ) =
      ∑ μ ∈ range k, ∑ v ∈ range h,
        dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
          dedekindSawtooth ((v : ℚ) / (h : ℚ)) := by
    rw [dedekindSum_eq_sum_range (k : ℤ) h hh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show (v : ℚ) * (((k : ℕ) : ℤ) : ℚ) / (h : ℚ) = (v : ℚ) * (k : ℚ) / (h : ℚ) by
        push_cast; ring,
      ← dedekindSawtooth_sum_div k hk ((v : ℚ) * (k : ℚ) / (h : ℚ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [show ((μ : ℚ) + (v : ℚ) * (k : ℚ) / (h : ℚ)) / (k : ℚ) =
      (μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) by field_simp]
    ring
  have hE1 : ∀ μ ∈ range k,
      ∑ v ∈ range h, dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
          dedekindSawtooth ((μ : ℚ) / (k : ℚ)) =
        ∑ v ∈ range h, dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
          ((μ : ℚ) / (k : ℚ) - 1 / 2) := by
    intro μ hμ
    rcases eq_or_ne μ 0 with rfl | hμ0
    · rw [show dedekindSawtooth (((0 : ℕ) : ℚ) / (k : ℚ)) = 0 by simp [dedekindSawtooth],
        ← Finset.sum_mul, ← Finset.sum_mul,
        show ∑ v ∈ range h, dedekindSawtooth (((0 : ℕ) : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) =
          ∑ v ∈ range h, dedekindSawtooth ((v : ℚ) / (h : ℚ)) from
            Finset.sum_congr rfl fun v _ => by norm_num,
        dedekindSawtooth_sum_range_div_self h hh]
      ring
    · rw [dedekindSawtooth_natCast_div_natCast (Nat.pos_of_ne_zero hμ0) (Finset.mem_range.mp hμ)]
  have hE2 : ∑ μ ∈ range k, ∑ v ∈ range h,
        dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
          dedekindSawtooth ((v : ℚ) / (h : ℚ)) =
      ∑ μ ∈ range k, ∑ v ∈ range h,
        dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) * ((v : ℚ) / (h : ℚ) - 1 / 2) := by
    have hinner : ∀ μ ∈ range k,
        ∑ v ∈ range h, dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
            dedekindSawtooth ((v : ℚ) / (h : ℚ)) =
          (∑ v ∈ range h, dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
            ((v : ℚ) / (h : ℚ) - 1 / 2)) + dedekindSawtooth ((μ : ℚ) / (k : ℚ)) * (1 / 2) := by
      intro μ _
      have hIco : ∑ v ∈ Finset.Ico 1 h,
            dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
              dedekindSawtooth ((v : ℚ) / (h : ℚ)) =
          ∑ v ∈ Finset.Ico 1 h, dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
            ((v : ℚ) / (h : ℚ) - 1 / 2) :=
        Finset.sum_congr rfl fun v hv => by
          rw [dedekindSawtooth_natCast_div_natCast (Finset.mem_Ico.mp hv).1
            (Finset.mem_Ico.mp hv).2]
      simp only [Finset.range_eq_Ico]
      rw [Finset.sum_eq_sum_Ico_succ_bot hh, Finset.sum_eq_sum_Ico_succ_bot hh, hIco,
        show dedekindSawtooth (((0 : ℕ) : ℚ) / (h : ℚ)) = 0 by simp [dedekindSawtooth],
        show dedekindSawtooth ((μ : ℚ) / (k : ℚ) + ((0 : ℕ) : ℚ) / (h : ℚ)) =
          dedekindSawtooth ((μ : ℚ) / (k : ℚ)) by norm_num]
      push_cast
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul,
      dedekindSawtooth_sum_range_div_self k hk, zero_mul, add_zero]
  rw [hfirst, hsecond, Finset.sum_congr rfl hE1, hE2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring
private lemma dedekindSum_reciprocity_nat (hh : 0 < h) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    dedekindSum (h : ℤ) (k : ℤ) + dedekindSum (k : ℤ) (h : ℤ) =
      -1 / 4 + ((h : ℚ) / (k : ℚ) + (k : ℚ) / (h : ℚ) + 1 / ((h : ℚ) * (k : ℚ))) / 12 := by
  have hexp : ∑ μ ∈ range k, ∑ v ∈ range h,
        ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1 -
          dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ))) ^ 2 =
      (∑ μ ∈ range k, ∑ v ∈ range h, ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1) ^ 2) -
        2 * (∑ μ ∈ range k, ∑ v ∈ range h,
          dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) *
            ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ) - 1)) +
        ∑ μ ∈ range k, ∑ v ∈ range h,
          dedekindSawtooth ((μ : ℚ) / (k : ℚ) + (v : ℚ) / (h : ℚ)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [reciprocity_sumS hh hk]
  linear_combination (hexp + reciprocity_sumS1 hh hk + reciprocity_sumS3 hh hk hcop -
    reciprocity_sumT hh hk hcop) / 2
end Reciprocity
theorem dedekindSum_reciprocity {h k : ℤ} (hh : 0 < h) (hk : 0 < k) (hcop : IsCoprime h k) :
    dedekindSum h k + dedekindSum k h =
      -1 / 4 + ((h : ℚ) / (k : ℚ) + (k : ℚ) / (h : ℚ) + 1 / ((h : ℚ) * (k : ℚ))) / 12 := by
  obtain ⟨H, rfl⟩ := Int.eq_ofNat_of_zero_le hh.le
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  rw [dedekindSum_reciprocity_nat (by exact_mod_cast hh) (by exact_mod_cast hk)
    (Nat.isCoprime_iff_coprime.mp hcop)]
  push_cast
  ring
lemma dedekindSum_reciprocity_mul {h k : ℤ} (hh : 0 < h) (hk : 0 < k) (hcop : IsCoprime h k) :
    12 * (h : ℚ) * (k : ℚ) * (dedekindSum h k + dedekindSum k h) =
      -3 * (h : ℚ) * (k : ℚ) + (h : ℚ) ^ 2 + (k : ℚ) ^ 2 + 1 := by
  have hhQ : (h : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hh.ne'
  have hkQ : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk.ne'
  rw [dedekindSum_reciprocity hh hk hcop]
  field_simp
  ring
theorem dedekindSum_reciprocity_signed {a k : ℤ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hcop : IsCoprime a k) :
    12 * (Int.sign k : ℚ) * dedekindSum a k +
      12 * (Int.sign a : ℚ) * dedekindSum k a =
      -3 * (Int.sign (a * k) : ℚ) +
      (a : ℚ) / (k : ℚ) + (k : ℚ) / (a : ℚ) + 1 / ((a : ℚ) * (k : ℚ)) := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · rcases lt_or_gt_of_ne hk with hk | hk
    · obtain ⟨A, rfl⟩ : ∃ A : ℤ, a = -A := ⟨-a, by ring⟩
      obtain ⟨K, rfl⟩ : ∃ K : ℤ, k = -K := ⟨-k, by ring⟩
      have hA : 0 < A := by omega
      have hK : 0 < K := by omega
      have hc : IsCoprime A K := by simpa only [neg_neg] using hcop.neg_left.neg_right
      have hrec := dedekindSum_reciprocity hA hK hc
      simp [Int.sign_mul, Int.sign_eq_one_of_pos hA, Int.sign_eq_one_of_pos hK,
        dedekindSum_neg_left, dedekindSum_neg_right] at *
      linear_combination 12 * hrec
    · obtain ⟨A, rfl⟩ : ∃ A : ℤ, a = -A := ⟨-a, by ring⟩
      have hA : 0 < A := by omega
      have hc : IsCoprime A k := by simpa only [neg_neg] using hcop.neg_left
      have hrec := dedekindSum_reciprocity hA hk hc
      simp [Int.sign_mul, Int.sign_eq_one_of_pos hA, Int.sign_eq_one_of_pos hk,
        dedekindSum_neg_left, dedekindSum_neg_right] at *
      linear_combination -12 * hrec
  · rcases lt_or_gt_of_ne hk with hk | hk
    · obtain ⟨K, rfl⟩ : ∃ K : ℤ, k = -K := ⟨-k, by ring⟩
      have hK : 0 < K := by omega
      have hc : IsCoprime a K := by simpa only [neg_neg] using hcop.neg_right
      have hrec := dedekindSum_reciprocity ha hK hc
      simp [Int.sign_mul, Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hK,
        dedekindSum_neg_left, dedekindSum_neg_right] at *
      linear_combination -12 * hrec
    · have hrec := dedekindSum_reciprocity ha hk hcop
      simp [Int.sign_mul, Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hk] at *
      linear_combination 12 * hrec
lemma dedekindSum_self_sq_sub_one (n : ℕ) (hn : 2 ≤ n) :
    dedekindSum (n : ℤ) ((n * n - 1 : ℕ) : ℤ) =
      ((n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 + 3) / (6 * ((n * n - 1 : ℕ) : ℚ)) := by
  have hnn : 2 ≤ n * n := by nlinarith
  have hnpos : 0 < n := by omega
  have hγpos : 0 < n * n - 1 := by omega
  have hnZ : (0 : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast hnpos
  have hγZ : (0 : ℤ) < ((n * n - 1 : ℕ) : ℤ) := by exact_mod_cast hγpos
  have hcast : ((n * n - 1 : ℕ) : ℤ) = (n : ℤ) * (n : ℤ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n * n)]; ring
  have hcop : IsCoprime ((n : ℕ) : ℤ) ((n * n - 1 : ℕ) : ℤ) :=
    ⟨(n : ℤ), -1, by rw [hcast]; ring⟩
  have hrec := dedekindSum_reciprocity hnZ hγZ hcop
  rw [show dedekindSum ((n * n - 1 : ℕ) : ℤ) ((n : ℕ) : ℤ) =
      -dedekindSum 1 ((n : ℕ) : ℤ) by
        rw [show ((n * n - 1 : ℕ) : ℤ) = (-1 : ℤ) + (n : ℤ) * (n : ℤ) by rw [hcast]; ring,
          dedekindSum_add_mul_right, dedekindSum_neg_left],
    dedekindSum_one_left n hnpos] at hrec
  have hnQ : ((n : ℕ) : ℚ) ≠ 0 := by positivity
  have hγQ : ((n * n - 1 : ℕ) : ℚ) = (n : ℚ) ^ 2 - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n * n)]; ring
  have hγQ0 : (n : ℚ) ^ 2 - 1 ≠ 0 := by
    rw [← hγQ]
    exact_mod_cast Nat.cast_ne_zero.mpr hγpos.ne'
  push_cast at hrec
  rw [hγQ] at hrec ⊢
  have hS : dedekindSum ((n : ℕ) : ℤ) ((n * n - 1 : ℕ) : ℤ) =
      (-1 / 4 + ((n : ℚ) / ((n : ℚ) ^ 2 - 1) + ((n : ℚ) ^ 2 - 1) / (n : ℚ) +
          1 / ((n : ℚ) * ((n : ℚ) ^ 2 - 1))) / 12) +
        (-1 / 4 + 1 / (6 * (n : ℚ)) + (n : ℚ) / 12) := by
    linarith [hrec]
  rw [hS]
  field_simp
  ring
end SIC
end

section
noncomputable section
namespace SIC
open scoped MatrixGroups
theorem exists_galoisExponent (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    ∃ k : ℕ, k < dbar d ∧ Nat.Coprime k (dbar d) ∧
      g (displacementPhase d) = displacementPhase d ^ k := by
  have hprim := displacementPhase_isPrimitiveRoot d
  have hpow : g (displacementPhase d) ^ dbar d = 1 := by
    rw [← map_pow, displacementPhase_pow_dbar, map_one]
  obtain ⟨k, hk, hkeq⟩ := hprim.eq_pow_of_pow_eq_one hpow
  refine ⟨k, hk, ?_, hkeq.symm⟩
  have hgprim : IsPrimitiveRoot (g (displacementPhase d)) (dbar d) :=
    hprim.map_of_injective g.injective
  rw [← hkeq] at hgprim
  exact (hprim.pow_iff_coprime (Nat.pos_of_ne_zero (dbar_ne_zero d)) k).mp hgprim
def galoisExponent (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) : ℕ :=
  (exists_galoisExponent d g).choose
lemma galoisExponent_coprime (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    Nat.Coprime (galoisExponent d g) (dbar d) :=
  (exists_galoisExponent d g).choose_spec.2.1
@[simp]
lemma map_displacementPhase (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    g (displacementPhase d) = displacementPhase d ^ galoisExponent d g :=
  (exists_galoisExponent d g).choose_spec.2.2
lemma map_displacementPhase_zpow (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) (m : ℤ) :
    g (displacementPhase d ^ m) = displacementPhase d ^ ((galoisExponent d g : ℤ) * m) := by
  rw [map_zpow₀, map_displacementPhase,
    ← zpow_natCast (displacementPhase d) (galoisExponent d g), ← zpow_mul]
@[simp]
lemma map_standardRoot (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    g (standardRoot d) = standardRoot d ^ galoisExponent d g := by
  rw [← displacementPhase_sq, map_pow, map_displacementPhase, ← pow_mul, ← pow_mul, Nat.mul_comm]
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma mapMatrix_smul (g : ComplexGaloisAutomorphism) (c : ℂ) (M : Matrix n n ℂ) :
    g.mapMatrix (c • M) = g c • g.mapMatrix M := by
  ext i j
  simp [AlgEquiv.mapMatrix_apply]
theorem mapMatrix_sq_eq_self (g : ComplexGaloisAutomorphism) {M : Matrix n n ℂ}
    (h : M ^ 2 = M) : g.mapMatrix M ^ 2 = g.mapMatrix M := by
  rw [← map_pow, h]
theorem trace_mapMatrix (g : ComplexGaloisAutomorphism) (M : Matrix n n ℂ) :
    (g.mapMatrix M).trace = g M.trace :=
  (AddMonoidHom.map_trace g M).symm
@[simp]
lemma mapMatrix_shiftOperator (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    (shiftOperator d).map g = shiftOperator d := by
  ext i j
  simp only [Matrix.map_apply, shiftOperator]
  split_ifs <;> simp
@[simp]
lemma mapMatrix_phaseOperator (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    (phaseOperator d).map g = phaseOperator d ^ galoisExponent d g := by
  rw [phaseOperator, Matrix.diagonal_pow, Matrix.diagonal_map (by simp)]
  congr 1
  funext j
  simp only [Pi.pow_apply]
  rw [map_pow, map_standardRoot, ← pow_mul, ← pow_mul, Nat.mul_comm]
def galoisIndexMatrix (k : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) :=
  !![1, 0; 0, (k : ℤ)]
@[simp]
lemma galoisIndexMatrix_det (k : ℕ) : (galoisIndexMatrix k).det = (k : ℤ) := by
  simp [galoisIndexMatrix, Matrix.det_fin_two]
lemma galoisIndexMatrix_mulVec (k : ℕ) (p : IntPhaseSpace) :
    (galoisIndexMatrix k).mulVec p = ![p 0, (k : ℤ) * p 1] := by
  funext i
  fin_cases i <;>
    simp [galoisIndexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem mapMatrix_integerDisplacement (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism)
    (p : IntPhaseSpace) :
    g.mapMatrix (integerDisplacement d p) =
      integerDisplacement d ((galoisIndexMatrix (galoisExponent d g)).mulVec p) := by
  set k := galoisExponent d g with hk
  set a := (intToFin d (p 0)).val with ha
  set b := (intToFin d (p 1)).val with hb
  have hacast : ((a : ℕ) : ZMod d) = ((p 0 : ℤ) : ZMod d) := by rw [ha, intToFin_cast]
  have hbcast : ((b : ℕ) : ZMod d) = ((p 1 : ℤ) : ZMod d) := by rw [hb, intToFin_cast]
  have hL : g.mapMatrix (integerDisplacement d p) =
      displacementPhase d ^ ((k : ℤ) * (p 0 * p 1)) •
        (shiftOperator d ^ a * phaseOperator d ^ (k * b)) := by
    rw [integerDisplacement_eq_smul d p a b hacast hbcast, mapMatrix_smul,
      map_displacementPhase_zpow, map_mul, map_pow, map_pow]
    simp only [AlgEquiv.mapMatrix_apply]
    rw [mapMatrix_shiftOperator, mapMatrix_phaseOperator, ← hk, ← pow_mul]
  have hR : integerDisplacement d ((galoisIndexMatrix k).mulVec p) =
      displacementPhase d ^ (p 0 * ((k : ℤ) * p 1)) •
        (shiftOperator d ^ a * phaseOperator d ^ (k * b)) := by
    rw [galoisIndexMatrix_mulVec]
    refine (integerDisplacement_eq_smul d _ a (k * b) ?_ ?_).trans ?_
    · simpa using hacast
    · push_cast
      simpa using congrArg (fun z : ZMod d => (k : ZMod d) * z) hbcast
    · simp
  rw [hL, hR]
  congr 2
  ring
lemma galoisIndexMatrix_det_isCoprime (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    IsCoprime ((galoisIndexMatrix (galoisExponent d g)).det) (dbar d : ℤ) := by
  rw [galoisIndexMatrix_det]
  exact Nat.isCoprime_iff_coprime.mpr (galoisExponent_coprime d g)
def galoisExponentInv (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) : ℕ :=
  ((galoisExponent d g : ZMod (dbar d))⁻¹).val
lemma galoisExponent_mul_galoisExponentInv (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    ((galoisExponent d g : ℕ) : ZMod (dbar d)) * ((galoisExponentInv d g : ℕ) : ZMod (dbar d))
      = 1 := by
  rw [galoisExponentInv, ZMod.natCast_val, ZMod.cast_id]
  exact ZMod.coe_mul_inv_eq_one _ (galoisExponent_coprime d g)
lemma galoisExponentInv_coprime (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    Nat.Coprime (galoisExponentInv d g) (dbar d) := by
  refine (ZMod.isUnit_iff_coprime _ _).mp
    (IsUnit.of_mul_eq_one ((galoisExponent d g : ℕ) : ZMod (dbar d)) ?_)
  rw [mul_comm]
  exact galoisExponent_mul_galoisExponentInv d g
def galoisInverseIndexMatrix (d : ℕ) [NeZero d] (g : ComplexGaloisAutomorphism) :
    (Matrix (Fin 2) (Fin 2) ℤ) :=
  galoisIndexMatrix (galoisExponentInv d g)
lemma galoisInverseIndexMatrix_det_isCoprime (d : ℕ) [NeZero d]
    (g : ComplexGaloisAutomorphism) :
    IsCoprime ((galoisInverseIndexMatrix d g).det) (dbar d : ℤ) := by
  rw [galoisInverseIndexMatrix, galoisIndexMatrix_det]
  exact Nat.isCoprime_iff_coprime.mpr (galoisExponentInv_coprime d g)
lemma galoisInverseIndexMatrix_mulVec_mulVec (d : ℕ) [NeZero d]
    (g : ComplexGaloisAutomorphism) (p : IntPhaseSpace) :
    intPhaseSpaceMod (dbar d)
        (Matrix.mulVec (galoisInverseIndexMatrix d g)
          (Matrix.mulVec (galoisIndexMatrix (galoisExponent d g)) p)) =
      intPhaseSpaceMod (dbar d) p := by
  rw [galoisInverseIndexMatrix, galoisIndexMatrix_mulVec, galoisIndexMatrix_mulVec]
  funext i
  fin_cases i
  · simp [intPhaseSpaceMod]
  · have h := galoisExponent_mul_galoisExponentInv d g
    simp only [intPhaseSpaceMod, Matrix.cons_val_one, Fin.mk_one]
    push_cast
    calc ((galoisExponentInv d g : ℕ) : ZMod (dbar d)) *
          (((galoisExponent d g : ℕ) : ZMod (dbar d)) * (p 1 : ZMod (dbar d)))
        = (((galoisExponent d g : ℕ) : ZMod (dbar d)) *
            ((galoisExponentInv d g : ℕ) : ZMod (dbar d))) * (p 1 : ZMod (dbar d)) := by ring
      _ = (p 1 : ZMod (dbar d)) := by rw [h, one_mul]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {d : ℕ} [NeZero d]
structure IsRSIC (r : ℕ) (P : Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ)) : Prop where
  isRankRHProjector : ∀ p, IsRankRHProjector r (P p)
  equiangular : ∃ α : ℂ, ∀ p q : Fin d × Fin d, p ≠ q → (P p * P q).trace = α
  distinct : Function.Injective P
omit [NeZero d] in
private lemma rankRHProjector_eq_zero_of_rank_eq_zero {r : ℕ}
    {P : (Matrix (Fin d) (Fin d) ℂ)} (hP : IsRankRHProjector r P) (hr : r = 0) : P = 0 := by
  apply Matrix.toLin'.injective
  rw [map_zero, ← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero]
  change P.rank = 0
  exact hP.rank_eq.trans hr
omit [NeZero d] in
open scoped ComplexOrder in
private lemma rankRHProjector_eq_of_trace_mul_eq_rank {r : ℕ}
    {P Q : (Matrix (Fin d) (Fin d) ℂ)}
    (hP : IsRankRHProjector r P) (hQ : IsRankRHProjector r Q)
    (htrace : (P * Q).trace = (r : ℂ)) : P = Q := by
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have hherm : (P - Q).conjTranspose = P - Q := by
    simp [hP.isHProjector.hermitian.eq, hQ.isHProjector.hermitian.eq]
  rw [hherm]
  have hPmul : P * P = P := by simpa [pow_two] using hP.isHProjector.idempotent
  have hQmul : Q * Q = Q := by simpa [pow_two] using hQ.isHProjector.idempotent
  rw [show (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q by noncomm_ring]
  simp only [Matrix.trace_add, Matrix.trace_sub, hPmul, hQmul]
  rw [trace_eq_rank_of_idempotent P hP.isHProjector.idempotent,
    trace_eq_rank_of_idempotent Q hQ.isHProjector.idempotent,
    hP.rank_eq, hQ.rank_eq, htrace, Matrix.trace_mul_comm Q P, htrace]
  ring
private lemma rsic_index_exists_ne (hd : 1 < d) :
    ∃ q : Fin d × Fin d, q ≠ ((0, 0) : Fin d × Fin d) := by
  apply Fintype.exists_ne_of_one_lt_card
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith
theorem rsic_rank_pos (r : ℕ) (hd : 1 < d)
    (P : Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ)) (hrsic : IsRSIC r P) : 0 < r := by
  apply Nat.pos_of_ne_zero
  intro hr
  obtain ⟨q, hq⟩ := rsic_index_exists_ne hd
  have hzero : ∀ p, P p = 0 := fun p =>
    rankRHProjector_eq_zero_of_rank_eq_zero (hrsic.isRankRHProjector p) hr
  apply hq
  apply hrsic.distinct
  rw [hzero q, hzero (0, 0)]
private lemma rsic_equiangular_value_ne_rank (r : ℕ) (hd : 1 < d)
    (P : Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ))
    (hrsic : IsRSIC r P) (α : ℂ)
    (hα : ∀ p q : Fin d × Fin d, p ≠ q → (P p * P q).trace = α) :
    α ≠ (r : ℂ) := by
  intro hαr
  obtain ⟨q, hq⟩ := rsic_index_exists_ne hd
  have heq : P (0, 0) = P q := rankRHProjector_eq_of_trace_mul_eq_rank
    (hrsic.isRankRHProjector (0, 0)) (hrsic.isRankRHProjector q) (by
      rw [hα (0, 0) q hq.symm, hαr])
  exact hq (hrsic.distinct heq).symm
omit [NeZero d] in
private lemma rsic_weighted_trace_sum (r : ℕ)
    (P : Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ)) (hrsic : IsRSIC r P)
    (α : ℂ) (hα : ∀ p q : Fin d × Fin d, p ≠ q → (P p * P q).trace = α)
    (a : Fin d × Fin d → ℂ) (k : Fin d × Fin d) :
    ∑ p : Fin d × Fin d, a p * (P k * P p).trace =
      a k * (r : ℂ) + ((∑ p : Fin d × Fin d, a p) - a k) * α := by
  have htrace (p : Fin d × Fin d) : (P p).trace = (r : ℂ) :=
    (hrsic.isRankRHProjector p).trace_eq
  have hgram (p : Fin d × Fin d) :
      (P k * P p).trace = if k = p then (r : ℂ) else α := by
    split_ifs with hkp
    · subst p
      rw [← sq, (hrsic.isRankRHProjector k).isHProjector.idempotent, htrace]
    · exact hα k p hkp
  rw [← Finset.add_sum_erase Finset.univ
    (fun p => a p * (P k * P p).trace) (Finset.mem_univ k)]
  rw [hgram k, ite_eq_left rfl]
  rw [show (∑ p ∈ Finset.univ.erase k, a p * (P k * P p).trace) =
      (∑ p ∈ Finset.univ.erase k, a p) * α by
    calc
      (∑ p ∈ Finset.univ.erase k, a p * (P k * P p).trace) =
          ∑ p ∈ Finset.univ.erase k, a p * α := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hgram, ite_eq_right (Finset.mem_erase.mp hp).1.symm]
      _ = (∑ p ∈ Finset.univ.erase k, a p) * α := by rw [Finset.sum_mul]]
  have hsplit : a k + ∑ p ∈ Finset.univ.erase k, a p = ∑ p, a p :=
    Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)
  rw [show (∑ p ∈ Finset.univ.erase k, a p) = (∑ p, a p) - a k by
    linear_combination hsplit]
omit [NeZero d] in
private lemma rsic_trace_sum (r : ℕ)
    (P : Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ)) (hrsic : IsRSIC r P)
    (α : ℂ) (hα : ∀ p q : Fin d × Fin d, p ≠ q → (P p * P q).trace = α)
    (k : Fin d × Fin d) :
    ∑ p : Fin d × Fin d, (P k * P p).trace =
      (r : ℂ) + ((d : ℂ) ^ 2 - 1) * α := by
  have h := rsic_weighted_trace_sum r P hrsic α hα (fun _ => 1) k
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  simpa [pow_two] using h
theorem rsic_linearIndependent (r : ℕ) (hd : 1 < d)
    (P : Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ))
    (hrsic : IsRSIC r P) : LinearIndependent ℂ P := by
  have hrpos := rsic_rank_pos r hd P hrsic
  have htrace (p : Fin d × Fin d) : (P p).trace = (r : ℂ) :=
    (hrsic.isRankRHProjector p).trace_eq
  obtain ⟨α, hα⟩ := hrsic.equiangular
  have hαne := rsic_equiangular_value_ne_rank r hd P hrsic α hα
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have hatrace : (∑ p : Fin d × Fin d, a p) * (r : ℂ) = 0 := by
    have ht := congrArg Matrix.trace ha
    simp only [Matrix.trace_sum, Matrix.trace_smul, htrace, smul_eq_mul,
      Matrix.trace_zero] at ht
    simpa only [Finset.sum_mul] using ht
  have hasum : ∑ p : Fin d × Fin d, a p = 0 :=
    (mul_eq_zero.mp hatrace).resolve_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrpos))
  have hpair : ∑ p : Fin d × Fin d, a p * (P k * P p).trace = 0 := by
    have hk := congrArg (fun M : (Matrix (Fin d) (Fin d) ℂ) => (P k * M).trace) ha
    simpa only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, Matrix.mul_zero, Matrix.trace_zero] using hk
  rw [rsic_weighted_trace_sum r P hrsic α hα, hasum] at hpair
  have hprod : a k * ((r : ℂ) - α) = 0 := by linear_combination hpair
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hαne.symm)
theorem rsic_span_eq_top (r : ℕ) (hd : 1 < d)
    (P : Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ))
    (hrsic : IsRSIC r P) : Submodule.span ℂ (Set.range P) = ⊤ := by
  apply (rsic_linearIndependent r hd P hrsic).span_eq_top_of_card_eq_finrank
  simp only [Fintype.card_prod, Fintype.card_fin, Module.finrank_matrix,
    Module.finrank_self, mul_one]
omit [NeZero d] in
private lemma eq_zero_of_span_of_trace_mul_eq_zero
    {I : Type*} (P : I → (Matrix (Fin d) (Fin d) ℂ))
    (hspan : Submodule.span ℂ (Set.range P) = ⊤)
    (A : (Matrix (Fin d) (Fin d) ℂ)) (hA : ∀ p, (P p * A).trace = 0) : A = 0 := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  have hf := LinearMap.ext_on_range hspan
    (f := (Matrix.traceLinearMap (Fin d) ℂ ℂ).comp (LinearMap.mulRight ℂ A))
    (g := 0) fun p ↦ hA p
  intro X
  simpa using LinearMap.congr_fun hf X
omit [NeZero d] in
private lemma eq_smul_one_of_span_of_trace_mul_eq_smul_trace
    {I : Type*} (P : I → (Matrix (Fin d) (Fin d) ℂ))
    (hspan : Submodule.span ℂ (Set.range P) = ⊤)
    (A : (Matrix (Fin d) (Fin d) ℂ)) (c : ℂ)
    (hA : ∀ p, (P p * A).trace = c * (P p).trace) : A = c • 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_span_of_trace_mul_eq_zero P hspan
  intro p
  rw [Matrix.mul_sub, Matrix.trace_sub, hA, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_one]
  simp
theorem rsic_sum_eq (r : ℕ)
    (P : Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ))
    (hrsic : IsRSIC r P) :
    ∑ p : Fin d × Fin d, P p = (r * d : ℝ) • 1 := by
  by_cases hd : 1 < d
  · have hrpos := rsic_rank_pos r hd P hrsic
    have htrace (p : Fin d × Fin d) : (P p).trace = (r : ℂ) :=
      (hrsic.isRankRHProjector p).trace_eq
    obtain ⟨α, hα⟩ := hrsic.equiangular
    let S := ∑ p : Fin d × Fin d, P p
    let c := ((r : ℂ) + ((d : ℂ) ^ 2 - 1) * α) / (r : ℂ)
    have hrow (k : Fin d × Fin d) :
        (P k * S).trace = (r : ℂ) + ((d : ℂ) ^ 2 - 1) * α := by
      simp only [S, Matrix.mul_sum, Matrix.trace_sum]
      exact rsic_trace_sum r P hrsic α hα k
    have hS : S = c • (1 : (Matrix (Fin d) (Fin d) ℂ)) := by
      apply eq_smul_one_of_span_of_trace_mul_eq_smul_trace P
        (rsic_span_eq_top r hd P hrsic)
      intro k
      rw [hrow, htrace]
      simp only [c]
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrpos)]
    have htraceS := congrArg Matrix.trace hS
    simp only [S, Matrix.trace_sum, htrace, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul] at htraceS
    push_cast at htraceS
    have hc : c = (r : ℂ) * (d : ℂ) := by
      apply (mul_right_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d))
      simpa only [mul_assoc, mul_left_comm, mul_comm] using htraceS.symm
    calc
      ∑ p : Fin d × Fin d, P p = S := rfl
      _ = c • (1 : (Matrix (Fin d) (Fin d) ℂ)) := hS
      _ = ((r : ℂ) * (d : ℂ)) • (1 : (Matrix (Fin d) (Fin d) ℂ)) := by rw [hc]
      _ = (r * d : ℝ) • (1 : (Matrix (Fin d) (Fin d) ℂ)) := by
        ext i j
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        norm_num
  · have hd1 : d = 1 := by
      have hdpos : 0 < d := NeZero.pos d
      omega
    subst d
    rw [Fintype.sum_subsingleton P (0, 0)]
    rw [matrix_fin_one_eq_trace_smul_one (P (0, 0))]
    have htrace : (P (0, 0)).trace = (r : ℂ) :=
      (hrsic.isRankRHProjector (0, 0)).trace_eq
    rw [htrace]
    ext i j
    simp [Complex.real_smul]
theorem rsic_trace_formula (r : ℕ) (hd : 1 < d)
    (P : Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ))
    (hrsic : IsRSIC r P) :
    ∀ p q : Fin d × Fin d,
      (P p * P q).trace =
        if p = q then
          ((r * d * (d - r) : ℝ) / (d^2 - 1) + (r * (r * d - 1) : ℝ) / (d^2 - 1) : ℂ)
        else
          ((r * (r * d - 1) : ℝ) / (d^2 - 1) : ℂ) := by
  have htrace (p : Fin d × Fin d) : (P p).trace = (r : ℂ) :=
    (hrsic.isRankRHProjector p).trace_eq
  obtain ⟨α, hα⟩ := hrsic.equiangular
  have hpair := congrArg
    (fun M : (Matrix (Fin d) (Fin d) ℂ) => (P (0, 0) * M).trace)
    (rsic_sum_eq r P hrsic)
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_one, htrace, Complex.real_smul] at hpair
  rw [rsic_trace_sum r P hrsic α hα] at hpair
  have hden : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    intro hzero
    have hnat : d ^ 2 = 1 := by exact_mod_cast sub_eq_zero.mp hzero
    nlinarith
  have hαformula : α =
      (r : ℂ) * ((r : ℂ) * (d : ℂ) - 1) / ((d : ℂ) ^ 2 - 1) := by
    apply (eq_div_iff hden).2
    push_cast at hpair ⊢
    linear_combination hpair
  intro p q
  split_ifs with hpq
  · subst q
    rw [← sq, (hrsic.isRankRHProjector p).isHProjector.idempotent, htrace]
    push_cast
    field_simp [hden]
    ring
  · rw [hα p q hpq, hαformula]
    push_cast
    rfl
end SIC
end
end

section
noncomputable section
open Matrix
open scoped MatrixGroups
namespace SIC
variable {d : ℕ} [NeZero d]
def WHCovariantFamily (P₀ : (Matrix (Fin d) (Fin d) ℂ)) :
    Fin d × Fin d → (Matrix (Fin d) (Fin d) ℂ) :=
  fun p => displacementOperator d p * P₀ * (displacementOperator d p).conjTranspose
def IsFiducial (r : ℕ) (P₀ : (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  IsRankRHProjector r P₀ ∧ IsRSIC r (WHCovariantFamily P₀)
theorem IsFiducial.isRSIC {r : ℕ} {P₀ : (Matrix (Fin d) (Fin d) ℂ)}
    (h : IsFiducial r P₀) : IsRSIC r (WHCovariantFamily P₀) := h.2
def overlap (P₀ : (Matrix (Fin d) (Fin d) ℂ)) (p : Fin d × Fin d) : ℂ :=
  (P₀ * (displacementOperator d p).conjTranspose).trace
lemma WHCovariantFamily_zero (P₀ : (Matrix (Fin d) (Fin d) ℂ)) :
    WHCovariantFamily P₀ ((0 : Fin d), (0 : Fin d)) = P₀ := by
  simp [WHCovariantFamily, displacementOperator_zero, conjTranspose_one]
lemma WHCovariantFamily_trace (P₀ : (Matrix (Fin d) (Fin d) ℂ)) (p : Fin d × Fin d) :
    (WHCovariantFamily P₀ p).trace = P₀.trace := by
  unfold WHCovariantFamily
  rw [show displacementOperator d p * P₀ * (displacementOperator d p).conjTranspose =
        displacementOperator d p * (P₀ * (displacementOperator d p).conjTranspose) from
          (Matrix.mul_assoc _ _ _)]
  rw [Matrix.trace_mul_comm]
  rw [Matrix.mul_assoc, conjTranspose_mul_displacementOperator, Matrix.mul_one]
lemma WHCovariantFamily_isHermitian (P₀ : (Matrix (Fin d) (Fin d) ℂ))
    (hP : P₀.IsHermitian) (p : Fin d × Fin d) :
    (WHCovariantFamily P₀ p).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose (displacementOperator d p) hP
lemma WHCovariantFamily_idempotent (P₀ : (Matrix (Fin d) (Fin d) ℂ))
    (hP : P₀ ^ 2 = P₀) (p : Fin d × Fin d) :
    WHCovariantFamily P₀ p ^ 2 = WHCovariantFamily P₀ p := by
  unfold WHCovariantFamily
  rw [sq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (displacementOperator d p).conjTranspose (displacementOperator d p),
      conjTranspose_mul_displacementOperator, Matrix.one_mul,
      ← Matrix.mul_assoc P₀ P₀, ← sq, hP]
private lemma cast_sq_sub_one_pos (d : ℕ) (hd : 1 < d) :
    0 < (d ^ 2 - 1 : ℝ) := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < ((d : ℝ) - 1) * ((d : ℝ) + 1) := by positivity
  nlinarith
private lemma norm_eq_sqrt_iff_normSq_eq (z : ℂ) (c : ℝ) (hc : 0 ≤ c) :
    ‖z‖ = Real.sqrt c ↔ Complex.normSq z = c := by
  rw [← RCLike.sqrt_normSq_eq_norm]
  exact Real.sqrt_inj (Complex.normSq_nonneg z) hc
private lemma rsic_alpha_gap (d r : ℕ) (hr : 0 < r) (hrd : r < d) :
    (r : ℝ) - (r * (r * d - 1) : ℝ) / (d^2 - 1) =
      (d : ℝ) * ((r * (d - r) : ℝ) / (d^2 - 1)) := by
  have hd1 : 1 < d := by omega
  have hb : 0 < (d^2 - 1 : ℝ) := cast_sq_sub_one_pos d hd1
  field_simp [ne_of_gt hb]
  ring
private lemma fiducial_fourier_value_zero (d r : ℕ) (hr : 0 < r) (hrd : r < d) :
    (r : ℝ)^2 + (d^2 - 1) * ((r * (d - r) : ℝ) / (d^2 - 1)) =
      (d : ℝ) * r := by
  have hd1 : 1 < d := by omega
  have hb : 0 < (d^2 - 1 : ℝ) := cast_sq_sub_one_pos d hd1
  field_simp [ne_of_gt hb]
  ring
private lemma fiducial_fourier_value_ne_zero (d r : ℕ) (hr : 0 < r) (hrd : r < d) :
    (r : ℝ)^2 - ((r * (d - r) : ℝ) / (d^2 - 1)) =
      (d : ℝ) * ((r * (r * d - 1) : ℝ) / (d^2 - 1)) := by
  have hd1 : 1 < d := by omega
  have hb : 0 < (d^2 - 1 : ℝ) := cast_sq_sub_one_pos d hd1
  field_simp [ne_of_gt hb]
  ring
private lemma fiducial_fourier_pattern (d r : ℕ) [NeZero d]
    (hr : 0 < r) (hrd : r < d)
    (s : Fin d × Fin d) :
    whFourierTransform d
        (fun k => if k = 0 then (r : ℂ) ^ 2
          else (((r * (d - r) : ℝ) / (d ^ 2 - 1) : ℝ) : ℂ)) s =
      (d : ℂ) * (if s = 0 then (r : ℂ)
        else (((r * (r * d - 1) : ℝ) / (d ^ 2 - 1) : ℝ) : ℂ)) := by
  rw [whFourierTransform_ite_zero]
  by_cases hs : s = 0
  · simp only [hs, ite_true]
    have h := congrArg (fun x : ℝ => (x : ℂ))
      (fiducial_fourier_value_zero d r hr hrd)
    push_cast at h
    simpa using h
  · simp only [hs, ite_false]
    have h := congrArg (fun x : ℝ => (x : ℂ))
      (fiducial_fourier_value_ne_zero d r hr hrd)
    push_cast at h
    simpa using h
private lemma WHCovariantFamily_pair_trace_translate
    (P : (Matrix (Fin d) (Fin d) ℂ)) (a p q : Fin d × Fin d) :
    (WHCovariantFamily P (a + p) * WHCovariantFamily P (a + q)).trace =
      (WHCovariantFamily P p * WHCovariantFamily P q).trace := by
  let A := WHCovariantFamily P p
  let B := WHCovariantFamily P q
  have hA : WHCovariantFamily P (a + p) =
      displacementOperator d a * A * (displacementOperator d a).conjTranspose := by
    exact (displacementOperator_conjugation_comp d a p P).symm
  have hB : WHCovariantFamily P (a + q) =
      displacementOperator d a * B * (displacementOperator d a).conjTranspose := by
    exact (displacementOperator_conjugation_comp d a q P).symm
  rw [hA, hB]
  have hmul :
      (displacementOperator d a * A * (displacementOperator d a).conjTranspose) *
          (displacementOperator d a * B * (displacementOperator d a).conjTranspose) =
        displacementOperator d a * (A * B) * (displacementOperator d a).conjTranspose := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (displacementOperator d a).conjTranspose (displacementOperator d a),
      conjTranspose_mul_displacementOperator, Matrix.one_mul]
  rw [hmul]
  simpa [WHCovariantFamily, A, B] using WHCovariantFamily_trace (A * B) a
private lemma WHCovariantFamily_pair_trace
    (P : (Matrix (Fin d) (Fin d) ℂ)) (p q : Fin d × Fin d) :
    (WHCovariantFamily P p * WHCovariantFamily P q).trace =
      (WHCovariantFamily P (-p + q) * P).trace := by
  have h := WHCovariantFamily_pair_trace_translate P (-p) p q
  rw [← h, neg_add_cancel]
  change (WHCovariantFamily P ((0 : Fin d), (0 : Fin d)) *
      WHCovariantFamily P (-p + q)).trace = _
  rw [WHCovariantFamily_zero, Matrix.trace_mul_comm]
variable {r : ℕ}
private lemma WHCovariantFamily_rank
    (P : (Matrix (Fin d) (Fin d) ℂ)) (hP : P.rank = r) (p : Fin d × Fin d) :
    (WHCovariantFamily P p).rank = r := by
  rw [WHCovariantFamily,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _
      (Matrix.isUnit_det_of_left_inverse (displacementOperator_mul_conjTranspose d p)),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _
      (Matrix.isUnit_det_of_left_inverse (conjTranspose_mul_displacementOperator d p)), hP]
lemma WHCovariantFamily_isRankRHProjector (P : (Matrix (Fin d) (Fin d) ℂ))
    (hP : IsRankRHProjector r P) (p : Fin d × Fin d) :
    IsRankRHProjector r (WHCovariantFamily P p) := {
  isHProjector := {
    hermitian := WHCovariantFamily_isHermitian P hP.isHProjector.hermitian p
    idempotent := WHCovariantFamily_idempotent P hP.isHProjector.idempotent p
  }
  rank_eq := WHCovariantFamily_rank P hP.rank_eq p
}
private lemma conjugation_correlation_eq_fourier
    {M : (Matrix (Fin d) (Fin d) ℂ)} (hM : M.IsHermitian) (p : Fin d × Fin d) :
    ((displacementOperator d p * M * (displacementOperator d p).conjTranspose) * M).trace =
      (d : ℂ)⁻¹ * whFourierTransform d
        (fun k => (Complex.normSq (overlap M k) : ℂ)) p := by
  simpa [whFourierTransform, overlap, mul_comm] using
    displacementOperator_conjugation_correlation d hM p
private lemma overlap_zero (P : (Matrix (Fin d) (Fin d) ℂ)) :
    overlap P 0 = P.trace := by
  change overlap P ((0 : Fin d), (0 : Fin d)) = P.trace
  simp [overlap, displacementOperator_zero, conjTranspose_one]
private lemma normSq_fourier_eq_d_mul_correlation
    (P : (Matrix (Fin d) (Fin d) ℂ)) (hP : P.IsHermitian) (s : Fin d × Fin d) :
    whFourierTransform d (fun k => (Complex.normSq (overlap P k) : ℂ)) s =
      (d : ℂ) * (WHCovariantFamily P s * P).trace := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hcorrelation := conjugation_correlation_eq_fourier hP s
  change (WHCovariantFamily P s * P).trace =
    (d : ℂ)⁻¹ * whFourierTransform d
      (fun k => (Complex.normSq (overlap P k) : ℂ)) s at hcorrelation
  calc
    whFourierTransform d (fun k => (Complex.normSq (overlap P k) : ℂ)) s =
        (d : ℂ) * ((d : ℂ)⁻¹ * whFourierTransform d
          (fun k => (Complex.normSq (overlap P k) : ℂ)) s) := by field_simp
    _ = (d : ℂ) * (WHCovariantFamily P s * P).trace := by rw [← hcorrelation]
private lemma fiducial_correlation_iff_normSq_pattern
    (P : (Matrix (Fin d) (Fin d) ℂ)) (hP : P.IsHermitian)
    (r : ℕ) (hr : 0 < r) (hrd : r < d) :
    (∀ s : Fin d × Fin d,
      (WHCovariantFamily P s * P).trace =
        if s = 0 then (r : ℂ)
        else (((r * (r * d - 1) : ℝ) / (d ^ 2 - 1) : ℝ) : ℂ)) ↔
      ∀ k : Fin d × Fin d,
        (Complex.normSq (overlap P k) : ℂ) =
          if k = 0 then (r : ℂ) ^ 2
          else (((r * (d - r) : ℝ) / (d ^ 2 - 1) : ℝ) : ℂ) := by
  constructor
  · intro hcorrelation
    let f : Fin d × Fin d → ℂ :=
      fun k => (Complex.normSq (overlap P k) : ℂ)
    let g : Fin d × Fin d → ℂ :=
      fun k => if k = 0 then (r : ℂ) ^ 2
        else (((r * (d - r) : ℝ) / (d ^ 2 - 1) : ℝ) : ℂ)
    have hfg : f = g := by
      apply whFourierTransform_injective d
      funext s
      calc
        whFourierTransform d f s =
            (d : ℂ) * (WHCovariantFamily P s * P).trace :=
          normSq_fourier_eq_d_mul_correlation P hP s
        _ = (d : ℂ) * (if s = 0 then (r : ℂ)
            else (((r * (r * d - 1) : ℝ) / (d ^ 2 - 1) : ℝ) : ℂ)) := by
          rw [hcorrelation]
        _ = whFourierTransform d g s := (fiducial_fourier_pattern d r hr hrd s).symm
    exact congrFun hfg
  · intro hpattern s
    change ((displacementOperator d s * P * (displacementOperator d s).conjTranspose) * P).trace = _
    rw [conjugation_correlation_eq_fourier hP]
    rw [show (fun k => (Complex.normSq (overlap P k) : ℂ)) =
        (fun k => if k = 0 then (r : ℂ) ^ 2
          else (((r * (d - r) : ℝ) / (d ^ 2 - 1) : ℝ) : ℂ)) from funext hpattern,
      fiducial_fourier_pattern d r hr hrd]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
    field_simp
private lemma WHCovariantFamily_isRSIC_of_correlation
    (P : (Matrix (Fin d) (Fin d) ℂ)) (hP : IsRankRHProjector r P)
    (β : ℂ) (hβ : β ≠ (r : ℂ))
    (hcorrelation : ∀ s : Fin d × Fin d,
      (WHCovariantFamily P s * P).trace = if s = 0 then (r : ℂ) else β) :
    IsRSIC r (WHCovariantFamily P) := by
  have htraceP : P.trace = (r : ℂ) := hP.trace_eq
  have hequiangular : ∀ p q : Fin d × Fin d, p ≠ q →
      (WHCovariantFamily P p * WHCovariantFamily P q).trace = β := by
    intro p q hpq
    rw [WHCovariantFamily_pair_trace]
    have hdiff : -p + q ≠ 0 := fun hzero => hpq (neg_add_eq_zero.mp hzero)
    rw [hcorrelation, ite_eq_right hdiff]
  refine {
    isRankRHProjector := WHCovariantFamily_isRankRHProjector P hP
    equiangular := ⟨β, hequiangular⟩
    distinct := ?_
  }
  intro p q heq
  by_contra hpq
  have htrace := hequiangular p q hpq
  rw [heq, ← sq, WHCovariantFamily_idempotent P hP.isHProjector.idempotent q,
    WHCovariantFamily_trace, htraceP] at htrace
  exact hβ htrace.symm
private lemma fiducial_overlap_normSq_pos (d r : ℕ) (hr : 0 < r) (hrd : r < d) :
    0 < (r * (d - r) : ℝ) / (d ^ 2 - 1) := by
  have hd1 : 1 < d := by omega
  exact div_pos
    (mul_pos (by exact_mod_cast hr) (sub_pos.mpr (by exact_mod_cast hrd)))
    (cast_sq_sub_one_pos d hd1)
private lemma fiducial_correlation_value_lt_rank (d r : ℕ)
    (hr : 0 < r) (hrd : r < d) :
    (r * (r * d - 1) : ℝ) / (d ^ 2 - 1) < (r : ℝ) := by
  have hgap := rsic_alpha_gap d r hr hrd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast lt_trans hr hrd
  nlinarith [mul_pos hdR (fiducial_overlap_normSq_pos d r hr hrd)]
theorem fiducial_normSq_condition (r : ℕ) (P₀ : (Matrix (Fin d) (Fin d) ℂ))
    (hproj : IsRankRHProjector r P₀) (hr : 0 < r) (hrd : r < d) :
    IsFiducial r P₀ ↔
      ∀ k : Fin d × Fin d,
        (Complex.normSq (overlap P₀ k) : ℂ) =
          if k = 0 then (r : ℂ) ^ 2
          else (((r * (d - r) : ℝ) / (d ^ 2 - 1) : ℝ) : ℂ) := by
  have hd1 : 1 < d := by omega
  rw [← fiducial_correlation_iff_normSq_pattern P₀ hproj.isHProjector.hermitian
    r hr hrd]
  constructor
  · intro hfid s
    by_cases hs : s = 0
    · subst s
      simp only [ite_true]
      rw [show WHCovariantFamily P₀ (0 : Fin d × Fin d) = P₀ by
        change WHCovariantFamily P₀ ((0, 0) : Fin d × Fin d) = P₀
        exact WHCovariantFamily_zero P₀]
      rw [← sq, hproj.isHProjector.idempotent, hproj.trace_eq]
    · have hsic := rsic_trace_formula r hd1 (WHCovariantFamily P₀) hfid.isRSIC s 0
      rw [ite_eq_right hs] at hsic
      rw [show WHCovariantFamily P₀ (0 : Fin d × Fin d) = P₀ by
        change WHCovariantFamily P₀ ((0, 0) : Fin d × Fin d) = P₀
        exact WHCovariantFamily_zero P₀] at hsic
      simp only [hs, ite_false]
      rw [hsic]
      push_cast
      rfl
  · intro hcorrelation
    exact ⟨hproj, WHCovariantFamily_isRSIC_of_correlation P₀ hproj _
      (by exact_mod_cast (fiducial_correlation_value_lt_rank d r hr hrd).ne) hcorrelation⟩
theorem fiducial_condition (r : ℕ) (P₀ : (Matrix (Fin d) (Fin d) ℂ))
    (hproj : IsRankRHProjector r P₀) (hr : 0 < r) (hrd : r < d) :
    IsFiducial r P₀ ↔
      ∀ p : Fin d × Fin d, p ≠ (0, 0) →
        ‖overlap P₀ p‖ = Real.sqrt ((r * (d - r) : ℝ) / (d ^ 2 - 1)) := by
  rw [fiducial_normSq_condition r P₀ hproj hr hrd]
  have hc := fiducial_overlap_normSq_pos d r hr hrd
  constructor
  · intro hpattern p hp
    apply (norm_eq_sqrt_iff_normSq_eq (overlap P₀ p) _ hc.le).2
    have hp0 : p ≠ (0 : Fin d × Fin d) := by
      change p ≠ ((0, 0) : Fin d × Fin d)
      exact hp
    exact Complex.ofReal_injective (by simpa [hp0] using hpattern p)
  · intro hnorm k
    by_cases hk : k = 0
    · subst k
      simp only [ite_true]
      rw [overlap_zero, hproj.trace_eq]
      norm_num [Complex.normSq_eq_norm_sq]
    · simp only [hk, ite_false]
      change k ≠ ((0, 0) : Fin d × Fin d) at hk
      exact congrArg (fun x : ℝ => (x : ℂ))
        ((norm_eq_sqrt_iff_normSq_eq (overlap P₀ k) _ hc.le).mp (hnorm k hk))
theorem isFiducial_of_overlap_norm (r : ℕ) (P₀ : (Matrix (Fin d) (Fin d) ℂ))
    (hproj : IsRankRHProjector r P₀) (hr : 0 < r) (hrd : r < d)
    (hnorm : ∀ p : Fin d × Fin d, p ≠ (0, 0) →
      ‖overlap P₀ p‖ = Real.sqrt ((r * (d - r) : ℝ) / (d ^ 2 - 1))) :
    IsFiducial r P₀ :=
  (fiducial_condition r P₀ hproj hr hrd).mpr hnorm
end SIC
end
end

section
open MatrixGroups
namespace SIC
def wordRademacher : (M : SL(2, ℤ)) → 0 ≤ M 1 0 → ℤ
  | M, h0 =>
    if hz : M 1 0 = 0 then
      M 0 1
    else
      have hpos : 0 < M 1 0 := h0.lt_of_ne (Ne.symm hz)
      have h0' : 0 ≤ (hjStep M).2 1 0 := by
        rw [hjStep_snd_lowerLeft]; exact Int.emod_nonneg _ hpos.ne'
      have hlt : (hjStep M).2 1 0 < M 1 0 := by
        rw [hjStep_snd_lowerLeft]; exact Int.emod_lt_of_pos _ hpos
      (hjStep M).1 - 3 + wordRademacher (hjStep M).2 h0'
termination_by M _ => M 1 0 |>.toNat
decreasing_by omega
theorem wordRademacher_of_lowerLeft_eq_zero (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0) (hz : M 1 0 = 0) :
    wordRademacher M h0 = M 0 1 := by
  rw [wordRademacher, dite_eq_left hz]
theorem wordRademacher_step {M N : SL(2, ℤ)} (h0 : 0 ≤ M 1 0) (hz : M 1 0 ≠ 0)
    (hN : (hjStep M).2 = N) (h0N : 0 ≤ N 1 0) :
    wordRademacher M h0 = (hjStep M).1 - 3 + wordRademacher N h0N := by
  subst hN
  rw [wordRademacher, dite_eq_right hz]
end SIC
end

section
namespace SIC
open ModularGroup
open scoped MatrixGroups
lemma rademacherInvariant_of_lowerLeft_eq_zero (M : SL(2, ℤ)) (hz : M 1 0 = 0)
    (ha : 0 < M 0 0) :
    rademacherInvariant M = (M 0 1 : ℚ) ∧ M 0 0 + M 1 1 = 2 := by
  have hdet : (M : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := M.2
  rw [Matrix.det_fin_two, hz, mul_zero, sub_zero] at hdet
  have h00 : M 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
    · exact h
    · omega
  have h11 : M 1 1 = 1 := by rw [h00] at hdet; omega
  refine ⟨?_, by omega⟩
  rw [rademacherInvariant]
  simp [hz, h11]
theorem rademacherInvariant_hjStep (M : SL(2, ℤ))
    (hγ : 0 < M 1 0) :
    rademacherInvariant M =
      ((hjStep M).1 : ℚ) - 3 + rademacherInvariant (hjStep M).2 +
        3 * (Int.sign ((hjStep M).2 0 0 + (hjStep M).2 1 1) : ℚ) -
        3 * (Int.sign (M 0 0 + M 1 1) : ℚ) := by
  obtain ⟨N, hNe⟩ : ∃ N : SL(2, ℤ), (hjStep M).2 = N := ⟨_, rfl⟩
  have hγ0 : M 1 0 ≠ 0 := hγ.ne'
  have hN00 : N 0 0 = M 1 0 := by rw [← hNe]; exact (hjStep_snd_entries M).1
  have hN01 : N 0 1 = M 1 1 := by rw [← hNe]; exact hjStep_snd_topRight M
  have hN10 : N 1 0 = (hjStep M).1 * M 1 0 - M 0 0 := by
    rw [← hNe]; exact (hjStep_snd_entries M).2
  have hc0 : 0 ≤ N 1 0 := by rw [← hNe, hjStep_snd_lowerLeft]; exact Int.emod_nonneg _ hγ0
  have hdetN : M 1 0 * N 1 1 - M 1 1 * N 1 0 = 1 := by
    have h : (N : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := N.2
    rw [Matrix.det_fin_two, hN00, hN01] at h
    exact h
  have hsignγ : Int.sign (M 1 0 * (M 0 0 + M 1 1)) = Int.sign (M 0 0 + M 1 1) := by
    rw [Int.sign_mul, Int.sign_eq_one_of_pos hγ, one_mul]
  rw [hNe, rademacherInvariant_of_lowerLeft_ne_zero M hγ0, hsignγ,
    Int.sign_eq_one_of_pos hγ]
  rcases eq_or_lt_of_le hc0 with hc | hc
  ·
    have hc' : N 1 0 = 0 := hc.symm
    have hγ1 : M 1 0 = 1 := by
      rw [hc', mul_zero, sub_zero] at hdetN
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdetN with h | h
      · exact h
      · omega
    have h11 : N 1 1 = 1 := by rw [hγ1, one_mul, hc', mul_zero, sub_zero] at hdetN; exact hdetN
    have haα : (hjStep M).1 = M 0 0 := by rw [hγ1, mul_one] at hN10; omega
    obtain ⟨hΨN, _⟩ :=
      rademacherInvariant_of_lowerLeft_eq_zero N hc' (by rw [hN00, hγ1]; norm_num)
    have hs : dedekindSum (M 0 0) (M 1 0) = 0 := by
      rw [hγ1]
      simp [dedekindSum]
    rw [hΨN, hs, hN00, hN01, h11, hγ1, haα]
    norm_num [Int.sign]
    ring
  ·
    have hc0' : N 1 0 ≠ 0 := hc.ne'
    have hcop : IsCoprime (N 1 0) (M 1 0) := ⟨-(M 1 1), N 1 1, by linarith [hdetN]⟩
    have hsα : dedekindSum (M 0 0) (M 1 0) = -dedekindSum (N 1 0) (M 1 0) := by
      have hαeq : M 0 0 = -(N 1 0) + (hjStep M).1 * M 1 0 := by omega
      rw [hαeq, dedekindSum_add_mul_right, dedekindSum_neg_left]
    have hsignc : Int.sign (N 1 0 * (N 0 0 + N 1 1)) = Int.sign (N 0 0 + N 1 1) := by
      rw [Int.sign_mul, Int.sign_eq_one_of_pos hc, one_mul]
    rw [rademacherInvariant_of_lowerLeft_ne_zero N hc0', hsignc,
      Int.sign_eq_one_of_pos hc, hsα, hN00]
    have hγQ : ((M 1 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hγ0
    have hcQ : ((N 1 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0'
    have hdetQ : ((M 1 0 : ℤ) : ℚ) * ((N 1 1 : ℤ) : ℚ) -
        ((M 1 1 : ℤ) : ℚ) * ((N 1 0 : ℤ) : ℚ) = 1 := by
      exact_mod_cast congrArg (fun t : ℤ => (t : ℚ)) hdetN
    have haQ : ((M 0 0 : ℤ) : ℚ) =
        (((hjStep M).1 : ℤ) : ℚ) * ((M 1 0 : ℤ) : ℚ) - ((N 1 0 : ℤ) : ℚ) := by
      have h : M 0 0 = (hjStep M).1 * M 1 0 - N 1 0 := by omega
      exact_mod_cast congrArg (fun t : ℤ => (t : ℚ)) h
    have hrecip' := dedekindSum_reciprocity_mul hc hγ hcop
    push_cast at haQ hdetQ hrecip' ⊢
    rw [haQ]
    field_simp
    linear_combination hrecip' - hdetQ
private lemma rademacherInvariant_eq_wordRademacher_aux :
    ∀ (n : ℕ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0), (M 1 0).toNat ≤ n → (M 1 0 = 0 → 0 < M 0 0) →
      rademacherInvariant M =
        (wordRademacher M h0 : ℚ) + 3 - 3 * (Int.sign (M 0 0 + M 1 1) : ℚ) := by
  intro n
  induction n with
  | zero =>
      intro M h0 hn hterm
      have hz : M 1 0 = 0 := by omega
      obtain ⟨hΨ, htr⟩ := rademacherInvariant_of_lowerLeft_eq_zero M hz (hterm hz)
      rw [hΨ, wordRademacher_of_lowerLeft_eq_zero M h0 hz, htr]
      norm_num [Int.sign]
  | succ n ih =>
      intro M h0 hn hterm
      rcases eq_or_ne (M 1 0) 0 with hz | hz
      · obtain ⟨hΨ, htr⟩ := rademacherInvariant_of_lowerLeft_eq_zero M hz (hterm hz)
        rw [hΨ, wordRademacher_of_lowerLeft_eq_zero M h0 hz, htr]
        norm_num [Int.sign]
      have hγ : 0 < M 1 0 := h0.lt_of_ne (Ne.symm hz)
      obtain ⟨N, hNe⟩ : ∃ N : SL(2, ℤ), (hjStep M).2 = N := ⟨_, rfl⟩
      have h0N : 0 ≤ N 1 0 := by
        rw [← hNe, hjStep_snd_lowerLeft]; exact Int.emod_nonneg _ hγ.ne'
      have hltN : N 1 0 < M 1 0 := by
        rw [← hNe, hjStep_snd_lowerLeft]; exact Int.emod_lt_of_pos _ hγ
      have hmeas : (N 1 0).toNat ≤ n := by omega
      have htermN : N 1 0 = 0 → 0 < N 0 0 := by
        intro _
        rw [← hNe, (hjStep_snd_entries M).1]; exact hγ
      have hstep := rademacherInvariant_hjStep M hγ
      rw [hNe] at hstep
      rw [hstep, ih N h0N hmeas htermN, wordRademacher_step h0 hz hNe h0N]
      push_cast
      ring
theorem rademacherInvariant_eq_wordRademacher_add (M : SL(2, ℤ))
    (h0 : 0 ≤ M 1 0) (hterm : M 1 0 = 0 → 0 < M 0 0) :
    rademacherInvariant M =
      (wordRademacher M h0 : ℚ) + 3 - 3 * (Int.sign (M 0 0 + M 1 1) : ℚ) :=
  rademacherInvariant_eq_wordRademacher_aux (M 1 0).toNat M h0 le_rfl hterm
theorem wordRademacher_eq_rademacherInvariant (M : SL(2, ℤ))
    (h0 : 0 ≤ M 1 0) (hterm : M 1 0 = 0 → 0 < M 0 0) (htr : 0 < M 0 0 + M 1 1) :
    (wordRademacher M h0 : ℚ) = rademacherInvariant M := by
  rw [rademacherInvariant_eq_wordRademacher_add M h0 hterm, Int.sign_eq_one_of_pos htr]
  norm_num
end SIC
end
