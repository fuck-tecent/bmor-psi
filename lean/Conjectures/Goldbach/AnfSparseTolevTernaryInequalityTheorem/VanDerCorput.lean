import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TolevTernary.VdC

open scoped BigOperators
open Real

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma e_int_mul (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_sub_int (x : ℝ) (k : ℤ) : e (x - k) = e x := by
  rw [sub_eq_add_neg, e_add]
  have h : e (-(k : ℝ)) = 1 := by
    have := e_int_mul (-k)
    simpa using this
  rw [h, mul_one]

/-! ### Part 1: Weyl–van der Corput Cauchy–Schwarz differencing inequality -/

lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs

lemma weyl_vdc_ineq_re (A B H : ℕ) (hH : 1 ≤ H) (z : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Ioc A B, z n‖ ^ 2 ≤
      (((B - A + H : ℕ) : ℝ) / (H : ℝ)) *
        ((∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2) +
          2 * ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
            (∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)).re) := by
  classical
  set w : ℕ → ℂ := fun n => if n ∈ Finset.Ioc A B then z n else 0
  set S : ℂ := ∑ n ∈ Finset.Ioc A B, z n
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  -- Express H * S as sum over m in Ioc A (B + H) of sum over h in range H of w (m - h)
  have hshift : ∀ h ∈ Finset.range H,
      ∑ m ∈ Finset.Ioc A (B + H), w (m - h) = S := by
    intro h hh
    rw [Finset.mem_range] at hh
    have hsub : Finset.Ioc A B ⊆ (Finset.Ioc A (B + H)).image (fun m => m - h) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      refine Finset.mem_image.mpr ⟨n + h, ?_, Nat.add_sub_cancel n h⟩
      rw [Finset.mem_Ioc]
      omega
    have heq : ∑ m ∈ Finset.Ioc A (B + H), w (m - h) =
        ∑ m ∈ (Finset.Ioc A (B + H)).filter (fun m => m - h ∈ Finset.Ioc A B), z (m - h) := by
      rw [← Finset.sum_filter_of_ne (p := fun m => m - h ∈ Finset.Ioc A B)]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_filter] at hm
        dsimp only [w]
        exact ite_eq_left_iff.mpr fun hn => absurd hm.2 hn
      · intro m _ hne
        dsimp only [w] at hne
        by_contra hnot
        exact hne (ite_eq_right_iff.mpr fun hh' => absurd hh' hnot)
    rw [heq]
    refine Finset.sum_bij (fun m _ => m - h) ?_ ?_ ?_ ?_
    · intro m hm; exact (Finset.mem_filter.mp hm).2
    · intro m₁ hm₁ m₂ hm₂ heq_m
      rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc] at hm₁ hm₂
      omega
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      refine ⟨n + h, ?_, Nat.add_sub_cancel n h⟩
      rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc]
      omega
    · intro m _; rfl
  have hHS : (H : ℂ) * S = ∑ m ∈ Finset.Ioc A (B + H), ∑ h ∈ Finset.range H, w (m - h) := by
    rw [Finset.sum_comm]
    have h1 : ∑ h ∈ Finset.range H, ∑ m ∈ Finset.Ioc A (B + H), w (m - h) =
        ∑ _h ∈ Finset.range H, S := Finset.sum_congr rfl hshift
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hCS : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      ((B - A + H : ℕ) : ℝ) * ∑ m ∈ Finset.Ioc A (B + H), ‖∑ h ∈ Finset.range H, w (m - h)‖ ^ 2 := by
    have hnorm : ‖(H : ℂ) * S‖ ^ 2 = (H : ℝ) ^ 2 * ‖S‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [← hnorm, hHS]
    have hcard : (Finset.Ioc A (B + H)).card ≤ B - A + H := by
      rw [Nat.card_Ioc]; omega
    calc ‖∑ m ∈ Finset.Ioc A (B + H), ∑ h ∈ Finset.range H, w (m - h)‖ ^ 2
        ≤ ((Finset.Ioc A (B + H)).card : ℝ) *
            ∑ m ∈ Finset.Ioc A (B + H), ‖∑ h ∈ Finset.range H, w (m - h)‖ ^ 2 :=
          norm_sum_sq_le_card_mul_sum_norm_sq _ _
      _ ≤ ((B - A + H : ℕ) : ℝ) *
            ∑ m ∈ Finset.Ioc A (B + H), ‖∑ h ∈ Finset.range H, w (m - h)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Expand the inner L^2 sum via Complex.mul_conj
  have hexpand : ∑ m ∈ Finset.Ioc A (B + H), ‖∑ h ∈ Finset.range H, w (m - h)‖ ^ 2 =
      (H : ℝ) * (∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) *
          (∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)).re := by
    have hcomplex : ((∑ m ∈ Finset.Ioc A (B + H), ‖∑ h ∈ Finset.range H, w (m - h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          ∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₂)) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ m ∈ Finset.Ioc A (B + H),
          ((‖∑ h ∈ Finset.range H, w (m - h)‖ ^ 2 : ℝ) : ℂ) =
            ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, w (m - h₁) * star (w (m - h₂)) := by
        intro m _
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← RCLike.star_def, star_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
    have hinner_eq : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H,
        (h₁ = h₂ → ∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₂)) =
          ((∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2 : ℝ) : ℂ)) ∧
        (h₁ < h₂ → ∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₂)) =
          ∑ n ∈ Finset.Ioc A (B - (h₂ - h₁)), z (n + (h₂ - h₁)) * star (z n)) ∧
        (h₂ < h₁ → ∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₂)) =
          star (∑ n ∈ Finset.Ioc A (B - (h₁ - h₂)), z (n + (h₁ - h₂)) * star (z n))) := by
      intro h₁ hh₁ h₂ hh₂
      rw [Finset.mem_range] at hh₁ hh₂
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        have h1 : ∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₁)) =
            ∑ m ∈ (Finset.Ioc A (B + H)).filter (fun m => m - h₁ ∈ Finset.Ioc A B),
              ((‖z (m - h₁)‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.sum_filter_of_ne (p := fun m => m - h₁ ∈ Finset.Ioc A B)]
          · refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_filter] at hm
            dsimp only [w]
            rw [ite_eq_left_iff.mpr fun hn => absurd hm.2 hn, RCLike.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
          · intro m _ hne
            dsimp only [w] at hne
            by_contra hnot
            rw [ite_eq_right_iff.mpr fun hh' => absurd hh' hnot, zero_mul] at hne
            exact hne rfl
        rw [h1, Complex.ofReal_sum]
        refine Finset.sum_bij (fun m _ => m - h₁) ?_ ?_ ?_ ?_
        · intro m hm; exact (Finset.mem_filter.mp hm).2
        · intro m₁ hm₁ m₂ hm₂ heqm
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc] at hm₁ hm₂
          omega
        · intro n hn
          rw [Finset.mem_Ioc] at hn
          refine ⟨n + h₁, ?_, Nat.add_sub_cancel n h₁⟩
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc]
          omega
        · intro m _; rfl
      · intro hlt
        set d := h₂ - h₁
        have h1 : ∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₂)) =
            ∑ m ∈ (Finset.Ioc A (B + H)).filter (fun m => m - h₁ ∈ Finset.Ioc A B ∧ m - h₂ ∈ Finset.Ioc A B),
              z (m - h₁) * star (z (m - h₂)) := by
          rw [← Finset.sum_filter_of_ne (p := fun m => m - h₁ ∈ Finset.Ioc A B ∧ m - h₂ ∈ Finset.Ioc A B)]
          · refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_filter] at hm
            dsimp only [w]
            rw [ite_eq_left_iff.mpr fun hn => absurd hm.2.1 hn,
              ite_eq_left_iff.mpr fun hn => absurd hm.2.2 hn]
          · intro m _ hne
            dsimp only [w] at hne
            by_contra hnot
            by_cases h1m : m - h₁ ∈ Finset.Ioc A B
            · have h2m : m - h₂ ∉ Finset.Ioc A B := fun h2' => hnot ⟨h1m, h2'⟩
              rw [ite_eq_right_iff.mpr fun hh' => absurd hh' h2m, star_zero, mul_zero] at hne
              exact hne rfl
            · rw [ite_eq_right_iff.mpr fun hh' => absurd hh' h1m, zero_mul] at hne
              exact hne rfl
        rw [h1]
        refine Finset.sum_bij (fun m _ => m - h₂) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc] at hm
          rw [Finset.mem_Ioc]; omega
        · intro m₁ hm₁ m₂ hm₂ heqm
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc] at hm₁ hm₂
          omega
        · intro n hn
          rw [Finset.mem_Ioc] at hn
          refine ⟨n + h₂, ?_, Nat.add_sub_cancel n h₂⟩
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc]
          omega
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc] at hm
          have hsub : m - h₁ = (m - h₂) + d := by omega
          rw [hsub]
      · intro hlt
        set d := h₁ - h₂
        have h1 : ∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₂)) =
            star (∑ m ∈ Finset.Ioc A (B + H), w (m - h₂) * star (w (m - h₁))) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [star_mul, star_star, mul_comm]
        rw [h1]
        congr 1
        have h2 : ∑ m ∈ Finset.Ioc A (B + H), w (m - h₂) * star (w (m - h₁)) =
            ∑ m ∈ (Finset.Ioc A (B + H)).filter (fun m => m - h₂ ∈ Finset.Ioc A B ∧ m - h₁ ∈ Finset.Ioc A B),
              z (m - h₂) * star (z (m - h₁)) := by
          rw [← Finset.sum_filter_of_ne (p := fun m => m - h₂ ∈ Finset.Ioc A B ∧ m - h₁ ∈ Finset.Ioc A B)]
          · refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_filter] at hm
            dsimp only [w]
            rw [ite_eq_left_iff.mpr fun hn => absurd hm.2.1 hn,
              ite_eq_left_iff.mpr fun hn => absurd hm.2.2 hn]
          · intro m _ hne
            dsimp only [w] at hne
            by_contra hnot
            by_cases h2m : m - h₂ ∈ Finset.Ioc A B
            · have h1m : m - h₁ ∉ Finset.Ioc A B := fun h1' => hnot ⟨h2m, h1'⟩
              rw [ite_eq_right_iff.mpr fun hh' => absurd hh' h1m, star_zero, mul_zero] at hne
              exact hne rfl
            · rw [ite_eq_right_iff.mpr fun hh' => absurd hh' h2m, zero_mul] at hne
              exact hne rfl
        rw [h2]
        refine Finset.sum_bij (fun m _ => m - h₁) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc] at hm
          rw [Finset.mem_Ioc]; omega
        · intro m₁ hm₁ m₂ hm₂ heqm
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc] at hm₁ hm₂
          omega
        · intro n hn
          rw [Finset.mem_Ioc] at hn
          refine ⟨n + h₁, ?_, Nat.add_sub_cancel n h₁⟩
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc]
          omega
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc] at hm
          have hsub : m - h₂ = (m - h₁) + d := by omega
          rw [hsub]
    -- Take real parts and bound each (h₁, h₂) pair
    have hre : ∑ m ∈ Finset.Ioc A (B + H), ‖∑ h ∈ Finset.range H, w (m - h)‖ ^ 2 =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          (∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₂))).re := by
      have h := congr_arg Complex.re hcomplex
      rw [Complex.ofReal_re, Complex.re_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Complex.re_sum]
    rw [hre]
    set D : ℝ := ∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2
    set G : ℕ → ℝ := fun h => (∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)).re
    have hpair : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H,
        (∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₂))).re =
          if h₁ = h₂ then D else if h₁ < h₂ then G (h₂ - h₁) else G (h₁ - h₂) := by
      intro h₁ hh₁ h₂ hh₂
      obtain ⟨heq, hlt, hgt⟩ := hinner_eq h₁ hh₁ h₂ hh₂
      by_cases h12 : h₁ = h₂
      · rw [ite_eq_left_iff.mpr fun h => absurd h12 h, heq h12, Complex.ofReal_re]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h12]
        by_cases hlt12 : h₁ < h₂
        · rw [ite_eq_left_iff.mpr fun h => absurd hlt12 h, hlt hlt12]
        · have hgt12 : h₂ < h₁ := by omega
          rw [ite_eq_right_iff.mpr fun h => absurd h hlt12, hgt hgt12, RCLike.star_def, Complex.conj_re]
          rfl
    have hlt_sum : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂), G (h₂ - h₁) =
        ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) * G h := by
      rw [← Finset.sum_sigma (Finset.range H) (fun h₁ => (Finset.range H).filter (fun h₂ => h₁ < h₂))
        (fun p => G (p.2 - p.1))]
      have hrhs : ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) * G h =
          ∑ q ∈ (Finset.Ico 1 H).sigma (fun h => Finset.range (H - h)), G q.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun h _ => ?_
        dsimp only
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hrhs]
      refine Finset.sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]; dsimp only; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
        have h1 : p₁.2 - p₁.1 = p₂.2 - p₂.1 := congr_arg Sigma.fst heq
        have h2 : p₁.1 = p₂.1 := by
          have := congr_arg Sigma.snd heq
          simpa using this
        have h3 : p₁.2 = p₂.2 := by omega
        exact Sigma.ext h2 (heq_of_eq h3)
      · intro q hq
        rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hq
        refine ⟨⟨q.2, q.2 + q.1⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range]; dsimp only; omega
        · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
      · intro p _; rfl
    have hgt_sum : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₂ < h₁), G (h₁ - h₂) =
        ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) * G h := by
      rw [← Finset.sum_sigma (Finset.range H) (fun h₁ => (Finset.range H).filter (fun h₂ => h₂ < h₁))
        (fun p => G (p.1 - p.2))]
      have hrhs : ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) * G h =
          ∑ q ∈ (Finset.Ico 1 H).sigma (fun h => Finset.range (H - h)), G q.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun h _ => ?_
        dsimp only
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hrhs]
      refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]; dsimp only; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
        have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congr_arg Sigma.fst heq
        have h2 : p₁.2 = p₂.2 := by
          have := congr_arg Sigma.snd heq
          simpa using this
        have h3 : p₁.1 = p₂.1 := by omega
        exact Sigma.ext h3 (heq_of_eq h2)
      · intro q hq
        rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hq
        refine ⟨⟨q.2 + q.1, q.2⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range]; dsimp only; omega
        · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
      · intro p _; rfl
    calc ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            (∑ m ∈ Finset.Ioc A (B + H), w (m - h₁) * star (w (m - h₂))).re
        = ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            (if h₁ = h₂ then D else if h₁ < h₂ then G (h₂ - h₁) else G (h₁ - h₂)) :=
          Finset.sum_congr rfl fun h₁ hh₁ => Finset.sum_congr rfl fun h₂ hh₂ => hpair h₁ hh₁ h₂ hh₂
      _ = ∑ h₁ ∈ Finset.range H,
            (D + (∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂), G (h₂ - h₁)) +
              (∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₂ < h₁), G (h₁ - h₂))) := by
          refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range H) (fun h₂ => h₁ = h₂)]
          have hdiag : ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ = h₂),
              (if h₁ = h₂ then D else if h₁ < h₂ then G (h₂ - h₁) else G (h₁ - h₂)) = D := by
            rw [Finset.sum_eq_single h₁]
            · simp
            · intro b hb hne; rw [Finset.mem_filter] at hb; exact absurd hb.2.symm hne
            · intro hnot; exfalso; apply hnot; rw [Finset.mem_filter]; exact ⟨hh₁, rfl⟩
          rw [hdiag]
          rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range H).filter (fun h₂ => ¬ h₁ = h₂))
            (fun h₂ => h₁ < h₂)]
          have hlt_eq : ((Finset.range H).filter (fun h₂ => ¬ h₁ = h₂)).filter (fun h₂ => h₁ < h₂) =
              (Finset.range H).filter (fun h₂ => h₁ < h₂) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro h <;> omega
          have hgt_eq : ((Finset.range H).filter (fun h₂ => ¬ h₁ = h₂)).filter (fun h₂ => ¬ h₁ < h₂) =
              (Finset.range H).filter (fun h₂ => h₂ < h₁) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro h <;> omega
          rw [hlt_eq, hgt_eq, ← add_assoc]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
            rw [Finset.mem_filter] at hh₂
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h => absurd hh₂.2 h)]
          · refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
            rw [Finset.mem_filter] at hh₂
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      _ = (H : ℝ) * D + 2 * ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) * G h := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, hlt_sum, hgt_sum]
          ring
  have hcomb : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      ((B - A + H : ℕ) : ℝ) * ((H : ℝ) * (∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) *
          (∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)).re) := by
    rw [hexpand] at hCS; exact hCS
  have hrew : (H : ℝ) * (∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2) +
      2 * ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) *
        (∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)).re =
      (H : ℝ) * ((∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
          (∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)).re) := by
    rw [mul_add, ← mul_assoc, mul_comm (H : ℝ) 2, mul_assoc]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    field_simp [hHpos.ne']
  rw [hrew] at hcomb
  rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
  nlinarith

lemma weyl_vdc_ineq (A B H : ℕ) (hH : 1 ≤ H) (z : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Ioc A B, z n‖ ^ 2 ≤
      (((B - A + H : ℕ) : ℝ) / (H : ℝ)) *
        ((∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2) +
          2 * ∑ h ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)‖) := by
  have hre := weyl_vdc_ineq_re A B H hH z
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hle : ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
      (∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)).re ≤
      ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)‖ := by
    refine Finset.sum_le_sum fun h hh => ?_
    rw [Finset.mem_Ico] at hh
    have hw_nn : 0 ≤ ((H - h : ℕ) : ℝ) / (H : ℝ) := by positivity
    have hw_le : ((H - h : ℕ) : ℝ) / (H : ℝ) ≤ 1 := by
      rw [div_le_one hHpos]; exact_mod_cast Nat.sub_le H h
    calc (((H - h : ℕ) : ℝ) / (H : ℝ)) * (∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)).re
        ≤ (((H - h : ℕ) : ℝ) / (H : ℝ)) * ‖∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hw_nn
      _ ≤ 1 * ‖∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)‖ :=
          mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
      _ = ‖∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)‖ := one_mul _
  calc ‖∑ n ∈ Finset.Ioc A B, z n‖ ^ 2
      ≤ (((B - A + H : ℕ) : ℝ) / (H : ℝ)) * ((∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2) +
          2 * ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
            (∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)).re) := hre
    _ ≤ (((B - A + H : ℕ) : ℝ) / (H : ℝ)) * ((∑ n ∈ Finset.Ioc A B, ‖z n‖ ^ 2) +
          2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ioc A (B - h), z (n + h) * star (z n)‖) := by
        gcongr

/-! ### Part 2: Kusmin–Landau and van der Corput 2nd derivative test -/

lemma sin_pi_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) : 0 < Real.sin (Real.pi * δ) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

lemma two_mul_le_sin_pi {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    2 * δ ≤ Real.sin (Real.pi * δ) := by
  have h := Real.mul_le_sin (x := Real.pi * δ) (by positivity) (by nlinarith [Real.pi_pos])
  have hrew : 2 / Real.pi * (Real.pi * δ) = 2 * δ := by
    field_simp [Real.pi_ne_zero]
  rwa [hrew] at h

lemma inv_e_sub_one_eq {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) :
    (e δ - 1)⁻¹ = (-1 / 2 : ℂ) - Complex.I * (((Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) : ℝ) / 2 : ℝ) : ℂ) := by
  have hsin_pos : 0 < Real.sin (Real.pi * δ) := sin_pi_pos h0 h1
  have hsin_ne : (Real.sin (Real.pi * δ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hfactor : e δ - 1 = Complex.exp ((Real.pi * δ : ℝ) * Complex.I) *
      (2 * Complex.I * (Real.sin (Real.pi * δ) : ℂ)) := by
    unfold e
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    have h2 : ((2 * Real.pi * δ : ℝ) : ℂ) = 2 * ((Real.pi * δ : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.cos_two_mul, Complex.sin_two_mul, Complex.ofReal_sin]
    have hsc := Complex.sin_sq_add_cos_sq ((Real.pi * δ : ℝ) : ℂ)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 2 * hsc - 2 * Complex.sin ((Real.pi * δ : ℝ) : ℂ) ^ 2 * hI2
  have hne : e δ - 1 ≠ 0 := by
    rw [hfactor]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin_ne)
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [hfactor, Complex.exp_mul_I]
  push_cast
  have hsin_ne' : Complex.sin (↑Real.pi * ↑δ) ≠ 0 := by
    simpa [Complex.ofReal_sin] using hsin_ne
  field_simp [hsin_ne']
  have hsc := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * (δ : ℂ))
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  linear_combination (-Complex.cos ((Real.pi : ℂ) * (δ : ℂ)) ^ 2 - Complex.sin ((Real.pi : ℂ) * (δ : ℂ)) ^ 2) * hI2
    - Complex.cos ((Real.pi : ℂ) * (δ : ℂ)) * Complex.sin ((Real.pi : ℂ) * (δ : ℂ)) * hI3
    + hsc

lemma norm_inv_e_sub_one_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) :
    ‖(e δ - 1)⁻¹‖ ≤ 1 / (4 * δ) := by
  have hsin_pos : 0 < Real.sin (Real.pi * δ) := sin_pi_pos h0 h1
  have hfactor : e δ - 1 = Complex.exp ((Real.pi * δ : ℝ) * Complex.I) *
      (2 * Complex.I * (Real.sin (Real.pi * δ) : ℂ)) := by
    unfold e
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    have h2 : ((2 * Real.pi * δ : ℝ) : ℂ) = 2 * ((Real.pi * δ : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.cos_two_mul, Complex.sin_two_mul, Complex.ofReal_sin]
    have hsc := Complex.sin_sq_add_cos_sq ((Real.pi * δ : ℝ) : ℂ)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 2 * hsc - 2 * Complex.sin ((Real.pi * δ : ℝ) : ℂ) ^ 2 * hI2
  rw [norm_inv, hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hsin_pos, inv_eq_one_div]
  have h2δ := two_mul_le_sin_pi h0.le h1
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

lemma cot_pi_antitone {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1 / 2) :
    Real.cos (Real.pi * δ₂) / Real.sin (Real.pi * δ₂) ≤
      Real.cos (Real.pi * δ₁) / Real.sin (Real.pi * δ₁) := by
  have hsin1 : 0 < Real.sin (Real.pi * δ₁) := sin_pi_pos h0 (h12.trans h2)
  have hsin2 : 0 < Real.sin (Real.pi * δ₂) := sin_pi_pos (lt_of_lt_of_le h0 h12) h2
  have hcos2 : 0 ≤ Real.cos (Real.pi * δ₂) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_le : Real.cos (Real.pi * δ₂) ≤ Real.cos (Real.pi * δ₁) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (mul_le_mul_of_nonneg_left h12 Real.pi_pos.le)
  have hsin_le : Real.sin (Real.pi * δ₁) ≤ Real.sin (Real.pi * δ₂) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (mul_le_mul_of_nonneg_left h12 Real.pi_pos.le)
  calc Real.cos (Real.pi * δ₂) / Real.sin (Real.pi * δ₂)
      ≤ Real.cos (Real.pi * δ₂) / Real.sin (Real.pi * δ₁) :=
        div_le_div_of_nonneg_left hcos2 hsin1 hsin_le
    _ ≤ Real.cos (Real.pi * δ₁) / Real.sin (Real.pi * δ₁) :=
        div_le_div_of_nonneg_right hcos_le hsin1.le

lemma kusmin_landau {A B : ℕ} {f : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hlo : ∀ n ∈ Finset.Ioc A (B - 1), lam ≤ f (n + 1) - f n)
    (hhi : ∀ n ∈ Finset.Ioc A (B - 1), f (n + 1) - f n ≤ 1 / 2)
    (hmono : ∀ n ∈ Finset.Ioc A (B - 2), f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) :
    ‖∑ n ∈ Finset.Ioc A B, e (f n)‖ ≤ 1 + 1 / lam := by
  by_cases hAB : B ≤ A + 1
  · have hcard : (Finset.Ioc A B).card ≤ 1 := by rw [Nat.card_Ioc]; omega
    calc ‖∑ n ∈ Finset.Ioc A B, e (f n)‖
        ≤ ∑ n ∈ Finset.Ioc A B, ‖e (f n)‖ := norm_sum_le _ _
      _ = ((Finset.Ioc A B).card : ℝ) := by simp [norm_e]
      _ ≤ 1 := by exact_mod_cast hcard
      _ ≤ 1 + 1 / lam := le_add_of_nonneg_right (by positivity)
  · have hAB2 : A + 1 < B := by omega
    -- Peel off the last term n = B
    have hsplit_B : Finset.Ioc A B = insert B (Finset.Ioc A (B - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hB_not : B ∉ Finset.Ioc A (B - 1) := by simp only [Finset.mem_Ioc]; omega
    rw [hsplit_B, Finset.sum_insert hB_not]
    set g : ℕ → ℂ := fun n => (e (f (n + 1) - f n) - 1)⁻¹
    have hterm : ∀ n ∈ Finset.Ioc A (B - 1),
        e (f n) = (e (f (n + 1)) - e (f n)) * g n := by
      intro n hn
      have h0 : 0 < f (n + 1) - f n := lt_of_lt_of_le hlam (hlo n hn)
      have h1 : f (n + 1) - f n ≤ 1 / 2 := hhi n hn
      have hne : e (f (n + 1) - f n) - 1 ≠ 0 := by
        intro h0'
        have hinv := norm_inv_e_sub_one_le h0 h1
        rw [h0', inv_zero, norm_zero] at hinv
        have hpos : 0 < 1 / (4 * (f (n + 1) - f n)) := by positivity
        -- Use sin_pi_pos directly:
        have hsin : 0 < Real.sin (Real.pi * (f (n + 1) - f n)) := sin_pi_pos h0 h1
        have hval := inv_e_sub_one_eq h0 h1
        -- Simpler: e(δ) = 1 implies cos(2πδ) = 1 and sin(2πδ) = 0, contradicting 0 < 2πδ ≤ π
        have he1 : e (f (n + 1) - f n) = 1 := sub_eq_zero.mp h0'
        have him := congr_arg Complex.im he1
        unfold e at him
        rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
        have hpos2 : 0 < 2 * Real.pi * (f (n + 1) - f n) := by positivity
        rcases eq_or_lt_of_le h1 with heq_half | hlt_half
        · have hre := congr_arg Complex.re he1
          unfold e at hre
          rw [heq_half, Complex.exp_ofReal_mul_I_re, Complex.one_re,
            show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi] at hre
          linarith
        · have hsin_pos2 : 0 < Real.sin (2 * Real.pi * (f (n + 1) - f n)) :=
            Real.sin_pos_of_pos_of_lt_pi hpos2 (by nlinarith [Real.pi_pos])
          linarith
      have he_sub : e (f (n + 1)) - e (f n) = e (f n) * (e (f (n + 1) - f n) - 1) := by
        have hadd : f (n + 1) = f n + (f (n + 1) - f n) := by ring
        conv_lhs => rw [hadd, e_add]
        ring
      dsimp only [g]
      rw [he_sub, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    -- Summation by parts on ∑_{n ∈ Ioc A (B - 1)} (e(f(n+1)) - e(f n)) * g n
    have hsum_parts : ∑ n ∈ Finset.Ioc A (B - 1), e (f n) =
        e (f B) * g (B - 1) - e (f (A + 1)) * g (A + 1) +
          ∑ n ∈ Finset.Ioc A (B - 2), e (f (n + 1)) * (g n - g (n + 1)) := by
      rw [Finset.sum_congr rfl hterm]
      -- Direct induction on M = B - 1 > A
      have htel : ∀ M : ℕ, A < M →
          ∑ n ∈ Finset.Ioc A M, (e (f (n + 1)) - e (f n)) * g n =
            e (f (M + 1)) * g M - e (f (A + 1)) * g (A + 1) +
              ∑ n ∈ Finset.Ioc A (M - 1), e (f (n + 1)) * (g n - g (n + 1)) := by
        intro M
        induction M with
        | zero => intro h; omega
        | succ k ih =>
          intro hAk
          by_cases hAk' : A < k
          · have h1 : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have h2 : Finset.Ioc A k = insert k (Finset.Ioc A (k - 1)) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [h1, Finset.sum_insert (by simp), ih hAk', Nat.add_sub_cancel,
              h2, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
            ring
          · have hkeq : k = A := by omega
            rw [hkeq]
            have h1 : Finset.Ioc A (A + 1) = {A + 1} := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
            rw [h1, Finset.sum_singleton, Nat.add_sub_cancel, Finset.Ioc_self, Finset.sum_empty]
            ring
      have hres := htel (B - 1) (by omega)
      have hB1 : B - 1 + 1 = B := by omega
      have hB2 : B - 1 - 1 = B - 2 := by omega
      rwa [hB1, hB2] at hres
    -- Bound the telescoping sum of ‖g n - g (n + 1)‖
    set cotVal : ℕ → ℝ := fun n =>
      Real.cos (Real.pi * (f (n + 1) - f n)) / Real.sin (Real.pi * (f (n + 1) - f n))
    have hdiff_norm : ∀ n ∈ Finset.Ioc A (B - 2),
        ‖g n - g (n + 1)‖ = (cotVal n - cotVal (n + 1)) / 2 := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn1 : n ∈ Finset.Ioc A (B - 1) := by rw [Finset.mem_Ioc]; omega
      have hn2 : n + 1 ∈ Finset.Ioc A (B - 1) := by rw [Finset.mem_Ioc]; omega
      have hg1 := inv_e_sub_one_eq (lt_of_lt_of_le hlam (hlo n hn1)) (hhi n hn1)
      have hg2 := inv_e_sub_one_eq (lt_of_lt_of_le hlam (hlo (n + 1) hn2)) (hhi (n + 1) hn2)
      have hsub : g n - g (n + 1) =
          Complex.I * (((cotVal (n + 1) - cotVal n) / 2 : ℝ) : ℂ) := by
        dsimp only [g, cotVal]
        rw [hg1, hg2]
        push_cast
        ring
      rw [hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hanti : cotVal (n + 1) ≤ cotVal n :=
        cot_pi_antitone (lt_of_lt_of_le hlam (hlo n hn1)) (hmono n (by rw [Finset.mem_Ioc]; omega)) (hhi (n + 1) hn2)
      rw [abs_of_nonpos (by linarith)]
      ring
    have hsum_tel : ∑ n ∈ Finset.Ioc A (B - 2), ‖g n - g (n + 1)‖ ≤ 1 / (4 * lam) := by
      rw [Finset.sum_congr rfl hdiff_norm]
      by_cases hAB3 : B - 2 ≤ A
      · have hemp : Finset.Ioc A (B - 2) = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        positivity
      · have htel_cot : ∀ M : ℕ, A < M →
            ∑ n ∈ Finset.Ioc A M, (cotVal n - cotVal (n + 1)) / 2 =
              (cotVal (A + 1) - cotVal (M + 1)) / 2 := by
          intro M
          induction M with
          | zero => intro h; omega
          | succ k ih =>
            intro hAk
            by_cases hAk' : A < k
            · have h1 : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [h1, Finset.sum_insert (by simp), ih hAk']
              ring
            · have hkeq : k = A := by omega
              rw [hkeq]
              have h1 : Finset.Ioc A (A + 1) = {A + 1} := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
              rw [h1, Finset.sum_singleton]
        rw [htel_cot (B - 2) (by omega)]
        have hB1 : B - 2 + 1 = B - 1 := by omega
        rw [hB1]
        have hcot_nonneg : 0 ≤ cotVal (B - 1) := by
          have hmem : B - 1 ∈ Finset.Ioc A (B - 1) := by rw [Finset.mem_Ioc]; omega
          have h0 := lt_of_lt_of_le hlam (hlo (B - 1) hmem)
          have h1 := hhi (B - 1) hmem
          exact div_nonneg
            (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
            (sin_pi_pos h0 h1).le
        have hcot_upper : cotVal (A + 1) ≤ 1 / (2 * lam) := by
          have hmem : A + 1 ∈ Finset.Ioc A (B - 1) := by rw [Finset.mem_Ioc]; omega
          have h0 := hlo (A + 1) hmem
          have h1 := hhi (A + 1) hmem
          have hsin := two_mul_le_sin_pi (le_trans hlam.le h0) h1
          have hsin_pos : 0 < Real.sin (Real.pi * (f (A + 1 + 1) - f (A + 1))) :=
            sin_pi_pos (lt_of_lt_of_le hlam h0) h1
          calc cotVal (A + 1) ≤ 1 / Real.sin (Real.pi * (f (A + 1 + 1) - f (A + 1))) :=
                div_le_div_of_nonneg_right (Real.cos_le_one _) hsin_pos.le
            _ ≤ 1 / (2 * lam) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        have hdiv : 1 / (2 * lam) / 2 = 1 / (4 * lam) := by ring
        linarith
    have hB1_mem : B - 1 ∈ Finset.Ioc A (B - 1) := by rw [Finset.mem_Ioc]; omega
    have hA1_mem : A + 1 ∈ Finset.Ioc A (B - 1) := by rw [Finset.mem_Ioc]; omega
    have hgB : ‖e (f B) * g (B - 1)‖ ≤ 1 / (4 * lam) := by
      rw [norm_mul, norm_e, one_mul]
      exact le_trans (norm_inv_e_sub_one_le (lt_of_lt_of_le hlam (hlo _ hB1_mem)) (hhi _ hB1_mem))
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hlo _ hB1_mem]))
    have hgA : ‖e (f (A + 1)) * g (A + 1)‖ ≤ 1 / (4 * lam) := by
      rw [norm_mul, norm_e, one_mul]
      exact le_trans (norm_inv_e_sub_one_le (lt_of_lt_of_le hlam (hlo _ hA1_mem)) (hhi _ hA1_mem))
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hlo _ hA1_mem]))
    have hsum_main : ‖∑ n ∈ Finset.Ioc A (B - 1), e (f n)‖ ≤ 1 / lam := by
      rw [hsum_parts]
      have htri1 := norm_add_le (e (f B) * g (B - 1) - e (f (A + 1)) * g (A + 1))
        (∑ n ∈ Finset.Ioc A (B - 2), e (f (n + 1)) * (g n - g (n + 1)))
      have htri2 := norm_sub_le (e (f B) * g (B - 1)) (e (f (A + 1)) * g (A + 1))
      have htri3 : ‖∑ n ∈ Finset.Ioc A (B - 2), e (f (n + 1)) * (g n - g (n + 1))‖ ≤ 1 / (4 * lam) := by
        calc ‖∑ n ∈ Finset.Ioc A (B - 2), e (f (n + 1)) * (g n - g (n + 1))‖
            ≤ ∑ n ∈ Finset.Ioc A (B - 2), ‖e (f (n + 1)) * (g n - g (n + 1))‖ := norm_sum_le _ _
          _ = ∑ n ∈ Finset.Ioc A (B - 2), ‖g n - g (n + 1)‖ := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [norm_mul, norm_e, one_mul]
          _ ≤ 1 / (4 * lam) := hsum_tel
      have h4 : 1 / (4 * lam) + 1 / (4 * lam) + 1 / (4 * lam) ≤ 1 / lam := by
        have : 0 < 1 / (4 * lam) := by positivity
        linarith [show 1 / (4 * lam) + 1 / (4 * lam) + 1 / (4 * lam) + 1 / (4 * lam) = 1 / lam by ring]
      linarith
    calc ‖e (f B) + ∑ n ∈ Finset.Ioc A (B - 1), e (f n)‖
        ≤ ‖e (f B)‖ + ‖∑ n ∈ Finset.Ioc A (B - 1), e (f n)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / lam := by rw [norm_e]; linarith

lemma kusmin_landau_anti {A B : ℕ} {f : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hlo : ∀ n ∈ Finset.Ioc A (B - 1), lam ≤ f (n + 1) - f n)
    (hhi : ∀ n ∈ Finset.Ioc A (B - 1), f (n + 1) - f n ≤ 1 / 2)
    (hanti : ∀ n ∈ Finset.Ioc A (B - 2), f (n + 2) - f (n + 1) ≤ f (n + 1) - f n) :
    ‖∑ n ∈ Finset.Ioc A B, e (f n)‖ ≤ 1 + 1 / lam := by
  by_cases hAB : B ≤ A + 1
  · have hcard : (Finset.Ioc A B).card ≤ 1 := by rw [Nat.card_Ioc]; omega
    calc ‖∑ n ∈ Finset.Ioc A B, e (f n)‖
        ≤ ∑ n ∈ Finset.Ioc A B, ‖e (f n)‖ := norm_sum_le _ _
      _ = ((Finset.Ioc A B).card : ℝ) := by simp [norm_e]
      _ ≤ 1 := by exact_mod_cast hcard
      _ ≤ 1 + 1 / lam := le_add_of_nonneg_right (by positivity)
  · -- Reverse index: let f_rev m = -f (A + B + 1 - m), which has increasing positive differences!
    set f_rev : ℕ → ℝ := fun m => -f (A + B + 1 - m)
    have hsum_eq : ∑ n ∈ Finset.Ioc A B, e (f n) = star (∑ m ∈ Finset.Ioc A B, e (f_rev m)) := by
      rw [star_sum]
      refine Finset.sum_bij (fun n _ => A + B + 1 - n) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ioc] at hn₁ hn₂; omega
      · intro m hm; rw [Finset.mem_Ioc] at hm
        refine ⟨A + B + 1 - m, ?_, by omega⟩
        rw [Finset.mem_Ioc]; omega
      · intro n hn
        rw [Finset.mem_Ioc] at hn
        dsimp only [f_rev]
        rw [show A + B + 1 - (A + B + 1 - n) = n by omega, e_neg, star_star]
    rw [hsum_eq, norm_star]
    apply kusmin_landau hlam
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      dsimp only [f_rev]
      set n := A + B - m
      have h1 : A + B + 1 - (m + 1) = n := by omega
      have h2 : A + B + 1 - m = n + 1 := by omega
      rw [h1, h2]
      have hmem : n ∈ Finset.Ioc A (B - 1) := by rw [Finset.mem_Ioc]; omega
      linarith [hlo n hmem]
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      dsimp only [f_rev]
      set n := A + B - m
      have h1 : A + B + 1 - (m + 1) = n := by omega
      have h2 : A + B + 1 - m = n + 1 := by omega
      rw [h1, h2]
      have hmem : n ∈ Finset.Ioc A (B - 1) := by rw [Finset.mem_Ioc]; omega
      linarith [hhi n hmem]
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      dsimp only [f_rev]
      set n := A + B - 1 - m
      have h1 : A + B + 1 - (m + 2) = n := by omega
      have h2 : A + B + 1 - (m + 1) = n + 1 := by omega
      have h3 : A + B + 1 - m = n + 2 := by omega
      rw [h1, h2, h3]
      have hmem : n ∈ Finset.Ioc A (B - 2) := by rw [Finset.mem_Ioc]; omega
      linarith [hanti n hmem]

lemma convex_finset_eq_Ioc {s : Finset ℕ} (hs : s.Nonempty) (hpos : ∀ x ∈ s, 1 ≤ x)
    (hconv : ∀ x ∈ s, ∀ y ∈ s, ∀ z : ℕ, x ≤ z → z ≤ y → z ∈ s) :
    s = Finset.Ioc (s.min' hs - 1) (s.max' hs) := by
  ext z
  rw [Finset.mem_Ioc]
  have hmin1 : 1 ≤ s.min' hs := hpos _ (Finset.min'_mem s hs)
  constructor
  · intro hz
    have h1 := Finset.min'_le s z hz
    have h2 := Finset.le_max' s z hz
    omega
  · intro hz
    exact hconv _ (Finset.min'_mem s hs) _ (Finset.max'_mem s hs) z (by omega) hz.2

lemma vdc_second_deriv_discrete {A B : ℕ} {f : ℕ → ℝ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hdiff_lo : ∀ n ∈ Finset.Ioc A (B - 2), lam ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n))
    (hdiff_hi : ∀ n ∈ Finset.Ioc A (B - 2), (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ≤ Lam) :
    ‖∑ n ∈ Finset.Ioc A B, e (f n)‖ ≤
      1 + (((B - A : ℕ) : ℝ) * Lam + 3) * (3 + 4 / Real.sqrt lam) := by
  classical
  by_cases hAB : B ≤ A + 1
  · have hcard : (Finset.Ioc A B).card ≤ 1 := by rw [Nat.card_Ioc]; omega
    calc ‖∑ n ∈ Finset.Ioc A B, e (f n)‖
        ≤ ∑ n ∈ Finset.Ioc A B, ‖e (f n)‖ := norm_sum_le _ _
      _ = ((Finset.Ioc A B).card : ℝ) := by simp [norm_e]
      _ ≤ 1 := by exact_mod_cast hcard
      _ ≤ 1 + (((B - A : ℕ) : ℝ) * Lam + 3) * (3 + 4 / Real.sqrt lam) := by
          have hLam_nn : 0 ≤ Lam := le_trans hlam.le hLam
          exact le_add_of_nonneg_right (by positivity)
  · have hAB2 : A + 1 < B := by omega
    have hsplit_B : Finset.Ioc A B = insert B (Finset.Ioc A (B - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hB_not : B ∉ Finset.Ioc A (B - 1) := by simp only [Finset.mem_Ioc]; omega
    rw [hsplit_B, Finset.sum_insert hB_not]
    set Δ : ℕ → ℝ := fun n => f (n + 1) - f n
    have hΔ_step : ∀ n m : ℕ, A < n → n ≤ m → m ≤ B - 1 →
        ((m - n : ℕ) : ℝ) * lam ≤ Δ m - Δ n ∧ Δ m - Δ n ≤ ((m - n : ℕ) : ℝ) * Lam := by
      intro n m hn hnm hmB
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hnk : n ≤ k
        · obtain ⟨hlo_k, hhi_k⟩ := ih hnk (by omega)
          have hmem : k ∈ Finset.Ioc A (B - 2) := by rw [Finset.mem_Ioc]; omega
          have hs1 := hdiff_lo k hmem
          have hs2 := hdiff_hi k hmem
          have hcast : ((k + 1 - n : ℕ) : ℝ) = ((k - n : ℕ) : ℝ) + 1 := by
            have : k + 1 - n = (k - n) + 1 := by omega
            rw [this]; push_cast; rfl
          rw [hcast]
          constructor <;> dsimp only [Δ] at * <;> linarith
        · have hkeq : n = k + 1 := by omega
          rw [hkeq, Nat.sub_self, sub_self, Nat.cast_zero, zero_mul, zero_mul]
          exact ⟨le_rfl, le_rfl⟩
    have hΔ_mono : ∀ n m : ℕ, A < n → n ≤ m → m ≤ B - 1 → Δ n ≤ Δ m := by
      intro n m hn hnm hmB
      have h1 := (hΔ_step n m hn hnm hmB).1
      have hnn : 0 ≤ ((m - n : ℕ) : ℝ) * lam := by positivity
      linarith
    -- Partition Ioc A (B - 1) by k = ⌈Δ n - 1/2⌉ (so k - 1/2 < Δ n ≤ k + 1/2)
    set kFn : ℕ → ℤ := fun n => ⌈Δ n - 1 / 2⌉
    set kLo : ℤ := kFn (A + 1)
    set kHi : ℤ := kFn (B - 1)
    have hk_bounds : ∀ n ∈ Finset.Ioc A (B - 1), kFn n ∈ Finset.Icc kLo kHi := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]
      exact ⟨Int.ceil_mono (by linarith [hΔ_mono (A + 1) n (by omega) (by omega) hn.2]),
        Int.ceil_mono (by linarith [hΔ_mono n (B - 1) hn.1 hn.2 le_rfl])⟩
    have hpart : ∑ n ∈ Finset.Ioc A (B - 1), e (f n) =
        ∑ k ∈ Finset.Icc kLo kHi,
          ∑ n ∈ (Finset.Ioc A (B - 1)).filter (fun n => kFn n = k), e (f n) := by
      rw [← Finset.sum_fiberwise_of_maps_to hk_bounds]
    -- Bound each fiber S_k
    set δ : ℝ := Real.sqrt lam
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hlam
    have hfiber_bound : ∀ k : ℤ,
        ‖∑ n ∈ (Finset.Ioc A (B - 1)).filter (fun n => kFn n = k), e (f n)‖ ≤ 3 + 4 / δ := by
      intro k
      set Sk := (Finset.Ioc A (B - 1)).filter (fun n => kFn n = k)
      have hSk_range : ∀ n ∈ Sk, (k : ℝ) - 1 / 2 < Δ n ∧ Δ n ≤ (k : ℝ) + 1 / 2 := by
        intro n hn
        rw [Finset.mem_filter] at hn
        have h1 : Δ n - 1 / 2 ≤ (k : ℝ) := by rw [← hn.2]; exact Int.le_ceil _
        have h2 : ((k : ℝ) - 1) < Δ n - 1 / 2 := by
          have hceil := Int.ceil_lt_add_one (Δ n - 1 / 2)
          change (kFn n : ℝ) < Δ n - 1 / 2 + 1 at hceil
          rw [hn.2] at hceil
          linarith
        exact ⟨by linarith, by linarith⟩
      -- Split Sk into Sk_neg (Δ n < k - δ), Sk_mid (|Δ n - k| ≤ δ), Sk_pos (k + δ < Δ n)
      set Sk_pos := Sk.filter (fun n => (k : ℝ) + δ < Δ n)
      set Sk_neg := Sk.filter (fun n => Δ n < (k : ℝ) - δ)
      set Sk_mid := Sk.filter (fun n => (k : ℝ) - δ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + δ)
      have hSk_split : ∑ n ∈ Sk, e (f n) =
          (∑ n ∈ Sk_pos, e (f n)) + (∑ n ∈ Sk_neg, e (f n)) + (∑ n ∈ Sk_mid, e (f n)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Sk (fun n => (k : ℝ) + δ < Δ n)]
        rw [← Finset.sum_filter_add_sum_filter_not (Sk.filter (fun n => ¬ (k : ℝ) + δ < Δ n))
          (fun n => Δ n < (k : ℝ) - δ)]
        have hneg_eq : (Sk.filter (fun n => ¬ (k : ℝ) + δ < Δ n)).filter (fun n => Δ n < (k : ℝ) - δ) = Sk_neg := by
          ext n; simp only [Sk_neg, Finset.mem_filter]; constructor
          · rintro ⟨⟨hn, _⟩, hlt⟩; exact ⟨hn, hlt⟩
          · rintro ⟨hn, hlt⟩; exact ⟨⟨hn, by linarith⟩, hlt⟩
        have hmid_eq : (Sk.filter (fun n => ¬ (k : ℝ) + δ < Δ n)).filter (fun n => ¬ Δ n < (k : ℝ) - δ) = Sk_mid := by
          ext n; simp only [Sk_mid, Finset.mem_filter]; constructor
          · rintro ⟨⟨hn, h1⟩, h2⟩; exact ⟨hn, not_lt.mp h2, not_lt.mp h1⟩
          · rintro ⟨hn, h1, h2⟩; exact ⟨⟨hn, not_lt.mpr h2⟩, not_lt.mpr h1⟩
        rw [hneg_eq, hmid_eq, add_assoc]
      have hpos_bound : ‖∑ n ∈ Sk_pos, e (f n)‖ ≤ 1 + 1 / δ := by
        by_cases hne : Sk_pos.Nonempty
        · have hIoc := convex_finset_eq_Ioc hne
            (fun n hn => by
              simp only [Sk_pos, Sk, Finset.mem_filter, Finset.mem_Ioc] at hn; omega)
            (fun x hx y hy z hxz hzy => by
              simp only [Sk_pos, Sk, Finset.mem_filter, Finset.mem_Ioc] at hx hy ⊢
              have hz_mem : z ∈ Finset.Ioc A (B - 1) := by rw [Finset.mem_Ioc]; omega
              have hxz_Δ := hΔ_mono x z hx.1.1.1 hxz (by omega)
              have hzy_Δ := hΔ_mono z y (by omega) hzy hy.1.1.2
              have hxk := hSk_range x (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hx.1.1, hx.1.2⟩)
              have hyk := hSk_range y (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hy.1.1, hy.1.2⟩)
              have hzk : kFn z = k := by
                dsimp only [kFn]
                exact Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
              exact ⟨⟨⟨by omega, by omega⟩, hzk⟩, by linarith⟩)
          rw [hIoc]
          set a := Sk_pos.min' hne - 1
          set b := Sk_pos.max' hne
          have hshift : ∑ n ∈ Finset.Ioc a b, e (f n) =
              ∑ n ∈ Finset.Ioc a b, e (f n - (k : ℝ) * (n : ℝ)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            have hkint : (k : ℝ) * (n : ℝ) = ((k * (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
            rw [hkint, e_sub_int]
          rw [hshift]
          apply kusmin_landau hδ_pos
          · intro n hn
            have hn_in : n ∈ Sk_pos := by rw [hIoc, Finset.mem_Ioc]; rw [Finset.mem_Ioc] at hn; omega
            have h1 := (Finset.mem_filter.mp hn_in).2
            push_cast; dsimp only [Δ] at h1; linarith
          · intro n hn
            have hn_in : n ∈ Sk_pos := by rw [hIoc, Finset.mem_Ioc]; rw [Finset.mem_Ioc] at hn; omega
            have h1 := (hSk_range n (Finset.mem_filter.mp hn_in).1).2
            push_cast; dsimp only [Δ] at h1; linarith
          · intro n hn
            have hn_in : n ∈ Sk_pos := by rw [hIoc, Finset.mem_Ioc]; rw [Finset.mem_Ioc] at hn; omega
            have hn1_in : n + 1 ∈ Sk_pos := by rw [hIoc, Finset.mem_Ioc]; rw [Finset.mem_Ioc] at hn; omega
            simp only [Sk_pos, Sk, Finset.mem_filter, Finset.mem_Ioc] at hn_in hn1_in
            have hmono := hΔ_mono n (n + 1) hn_in.1.1.1 (Nat.le_succ n) hn1_in.1.1.2
            push_cast; dsimp only [Δ] at hmono; linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
          positivity
      have hneg_bound : ‖∑ n ∈ Sk_neg, e (f n)‖ ≤ 1 + 1 / δ := by
        by_cases hne : Sk_neg.Nonempty
        · have hIoc := convex_finset_eq_Ioc hne
            (fun n hn => by
              simp only [Sk_neg, Sk, Finset.mem_filter, Finset.mem_Ioc] at hn; omega)
            (fun x hx y hy z hxz hzy => by
              simp only [Sk_neg, Sk, Finset.mem_filter, Finset.mem_Ioc] at hx hy ⊢
              have hxz_Δ := hΔ_mono x z hx.1.1.1 hxz (by omega)
              have hzy_Δ := hΔ_mono z y (by omega) hzy hy.1.1.2
              have hxk := hSk_range x (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hx.1.1, hx.1.2⟩)
              have hyk := hSk_range y (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hy.1.1, hy.1.2⟩)
              have hzk : kFn z = k := by
                dsimp only [kFn]
                exact Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
              exact ⟨⟨⟨by omega, by omega⟩, hzk⟩, by linarith⟩)
          rw [hIoc]
          set a := Sk_neg.min' hne - 1
          set b := Sk_neg.max' hne
          have hconj : ‖∑ n ∈ Finset.Ioc a b, e (f n)‖ =
              ‖∑ n ∈ Finset.Ioc a b, e ((k : ℝ) * (n : ℝ) - f n)‖ := by
            rw [← norm_star, star_sum]
            congr 1
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← e_neg]
            have hkint : (k : ℝ) * (n : ℝ) = ((k * (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
            have hsub : (k : ℝ) * (n : ℝ) - f n = -f n - ((-k * (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
            rw [hsub, e_sub_int]
          rw [hconj]
          apply kusmin_landau_anti hδ_pos
          · intro n hn
            have hn_in : n ∈ Sk_neg := by rw [hIoc, Finset.mem_Ioc]; rw [Finset.mem_Ioc] at hn; omega
            have h1 := (Finset.mem_filter.mp hn_in).2
            push_cast; dsimp only [Δ] at h1; linarith
          · intro n hn
            have hn_in : n ∈ Sk_neg := by rw [hIoc, Finset.mem_Ioc]; rw [Finset.mem_Ioc] at hn; omega
            have h1 := (hSk_range n (Finset.mem_filter.mp hn_in).1).1
            push_cast; dsimp only [Δ] at h1; linarith
          · intro n hn
            have hn_in : n ∈ Sk_neg := by rw [hIoc, Finset.mem_Ioc]; rw [Finset.mem_Ioc] at hn; omega
            have hn1_in : n + 1 ∈ Sk_neg := by rw [hIoc, Finset.mem_Ioc]; rw [Finset.mem_Ioc] at hn; omega
            simp only [Sk_neg, Sk, Finset.mem_filter, Finset.mem_Ioc] at hn_in hn1_in
            have hmono := hΔ_mono n (n + 1) hn_in.1.1.1 (Nat.le_succ n) hn1_in.1.1.2
            push_cast; dsimp only [Δ] at hmono; linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
          positivity
      have hmid_bound : ‖∑ n ∈ Sk_mid, e (f n)‖ ≤ 1 + 2 / δ := by
        by_cases hne : Sk_mid.Nonempty
        · set n₁ := Sk_mid.min' hne
          set n₂ := Sk_mid.max' hne
          have hn₁ : n₁ ∈ Sk_mid := Finset.min'_mem _ hne
          have hn₂ : n₂ ∈ Sk_mid := Finset.max'_mem _ hne
          have h12 : n₁ ≤ n₂ := Finset.min'_le _ _ hn₂
          have hmem1 := (Finset.mem_filter.mp hn₁)
          have hmem2 := (Finset.mem_filter.mp hn₂)
          have h1_Ioc := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem1.1).1)
          have h2_Ioc := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem2.1).1)
          have hstep := (hΔ_step n₁ n₂ h1_Ioc.1 h12 h2_Ioc.2).1
          have hgap : ((n₂ - n₁ : ℕ) : ℝ) * lam ≤ 2 * δ := by linarith [hmem1.2.1, hmem2.2.2]
          have hgap' : ((n₂ - n₁ : ℕ) : ℝ) ≤ 2 / δ := by
            rw [le_div_iff₀ hδ_pos]
            have hsq : δ * δ = lam := Real.mul_self_sqrt hlam.le
            nlinarith
          have hcard : Sk_mid.card ≤ n₂ - n₁ + 1 := by
            have hsub : Sk_mid ⊆ Finset.Icc n₁ n₂ := fun x hx =>
              Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
            calc Sk_mid.card ≤ (Finset.Icc n₁ n₂).card := Finset.card_le_card hsub
              _ = n₂ + 1 - n₁ := Nat.card_Icc n₁ n₂
              _ = n₂ - n₁ + 1 := by omega
          calc ‖∑ n ∈ Sk_mid, e (f n)‖
              ≤ ∑ n ∈ Sk_mid, ‖e (f n)‖ := norm_sum_le _ _
            _ = (Sk_mid.card : ℝ) := by simp [norm_e]
            _ ≤ ((n₂ - n₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
            _ = ((n₂ - n₁ : ℕ) : ℝ) + 1 := by push_cast; rfl
            _ ≤ 1 + 2 / δ := by linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
          positivity
      rw [hSk_split]
      have htri1 := norm_add_le ((∑ n ∈ Sk_pos, e (f n)) + (∑ n ∈ Sk_neg, e (f n))) (∑ n ∈ Sk_mid, e (f n))
      have htri2 := norm_add_le (∑ n ∈ Sk_pos, e (f n)) (∑ n ∈ Sk_neg, e (f n))
      have h4 : 1 / δ + 1 / δ + 2 / δ = 4 / δ := by ring
      linarith
    have hkcard : ((Finset.Icc kLo kHi).card : ℝ) ≤ ((B - A : ℕ) : ℝ) * Lam + 3 := by
      have h1 : (Finset.Icc kLo kHi).card = (kHi + 1 - kLo).toNat := Int.card_Icc kLo kHi
      have hle_k : kLo ≤ kHi :=
        Int.ceil_mono (by linarith [hΔ_mono (A + 1) (B - 1) (by omega) (by omega) le_rfl])
      have hcast_card : ((Finset.Icc kLo kHi).card : ℝ) = (kHi : ℝ) - (kLo : ℝ) + 1 := by
        rw [h1]
        have hnn : 0 ≤ kHi + 1 - kLo := by omega
        have hcast : ((kHi + 1 - kLo).toNat : ℤ) = kHi + 1 - kLo := Int.toNat_of_nonneg hnn
        have hcastR : (((kHi + 1 - kLo).toNat : ℕ) : ℝ) = ((kHi + 1 - kLo : ℤ) : ℝ) := by
          exact_mod_cast hcast
        rw [hcastR]
        push_cast
        ring
      rw [hcast_card]
      have hkHi_le : (kHi : ℝ) < Δ (B - 1) - 1 / 2 + 1 := Int.ceil_lt_add_one _
      have hkLo_ge : Δ (A + 1) - 1 / 2 ≤ (kLo : ℝ) := Int.le_ceil _
      have hΔ_hi := (hΔ_step (A + 1) (B - 1) (by omega) (by omega) le_rfl).2
      have hsub_le : ((B - 1 - (A + 1) : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
        exact_mod_cast (by omega : B - 1 - (A + 1) ≤ B - A)
      have hLam_nn : 0 ≤ Lam := le_trans hlam.le hLam
      nlinarith
    have hmain : ‖∑ n ∈ Finset.Ioc A (B - 1), e (f n)‖ ≤
        (((B - A : ℕ) : ℝ) * Lam + 3) * (3 + 4 / δ) := by
      rw [hpart]
      calc ‖∑ k ∈ Finset.Icc kLo kHi,
              ∑ n ∈ (Finset.Ioc A (B - 1)).filter (fun n => kFn n = k), e (f n)‖
          ≤ ∑ k ∈ Finset.Icc kLo kHi,
              ‖∑ n ∈ (Finset.Ioc A (B - 1)).filter (fun n => kFn n = k), e (f n)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc kLo kHi, (3 + 4 / δ) := Finset.sum_le_sum fun k _ => hfiber_bound k
        _ = ((Finset.Icc kLo kHi).card : ℝ) * (3 + 4 / δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((B - A : ℕ) : ℝ) * Lam + 3) * (3 + 4 / δ) :=
            mul_le_mul_of_nonneg_right hkcard (by positivity)
    calc ‖e (f B) + ∑ n ∈ Finset.Ioc A (B - 1), e (f n)‖
        ≤ ‖e (f B)‖ + ‖∑ n ∈ Finset.Ioc A (B - 1), e (f n)‖ := norm_add_le _ _
      _ ≤ 1 + (((B - A : ℕ) : ℝ) * Lam + 3) * (3 + 4 / δ) := by rw [norm_e]; linarith

lemma rpow_second_diff_bounds {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc1 : 1 < c) (hc2 : c < 2) :
    c * (c - 1) * ((n + 2 : ℕ) : ℝ) ^ (c - 2) ≤
      (((n + 2 : ℕ) : ℝ) ^ c - ((n + 1 : ℕ) : ℝ) ^ c) -
        (((n + 1 : ℕ) : ℝ) ^ c - (n : ℝ) ^ c) ∧
    (((n + 2 : ℕ) : ℝ) ^ c - ((n + 1 : ℕ) : ℝ) ^ c) -
      (((n + 1 : ℕ) : ℝ) ^ c - (n : ℝ) ^ c) ≤
      c * (c - 1) * (n : ℝ) ^ (c - 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set g : ℝ → ℝ := fun t => (t + 1) ^ c - t ^ c
  set g' : ℝ → ℝ := fun t => c * (t + 1) ^ (c - 1) - c * t ^ (c - 1)
  have hdg : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    have h1 := (Real.hasDerivAt_rpow_const (p := c) (Or.inl (by linarith : t + 1 ≠ 0))).comp t
      ((hasDerivAt_id t).add_const 1)
    have h2 := Real.hasDerivAt_rpow_const (p := c) (Or.inl ht_pos.ne')
    have h1' : HasDerivAt (fun x => (x + 1) ^ c) (c * (t + 1) ^ (c - 1)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using h1
    exact h1'.sub h2
  have hlt1 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  obtain ⟨ξ, hξ, hmv1⟩ := exists_hasDerivAt_eq_slope g g' hlt1
    (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hdg t ⟨ht.1.le, ht.2.le⟩)
  have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hsub1, div_one] at hmv1
  have hg_eq : g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) =
      (((n + 2 : ℕ) : ℝ) ^ c - ((n + 1 : ℕ) : ℝ) ^ c) -
        (((n + 1 : ℕ) : ℝ) ^ c - (n : ℝ) ^ c) := by
    dsimp only [g]
    have h2 : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    have h1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h2, h1]
  rw [← hg_eq, ← hmv1]
  -- Apply MVT to t ↦ c * t^(c-1) on [ξ, ξ + 1]
  have hξ_pos : 0 < ξ := lt_trans hn_pos hξ.1
  have hdh : ∀ t ∈ Set.Icc ξ (ξ + 1),
      HasDerivAt (fun s : ℝ => c * s ^ (c - 1)) (c * (c - 1) * t ^ (c - 2)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hξ_pos ht.1
    have h1 := (Real.hasDerivAt_rpow_const (p := c - 1) (Or.inl ht_pos.ne')).const_mul c
    convert h1 using 1
    rw [show c - 1 - 1 = c - 2 by ring]; ring
  obtain ⟨ζ, hζ, hmv2⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => c * s ^ (c - 1))
    (fun t => c * (c - 1) * t ^ (c - 2)) (by linarith : ξ < ξ + 1)
    (fun t ht => (hdh t ht).continuousAt.continuousWithinAt)
    (fun t ht => hdh t ⟨ht.1.le, ht.2.le⟩)
  rw [show ξ + 1 - ξ = 1 by ring, div_one] at hmv2
  have hg'_eq : g' ξ = c * (c - 1) * ζ ^ (c - 2) := hmv2.symm
  rw [hg'_eq]
  have hζ_ge : (n : ℝ) ≤ ζ := le_trans hξ.1.le hζ.1.le
  have hζ_le : ζ ≤ ((n + 2 : ℕ) : ℝ) := by
    have h2 : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    linarith [hξ.2, hζ.2]
  have hζ_pos : 0 < ζ := lt_of_lt_of_le hn_pos hζ_ge
  have hcc : 0 < c * (c - 1) := by nlinarith
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hζ_pos hζ_le (by linarith)) hcc.le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn_pos hζ_ge (by linarith)) hcc.le

lemma vdc_rpow_bound {A B : ℕ} (hA : 1 ≤ A) (hAB : A < B) (hBA : B ≤ 4 * A)
    {c γ : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (hγ : γ ≠ 0) :
    let lam : ℝ := |γ| * c * (c - 1) * (B : ℝ) ^ (c - 2)
    ‖∑ n ∈ Finset.Ioc A B, e (γ * (n : ℝ) ^ c)‖ ≤
      30 * ((B - A : ℕ) : ℝ) * Real.sqrt lam + 25 / Real.sqrt lam + 1 := by
  intro lam
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    have hγpos : 0 < |γ| := abs_pos.mpr hγ
    have hcc : 0 < c * (c - 1) := by nlinarith
    have hpow : 0 < (B : ℝ) ^ (c - 2) := Real.rpow_pos_of_pos hBpos _
    have h1 : 0 < |γ| * c * (c - 1) := by
      rw [mul_assoc]; exact mul_pos hγpos hcc
    exact mul_pos h1 hpow
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  by_cases hlam1 : 1 < lam
  · have hsqrt1 : 1 ≤ Real.sqrt lam := by
      rw [Real.le_sqrt (by norm_num) hlam_pos.le]; linarith
    calc ‖∑ n ∈ Finset.Ioc A B, e (γ * (n : ℝ) ^ c)‖
        ≤ ∑ n ∈ Finset.Ioc A B, ‖e (γ * (n : ℝ) ^ c)‖ := norm_sum_le _ _
      _ = ((B - A : ℕ) : ℝ) := by simp [norm_e, Nat.card_Ioc]
      _ ≤ 30 * ((B - A : ℕ) : ℝ) * Real.sqrt lam + 25 / Real.sqrt lam + 1 := by
          have h1 : ((B - A : ℕ) : ℝ) * 1 ≤ ((B - A : ℕ) : ℝ) * Real.sqrt lam :=
            mul_le_mul_of_nonneg_left hsqrt1 (Nat.cast_nonneg _)
          have h2 : 0 ≤ 25 / Real.sqrt lam := by positivity
          linarith
  · have hlam_le1 : lam ≤ 1 := not_lt.mp hlam1
    have hsqrt_le1 : Real.sqrt lam ≤ 1 := Real.sqrt_le_one.mpr hlam_le1
    set Lam : ℝ := |γ| * c * (c - 1) * (A : ℝ) ^ (c - 2)
    have hlam_le_Lam : lam ≤ Lam := by
      dsimp only [lam, Lam]
      have hAB' : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB.le
      have hpow : (B : ℝ) ^ (c - 2) ≤ (A : ℝ) ^ (c - 2) :=
        Real.rpow_le_rpow_of_nonpos hApos hAB' (by linarith)
      have hcoeff : 0 ≤ |γ| * c * (c - 1) := by
        rw [mul_assoc]; exact mul_nonneg (abs_nonneg γ) (by nlinarith)
      exact mul_le_mul_of_nonneg_left hpow hcoeff
    have hLam_le_4lam : Lam ≤ 4 * lam := by
      dsimp only [lam, Lam]
      have hB4A : (B : ℝ) ≤ 4 * (A : ℝ) := by exact_mod_cast hBA
      have hpow : (4 * (A : ℝ)) ^ (c - 2) ≤ (B : ℝ) ^ (c - 2) :=
        Real.rpow_le_rpow_of_nonpos hBpos hB4A (by linarith)
      have h4pow : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (c - 2) := by
        calc (1 / 4 : ℝ) = (4 : ℝ) ^ (-1 : ℝ) := by
              rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
          _ ≤ (4 : ℝ) ^ (c - 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hmul : (4 * (A : ℝ)) ^ (c - 2) = (4 : ℝ) ^ (c - 2) * (A : ℝ) ^ (c - 2) :=
        Real.mul_rpow (by norm_num) hApos.le
      have hA_le : (A : ℝ) ^ (c - 2) ≤ 4 * (B : ℝ) ^ (c - 2) := by
        have h1 : (1 / 4 : ℝ) * (A : ℝ) ^ (c - 2) ≤ (4 : ℝ) ^ (c - 2) * (A : ℝ) ^ (c - 2) :=
          mul_le_mul_of_nonneg_right h4pow (Real.rpow_nonneg hApos.le _)
        linarith
      have hcoeff : 0 ≤ |γ| * c * (c - 1) := by
        rw [mul_assoc]; exact mul_nonneg (abs_nonneg γ) (by nlinarith)
      calc |γ| * c * (c - 1) * (A : ℝ) ^ (c - 2)
          ≤ |γ| * c * (c - 1) * (4 * (B : ℝ) ^ (c - 2)) := mul_le_mul_of_nonneg_left hA_le hcoeff
        _ = 4 * (|γ| * c * (c - 1) * (B : ℝ) ^ (c - 2)) := by ring
    -- Reduce to |γ| > 0 by conjugating if γ < 0
    have hnorm_abs : ‖∑ n ∈ Finset.Ioc A B, e (γ * (n : ℝ) ^ c)‖ =
        ‖∑ n ∈ Finset.Ioc A B, e (|γ| * (n : ℝ) ^ c)‖ := by
      rcases lt_or_gt_of_ne hγ with hneg | hpos
      · rw [abs_of_neg hneg, ← norm_star, star_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← e_neg]
        congr 1; ring
      · rw [abs_of_pos hpos]
    rw [hnorm_abs]
    have hvdc := vdc_second_deriv_discrete (A := A) (B := B)
      (f := fun n => |γ| * (n : ℝ) ^ c) hlam_pos hlam_le_Lam
      (fun n hn => by
        rw [Finset.mem_Ioc] at hn
        have hb := (rpow_second_diff_bounds (by omega : 1 ≤ n) hc1 hc2).1
        have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ B)
        have hpow : (B : ℝ) ^ (c - 2) ≤ ((n + 2 : ℕ) : ℝ) ^ (c - 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hn2_le (by linarith)
        have h1 : lam ≤ |γ| * (c * (c - 1) * ((n + 2 : ℕ) : ℝ) ^ (c - 2)) := by
          dsimp only [lam]
          have hcc : 0 ≤ |γ| * c * (c - 1) := by
            rw [mul_assoc]; exact mul_nonneg (abs_nonneg γ) (by nlinarith)
          calc |γ| * c * (c - 1) * (B : ℝ) ^ (c - 2)
              ≤ |γ| * c * (c - 1) * ((n + 2 : ℕ) : ℝ) ^ (c - 2) := mul_le_mul_of_nonneg_left hpow hcc
            _ = |γ| * (c * (c - 1) * ((n + 2 : ℕ) : ℝ) ^ (c - 2)) := by ring
        have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg γ)
        linarith)
      (fun n hn => by
        rw [Finset.mem_Ioc] at hn
        have hb := (rpow_second_diff_bounds (by omega : 1 ≤ n) hc1 hc2).2
        have hAn : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
        have hpow : (n : ℝ) ^ (c - 2) ≤ (A : ℝ) ^ (c - 2) :=
          Real.rpow_le_rpow_of_nonpos hApos hAn (by linarith)
        have h1 : |γ| * (c * (c - 1) * (n : ℝ) ^ (c - 2)) ≤ Lam := by
          dsimp only [Lam]
          have hcc : 0 ≤ |γ| * c * (c - 1) := by
            rw [mul_assoc]; exact mul_nonneg (abs_nonneg γ) (by nlinarith)
          calc |γ| * (c * (c - 1) * (n : ℝ) ^ (c - 2))
              = |γ| * c * (c - 1) * (n : ℝ) ^ (c - 2) := by ring
            _ ≤ |γ| * c * (c - 1) * (A : ℝ) ^ (c - 2) := mul_le_mul_of_nonneg_left hpow hcc
        have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg γ)
        linarith)
    have h7 : 3 + 4 / Real.sqrt lam ≤ 7 / Real.sqrt lam := by
      have h3 : 3 ≤ 3 / Real.sqrt lam := by
        rw [le_div_iff₀ hsqrt_pos]; linarith
      have hsum : 3 / Real.sqrt lam + 4 / Real.sqrt lam = 7 / Real.sqrt lam := by ring
      linarith
    have hprod_le : (((B - A : ℕ) : ℝ) * Lam + 3) * (3 + 4 / Real.sqrt lam) ≤
        (4 * ((B - A : ℕ) : ℝ) * lam + 3) * (7 / Real.sqrt lam) := by
      have hL : ((B - A : ℕ) : ℝ) * Lam + 3 ≤ 4 * ((B - A : ℕ) : ℝ) * lam + 3 := by
        have := mul_le_mul_of_nonneg_left hLam_le_4lam (Nat.cast_nonneg (B - A))
        linarith
      exact mul_le_mul hL h7 (by positivity) (by positivity)
    have hsq : lam / Real.sqrt lam = Real.sqrt lam := by
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hlam_pos.le]
    have hsimp : (4 * ((B - A : ℕ) : ℝ) * lam + 3) * (7 / Real.sqrt lam) =
        28 * ((B - A : ℕ) : ℝ) * Real.sqrt lam + 21 / Real.sqrt lam := by
      calc (4 * ((B - A : ℕ) : ℝ) * lam + 3) * (7 / Real.sqrt lam)
          = 28 * ((B - A : ℕ) : ℝ) * (lam / Real.sqrt lam) + 21 / Real.sqrt lam := by ring
        _ = 28 * ((B - A : ℕ) : ℝ) * Real.sqrt lam + 21 / Real.sqrt lam := by rw [hsq]
    have hnn1 : 0 ≤ ((B - A : ℕ) : ℝ) * Real.sqrt lam := by positivity
    have h21 : 21 / Real.sqrt lam ≤ 25 / Real.sqrt lam := by gcongr; norm_num
    linarith

end TolevTernary.VdC
