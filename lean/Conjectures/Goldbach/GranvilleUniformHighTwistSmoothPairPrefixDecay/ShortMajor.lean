import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk2Scales
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortCharacter
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortScale

/-
Adapted from the Goldbach project, bebr2,
MatomakiRadziwill2016ShortIntervalsAndMrtChowla/Blk9Major.lean,
efb8dbfd676d362dd58f39c4991bd90770114b39, Apache-2.0.
The window lengths and the first dyadic endpoint are multiples of q.
-/

namespace GranTwist.Major
noncomputable section
open Mr2016 Real Finset

/-! ### blk9: the additive character -/

private theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_ee_sub (x y : ℝ) : ‖ee x - ee y‖ ≤ 2 * Real.pi * |x - y| := by
  have hxy : y + (x - y) = x := by ring
  have h1 : ee x - ee y = ee y * (ee (x - y) - 1) := by
    rw [mul_sub, mul_one, ← ee_add, hxy]
  have h2 : ee (x - y) = Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold ee
    congr 1
    push_cast
    ring
  rw [h1, norm_mul, norm_ee, one_mul, h2]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos]

private theorem ee_mod (a : ℤ) (q n : ℕ) (hq : 0 < q) :
    ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) = ee (((n % q : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdecomp : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n q).symm
  have hqa : (q : ℝ) * ((a : ℝ) / (q : ℝ)) = a := by field_simp
  have h1 : (n : ℝ) * ((a : ℝ) / (q : ℝ)) =
      ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) + ((n % q : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) := by
    rw [Int.cast_mul, Int.cast_natCast, hdecomp]
    linear_combination ((n / q : ℕ) : ℝ) * hqa
  rw [h1, ee_add, ee_int, one_mul]

/-! ### blk9: residue-class sums -/

/-- The sum of `c` over `n ∈ (u, u + h]` with `n % q = b`. -/
private def cls (c : ℕ → ℂ) (q b u h : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Ioc u (u + h)).filter (fun n => n % q = b), c n

private theorem sum_classes {M : Type*} [AddCommMonoid M] (f : ℕ → M) (s : Finset ℕ)
    (q : ℕ) (hq : 0 < q) :
    ∑ n ∈ s, f n = ∑ b ∈ Finset.range q, ∑ n ∈ s.filter (fun n => n % q = b), f n :=
  (Finset.sum_fiberwise_of_maps_to (g := fun n => n % q)
    (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hq)) f).symm

/-- One short window: the additive twist `e(n a / q)` is constant on residue classes and
`e(n θ)` moves by at most `2 π |θ| ℓ` on a window of length `ℓ`. -/
private theorem sub_window (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (α : ℝ) (a : ℤ) (q : ℕ)
    (hq : 0 < q) (u ℓ : ℕ) :
    ‖∑ n ∈ Finset.Ioc u (u + ℓ), (c n : ℂ) * ee ((n : ℝ) * α)‖ ≤
      ∑ b ∈ Finset.range q, ‖cls c q b u ℓ‖ +
        2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = α - (a : ℝ) / (q : ℝ) := ⟨_, rfl⟩
  rw [← hθ]
  have hsplit : ∀ n : ℕ, ee ((n : ℝ) * α) =
      ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) * ee ((n : ℝ) * θ) := by
    intro n
    rw [← ee_add]
    congr 1
    rw [hθ]
    ring
  have h1 : ∑ n ∈ Finset.Ioc u (u + ℓ), (c n : ℂ) * ee ((n : ℝ) * α) =
      ee ((u : ℝ) * θ) *
          ∑ n ∈ Finset.Ioc u (u + ℓ), (c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) +
        ∑ n ∈ Finset.Ioc u (u + ℓ), (c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) *
          (ee ((n : ℝ) * θ) - ee ((u : ℝ) * θ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hsplit n]
    ring
  rw [h1]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_mul, norm_ee, one_mul,
      sum_classes (fun n => (c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))))
        (Finset.Ioc u (u + ℓ)) q hq]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
    have hcl : ∑ n ∈ (Finset.Ioc u (u + ℓ)).filter (fun n => n % q = b),
        (c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) =
        ee ((b : ℝ) * ((a : ℝ) / (q : ℝ))) * cls c q b u ℓ := by
      unfold cls
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_filter] at hn
      rw [ee_mod a q n hq, hn.2]
      ring
    rw [hcl, norm_mul, norm_ee, one_mul]
  · refine le_trans (norm_sum_le _ _) ?_
    have hb : ∀ n ∈ Finset.Ioc u (u + ℓ), ‖(c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) *
        (ee ((n : ℝ) * θ) - ee ((u : ℝ) * θ))‖ ≤ 2 * Real.pi * |θ| * ℓ := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [norm_mul, norm_mul, norm_ee, mul_one]
      have h2 := norm_ee_sub ((n : ℝ) * θ) ((u : ℝ) * θ)
      have hnu : (u : ℝ) ≤ n := by exact_mod_cast hn.1.le
      have hnu2 : (n : ℝ) ≤ u + ℓ := by exact_mod_cast hn.2
      have h3 : |(n : ℝ) * θ - (u : ℝ) * θ| ≤ |θ| * ℓ := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) - u := by linarith
        rw [← sub_mul, abs_mul, abs_of_nonneg hnn]
        calc ((n : ℝ) - u) * |θ| ≤ (ℓ : ℝ) * |θ| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = |θ| * ℓ := mul_comm _ _
      have h4 : ‖ee ((n : ℝ) * θ) - ee ((u : ℝ) * θ)‖ ≤ 2 * Real.pi * (|θ| * ℓ) :=
        le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
      calc ‖c n‖ * ‖ee ((n : ℝ) * θ) - ee ((u : ℝ) * θ)‖ ≤ 1 * (2 * Real.pi * (|θ| * ℓ)) :=
            mul_le_mul (hc n) h4 (norm_nonneg _) zero_le_one
        _ = 2 * Real.pi * |θ| * ℓ := by ring
    refine le_trans (Finset.sum_le_sum hb) (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.add_sub_cancel_left]
    ring

/-! ### blk9: splitting a long window into short ones -/

private theorem Ioc_blocks {M : Type*} [AddCommMonoid M] (F : ℕ → M) (x ℓ R : ℕ) :
    ∑ n ∈ Finset.Ioc x (x + R * ℓ), F n =
      ∑ r ∈ Finset.range R, ∑ n ∈ Finset.Ioc (x + r * ℓ) (x + r * ℓ + ℓ), F n := by
  induction R with
  | zero => simp
  | succ R ih =>
    have e : x + (R + 1) * ℓ = x + R * ℓ + ℓ := by ring
    rw [e, Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive F (Nat.le_add_right x (R * ℓ)) (Nat.le_add_right _ ℓ)]

private theorem window_split (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (x L ℓ R : ℕ)
    (hRL : R * ℓ ≤ L) :
    ‖∑ n ∈ Finset.Ioc x (x + L), F n‖ ≤
      ∑ r ∈ Finset.range R, ‖∑ n ∈ Finset.Ioc (x + r * ℓ) (x + r * ℓ + ℓ), F n‖ +
        ((L : ℝ) - (R : ℝ) * ℓ) := by
  have hle : x + R * ℓ ≤ x + L := Nat.add_le_add_left hRL x
  rw [← Finset.sum_Ioc_consecutive F (Nat.le_add_right x (R * ℓ)) hle, Ioc_blocks F x ℓ R]
  refine le_trans (norm_add_le _ _) (add_le_add (norm_sum_le _ _) ?_)
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun n _ => hF n) (le_of_eq ?_)
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.add_sub_add_left,
    Nat.cast_sub hRL, Nat.cast_mul]


def window (c : ℕ → ℂ) (q ℓ u : ℕ) : ℝ :=
  ∑ b ∈ Finset.range q, ‖cls c q b u ℓ / ℓ‖

private theorem split_window (c : ℕ → ℂ) (q ℓ u : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ b ∈ Finset.range q, ‖cls c q b u ℓ‖ = ℓ * window c q ℓ u := by
  unfold window
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [norm_div, Complex.norm_natCast, mul_div_cancel₀]
  exact_mod_cast (show ℓ ≠ 0 by omega)

private theorem shift_sum (G : ℕ → ℝ) (x₀ N ℓ R : ℕ) :
    ∑ x ∈ Finset.Icc x₀ N, (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 ≤
      (R : ℝ) ^ 2 * ∑ u ∈ Finset.Icc x₀ (N + R * ℓ), G u ^ 2 := by
  have h1 : ∀ x, (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 ≤
      (R : ℝ) * ∑ r ∈ Finset.range R, G (x + r * ℓ) ^ 2 := by
    intro x
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range R) (f := fun r => G (x + r * ℓ))
    simpa [Finset.card_range] using h
  calc ∑ x ∈ Finset.Icc x₀ N, (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2
      ≤ ∑ x ∈ Finset.Icc x₀ N, (R : ℝ) * ∑ r ∈ Finset.range R, G (x + r * ℓ) ^ 2 :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = (R : ℝ) * ∑ r ∈ Finset.range R, ∑ x ∈ Finset.Icc x₀ N, G (x + r * ℓ) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (R : ℝ) * ∑ _r ∈ Finset.range R, ∑ u ∈ Finset.Icc x₀ (N + R * ℓ), G u ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (Nat.cast_nonneg _)
        rw [Finset.mem_range] at hr
        have hmap : ∑ x ∈ Finset.Icc x₀ N, G (x + r * ℓ) ^ 2 =
            ∑ u ∈ (Finset.Icc x₀ N).map (addRightEmbedding (r * ℓ)), G u ^ 2 := by
          rw [Finset.sum_map]
          simp only [addRightEmbedding_apply]
        rw [hmap]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply] at hu
          obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hu
          simp only [Finset.mem_Icc]
          have hrl : r * ℓ ≤ R * ℓ := Nat.mul_le_mul_right ℓ hr.le
          constructor <;> omega
        · intro u _ _
          exact sq_nonneg _
    _ = (R : ℝ) ^ 2 * ∑ u ∈ Finset.Icc x₀ (N + R * ℓ), G u ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Dyadic blocks `[x₀ 2^i, x₀ 2^(i+1))`. -/
private theorem dyadic (F : ℕ → ℝ) (hF : ∀ u, 0 ≤ F u) (x₀ U : ℕ) (hx₀ : 1 ≤ x₀)
    (K : ℝ) (hK : 0 ≤ K)
    (hblock : ∀ i : ℕ, x₀ * 2 ^ i ≤ U →
      ∑ u ∈ Finset.Ico (x₀ * 2 ^ i) (x₀ * 2 ^ (i + 1)), F u ≤ K * ((x₀ * 2 ^ i : ℕ) : ℝ)) :
    ∑ u ∈ Finset.Icc x₀ U, F u ≤ 2 * K * U := by
  classical
  have hex : ∃ n : ℕ, U < x₀ * 2 ^ n := ⟨U, by
    calc U < 2 ^ U := Nat.lt_two_pow_self
      _ ≤ x₀ * 2 ^ U := Nat.le_mul_of_pos_left _ hx₀⟩
  have hspec : U < x₀ * 2 ^ Nat.find hex := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, x₀ * 2 ^ m ≤ U :=
    fun m hm => not_lt.mp (Nat.find_min hex hm)
  have hpart : ∀ m ≤ Nat.find hex,
      ∑ u ∈ Finset.Ico x₀ (x₀ * 2 ^ m), F u ≤ K * ((x₀ * 2 ^ m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Finset.Ico_self, Finset.sum_empty]
      positivity
    | succ m ih =>
      intro hm
      have hm' : m < Nat.find hex := by omega
      have hle : x₀ ≤ x₀ * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
      have hle2 : x₀ * 2 ^ m ≤ x₀ * 2 ^ (m + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [← Finset.sum_Ico_consecutive F hle hle2]
      have h1 := ih hm'.le
      have h2 := hblock m (hmin m hm')
      have e : ((x₀ * 2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((x₀ * 2 ^ m : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e]
      linarith
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · have hU : U < x₀ := by
      rw [h0, pow_zero, mul_one] at hspec
      exact hspec
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have h1 := hmin (Nat.find hex - 1) (by omega)
    have h2 : x₀ * 2 ^ Nat.find hex = 2 * (x₀ * 2 ^ (Nat.find hex - 1)) := by
      have e : Nat.find hex = Nat.find hex - 1 + 1 := by omega
      conv_lhs => rw [e]
      ring
    calc ∑ u ∈ Finset.Icc x₀ U, F u ≤ ∑ u ∈ Finset.Ico x₀ (x₀ * 2 ^ Nat.find hex), F u := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hu ⊢
            constructor <;> omega
          · intro u _ _
            exact hF u
      _ ≤ K * ((x₀ * 2 ^ Nat.find hex : ℕ) : ℝ) := hpart _ le_rfl
      _ ≤ 2 * K * U := by
          rw [h2]
          have h3 : ((x₀ * 2 ^ (Nat.find hex - 1) : ℕ) : ℝ) ≤ U := by exact_mod_cast h1
          push_cast at h3 ⊢
          nlinarith


private theorem dvd_of_mod (n d₀ q₀ b₀ : ℕ) (h : n % (d₀ * q₀) = d₀ * b₀) : d₀ ∣ n := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mod_of_dvd n (Dvd.intro q₀ rfl), h, Nat.mul_mod_right]

private theorem cls_scale (c g : ℕ → ℂ) (q b d₀ q₀ b₀ u h : ℕ) (hd₀ : 0 < d₀)
    (hq : q = d₀ * q₀) (hb : b = d₀ * b₀) (hscale : ∀ m, c (d₀ * m) = g d₀ * c m) :
    cls c q b u h =
      g d₀ * ∑ m ∈ (Finset.Ioc (u / d₀) ((u + h) / d₀)).filter (fun m => m % q₀ = b₀),
        c m := by
  unfold cls
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun n => n / d₀) (fun m => d₀ * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
    rw [hq, hb] at hn3
    have hn' : d₀ * (n / d₀) = n := Nat.mul_div_cancel' (dvd_of_mod n d₀ q₀ b₀ hn3)
    refine ⟨⟨?_, Nat.div_le_div_right hn2⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hd₀, Nat.mul_comm, hn']
      exact hn1
    · rw [← hn', Nat.mul_mod_mul_left] at hn3
      exact Nat.eq_of_mul_eq_mul_left hd₀ hn3
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    obtain ⟨⟨hm1, hm2⟩, hm3⟩ := hm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · calc u < m * d₀ := (Nat.div_lt_iff_lt_mul hd₀).mp hm1
        _ = d₀ * m := Nat.mul_comm m d₀
    · calc d₀ * m = m * d₀ := Nat.mul_comm d₀ m
        _ ≤ u + h := (Nat.le_div_iff_mul_le hd₀).mp hm2
    · rw [hq, hb, Nat.mul_mod_mul_left, hm3]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨_, hn3⟩ := hn
    rw [hq, hb] at hn3
    exact Nat.mul_div_cancel' (dvd_of_mod n d₀ q₀ b₀ hn3)
  · intro m _
    exact Nat.mul_div_cancel_left m hd₀
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨_, hn3⟩ := hn
    rw [hq, hb] at hn3
    have hn' : d₀ * (n / d₀) = n := Nat.mul_div_cancel' (dvd_of_mod n d₀ q₀ b₀ hn3)
    conv_lhs => rw [← hn']
    rw [hscale]

private theorem char_point (q₀ b₀ m : ℕ) [NeZero q₀] (hcop : Nat.Coprime b₀ q₀)
    (hb₀ : b₀ < q₀) (x : ℂ) :
    (if m % q₀ = b₀ then x else 0 : ℂ) =
      (1 / (Nat.totient q₀ : ℂ)) * ∑ ψ : DirichletCharacter ℂ q₀,
        ψ ((b₀ : ZMod q₀)⁻¹) * (x * ψ (m : ZMod q₀)) := by
  have hun : IsUnit (b₀ : ZMod q₀) := (ZMod.isUnit_iff_coprime b₀ q₀).mpr hcop
  have htot : (Nat.totient q₀ : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))).ne'
  have hsum : ∑ ψ : DirichletCharacter ℂ q₀, ψ ((b₀ : ZMod q₀)⁻¹) * (x * ψ (m : ZMod q₀)) =
      x * ∑ ψ : DirichletCharacter ℂ q₀, ψ ((b₀ : ZMod q₀)⁻¹) * ψ (m : ZMod q₀) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  rw [hsum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hun (m : ZMod q₀)]
  have hiff : (b₀ : ZMod q₀) = (m : ZMod q₀) ↔ m % q₀ = b₀ := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb₀]
  by_cases h : m % q₀ = b₀
  · have h' : (b₀ : ZMod q₀) = (m : ZMod q₀) := hiff.mpr h
    rw [ite_eq_left h, ite_eq_left h']
    field_simp
  · have h' : ¬ (b₀ : ZMod q₀) = (m : ZMod q₀) := fun hc => h (hiff.mp hc)
    rw [ite_eq_right h, ite_eq_right h']
    simp

private theorem char_window (c : ℕ → ℂ) (q₀ b₀ : ℕ) [NeZero q₀] (hcop : Nat.Coprime b₀ q₀)
    (hb₀ : b₀ < q₀) (y k : ℕ) :
    cls c q₀ b₀ y k = (1 / (Nat.totient q₀ : ℂ)) *
      ∑ ψ : DirichletCharacter ℂ q₀,
        ψ ((b₀ : ZMod q₀)⁻¹) * winSum (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k := by
  unfold cls winSum
  rw [Finset.sum_filter]
  simp only [char_point q₀ b₀ _ hcop hb₀]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.mul_sum]


private theorem cls_square (c : ℕ → ℂ) (q₀ b₀ : ℕ) [NeZero q₀]
    (hcop : Nat.Coprime b₀ q₀) (hb₀ : b₀ < q₀) (y k : ℕ) :
    ‖cls c q₀ b₀ y k / k‖ ^ 2 ≤
      (1 / (Nat.totient q₀ : ℝ)) * ∑ ψ : DirichletCharacter ℂ q₀,
        ‖winSum (fun n => c n * ψ (n : ZMod q₀)) y k / k‖ ^ 2 := by
  have e : cls c q₀ b₀ y k / k =
      (1 / (Nat.totient q₀ : ℂ)) * ∑ ψ : DirichletCharacter ℂ q₀,
        ψ ((b₀ : ZMod q₀)⁻¹) * (winSum (fun n => c n * ψ (n : ZMod q₀)) y k / k) := by
    rw [char_window c q₀ b₀ hcop hb₀ y k, mul_div_assoc, Finset.sum_div]
    simp only [mul_div_assoc]
  have h : ‖cls c q₀ b₀ y k / k‖ ≤ (1 / (Nat.totient q₀ : ℝ)) *
      ∑ ψ : DirichletCharacter ℂ q₀, ‖winSum (fun n => c n * ψ (n : ZMod q₀)) y k / k‖ := by
    rw [e, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ψ _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q₀)).card = Nat.totient q₀ := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q₀
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (DirichletCharacter ℂ q₀)))
    (f := fun ψ => ‖winSum (fun n => c n * ψ (n : ZMod q₀)) y k / k‖)
  rw [hcard] at hcs
  have htot : (0 : ℝ) < Nat.totient q₀ := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
  obtain ⟨s1, hs1⟩ : ∃ s : ℝ, s = ∑ ψ : DirichletCharacter ℂ q₀,
      ‖winSum (fun n => c n * ψ (n : ZMod q₀)) y k / k‖ := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s : ℝ, s = ∑ ψ : DirichletCharacter ℂ q₀,
      ‖winSum (fun n => c n * ψ (n : ZMod q₀)) y k / k‖ ^ 2 := ⟨_, rfl⟩
  rw [← hs1] at h hcs
  rw [← hs2] at hcs ⊢
  calc ‖cls c q₀ b₀ y k / k‖ ^ 2
      ≤ ((1 / (Nat.totient q₀ : ℝ)) * s1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (1 / (Nat.totient q₀ : ℝ)) ^ 2 * s1 ^ 2 := by ring
    _ ≤ (1 / (Nat.totient q₀ : ℝ)) ^ 2 * ((Nat.totient q₀ : ℝ) * s2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (1 / (Nat.totient q₀ : ℝ)) * s2 := by
        field_simp

/-! ### blk9: one dyadic block -/

private theorem sum_div (F : ℕ → ℝ) (hF : ∀ y, 0 ≤ F y) (d Z : ℕ) (hd : 0 < d) :
    ∑ u ∈ Finset.Ico (d * Z) (2 * (d * Z)), F (u / d) ≤
      d * ∑ y ∈ Finset.Ico Z (2 * Z), F y := by
  have hmaps : ∀ u ∈ Finset.Ico (d * Z) (2 * (d * Z)), u / d ∈ Finset.Ico Z (2 * Z) := by
    intro u hu
    rw [Finset.mem_Ico] at hu ⊢
    constructor
    · rw [Nat.le_div_iff_mul_le hd]
      calc Z * d = d * Z := Nat.mul_comm Z d
        _ ≤ u := hu.1
    · rw [Nat.div_lt_iff_lt_mul hd]
      calc u < 2 * (d * Z) := hu.2
        _ = 2 * Z * d := by ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hfib : ∀ u ∈ (Finset.Ico (d * Z) (2 * (d * Z))).filter (fun u => u / d = y),
      F (u / d) = F y := by
    intro u hu
    rw [(Finset.mem_filter.mp hu).2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF y)
  have hsub : (Finset.Ico (d * Z) (2 * (d * Z))).filter (fun u => u / d = y) ⊆
      Finset.Ico (d * y) (d * y + d) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_Ico]
    obtain ⟨_, hu2⟩ := hu
    rw [← hu2]
    constructor
    · exact Nat.mul_div_le u d
    · have h := Nat.lt_div_mul_add (a := u) hd
      calc u < u / d * d + d := h
        _ = d * (u / d) + d := by ring
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  exact_mod_cast hc


theorem block (c g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (q ℓ V : ℕ) (Ce : ℝ)
    (hq : 1 ≤ q) (hqV : q ∣ V) (hqℓ : q ∣ ℓ)
    (hscale : ∀ d m : ℕ, 1 ≤ d → d ≤ q → c (d * m) = g d * c m)
    (hSL : ∀ (d q₀ : ℕ) [NeZero q₀] (χ : DirichletCharacter ℂ q₀), 1 ≤ d → d ∣ q → q₀ ≤ q →
        ∑ y ∈ Finset.Icc (V / d) (2 * (V / d)),
          ‖winSum (fun n => c n * χ (n : ZMod q₀)) y (ℓ / d) / ((ℓ / d : ℕ) : ℂ)‖ ^ 2 ≤
          ((V / d : ℕ) : ℝ) * Ce) :
    ∑ u ∈ Finset.Ico V (2 * V), window c q ℓ u ^ 2 ≤ (q : ℝ) ^ 2 * Ce * V := by
  have hclass : ∀ b ∈ Finset.range q,
      ∑ u ∈ Finset.Ico V (2 * V), ‖cls c q b u ℓ / ℓ‖ ^ 2 ≤
        (V : ℝ) * Ce := by
    intro b hb
    rw [Finset.mem_range] at hb
    obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = Nat.gcd b q := ⟨_, rfl⟩
    have hd₀pos : 0 < d₀ := by rw [hd₀]; exact Nat.gcd_pos_of_pos_right b hq
    obtain ⟨q₀, hq₀⟩ : d₀ ∣ q := by rw [hd₀]; exact Nat.gcd_dvd_right b q
    obtain ⟨b₀, hb₀⟩ : d₀ ∣ b := by rw [hd₀]; exact Nat.gcd_dvd_left b q
    have hq₀pos : 0 < q₀ := by
      rcases Nat.eq_zero_or_pos q₀ with h | h
      · rw [h, mul_zero] at hq₀
        omega
      · exact h
    have : NeZero q₀ := ⟨hq₀pos.ne'⟩
    have hcop : Nat.Coprime b₀ q₀ := by
      have h := Nat.coprime_div_gcd_div_gcd (m := b) (n := q) (by rw [← hd₀]; exact hd₀pos)
      rw [← hd₀] at h
      have e1 : b / d₀ = b₀ := by rw [hb₀]; exact Nat.mul_div_cancel_left b₀ hd₀pos
      have e2 : q / d₀ = q₀ := by rw [hq₀]; exact Nat.mul_div_cancel_left q₀ hd₀pos
      rwa [e1, e2] at h
    have hb₀lt : b₀ < q₀ := by
      rw [hq₀, hb₀] at hb
      exact Nat.lt_of_mul_lt_mul_left hb
    have hd₀le : d₀ ≤ q := by
      rw [hq₀]
      exact Nat.le_mul_of_pos_right d₀ hq₀pos
    have hq₀le : q₀ ≤ q := by
      rw [hq₀]
      exact Nat.le_mul_of_pos_left q₀ hd₀pos
    obtain ⟨Z, hZ⟩ : d₀ ∣ V := dvd_trans ⟨q₀, hq₀⟩ hqV
    have hVd : V / d₀ = Z := by rw [hZ]; exact Nat.mul_div_cancel_left Z hd₀pos

    have he : d₀ * (ℓ / d₀) = ℓ := Nat.mul_div_cancel' (dvd_trans ⟨q₀,hq₀⟩ hqℓ)
    have hsc : ∀ m, c (d₀ * m) = g d₀ * c m := fun m => hscale d₀ m hd₀pos hd₀le
    obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun y =>
        ‖cls c q₀ b₀ y (ℓ / d₀) / ((ℓ / d₀ : ℕ) : ℂ)‖ := ⟨_, rfl⟩
    have hpt : ∀ u : ℕ, ‖cls c q b u ℓ / ℓ‖ ^ 2 ≤ S (u / d₀) ^ 2 := by
      intro u
      have h1 := cls_scale c g q b d₀ q₀ b₀ u ℓ hd₀pos hq₀ hb₀ hsc
      have hdiv : (u + ℓ) / d₀ = u / d₀ + ℓ / d₀ := by
        simpa only [he] using Nat.add_mul_div_left u (ℓ / d₀) hd₀pos
      rw [hdiv] at h1
      change _ = g d₀ * cls c q₀ b₀ (u / d₀) (ℓ / d₀) at h1
      have hℓ : (ℓ : ℂ) = (d₀ : ℂ) * ((ℓ / d₀ : ℕ) : ℂ) := by exact_mod_cast he.symm
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [hS, h1, hℓ, mul_div_mul_comm, norm_mul, norm_div, Complex.norm_natCast]
      refine mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by exact_mod_cast hd₀pos)).mpr ?_)
      exact (hg _).trans (by exact_mod_cast hd₀pos)
    have hY : ∑ y ∈ Finset.Icc Z (2 * Z), S y ^ 2 ≤ (Z : ℝ) * Ce := by
      have htot : (0 : ℝ) < Nat.totient q₀ := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
      calc ∑ y ∈ Finset.Icc Z (2 * Z), S y ^ 2
          ≤ ∑ y ∈ Finset.Icc Z (2 * Z), (1 / (Nat.totient q₀ : ℝ)) *
              ∑ ψ : DirichletCharacter ℂ q₀,
                ‖winSum (fun n => c n * ψ (n : ZMod q₀)) y (ℓ / d₀) / ((ℓ / d₀ : ℕ) : ℂ)‖ ^ 2 := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [hS]
            exact cls_square c q₀ b₀ hcop hb₀lt y (ℓ / d₀)
        _ = (1 / (Nat.totient q₀ : ℝ)) * ∑ ψ : DirichletCharacter ℂ q₀,
              ∑ y ∈ Finset.Icc Z (2 * Z),
                ‖winSum (fun n => c n * ψ (n : ZMod q₀)) y (ℓ / d₀) / ((ℓ / d₀ : ℕ) : ℂ)‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (1 / (Nat.totient q₀ : ℝ)) * ∑ _ψ : DirichletCharacter ℂ q₀, (Z : ℝ) * Ce := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (by positivity)
            have h := hSL d₀ q₀ ψ hd₀pos ⟨q₀, hq₀⟩ hq₀le
            rw [hVd] at h
            exact h
        _ = (Z : ℝ) * Ce := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
              DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q₀, nsmul_eq_mul]
            field_simp
    have hU : ∑ u ∈ Finset.Ico V (2 * V), S (u / d₀) ^ 2 ≤ (V : ℝ) * Ce := by
      have h1 := sum_div (fun y => S y ^ 2) (fun y => sq_nonneg _) d₀ Z hd₀pos
      rw [← hZ] at h1
      have h2 : ∑ y ∈ Finset.Ico Z (2 * Z), S y ^ 2 ≤ ∑ y ∈ Finset.Icc Z (2 * Z), S y ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          simp only [Finset.mem_Ico, Finset.mem_Icc] at hy ⊢
          omega
        · intro y _ _
          exact sq_nonneg _
      have hVR : (V : ℝ) = (d₀ : ℝ) * Z := by rw [hZ]; push_cast; ring
      calc ∑ u ∈ Finset.Ico V (2 * V), S (u / d₀) ^ 2 ≤ (d₀ : ℝ) * ∑ y ∈ Finset.Ico Z (2 * Z),
            S y ^ 2 := h1
        _ ≤ (d₀ : ℝ) * ((Z : ℝ) * Ce) :=
            mul_le_mul_of_nonneg_left (le_trans h2 hY) (Nat.cast_nonneg _)
        _ = (V : ℝ) * Ce := by rw [hVR]; ring
    exact (Finset.sum_le_sum fun u _ => hpt u).trans hU
  calc ∑ u ∈ Finset.Ico V (2 * V), window c q ℓ u ^ 2
      ≤ ∑ u ∈ Finset.Ico V (2 * V),
          (q : ℝ) * ∑ b ∈ Finset.range q, ‖cls c q b u ℓ / ℓ‖ ^ 2 := by
        refine Finset.sum_le_sum fun u _ => ?_
        unfold window
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.range q)
          (f := fun b => ‖cls c q b u ℓ / ℓ‖)
        simpa [Finset.card_range] using h
    _ = (q : ℝ) * ∑ b ∈ Finset.range q, ∑ u ∈ Finset.Ico V (2 * V),
          ‖cls c q b u ℓ / ℓ‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (q : ℝ) * ∑ _b ∈ Finset.range q, ((V : ℝ) * Ce) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hclass) (Nat.cast_nonneg _)
    _ = (q : ℝ) ^ 2 * Ce * V := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### blk9: assembling the windows -/

theorem core (c : ℕ → ℂ) (hc1 : ∀ n, ‖c n‖ ≤ 1) (α : ℝ) (a : ℤ)
    (q N M ℓ R x₀ : ℕ) (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ) (hR : R * ℓ ≤ 2 * M)
    (hR2 : 2 * M ≤ R * ℓ + ℓ) (hx₀ : 1 ≤ x₀)
    (K : ℝ) (hK : 0 ≤ K)
    (hblock : ∀ i : ℕ, x₀ * 2 ^ i ≤ N + R * ℓ →
      ∑ u ∈ Finset.Ico (x₀ * 2 ^ i) (x₀ * 2 ^ (i + 1)), window c q ℓ u ^ 2 ≤
        K * ((x₀ * 2 ^ i : ℕ) : ℝ)) :
    ∑ x ∈ Finset.range (N + 1),
        ‖∑ m ∈ Finset.Ioc x (x + 2 * M), (c m : ℂ) * ee ((m : ℝ) * α)‖ ^ 2 ≤
      (x₀ : ℝ) * (2 * (M : ℝ)) ^ 2 +
        2 * (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ)) +
        2 * ((N : ℝ) + 1) * ((R : ℝ) * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) + ℓ) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun x =>
      ‖∑ m ∈ Finset.Ioc x (x + 2 * M), (c m : ℂ) * ee ((m : ℝ) * α)‖ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (R : ℝ) * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) + ℓ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun u => window c q ℓ u := ⟨_, rfl⟩
  have hS0 : ∀ x, 0 ≤ S x := fun x => by rw [hS]; exact norm_nonneg _
  have hFn : ∀ n, ‖(c n : ℂ) * ee ((n : ℝ) * α)‖ ≤ 1 := by
    intro n
    rw [norm_mul, norm_ee, mul_one]
    exact hc1 n
  have htriv : ∀ x, S x ≤ 2 * M := by
    intro x
    rw [hS]
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun n _ => hFn n) (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel_left]
    push_cast
    ring
  have hmain : ∀ x ∈ Finset.Icc x₀ N, S x ≤ ℓ * ∑ r ∈ Finset.range R, G (x + r * ℓ) + E := by
    intro x _
    have hsplit := window_split (fun n => (c n : ℂ) * ee ((n : ℝ) * α)) hFn x (2 * M) ℓ R hR
    beta_reduce at hsplit
    have hsub : ∀ r ∈ Finset.range R,
        ‖∑ n ∈ Finset.Ioc (x + r * ℓ) (x + r * ℓ + ℓ), (c n : ℂ) * ee ((n : ℝ) * α)‖ ≤
          ℓ * G (x + r * ℓ) + 2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2 := by
      intro r _
      have h1 := sub_window c hc1 α a q hq (x + r * ℓ) ℓ
      rw [hG]
      rwa [split_window c q ℓ _ hℓ] at h1
    have hrem : ((2 * M : ℕ) : ℝ) - (R : ℝ) * ℓ ≤ ℓ := by
      have h1 : ((2 * M : ℕ) : ℝ) ≤ ((R * ℓ + ℓ : ℕ) : ℝ) := by exact_mod_cast hR2
      push_cast at h1 ⊢
      linarith
    have hsum := Finset.sum_le_sum hsub
    rw [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    rw [hS, hE]
    linarith
  have hsq : ∀ x ∈ Finset.Icc x₀ N, S x ^ 2 ≤
      2 * (ℓ : ℝ) ^ 2 * (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 + 2 * E ^ 2 := by
    intro x hx
    have h2 : S x ^ 2 ≤ (ℓ * ∑ r ∈ Finset.range R, G (x + r * ℓ) + E) ^ 2 :=
      pow_le_pow_left₀ (hS0 x) (hmain x hx) 2
    nlinarith [sq_nonneg ((ℓ : ℝ) * ∑ r ∈ Finset.range R, G (x + r * ℓ) - E)]
  have hsplitx : ∑ x ∈ Finset.range (N + 1), S x ^ 2 ≤
      ∑ x ∈ Finset.range x₀, S x ^ 2 + ∑ x ∈ Finset.Icc x₀ N, S x ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun x => x < x₀)]
    apply add_le_add
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
        exact hx.2
      · intro x _ _
        exact sq_nonneg _
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, not_lt] at hx ⊢
        omega
      · intro x _ _
        exact sq_nonneg _
  have hT : ∑ x ∈ Finset.range x₀, S x ^ 2 ≤ (x₀ : ℝ) * (2 * (M : ℝ)) ^ 2 := by
    calc ∑ x ∈ Finset.range x₀, S x ^ 2 ≤ ∑ _x ∈ Finset.range x₀, (2 * (M : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (hS0 x) (htriv x) 2
      _ = (x₀ : ℝ) * (2 * (M : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdy := dyadic (fun u => G u ^ 2) (fun u => sq_nonneg _) x₀ (N + R * ℓ) hx₀ K hK
    (fun i hi => by rw [hG]; exact hblock i hi)
  beta_reduce at hdy
  have hcard : (((Finset.Icc x₀ N).card : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    rw [Nat.card_Icc]
    have h1 : N + 1 - x₀ ≤ N + 1 := Nat.sub_le _ _
    exact_mod_cast h1
  have hMain : ∑ x ∈ Finset.Icc x₀ N, S x ^ 2 ≤
      2 * (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ)) +
        2 * ((N : ℝ) + 1) * E ^ 2 := by
    calc ∑ x ∈ Finset.Icc x₀ N, S x ^ 2
        ≤ ∑ x ∈ Finset.Icc x₀ N, (2 * (ℓ : ℝ) ^ 2 *
            (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 + 2 * E ^ 2) :=
          Finset.sum_le_sum hsq
      _ = 2 * (ℓ : ℝ) ^ 2 * ∑ x ∈ Finset.Icc x₀ N, (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 +
            ((Finset.Icc x₀ N).card : ℝ) * (2 * E ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (ℓ : ℝ) ^ 2 * ((R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ))) +
            ((N : ℝ) + 1) * (2 * E ^ 2) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine le_trans (shift_sum G x₀ N ℓ R) ?_
            exact mul_le_mul_of_nonneg_left hdy (by positivity)
          · exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ)) +
            2 * ((N : ℝ) + 1) * E ^ 2 := by ring
  have hgoal : ∑ x ∈ Finset.range (N + 1),
      ‖∑ m ∈ Finset.Ioc x (x + 2 * M), (c m : ℂ) * ee ((m : ℝ) * α)‖ ^ 2 =
      ∑ x ∈ Finset.range (N + 1), S x ^ 2 := by
    rw [hS]
  rw [hgoal, ← hE]
  linarith

end
end GranTwist.Major

namespace GranTwist.Major
noncomputable section
open Filter Finset Mr2016

private theorem sizes {X H : ℝ} {q : ℕ}
    (hH : 16 ≤ H) (s : Scale X H) (hq : 1 ≤ q) (hqW : (q:ℝ) ≤ wPar H) :
    (q:ℝ) < smallP X ∧ (q:ℝ)^2 * Real.log H ≤ smallT X ∧
    ((q * ⌈X ^ (1/2:ℝ)⌉₊ : ℕ):ℝ) * Real.log H ≤ X ∧
    ((q * ⌈smallQ H⌉₊ : ℕ):ℝ) * wPar H * Real.log H ≤ H := by
  have hH0 : 0 < H := by linarith
  have hX0 := hH0.trans_le s.HX
  have hlog := Real.log_le_log hH0 s.HX
  have hlog1 : 1 < Real.log X := lt_of_lt_of_le (by
    rw [← Real.exp_lt_exp, Real.exp_log hH0]
    linarith [Real.exp_one_lt_d9]) hlog
  have hqW1 : (1:ℝ) ≤ wPar H := le_trans (by exact_mod_cast hq) hqW
  have hhl : 0 ≤ Real.log H := by linarith [s.lh]
  have hW : wPar H ^ 2 * Real.log H ≤ smallT X := by
    unfold wPar smallT
    rw [← pow_mul, ← pow_succ]
    exact le_trans (pow_le_pow_left₀ hhl hlog _) (pow_le_pow_right₀ s.lx (by decide))
  have hWP : wPar H < smallP X := by
    apply lt_of_le_of_lt (pow_le_pow_left₀ hhl hlog 20)
    rw [← Real.rpow_natCast, smallP]
    exact Real.rpow_lt_rpow_of_exponent_lt hlog1 (by norm_num)
  have hqQ : (q:ℝ) * wPar H * Real.log H ≤ smallQ H := by
    calc
      _ ≤ wPar H ^ 2 * Real.log H := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqW (by linarith only [hqW1])) hhl
      _ ≤ smallT X := hW
      _ ≤ smallP X := by
        rw [smallT, ← Real.rpow_natCast, smallP]
        exact Real.rpow_le_rpow_of_exponent_le s.lx (by norm_num)
      _ ≤ smallQ H := s.PQ
  refine ⟨hqW.trans_lt hWP, ?_, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hqW 2) hhl) hW
  · have hQ : 1 ≤ smallQ H := hqW1.trans (hWP.le.trans s.PQ)
    have hx : 1 ≤ X ^ (1/2:ℝ) := Real.one_le_rpow (by linarith [s.HX]) (by norm_num)
    have hx' : (⌈X ^ (1/2:ℝ)⌉₊ : ℝ) ≤ 2 * X ^ (1/2:ℝ) := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ X ^ (1/2:ℝ) by positivity)]
    have hqQ' : (q:ℝ) * Real.log H ≤ smallQ H :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hqW1) hhl).trans hqQ
    have hQ' : 2 * smallQ H ≤ X ^ (1/2:ℝ) :=
      le_trans (by nlinarith only [hQ, sq_nonneg (smallQ H - 1)]) s.QZ
    rw [Nat.cast_mul, mul_right_comm]
    calc
      _ ≤ smallQ H * (2 * X ^ (1/2:ℝ)) := by gcongr
      _ = (2 * smallQ H) * X ^ (1/2:ℝ) := by ring
      _ ≤ X ^ (1/2:ℝ) * X ^ (1/2:ℝ) := by gcongr
      _ = X := by rw [← sq, ← Real.sqrt_eq_rpow, Real.sq_sqrt hX0.le]
  · have hQ : 2 ≤ smallQ H := (show 2 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]).trans
      (s.expP.trans s.PQ)
    have hQ0 : 0 ≤ smallQ H := by linarith
    have hQ' : (⌈smallQ H⌉₊ : ℝ) ≤ 2 * smallQ H := by
      linarith [Nat.ceil_lt_add_one hQ0]
    rw [Nat.cast_mul]
    calc
      _ = ((q:ℝ) * wPar H * Real.log H) * ⌈smallQ H⌉₊ := by ring
      _ ≤ smallQ H * (2 * smallQ H) := by gcongr
      _ ≤ smallQ H ^ 3 := by
        rw [show smallQ H * (2 * smallQ H) = 2 * smallQ H ^ 2 by ring, pow_succ _ 2, mul_comm (_ ^ 2)]
        gcongr
      _ ≤ smallQ H ^ 50 := pow_le_pow_right₀ (by linarith) (by decide)
      _ = H := by
        unfold smallQ
        rw [← Real.rpow_mul_natCast hH0.le]
        norm_num

private theorem payment {X H W L ℓ R M N x K C θ : ℝ}
    (hX : 1 ≤ X) (hH : 1 ≤ H) (hHX : H ≤ X) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (_hx : 0 ≤ x) (hxl : x * L ≤ X) (hℓ : 0 ≤ ℓ) (hℓW : ℓ * W * L ≤ H)
    (hR : 0 ≤ R) (hRℓ : R * ℓ ≤ 2 * H)
    (hM : 0 ≤ M) (hMH : M ≤ H) (hN : 0 ≤ N) (hNX : N ≤ X)
    (hK : 0 ≤ K) (hKL : K * L ≤ C) (hθ : |θ| ≤ W / H) :
    x * (2 * M) ^ 2 + 2 * ℓ ^ 2 * R ^ 2 * (2 * K * (N + R * ℓ)) +
        2 * (N + 1) * (R * (2 * Real.pi * |θ| * ℓ ^ 2) + ℓ) ^ 2 ≤
      (2000 + 48 * C) * L ^ (-3/4 : ℝ) * H^2 * X := by
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := by linarith
  have hL0 : 0 < L := by linarith
  have hW0 : 0 < W := by linarith
  have hC : 0 ≤ C := (mul_nonneg hK hL0.le).trans hKL
  have he : R * (2 * Real.pi * |θ| * ℓ ^ 2) + ℓ ≤ 17 * H / L := by
    rw [le_div_iff₀ hL0, add_mul]
    have ha : ℓ * L ≤ H :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hℓ hW) hL0.le).trans hℓW
    calc
      _ = 2 * Real.pi * (R * ℓ) * |θ| * ℓ * L + ℓ * L := by ring
      _ ≤ 2 * 4 * (2 * H) * (W / H) * ℓ * L + H := by
        have hp : Real.pi ≤ 4 := Real.pi_lt_four.le
        gcongr
      _ = 16 * (ℓ * W * L) + H := by field_simp; ring
      _ ≤ 17 * H := by linarith
  have ha : x * (2 * M) ^ 2 ≤ 4 * H ^ 2 * X / L := by
    rw [le_div_iff₀ hL0]
    calc
      _ = (x * L) * (2 * M) ^ 2 := by ring
      _ ≤ X * (2 * H) ^ 2 := by gcongr
      _ = _ := by ring
  have hb : 2 * ℓ ^ 2 * R ^ 2 * (2 * K * (N + R * ℓ)) ≤ 48 * C * H ^ 2 * X / L := by
    rw [le_div_iff₀ hL0]
    have hu : N + R * ℓ ≤ 3 * X := by linarith
    calc
      _ = 4 * (R * ℓ) ^ 2 * (K * L) * (N + R * ℓ) := by ring
      _ ≤ 4 * (2 * H) ^ 2 * C * (3 * X) := by gcongr
      _ = _ := by ring
  have hc : 2 * (N + 1) * (R * (2 * Real.pi * |θ| * ℓ ^ 2) + ℓ) ^ 2 ≤
      1156 * H ^ 2 * X / L := by
    have hn : N + 1 ≤ 2 * X := by linarith
    calc
      _ ≤ 2 * (2 * X) * (17 * H / L) ^ 2 := by gcongr
      _ = 1156 * H ^ 2 * X / L / L := by field_simp; ring
      _ ≤ _ := div_le_self (by positivity) hL
  calc
    _ ≤ 4 * H ^ 2 * X / L + 48 * C * H ^ 2 * X / L + 1156 * H ^ 2 * X / L := by
      exact add_le_add (add_le_add ha hb) hc
    _ = (1160 + 48 * C) * L ^ (-(1:ℝ)) * H ^ 2 * X := by
      rw [Real.rpow_neg hL0.le, Real.rpow_one]; ring
    _ ≤ _ := by
      have hpow := Real.rpow_le_rpow_of_exponent_le hL (show -(1:ℝ) ≤ -3/4 by norm_num)
      have hl : 1160 + 48 * C ≤ 2000 + 48 * C := by linarith
      gcongr

private theorem mrInd_scale (P₁ Q₁ Y : ℝ) (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    (d m : ℕ) (hd : 1 ≤ d) (hdP : (d : ℝ) < P₁) :
    mrInd P₁ Q₁ Y (d * m) = mrInd P₁ Q₁ Y m := by
  have key : mrSet P₁ Q₁ Y (d * m) ↔ mrSet P₁ Q₁ Y m := by
    unfold mrSet
    refine forall₂_congr fun j hj => exists_congr fun p => ?_
    constructor
    · rintro ⟨hp, h1, h2, h3⟩
      refine ⟨hp, h1, h2, ?_⟩
      rcases (Nat.Prime.dvd_mul hp).mp h3 with h | h
      · exfalso
        have hpd : p ≤ d := Nat.le_of_dvd (by omega) h
        have hjP : P₁ ≤ mrP P₁ Q₁ j := (mr_scale_order hP hPQ j (Finset.mem_Icc.mp hj).1).1
        have hpd' : (p : ℝ) ≤ d := by exact_mod_cast hpd
        linarith
      · exact h
    · rintro ⟨hp, h1, h2, h3⟩
      exact ⟨hp, h1, h2, Dvd.dvd.mul_left h3 d⟩
  unfold mrInd
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl


end
end GranTwist.Major

namespace GranTwist
open Finset Mr2016 Filter


private theorem major_block {X H C T : ℝ} {g : ℕ → ℂ}
    (s : Scale X H) (hH : 16 ≤ H) (hg : good g)
    (hchar : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ wPar H →
        ∀ Z ℓ : ℕ, X ^ (1/2:ℝ) ≤ Z → (Z:ℝ) ≤ 3*X →
          smallQ H ≤ ℓ → (ℓ:ℝ) ≤ 2*H →
          (∑ x ∈ Icc Z (2*Z), ‖winSum (fun n => masked X H g n * χ (n : ZMod q)) x ℓ /
            (ℓ:ℂ)‖ ^ 2) ≤ C * Z / T)

    (q : ℕ) (hq : 1 ≤ q) (hqW : (q:ℝ) ≤ wPar H)
    (hqP : (q:ℝ) < smallP X)
    (R i : ℕ) :
    let ℓ := q * ⌈smallQ H⌉₊
    let x₀ := q * ⌈X ^ (1/2:ℝ)⌉₊
    (ℓ:ℝ) ≤ H → (R:ℝ) * ℓ ≤ 2 * H → x₀ * 2 ^ i ≤ ⌊X⌋₊ + R * ℓ →
    ∑ u ∈ Ico (x₀ * 2 ^ i) (x₀ * 2 ^ (i + 1)), Major.window (masked X H g) q ℓ u ^ 2 ≤
      (q:ℝ) ^ 2 * (C / T) * ((x₀ * 2 ^ i : ℕ) : ℝ) := by
  intro ℓ x₀ hℓH hRr hi
  have hH0 : 0 < H := by linarith
  have hX0 := hH0.trans_le s.HX
  have hs : ∀ d m : ℕ, 1 ≤ d → d ≤ q → masked X H g (d*m) = g d * masked X H g m := by
    intro d m hd hdq
    have hdP : (d:ℝ) < smallP X := lt_of_le_of_lt (by exact_mod_cast hdq) hqP
    unfold masked
    rw [Major.mrInd_scale _ _ _ s.expP s.PQ d m hd hdP, hg.2, mul_left_comm]
  let V := x₀ * 2 ^ i
  have hV : x₀ * 2 ^ (i+1) = 2 * V := by unfold V; ring
  have hqV : q ∣ V := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hqℓ : q ∣ ℓ := dvd_mul_right _ _
  rw [hV]
  refine Major.block _ g hg.1 q ℓ V (C / T) hq hqV hqℓ hs ?_
  intro d q₀ hq₀ χ hd hdq hq₀q
  have hdq' : d ≤ q := Nat.le_of_dvd hq hdq
  have hwd : (q₀ : ℝ) ≤ wPar H := le_trans (by exact_mod_cast hq₀q) hqW
  have hZl : X ^ (1/2:ℝ) ≤ ((V / d : ℕ):ℝ) := by
    refine le_trans (Nat.le_ceil _) (Nat.cast_le.mpr ?_)
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ hdq').trans (Nat.le_mul_of_pos_right x₀ (by positivity))
  have hZu : ((V / d : ℕ):ℝ) ≤ 3 * X := by
    have hV' : V / d ≤ ⌊X⌋₊ + R * ℓ := (Nat.div_le_self _ _).trans hi
    have hVr : ((V / d : ℕ):ℝ) ≤ (⌊X⌋₊:ℝ) + R * ℓ := by exact_mod_cast hV'
    linarith only [hVr, Nat.floor_le hX0.le, hRr, s.HX]
  have hkl : smallQ H ≤ ((ℓ / d : ℕ):ℝ) := by
    refine le_trans (Nat.le_ceil _) (Nat.cast_le.mpr ?_)
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hdq'
  have hku : ((ℓ / d : ℕ):ℝ) ≤ 2 * H :=
    le_trans (Nat.cast_le.mpr (Nat.div_le_self ℓ d)) (by linarith only [hℓH, hH0])
  refine (hchar q₀ χ hwd _ _ hZl hZu hkl hku).trans_eq ?_
  ring

set_option maxRecDepth 4096 in
private theorem major_at {X H C : ℝ} (T : ℝ) (hT : smallT X = T) {g : ℕ → ℂ}
    (s : Scale X H) (hH : 16 ≤ H) (hC : 0 < C) (hg : good g)
    (hchar : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ wPar H →
        ∀ Z ℓ : ℕ, X ^ (1/2:ℝ) ≤ Z → (Z:ℝ) ≤ 3*X →
          smallQ H ≤ ℓ → (ℓ:ℝ) ≤ 2*H →
          (∑ x ∈ Icc Z (2*Z), ‖winSum (fun n => masked X H g n * χ (n : ZMod q)) x ℓ /
            (ℓ:ℂ)‖ ^ 2) ≤ C * Z / T)
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 1 ≤ q) (hqW : (q:ℝ) ≤ wPar H)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ wPar H / ((q : ℝ) * H)) :
    expL2 (masked X H g) ⌊X⌋₊ ⌊H⌋₊ α ≤
      (2000 + 48 * C) * Real.log H ^ (-3/4 : ℝ) * H^2 * X := by
  let ℓ := q * ⌈smallQ H⌉₊
  let x₀ := q * ⌈X ^ (1/2:ℝ)⌉₊
  let R := 2 * ⌊H⌋₊ / ℓ
  have hX : 1 ≤ X := by linarith only [s.HX,hH]
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := by linarith
  have hQ : 0 < smallQ H := (Real.exp_pos 1).trans_le (s.expP.trans s.PQ)
  have hℓ : 1 ≤ ℓ := Nat.mul_pos hq (Nat.ceil_pos.mpr hQ)
  have hx₀ : 1 ≤ x₀ := Nat.mul_pos hq (Nat.ceil_pos.mpr (by positivity))
  have hR : R * ℓ ≤ 2 * ⌊H⌋₊ := Nat.div_mul_le_self _ _
  have hR' : 2 * ⌊H⌋₊ ≤ R * ℓ + ℓ := (Nat.lt_div_mul_add hℓ).le
  have hRr : (R:ℝ) * ℓ ≤ 2 * H := by
    have ht : (R:ℝ) * ℓ ≤ 2 * (⌊H⌋₊:ℝ) := by exact_mod_cast hR
    linarith [Nat.floor_le hH0.le]
  obtain ⟨hqP, hqT, hxL, hℓW⟩ := Major.sizes hH s hq hqW
  change (x₀:ℝ) * Real.log H ≤ X at hxL
  change (ℓ:ℝ) * wPar H * Real.log H ≤ H at hℓW
  have hw : 1 ≤ wPar H := le_trans (by exact_mod_cast hq) hqW
  have hℓH : (ℓ:ℝ) ≤ H := by
    calc
      _ ≤ ℓ * wPar H := le_mul_of_one_le_right (by positivity) hw
      _ ≤ ℓ * wPar H * Real.log H :=
        le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hw])) s.lh
      _ ≤ _ := hℓW
  have hT0 : 0 < smallT X := by
    unfold smallT
    have hx : 0 < Real.log X := lt_of_lt_of_le zero_lt_one s.lx
    positivity
  have hc : ∀ n, ‖masked X H g n‖ ≤ 1 := by
    intro n
    unfold masked mrInd
    split_ifs <;> simp [hg.1 n]
  rw [hT] at hT0 hqT
  let K := (q:ℝ) ^ 2 * (C / T)
  have hK : 0 ≤ K := by unfold K; positivity
  have hKL : K * Real.log H ≤ C := by
    unfold K
    rw [show (q:ℝ)^2 * (C / T) * Real.log H =
      C * ((q:ℝ)^2 * Real.log H) / T by ring, div_le_iff₀ hT0]
    exact mul_le_mul_of_nonneg_left hqT hC.le
  have hα' : |α - (a:ℝ) / q| ≤ wPar H / H := by
    apply hα.trans
    exact div_le_div_of_nonneg_left (by linarith only [hw]) hH0
      (le_mul_of_one_le_left hH0.le (by exact_mod_cast hq))
  refine le_trans (Major.core (masked X H g) hc α a q ⌊X⌋₊ ⌊H⌋₊ ℓ R x₀ hq hℓ hR hR'
    hx₀ K hK ?_) ?_
  · exact fun i hi => major_block s hH hg hchar q hq hqW hqP R i hℓH hRr hi
  · rw [Nat.cast_add, Nat.cast_mul R ℓ]
    exact Major.payment (K:=K) (C:=C) (θ:=α - (a:ℝ)/q) (M:=⌊H⌋₊) (N:=⌊X⌋₊)
      (L:=Real.log H) (x:=x₀) (ℓ:=ℓ) (R:=R) (W:=wPar H) hX (by linarith only [hH]) s.HX s.lh hw (by positivity) hxL (by positivity)
      hℓW (by positivity) hRr (by positivity) (Nat.floor_le hH0.le) (by positivity)
      (Nat.floor_le hX0.le) hK hKL hα'

theorem major_mask (hGRH : GRH) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, shortRange X H →
        ∀ T : ℝ, X ^ (21/20:ℝ) ≤ |T| → |T| ≤ X^4 →
        ∀ g : ℕ → ℂ, good g → primePhase g H T →
        ∀ (α : ℝ) (a : ℤ) (q : ℕ), 1 ≤ q → (q:ℝ) ≤ wPar H → Int.gcd a q = 1 →
          |α - (a : ℝ) / (q : ℝ)| ≤ wPar H / ((q : ℝ) * H) →
          expL2 (masked X H g) ⌊X⌋₊ ⌊H⌋₊ α ≤ C * Real.log H ^ (-3/4 : ℝ) * H^2 * X := by
  obtain ⟨C, hC, hc⟩ := char_window hGRH
  refine ⟨2000 + 48*C, by positivity, ?_⟩
  filter_upwards [hc, scale] with X hX hs
  intro H hH T hT hT' g hg hp α a q hq hqW _ hα
  exact major_at (smallT X) rfl (hs H hH) hH.1 hC hg (hX H hH T hT hT' g hg hp) α a q hq hqW hα

end GranTwist
