import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34

/-!
The two averaged estimates follow from the all-moduli power mean of
Goldbach #2711.  We allow real endpoints by reserving half the exponent
margin for the rounding error and bounding the initial finite range separately.
-/

open Finset

namespace Dwork.Tau.FKM

theorem tau3_eq (n : ℕ) :
    (∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ)) = (tau3 n : ℝ) := by
  rw [tau3, Nat.cast_sum]
  exact (Nat.sum_divisorsAntidiagonal (n := n) (fun _ j => (j.divisors.card : ℝ))).symm.trans
    (Nat.sum_divisorsAntidiagonal' (n := n) (fun _ j => (j.divisors.card : ℝ)))

theorem dev_eq_dvd (a : ℤ) {q : ℕ} (hq : 0 < q) (X : ℕ) :
    Mean.dev a q (APCount X q) =
      (let τ₃ : ℕ → ℝ := fun n =>
         ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ)
       (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), τ₃ n) -
        (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), τ₃ n)) := by
  rw [Mean.dev_eq a hq]
  simp only [tau3_eq, Int.dvd_iff_emod_eq_zero]

private lemma range_floor {θ ε x : ℝ} (hθ : θ ≤ 1) (hε : 0 < ε)
    (hx : 3 ≤ x) (hlarge : Real.exp (2 * Real.log 2 / ε) ≤ x) :
    x ^ (θ - ε) ≤ (⌊x⌋₊ : ℝ) ^ (θ - ε / 2) := by
  have hx0 : 0 < x := by linarith
  have hY := Nat.lt_floor_add_one x
  have hF : (2 : ℝ) ≤ ⌊x⌋₊ := by linarith
  have hF0 : (0 : ℝ) < ⌊x⌋₊ := by linarith
  have h₁ := Real.log_le_log hF0 (Nat.floor_le hx0.le)
  have h₂ := Real.log_le_log hx0 (show x ≤ 2 * (⌊x⌋₊ : ℝ) by linarith)
  rw [Real.log_mul (by norm_num) hF0.ne'] at h₂
  have h₃ := Real.log_le_log (Real.exp_pos _) hlarge
  rw [Real.log_exp, div_le_iff₀ hε] at h₃
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hF0, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1 - (θ - ε / 2) by linarith)]

private lemma log_floor {x A : ℝ} (hx : 3 ≤ x) (hA : 0 < A) :
    (Real.log x)^A ≤ (2 : ℝ)^A * (Real.log ⌊x⌋₊)^A := by
  have hx0 : 0 < x := by linarith
  have hY := Nat.lt_floor_add_one x
  have hF : (2 : ℝ) ≤ ⌊x⌋₊ := by linarith
  have hFlog : 0 ≤ Real.log ⌊x⌋₊ := Real.log_nonneg (by linarith)
  have h₂ := Real.log_le_log hx0 (show x ≤ (⌊x⌋₊ : ℝ)^2 by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  rw [← Real.mul_rpow (by norm_num) hFlog]
  exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h₂ hA.le

/-- Pass from natural cutoffs to real cutoffs, allowing arbitrary finite initial values. -/
theorem lift_floor (F : ℕ → ℕ → ℝ) {θ ε A : ℝ} (hθ : θ ≤ 1)
    (hε : 0 < ε) (hA : 0 < A)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 3 ≤ X → 1 ≤ Q →
      (Q : ℝ) ≤ (X : ℝ) ^ (θ - ε / 2) →
      F X Q ≤ C * X / (Real.log X)^A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (Q : ℕ), 3 ≤ x → 1 ≤ Q →
      (Q : ℝ) ≤ x ^ (θ - ε) → F ⌊x⌋₊ Q ≤ C * x / (Real.log x)^A := by
  obtain ⟨C,hC,H⟩ := h
  let T := ⌈Real.exp (2 * Real.log 2 / ε)⌉₊
  let M (p : ℕ × ℕ) := |F p.1 p.2| * (Real.log ((p.1 : ℝ) + 1))^A
  let S := Icc 1 T ×ˢ Icc 1 T
  let D := ∑ p ∈ S, M p
  refine ⟨max ((2:ℝ)^A * C) D, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro x Q hx hQ hq
  have hx0 : 0 < x := by linarith
  have hxl := Real.log_pos (show 1 < x by linarith)
  have hf : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl := Real.log_pos (show (1 : ℝ) < ⌊x⌋₊ by exact_mod_cast (show 1 < ⌊x⌋₊ by omega))
  rw [le_div_iff₀ (by positivity)]
  by_cases hb : Real.exp (2 * Real.log 2 / ε) ≤ x
  · have H' := H ⌊x⌋₊ Q hf hQ (hq.trans (range_floor hθ hε hx hb))
    rw [le_div_iff₀ (by positivity)] at H'
    by_cases hF : 0 ≤ F ⌊x⌋₊ Q
    · calc
        _ ≤ F ⌊x⌋₊ Q * ((2:ℝ)^A * (Real.log ⌊x⌋₊)^A) :=
          mul_le_mul_of_nonneg_left (log_floor hx hA) hF
        _ = (2:ℝ)^A * (F ⌊x⌋₊ Q * (Real.log ⌊x⌋₊)^A) := by ring
        _ ≤ (2:ℝ)^A * (C * x) := mul_le_mul_of_nonneg_left
          (H'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx0.le) hC.le)) (by positivity)
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hF) (by positivity)).trans
        (mul_nonneg ((show 0 ≤ (2:ℝ)^A * C by positivity).trans (le_max_left _ _)) hx0.le)
  · have ht : x ≤ (T : ℝ) := (le_of_not_ge hb).trans (Nat.le_ceil _)
    have hu := Nat.floor_le_of_le ht
    have hv : Q ≤ T := by
      have hQx : (Q : ℝ) ≤ x := hq.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (show θ - ε ≤ 1 by linarith)).trans_eq
          (Real.rpow_one x))
      exact_mod_cast hQx.trans ht
    have hm (p : ℕ × ℕ) (_ : p ∈ S) : 0 ≤ M p :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Real.log_nonneg (by simp)) _)
    calc
      _ ≤ M (⌊x⌋₊, Q) := mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow hxl.le (Real.log_le_log hx0 (Nat.lt_floor_add_one x).le) hA.le)
        (by positivity) (abs_nonneg _)
      _ ≤ D := single_le_sum hm (mem_product.mpr
        ⟨mem_Icc.mpr ⟨by omega,hu⟩, mem_Icc.mpr ⟨hQ,hv⟩⟩)
      _ ≤ max ((2:ℝ)^A * C) D := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right
        ((show 0 ≤ (2:ℝ)^A * C by positivity).trans (le_max_left _ _)) (by linarith)

private theorem real_mean {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (Q : ℕ), 3 ≤ x → 1 ≤ Q →
      (Q : ℝ) ≤ x ^ ((9:ℝ) / 17 - ε) →
      (∑ q ∈ Mean.mods a Q, |Mean.dev a q (APCount ⌊x⌋₊ q)|) ≤ C * x / (Real.log x)^A := by
  obtain ⟨δ,hδ,C,hC,H⟩ := Mean.power_mean (half_pos hε) (Mean.energy_bound ha)
  apply lift_floor (fun X Q => ∑ q ∈ Mean.mods a Q, |Mean.dev a q (APCount X q)|)
    (θ := (9:ℝ)/17) (by norm_num) hε hA
  refine ⟨C * ((δ / A)^A)⁻¹, by positivity, ?_⟩
  intro X Q hX hQ hq
  have hX' : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  refine (H X Q hX hQ hq).trans ?_
  have hlog := mul_le_mul_of_nonneg_left (Mean.power_log hX' hδ hA) hC.le
  rwa [Real.rpow_neg (Real.log_pos hX').le, ← mul_assoc, ← mul_assoc,
    ← div_eq_mul_inv] at hlog

private theorem real_subset {a : ℤ} {X Q : ℕ} {S : Finset ℕ} (hS : S ⊆ Mean.mods a Q) :
    (letI := Classical.propDecidable
     let τ₃ : ℕ → ℝ := fun n =>
       ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ)
     ∑ q ∈ S,
        |(∑ n ∈ (Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), τ₃ n) -
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), τ₃ n)|) ≤
      (∑ q ∈ Mean.mods a Q, |Mean.dev a q (APCount X q)|) := by
  refine le_trans (b := ∑ q ∈ S, |Mean.dev a q (APCount X q)|) ?_
    (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => abs_nonneg _)
  refine le_of_eq (sum_congr rfl ?_)
  intro q hq
  have hq' : 0 < q := (mem_Icc.mp (mem_filter.mp (hS hq)).1).1
  rw [dev_eq_dvd a hq']
  dsimp only
  rw [filter_congr_decidable (Icc 1 X) (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) _,
    filter_congr_decidable (Icc 1 X) (fun n : ℕ => Nat.Coprime n q) _]

def Averages : Prop :=
letI := Classical.propDecidable;
(∀ (a : ℤ), a ≠ 0 →
  ∀ (ε A : ℝ), 0 < ε → 0 < A →
    ∃ C_avg : ℝ, 0 < C_avg ∧
      ∀ (x Q : ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((9 : ℝ) / 17) - ε)) →
        (let τ₃ : ℕ → ℝ := fun n =>
           ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ);
         ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter
           (fun q : ℕ => q.Prime ∧ Nat.Coprime q (Int.natAbs a)),
           |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), τ₃ n) -
            (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), τ₃ n)| ≤
         C_avg * x / ((Real.log x) ^ A))) ∧
(∀ (a : ℤ), a ≠ 0 →
  ∀ (ε A : ℝ), 0 < ε → 0 < A →
    ∃ C_hb : ℝ, 0 < C_hb ∧
      ∀ (x Q : ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((11 : ℝ) / 21) - ε)) →
        (let τ₃ : ℕ → ℝ := fun n =>
           ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ);
         ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
           |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), τ₃ n) -
            (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), τ₃ n)| ≤
         C_hb * x / ((Real.log x) ^ A)))

theorem averages : Averages := by
  unfold Averages
  constructor
  · intro a ha ε A hε hA
    obtain ⟨C,hC,H⟩ := real_mean ha hε hA
    refine ⟨C,hC,?_⟩
    intro x Q hx hQ hqx
    have hQ' : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hQ)
    refine le_trans (real_subset (a := a) (X := ⌊x⌋₊) ?_)
      (H x ⌊Q⌋₊ hx hQ' ((Nat.floor_le (by linarith : 0 ≤ Q)).trans hqx))
    intro q hq
    rw [filter_congr_decidable (Icc 1 ⌊Q⌋₊)
      (fun q : ℕ => q.Prime ∧ q.Coprime a.natAbs) _, mem_filter] at hq
    obtain ⟨hI,_,hc⟩ := hq
    exact mem_filter.mpr ⟨hI,hc.symm⟩
  · intro a ha ε A hε hA
    obtain ⟨C,hC,H⟩ := real_mean ha hε hA
    refine ⟨C,hC,?_⟩
    intro x Q hx hQ hqx
    have hQ' : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hQ)
    have hq : Q ≤ x ^ ((9:ℝ)/17 - ε) :=
      hqx.trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith : (11:ℝ) / 21 - ε ≤ 9 / 17 - ε))
    refine le_trans (real_subset (a := a) (X := ⌊x⌋₊) ?_)
      (H x ⌊Q⌋₊ hx hQ' ((Nat.floor_le (by linarith : 0 ≤ Q)).trans hq))
    intro q hq'
    rw [filter_congr_decidable (Icc 1 ⌊Q⌋₊)
      (fun q : ℕ => q.Coprime a.natAbs) _, mem_filter] at hq'
    obtain ⟨hI,hc⟩ := hq'
    exact mem_filter.mpr ⟨hI,hc.symm⟩

end Dwork.Tau.FKM
