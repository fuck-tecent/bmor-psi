import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.FourierPT

/-! Finite Cauchy inequalities, norm estimates in one window and duality
between the Fourier supremum and the Fourier absolute sum. -/

noncomputable section
namespace ShortAP.Window
open Finset
open scoped BigOperators

section Fourth

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {u v : ℝ}

theorem sq_mix (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : (∑ x, (a x)^2) ≤ u^2) (hb : (∑ x, (b x)^2) ≤ v^2) :
    (∑ x, a x * b x) ≤ u*v := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  exact mul_le_mul ((Real.sqrt_le_left hu).mpr ha) ((Real.sqrt_le_left hv).mpr hb)
    (Real.sqrt_nonneg _) hu

theorem four_mix (ha : (∑ x, (a x)^4) ≤ u^4) (hb : (∑ x, (b x)^4) ≤ v^4) :
    (∑ x, (a x)^2*(b x)^2) ≤ u^2*v^2 := by
  apply sq_mix (sq_nonneg u) (sq_nonneg v)
  · simpa only [← pow_mul] using ha
  · simpa only [← pow_mul] using hb

theorem sum_two_sq (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : (∑ x, (a x)^2) ≤ u^2) (hb : (∑ x, (b x)^2) ≤ v^2) :
    (∑ x, (a x + b x)^2) ≤ (u+v)^2 := by
  have hm := sq_mix hu hv ha hb
  simp_rw [show ∀ x, (a x + b x)^2 = (a x)^2 + 2*(a x*b x) + (b x)^2 by intro x; ring,
    sum_add_distrib, ← mul_sum]
  linarith

theorem sum_two_four (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : (∑ x, (a x)^4) ≤ u^4) (hb : (∑ x, (b x)^4) ≤ v^4) :
    (∑ x, (a x + b x)^4) ≤ (u+v)^4 := by
  have ha' : (∑ x, ((a x)^2)^2) ≤ (u^2)^2 := by simpa only [← pow_mul] using ha
  have hb' : (∑ x, ((b x)^2)^2) ≤ (v^2)^2 := by simpa only [← pow_mul] using hb
  have hmid : (∑ x, (2 * (a x * b x))^2) ≤ (2*(u*v))^2 := by
    simp only [mul_pow, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (four_mix ha hb) (sq_nonneg _)
  have h1 := sum_two_sq (sq_nonneg u) (show 0 ≤ 2*(u*v) by positivity) ha' hmid
  have h2 := sum_two_sq (show 0 ≤ u^2 + 2*(u*v) by positivity) (sq_nonneg v) h1 hb'
  simpa only [show ∀ x y : ℝ, (x^2 + 2*(x*y) + y^2)^2 = (x+y)^4 by intro x y; ring] using h2

end Fourth

variable {q : ℕ} [NeZero q] {σ : ℝ} {w f d : ZMod q → ℝ}

/-- Weighted Cauchy using no division by the possibly vanishing weight. -/
theorem weighted (h : ZMod q → ℝ) (hfw : ∀ z, |f z| ≤ w z) :
    (𝔼 z, f z * h z)^2 ≤ density w * (𝔼 z, w z * (h z)^2) := by
  have hw (z) := (abs_nonneg _).trans (hfw z)
  have hle : |𝔼 z, f z * h z| ≤ 𝔼 z, w z * |h z| := by
    calc
      _ ≤ 𝔼 z, |f z*h z| := by
        rw [expect_eq_sum_div_card, expect_eq_sum_div_card, abs_div,
          show |((univ : Finset (ZMod q)).card : ℝ)| = ↑(univ : Finset (ZMod q)).card from
            abs_of_nonneg (Nat.cast_nonneg _)]
        exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ _ := expect_le_expect (fun z _ => by rw [abs_mul]; gcongr; exact hfw z)
  have hc := expect_mul_sq_le_sq_mul_sq univ (fun z => Real.sqrt (w z))
    (fun z => Real.sqrt (w z) * |h z|)
  simp only [← mul_assoc, Real.mul_self_sqrt (hw _), Real.sq_sqrt (hw _), mul_pow, sq_abs] at hc
  rw [← sq_abs (𝔼 z, f z*h z)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans hc

theorem energy_mono (hf : ∀ x, 0 ≤ f x) (hfw : ∀ x, f x ≤ w x) :
    energy f ≤ energy w := by
  have hT (z : ZMod q) : 0 ≤ T f z :=
    expect_nonneg fun i _ => expect_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hf _) (hf _)) (hf _)
  have hw (x) := (hf x).trans (hfw x)
  refine expect_le_expect fun z _ => mul_le_mul (hfw _) ?_ (hT _) (hw _)
  exact expect_le_expect fun i _ => expect_le_expect fun j _ =>
    mul_le_mul (mul_le_mul (hfw _) (hfw _) (hf _) (hw _)) (hfw _) (hf _) (mul_nonneg (hw _) (hw _))

theorem bounded_sq (hd : ∀ z, 0 ≤ d z) (hd' : ∀ z, d z ≤ 1) :
    (𝔼 z, d z ^ 2) ≤ 1 := by
  refine (expect_le_expect (g := fun _ => (1:ℝ)) ?_).trans_eq (Fintype.expect_const _)
  intro z _
  exact pow_le_one₀ (hd _) (hd' _)

theorem bounded_energy (hd : ∀ z, 0 ≤ d z) (hd' : ∀ z, d z ≤ 1) :
    energy d ≤ 1 := by
  refine (energy_mono (w := fun _ => (1:ℝ)) hd hd').trans_eq ?_
  simp [energy, T]

theorem coeff_of_energy {h : ZMod q → ℝ} (hs : 0 ≤ σ) (hh : energy h ≤ σ^4)
    (ξ : ZMod q) : ‖hat h ξ‖ ≤ σ := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hs
  rw [energy_eq] at hh
  exact (single_le_sum (f := fun t => ‖hat h t‖^4)
      (fun _ _ => by positivity) (mem_univ ξ)).trans hh

theorem density_diff (hg : ∀ ξ, ‖hat (f-d) ξ‖ ≤ σ) : |density f - density d| ≤ σ := by
  have h := hg 0
  rw [hat_sub, hat_zero, hat_zero, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

theorem density_le (hs : 0 ≤ σ) (hs' : σ ≤ 1) (hw : energy (Δ w) ≤ σ^4) :
    density w ≤ 2 := by
  have hm : |density w - density (fun _ => 1)| ≤ σ :=
    density_diff (f := w) (d := fun _ => 1) (coeff_of_energy hs hw)
  rw [show density (fun _ : ZMod q => (1:ℝ)) = 1 from Fintype.expect_const _] at hm
  linarith [(abs_le.mp hm).2]

theorem energy_shift (hs : 0 ≤ σ) (hs' : σ ≤ 1) (hw : energy (Δ w) ≤ σ^4) :
    energy w ≤ 2^4 := by
  have h1 : (∑ ξ : ZMod q, ‖hat (fun _ => 1) ξ‖^4) ≤ (1:ℝ)^4 := by
    rw [← energy_eq, one_pow]
    exact bounded_energy (fun _ => zero_le_one) (fun _ => le_rfl)
  have hΔ : (∑ ξ, ‖hat (Δ w) ξ‖^4) ≤ (1:ℝ)^4 := by
    rw [← energy_eq]
    exact hw.trans (pow_le_pow_left₀ hs hs' _)
  rw [energy_eq]
  refine (sum_le_sum ?_).trans ((sum_two_four zero_le_one zero_le_one hΔ h1).trans_eq ?_)
  · intro ξ _
    have hξ : hat w ξ = hat (Δ w) ξ + hat (fun _ => 1) ξ := by
      rw [← hat_add, show Δ w + (fun _ => 1) = w from
        funext fun z => by rw [Pi.add_apply, Δ, sub_add_cancel]]
    rw [hξ]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
  · norm_num

theorem energy_sub (hf : energy f ≤ 2^4) (hd : energy d ≤ 1) : energy (f-d) ≤ 3^4 := by
  rw [energy_eq] at hf hd ⊢
  have hd' : (∑ ξ, ‖hat d ξ‖^4) ≤ (1:ℝ)^4 := by rwa [one_pow]
  refine (sum_le_sum ?_).trans ((sum_two_four (by norm_num : (0:ℝ) ≤ 2)
    zero_le_one hf hd').trans_eq ?_)
  · intro ξ _
    rw [hat_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
  · norm_num

theorem pair_bound {a b : ZMod q → ℝ} {M L : ℝ} (hM : 0 ≤ M)
    (ha : ∀ ξ, ‖hat a ξ‖ ≤ M) (hb : (∑ ξ, ‖hat b ξ‖) ≤ L) :
    |𝔼 z, a z * b z| ≤ M*L := by
  refine (abs_expect_mul_le a b).trans ?_
  calc
    _ ≤ ∑ ξ, M * ‖hat b ξ‖ := sum_le_sum fun ξ _ =>
      mul_le_mul_of_nonneg_right (ha ξ) (norm_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb hM

theorem product_bound {a b : ZMod q → ℝ} {M L : ℝ} (hM : 0 ≤ M)
    (ha : ∀ ξ, ‖hat a ξ‖ ≤ M) (hb : (∑ ξ, ‖hat b ξ‖) ≤ L)
    (ξ : ZMod q) : ‖hat (a*b) ξ‖ ≤ M*L := by
  rw [hat_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r, M * ‖hat b r‖ := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb hM

/-- The signed term is retained, so its cancellation is available when
taking the average over windows. -/
theorem signed_change {u v : ZMod q → ℝ} {M L : ℝ} (hs : 0 ≤ σ)
    (hw : energy (Δ w) ≤ σ^4) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hu : ∀ ξ, ‖hat (fun z => Δ w z * u z) ξ‖ ≤ M*σ)
    (hr : (∑ ξ, ‖hat (v-u) ξ‖) ≤ L) :
    (𝔼 z, w z * (v z)^2) ≤ (𝔼 z, (v z)^2) + (𝔼 z, Δ w z * (u z)^2) +
      (2*M*L+L^2)*σ := by
  let r := v-u
  have h1 : (𝔼 z, (Δ w z*u z)*r z) ≤ M*σ*L :=
    (le_abs_self _).trans (pair_bound (by positivity : 0 ≤ M*σ) hu hr)
  have h2 : (𝔼 z, (Δ w z*r z)*r z) ≤ σ*L*L :=
    (le_abs_self _).trans (pair_bound (a := Δ w * r) (b := r) (by positivity : 0 ≤ σ*L)
      (product_bound hs (coeff_of_energy hs hw) hr) hr)
  have he (z : ZMod q) : w z * (v z)^2 = (v z)^2 + Δ w z * (u z)^2 +
      2*((Δ w z*u z)*r z) + (Δ w z*r z)*r z := by
    simp only [Δ, r, Pi.sub_apply]
    ring
  simp_rw [he, expect_add_distrib, ← mul_expect]
  linarith

end ShortAP.Window
