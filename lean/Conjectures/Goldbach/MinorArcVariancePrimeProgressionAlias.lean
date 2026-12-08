import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.DeepThreeQuartersFromFareyError
import Conjectures.Goldbach.ExplicitPsiSubTheta

section

open MeasureTheory Finset Set AddCircle
open scoped BigOperators Interval Topology

namespace MinorArcVarianceProof

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_nat_mul (t : ℝ) (n : ℕ) : phase ((n : ℝ) * t) = phase t ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_fourier (n : ℤ) (t : ℝ) :
    fourier (T := 1) n (t : AddCircle (1 : ℝ)) = phase ((n : ℝ) * t) := by
  rw [fourier_coe_apply, phase]
  congr 1
  push_cast
  ring

theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

noncomputable def bump (a v : ℝ) : ℝ := (a + |v|)⁻¹

theorem bump_nonneg {a : ℝ} (ha : 0 < a) (v : ℝ) : 0 ≤ bump a v := by
  unfold bump
  positivity

theorem bump_continuous {a : ℝ} (ha : 0 < a) : Continuous (bump a) := by
  unfold bump
  exact (continuous_const.add continuous_abs).inv₀ fun v => (by positivity : 0 < a + |v|).ne'

theorem bump_integral {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ x in (0 : ℝ)..1, bump a (x - c)) ≤ 2 * Real.log ((a + 1) / a) := by
  let u : ℝ := max 0 (min c 1)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : u ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  have hdist (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |x - u| ≤ |x - c| := by
    rcases le_or_gt c 0 with hc | hc
    · have he : u = 0 := max_eq_left ((min_le_left _ _).trans hc)
      rw [he, sub_zero, abs_of_nonneg hx.1, abs_of_nonneg (by linarith [hx.1])]
      linarith
    · rcases le_or_gt c 1 with hc' | hc'
      · simp [u, min_eq_left hc', max_eq_right hc.le]
      · have he : u = 1 := by dsimp only [u]; rw [min_eq_right hc'.le, max_eq_right zero_le_one]
        rw [he, abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hx.2])]
        linarith [hx.2]
  have hc₁ (v : ℝ) : Continuous (fun x : ℝ => bump a (x - v)) :=
    (bump_continuous ha).comp (continuous_id.sub continuous_const)
  have hred : (∫ x in (0 : ℝ)..1, bump a (x - c)) ≤ ∫ x in (0 : ℝ)..1, bump a (x - u) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hc₁ c).intervalIntegrable _ _) ((hc₁ u).intervalIntegrable _ _)
    intro x hx
    exact inv_anti₀ (by positivity) (add_le_add_right (hdist x hx) _)
  have hlog (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) :
      (∫ x in (0 : ℝ)..d, (a + x)⁻¹) ≤ Real.log ((a + 1) / a) := by
    rw [intervalIntegral.integral_comp_add_left (f := fun v : ℝ => v⁻¹) a, add_zero,
      integral_inv_of_pos ha (by positivity)]
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ha.le)
  have hl : (∫ x in (0 : ℝ)..u, bump a (x - u)) ≤ Real.log ((a + 1) / a) := by
    have H : (∫ x in (0 : ℝ)..u, bump a (x - u)) = ∫ x in (0 : ℝ)..u, (a + (u - x))⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu0] at hx
      change (a + |x - u|)⁻¹ = (a + (u - x))⁻¹
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    rw [H, intervalIntegral.integral_comp_sub_left (f := fun v : ℝ => (a + v)⁻¹) u,
      sub_self, sub_zero]
    exact hlog u hu0 hu1
  have hr : (∫ x in u..(1 : ℝ), bump a (x - u)) ≤ Real.log ((a + 1) / a) := by
    have H : (∫ x in u..(1 : ℝ), bump a (x - u)) = ∫ x in u..(1 : ℝ), (a + (x - u))⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu1] at hx
      change (a + |x - u|)⁻¹ = (a + (x - u))⁻¹
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    rw [H, intervalIntegral.integral_comp_sub_right (f := fun v : ℝ => (a + v)⁻¹) u, sub_self]
    exact hlog _ (sub_nonneg.mpr hu1) (by linarith)
  apply hred.trans
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hc₁ u).intervalIntegrable 0 u) ((hc₁ u).intervalIntegrable u 1)]
  linarith

theorem bump_mul_le {a : ℝ} (ha : 0 < a) (x u v : ℝ) :
    bump a (x - u) * bump a (x - v) ≤
      bump a (u - v) * (bump a (x - u) + bump a (x - v)) := by
  have h : a + |u - v| ≤ (a + |x - u|) + (a + |x - v|) := by
    have hdist := abs_sub_le u x v
    rw [abs_sub_comm u x] at hdist
    linarith
  unfold bump
  have hu : 0 < a + |x - u| := by positivity
  have hv : 0 < a + |x - v| := by positivity
  have hd : 0 < a + |u - v| := by positivity
  field_simp [hu.ne', hv.ne', hd.ne']
  nlinarith

theorem chord_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    4 * min s (1 - s) ≤ ‖phase (-s) - 1‖ := by
  let d := min s (1 - s)
  have hd0 : 0 ≤ d := le_min hs.1 (sub_nonneg.mpr hs.2)
  have hd1 : d ≤ 1 / 2 := by
    dsimp [d]
    rcases le_or_gt s (1-s) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h.le]; linarith
  have hsym : Real.sin (Real.pi * s) = Real.sin (Real.pi * d) := by
    rcases le_or_gt s (1-s) with h | h
    · dsimp only [d]; rw [min_eq_left h]
    · dsimp only [d]; rw [min_eq_right h.le, mul_sub, mul_one, Real.sin_pi_sub]
  have hsin := Real.mul_le_sin (x := Real.pi * d) (by positivity)
    (by nlinarith [Real.pi_pos])
  have hlin : 2 / Real.pi * (Real.pi * d) = 2 * d := by field_simp
  rw [hlin] at hsin
  have harg : (((2 * Real.pi * -s : ℝ) : ℂ) * Complex.I) =
      Complex.I * ((-(2 * Real.pi * s) : ℝ) : ℂ) := by push_cast; ring
  rw [phase, harg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hhalf : -(2 * Real.pi * s) / 2 = -(Real.pi * s) := by ring
  rw [hhalf, Real.sin_neg, hsym, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg]
  rw [abs_of_nonneg ((by positivity : 0 ≤ 2 * d).trans hsin)]
  dsimp [d] at hsin ⊢
  linarith

noncomputable def kernel (X L : ℕ) (s : ℝ) : ℂ :=
  ∑ n ∈ Ico (L + 1) (X + 1), (Real.exp ((n : ℝ) / X) : ℂ) * phase (-(n : ℝ) * s)

theorem kernel_continuous (X L : ℕ) : Continuous (kernel X L) := by
  unfold kernel
  exact continuous_finsetSum _ fun n _ => continuous_const.mul
    (phase_continuous.comp (continuous_const.mul continuous_id))

theorem kernel_bound {X L : ℕ} (hX : 1 ≤ X) (hL : L ≤ X) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖kernel X L s‖ ≤ (4 * Real.exp 2) *
      (bump ((X : ℝ)⁻¹) s + bump ((X : ℝ)⁻¹) (s - 1)) := by
  let a : ℝ := (X : ℝ)⁻¹
  let R := Real.exp a
  let z : ℂ := (R : ℂ) * phase (-s)
  let d := min s (1 - s)
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 1 + a ≤ R := by simpa [add_comm, R] using Real.add_one_le_exp a
  have hzn : ‖z‖ = R := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), phase_norm, mul_one]
  have hzlo : R - 1 ≤ ‖z - 1‖ := by
    simpa [hzn] using (norm_sub_norm_le z (1 : ℂ))
  have hu : ‖phase (-s) - z‖ = R - 1 := by
    have he : phase (-s) - z = ((1 - R : ℝ) : ℂ) * phase (-s) := by unfold z; push_cast; ring
    rw [he, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  have hdist : a + d ≤ 2 * ‖z - 1‖ := by
    have hh : ‖phase (-s) - 1‖ ≤ ‖phase (-s) - z‖ + ‖z - 1‖ := by
      rw [show phase (-s) - 1 = (phase (-s) - z) + (z - 1) by ring]
      exact norm_add_le _ _
    rw [hu] at hh
    have hb := (chord_le s hs).trans hh
    change 4 * d ≤ _ at hb
    linarith
  have hpow (k : ℕ) (hk : k ≤ X+1) : ‖z ^ k‖ ≤ Real.exp 2 := by
    rw [norm_pow, hzn]
    dsimp only [R]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hkc : (k : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast hk
    have hxb : (0 : ℝ) < X := by linarith
    change (k : ℝ) * (X : ℝ)⁻¹ ≤ 2
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hxb).mpr (by linarith)
  have hgeom : kernel X L s = ∑ n ∈ Ico (L + 1) (X + 1), z ^ n := by
    unfold kernel
    apply sum_congr rfl
    intro n hn
    have hp : -(n : ℝ) * s = (n : ℝ) * (-s) := by ring
    have he : (n : ℝ) / X = (n : ℝ) * a := by simp [a, div_eq_mul_inv]
    dsimp only [z, R]
    rw [hp, phase_nat_mul, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, he]
  have hprod : ‖kernel X L s‖ * ‖z - 1‖ ≤ 2 * Real.exp 2 := by
    rw [← norm_mul, hgeom, geom_sum_Ico_mul z (Nat.succ_le_succ hL)]
    exact (norm_sub_le _ _).trans (by linarith [hpow (X+1) le_rfl, hpow (L+1) (Nat.succ_le_succ hL)])
  have hd : 0 ≤ d := le_min hs.1 (sub_nonneg.mpr hs.2)
  have hm : ‖kernel X L s‖ ≤ 4 * Real.exp 2 / (a + d) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hdist (norm_nonneg (kernel X L s))
    linarith
  apply hm.trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_or_gt s (1-s) with h | h
  · dsimp only [d]; rw [min_eq_left h]
    have h₀ : (a + s)⁻¹ = bump a s := by rw [bump, abs_of_nonneg hs.1]
    rw [h₀]
    exact le_add_of_nonneg_right (bump_nonneg ha _)
  · dsimp only [d]; rw [min_eq_right h.le]
    have h₁ : (a + (1-s))⁻¹ = bump a (s-1) := by rw [bump, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
    rw [h₁]
    exact le_add_of_nonneg_left (bump_nonneg ha _)

end MinorArcVarianceProof

end

section

open MeasureTheory Finset
open scoped BigOperators

namespace MinorArcVarianceProof

abbrev Center := Σ _ : ℕ, ℕ × ℕ

def centers (Q : ℕ) : Finset Center :=
  (Icc 1 Q).sigma fun q => ((range q).filter (fun a => q.Coprime a)) ×ˢ (range 4)

noncomputable def center (i : Center) : ℝ := (i.2.1 : ℝ) / i.1 + (i.2.2 : ℝ)

def numerator (i : Center) : ℕ := i.2.1 + i.2.2 * i.1

noncomputable def centerWeight (i : Center) : ℝ := ((i.1.totient : ℝ))⁻¹

theorem center_mem {Q : ℕ} {i : Center} :
    i ∈ centers Q ↔ (1 ≤ i.1 ∧ i.1 ≤ Q) ∧
      (i.2.1 < i.1 ∧ i.1.Coprime i.2.1) ∧ i.2.2 < 4 := by
  rcases i with ⟨q,a,j⟩
  simp only [centers, mem_sigma, mem_Icc, mem_product, mem_filter, mem_range]

theorem center_fraction (i : Center) (hq : 0 < i.1) :
    center i = (numerator i : ℝ) / (i.1 : ℝ) := by
  unfold center numerator
  push_cast
  field_simp [show (i.1 : ℝ) ≠ 0 by positivity]

theorem center_weight_sum (Q : ℕ) :
    (∑ i ∈ centers Q, centerWeight i) ≤ 4 * (Q : ℝ) := by
  unfold centers
  rw [sum_sigma]
  calc
    _ = ∑ q ∈ Icc 1 Q, (4 : ℝ) := by
      apply sum_congr rfl
      intro q hq
      change (∑ _s ∈ ((range q).filter (fun a => q.Coprime a)) ×ˢ (range 4),
        (q.totient : ℝ)⁻¹) = 4
      rw [sum_const, card_product, ← Nat.totient_eq_card_coprime, card_range, nsmul_eq_mul]
      push_cast
      have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hq).1
      change (q.totient : ℝ) * 4 * (q.totient : ℝ)⁻¹ = 4
      field_simp
    _ ≤ 4 * (Q : ℝ) := by
      rw [sum_const, Nat.card_Icc, show Q + 1 - 1 = Q by omega, nsmul_eq_mul, mul_comm]

theorem center_ne_of_ne {Q : ℕ} {i j : Center} (hi : i ∈ centers Q) (hj : j ∈ centers Q)
    (hij : i ≠ j) : center i ≠ center j := by
  intro h
  have hi' := center_mem.mp hi
  have hj' := center_mem.mp hj
  have hq : 0 < i.1 := hi'.1.1
  have hq' : 0 < j.1 := hj'.1.1
  have hp : (numerator i : ℝ) * (j.1 : ℝ) = (numerator j : ℝ) * (i.1 : ℝ) :=
    (div_eq_div_iff (by positivity) (by positivity)).mp
      ((center_fraction i hq).symm.trans (h.trans (center_fraction j hq')))
  have hN : numerator i * j.1 = numerator j * i.1 := by exact_mod_cast hp
  have hci : i.1.Coprime (numerator i) := by
    simpa [numerator, Nat.coprime_add_mul_right_right] using hi'.2.1.2
  have hcj : j.1.Coprime (numerator j) := by
    simpa [numerator, Nat.coprime_add_mul_right_right] using hj'.2.1.2
  have hdiv : i.1 ∣ j.1 := hci.dvd_of_dvd_mul_left (hN ▸ dvd_mul_left _ _)
  have hdiv' : j.1 ∣ i.1 := hcj.dvd_of_dvd_mul_left (hN.symm ▸ dvd_mul_left _ _)
  have hEq : i.1 = j.1 := Nat.dvd_antisymm hdiv hdiv'
  have hnum : numerator i = numerator j := by rw [← hEq] at hN; exact Nat.eq_of_mul_eq_mul_right hq hN
  have hres (k : Center) (hk : k.2.1 < k.1) : numerator k % k.1 = k.2.1 := by
    rw [numerator, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hshift (k : Center) (hk : k.2.1 < k.1) : numerator k / k.1 = k.2.2 := by
    rw [numerator, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
  have harr : i.2.1 = j.2.1 := by
    rw [← hres i hi'.2.1.1, ← hres j hj'.2.1.1, hnum, hEq]
  have hjump : i.2.2 = j.2.2 := by
    rw [← hshift i hi'.2.1.1, ← hshift j hj'.2.1.1, hnum, hEq]
  exact hij (by
    cases i with | mk p i =>
    cases j with | mk q j =>
    dsimp at hEq harr hjump
    subst q
    rw [Prod.ext harr hjump])

theorem centers_spaced {Q : ℕ} {i j : Center} (hi : i ∈ centers Q) (hj : j ∈ centers Q)
    (hij : i ≠ j) : (((Q : ℝ) ^ 2)⁻¹) ≤ |center i - center j| := by
  have hi' := (center_mem.mp hi).1
  have hj' := (center_mem.mp hj).1
  have hp : 0 < (i.1 : ℝ) := by exact_mod_cast hi'.1
  have hq : 0 < (j.1 : ℝ) := by exact_mod_cast hj'.1
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast (hi'.1.trans hi'.2)
  let d : ℤ := (numerator i : ℤ) * (j.1 : ℤ) - (numerator j : ℤ) * (i.1 : ℤ)
  have he : center i - center j = (d : ℝ) / ((i.1 : ℝ) * (j.1 : ℝ)) := by
    rw [center_fraction i (by omega), center_fraction j (by omega)]
    dsimp [d]
    push_cast
    field_simp
  have hden : 0 < (i.1 : ℝ) * (j.1 : ℝ) := mul_pos hp hq
  have hd : d ≠ 0 := by
    intro hz
    apply center_ne_of_ne hi hj hij
    rwa [hz, Int.cast_zero, zero_div, sub_eq_zero] at he
  have hdabs : (1 : ℝ) ≤ |(d : ℝ)| := by
    have hh : (1 : ℤ) ≤ |d| := by have := abs_pos.mpr hd; omega
    exact_mod_cast hh
  have hb : (i.1 : ℝ) * (j.1 : ℝ) ≤ (Q : ℝ)^2 := by
    rw [pow_two]; gcongr
    · exact_mod_cast hi'.2
    · exact_mod_cast hj'.2
  rw [he, abs_div, abs_of_pos hden]
  calc
    _ ≤ ((i.1 : ℝ) * (j.1 : ℝ))⁻¹ := inv_anti₀ hden hb
    _ ≤ _ := by rw [← one_div]; gcongr

theorem spaced_bump_sum {ι : Type*} (S : Finset ι) (c w : ι → ℝ) (t : ℝ)
    {a δ A : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |c i - c j|)
    (hpoint : ∀ i ∈ S, w i * bump a (t - c i) ≤ A) :
    ∑ i ∈ S, w i * bump a (t - c i) ≤ A + (2 / δ) * ∑ i ∈ S, w i := by
  classical
  let N := S.filter (fun i => |t - c i| < δ / 2)
  let F := S.filter (fun i => ¬ |t - c i| < δ / 2)
  have hn : N.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    by_contra hne
    have hi' := mem_filter.mp hi
    have hj' := mem_filter.mp hj
    have h := (hgap i hi'.1 j hj'.1 hne).trans (abs_sub_le (c i) t (c j))
    rw [abs_sub_comm (c i) t] at h
    linarith [hi'.2, hj'.2]
  have hnear : (∑ i ∈ N, w i * bump a (t - c i)) ≤ A := by
    calc
      _ ≤ ∑ i ∈ N, A := sum_le_sum fun i hi => hpoint i (mem_filter.mp hi).1
      _ = (N.card : ℝ) * A := by simp
      _ ≤ A := by
        have hh : (N.card : ℝ) ≤ 1 := by exact_mod_cast hn
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hA
  have hfar : (∑ i ∈ F, w i * bump a (t - c i)) ≤ (2 / δ) * ∑ i ∈ S, w i := by
    calc
      _ ≤ ∑ i ∈ F, (2 / δ) * w i := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_filter.mp hi
        have hd : δ / 2 ≤ a + |t - c i| := by have := le_of_not_gt hi'.2; linarith
        have hb : bump a (t - c i) ≤ 2 / δ := by
          have he := inv_anti₀ (by positivity : 0 < δ / 2) hd
          simpa [bump, inv_div] using he
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hb (hw i hi'.1)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i hi _ => hw i hi) (by positivity)
  rw [← sum_filter_add_sum_filter_not S (fun i => |t - c i| < δ / 2)]
  exact add_le_add hnear hfar

end MinorArcVarianceProof

end

section

open MeasureTheory Finset Set AddCircle ArithmeticFunction
open GoldbachDensityCircle
open scoped BigOperators Interval Topology

namespace MinorArcVarianceProof

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1000000 in
theorem cutoff_coefficient {w : ℕ → ℂ} (hw : Summable (fun n => ‖w n‖)) (n : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..1, phase (-(n : ℝ) * s) *
      positiveFrequencySeries w (((t+s) : ℝ) : AddCircle (1 : ℝ))) =
      w n * phase ((n : ℝ) * t) := by
  let v : ℕ → ℂ := fun j => w j * phase ((j : ℝ) * t)
  have hv : Summable (fun j => ‖v j‖) := by simpa [v, norm_mul, phase_norm] using hw
  have hshift (s : ℝ) : positiveFrequencySeries v (s : AddCircle (1 : ℝ)) =
      positiveFrequencySeries w ((t + s : ℝ) : AddCircle (1 : ℝ)) := by
    unfold positiveFrequencySeries
    apply tsum_congr
    intro j
    simp only [v, phase_fourier, Int.cast_natCast, mul_add, phase_add, mul_assoc]
  have H : fourierCoeff (positiveFrequencySeries v) (n : ℤ) = v n :=
    series_coefficient_nat hv n
  have hI := fourierCoeff_eq_intervalIntegral (positiveFrequencySeries v) (n : ℤ) (0 : ℝ)
  simp only [div_one, one_smul, zero_add] at hI
  have hCoeff : (∫ x in (0 : ℝ)..1,
      fourier (-(n : ℤ)) (x : AddCircle (1 : ℝ)) •
        positiveFrequencySeries v (x : AddCircle (1 : ℝ))) = v n := hI.symm.trans H
  have hIntegrand (s : ℝ) : phase (-(n : ℝ) * s) *
      positiveFrequencySeries w ((t + s : ℝ) : AddCircle (1 : ℝ)) =
        fourier (-(n : ℤ)) (s : AddCircle (1 : ℝ)) •
          positiveFrequencySeries v (s : AddCircle (1 : ℝ)) := by
    rw [hshift s, smul_eq_mul, phase_fourier, Int.cast_neg, Int.cast_natCast]
  simpa only [← hIntegrand, v] using hCoeff

noncomputable def sharpMangoldt (X L : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Ico (L + 1) (X + 1), (vonMangoldt n : ℂ) * phase ((n : ℝ) * t)

theorem sharp_eq_convolution {X L : ℕ} (hX : 1 ≤ X) (t : ℝ) :
    sharpMangoldt X L t =
      ∫ s in (0 : ℝ)..1, kernel X L s *
        positiveFrequencySeries (mangoldtWeight X) (((t+s) : ℝ) : AddCircle (1 : ℝ)) := by
  let w := mangoldtWeight (X : ℝ)
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hw := mangoldtWeight_summable hx
  let f : ℝ → ℂ := fun s => positiveFrequencySeries w (((t+s) : ℝ) : AddCircle (1 : ℝ))
  have hf : Continuous f := by
    have hh : Continuous (fun s : ℝ => ((t + s : ℝ) : AddCircle (1 : ℝ))) :=
      (AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_const.add continuous_id)
    exact (series_continuous hw).comp hh
  have hg (n : ℕ) : Continuous (fun s : ℝ =>
      (Real.exp ((n : ℝ) / X) : ℂ) * (phase (-(n : ℝ) * s) * f s)) :=
    continuous_const.mul ((phase_continuous.comp (continuous_const.mul continuous_id)).mul hf)
  have he (s : ℝ) : kernel X L s * f s =
      ∑ n ∈ Ico (L + 1) (X + 1), (Real.exp ((n : ℝ) / X) : ℂ) * (phase (-(n : ℝ) * s) * f s) := by
    unfold kernel
    rw [sum_mul]
    simp only [mul_assoc]
  change sharpMangoldt X L t = ∫ s in (0 : ℝ)..1, kernel X L s * f s
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hg n).intervalIntegrable 0 1)]
  unfold sharpMangoldt
  apply sum_congr rfl
  intro n hn
  rw [intervalIntegral.integral_const_mul]
  change _ = _ * (∫ s in (0 : ℝ)..1, phase (-(n : ℝ) * s) *
    positiveFrequencySeries w (((t+s) : ℝ) : AddCircle (1 : ℝ)))
  rw [cutoff_coefficient hw]
  have hh : (Real.exp ((n : ℝ)/X) : ℂ) * w n = (vonMangoldt n : ℂ) := by
    unfold w mangoldtWeight
    rw [← Complex.ofReal_mul]
    congr 1
    rw [show Real.exp ((n : ℝ) / X) * (vonMangoldt n * Real.exp (-(n : ℝ) / X)) =
      vonMangoldt n * (Real.exp ((n : ℝ) / X) * Real.exp (-(n : ℝ) / X)) by ring]
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
  rw [← mul_assoc, hh]

end MinorArcVarianceProof

end

section

open MeasureTheory Finset AddCircle
open GoldbachDensity GoldbachDensityCircle
open Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux
open scoped BigOperators Interval Topology

namespace MinorArcVarianceProof

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def minor (X : ℕ) (P : ℝ) : Set ℝ :=
  {t | ¬∃ (q a : ℕ) (j : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a < q ∧
    Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ) - (j : ℝ)| ≤ P / ((q : ℝ) * (X : ℝ))}

noncomputable def logBudget (x : ℝ) : ℝ := Real.log x + 2

theorem logBudget_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ logBudget x := by
  unfold logBudget
  linarith [Real.log_nonneg hx]

theorem totient_log {q : ℕ} {x : ℝ} (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) :
    (q : ℝ) / q.totient ≤ 2 * logBudget x := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : 1 ≤ x := (by exact_mod_cast hq : (1 : ℝ) ≤ q).trans hqx
  have hl := Real.log_nonneg hx
  have hl₂ : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : Real.log q / Real.log 2 ≤ 2 * Real.log x := by
    apply (div_le_iff₀ (by positivity : 0 < Real.log 2)).mpr
    nlinarith only [Real.log_le_log hq0 hqx, mul_nonneg hl (show 0 ≤ Real.log 2 - 1/2 by linarith)]
  unfold logBudget
  linarith [totient_ratio_le q hq]

theorem scale_div {x p : ℝ} (hx : 0 < x) (hp : x ^ (1 / 4 : ℝ) ≤ p) :
    x / p ≤ x ^ (3 / 4 : ℝ) := by
  have hxq := Real.rpow_pos_of_pos hx (1/4 : ℝ)
  calc
    x / p ≤ x / x ^ (1/4 : ℝ) := div_le_div_of_nonneg_left hx.le hxq hp
    _ = x ^ (1 : ℝ) / x ^ (1/4 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (3/4 : ℝ) := by rw [← Real.rpow_sub hx]; norm_num

theorem reciprocal_bump {x : ℝ} (hx : 0 < x) (v : ℝ) :
    bump x⁻¹ v ≤ x := by
  have ha : 0 < x⁻¹ := inv_pos.mpr hx
  simpa [bump] using inv_anti₀ ha (show x⁻¹ ≤ x⁻¹ + |v| by linarith [abs_nonneg v])

theorem major_bump {x : ℝ} (hx : 0 < x) {q : ℕ} (hq : 1 ≤ q) (b : ℝ) :
    ‖majorProfile x q b‖ ≤ 2 * ((q.totient : ℝ)⁻¹) * bump x⁻¹ b := by
  let z : ℂ := ((x⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hzr : z.re = x⁻¹ := by simp [z, Complex.mul_re, Complex.mul_im]
  have hzi : z.im = -(2 * Real.pi * b) := by simp [z, Complex.mul_re, Complex.mul_im]
  have h1 : x⁻¹ ≤ ‖z‖ := by
    simpa [hzr, abs_of_pos (inv_pos.mpr hx)] using Complex.abs_re_le_norm z
  have h2 : |b| ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [hzi, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi - 1 by linarith) (abs_nonneg b)]
  have hden : 0 < x⁻¹ + |b| := by positivity
  have hn : 0 < ‖z‖ := (inv_pos.mpr hx).trans_le h1
  calc
    _ = (‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ)) / ‖z‖ := by
      change ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) / z‖ = _
      simp only [norm_div, Complex.norm_natCast]
    _ ≤ ((q.totient : ℝ)⁻¹) / ‖z‖ := by
      rw [← one_div]
      gcongr
      exact norm_moebius_le q
    _ ≤ _ := by
      unfold bump
      have hv : x⁻¹ + |b| ≤ 2 * ‖z‖ := by linarith
      have hh := mul_le_mul_of_nonneg_right hv hx.le
      rw [add_mul, inv_mul_cancel₀ hx.ne'] at hh
      field_simp [hφ.ne', hden.ne', hn.ne']
      linarith

noncomputable def denLimit (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1/4 : ℝ)⌋₊

theorem denLimit_pos {X : ℕ} (hX : 1 ≤ X) : 1 ≤ denLimit X := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)

theorem denLimit_le (X : ℕ) : (denLimit X : ℝ) ≤ (X : ℝ) ^ (1/4 : ℝ) :=
  Nat.floor_le (by positivity)

theorem denLimit_cube (X : ℕ) : ((denLimit X : ℝ)^3) ≤ (X : ℝ) ^ (3/4 : ℝ) := by
  calc
    _ ≤ ((X : ℝ) ^ (1/4 : ℝ))^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (denLimit_le X) _
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem center_miss {X : ℕ} {P t : ℝ} (hX : 1 ≤ X) (hP : (X : ℝ) ^ (5/12 : ℝ) ≤ P)
    (ht : t ∈ minor X P) (e : ℤ) {i : Center} (hi : i ∈ centers (denLimit X)) :
    P / ((i.1 : ℝ) * X) < |(t + (e : ℝ)) - center i| := by
  rcases center_mem.mp hi with ⟨⟨hiq, hiQ⟩, ⟨hia, hic⟩, hi'⟩
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hfour : (X : ℝ) ^ (1/4 : ℝ) ≤ P :=
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hP
  have hiP : (i.1 : ℝ) ≤ P := (Nat.cast_le.mpr hiQ).trans ((denLimit_le X).trans hfour)
  change ¬ ∃ (q a : ℕ) (j : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a < q ∧
    Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ) - (j : ℝ)| ≤ P / ((q : ℝ) * (X : ℝ)) at ht
  apply lt_of_not_ge
  intro hh
  apply ht
  refine ⟨i.1, i.2.1, (i.2.2 : ℤ) - e, hiq, hiP, hia, hic.symm, ?_⟩
  convert hh using 1
  unfold center
  push_cast
  ring_nf

theorem endpoint_model {X : ℕ} {P t : ℝ} (hX : 1 ≤ X)
    (hP : (X : ℝ) ^ (5/12 : ℝ) ≤ P) (ht : t ∈ minor X P) (e : ℤ) :
    (∑ i ∈ centers (denLimit X), centerWeight i * bump ((X : ℝ)⁻¹) (t + (e : ℝ) - center i)) ≤
      10 * logBudget X * (X : ℝ) ^ (3/4 : ℝ) := by
  let x : ℝ := X
  let Q := denLimit X
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hQ : (0 : ℝ) < Q := by exact_mod_cast denLimit_pos hX
  have hL := logBudget_one hx
  have hPq : x ^ (1/4 : ℝ) ≤ P :=
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hP
  have hP0 := (Real.rpow_pos_of_pos hx0 _).trans_le hPq
  have hp (i : Center) (hi : i ∈ centers Q) :
      centerWeight i * bump x⁻¹ (t + (e : ℝ) - center i) ≤
        2 * logBudget x * x ^ (3/4 : ℝ) := by
    rcases (center_mem.mp hi).1 with ⟨hiq, hiQ⟩
    have hiX : (i.1 : ℝ) ≤ x :=
      (Nat.cast_le.mpr hiQ).trans ((denLimit_le X).trans (by
        rw [← Real.rpow_one x]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)))
    have hi0 : (0 : ℝ) < i.1 := by exact_mod_cast hiq
    have ha : 0 < P / ((i.1 : ℝ) * x) := by positivity
    have hb := inv_anti₀ ha (show P / ((i.1 : ℝ) * x) ≤
        x⁻¹ + |t + (e : ℝ) - center i| by
      have hm := center_miss hX hP ht e hi
      change P / ((i.1 : ℝ) * x) < _ at hm
      linarith [inv_pos.mpr hx0])
    calc
      _ ≤ centerWeight i * (((i.1 : ℝ) * x) / P) := by
        apply mul_le_mul_of_nonneg_left _ (by unfold centerWeight; positivity)
        simpa only [bump, inv_div] using hb
      _ = ((i.1 : ℝ) / (i.1.totient : ℝ)) * (x / P) := by
        unfold centerWeight
        ring
      _ ≤ _ := mul_le_mul (totient_log hiq hiX) (scale_div hx0 hPq) (by positivity) (by positivity)
  have H := spaced_bump_sum (centers Q) center centerWeight (t + (e : ℝ))
    (a := x⁻¹) (δ := ((Q : ℝ)^2)⁻¹) (A := 2 * logBudget x * x ^ (3/4 : ℝ))
    (by positivity) (by positivity) (by positivity)
    (fun _ _ => by unfold centerWeight; positivity)
    (fun _ hi _ hj hn => centers_spaced hi hj hn) hp
  apply H.trans
  rw [div_inv_eq_mul]
  have hb : (2 * (Q : ℝ)^2) * (∑ i ∈ centers Q, centerWeight i) ≤ 8 * x ^ (3/4 : ℝ) := calc
    _ ≤ (2 * (Q : ℝ)^2) * (4 * (Q : ℝ)) :=
      mul_le_mul_of_nonneg_left (center_weight_sum Q) (by positivity)
    _ = 8 * (Q : ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (denLimit_cube X) (by norm_num)
  nlinarith [mul_nonneg (show 0 ≤ logBudget x - 1 by linarith) (Real.rpow_nonneg hx0.le (3/4 : ℝ))]

abbrev GRHInput :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

noncomputable def smooth (X : ℕ) (u : ℝ) : ℂ :=
  positiveFrequencySeries (mangoldtWeight X) (u : AddCircle (1 : ℝ))

theorem smooth_continuous {X : ℕ} (hX : 1 ≤ X) : Continuous (smooth X) :=
  (series_continuous (mangoldtWeight_summable (by exact_mod_cast hX))).comp
    (AddCircle.continuous_mk' (1 : ℝ))

set_option maxHeartbeats 1250000 in
theorem smooth_envelope (hGRH : GRHInput) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ), 256 ≤ X → ∀ u ∈ Set.Icc (0 : ℝ) 2,
      ‖smooth X u‖ ≤ C * (X : ℝ) ^ (3/4 + η) + 4 * logBudget X * (X : ℝ) ^ (3/4 : ℝ) +
        2 * ∑ i ∈ centers (denLimit X), centerWeight i * bump ((X : ℝ)⁻¹) (u - center i) := by
  obtain ⟨C,hC,H⟩ := rational_arc_error hGRH hη
  refine ⟨C,hC,?_⟩
  intro X hX u hu
  let x : ℝ := X
  let Q := denLimit X
  have hx : (256 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hL := logBudget_one hx1
  obtain ⟨j, hj, hv⟩ : ∃ j : ℕ, j ≤ 1 ∧ u - (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases le_or_gt u 1 with h | h
    · exact ⟨0, by norm_num, by simpa using And.intro hu.1 h⟩
    · exact ⟨1, by norm_num, by exact ⟨by have := hu.1; norm_num; linarith, by have := hu.2; norm_num; linarith⟩⟩
  let v := u - (j : ℝ)
  obtain ⟨a,q,hq,ha,hcop,hqr,hb⟩ := dirichlet_nat v hv.1 hv.2 X (by omega)
  let b := v - (a : ℝ) / q
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hb' : |b| ≤ (2/Real.sqrt x)/(q : ℝ) := by
    apply hb.trans
    rw [mul_comm (q : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hs0.le) hq0.le
  have he : b + arcCenter (q,a) = v := by simp [b, arcCenter]
  have hu' : (u : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ)) := by
    have hh : u = v + (j : ℝ) := by dsimp [v]; ring
    rw [hh, AddCircle.coe_add]
    have hn : ((j : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← nsmul_one, AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero]
    rw [hn, add_zero]
  have herr := H x (q,a) b hx hq hcop hqr hb'
  rw [he, ← hu'] at herr
  change ‖smooth X u - majorProfile x q b‖ ≤ C * x ^ (3/4 + η) at herr
  have hmain : ‖smooth X u‖ ≤ C * x ^ (3/4 + η) + ‖majorProfile x q b‖ := by
    calc
      _ = ‖(smooth X u - majorProfile x q b) + majorProfile x q b‖ := by rw [sub_add_cancel]
      _ ≤ ‖smooth X u - majorProfile x q b‖ + ‖majorProfile x q b‖ := norm_add_le _ _
      _ ≤ _ := by gcongr
  apply hmain.trans
  have hsqrt : Real.sqrt x ≤ x := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show (1/2:ℝ) ≤ 1 by norm_num)
  have htot : (q : ℝ) ≤ x := hqr.trans hsqrt
  have hprof := major_bump hx0 hq b
  rcases le_or_gt q Q with hqQ | hqQ
  · obtain ⟨i, hi, hc, hw⟩ : ∃ i ∈ centers Q,
        u - center i = b ∧ centerWeight i = (q.totient : ℝ)⁻¹ := by
      rcases lt_or_eq_of_le ha with ha' | hae
      · refine ⟨⟨q,a,j⟩,?_,?_,rfl⟩
        · apply center_mem.mpr
          change (1 ≤ q ∧ q ≤ Q) ∧ (a < q ∧ q.Coprime a) ∧ j < 4
          exact ⟨⟨hq,hqQ⟩,⟨ha',hcop.symm⟩,by omega⟩
        · dsimp [center,b,v]
          ring
      · subst a
        have hh : q = 1 := by simpa using hcop
        subst q
        refine ⟨⟨1,0,j+1⟩,?_,?_,rfl⟩
        · apply center_mem.mpr
          change (1 ≤ 1 ∧ 1 ≤ Q) ∧ (0 < 1 ∧ Nat.Coprime 1 0) ∧ j+1 < 4
          exact ⟨⟨by decide,hqQ⟩,⟨by decide,by decide⟩,by omega⟩
        · dsimp [center,b,v]
          push_cast
          ring
    have hup := single_le_sum (s := centers Q)
      (f := fun i => centerWeight i * bump x⁻¹ (u - center i))
      (fun k _ => mul_nonneg (by unfold centerWeight; positivity) (bump_nonneg (inv_pos.mpr hx0) _)) hi
    rw [hc, hw] at hup
    nlinarith only [hprof,hup,
      show 0 ≤ 4 * logBudget x * x ^ (3/4 : ℝ) from by positivity]
  · have hqR : x ^ (1/4 : ℝ) ≤ (q : ℝ) :=
      (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast Nat.succ_le_of_lt hqQ)
    have hc : ‖majorProfile x q b‖ ≤ 4 * logBudget x * x ^ (3/4 : ℝ) := calc
      _ ≤ 2 * (q.totient : ℝ)⁻¹ * x :=
        hprof.trans (mul_le_mul_of_nonneg_left (reciprocal_bump hx0 b) (by positivity))
      _ = 2 * ((q : ℝ) / q.totient) * (x / (q : ℝ)) := by field_simp
      _ ≤ _ := by
        have h := mul_le_mul (totient_log hq htot) (scale_div hx0 hqR)
          (by positivity : 0 ≤ x / (q : ℝ)) (by positivity : 0 ≤ 2 * logBudget x)
        nlinarith
    have hp : 0 ≤ ∑ i ∈ centers Q, centerWeight i * bump x⁻¹ (u - center i) :=
      sum_nonneg fun i _ => mul_nonneg (by unfold centerWeight; positivity) (bump_nonneg (inv_pos.mpr hx0) _)
    linarith

end MinorArcVarianceProof

end

section

open MeasureTheory Finset Set
open scoped BigOperators Interval Topology

namespace MinorArcVarianceProof

theorem bump_integral_log {x : ℝ} (hx : 1 ≤ x) (c : ℝ) :
    (∫ s in (0 : ℝ)..1, bump x⁻¹ (s-c)) ≤ 2 * logBudget x := by
  have hx0 := zero_lt_one.trans_le hx
  have he : (x⁻¹ + 1) / x⁻¹ = x + 1 := by field_simp <;> ring
  have hlog : Real.log (x + 1) ≤ Real.log x + Real.log 2 := by
    rw [← Real.log_mul hx0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hc := bump_integral (inv_pos.mpr hx0) c
  rw [he] at hc
  unfold logBudget
  linarith [Real.log_two_lt_d9]

theorem bump_pair_integral {x : ℝ} (hx : 1 ≤ x) (u v : ℝ) :
    (∫ s in (0 : ℝ)..1, bump x⁻¹ (s-u) * bump x⁻¹ (s-v)) ≤
      4 * logBudget x * bump x⁻¹ (u-v) := by
  have ha := inv_pos.mpr (zero_lt_one.trans_le hx)
  have hC (w : ℝ) : Continuous (fun s : ℝ => bump x⁻¹ (s-w)) :=
    (bump_continuous ha).comp (continuous_id.sub continuous_const)
  have h₁ : IntervalIntegrable (fun s : ℝ => bump x⁻¹ (s-u)) volume 0 1 :=
    (hC u).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s : ℝ => bump x⁻¹ (s-v)) volume 0 1 :=
    (hC v).intervalIntegrable _ _
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, bump x⁻¹ (u-v) * (bump x⁻¹ (s-u) + bump x⁻¹ (s-v)) :=
      intervalIntegral.integral_mono_on zero_le_one
        (((hC u).mul (hC v)).intervalIntegrable _ _)
        ((continuous_const.mul ((hC u).add (hC v))).intervalIntegrable _ _)
        (fun s _ => bump_mul_le ha s u v)
    _ = bump x⁻¹ (u-v) *
        ((∫ s in (0 : ℝ)..1, bump x⁻¹ (s-u)) + (∫ s in (0 : ℝ)..1, bump x⁻¹ (s-v))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h₁ h₂]
    _ ≤ bump x⁻¹ (u-v) * (2 * logBudget x + 2 * logBudget x) :=
      mul_le_mul_of_nonneg_left (add_le_add (bump_integral_log hx u) (bump_integral_log hx v))
        (bump_nonneg ha _)
    _ = _ := by ring

theorem endpoint_convolution {ι : Type*} {x : ℝ} (hx : 1 ≤ x) (S : Finset ι)
    (c w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (F : ℝ → ℂ) (hF : Continuous F)
    (t e B : ℝ) (hB : 0 ≤ B)
    (hEnv : ∀ s ∈ Icc (0 : ℝ) 1, ‖F (t+s)‖ ≤ B +
      2 * ∑ i ∈ S, w i * bump x⁻¹ ((t+s)-c i)) :
    (∫ s in (0 : ℝ)..1, bump x⁻¹ (s-e) * ‖F (t+s)‖) ≤
      4 * logBudget x * (B + 2 * ∑ i ∈ S, w i * bump x⁻¹ (t+e-c i)) := by
  let k := fun s : ℝ => bump x⁻¹ (s-e)
  let b := fun (i : ι) (s : ℝ) => bump x⁻¹ ((t+s)-c i)
  have ha := inv_pos.mpr (zero_lt_one.trans_le hx)
  have hk : Continuous k := (bump_continuous ha).comp (continuous_id.sub continuous_const)
  have hb (i : ι) : Continuous (b i) :=
    (bump_continuous ha).comp ((continuous_const.add continuous_id).sub continuous_const)
  have hG : Continuous (fun s : ℝ => ‖F (t+s)‖) :=
    hF.norm.comp (continuous_const.add continuous_id)
  let g : ℝ → ℝ := fun s => B * k s + 2 * ∑ i ∈ S, w i * (k s * b i s)
  have hg : Continuous g :=
    (continuous_const.mul hk).add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (hk.mul (hb i))))
  have hle (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : k s * ‖F (t+s)‖ ≤ g s := by
    have HH : k s * (B + 2 * ∑ i ∈ S, w i * b i s) = g s := by
      dsimp [g]; rw [mul_add, ← mul_assoc, mul_comm (k s) 2, mul_assoc, mul_sum]
      congr 1
      · ring
      · congr 1
        apply sum_congr rfl
        intro i hi
        ring
    rw [← HH]
    exact mul_le_mul_of_nonneg_left (hEnv s hs) (bump_nonneg ha _)
  have hpair (i : ι) :
      (∫ s in (0 : ℝ)..1, k s * b i s) ≤ 4 * logBudget x * bump x⁻¹ (t+e-c i) := by
    have he (s : ℝ) : b i s = bump x⁻¹ (s - (c i-t)) := by unfold b; congr 1; ring
    have he' : e - (c i-t) = t+e-c i := by ring
    simpa only [k, he, he'] using bump_pair_integral hx e (c i-t)
  apply (intervalIntegral.integral_mono_on zero_le_one
    ((hk.mul hG).intervalIntegrable _ _) (hg.intervalIntegrable _ _) hle).trans
  have hs : Continuous (fun s : ℝ => ∑ i ∈ S, w i * (k s * b i s)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hk.mul (hb i))
  have hI₁ : IntervalIntegrable (fun s => B * k s) volume 0 1 :=
    (continuous_const.mul hk).intervalIntegrable _ _
  have hI₂ : IntervalIntegrable (fun s => 2 * ∑ i ∈ S, w i * (k s * b i s)) volume 0 1 :=
    (continuous_const.mul hs).intervalIntegrable _ _
  have hI₃ (i : ι) : IntervalIntegrable (fun s => w i * (k s * b i s)) volume 0 1 :=
    (continuous_const.mul (hk.mul (hb i))).intervalIntegrable _ _
  unfold g
  rw [intervalIntegral.integral_add hI₁ hI₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => hI₃ i)]
  simp_rw [intervalIntegral.integral_const_mul]
  have hbase : B * (∫ s in (0 : ℝ)..1, k s) ≤ B * (4 * logBudget x) :=
    mul_le_mul_of_nonneg_left
      ((bump_integral_log hx e).trans (by linarith [logBudget_one hx])) hB
  have hsum : (∑ i ∈ S, w i * (∫ s in (0 : ℝ)..1, k s * b i s)) ≤
      (4 * logBudget x) * ∑ i ∈ S, w i * bump x⁻¹ (t+e-c i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have H := mul_le_mul_of_nonneg_left (hpair i) (hw i hi)
    convert H using 1
    ring
  linarith

theorem sharp_amplitude (hGRH : GRHInput) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X L : ℕ), 256 ≤ X → L ≤ X →
      ∀ P : ℝ, (X : ℝ) ^ (5/12 : ℝ) ≤ P →
      ∀ t ∈ Icc (0 : ℝ) 1, t ∈ minor X P →
      ‖sharpMangoldt X L t‖ ≤ C * (X : ℝ) ^ (3/4 + η) * logBudget X ^ 2 := by
  obtain ⟨C,hC,hEnv⟩ := smooth_envelope hGRH hη
  let K := 4 * Real.exp 2
  refine ⟨8 * K * (C+24), by positivity, ?_⟩
  intro X L hX hLX P hP t ht hm
  let x : ℝ := X
  let B := C * x ^ (3/4 + η) + 4 * logBudget x * x ^ (3/4 : ℝ)
  let J (e : ℝ) := ∫ s in (0 : ℝ)..1, bump x⁻¹ (s-e) * ‖smooth X (t+s)‖
  have hx : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have ha : 0 < x⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hx)
  have hX1 : 1 ≤ X := by omega
  have hLg := logBudget_one hx
  have hR : x ^ (3/4 : ℝ) ≤ x ^ (3/4 + η) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hbnd (e : ℤ) : J e ≤ 4 * (C+24) * x ^ (3/4 + η) * logBudget x^2 := by
    have H := endpoint_convolution hx (centers (denLimit X)) center centerWeight
      (fun i _ => by unfold centerWeight; positivity) (smooth X) (smooth_continuous hX1)
      t (e : ℝ) B (by positivity)
      (fun s hs => hEnv X hX (t+s) ⟨by linarith [ht.1,hs.1], by linarith [ht.2,hs.2]⟩)
    apply H.trans
    have he := endpoint_model hX1 hP hm e
    have hB' : B + 2 * (∑ i ∈ centers (denLimit X), centerWeight i *
          bump x⁻¹ (t + (e : ℝ) - center i)) ≤
        (C+24) * x ^ (3/4+η) * logBudget x := by
      have h1 : C * x ^ (3/4 + η) ≤ C * x ^ (3/4 + η) * logBudget x := by
        simpa using mul_le_mul_of_nonneg_left hLg (show 0 ≤ C * x ^ (3/4+η) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hR (show 0 ≤ 24 * logBudget x by positivity)
      dsimp only [B]
      nlinarith only [he,h1,h2]
    convert mul_le_mul_of_nonneg_left hB' (show 0 ≤ 4 * logBudget x by positivity) using 1
    ring
  have hCont (e : ℝ) : Continuous (fun s : ℝ => bump x⁻¹ (s-e) * ‖smooth X (t+s)‖) :=
    ((bump_continuous ha).comp (continuous_id.sub continuous_const)).mul
      ((smooth_continuous hX1).norm.comp (continuous_const.add continuous_id))
  have hFcont : Continuous (fun s : ℝ => smooth X (t+s)) :=
    (smooth_continuous hX1).comp (continuous_const.add continuous_id)
  rw [sharp_eq_convolution hX1]
  change ‖∫ s in (0 : ℝ)..1, kernel X L s * smooth X (t+s)‖ ≤ _
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, K *
        (bump x⁻¹ (s-0) * ‖smooth X (t+s)‖ + bump x⁻¹ (s-1) * ‖smooth X (t+s)‖) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (((kernel_continuous X L).mul hFcont).norm.intervalIntegrable _ _)
        ((continuous_const.mul ((hCont 0).add (hCont 1))).intervalIntegrable _ _)
      intro s hs
      change ‖kernel X L s * smooth X (t+s)‖ ≤ K *
        (bump x⁻¹ (s-0) * ‖smooth X (t+s)‖ + bump x⁻¹ (s-1) * ‖smooth X (t+s)‖)
      rw [norm_mul]
      have hh := mul_le_mul_of_nonneg_right (kernel_bound hX1 hLX s hs) (norm_nonneg (smooth X (t+s)))
      simpa only [K, sub_zero, add_mul, mul_assoc, x] using hh
    _ = K * (J 0 + J 1) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hCont 0).intervalIntegrable _ _) ((hCont 1).intervalIntegrable _ _)]
    _ ≤ _ := by
      have h₀ : J 0 ≤ 4 * (C+24) * x ^ (3/4+η) * logBudget x^2 := by
        simpa only [Int.cast_zero] using hbnd 0
      have h₁ : J 1 ≤ 4 * (C+24) * x ^ (3/4+η) * logBudget x^2 := by
        simpa only [Int.cast_one] using hbnd 1
      calc
        _ ≤ K * ((4 * (C+24) * x ^ (3/4+η) * logBudget x^2) +
            (4 * (C+24) * x ^ (3/4+η) * logBudget x^2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (show 0 ≤ K by positivity)
        _ = _ := by dsimp [x]; ring

end MinorArcVarianceProof

end

section

open MeasureTheory Finset AddCircle ArithmeticFunction
open GoldbachDensityCircle
open scoped BigOperators Interval Topology

namespace MinorArcVarianceProof

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def primeWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log n else 0

noncomputable def primes (X L : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Ico (L + 1) (X + 1), (primeWeight n : ℂ) * phase ((n : ℝ) * t)

theorem primes_continuous (X L : ℕ) : Continuous (primes X L) := by
  unfold primes
  exact continuous_finsetSum _ fun n _ => continuous_const.mul
    (phase_continuous.comp (continuous_const.mul continuous_id))

theorem primeWeight_nonneg (n : ℕ) : 0 ≤ primeWeight n := by
  unfold primeWeight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem primeWeight_le_vonMangoldt (n : ℕ) : primeWeight n ≤ vonMangoldt n := by
  unfold primeWeight
  split_ifs with h
  · rw [vonMangoldt_apply_prime h]
  · exact vonMangoldt_nonneg

theorem primeWeight_le_log {n X : ℕ} (hx : 1 ≤ X) (hn : n ≤ X) :
    primeWeight n ≤ Real.log X := by
  unfold primeWeight
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  · exact Real.log_nonneg (by exact_mod_cast hx)

theorem primes_error {X L : ℕ} (hX : 2 ≤ X) (t : ℝ) :
    ‖sharpMangoldt X L t - primes X L t‖ ≤
      2 * logBudget X * (X : ℝ) ^ (3/4 : ℝ) := by
  let V := Ico (L+1) (X+1)
  let S := Icc 1 X
  let x : ℝ := X
  have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx : 1 ≤ x := by linarith
  have hv : V ⊆ S := by
    intro n hn
    have hn' := mem_Ico.mp hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hterm (n : ℕ) : 0 ≤ vonMangoldt n - primeWeight n :=
    sub_nonneg.mpr (primeWeight_le_vonMangoldt n)
  have hnorm : ‖sharpMangoldt X L t - primes X L t‖ ≤
      ∑ n ∈ S, (vonMangoldt n - primeWeight n) := by
    unfold sharpMangoldt primes
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ = ∑ n ∈ V, (vonMangoldt n - primeWeight n) := by
        apply sum_congr rfl
        intro n hn
        simp only [← sub_mul, norm_mul, phase_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hterm n)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hv fun n _ _ => hterm n
  apply hnorm.trans
  have hP := (Conjectures.Goldbach.ExplicitPsiSubTheta (X : ℝ) hx2).2
  dsimp only at hP
  rw [Nat.floor_natCast] at hP
  have hmain : (∑ n ∈ S, (vonMangoldt n - primeWeight n)) ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1/3 : ℝ) * Real.log x := by
    rw [sum_sub_distrib]
    unfold primeWeight
    rw [← sum_filter]
    exact hP
  apply hmain.trans
  have hsqrt : Real.sqrt x ≤ x ^ (3/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hrpow : x ^ (1/3 : ℝ) ≤ x ^ (3/4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := mul_le_mul h4 hsqrt (Real.sqrt_nonneg x) (by norm_num : (0:ℝ)≤2)
  have h2 := mul_le_mul_of_nonneg_right hrpow hl
  unfold logBudget
  nlinarith only [h1,h2, Real.rpow_nonneg (by positivity : 0 ≤ x) (3/4 : ℝ)]

theorem primes_amplitude (hGRH : GRHInput) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X L : ℕ), 256 ≤ X → L ≤ X →
      ∀ P : ℝ, (X : ℝ) ^ (5/12 : ℝ) ≤ P →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ minor X P →
      ‖primes X L t‖ ≤ C * (X : ℝ) ^ (3/4 + η) * logBudget X ^ 2 := by
  obtain ⟨C,hC,H⟩ := sharp_amplitude hGRH hη
  refine ⟨C+2,by positivity,?_⟩
  intro X L hX hL P hP t ht hm
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hR : (X : ℝ) ^ (3/4 : ℝ) ≤ (X : ℝ) ^ (3/4+η) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hlog := logBudget_one hx
  have hE : 2 * logBudget X * (X : ℝ) ^ (3/4 : ℝ) ≤
      2 * (X : ℝ) ^ (3/4+η) * logBudget X ^ 2 := by
    have H' : ((X : ℝ) ^ (3/4 : ℝ)) * logBudget X ≤
        ((X : ℝ) ^ (3/4+η)) * logBudget X ^ 2 :=
      mul_le_mul hR (by nlinarith) (by positivity) (by positivity)
    linarith
  calc
    ‖primes X L t‖ = ‖sharpMangoldt X L t - (sharpMangoldt X L t - primes X L t)‖ := by
      rw [sub_sub_cancel]
    _ ≤ ‖sharpMangoldt X L t‖ + ‖sharpMangoldt X L t - primes X L t‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [H X L hX hL P hP t ht hm, (primes_error (L := L) (by omega : 2 ≤ X) t).trans hE]

theorem primes_energy {X L : ℕ} (hx : 1 ≤ X) (hL : L ≤ X) :
    (∫ t in (0 : ℝ)..1, ‖primes X L t‖ ^ 2) ≤ (X : ℝ) * logBudget X ^ 2 := by
  let S := Ico (L+1) (X+1)
  let w : ℕ → ℂ := fun n => if n ∈ S then (primeWeight n : ℂ) else 0
  have hw : Summable (fun n => ‖w n‖) :=
    summable_of_ne_finset_zero (s := S) fun n hn => by simp [w, hn]
  have hr (t : ℝ) : primes X L t = positiveFrequencySeries w (t : AddCircle (1 : ℝ)) := by
    unfold positiveFrequencySeries
    rw [tsum_eq_sum (s := S) (fun n hn => by simp [w, hn])]
    unfold primes
    exact sum_congr rfl fun n hn => by simp only [w, ite_eq_left hn, phase_fourier, Int.cast_natCast]
  have he : (∫ t in (0 : ℝ)..1, ‖positiveFrequencySeries w (t : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ t, ‖positiveFrequencySeries w t‖ ^ 2 ∂haarAddCircle := by
    rw [← (show (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle by
      simpa using (volume_eq_smul_haarAddCircle (T := (1 : ℝ))))]
    simpa only [zero_add] using (AddCircle.intervalIntegral_preimage (1 : ℝ) 0
      (fun t : AddCircle (1 : ℝ) => ‖positiveFrequencySeries w t‖ ^ 2))
  simp_rw [hr]
  rw [he, series_energy hw, tsum_eq_sum (s := S) (fun n hn => by simp [w,hn])]
  calc
    _ ≤ ∑ n ∈ S, logBudget X ^ 2 := by
      apply sum_le_sum
      intro n hn
      have hN : n ≤ X := by have := (mem_Ico.mp hn).2; omega
      have hl : primeWeight n ≤ logBudget X := by unfold logBudget; linarith [primeWeight_le_log hx hN]
      simp only [w, ite_eq_left hn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (primeWeight_nonneg n)]
      gcongr
      exact primeWeight_nonneg n
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hs : S.card ≤ X := by dsimp [S]; rw [Nat.card_Ico]; omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)

end MinorArcVarianceProof

end

section

open MeasureTheory
open scoped BigOperators Interval Topology

namespace MinorArcVarianceProof

theorem minor_measurableSet (X : ℕ) (P : ℝ) : MeasurableSet (minor X P) := by
  classical
  let arc (i : ℕ × ℕ × ℤ) : Set ℝ :=
    if 1 ≤ i.1 ∧ (i.1 : ℝ) ≤ P ∧ i.2.1 < i.1 ∧ i.2.1.Coprime i.1 then
      {t | |t - (i.2.1 : ℝ) / (i.1 : ℝ) - (i.2.2 : ℝ)| ≤
        P / ((i.1 : ℝ) * (X : ℝ))}
    else ∅
  have he : minor X P = (⋃ i, arc i)ᶜ := by
    ext t
    simp only [minor, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
    apply not_congr
    constructor
    · rintro ⟨q,a,j,hq,hP,ha,hcop,hd⟩
      refine ⟨(q,a,j),?_⟩
      dsimp only [arc, Prod.fst, Prod.snd]
      rw [ite_eq_left (show 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a < q ∧ a.Coprime q from ⟨hq,hP,ha,hcop⟩)]
      exact hd
    · rintro ⟨⟨q,a,j⟩,hi⟩
      dsimp only [arc, Prod.fst, Prod.snd] at hi
      by_cases hh : 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a < q ∧ a.Coprime q
      · rw [ite_eq_left hh] at hi
        exact ⟨q,a,j,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,hi⟩
      · rw [ite_eq_right hh] at hi
        change False at hi
        exact hi.elim
  rw [he]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  rintro ⟨q,a,j⟩
  unfold arc
  split_ifs
  · exact measurableSet_le (show Continuous (fun t : ℝ =>
        |t - (a : ℝ) / (q : ℝ) - (j : ℝ)|) by fun_prop).measurable measurable_const
  · exact MeasurableSet.empty

theorem minor_period (X : ℕ) (P : ℝ) (t : ℝ) :
    t+1 ∈ minor X P ↔ t ∈ minor X P := by
  simp only [minor, Set.mem_ofPred_eq]
  constructor
  · rintro h ⟨q,a,j,hq,hP,ha,hc,hd⟩
    apply h
    refine ⟨q,a,j+1,hq,hP,ha,hc,?_⟩
    convert hd using 1
    push_cast
    ring_nf
  · rintro h ⟨q,a,j,hq,hP,ha,hc,hd⟩
    apply h
    refine ⟨q,a,j-1,hq,hP,ha,hc,?_⟩
    convert hd using 1
    push_cast
    ring_nf

theorem primes_periodic (X L : ℕ) : Function.Periodic (primes X L) 1 := by
  intro t
  unfold primes
  apply Finset.sum_congr rfl
  intro n hn
  have h : phase 1 = 1 := by
    unfold phase
    push_cast
    simp [Complex.exp_two_pi_mul_I]
  have hn : phase ((n : ℝ) * 1) = 1 := by
    rw [phase_nat_mul, h, one_pow]
  rw [mul_add, phase_add, hn, mul_one]

noncomputable def patch (X L : ℕ) (P : ℝ) : ℝ → ℂ :=
  (minor X P).indicator (fun t => primes X L t ^ 2)

theorem patch_periodic (X L : ℕ) (P : ℝ) : Function.Periodic (patch X L P) 1 := by
  intro t
  unfold patch
  by_cases h : t ∈ minor X P
  · rw [Set.indicator_of_mem ((minor_period X P t).mpr h), Set.indicator_of_mem h, primes_periodic]
  · rw [Set.indicator_of_notMem (fun hc => h ((minor_period X P t).mp hc)), Set.indicator_of_notMem h]

theorem patch_sq_integrable (X L : ℕ) (P d : ℝ) :
    IntervalIntegrable (fun t => ‖patch X L P (t+d)‖ ^ 2) volume 0 1 := by
  let A := (fun t : ℝ => t+d) ⁻¹' minor X P
  have hA : MeasurableSet A := (minor_measurableSet X P).preimage (by fun_prop)
  have hEq (t : ℝ) : ‖patch X L P (t+d)‖ ^ 2 =
      A.indicator (fun s => ‖primes X L (s+d) ^ 2‖ ^ 2) t := by
    unfold patch
    by_cases h : t+d ∈ minor X P
    · exact (by simp [A,h])
    · exact (by simp [A,h])
  simp_rw [hEq]
  have hC : Continuous (fun s : ℝ => ‖primes X L (s+d) ^ 2‖ ^ 2) :=
    (((primes_continuous X L).comp (continuous_id.add continuous_const)).pow 2).norm.pow 2
  have hi : IntervalIntegrable (fun s => ‖primes X L (s+d) ^ 2‖ ^ 2) volume 0 1 :=
    hC.intervalIntegrable _ _
  exact ⟨hi.1.indicator hA,hi.2.indicator hA⟩

theorem correlation_le_energy (X L : ℕ) (P d : ℝ) :
    ‖∫ t in (0 : ℝ)..1, patch X L P (t+d) * star (patch X L P t)‖ ≤
      ∫ t in (0 : ℝ)..1, ‖patch X L P t‖ ^ 2 := by
  let f := patch X L P
  let g := fun t => ‖f t‖^2
  have hper : Function.Periodic g 1 := by
    intro t
    exact congrArg (fun z : ℂ => ‖z‖^2) (patch_periodic X L P t)
  have hg₀ : IntervalIntegrable g volume 0 1 := by
    simpa only [g, f, add_zero] using patch_sq_integrable X L P 0
  have hg₁ : IntervalIntegrable (fun t => g (t+d)) volume 0 1 := patch_sq_integrable X L P d
  have hg : (∫ t in (0 : ℝ)..1, g (t+d)) = ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ) d]
    simpa only [zero_add] using hper.intervalIntegral_add_eq d 0
  let A := (fun t : ℝ => t+d) ⁻¹' minor X P ∩ minor X P
  have hA : MeasurableSet A := ((minor_measurableSet X P).preimage (by fun_prop)).inter
    (minor_measurableSet X P)
  have hEq (t : ℝ) : f (t+d) * star (f t) =
      A.indicator (fun s => primes X L (s+d)^2 * star (primes X L s ^ 2)) t := by
    unfold f patch
    by_cases h : t+d ∈ minor X P <;> by_cases h' : t ∈ minor X P <;> simp [A,h,h']
  have hC : Continuous (fun s : ℝ => primes X L (s+d)^2 * star (primes X L s ^ 2)) :=
    (((primes_continuous X L).comp (continuous_id.add continuous_const)).pow 2).mul
      ((primes_continuous X L).pow 2).star
  have hInt : IntervalIntegrable (fun t => f (t+d) * star (f t)) volume 0 1 := by
    simp_rw [hEq]
    have hi : IntervalIntegrable (fun s => primes X L (s+d)^2 * star (primes X L s ^ 2)) volume 0 1 :=
      hC.intervalIntegrable _ _
    exact ⟨hi.1.indicator hA,hi.2.indicator hA⟩
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (2:ℝ)⁻¹ * (g (t+d) + g t) := by
      apply intervalIntegral.integral_mono_on zero_le_one hInt.norm ((hg₁.add hg₀).const_mul _)
      intro t ht
      dsimp [g]
      rw [norm_mul]
      change ‖f (t+d)‖ * ‖star (f t)‖ ≤ _
      rw [norm_star]
      nlinarith [sq_nonneg (‖f (t+d)‖ - ‖f t‖)]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hg₁ hg₀, hg]
      ring

theorem patch_energy_le {X L : ℕ} (hx : 1 ≤ X) (hLX : L ≤ X) {P U : ℝ} (_hU : 0 ≤ U)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ minor X P → ‖primes X L t‖ ≤ U) :
    (∫ t in (0 : ℝ)..1, ‖patch X L P t‖ ^ 2) ≤ U^2 * (X : ℝ) * logBudget X ^ 2 := by
  have h₁ : IntervalIntegrable (fun t => ‖patch X L P t‖ ^ 2) volume 0 1 := by
    simpa only [add_zero] using patch_sq_integrable X L P 0
  have h₂ : IntervalIntegrable (fun t => U^2 * ‖primes X L t‖ ^ 2) volume 0 1 :=
    (((primes_continuous X L).norm.pow 2).intervalIntegrable _ _).const_mul _
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, U^2 * ‖primes X L t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on zero_le_one h₁ h₂
      intro t ht
      by_cases hm : t ∈ minor X P
      · unfold patch
        rw [Set.indicator_of_mem hm, norm_pow]
        have H := pow_le_pow_left₀ (norm_nonneg _) (h t ht hm) 2
        rw [pow_two (‖primes X L t‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right H (by positivity)
      · unfold patch
        rw [Set.indicator_of_notMem hm]
        simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        positivity
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (primes_energy hx hLX) (by positivity)

noncomputable def aliased (X L : ℕ) (P : ℝ) (r a : ℕ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 (r - 1),
    phase (-((a : ℝ) * (h : ℝ) / (r : ℝ))) *
      intervalIntegral (fun t : ℝ =>
        patch X L P (t + (h : ℝ) / (r : ℝ)) * star (patch X L P t)) 0 1 volume

theorem aliased_le {X L : ℕ} (hx : 1 ≤ X) (hLX : L ≤ X) (P : ℝ) (r a : ℕ)
    {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ minor X P → ‖primes X L t‖ ≤ U) :
    ‖aliased X L P r a‖ ≤ (r : ℝ) * (U^2 * (X : ℝ) * logBudget X ^ 2) := by
  unfold aliased
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ h ∈ Finset.Icc 1 (r-1), U^2 * (X : ℝ) * logBudget X^2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, phase_norm, one_mul]
      exact (correlation_le_energy X L P ((j : ℝ) / r)).trans (patch_energy_le hx hLX hU h)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (Finset.Icc 1 (r-1)).card ≤ r by rw [Nat.card_Icc]; omega)

theorem logBudget_power (x : ℝ) (hx : 1 ≤ x) :
    logBudget x ≤ 258 * x ^ (1/256 : ℝ) := by
  have h := Real.log_le_rpow_div (le_trans zero_le_one hx) (by norm_num : (0:ℝ)<1/256)
  have h₁ := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/256)
  unfold logBudget
  linarith

theorem rpow_of_pow_le {X r : ℕ} (hr : r ^ 24 ≤ X) :
    (r : ℝ) ≤ (X : ℝ) ^ (1/24 : ℝ) := by
  have h : (r : ℝ)^24 ≤ (X : ℝ) := by exact_mod_cast hr
  have hm := Real.rpow_le_rpow (show 0 ≤ (r : ℝ)^24 by positivity) h
    (by norm_num : (0 : ℝ) ≤ 1/24)
  rw [← Real.rpow_natCast (r : ℝ) 24, ← Real.rpow_mul (by positivity)] at hm
  norm_num at hm
  exact hm

theorem aliased_bound (hGRH : GRHInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X L : ℕ), 256 ≤ X → L ≤ X →
      ∀ P : ℝ, (X : ℝ) ^ (5/12 : ℝ) ≤ P →
      ∀ r a : ℕ, r ^ 24 ≤ X → ‖aliased X L P r a‖ ≤ C * (X : ℝ) ^ (31/12 : ℝ) := by
  obtain ⟨C,hC,H⟩ := primes_amplitude hGRH (η := (1/256 : ℝ)) (by norm_num)
  refine ⟨C^2 * (258:ℝ)^6,by positivity,?_⟩
  intro X L hX hLX P hP r a hr
  let x : ℝ := X
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx0 := zero_lt_one.trans_le hx
  have hX1 : 1 ≤ X := by omega
  have hlog := logBudget_one hx
  have h6 : logBudget x^6 ≤ (258:ℝ)^6 * x ^ (6/256 : ℝ) := by
    have hl := pow_le_pow_left₀ (show 0 ≤ logBudget x by linarith)
      (logBudget_power x hx) 6
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1/256 : ℝ)) 6, ← Real.rpow_mul hx0.le] at hl
    norm_num at hl ⊢
    exact hl
  calc
    _ ≤ (r : ℝ) * ((C * x ^ (3/4+1/256 : ℝ) * logBudget x^2)^2 *
        x * logBudget x^2) := aliased_le hX1 hLX P r a (by positivity) (H X L hX hLX P hP)
    _ = C^2 * (r : ℝ) * ((x ^ (3/4+1/256 : ℝ))^2 * x) * logBudget x^6 := by ring
    _ ≤ C^2 * (x ^ (1/24 : ℝ)) * ((x ^ (3/4+1/256 : ℝ))^2 * x) *
        ((258:ℝ)^6 * x ^ (6/256 : ℝ)) := by gcongr; exact rpow_of_pow_le hr
    _ = C^2 * (258:ℝ)^6 * x ^ (1/24 + (3/4+1/256)*2 + 1 + 6/256 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (3/4+1/256 : ℝ)) 2, ← Real.rpow_mul hx0.le]
      calc
        _ = C^2 * (258:ℝ)^6 *
            (x ^ (1/24 : ℝ) * x ^ ((3/4+1/256)*2 : ℝ) * x ^ (1 : ℝ) * x ^ (6/256 : ℝ)) := by
          rw [Real.rpow_one]
          ring
        _ = _ := by simp only [Real.rpow_add hx0]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
        (by positivity)

end MinorArcVarianceProof

end

open MeasureTheory
open scoped BigOperators Interval Topology
open MinorArcVarianceProof

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.MinorArcVariancePrimeProgressionAlias : (by
  classical
  exact
    let e : ℝ → ℂ := fun x =>
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let primeSum : ℕ → ℝ → ℝ → ℂ := fun X ε₀ t =>
      ∑ p ∈ ((Finset.range (X + 1)).filter (fun p : ℕ =>
        p.Prime ∧ Real.rpow (X : ℝ) (1 - ε₀) < (p : ℝ))),
        (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * t)
    let minor : ℕ → ℝ → Set ℝ := fun X P =>
      {t : ℝ | ¬∃ (q a : ℕ) (j : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a < q ∧
        Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ) - (j : ℝ)| ≤ P / ((q : ℝ) * (X : ℝ))}
    let patch : ℕ → ℝ → ℝ → ℝ → ℂ := fun X ε₀ P =>
      (minor X P).indicator (fun t => primeSum X ε₀ t ^ 2)
    let aliased : ℕ → ℝ → ℝ → ℕ → ℕ → ℂ := fun X ε₀ P r a =>
      ∑ h ∈ Finset.Icc 1 (r - 1),
        e (-((a : ℝ) * (h : ℝ) / (r : ℝ))) *
          intervalIntegral (fun t : ℝ =>
            patch X ε₀ P (t + (h : ℝ) / (r : ℝ)) * star (patch X ε₀ P t))
            0 1 MeasureTheory.volume
    ∀ ε : ℝ, 0 < ε → ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 100 →
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        ∀ P : ℝ, Real.rpow (X : ℝ) (5 / 12) ≤ P →
          P ≤ Real.rpow (X : ℝ) (4 / 9) → ∀ r a : ℕ,
          r.Prime → 3 ≤ r → a < r → r ^ 24 ≤ X →
          ‖aliased X ε₀ P r a‖ ≤ C * Real.rpow (X : ℝ) (31 / 12 + ε)) := by
  have hGRH : GRHInput := LFunction_eq_zero_re
  dsimp only
  intro ε hε ε₀ hε₀ _hε₀max
  obtain ⟨C,hC,H⟩ := aliased_bound hGRH
  refine ⟨C,hC,256,by norm_num,?_⟩
  intro X hX P hP _hPmax r a _hr _hr3 _ha hr24
  let L : ℕ := ⌊(X : ℝ) ^ (1-ε₀)⌋₊
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hL : L ≤ X := by
    have hh : (L : ℝ) ≤ (X : ℝ) ^ (1-ε₀) := Nat.floor_le (by positivity)
    have h' : (X : ℝ) ^ (1-ε₀) ≤ (X : ℝ) := by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx
        (show 1-ε₀ ≤ (1 : ℝ) by linarith))
    exact_mod_cast hh.trans h'
  have hw (p : ℕ) : L < p ↔ (X : ℝ) ^ (1 - ε₀) < (p : ℝ) :=
    Nat.floor_lt (by positivity)
  have hset : ((Finset.range (X+1)).filter (fun p : ℕ =>
      p.Prime ∧ Real.rpow (X : ℝ) (1-ε₀) < (p : ℝ))) =
        ((Finset.Ico (L+1) (X+1)).filter Nat.Prime) := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hn,hp,hlt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.succ_le_of_lt ((hw p).mpr hlt), Finset.mem_range.mp hn⟩, hp⟩
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hn,hp⟩
      rcases Finset.mem_Ico.mp hn with ⟨hl,hx'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx', hp, (hw p).mp (Nat.lt_of_succ_le hl)⟩
  have hSum (t : ℝ) :
      (∑ p ∈ ((Finset.range (X+1)).filter (fun p : ℕ =>
        p.Prime ∧ Real.rpow (X : ℝ) (1-ε₀) < (p : ℝ))),
          (Real.log (p : ℝ) : ℂ) * phase ((p : ℝ) * t)) = primes X L t := by
    rw [hset, primes, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.Prime <;> simp [primeWeight,h]
  have hn : ‖aliased X L P r a‖ ≤ C * (X : ℝ) ^ (31/12 : ℝ) := H X L hX hL P hP r a hr24
  have hPow : (X : ℝ) ^ (31/12 : ℝ) ≤ (X : ℝ) ^ (31/12+ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hc := hn.trans (mul_le_mul_of_nonneg_left hPow hC.le)
  convert hc using 1
  unfold aliased patch
  simp_rw [← hSum]
  rfl
