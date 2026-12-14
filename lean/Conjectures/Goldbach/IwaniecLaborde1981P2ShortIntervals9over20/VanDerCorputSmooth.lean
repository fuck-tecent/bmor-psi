import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs

open Finset BigOperators MeasureTheory

namespace IwaniecLaborde

noncomputable section

/-! ### 0. Derivative of `x ↦ eC (f x)` -/

lemma hasDerivAt_eC_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x => eC (f x)) (2 * Real.pi * Complex.I * (f' : ℂ) * eC (f t)) t := by
  have hc := (hasDerivAt_eC (f t)).scomp t hf
  have heq : f' • (2 * (Real.pi : ℂ) * Complex.I * eC (f t)) =
      2 * Real.pi * Complex.I * (f' : ℂ) * eC (f t) := by
    rw [Complex.real_smul]; ring
  rw [heq] at hc
  exact hc

/-! ### 1. Smoothness and derivative bounds for `phiUnit` and `phiWeight` -/

private def diffOp (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * h)) * (f (x + h) - f (x - h))

private lemma deriv_avgBox_eq {h : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (avgBox h f) = diffOp h f := by
  ext x
  exact (hasDerivAt_avgBox hf x).deriv

private lemma contDiff_diffOp {h : ℝ} {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (diffOp h f) := by
  unfold diffOp
  exact contDiff_const.mul
    ((hf.comp (contDiff_id.add contDiff_const)).sub (hf.comp (contDiff_id.sub contDiff_const)))

private lemma iteratedDeriv_diffOp {h : ℝ} {p : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ p f) :
    iteratedDeriv p (diffOp h f) = diffOp h (iteratedDeriv p f) := by
  ext x
  have h1 : ContDiff ℝ p (fun z : ℝ => f (z + h)) := hf.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ p (fun z : ℝ => f (z - h)) := hf.comp (contDiff_id.sub contDiff_const)
  have hsub : (fun z : ℝ => f (z + h) - f (z - h)) =
      (fun z : ℝ => f (z + h)) - (fun z : ℝ => f (z - h)) := rfl
  have hneg : (fun z : ℝ => f (z - h)) = fun z : ℝ => f (z + (-h)) := by
    ext z; simp [sub_eq_add_neg]
  unfold diffOp
  rw [iteratedDeriv_const_mul (1 / (2 * h)) (h1.sub h2).contDiffAt,
    hsub, iteratedDeriv_sub h1.contDiffAt h2.contDiffAt,
    iteratedDeriv_comp_add_const p f h, hneg, iteratedDeriv_comp_add_const p f (-h)]
  simp [sub_eq_add_neg]

private lemma iter_avgBox_smooth {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h) (k : ℕ) :
    let box := Set.indicator (Set.Icc a b) (fun _ : ℝ => (1 : ℝ))
    let g := (avgBox h)^[k + 1] box
    ContDiff ℝ k g ∧
    (∀ p ≤ k, ∀ x : ℝ, |iteratedDeriv p g x| ≤ (1 / h) ^ p) ∧
    (∀ p ≤ k, ∀ x : ℝ,
      x < a - ((k + 1 : ℕ) : ℝ) * h ∨ b + ((k + 1 : ℕ) : ℝ) * h < x →
      iteratedDeriv p g x = 0) := by
  intro box
  induction k with
  | zero =>
    have h0 := iter_avgBox_general hab hh 0
    have h1 := iter_avgBox_general hab hh 1
    have hcont : Continuous ((avgBox h)^[1] box) := by
      rw [Function.iterate_one]
      exact avgBox_continuous (fun u v => h0.2.2.2.2.2.1.intervalIntegrable)
    refine ⟨contDiff_zero.mpr hcont, ?_, ?_⟩
    · intro p hp x
      have hp0 : p = 0 := by omega
      subst hp0
      simp only [iteratedDeriv_zero, pow_zero]
      rw [abs_of_nonneg (h1.1 x)]
      exact h1.2.1 x
    · intro p hp x hx
      have hp0 : p = 0 := by omega
      subst hp0
      simp only [iteratedDeriv_zero]
      exact h1.2.2.2.1 x hx
  | succ k ih =>
    rcases ih with ⟨hcd_prev, hbd_prev, hsupp_prev⟩
    set prev := (avgBox h)^[k + 1] box
    have hstep : (avgBox h)^[k + 2] box = avgBox h prev :=
      Function.iterate_succ_apply' (avgBox h) (k + 1) box
    have hcont_prev : Continuous prev := hcd_prev.continuous
    have hderiv_eq : deriv (avgBox h prev) = diffOp h prev := deriv_avgBox_eq hcont_prev
    have hdiff_cur : Differentiable ℝ (avgBox h prev) :=
      fun x => (hasDerivAt_avgBox hcont_prev x).differentiableAt
    have hcd_cur : ContDiff ℝ (k + 1 : ℕ) (avgBox h prev) := by
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff_cur, by simp, ?_⟩
      rw [hderiv_eq]
      exact contDiff_diffOp hcd_prev
    rw [hstep]
    refine ⟨hcd_cur, ?_, ?_⟩
    · intro p hp x
      cases p with
      | zero =>
        simp only [iteratedDeriv_zero, pow_zero]
        have hgen := iter_avgBox_general hab hh (k + 2)
        dsimp only at hgen
        rw [hstep] at hgen
        rw [abs_of_nonneg (hgen.1 x)]
        exact hgen.2.1 x
      | succ q =>
        have hqk : q ≤ k := by omega
        have hcd_q : ContDiff ℝ q prev := hcd_prev.of_le (by exact_mod_cast hqk)
        rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_diffOp hcd_q]
        unfold diffOp
        have h1 := hbd_prev q hqk (x + h)
        have h2 := hbd_prev q hqk (x - h)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * h))]
        calc (1 / (2 * h)) * |iteratedDeriv q prev (x + h) - iteratedDeriv q prev (x - h)|
            ≤ (1 / (2 * h)) * (|iteratedDeriv q prev (x + h)| + |iteratedDeriv q prev (x - h)|) := by
              gcongr; exact abs_sub _ _
          _ ≤ (1 / (2 * h)) * ((1 / h) ^ q + (1 / h) ^ q) := by gcongr
          _ = (1 / h) ^ (q + 1) := by rw [pow_succ']; field_simp [hh.ne']; ring
    · intro p hp x hx
      cases p with
      | zero =>
        simp only [iteratedDeriv_zero]
        have hgen := iter_avgBox_general hab hh (k + 2)
        dsimp only at hgen
        rw [hstep] at hgen
        exact hgen.2.2.2.1 x hx
      | succ q =>
        have hqk : q ≤ k := by omega
        have hcd_q : ContDiff ℝ q prev := hcd_prev.of_le (by exact_mod_cast hqk)
        rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_diffOp hcd_q]
        unfold diffOp
        have hplus : iteratedDeriv q prev (x + h) = 0 := by
          refine hsupp_prev q hqk (x + h) ?_
          rcases hx with hlt | hgt
          · left; push_cast at hlt ⊢; linarith
          · right; push_cast at hgt ⊢; linarith
        have hminus : iteratedDeriv q prev (x - h) = 0 := by
          refine hsupp_prev q hqk (x - h) ?_
          rcases hx with hlt | hgt
          · left; push_cast at hlt ⊢; linarith
          · right; push_cast at hgt ⊢; linarith
        rw [hplus, hminus, sub_self, mul_zero]

lemma continuous_zero_of_zero_outside {g : ℝ → ℝ} {a b : ℝ} (hg : Continuous g)
    (hsupp : ∀ x, x < a ∨ b < x → g x = 0) {x : ℝ} (hx : x ≤ a ∨ b ≤ x) : g x = 0 := by
  rcases hx with hle | hge
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · have hlim : Filter.Tendsto (fun n : ℕ => g (x - 1 / ((n + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds (g x)) := by
        refine hg.continuousAt.tendsto.comp ?_
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h0 : (fun n : ℕ => g (x - 1 / ((n + 1 : ℕ) : ℝ))) = fun _ => 0 := by
        ext n; exact hsupp _ (Or.inl (sub_lt_self x (by positivity)))
      rw [h0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · exact hsupp x (Or.inl hlt)
  · rcases eq_or_lt_of_le hge with hxb | hgt
    · subst hxb
      have hlim : Filter.Tendsto (fun n : ℕ => g (b + 1 / ((n + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds (g b)) := by
        refine hg.continuousAt.tendsto.comp ?_
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h0 : (fun n : ℕ => g (b + 1 / ((n + 1 : ℕ) : ℝ))) = fun _ => 0 := by
        ext n; exact hsupp _ (Or.inr (lt_add_of_pos_right b (by positivity)))
      rw [h0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · exact hsupp x (Or.inr hgt)

lemma phiWeight_smooth_derivs {r : ℕ} (hr : 1 ≤ r) {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ (r - 1 : ℕ) (phiWeight r M) ∧
    (∀ p ≤ r - 1, ∀ x : ℝ, |iteratedDeriv p (phiWeight r M) x| ≤ (10 * (r : ℝ)) ^ p / M ^ p) ∧
    (∀ p ≤ r - 1, ∀ x : ℝ, x ≤ (4 / 5) * M ∨ (11 / 5) * M ≤ x →
      iteratedDeriv p (phiWeight r M) x = 0) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hh : (0 : ℝ) < 1 / (10 * (r : ℝ)) := by positivity
  have hsm := iter_avgBox_smooth (a := 9 / 10) (b := 21 / 10) (by norm_num) hh (r - 1)
  dsimp only at hsm
  have hunit_eq : (avgBox (1 / (10 * (r : ℝ))))^[r - 1 + 1]
      (Set.indicator (Set.Icc (9 / 10 : ℝ) (21 / 10)) (fun _ : ℝ => (1 : ℝ))) = phiUnit r := by
    unfold phiUnit phiBox0; congr 1; omega
  rw [hunit_eq] at hsm
  rcases hsm with ⟨hcd_u, hbd_u, hsupp_u⟩
  have hprod : ((r - 1 + 1 : ℕ) : ℝ) * (1 / (10 * (r : ℝ))) = 1 / 10 := by
    rw [show r - 1 + 1 = r by omega]; field_simp [hrpos.ne']
  have hinv_h : 1 / (1 / (10 * (r : ℝ))) = 10 * (r : ℝ) := by field_simp [hrpos.ne']
  have hpw_eq : phiWeight r M = fun x => phiUnit r (M⁻¹ * x) := by
    ext x; unfold phiWeight; rw [div_eq_inv_mul]
  have hcd_w : ContDiff ℝ (r - 1 : ℕ) (phiWeight r M) := by
    rw [hpw_eq]; exact hcd_u.comp (contDiff_const.mul contDiff_id)
  refine ⟨hcd_w, ?_, ?_⟩
  · intro p hp x
    have hcd_p : ContDiff ℝ p (phiUnit r) := hcd_u.of_le (by exact_mod_cast hp)
    rw [hpw_eq, iteratedDeriv_comp_const_mul hcd_p M⁻¹]
    rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hM), inv_pow]
    have h1 := hbd_u p hp (M⁻¹ * x)
    rw [hinv_h] at h1
    calc (M ^ p)⁻¹ * |iteratedDeriv p (phiUnit r) (M⁻¹ * x)|
        ≤ (M ^ p)⁻¹ * (10 * (r : ℝ)) ^ p := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (10 * (r : ℝ)) ^ p / M ^ p := by rw [div_eq_inv_mul]
  · intro p hp x hx
    have hcd_p : ContDiff ℝ p (phiUnit r) := hcd_u.of_le (by exact_mod_cast hp)
    have hcont_p : Continuous (iteratedDeriv p (phiWeight r M)) :=
      hcd_w.continuous_iteratedDeriv p (by exact_mod_cast hp)
    refine continuous_zero_of_zero_outside hcont_p ?_ hx
    intro y hy
    rw [hpw_eq, iteratedDeriv_comp_const_mul hcd_p M⁻¹]
    have hzero : iteratedDeriv p (phiUnit r) (M⁻¹ * y) = 0 := by
      refine hsupp_u p hp (M⁻¹ * y) ?_
      rw [hprod]
      rcases hy with hlt | hgt
      · left; rw [← div_eq_inv_mul, div_lt_iff₀ hM]; linarith
      · right; rw [← div_eq_inv_mul, lt_div_iff₀ hM]; linarith
    dsimp only; rw [hzero, mul_zero]

/-! ### 2. Non-stationary phase: `ℓ = 0` (`p`-fold IBP) and `ℓ ≠ 0` outside `(L, L₁]` (`p = 2` IBP) -/

private def opD2 (u : ℝ → ℝ) : ℝ → ℝ :=
  fun x => deriv (fun y => y ^ 2 * u y) x

private lemma iteratedDeriv_sq_zero {k : ℕ} (hk : 3 ≤ k) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => y ^ 2) x = 0 := by
  have h3 : iteratedDeriv 3 (fun y : ℝ => y ^ 2) = fun _ => 0 := by
    have h1 : deriv (fun y : ℝ => y ^ 2) = fun y : ℝ => 2 * y := by
      ext y; simp
    have h2 : deriv (fun y : ℝ => 2 * y) = fun _ : ℝ => (2 : ℝ) := by
      ext y; simp
    have h3' : deriv (fun _ : ℝ => (2 : ℝ)) = fun _ : ℝ => (0 : ℝ) := by
      ext y; exact (hasDerivAt_const y (2 : ℝ)).deriv
    rw [iteratedDeriv_succ', h1, iteratedDeriv_succ', h2, iteratedDeriv_succ', h3',
      iteratedDeriv_zero]
  have hsub : k = (k - 3) + 3 := by omega
  rw [hsub]
  have hcomp : ∀ m : ℕ, iteratedDeriv (m + 3) (fun y : ℝ => y ^ 2) = fun _ => 0 := by
    intro m
    induction m with
    | zero => simpa using h3
    | succ m ih =>
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, iteratedDeriv_succ, ih]
      ext y; exact (hasDerivAt_const y (0 : ℝ)).deriv
  exact congrFun (hcomp (k - 3)) x

private lemma opD2_step {M B : ℝ} (hM : 0 < M) (hB : 0 ≤ B) {k : ℕ} {u : ℝ → ℝ}
    (hu_cd : ContDiff ℝ (k + 1 : ℕ) u)
    (hu_bd : ∀ j ≤ k + 1, ∀ x ∈ Set.Icc ((4 / 5) * M) ((11 / 5) * M),
      |iteratedDeriv j u x| ≤ B / M ^ j)
    (hu_supp : ∀ x, x < (4 / 5) * M ∨ (11 / 5) * M < x → u x = 0) :
    ContDiff ℝ k (opD2 u) ∧
    (∀ j ≤ k, ∀ x ∈ Set.Icc ((4 / 5) * M) ((11 / 5) * M),
      |iteratedDeriv j (opD2 u) x| ≤ (6 * (((k : ℝ) + 2) ^ 2) * B * M) / M ^ j) ∧
    (∀ x, x < (4 / 5) * M ∨ (11 / 5) * M < x → opD2 u x = 0) := by
  have hmul_cd : ContDiff ℝ (k + 1 : ℕ) (fun y : ℝ => y ^ 2 * u y) :=
    (contDiff_id.pow 2).mul hu_cd
  have hcd_D2 : ContDiff ℝ k (opD2 u) := by
    unfold opD2
    have h := (contDiff_succ_iff_deriv (n := (k : WithTop ℕ∞))).mp
      (by simpa [Nat.cast_add, Nat.cast_one] using hmul_cd)
    exact h.2.2
  refine ⟨hcd_D2, ?_, ?_⟩
  · intro j hj x hx
    have hx_nn : 0 ≤ x := by linarith [hx.1]
    have hx_le : x ≤ (11 / 5) * M := hx.2
    have hsucc : iteratedDeriv j (opD2 u) x = iteratedDeriv (j + 1) (fun y : ℝ => y ^ 2 * u y) x := by
      unfold opD2; rw [← iteratedDeriv_succ']
    rw [hsucc]
    have hcd_sq : ContDiffAt ℝ (j + 1 : ℕ) (fun y : ℝ => y ^ 2) x :=
      ((contDiff_id.pow 2).of_le le_top).contDiffAt
    have hcd_u : ContDiffAt ℝ (j + 1 : ℕ) u x :=
      (hu_cd.of_le (by exact_mod_cast (show j + 1 ≤ k + 1 by omega))).contDiffAt
    have hleib := iteratedDeriv_mul hcd_sq hcd_u
    change |iteratedDeriv (j + 1) ((fun y : ℝ => y ^ 2) * u) x| ≤ _
    rw [hleib]
    have hd0 : iteratedDeriv 0 (fun y : ℝ => y ^ 2) x = x ^ 2 := by simp
    have hd1 : iteratedDeriv 1 (fun y : ℝ => y ^ 2) x = 2 * x := by
      rw [iteratedDeriv_one]; simp
    have hd2 : iteratedDeriv 2 (fun y : ℝ => y ^ 2) x = 2 := by
      have h1 : deriv (fun y : ℝ => y ^ 2) = fun y : ℝ => 2 * y := by ext y; simp
      rw [iteratedDeriv_succ', h1, iteratedDeriv_one]; simp
    have hterm_bd : ∀ i ∈ Finset.range (j + 2),
        |((j + 1).choose i : ℝ) * iteratedDeriv i (fun y : ℝ => y ^ 2) x *
          iteratedDeriv (j + 1 - i) u x| ≤
        (if i = 0 then 5 * B * M / M ^ j
         else if i = 1 then 5 * ((j + 1 : ℕ) : ℝ) * B * M / M ^ j
         else if i = 2 then ((j + 1 : ℕ) : ℝ) * (j : ℝ) * B * M / M ^ j
         else 0) := by
      intro i _
      match i with
      | 0 =>
        simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, hd0]
        rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
        have hx2 : x ^ 2 ≤ 5 * M ^ 2 := by nlinarith
        calc x ^ 2 * |iteratedDeriv (j + 1) u x|
            ≤ (5 * M ^ 2) * (B / M ^ (j + 1)) :=
              mul_le_mul hx2 (hu_bd (j + 1) (by omega) x hx) (abs_nonneg _) (by positivity)
          _ = 5 * B * M / M ^ j := by rw [pow_succ]; field_simp [hM.ne']; ring
      | 1 =>
        simp only [Nat.one_ne_zero, ↓reduceIte, Nat.choose_one_right, Nat.add_sub_cancel, hd1]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ)),
          abs_of_nonneg (by linarith : 0 ≤ 2 * x)]
        have h2x : 2 * x ≤ 5 * M := by linarith
        calc ((j + 1 : ℕ) : ℝ) * (2 * x) * |iteratedDeriv j u x|
            ≤ ((j + 1 : ℕ) : ℝ) * (5 * M) * (B / M ^ j) := by
              have hmul1 : ((j + 1 : ℕ) : ℝ) * (2 * x) ≤ ((j + 1 : ℕ) : ℝ) * (5 * M) :=
                mul_le_mul_of_nonneg_left h2x (by positivity)
              exact mul_le_mul hmul1 (hu_bd j (by omega) x hx) (abs_nonneg _) (by positivity)
          _ = 5 * ((j + 1 : ℕ) : ℝ) * B * M / M ^ j := by ring
      | 2 =>
        simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, hd2]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · have hch : (((j + 1).choose 2 : ℕ) : ℝ) * 2 = ((j + 1 : ℕ) : ℝ) * (j : ℝ) := by
            have hc : (j + 1).choose 2 * 2 = (j + 1) * j := by
              rw [Nat.choose_two_right]
              exact Nat.div_mul_cancel (Nat.even_mul_pred_self (j + 1)).two_dvd
            exact_mod_cast hc
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hch]
          have hpow : M ^ (j + 1 - 2) * M = M ^ j := by rw [← pow_succ]; congr 1; omega
          calc ((j + 1 : ℕ) : ℝ) * (j : ℝ) * |iteratedDeriv (j + 1 - 2) u x|
              ≤ ((j + 1 : ℕ) : ℝ) * (j : ℝ) * (B / M ^ (j + 1 - 2)) :=
                mul_le_mul_of_nonneg_left (hu_bd (j + 1 - 2) (by omega) x hx) (by positivity)
            _ = ((j + 1 : ℕ) : ℝ) * (j : ℝ) * B * M / M ^ j := by
                rw [← hpow]; field_simp [hM.ne']
      | i3 + 3 =>
        have h0 : i3 + 3 ≠ 0 := by omega
        have h1 : i3 + 3 ≠ 1 := by omega
        have h2 : i3 + 3 ≠ 2 := by omega
        simp only [h0, h1, h2, ↓reduceIte]
        rw [iteratedDeriv_sq_zero (by omega), mul_zero, zero_mul, abs_zero]
    have hsum_bd : ∑ i ∈ Finset.range (j + 2),
        (if i = 0 then 5 * B * M / M ^ j
         else if i = 1 then 5 * ((j + 1 : ℕ) : ℝ) * B * M / M ^ j
         else if i = 2 then ((j + 1 : ℕ) : ℝ) * (j : ℝ) * B * M / M ^ j
         else 0) ≤
        (5 + 5 * ((j + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) * (j : ℝ)) * (B * M / M ^ j) := by
      have hterm_le : ∀ i ∈ Finset.range (j + 2),
          (if i = 0 then 5 * B * M / M ^ j
           else if i = 1 then 5 * ((j + 1 : ℕ) : ℝ) * B * M / M ^ j
           else if i = 2 then ((j + 1 : ℕ) : ℝ) * (j : ℝ) * B * M / M ^ j
           else 0) =
          (if i = 0 then 5 * B * M / M ^ j else 0) +
          (if i = 1 then 5 * ((j + 1 : ℕ) : ℝ) * B * M / M ^ j else 0) +
          (if i = 2 then ((j + 1 : ℕ) : ℝ) * (j : ℝ) * B * M / M ^ j else 0) := by
        intro i _; rcases i with _ | _ | _ | i3 <;> simp
      rw [Finset.sum_congr rfl hterm_le, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h0 : ∑ i ∈ Finset.range (j + 2), (if i = 0 then 5 * B * M / M ^ j else 0) =
          5 * B * M / M ^ j := by simp [Finset.sum_ite_eq']
      have h1 : ∑ i ∈ Finset.range (j + 2), (if i = 1 then 5 * ((j + 1 : ℕ) : ℝ) * B * M / M ^ j else 0) =
          5 * ((j + 1 : ℕ) : ℝ) * B * M / M ^ j := by simp [Finset.sum_ite_eq']
      have h2 : ∑ i ∈ Finset.range (j + 2), (if i = 2 then ((j + 1 : ℕ) : ℝ) * (j : ℝ) * B * M / M ^ j else 0) ≤
          ((j + 1 : ℕ) : ℝ) * (j : ℝ) * B * M / M ^ j := by
        simp only [Finset.sum_ite_eq', Finset.mem_range]
        split_ifs
        · exact le_rfl
        · positivity
      rw [h0, h1]
      have heq : 5 * B * M / M ^ j + 5 * ((j + 1 : ℕ) : ℝ) * B * M / M ^ j +
          ((j + 1 : ℕ) : ℝ) * (j : ℝ) * B * M / M ^ j =
          (5 + 5 * ((j + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) * (j : ℝ)) * (B * M / M ^ j) := by ring
      linarith
    have hcoeff : 5 + 5 * ((j + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) * (j : ℝ) ≤ 6 * (((k : ℝ) + 2) ^ 2) := by
      have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
      push_cast; nlinarith
    calc |∑ i ∈ Finset.range (j + 2), ((j + 1).choose i : ℝ) *
            iteratedDeriv i (fun y : ℝ => y ^ 2) x * iteratedDeriv (j + 1 - i) u x|
        ≤ ∑ i ∈ Finset.range (j + 2), |((j + 1).choose i : ℝ) *
            iteratedDeriv i (fun y : ℝ => y ^ 2) x * iteratedDeriv (j + 1 - i) u x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (5 + 5 * ((j + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) * (j : ℝ)) * (B * M / M ^ j) :=
          (Finset.sum_le_sum hterm_bd).trans hsum_bd
      _ ≤ (6 * (((k : ℝ) + 2) ^ 2)) * (B * M / M ^ j) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (6 * (((k : ℝ) + 2) ^ 2) * B * M) / M ^ j := by ring
  · intro x hx
    unfold opD2
    have hloc : (fun y : ℝ => y ^ 2 * u y) =ᶠ[nhds x] fun _ => 0 := by
      rcases hx with hlt | hgt
      · filter_upwards [eventually_lt_nhds hlt] with y hy
        rw [hu_supp y (Or.inl hy), mul_zero]
      · filter_upwards [eventually_gt_nhds hgt] with y hy
        rw [hu_supp y (Or.inr hy), mul_zero]
    rw [hloc.deriv_eq, deriv_const]

private lemma ibp_zero_one_step {M t : ℝ} (hM : 0 < M) (ht : 0 < t) {u : ℝ → ℝ}
    (hu_cd : ContDiff ℝ (1 : ℕ) u)
    (hu_supp : ∀ x, x < (4 / 5) * M ∨ (11 / 5) * M < x → u x = 0) :
    ∫ m in ((4 / 5) * M)..((11 / 5) * M), (u m : ℂ) * eC (t / m) =
      (1 / (2 * Real.pi * Complex.I * (t : ℂ))) *
        ∫ m in ((4 / 5) * M)..((11 / 5) * M), (opD2 u m : ℂ) * eC (t / m) := by
  set A : ℝ := (4 / 5) * M
  set B : ℝ := (11 / 5) * M
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hmul_cd : ContDiff ℝ (1 : ℕ) (fun y : ℝ => y ^ 2 * u y) := (contDiff_id.pow 2).mul hu_cd
  have hD2_cont : Continuous (opD2 u) := by
    unfold opD2
    exact ((contDiff_succ_iff_deriv (n := (0 : WithTop ℕ∞))).mp (by simpa using hmul_cd)).2.2.continuous
  let U : ℝ → ℂ := fun m => ((m ^ 2 * u m : ℝ) : ℂ)
  let U' : ℝ → ℂ := fun m => (opD2 u m : ℂ)
  let V : ℝ → ℂ := fun m => eC (t / m)
  let V' : ℝ → ℂ := fun m => 2 * Real.pi * Complex.I * ((-t / m ^ 2 : ℝ) : ℂ) * eC (t / m)
  have hU : ∀ m ∈ Set.uIcc A B, HasDerivAt U (U' m) m := by
    intro m _
    exact ((hmul_cd.differentiable (by norm_num) m).hasDerivAt).ofReal_comp
  have hV : ∀ m ∈ Set.uIcc A B, HasDerivAt V (V' m) m := by
    intro m hm
    rw [Set.uIcc_of_le hAB] at hm
    have hmpos : 0 < m := lt_of_lt_of_le hApos hm.1
    have hdiv : HasDerivAt (fun y : ℝ => t / y) (-t / m ^ 2) m := by
      have h1 := (hasDerivAt_inv hmpos.ne').const_mul t
      convert h1 using 1
      · ext y; rw [div_eq_mul_inv]
      · rw [div_eq_mul_inv]; ring
    exact hasDerivAt_eC_comp hdiv
  have hU'_int : IntervalIntegrable U' volume A B :=
    (Complex.continuous_ofReal.comp hD2_cont).intervalIntegrable A B
  have hV'_cont : ContinuousOn V' (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hAB]
    have hc1 : ContinuousOn (fun m : ℝ => ((-t / m ^ 2 : ℝ) : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.div (continuousOn_pow 2) fun m hm =>
          pow_ne_zero 2 (lt_of_lt_of_le hApos hm.1).ne')
    have hc2 : ContinuousOn (fun m : ℝ => eC (t / m)) (Set.Icc A B) :=
      continuous_eC.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun m hm => (lt_of_lt_of_le hApos hm.1).ne')
    exact (continuousOn_const.mul hc1).mul hc2
  have hV'_int : IntervalIntegrable V' volume A B := hV'_cont.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int
  have huA : u A = 0 := continuous_zero_of_zero_outside hu_cd.continuous hu_supp (Or.inl le_rfl)
  have huB : u B = 0 := continuous_zero_of_zero_outside hu_cd.continuous hu_supp (Or.inr le_rfl)
  have hUA : U A = 0 := by simp [U, huA]
  have hUB : U B = 0 := by simp [U, huB]
  rw [hUA, hUB, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hLHS : ∫ m in A..B, U m * V' m =
      -(2 * Real.pi * Complex.I * (t : ℂ)) * ∫ m in A..B, (u m : ℂ) * eC (t / m) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun m hm => ?_
    rw [Set.uIcc_of_le hAB] at hm
    have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hApos hm.1).ne'
    dsimp only [U, V']
    push_cast
    field_simp [hmne]
  rw [hLHS] at hibp
  have hden : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast ht.ne')
  have hneg_eq : (2 * Real.pi * Complex.I * (t : ℂ)) * ∫ m in A..B, (u m : ℂ) * eC (t / m) =
      ∫ m in A..B, (opD2 u m : ℂ) * eC (t / m) := by
    linear_combination -hibp
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  calc ∫ m in A..B, (u m : ℂ) * eC (t / m)
      = (1 / (2 * Real.pi * Complex.I * (t : ℂ))) *
          ((2 * Real.pi * Complex.I * (t : ℂ)) * ∫ m in A..B, (u m : ℂ) * eC (t / m)) := by
        field_simp [hden, htC]
    _ = _ := by rw [hneg_eq]

lemma ibp_zero_iter (p : ℕ) :
    ∀ {M t B : ℝ} (_hM : 0 < M) (_ht : 0 < t) (_hB : 0 ≤ B) {u : ℝ → ℝ}
      (_hu_cd : ContDiff ℝ p u)
      (_hu_bd : ∀ j ≤ p, ∀ x ∈ Set.Icc ((4 / 5) * M) ((11 / 5) * M),
        |iteratedDeriv j u x| ≤ B / M ^ j)
      (_hu_supp : ∀ x, x < (4 / 5) * M ∨ (11 / 5) * M < x → u x = 0),
      ‖∫ m in ((4 / 5) * M)..((11 / 5) * M), (u m : ℂ) * eC (t / m)‖ ≤
        2 * (6 * (((p : ℝ) + 2) ^ 2)) ^ p * B * M * (M / t) ^ p := by
  induction p with
  | zero =>
    intro M t B hM _ hB u _ hu_bd _
    have hAB : (4 / 5) * M ≤ (11 / 5) * M := by linarith
    have hbd : ∀ m ∈ Set.uIoc ((4 / 5) * M) ((11 / 5) * M), ‖(u m : ℂ) * eC (t / m)‖ ≤ B := by
      intro m hm
      rw [Set.uIoc_of_le hAB] at hm
      rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
      simpa using hu_bd 0 le_rfl m ⟨hm.1.le, hm.2⟩
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [abs_of_nonneg (by linarith : 0 ≤ (11 / 5) * M - (4 / 5) * M)] at hle
    simp only [pow_zero, mul_one]
    have hlen : (11 / 5) * M - (4 / 5) * M ≤ 2 * M := by linarith
    calc ‖∫ m in ((4 / 5) * M)..((11 / 5) * M), (u m : ℂ) * eC (t / m)‖
        ≤ B * ((11 / 5) * M - (4 / 5) * M) := hle
      _ ≤ B * (2 * M) := mul_le_mul_of_nonneg_left hlen hB
      _ = 2 * B * M := by ring
  | succ p ih =>
    intro M t B hM ht hB u hu_cd hu_bd hu_supp
    have hcd1 : ContDiff ℝ (1 : ℕ) u := hu_cd.of_le (by exact_mod_cast (show 1 ≤ p + 1 by omega))
    rw [ibp_zero_one_step hM ht hcd1 hu_supp, norm_mul]
    have hstep := opD2_step hM hB hu_cd hu_bd hu_supp
    have hih := ih hM ht (by positivity : 0 ≤ 6 * (((p : ℝ) + 2) ^ 2) * B * M)
      hstep.1 hstep.2.1 hstep.2.2
    have hinv_norm : ‖(1 : ℂ) / (2 * Real.pi * Complex.I * (t : ℂ))‖ ≤ 1 / t := by
      rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      refine one_div_le_one_div_of_le ht ?_
      nlinarith [Real.pi_gt_three]
    have hbase : 6 * (((p : ℝ) + 2) ^ 2) ≤ 6 * ((((p + 1 : ℕ) : ℝ) + 2) ^ 2) := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      push_cast; nlinarith
    have hpow_le : (6 * (((p : ℝ) + 2) ^ 2)) ^ p * (6 * (((p : ℝ) + 2) ^ 2)) ≤
        (6 * ((((p + 1 : ℕ) : ℝ) + 2) ^ 2)) ^ (p + 1) := by
      rw [pow_succ]
      have hnn1 : 0 ≤ 6 * (((p : ℝ) + 2) ^ 2) := by positivity
      have hnn2 : 0 ≤ (6 * ((((p + 1 : ℕ) : ℝ) + 2) ^ 2)) ^ p := by positivity
      exact mul_le_mul (pow_le_pow_left₀ hnn1 hbase p) hbase hnn1 hnn2
    calc ‖(1 : ℂ) / (2 * Real.pi * Complex.I * (t : ℂ))‖ *
            ‖∫ m in ((4 / 5) * M)..((11 / 5) * M), (opD2 u m : ℂ) * eC (t / m)‖
        ≤ (1 / t) * (2 * (6 * (((p : ℝ) + 2) ^ 2)) ^ p * (6 * (((p : ℝ) + 2) ^ 2) * B * M) * M * (M / t) ^ p) :=
          mul_le_mul hinv_norm hih (norm_nonneg _) (by positivity)
      _ = 2 * ((6 * (((p : ℝ) + 2) ^ 2)) ^ p * (6 * (((p : ℝ) + 2) ^ 2))) * B * M * (M / t) ^ (p + 1) := by
          rw [pow_succ]; ring
      _ ≤ 2 * (6 * ((((p + 1 : ℕ) : ℝ) + 2) ^ 2)) ^ (p + 1) * B * M * (M / t) ^ (p + 1) := by
          gcongr

private lemma ibp_exp_step {A B : ℝ} (hAB : A ≤ B) (w w' η η' : ℝ → ℝ)
    (hw : ∀ m ∈ Set.Icc A B, HasDerivAt w (w' m) m)
    (hη : ∀ m ∈ Set.Icc A B, HasDerivAt η (η' m) m)
    (hw'_cont : ContinuousOn w' (Set.Icc A B))
    (hη'_cont : ContinuousOn η' (Set.Icc A B))
    (hwA : w A = 0) (hwB : w B = 0) :
    ∫ m in A..B, ((w m * η' m : ℝ) : ℂ) * eC (η m) =
      -(1 / (2 * Real.pi * Complex.I)) * ∫ m in A..B, (w' m : ℂ) * eC (η m) := by
  let U : ℝ → ℂ := fun m => (w m : ℂ)
  let U' : ℝ → ℂ := fun m => (w' m : ℂ)
  let V : ℝ → ℂ := fun m => eC (η m)
  let V' : ℝ → ℂ := fun m => 2 * Real.pi * Complex.I * (η' m : ℂ) * eC (η m)
  have hU : ∀ m ∈ Set.uIcc A B, HasDerivAt U (U' m) m := by
    intro m hm; rw [Set.uIcc_of_le hAB] at hm; exact (hw m hm).ofReal_comp
  have hV : ∀ m ∈ Set.uIcc A B, HasDerivAt V (V' m) m := by
    intro m hm; rw [Set.uIcc_of_le hAB] at hm
    exact hasDerivAt_eC_comp (hη m hm)
  have hη_cont : ContinuousOn η (Set.Icc A B) := fun m hm => (hη m hm).continuousAt.continuousWithinAt
  have hU'_int : IntervalIntegrable U' volume A B := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hAB]
    exact Complex.continuous_ofReal.comp_continuousOn hw'_cont
  have hV'_int : IntervalIntegrable V' volume A B := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hAB]
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hη'_cont)).mul
      (continuous_eC.comp_continuousOn hη_cont)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int
  have hUA : U A = 0 := by simp [U, hwA]
  have hUB : U B = 0 := by simp [U, hwB]
  rw [hUA, hUB, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hLHS : ∫ m in A..B, U m * V' m =
      (2 * Real.pi * Complex.I) * ∫ m in A..B, ((w m * η' m : ℝ) : ℂ) * eC (η m) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun m _ => ?_
    dsimp only [U, V']; push_cast; ring
  rw [hLHS] at hibp
  have hden : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  calc ∫ m in A..B, ((w m * η' m : ℝ) : ℂ) * eC (η m)
      = (1 / (2 * Real.pi * Complex.I)) *
          ((2 * Real.pi * Complex.I) * ∫ m in A..B, ((w m * η' m : ℝ) : ℂ) * eC (η m)) := by
        field_simp [hden]
    _ = (1 / (2 * Real.pi * Complex.I)) * (-∫ m in A..B, (w' m : ℂ) * eC (η m)) := by rw [hibp]
    _ = -(1 / (2 * Real.pi * Complex.I)) * ∫ m in A..B, (w' m : ℂ) * eC (η m) := by ring

private lemma eta_deriv_lower_outside {M T t l : ℝ} (hM : 0 < M) (hT : 0 < T)
    (ht1 : T < t) (ht2 : t ≤ 2 * T) (hl : l ≤ T / (5 * M ^ 2) ∨ 5 * T / M ^ 2 < l)
    {m : ℝ} (hm1 : (4 / 5) * M ≤ m) (hm2 : m ≤ (11 / 5) * M) :
    (1 / 200) * (|l| + T / M ^ 2) ≤ |l - t / m ^ 2| := by
  have hmpos : 0 < m := by linarith
  have hm2_lo : (16 / 25) * M ^ 2 ≤ m ^ 2 := by nlinarith
  have hm2_hi : m ^ 2 ≤ (121 / 25) * M ^ 2 := by nlinarith
  have htm_lo : (25 / 121) * (T / M ^ 2) < t / m ^ 2 := by
    calc (25 / 121) * (T / M ^ 2) = T / ((121 / 25) * M ^ 2) := by ring
      _ < t / ((121 / 25) * M ^ 2) := div_lt_div_of_pos_right ht1 (by positivity)
      _ ≤ t / m ^ 2 := div_le_div_of_nonneg_left (by linarith) (by positivity) hm2_hi
  have htm_hi : t / m ^ 2 ≤ (25 / 8) * (T / M ^ 2) := by
    calc t / m ^ 2 ≤ (2 * T) / ((16 / 25) * M ^ 2) :=
          div_le_div₀ (by linarith) ht2 (by positivity) hm2_lo
      _ = (25 / 8) * (T / M ^ 2) := by ring
  have hTM2 : 0 < T / M ^ 2 := by positivity
  rcases hl with hl_lo | hl_hi
  · have hl_lo' : l ≤ (1 / 5) * (T / M ^ 2) := by
      rw [show T / (5 * M ^ 2) = (1 / 5) * (T / M ^ 2) by ring] at hl_lo; exact hl_lo
    have hneg : l - t / m ^ 2 < 0 := by linarith
    rw [abs_of_neg hneg]
    by_cases hl0 : l ≤ 0
    · rw [abs_of_nonpos hl0]; linarith
    · push Not at hl0; rw [abs_of_pos hl0]; linarith
  · have hl_hi' : 5 * (T / M ^ 2) < l := by
      rw [show 5 * T / M ^ 2 = 5 * (T / M ^ 2) by ring] at hl_hi; exact hl_hi
    have hpos : 0 < l - t / m ^ 2 := by linarith
    have hlpos : 0 < l := by linarith
    rw [abs_of_pos hpos, abs_of_pos hlpos]
    linarith

private lemma w2_pointwise_bound {M T l Λ R φ0 φ1 φ2 η1 η2 η3 : ℝ}
    (hM : 0 < M) (hT : 0 < T)
    (hΛ : Λ = |l| + T / M ^ 2) (hR : 1 ≤ R)
    (hφ0 : |φ0| ≤ 1) (hφ1 : |φ1| ≤ R / M) (hφ2 : |φ2| ≤ R ^ 2 / M ^ 2)
    (hη1 : (1 / 200) * Λ ≤ |η1|) (hη2 : |η2| ≤ 8 * Λ / M) (hη3 : |η3| ≤ 30 * Λ / M ^ 2) :
    |φ2 / η1 ^ 2 - 3 * φ1 * η2 / η1 ^ 3 - φ0 * η3 / η1 ^ 3 + 3 * φ0 * η2 ^ 2 / η1 ^ 4| ≤
      (4 * 10 ^ 11 * R ^ 2) / (M ^ 2 * Λ ^ 2) := by
  have hΛpos : 0 < Λ := by rw [hΛ]; positivity
  have hη1_pos : 0 < |η1| := by linarith
  have hη1_ne : |η1| ≠ 0 := hη1_pos.ne'
  have h1_inv : 1 / |η1| ≤ 200 / Λ := by rw [div_le_div_iff₀ hη1_pos hΛpos]; linarith
  have hrat2 : |η2| / |η1| ≤ 1600 / M := by
    calc |η2| / |η1| = |η2| * (1 / |η1|) := by ring
      _ ≤ (8 * Λ / M) * (200 / Λ) := mul_le_mul hη2 h1_inv (by positivity) (by positivity)
      _ = 1600 / M := by field_simp [hΛpos.ne', hM.ne']; ring
  have hrat3 : |η3| / |η1| ≤ 6000 / M ^ 2 := by
    calc |η3| / |η1| = |η3| * (1 / |η1|) := by ring
      _ ≤ (30 * Λ / M ^ 2) * (200 / Λ) := mul_le_mul hη3 h1_inv (by positivity) (by positivity)
      _ = 6000 / M ^ 2 := by field_simp [hΛpos.ne', hM.ne']; ring
  have hinv2 : 1 / |η1| ^ 2 ≤ 40000 / Λ ^ 2 := by
    calc 1 / |η1| ^ 2 = (1 / |η1|) ^ 2 := by ring
      _ ≤ (200 / Λ) ^ 2 := pow_le_pow_left₀ (by positivity) h1_inv 2
      _ = 40000 / Λ ^ 2 := by ring
  have hRle : R ≤ R ^ 2 := by nlinarith
  have h1R2 : 1 ≤ R ^ 2 := by nlinarith
  have hbrack : |φ2| + 3 * |φ1| * (|η2| / |η1|) + |φ0| * (|η3| / |η1|) +
      3 * |φ0| * (|η2| / |η1|) ^ 2 ≤ (10 ^ 7 * R ^ 2) / M ^ 2 := by
    have hb : 3 * |φ1| * (|η2| / |η1|) ≤ 4800 * (R ^ 2 / M ^ 2) := by
      calc 3 * |φ1| * (|η2| / |η1|) ≤ 3 * (R / M) * (1600 / M) := by gcongr
        _ = 4800 * (R / M ^ 2) := by ring
        _ ≤ 4800 * (R ^ 2 / M ^ 2) := by gcongr
    have hc : |φ0| * (|η3| / |η1|) ≤ 6000 * (R ^ 2 / M ^ 2) := by
      have hnn : 0 ≤ 6000 / M ^ 2 := by positivity
      calc |φ0| * (|η3| / |η1|) ≤ 1 * (6000 / M ^ 2) := by gcongr
        _ ≤ R ^ 2 * (6000 / M ^ 2) := by nlinarith
        _ = 6000 * (R ^ 2 / M ^ 2) := by ring
    have hd : 3 * |φ0| * (|η2| / |η1|) ^ 2 ≤ 7680000 * (R ^ 2 / M ^ 2) := by
      have hnn : 0 ≤ 7680000 / M ^ 2 := by positivity
      calc 3 * |φ0| * (|η2| / |η1|) ^ 2 ≤ 3 * 1 * (1600 / M) ^ 2 := by gcongr
        _ = 7680000 / M ^ 2 := by ring
        _ ≤ R ^ 2 * (7680000 / M ^ 2) := by nlinarith
        _ = 7680000 * (R ^ 2 / M ^ 2) := by ring
    have hnn : 0 ≤ R ^ 2 / M ^ 2 := by positivity
    rw [show (10 ^ 7 * R ^ 2) / M ^ 2 = 10 ^ 7 * (R ^ 2 / M ^ 2) by ring]
    linarith only [hφ2, hb, hc, hd, hnn]
  have hw_abs : |φ2 / η1 ^ 2 - 3 * φ1 * η2 / η1 ^ 3 - φ0 * η3 / η1 ^ 3 + 3 * φ0 * η2 ^ 2 / η1 ^ 4| ≤
      (1 / |η1| ^ 2) * (|φ2| + 3 * |φ1| * (|η2| / |η1|) + |φ0| * (|η3| / |η1|) +
        3 * |φ0| * (|η2| / |η1|) ^ 2) := by
    have h1 : |φ2 / η1 ^ 2| = (1 / |η1| ^ 2) * |φ2| := by rw [abs_div, abs_pow]; field_simp [hη1_ne]
    have h2 : |3 * φ1 * η2 / η1 ^ 3| = (1 / |η1| ^ 2) * (3 * |φ1| * (|η2| / |η1|)) := by
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      field_simp [hη1_ne]
    have h3 : |φ0 * η3 / η1 ^ 3| = (1 / |η1| ^ 2) * (|φ0| * (|η3| / |η1|)) := by
      rw [abs_div, abs_mul, abs_pow]; field_simp [hη1_ne]
    have h4 : |3 * φ0 * η2 ^ 2 / η1 ^ 4| = (1 / |η1| ^ 2) * (3 * |φ0| * (|η2| / |η1|) ^ 2) := by
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      field_simp [hη1_ne]
    have ht1 : |φ2 / η1 ^ 2 - 3 * φ1 * η2 / η1 ^ 3 - φ0 * η3 / η1 ^ 3 + 3 * φ0 * η2 ^ 2 / η1 ^ 4| ≤
        |φ2 / η1 ^ 2 - 3 * φ1 * η2 / η1 ^ 3 - φ0 * η3 / η1 ^ 3| + |3 * φ0 * η2 ^ 2 / η1 ^ 4| :=
      abs_add_le _ _
    have ht2 : |φ2 / η1 ^ 2 - 3 * φ1 * η2 / η1 ^ 3 - φ0 * η3 / η1 ^ 3| ≤
        |φ2 / η1 ^ 2 - 3 * φ1 * η2 / η1 ^ 3| + |φ0 * η3 / η1 ^ 3| :=
      abs_sub _ _
    have ht3 : |φ2 / η1 ^ 2 - 3 * φ1 * η2 / η1 ^ 3| ≤
        |φ2 / η1 ^ 2| + |3 * φ1 * η2 / η1 ^ 3| :=
      abs_sub _ _
    rw [h4] at ht1
    rw [h3] at ht2
    rw [h1, h2] at ht3
    linarith only [ht1, ht2, ht3]
  calc _ ≤ (40000 / Λ ^ 2) * ((10 ^ 7 * R ^ 2) / M ^ 2) :=
        hw_abs.trans (mul_le_mul hinv2 hbrack (by positivity) (by positivity))
    _ = (4 * 10 ^ 11 * R ^ 2) / (M ^ 2 * Λ ^ 2) := by ring

lemma ibp_nonzero_outside {r : ℕ} (hr : 4 ≤ r) {M T t l : ℝ} (hM : 0 < M) (hT : 0 < T)
    (ht1 : T < t) (ht2 : t ≤ 2 * T) (hl : l ≤ T / (5 * M ^ 2) ∨ 5 * T / M ^ 2 < l) :
    ‖∫ m in ((4 / 5) * M)..((11 / 5) * M), (phiWeight r M m : ℂ) * eC (t / m + l * m)‖ ≤
      (10 ^ 12 * (10 * (r : ℝ)) ^ 2) / (M * (|l| + T / M ^ 2) ^ 2) := by
  set A : ℝ := (4 / 5) * M
  set B : ℝ := (11 / 5) * M
  set Λ : ℝ := |l| + T / M ^ 2
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hΛpos : 0 < Λ := by dsimp only [Λ]; positivity
  have htpos : 0 < t := lt_trans hT ht1
  have hsm := phiWeight_smooth_derivs (by omega : 1 ≤ r) hM
  set φ : ℝ → ℝ := phiWeight r M
  set φ1 : ℝ → ℝ := deriv φ
  set φ2 : ℝ → ℝ := deriv φ1
  have hcd3 : ContDiff ℝ (3 : ℕ) φ := hsm.1.of_le (by exact_mod_cast (show 3 ≤ r - 1 by omega))
  have hφ_hd : ∀ m : ℝ, HasDerivAt φ (φ1 m) m := fun m =>
    (hcd3.differentiable (by norm_num) m).hasDerivAt
  have hcd2_1 : ContDiff ℝ (2 : ℕ) φ1 := by
    have h := (contDiff_succ_iff_deriv (n := ((2 : ℕ) : WithTop ℕ∞))).mp hcd3
    exact h.2.2
  have hφ1_hd : ∀ m : ℝ, HasDerivAt φ1 (φ2 m) m := fun m =>
    (hcd2_1.differentiable (by norm_num) m).hasDerivAt
  have hφ2_cont : Continuous φ2 := by
    have h := (contDiff_succ_iff_deriv (n := ((1 : ℕ) : WithTop ℕ∞))).mp hcd2_1
    exact h.2.2.continuous
  let η : ℝ → ℝ := fun m => t / m + l * m
  let η1 : ℝ → ℝ := fun m => l - t / m ^ 2
  let η2 : ℝ → ℝ := fun m => 2 * t / m ^ 3
  let η3 : ℝ → ℝ := fun m => -6 * t / m ^ 4
  have hη1_hd : ∀ m ∈ Set.Icc A B, HasDerivAt η (η1 m) m := by
    intro m hm
    have hmpos : 0 < m := lt_of_lt_of_le hApos hm.1
    have hd1 : HasDerivAt (fun x : ℝ => t / x) (-t / m ^ 2) m := by
      have h1 := (hasDerivAt_inv hmpos.ne').const_mul t
      convert h1 using 1
      · ext x; rw [div_eq_mul_inv]
      · rw [div_eq_mul_inv]; ring
    have hd2 : HasDerivAt (fun x : ℝ => l * x) l m := by
      simpa using (hasDerivAt_id m).const_mul l
    convert hd1.add hd2 using 1; dsimp only [η1]; ring
  have hη2_hd : ∀ m ∈ Set.Icc A B, HasDerivAt η1 (η2 m) m := by
    intro m hm
    have hmpos : 0 < m := lt_of_lt_of_le hApos hm.1
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * m) m := by simpa using hasDerivAt_pow 2 m
    have hd := (hasDerivAt_const m l).sub ((hpow.inv (pow_ne_zero 2 hmpos.ne')).const_mul t)
    convert hd using 1
    · ext x; simp [η1, div_eq_mul_inv]
    · dsimp only [η2]; field_simp [hmpos.ne']; ring
  have hη3_hd : ∀ m ∈ Set.Icc A B, HasDerivAt η2 (η3 m) m := by
    intro m hm
    have hmpos : 0 < m := lt_of_lt_of_le hApos hm.1
    have hpow : HasDerivAt (fun x : ℝ => x ^ 3) (3 * m ^ 2) m := by simpa using hasDerivAt_pow 3 m
    have hd := (hpow.inv (pow_ne_zero 3 hmpos.ne')).const_mul (2 * t)
    convert hd using 1
    · ext x; simp [η2, div_eq_mul_inv]
    · dsimp only [η3]; field_simp [hmpos.ne']; ring
  have hη1_lo : ∀ m ∈ Set.Icc A B, (1 / 200) * Λ ≤ |η1 m| := fun m hm =>
    eta_deriv_lower_outside hM hT ht1 ht2 hl hm.1 hm.2
  have hη1_ne : ∀ m ∈ Set.Icc A B, η1 m ≠ 0 := fun m hm h0 => by
    have := hη1_lo m hm; rw [h0, abs_zero] at this; linarith
  let w1 : ℝ → ℝ := fun m => φ m / η1 m
  let w1' : ℝ → ℝ := fun m => (φ1 m * η1 m - φ m * η2 m) / (η1 m) ^ 2
  let w2 : ℝ → ℝ := fun m => w1' m / η1 m
  let w2' : ℝ → ℝ := fun m =>
    φ2 m / (η1 m) ^ 2 - 3 * φ1 m * η2 m / (η1 m) ^ 3 -
      φ m * η3 m / (η1 m) ^ 3 + 3 * φ m * (η2 m) ^ 2 / (η1 m) ^ 4
  have hw1_hd : ∀ m ∈ Set.Icc A B, HasDerivAt w1 (w1' m) m := fun m hm =>
    (hφ_hd m).div (hη2_hd m hm) (hη1_ne m hm)
  have hw2_hd : ∀ m ∈ Set.Icc A B, HasDerivAt w2 (w2' m) m := by
    intro m hm
    have hne := hη1_ne m hm
    have hw2_eq : w2 = fun x => (φ1 x * η1 x - φ x * η2 x) / (η1 x) ^ 3 := by
      ext x; dsimp only [w2, w1']; rw [div_div, ← pow_succ]
    have hnum : HasDerivAt (fun x => φ1 x * η1 x - φ x * η2 x)
        ((φ2 m * η1 m + φ1 m * η2 m) - (φ1 m * η2 m + φ m * η3 m)) m :=
      ((hφ1_hd m).mul (hη2_hd m hm)).sub ((hφ_hd m).mul (hη3_hd m hm))
    have hden : HasDerivAt (fun x => (η1 x) ^ 3) (3 * (η1 m) ^ 2 * η2 m) m := by
      have hp := (hη2_hd m hm).fun_pow 3
      convert hp using 1
    rw [hw2_eq]
    convert hnum.div hden (pow_ne_zero 3 hne) using 1
    dsimp only [w2']; field_simp [hne]; ring
  have hη1_cont : ContinuousOn η1 (Set.Icc A B) := fun m hm => (hη2_hd m hm).continuousAt.continuousWithinAt
  have hη2_cont : ContinuousOn η2 (Set.Icc A B) := fun m hm => (hη3_hd m hm).continuousAt.continuousWithinAt
  have hη3_cont : ContinuousOn η3 (Set.Icc A B) :=
    continuousOn_const.div (continuousOn_pow 4) fun m hm => pow_ne_zero 4 (lt_of_lt_of_le hApos hm.1).ne'
  have hw1'_cont : ContinuousOn w1' (Set.Icc A B) :=
    ((hcd2_1.continuous.continuousOn.mul hη1_cont).sub (hcd3.continuous.continuousOn.mul hη2_cont)).div
      (hη1_cont.pow 2) fun m hm => pow_ne_zero 2 (hη1_ne m hm)
  have hw2'_cont : ContinuousOn w2' (Set.Icc A B) := by
    have h1 := hφ2_cont.continuousOn.div (hη1_cont.pow 2) fun m hm => pow_ne_zero 2 (hη1_ne m hm)
    have h2 := ((continuousOn_const (c := (3 : ℝ)).mul hcd2_1.continuous.continuousOn).mul hη2_cont).div
      (hη1_cont.pow 3) fun m hm => pow_ne_zero 3 (hη1_ne m hm)
    have h3 := (hcd3.continuous.continuousOn.mul hη3_cont).div
      (hη1_cont.pow 3) fun m hm => pow_ne_zero 3 (hη1_ne m hm)
    have h4 := ((continuousOn_const (c := (3 : ℝ)).mul hcd3.continuous.continuousOn).mul (hη2_cont.pow 2)).div
      (hη1_cont.pow 4) fun m hm => pow_ne_zero 4 (hη1_ne m hm)
    exact ((h1.sub h2).sub h3).add h4
  have hφ0A : φ A = 0 := by simpa [φ] using hsm.2.2 0 (by omega) A (Or.inl le_rfl)
  have hφ0B : φ B = 0 := by simpa [φ] using hsm.2.2 0 (by omega) B (Or.inr le_rfl)
  have hφ1A : φ1 A = 0 := by simpa [φ1, φ, iteratedDeriv_one] using hsm.2.2 1 (by omega) A (Or.inl le_rfl)
  have hφ1B : φ1 B = 0 := by simpa [φ1, φ, iteratedDeriv_one] using hsm.2.2 1 (by omega) B (Or.inr le_rfl)
  have hibp1 : ∫ m in A..B, (φ m : ℂ) * eC (η m) =
      -(1 / (2 * Real.pi * Complex.I)) * ∫ m in A..B, (w1' m : ℂ) * eC (η m) := by
    have hcongr : ∫ m in A..B, (φ m : ℂ) * eC (η m) =
        ∫ m in A..B, ((w1 m * η1 m : ℝ) : ℂ) * eC (η m) := by
      refine intervalIntegral.integral_congr fun m hm => ?_
      rw [Set.uIcc_of_le hAB] at hm; dsimp only [w1]; rw [div_mul_cancel₀ _ (hη1_ne m hm)]
    rw [hcongr]
    exact ibp_exp_step hAB w1 w1' η η1 hw1_hd hη1_hd hw1'_cont hη1_cont
      (by simp [w1, hφ0A]) (by simp [w1, hφ0B])
  have hibp2 : ∫ m in A..B, (w1' m : ℂ) * eC (η m) =
      -(1 / (2 * Real.pi * Complex.I)) * ∫ m in A..B, (w2' m : ℂ) * eC (η m) := by
    have hcongr : ∫ m in A..B, (w1' m : ℂ) * eC (η m) =
        ∫ m in A..B, ((w2 m * η1 m : ℝ) : ℂ) * eC (η m) := by
      refine intervalIntegral.integral_congr fun m hm => ?_
      rw [Set.uIcc_of_le hAB] at hm; dsimp only [w2]; rw [div_mul_cancel₀ _ (hη1_ne m hm)]
    rw [hcongr]
    exact ibp_exp_step hAB w2 w2' η η1 hw2_hd hη1_hd hw2'_cont hη1_cont
      (by simp [w2, w1', hφ0A, hφ1A]) (by simp [w2, w1', hφ0B, hφ1B])
  have hr1 : (1 : ℝ) ≤ 10 * (r : ℝ) := by
    have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hw2'_bd : ∀ m ∈ Set.uIoc A B,
      ‖(w2' m : ℂ) * eC (η m)‖ ≤ (4 * 10 ^ 11 * (10 * (r : ℝ)) ^ 2) / (M ^ 2 * Λ ^ 2) := by
    intro m hm
    rw [Set.uIoc_of_le hAB] at hm
    have hmIcc : m ∈ Set.Icc A B := ⟨hm.1.le, hm.2⟩
    have hmpos : 0 < m := lt_of_lt_of_le hApos hmIcc.1
    rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hφ0_bd : |φ m| ≤ 1 := by simpa [φ] using hsm.2.1 0 (by omega) m
    have hφ1_bd : |φ1 m| ≤ (10 * (r : ℝ)) / M := by
      simpa [φ1, φ, iteratedDeriv_one] using hsm.2.1 1 (by omega) m
    have hφ2_bd : |φ2 m| ≤ (10 * (r : ℝ)) ^ 2 / M ^ 2 := by
      have h2eq : φ2 m = iteratedDeriv 2 φ m := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2eq]; exact hsm.2.1 2 (by omega) m
    have hη2_bd : |η2 m| ≤ 8 * Λ / M := by
      have hm3 : (64 / 125) * M ^ 3 ≤ m ^ 3 := by
        calc (64 / 125) * M ^ 3 = ((4 / 5) * M) ^ 3 := by ring
          _ ≤ m ^ 3 := pow_le_pow_left₀ hApos.le hmIcc.1 3
      have hTΛ : T / M ^ 2 ≤ Λ := by dsimp only [Λ]; linarith [abs_nonneg l]
      dsimp only [η2]; rw [abs_of_pos (by positivity)]
      calc 2 * t / m ^ 3 ≤ (4 * T) / ((64 / 125) * M ^ 3) :=
            div_le_div₀ (by linarith) (by linarith) (by positivity) hm3
        _ = (125 / 16) * (T / M ^ 2) / M := by ring
        _ ≤ 8 * Λ / M := div_le_div_of_nonneg_right (by linarith) hM.le
    have hη3_bd : |η3 m| ≤ 30 * Λ / M ^ 2 := by
      have hm4 : (256 / 625) * M ^ 4 ≤ m ^ 4 := by
        calc (256 / 625) * M ^ 4 = ((4 / 5) * M) ^ 4 := by ring
          _ ≤ m ^ 4 := pow_le_pow_left₀ hApos.le hmIcc.1 4
      have hTΛ : T / M ^ 2 ≤ Λ := by dsimp only [Λ]; linarith [abs_nonneg l]
      dsimp only [η3]
      rw [show -6 * t / m ^ 4 = -(6 * t / m ^ 4) by ring, abs_neg, abs_of_pos (by positivity)]
      calc 6 * t / m ^ 4 ≤ (12 * T) / ((256 / 625) * M ^ 4) :=
            div_le_div₀ (by linarith) (by linarith) (by positivity) hm4
        _ = (1875 / 64) * (T / M ^ 2) / M ^ 2 := by ring
        _ ≤ 30 * Λ / M ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact w2_pointwise_bound hM hT rfl hr1 hφ0_bd hφ1_bd hφ2_bd
      (hη1_lo m hmIcc) hη2_bd hη3_bd
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hw2'_bd
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hint_le
  have hpref : ‖-(1 / (2 * Real.pi * Complex.I))‖ ≤ 1 := by
    rw [norm_neg, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have hlen : B - A ≤ 2 * M := by dsimp only [A, B]; linarith
  change ‖∫ m in A..B, (φ m : ℂ) * eC (η m)‖ ≤ (10 ^ 12 * (10 * (r : ℝ)) ^ 2) / (M * Λ ^ 2)
  rw [hibp1, hibp2, norm_mul, norm_mul]
  calc ‖-(1 / (2 * Real.pi * Complex.I))‖ * (‖-(1 / (2 * Real.pi * Complex.I))‖ *
          ‖∫ m in A..B, (w2' m : ℂ) * eC (η m)‖)
      ≤ 1 * (1 * ((4 * 10 ^ 11 * (10 * (r : ℝ)) ^ 2) / (M ^ 2 * Λ ^ 2) * (B - A))) := by gcongr
    _ ≤ ((4 * 10 ^ 11 * (10 * (r : ℝ)) ^ 2) / (M ^ 2 * Λ ^ 2)) * (2 * M) := by
        rw [one_mul, one_mul]; gcongr
    _ = (8 * 10 ^ 11 * (10 * (r : ℝ)) ^ 2) / (M * Λ ^ 2) := by
        field_simp [hM.ne', hΛpos.ne']; ring
    _ ≤ (10 ^ 12 * (10 * (r : ℝ)) ^ 2) / (M * Λ ^ 2) := by gcongr; norm_num

end

end IwaniecLaborde
