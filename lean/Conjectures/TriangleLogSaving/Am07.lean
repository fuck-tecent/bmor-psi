import Mathlib

open MeasureTheory
namespace Ph07
noncomputable def F (z : ℂ) (a : ℕ → ℂ) : ℂ :=
  (1-z) * (∑' j : ℕ, a j * z^j)

lemma close (z : ℂ) (hz : ‖z‖ ≤ 1/2) (a : ℕ → ℂ) (ha : a 0 = 1)
    (hb : a 1 = 1) (hc : ∀ j, ‖a j‖ = 1) : ‖F z a - 1‖ ≤ 4*‖z‖^2 := by
  have ht : ‖z‖ < 1 := by linarith
  have hg := summable_geometric_of_lt_one (norm_nonneg z) ht
  have hn : ∀ j : ℕ, ‖a j * z^j‖ = ‖z‖^j := by
    intro j
    rw [norm_mul, hc, one_mul, norm_pow]
  have hs : Summable (fun j : ℕ => a j * z^j) := by
    apply Summable.of_norm
    simp only [hn]
    exact hg
  have hs' := (summable_nat_add_iff (f := fun j : ℕ => a j * z^j) 1).mpr hs
  have hs2 := (summable_nat_add_iff (f := fun j : ℕ => a j * z^j) 2).mpr hs
  let T := ∑' j : ℕ, a (j+2) * z^(j+2)
  have hT : ‖T‖ ≤ 2 * ‖z‖^2 := by
    refine (norm_tsum_le_tsum_norm hs2.norm).trans ?_
    simp only [hn]
    simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg z) ht]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (by linarith : 0 < 1-‖z‖)).mpr (by linarith)
  have hem : F z a - 1 = (1-z)*T - z^2 := by
    unfold F
    rw [hs.tsum_eq_zero_add, hs'.tsum_eq_zero_add, ha, pow_zero, mul_one, zero_add, hb,
      pow_one, one_mul]
    change (1-z)*(1+(z+T))-1 = _
    ring
  have hz1 : ‖1-z‖ ≤ 3/2 := by
    have h := norm_sub_le (1:ℂ) z
    rw [norm_one] at h
    linarith
  rw [hem]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow]
  linarith only [mul_le_mul hz1 hT (norm_nonneg _) (by norm_num)]

noncomputable def A : ℕ → ℂ := fun j => if j = 2 then -1 else 1

lemma spec (z : ℂ) (hz : ‖z‖ < 1) : F z A = 1-2*z^2+2*z^3 := by
  let q : ℕ → ℂ := fun j => if j = 2 then 2*z^2 else 0
  have hq : Summable q := summable_of_ne_finset_zero (s := {2}) (by
    intro j hj
    have hj' : j ≠ 2 := by simpa using hj
    simp [q,hj'])
  have he : (fun j : ℕ => A j*z^j) = (fun j => z^j - q j) := by
    funext j
    by_cases h : j = 2
    · subst j; simp [q, A]; ring
    simp [q,A,h]
  unfold F
  rw [he, (summable_geometric_of_norm_lt_one hz).tsum_sub hq,
    tsum_geometric_of_norm_lt_one hz, tsum_eq_single 2 (by intro j hj; simp [q, hj])]
  simp only [q, ↓reduceIte]
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hz; exact lt_irrefl _ hz)
  rw [mul_sub, mul_inv_cancel₀ hn]
  ring
end Ph07

namespace Ph07
lemma arg_bounds (v : ℂ) (r : ℝ) (hr : 4*r^2 ≤ 4/5) (hv : ‖v-1‖ ≤ 4*r^2) :
    0 < v.re ∧ |v.arg| ≤ 40*r^2 ∧ |v.im| ≤ 2 * |v.arg| := by
  have hre := (Complex.abs_re_le_norm (v-1)).trans hv
  rw [Complex.sub_re, Complex.one_re] at hre
  have hi := (Complex.abs_im_le_norm (v-1)).trans hv
  rw [Complex.sub_im, Complex.one_im, sub_zero] at hi
  have hpos : 0 < v.re := by linarith [(abs_le.mp hre).1]
  have hub : ‖v‖ ≤ 2 := by
    have h := norm_sub_le (v-1) (-1)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at h
    linarith
  have hlb : 1/5 ≤ ‖v‖ := by
    linarith [(abs_le.mp hre).1, (le_abs_self _).trans (Complex.abs_re_le_norm v)]
  have hs := Real.mul_abs_le_abs_sin (Complex.abs_arg_le_pi_div_two_iff.mpr hpos.le)
  have hpi : (1:ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have heq : ‖v‖ * |Real.sin v.arg| = |v.im| := by
    rw [← Complex.norm_mul_sin_arg v, abs_mul, abs_of_nonneg (norm_nonneg _)]
  refine ⟨hpos, ?_, ?_⟩
  · have hu := (mul_le_mul_of_nonneg_right hpi (abs_nonneg _)).trans hs
    have hu' := mul_le_mul hlb hu (by positivity) (norm_nonneg _)
    linarith only [hu', heq, hi]
  · rw [← heq]
    exact mul_le_mul hub Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)

lemma large_im {r x : ℝ} (_hr : 0 ≤ r) (hrs : r ≤ 1/2)
    (hx : x ∈ Set.Icc (1/12:ℝ) (1/8)) (z : ℂ) (hz : ‖z‖ = r)
    (hform : z = (r:ℂ) * Complex.exp (Complex.I * (2*Real.pi*x : ℝ))) :
    r^2/2 ≤ |(F z A).im| := by
  have hsin : 3/4 ≤ Real.sin (4*Real.pi*x) := by
    calc
      _ ≤ Real.sin (Real.pi/3) := by
        rw [Real.sin_pi_div_three]
        have hs : 3/2 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        linarith
      _ ≤ _ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le])
        (by linarith [mul_le_mul_of_nonneg_left hx.1 Real.pi_pos.le])
  have hs2 : (z^2).im = r^2 * Real.sin (4*Real.pi*x) := by
    rw [hform, mul_pow, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [← Complex.exp_nat_mul]
    rw [show (↑(2:ℕ):ℂ)*(Complex.I * (2*Real.pi*x : ℝ)) =
      ((4*Real.pi*x:ℝ):ℂ)*Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  have h3 : (z^3).im ≤ r^2/2 := by
    refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ?_)
    rw [norm_pow, hz]
    linarith only [mul_le_mul_of_nonneg_left hrs (sq_nonneg r)]
  rw [spec z (by linarith)]
  apply le_trans _ (neg_le_abs _)
  rw [show 1-2*z^2+2*z^3 = 1-(z^2+z^2)+(z^3+z^3) by ring]
  simp only [Complex.sub_im,Complex.one_im,Complex.add_im,hs2]
  linarith only [h3, mul_le_mul_of_nonneg_left hsin (sq_nonneg r)]
end Ph07

open Ph07
theorem Conjectures.TriangleLogSaving.Am07 : (open MeasureTheory in
open scoped Classical in
∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
let z := fun x : ℝ => Complex.exp (Complex.I * (2*Real.pi*x : ℝ)) / (Real.sqrt p : ℂ)
let f := fun (a : ℕ → ℂ) (x : ℝ) =>
  (1-z x) * (∑' j : ℕ, a j * (z x)^j)
let U := fun a x => (Complex.arg (f a x))^2
let B := Set.Icc (0:ℝ) 1
(∀ a : ℕ → ℂ, a 0 = 1 → a 1 = 1 → (∀ j, ‖a j‖ = 1) →
  (∀ x ∈ B, f a x ≠ 0) ∧ IntegrableOn (U a) B ∧
  (p:ℝ)^2 * (∫ x in B, U a x) ≤ C) ∧
c₀ ≤ (p:ℝ)^2 * (∫ x in B, U (fun j => if j = 2 then -1 else 1) x)) := by
  refine ⟨1600, 1/384, by norm_num, by norm_num, ?_⟩
  intro p _ hp z f U B
  have hp5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  let r := 1 / Real.sqrt p
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 2 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hrs : r ≤ 1/2 := (one_div_lt_one_div_of_lt (by norm_num) hs).le
  have hr2 : r^2 = 1/(p:ℝ) := by unfold r; rw [div_pow, one_pow, Real.sq_sqrt hp0.le]
  have hr4 : 4*r^2 ≤ 4/5 := by
    rw [hr2, ← mul_div_assoc, mul_one]
    gcongr
  have hz : ∀ x, ‖z x‖ = r := by
    intro x
    unfold z r
    rw [norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hzc : Continuous z := by unfold z; fun_prop
  have hform : ∀ x, z x = (r:ℂ) * Complex.exp (Complex.I * (2*Real.pi*x : ℝ)) := by
    intro x
    unfold z r
    rw [Complex.ofReal_div, Complex.ofReal_one, one_div, div_eq_mul_inv, mul_comm]
  have hgen : ∀ a : ℕ → ℂ, a 0 = 1 → a 1 = 1 → (∀ j, ‖a j‖ = 1) →
      IntegrableOn (U a) B ∧ ∀ x : ℝ, 0 < (f a x).re ∧ |(f a x).arg| ≤ 40*r^2 ∧
        |(f a x).im| ≤ 2*|(f a x).arg| := by
    intro a ha hb hc
    have hfa : Continuous (f a) := by
      refine (continuous_const.sub hzc).mul ?_
      refine continuous_tsum (f := fun j x => a j*z x^j)
        (fun j => continuous_const.mul (hzc.pow j))
        (summable_geometric_of_lt_one hr (by linarith : r < 1)) ?_
      intro j x
      rw [norm_mul, hc, one_mul, norm_pow, hz]
    have hau : ∀ x : ℝ, 0 < (f a x).re ∧ |(f a x).arg| ≤ 40*r^2 ∧
        |(f a x).im| ≤ 2*|(f a x).arg| := by
      intro x
      refine arg_bounds _ r hr4 ?_
      exact (close (z x) ((hz x).le.trans hrs) a ha hb hc).trans_eq (by rw [hz])
    have hca : Continuous (fun x => (f a x).arg) := continuous_iff_continuousAt.mpr fun x =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hau x).1))).comp
        hfa.continuousAt
    exact ⟨(hca.pow 2).integrableOn_Icc, hau⟩
  constructor
  · intro a ha hb hc
    obtain ⟨hint,hpt⟩ := hgen a ha hb hc
    refine ⟨fun x _ h => ?_, hint, ?_⟩
    · have h1 := (hpt x).1
      rw [h, Complex.zero_re] at h1
      exact lt_irrefl _ h1
    have bound := setIntegral_mono_on hint
      (show IntegrableOn (fun _ : ℝ => (40*r^2)^2) B from continuous_const.integrableOn_Icc)
      measurableSet_Icc (fun x _ => by
        change (f a x).arg^2 ≤ (40*r^2)^2
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt x).2.1 2)
    refine (mul_le_mul_of_nonneg_left bound (sq_nonneg (p:ℝ))).trans ?_
    unfold B
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, hr2]
    field_simp
    norm_num
  · change (1:ℝ)/384 ≤ (p:ℝ)^2 * (∫ x in B, U A x)
    obtain ⟨hint,hpt⟩ := hgen A (by simp [A]) (by simp [A]) (by
      intro j; unfold A; split <;> simp)
    let I := Set.Icc (1/12:ℝ) (1/8)
    have hIB : I ⊆ B := Set.Icc_subset_Icc (by norm_num) (by norm_num)
    have hlow : ∀ x ∈ I, (r^2 / 4)^2 ≤ U A x := by
      intro x hx
      have h1 := large_im hr hrs hx (z x) (hz x) (hform x)
      change r^2/2 ≤ |(f A x).im| at h1
      change (r^2/4)^2 ≤ (f A x).arg^2
      rw [← sq_abs (f A x).arg]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [h1, (hpt x).2.2]) 2
    have hl := setIntegral_mono_on (continuous_const.integrableOn_Icc)
      (hint.mono_set hIB) measurableSet_Icc hlow
    have hs' := setIntegral_mono_set hint
      (Filter.Eventually.of_forall (fun x => show 0 ≤ U A x from sq_nonneg _))
      (Filter.Eventually.of_forall (fun _ h => hIB h))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl.trans hs') (sq_nonneg (p:ℝ)))
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, hr2]
    field_simp
    norm_num
