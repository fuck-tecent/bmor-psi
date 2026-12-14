import Mathlib
import Conjectures.SieveParity.KloostermanGeneralWeilBound

/- The Fourier completion and divisor estimates below adapt SwitchThroughSquareRoot/{Common,IncompleteKloosterman} and Kloosterman1926QuaternaryDiagonalQuadraticForms/FareyDissection from the official repository. -/
open Finset BigOperators
namespace InverseCompletion
noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma eC_zero : eC 0 = 1 := by
  unfold eC
  simp

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_neg (x : ℝ) : eC (-x) = (eC x)⁻¹ := by
  unfold eC
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * eC (-y) := by
  rw [sub_eq_add_neg, eC_add]

lemma star_eC (x : ℝ) : starRingEnd ℂ (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  have h : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eC_nat (n : ℕ) : eC (n : ℝ) = 1 := by
  simpa using eC_int (n : ℤ)

lemma eC_eq_of_int_sub {x y : ℝ} {k : ℤ} (h : x - y = k) : eC x = eC y := by
  have hx : x = y + k := by linarith
  rw [hx, eC_add, eC_int, mul_one]

lemma sum_inv_Icc_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
        rw [Real.log_div hm1pos.ne' hmpos.ne'] at h1
        have hrew : 1 - (((m : ℝ) + 1) / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by
          field_simp
          ring
        rw [hrew] at h1
        simpa [Nat.cast_add, Nat.cast_one] using h1
      linarith

private lemma eC_mul_nat (α : ℝ) (n : ℕ) : eC (α * (n : ℝ)) = (eC α) ^ n := by
  induction n with
  | zero => simp [eC_zero]
  | succ m ih =>
    rw [pow_succ, ← ih, ← eC_add]
    congr 1
    push_cast
    ring

private lemma eC_eq_one_iff_exists_int (x : ℝ) : eC x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro h
    unfold eC at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have him := congrArg Complex.im hk
    have hre_lhs : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I).im = 2 * Real.pi * x := by
      simp [Complex.mul_im]
    have hre_rhs : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
      have h1 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      have h2 : (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2]
      simp [Complex.mul_im]
    rw [hre_lhs, hre_rhs] at him
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    refine ⟨k, mul_left_cancel₀ hpi ?_⟩
    linarith
  · rintro ⟨k, rfl⟩
    exact eC_int k

private lemma sum_eC_div_eq_zero {e : ℕ} (he : 1 ≤ e) {A : ℤ} (hndvd : ¬ ((e : ℤ) ∣ A)) :
    ∑ m ∈ Finset.range e, eC (((A : ℝ) * (m : ℝ)) / (e : ℝ)) = 0 := by
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hne1 : eC ((A : ℝ) / (e : ℝ)) ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := (eC_eq_one_iff_exists_int _).mp h1
    have hAeq : (A : ℝ) = (e : ℝ) * (k : ℝ) := by
      have := (div_eq_iff hepos.ne').mp hk
      linarith
    have hAZ : A = (e : ℤ) * k := by exact_mod_cast hAeq
    exact hndvd ⟨k, hAZ⟩
  have hpow : ∑ m ∈ Finset.range e, eC (((A : ℝ) * (m : ℝ)) / (e : ℝ)) =
      ∑ m ∈ Finset.range e, (eC ((A : ℝ) / (e : ℝ))) ^ m := by
    apply Finset.sum_congr rfl
    intro m _
    rw [← eC_mul_nat]
    congr 1
    ring
  rw [hpow]
  have hmul := geom_sum_mul (eC ((A : ℝ) / (e : ℝ))) e
  have hpe : (eC ((A : ℝ) / (e : ℝ))) ^ e = 1 := by
    rw [← eC_mul_nat, div_mul_cancel₀ _ hepos.ne']
    exact eC_int A
  rw [hpe, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)
/- Distance from a real number to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distInt x ≤ |x - (n : ℝ)| := by
  unfold distInt
  have h := abs_sub_round x
  by_contra hlt
  have hlt' : |x - (n : ℝ)| < |x - (round x : ℝ)| := lt_of_not_ge hlt
  have hne : n ≠ round x := by
    intro heq; rw [heq] at hlt'; exact lt_irrefl _ hlt'
  have hdiff1 : (1 : ℝ) ≤ |(round x : ℝ) - (n : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |round x - n| := Int.one_le_abs (sub_ne_zero.mpr hne.symm)
    have h2 : (1 : ℝ) ≤ ((|round x - n| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs, Int.cast_sub] using h2
  have htri : |(round x : ℝ) - (n : ℝ)| ≤ |x - (round x : ℝ)| + |x - (n : ℝ)| := by
    have : (round x : ℝ) - (n : ℝ) = (x - (n : ℝ)) - (x - (round x : ℝ)) := by ring
    rw [this]
    have := abs_sub (x - (n : ℝ)) (x - (round x : ℝ))
    linarith
  linarith

private lemma norm_one_sub_eC (u : ℝ) : ‖(1 : ℂ) - eC u‖ = 2 * |Real.sin (Real.pi * u)| := by
  unfold eC
  have h1 : (1 : ℂ) - Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-(Real.pi * u) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : (((Real.pi * u : ℝ) : ℂ) * Complex.I + ((-(Real.pi * u) : ℝ) : ℂ) * Complex.I) = 0 := by
      push_cast; ring
    have hb : (((Real.pi * u : ℝ) : ℂ) * Complex.I + ((Real.pi * u : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [ha, hb, Complex.exp_zero]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsin : Complex.exp (((-(Real.pi * u) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) =
      (-2 : ℂ) * Complex.I * (Real.sin (Real.pi * u) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hsin, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/- Lower bound 4 * distInt(x) <= norm(1 - e(x)). -/
lemma four_distInt_le_norm_one_sub_eC (x : ℝ) :
    4 * distInt x ≤ ‖(1 : ℂ) - eC x‖ := by
  let u : ℝ := x - (round x : ℝ)
  have hu : |u| ≤ 1 / 2 := abs_sub_round x
  have heq : eC x = eC u := eC_eq_of_int_sub (k := round x) (by dsimp [u]; ring)
  rw [heq, norm_one_sub_eC u]
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_sin : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [abs_of_nonneg hu0]))
    · rw [abs_of_nonpos hu0]
      have hneg : Real.pi * (-u) = -(Real.pi * u) := by ring
      rw [hneg, Real.sin_neg]
      have hge0 : 0 ≤ Real.pi * (-u) := by nlinarith
      have hlepi : Real.pi * (-u) ≤ Real.pi := by nlinarith [abs_of_nonpos hu0]
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hge0 hlepi
      rw [hneg, Real.sin_neg] at hsn
      have hle0 : Real.sin (Real.pi * u) ≤ 0 := by linarith
      exact abs_of_nonpos hle0
  rw [habs_sin]
  have hsin_lb : 2 * |u| ≤ Real.sin (Real.pi * |u|) := by
    have h1 := Real.mul_le_sin (x := Real.pi * |u|) (by positivity) (by nlinarith)
    have h2 : (2 / Real.pi) * (Real.pi * |u|) = 2 * |u| := by field_simp [hpi.ne']
    linarith
  have hdist : distInt x = |u| := rfl
  rw [hdist]
  linarith

/- Geometric sum bound for e(alpha * t) over t in range L. -/
lemma norm_geom_sum_eC_le_min (L : ℕ) (α : ℝ) :
    ‖∑ t ∈ Finset.range L, eC (α * (t : ℝ))‖ ≤ (L : ℝ) ∧
    (0 < distInt α → ‖∑ t ∈ Finset.range L, eC (α * (t : ℝ))‖ ≤ 1 / (2 * distInt α)) := by
  constructor
  · calc ‖∑ t ∈ Finset.range L, eC (α * (t : ℝ))‖
        ≤ ∑ t ∈ Finset.range L, ‖eC (α * (t : ℝ))‖ := norm_sum_le _ _
      _ = ∑ _t ∈ Finset.range L, (1 : ℝ) := by
          apply Finset.sum_congr rfl; intro t _; exact norm_eC _
      _ = (L : ℝ) := by simp
  · intro hpos
    have h1 : ∑ t ∈ Finset.range L, eC (α * (t : ℝ)) = ∑ t ∈ Finset.range L, (eC α) ^ t := by
      apply Finset.sum_congr rfl
      intro t _
      exact eC_mul_nat α t
    rw [h1]
    have hne : eC α ≠ 1 := by
      intro heq
      have h0 := four_distInt_le_norm_one_sub_eC α
      rw [heq, sub_self, norm_zero] at h0
      linarith
    have hgeom : (∑ t ∈ Finset.range L, (eC α) ^ t) * (1 - eC α) = 1 - (eC α) ^ L := by
      have h := geom_sum_mul_neg (eC α) L
      simpa using h
    have hden_pos : 0 < ‖(1 : ℂ) - eC α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hnum_le : ‖(1 : ℂ) - (eC α) ^ L‖ ≤ 2 := by
      calc ‖(1 : ℂ) - (eC α) ^ L‖
          ≤ ‖(1 : ℂ)‖ + ‖(eC α) ^ L‖ := norm_sub_le _ _
        _ = 1 + ‖eC α‖ ^ L := by rw [norm_one, norm_pow]
        _ = 2 := by rw [norm_eC, one_pow]; norm_num
    have hmul_norm : ‖∑ t ∈ Finset.range L, (eC α) ^ t‖ * ‖(1 : ℂ) - eC α‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      exact hnum_le
    have hdiv : ‖∑ t ∈ Finset.range L, (eC α) ^ t‖ ≤ 2 / ‖(1 : ℂ) - eC α‖ :=
      (le_div_iff₀ hden_pos).mpr hmul_norm
    calc ‖∑ t ∈ Finset.range L, (eC α) ^ t‖
        ≤ 2 / ‖(1 : ℂ) - eC α‖ := hdiv
      _ ≤ 2 / (4 * distInt α) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
            (four_distInt_le_norm_one_sub_eC α)
      _ = 1 / (2 * distInt α) := by ring

/- Average of geometric sum norms over r in range q is at most L/q + 2*(log q + 2). -/
set_option maxHeartbeats 3500000 in
lemma sum_geom_eC_mod_q_le (q L : ℕ) (hq : 1 ≤ q) (α : ℝ) :
    (1 / (q : ℝ)) * ∑ r ∈ Finset.range q,
        ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖ ≤
      (L : ℝ) / (q : ℝ) + 2 * (Real.log (q : ℝ) + 2) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let m : ℤ := round (α * (q : ℝ))
  let δ : ℝ := α * (q : ℝ) - (m : ℝ)
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round (α * (q : ℝ))
  let r₀ : ℕ := (m % (q : ℤ)).toNat
  have hr₀_lt : r₀ < q := by
    have hmod_nonneg : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (by exact_mod_cast (by omega : q ≠ 0))
    have hmod_lt : m % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hq)
    omega
  have hr₀_mem : r₀ ∈ Finset.range q := Finset.mem_range.mpr hr₀_lt
  have hrmod : ((r₀ : ℤ) : ZMod q) = (m : ZMod q) := by
    have hmod_nonneg : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (by exact_mod_cast (by omega : q ≠ 0))
    have hcoe : (r₀ : ℤ) = m % (q : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    rw [hcoe]
    exact ZMod.intCast_mod m q
  -- For r != r0, let d(r) = min((r - r0) mod q, (r0 - r) mod q) in [1, q/2].
  let distMod (r : ℕ) : ℕ := min ((r + q - r₀) % q) ((r₀ + q - r) % q)
  have hdist_pos : ∀ r ∈ (Finset.range q).erase r₀, 1 ≤ distMod r := by
    intro r hr
    have hr_ne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
    dsimp only [distMod]
    have h1 : (r + q - r₀) % q ≠ 0 := by
      intro hz
      have hdvd : q ∣ r + q - r₀ := Nat.dvd_of_mod_eq_zero hz
      obtain ⟨c, hc⟩ := hdvd
      have : r + q - r₀ < 2 * q := by omega
      have hc2 : c < 2 := by nlinarith
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have h2 : (r₀ + q - r) % q ≠ 0 := by
      intro hz
      have hdvd : q ∣ r₀ + q - r := Nat.dvd_of_mod_eq_zero hz
      obtain ⟨c, hc⟩ := hdvd
      have : r₀ + q - r < 2 * q := by omega
      have hc2 : c < 2 := by nlinarith
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl <;> omega
    omega
  have hdist_le : ∀ r ∈ (Finset.range q).erase r₀, distMod r ≤ q := by
    intro r _
    dsimp only [distMod]
    exact (min_le_left _ _).trans (Nat.mod_lt _ (by omega)).le
  have hdistInt_lb : ∀ r ∈ (Finset.range q).erase r₀,
      ((distMod r : ℝ) - 1 / 2) / (q : ℝ) ≤ distInt (α - (r : ℝ) / (q : ℝ)) := by
    intro r hr
    have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
    unfold distInt
    let k : ℤ := round (α - (r : ℝ) / (q : ℝ))
    have hdiff_eq : (α - (r : ℝ) / (q : ℝ)) - (k : ℝ) =
        (((m - (r : ℤ) - k * (q : ℤ) : ℤ) : ℝ) + δ) / (q : ℝ) := by
      dsimp only [δ]
      push_cast
      field_simp [hqpos.ne']
      ring
    rw [hdiff_eq, abs_div, abs_of_pos hqpos]
    apply div_le_div_of_nonneg_right _ hqpos.le
    set N : ℤ := m - (r : ℤ) - k * (q : ℤ)
    have hN_ge : (distMod r : ℝ) ≤ |(N : ℝ)| := by
      have hNmod : (N : ZMod q) = (r₀ : ZMod q) - (r : ZMod q) := by
        dsimp only [N]
        push_cast
        have hrmod' : (r₀ : ZMod q) = (m : ZMod q) := by simpa using hrmod
        rw [← hrmod', ZMod.natCast_self, mul_zero, sub_zero]
      have hNat : distMod r ≤ N.natAbs := by
        by_cases hNneg : 0 ≤ N
        · have hmod1 : N % (q : ℤ) = (((r₀ + q - r) % q : ℕ) : ℤ) := by
            have heq : (N : ZMod q) = (((r₀ + q - r : ℕ) : ℤ) : ZMod q) := by
              rw [hNmod]
              have hcoe : ((r₀ + q - r : ℕ) : ℤ) = (r₀ : ℤ) + (q : ℤ) - (r : ℤ) := by omega
              rw [hcoe]
              push_cast
              rw [ZMod.natCast_self, add_zero]
            have h1 : N % (q : ℤ) = (((r₀ + q - r : ℕ) : ℤ) % (q : ℤ)) :=
              (ZMod.intCast_eq_intCast_iff N ((r₀ + q - r : ℕ) : ℤ) q).mp heq
            rw [h1]
            exact_mod_cast Int.natCast_emod (r₀ + q - r) q
          have hle1 : (((r₀ + q - r) % q : ℕ) : ℤ) ≤ N := by
            rw [← hmod1]
            have h1 := Int.mul_ediv_add_emod N (q : ℤ)
            have h2 : 0 ≤ N / (q : ℤ) := Int.ediv_nonneg hNneg (by omega)
            have h3 : (0 : ℤ) ≤ (q : ℤ) * (N / (q : ℤ)) := mul_nonneg (by omega) h2
            linarith
          have hle2 : (r₀ + q - r) % q ≤ N.natAbs := by omega
          exact (min_le_right _ _).trans hle2
        · have hneg_pos : 0 ≤ -N := by omega
          have hmod2 : (-N) % (q : ℤ) = (((r + q - r₀) % q : ℕ) : ℤ) := by
            have heq : ((-N : ℤ) : ZMod q) = (((r + q - r₀ : ℕ) : ℤ) : ZMod q) := by
              rw [Int.cast_neg, hNmod, Int.cast_natCast, Nat.cast_sub (by omega : r₀ ≤ r + q),
                Nat.cast_add, ZMod.natCast_self, add_zero]
              ring
            have h1 : (-N) % (q : ℤ) = (((r + q - r₀ : ℕ) : ℤ) % (q : ℤ)) :=
              (ZMod.intCast_eq_intCast_iff (-N) ((r + q - r₀ : ℕ) : ℤ) q).mp heq
            rw [h1]
            exact_mod_cast Int.natCast_emod (r + q - r₀) q
          have hle1 : (((r + q - r₀) % q : ℕ) : ℤ) ≤ -N := by
            rw [← hmod2]
            have h1 := Int.mul_ediv_add_emod (-N) (q : ℤ)
            have h2 : 0 ≤ (-N) / (q : ℤ) := Int.ediv_nonneg hneg_pos (by omega)
            have h3 : (0 : ℤ) ≤ (q : ℤ) * ((-N) / (q : ℤ)) := mul_nonneg (by omega) h2
            linarith
          have hle2 : (r + q - r₀) % q ≤ N.natAbs := by omega
          exact (min_le_left _ _).trans hle2
      have hcast : (distMod r : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hNat
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact hcast
    have htri := abs_sub_abs_le_abs_add (N : ℝ) δ
    have h2 : |(N : ℝ)| - |δ| ≤ |(N : ℝ) + δ| := by
      have := abs_sub_abs_le_abs_sub (N : ℝ) (-δ)
      simpa [abs_neg, sub_neg_eq_add] using this
    linarith
  have hper_r : ∀ r ∈ (Finset.range q).erase r₀,
      ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖ ≤
        (q : ℝ) / (distMod r : ℝ) := by
    intro r hr
    have hd1 : (1 : ℝ) ≤ (distMod r : ℝ) := by exact_mod_cast hdist_pos r hr
    have hlb1 : (distMod r : ℝ) / (2 * (q : ℝ)) ≤ distInt (α - (r : ℝ) / (q : ℝ)) := by
      have h1 := hdistInt_lb r hr
      have h2 : (distMod r : ℝ) / 2 ≤ (distMod r : ℝ) - 1 / 2 := by linarith
      calc (distMod r : ℝ) / (2 * (q : ℝ))
          = ((distMod r : ℝ) / 2) / (q : ℝ) := by ring
        _ ≤ ((distMod r : ℝ) - 1 / 2) / (q : ℝ) := div_le_div_of_nonneg_right h2 hqpos.le
        _ ≤ distInt (α - (r : ℝ) / (q : ℝ)) := h1
    have hpos : 0 < distInt (α - (r : ℝ) / (q : ℝ)) := lt_of_lt_of_le (by positivity) hlb1
    have hg := (norm_geom_sum_eC_le_min L (α - (r : ℝ) / (q : ℝ))).2 hpos
    calc ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖
        ≤ 1 / (2 * distInt (α - (r : ℝ) / (q : ℝ))) := hg
      _ ≤ 1 / (2 * ((distMod r : ℝ) / (2 * (q : ℝ)))) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = (q : ℝ) / (distMod r : ℝ) := by field_simp [hqpos.ne', (by linarith : (distMod r : ℝ) ≠ 0)]
  -- Fiber count: for each j in [1, q], at most 2 values of r have distMod r = j.
  have hfiber : ∀ j ∈ Finset.Icc 1 q,
      (((Finset.range q).erase r₀).filter (fun r => distMod r = j)).card ≤ 2 := by
    intro j _
    let s := ((Finset.range q).erase r₀).filter (fun r => distMod r = j)
    have hsub : s ⊆ ({(r₀ + j) % q, (r₀ + q - j % q) % q} : Finset ℕ) := by
      intro r hr
      have hrm := (Finset.mem_filter.mp hr).1
      have hdj : distMod r = j := (Finset.mem_filter.mp hr).2
      have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_erase.mp hrm).2
      have hcases : (r + q - r₀) % q = j ∨ (r₀ + q - r) % q = j := by
        dsimp only [distMod] at hdj
        rcases min_cases ((r + q - r₀) % q) ((r₀ + q - r) % q) with ⟨h, _⟩ | ⟨h, _⟩
        · left; omega
        · right; omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with h1 | h2
      · left
        have hz : ((r : ZMod q)) = (((r₀ + j : ℕ) : ZMod q)) := by
          have ha : (((r + q - r₀ : ℕ) : ZMod q)) = (j : ZMod q) := by
            rw [← ZMod.natCast_mod, h1]
          have hcoe : ((r + q - r₀ : ℕ) : ZMod q) = (r : ZMod q) - (r₀ : ZMod q) := by
            have hge : r₀ ≤ r + q := by omega
            rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self, add_zero]
          rw [hcoe] at ha
          push_cast
          linear_combination ha
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_natCast] at hval
        exact hval
      · right
        have hz : ((r : ZMod q)) = (((r₀ + q - j % q : ℕ) : ZMod q)) := by
          have ha : (((r₀ + q - r : ℕ) : ZMod q)) = (j : ZMod q) := by
            rw [← ZMod.natCast_mod, h2]
          have hcoe1 : ((r₀ + q - r : ℕ) : ZMod q) = (r₀ : ZMod q) - (r : ZMod q) := by
            have hge : r ≤ r₀ + q := by omega
            rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self, add_zero]
          have hcoe2 : ((r₀ + q - j % q : ℕ) : ZMod q) = (r₀ : ZMod q) - (j : ZMod q) := by
            have hge : j % q ≤ r₀ + q := by
              have := Nat.mod_lt j (by omega : 0 < q)
              omega
            rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
          rw [hcoe1] at ha
          rw [hcoe2]
          linear_combination -ha
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_natCast] at hval
        exact hval
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum_erased : ∑ r ∈ (Finset.range q).erase r₀,
      ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖ ≤
      2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    calc ∑ r ∈ (Finset.range q).erase r₀,
            ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖
        ≤ ∑ r ∈ (Finset.range q).erase r₀, (q : ℝ) / (distMod r : ℝ) :=
          Finset.sum_le_sum hper_r
      _ = ∑ j ∈ Finset.Icc 1 q,
            ∑ r ∈ ((Finset.range q).erase r₀).filter (fun r => distMod r = j),
              (q : ℝ) / (distMod r : ℝ) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := distMod) (t := Finset.Icc 1 q)]
          intro r hr
          exact Finset.mem_Icc.mpr ⟨hdist_pos r hr, hdist_le r hr⟩
      _ = ∑ j ∈ Finset.Icc 1 q,
            ((((Finset.range q).erase r₀).filter (fun r => distMod r = j)).card : ℝ) *
              ((q : ℝ) / (j : ℝ)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hcongr : ∑ r ∈ ((Finset.range q).erase r₀).filter (fun r => distMod r = j),
              (q : ℝ) / (distMod r : ℝ) =
              ∑ _r ∈ ((Finset.range q).erase r₀).filter (fun r => distMod r = j),
                (q : ℝ) / (j : ℝ) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [(Finset.mem_filter.mp hr).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc 1 q, 2 * ((q : ℝ) / (j : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          have h1 : ((((Finset.range q).erase r₀).filter (fun r => distMod r = j)).card : ℝ) ≤ 2 := by
            exact_mod_cast hfiber j hj
          have h2 : (0 : ℝ) ≤ (q : ℝ) / (j : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right h1 h2
      _ = 2 * (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
          exact mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one q hq) (by positivity)
  rw [← Finset.add_sum_erase _ _ hr₀_mem]
  have hr₀_bd := (norm_geom_sum_eC_le_min L (α - (r₀ : ℝ) / (q : ℝ))).1
  calc (1 / (q : ℝ)) * (‖∑ t ∈ Finset.range L, eC ((α - (r₀ : ℝ) / (q : ℝ)) * (t : ℝ))‖ +
          ∑ r ∈ (Finset.range q).erase r₀,
            ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖)
      ≤ (1 / (q : ℝ)) * ((L : ℝ) + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left (add_le_add hr₀_bd hsum_erased) (by positivity)
    _ = (L : ℝ) / (q : ℝ) + 2 * (Real.log (q : ℝ) + 1) := by
        field_simp [hqpos.ne']
    _ ≤ (L : ℝ) / (q : ℝ) + 2 * (Real.log (q : ℝ) + 2) := by linarith

set_option maxHeartbeats 3500000 in
lemma norm_ramanujan_coprime (q : ℕ) [NeZero q] (A : ℤ) (ha : A.natAbs.Coprime q) :
    ‖∑ x : (ZMod q)ˣ, eC (((A : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ))‖ ≤
      1 := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : q ≠ 0 := NeZero.ne q
  -- Rewrite sum over (ZMod q)* using Mobius inversion on Finset.range q.
  have hsum_eq : ∑ x : (ZMod q)ˣ, eC (((A : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ)) =
      ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
        eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) := by
    refine Finset.sum_bij (fun x _ => (x : ZMod q).val) ?_ ?_ ?_ ?_
    · intro x _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hunit : IsUnit ((x : ZMod q).val : ZMod q) := by
        rw [ZMod.natCast_zmod_val]
        exact x.isUnit
      exact (ZMod.isUnit_iff_coprime _ q).mp hunit
    · intro x₁ _ x₂ _ heq
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (x₁ : ZMod q), ← ZMod.natCast_zmod_val (x₂ : ZMod q), heq]
    · intro y hy
      have hy_lt : y < q := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hy_cop : Nat.Coprime y q := (Finset.mem_filter.mp hy).2
      have hunit : IsUnit (y : ZMod q) := (ZMod.isUnit_iff_coprime y q).mpr hy_cop
      refine ⟨hunit.unit, Finset.mem_univ _, ?_⟩
      simpa using ZMod.val_natCast_of_lt hy_lt
    · intro _ _; rfl
  rw [hsum_eq]
  have hmob : ∀ y ∈ Finset.range q,
      (if Nat.Coprime y q then (1 : ℂ) else 0) =
        ∑ d ∈ q.divisors, if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
    intro y _
    have hgne : Nat.gcd y q ≠ 0 := fun h => hq0 (Nat.gcd_eq_zero_iff.mp h).2
    have h1 : (∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℤ)) =
        if Nat.gcd y q = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd y q))
        ArithmeticFunction.moebius_mul_coe_zeta
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      have hsum_div : ∑ x ∈ (Nat.gcd y q).divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
          ∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℤ) := by
        have hstep : ∑ x ∈ (Nat.gcd y q).divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
            ∑ x ∈ (Nat.gcd y q).divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx2 : x.2 ≠ 0 := by
            have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
            intro hz; rw [hz, mul_zero] at hm; exact hgne hm.symm
          simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
        rw [hstep, Nat.sum_divisorsAntidiagonal (fun a _ => ArithmeticFunction.moebius a)]
      rwa [hsum_div] at h
    have h2 : ∑ d ∈ q.divisors, (if d ∣ y then (ArithmeticFunction.moebius d : ℤ) else 0) =
        ∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℤ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdq, _⟩, hdy⟩
        exact ⟨⟨hdy, hdq⟩, hgne⟩
      · rintro ⟨⟨hdy, hdq⟩, _⟩
        exact ⟨⟨hdq, hq0⟩, hdy⟩
    have h3 : ((if Nat.gcd y q = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) =
        ∑ d ∈ q.divisors, if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
      rw [← h1, ← h2]
      push_cast
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    rw [← h3]
    by_cases hc : Nat.Coprime y q
    · simp [hc]
    · simp [hc]
  have hstep1 : ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
        eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) =
      ∑ d ∈ q.divisors, ∑ y ∈ Finset.range q,
        (if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
          eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) := by
    rw [Finset.sum_filter]
    have hrew : ∑ y ∈ Finset.range q,
          (if Nat.Coprime y q then eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) else 0) =
        ∑ y ∈ Finset.range q,
          (∑ d ∈ q.divisors, if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← hmob y hy]
      split_ifs <;> simp
    rw [hrew]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hstep2 : ∀ d ∈ q.divisors,
      ∑ y ∈ Finset.range q,
        (if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
          eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) =
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.range (q / d), eC (((A : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ)) := by
    intro d hd
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hqdiv_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    have hfilt : ∑ y ∈ Finset.range q,
          (if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) =
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ y ∈ (Finset.range q).filter (fun y => d ∣ y),
            eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _; split_ifs <;> simp
    rw [hfilt]
    apply congrArg (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ·)
    refine Finset.sum_bij (fun y _ => y / d) ?_ ?_ ?_ ?_
    · intro y hy
      have hy_lt : y < q := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hdpos).mpr (by
        rwa [mul_comm, Nat.mul_div_cancel' hdvd]))
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 : d ∣ y₁ := (Finset.mem_filter.mp hy₁).2
      have h2 : d ∣ y₂ := (Finset.mem_filter.mp hy₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro m hm
      have hm_lt : m < q / d := Finset.mem_range.mp hm
      refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d m⟩,
        Nat.mul_div_cancel_left m hdpos⟩
      have h1 : d * m < d * (q / d) := Nat.mul_lt_mul_of_pos_left hm_lt hdpos
      rwa [Nat.mul_div_cancel' hdvd] at h1
    · intro y hy
      have hdy : d ∣ y := (Finset.mem_filter.mp hy).2
      have hqeq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hyeq : (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdy).symm
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hqdR : ((q / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hqdiv_pos.ne'
      congr 1
      rw [hqeq, hyeq]
      field_simp [hdR, hqdR]
  have hexp : ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
        eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.range (q / d), eC (((A : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ)) :=
    hstep1.trans (Finset.sum_congr rfl hstep2)
  rw [hexp]
  rw [Finset.sum_eq_single q]
  · simp [Nat.div_self (Nat.pos_of_ne_zero hq0), eC_zero, Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  · intro d hd hdq
    have dvd := (Nat.mem_divisors.mp hd).1
    have eqm := Nat.div_mul_cancel dvd
    have ep : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) dvd)
      (Nat.pos_of_dvd_of_pos dvd (by omega))
    have nd : ¬ (((q/d : ℕ) : ℤ) ∣ A) := by
      intro hh
      have dv := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hh) (Nat.div_dvd_of_dvd dvd)
      rw [ha.gcd_eq_one, Nat.dvd_one] at dv
      simp [dv] at eqm
      exact hdq eqm
    rw [sum_eC_div_eq_zero ep nd, mul_zero]
  · intro hn; exact (hn (Nat.mem_divisors.mpr ⟨dvd_rfl,hq0⟩)).elim

set_option maxHeartbeats 3500000 in
lemma norm_ramanujan_sum_le (q : ℕ) [NeZero q] (A : ℤ) :
    ‖∑ x : (ZMod q)ˣ, eC (((A : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ))‖ ≤
      ((Nat.divisors q).card : ℝ) * (Nat.gcd A.natAbs q : ℝ) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : q ≠ 0 := NeZero.ne q
  -- Rewrite sum over (ZMod q)* using Mobius inversion on Finset.range q.
  have hsum_eq : ∑ x : (ZMod q)ˣ, eC (((A : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ)) =
      ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
        eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) := by
    refine Finset.sum_bij (fun x _ => (x : ZMod q).val) ?_ ?_ ?_ ?_
    · intro x _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hunit : IsUnit ((x : ZMod q).val : ZMod q) := by
        rw [ZMod.natCast_zmod_val]
        exact x.isUnit
      exact (ZMod.isUnit_iff_coprime _ q).mp hunit
    · intro x₁ _ x₂ _ heq
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (x₁ : ZMod q), ← ZMod.natCast_zmod_val (x₂ : ZMod q), heq]
    · intro y hy
      have hy_lt : y < q := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hy_cop : Nat.Coprime y q := (Finset.mem_filter.mp hy).2
      have hunit : IsUnit (y : ZMod q) := (ZMod.isUnit_iff_coprime y q).mpr hy_cop
      refine ⟨hunit.unit, Finset.mem_univ _, ?_⟩
      simpa using ZMod.val_natCast_of_lt hy_lt
    · intro _ _; rfl
  rw [hsum_eq]
  have hmob : ∀ y ∈ Finset.range q,
      (if Nat.Coprime y q then (1 : ℂ) else 0) =
        ∑ d ∈ q.divisors, if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
    intro y _
    have hgne : Nat.gcd y q ≠ 0 := fun h => hq0 (Nat.gcd_eq_zero_iff.mp h).2
    have h1 : (∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℤ)) =
        if Nat.gcd y q = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd y q))
        ArithmeticFunction.moebius_mul_coe_zeta
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      have hsum_div : ∑ x ∈ (Nat.gcd y q).divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
          ∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℤ) := by
        have hstep : ∑ x ∈ (Nat.gcd y q).divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
            ∑ x ∈ (Nat.gcd y q).divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx2 : x.2 ≠ 0 := by
            have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
            intro hz; rw [hz, mul_zero] at hm; exact hgne hm.symm
          simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
        rw [hstep, Nat.sum_divisorsAntidiagonal (fun a _ => ArithmeticFunction.moebius a)]
      rwa [hsum_div] at h
    have h2 : ∑ d ∈ q.divisors, (if d ∣ y then (ArithmeticFunction.moebius d : ℤ) else 0) =
        ∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℤ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdq, _⟩, hdy⟩
        exact ⟨⟨hdy, hdq⟩, hgne⟩
      · rintro ⟨⟨hdy, hdq⟩, _⟩
        exact ⟨⟨hdq, hq0⟩, hdy⟩
    have h3 : ((if Nat.gcd y q = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) =
        ∑ d ∈ q.divisors, if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
      rw [← h1, ← h2]
      push_cast
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    rw [← h3]
    by_cases hc : Nat.Coprime y q
    · simp [hc]
    · simp [hc]
  have hstep1 : ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
        eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) =
      ∑ d ∈ q.divisors, ∑ y ∈ Finset.range q,
        (if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
          eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) := by
    rw [Finset.sum_filter]
    have hrew : ∑ y ∈ Finset.range q,
          (if Nat.Coprime y q then eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) else 0) =
        ∑ y ∈ Finset.range q,
          (∑ d ∈ q.divisors, if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← hmob y hy]
      split_ifs <;> simp
    rw [hrew]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hstep2 : ∀ d ∈ q.divisors,
      ∑ y ∈ Finset.range q,
        (if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
          eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) =
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.range (q / d), eC (((A : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ)) := by
    intro d hd
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hqdiv_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    have hfilt : ∑ y ∈ Finset.range q,
          (if d ∣ y then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) =
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ y ∈ (Finset.range q).filter (fun y => d ∣ y),
            eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _; split_ifs <;> simp
    rw [hfilt]
    apply congrArg (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ·)
    refine Finset.sum_bij (fun y _ => y / d) ?_ ?_ ?_ ?_
    · intro y hy
      have hy_lt : y < q := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hdpos).mpr (by
        rwa [mul_comm, Nat.mul_div_cancel' hdvd]))
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 : d ∣ y₁ := (Finset.mem_filter.mp hy₁).2
      have h2 : d ∣ y₂ := (Finset.mem_filter.mp hy₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro m hm
      have hm_lt : m < q / d := Finset.mem_range.mp hm
      refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d m⟩,
        Nat.mul_div_cancel_left m hdpos⟩
      have h1 : d * m < d * (q / d) := Nat.mul_lt_mul_of_pos_left hm_lt hdpos
      rwa [Nat.mul_div_cancel' hdvd] at h1
    · intro y hy
      have hdy : d ∣ y := (Finset.mem_filter.mp hy).2
      have hqeq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hyeq : (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdy).symm
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hqdR : ((q / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hqdiv_pos.ne'
      congr 1
      rw [hqeq, hyeq]
      field_simp [hdR, hqdR]
  have hexp : ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
        eC (((A : ℝ) * (y : ℝ)) / (q : ℝ)) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.range (q / d), eC (((A : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ)) :=
    hstep1.trans (Finset.sum_congr rfl hstep2)
  rw [hexp]
  have hinner : ∀ d ∈ q.divisors,
      ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ m ∈ Finset.range (q / d), eC (((A : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖ ≤
        (Nat.gcd A.natAbs q : ℝ) := by
    intro d hd
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    set e : ℕ := q / d
    have hepos : 0 < e := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    have hedvd : e ∣ q := Nat.div_dvd_of_dvd hdvd
    rw [norm_mul]
    have hmu : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [Complex.norm_intCast]
      exact_mod_cast h
    by_cases heA : (e : ℤ) ∣ A
    · have hedvd_abs : e ∣ A.natAbs := Int.ofNat_dvd_left.mp heA
      have hg : e ≤ Nat.gcd A.natAbs q :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd hedvd_abs hedvd)
      have htriv : ‖∑ m ∈ Finset.range e, eC (((A : ℝ) * (m : ℝ)) / (e : ℝ))‖ ≤ (e : ℝ) := by
        simpa [div_mul_eq_mul_div] using (norm_geom_sum_eC_le_min e ((A : ℝ) / (e : ℝ))).1
      calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ *
              ‖∑ m ∈ Finset.range e, eC (((A : ℝ) * (m : ℝ)) / (e : ℝ))‖
          ≤ 1 * (e : ℝ) := mul_le_mul hmu htriv (norm_nonneg _) (by norm_num)
        _ ≤ (Nat.gcd A.natAbs q : ℝ) := by
            rw [one_mul]; exact_mod_cast hg
    · rw [sum_eC_div_eq_zero (by omega) heA, norm_zero, mul_zero]
      positivity
  calc ‖∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ m ∈ Finset.range (q / d), eC (((A : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖
      ≤ ∑ d ∈ q.divisors, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ m ∈ Finset.range (q / d), eC (((A : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ q.divisors, (Nat.gcd A.natAbs q : ℝ) := Finset.sum_le_sum hinner
    _ = ((Nat.divisors q).card : ℝ) * (Nat.gcd A.natAbs q : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/- Complete Kloosterman Weil bound for arbitrary integer arguments A, B modulo q >= 1. -/
lemma norm_complete_kloosterman_int_le (q : ℕ) [NeZero q] (A B : ℤ) :
    ‖∑ x : (ZMod q)ˣ,
        eC ((((A : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((B : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ))‖ ≤
      ((Nat.divisors q).card : ℝ) *
        Real.sqrt ((Nat.gcd (Nat.gcd A.natAbs B.natAbs) q : ℝ) * (q : ℝ)) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : q ≠ 0 := NeZero.ne q
  let m : ℕ := (A % (q : ℤ)).toNat
  let n : ℕ := (B % (q : ℤ)).toNat
  have hm_eq : (m : ℤ) = A % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg A (by exact_mod_cast hq0))
  have hn_eq : (n : ℤ) = B % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg B (by exact_mod_cast hq0))
  have hgcd_m : Nat.gcd m q = Nat.gcd A.natAbs q := by
    have h1 : Nat.gcd m q = Int.gcd (A % (q : ℤ)) (q : ℤ) := by
      rw [← hm_eq]; rfl
    rw [h1, Int.gcd_emod]; rfl
  have hgcd_n : Nat.gcd n q = Nat.gcd B.natAbs q := by
    have h1 : Nat.gcd n q = Int.gcd (B % (q : ℤ)) (q : ℤ) := by
      rw [← hn_eq]; rfl
    rw [h1, Int.gcd_emod]; rfl
  have hgcd_eq : Nat.gcd (Nat.gcd m n) q = Nat.gcd (Nat.gcd A.natAbs B.natAbs) q := by
    calc Nat.gcd (Nat.gcd m n) q
        = Nat.gcd (Nat.gcd m q) (Nat.gcd n q) := by
          apply Nat.dvd_antisymm
          · exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_left m n)) (Nat.gcd_dvd_right _ q))
              (Nat.dvd_gcd ((Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_right m n)) (Nat.gcd_dvd_right _ q))
          · exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
              ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
              ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      _ = Nat.gcd (Nat.gcd A.natAbs q) (Nat.gcd B.natAbs q) := by rw [hgcd_m, hgcd_n]
      _ = Nat.gcd (Nat.gcd A.natAbs B.natAbs) q := by
          apply Nat.dvd_antisymm
          · exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
              ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
              ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
          · exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_left A.natAbs B.natAbs)) (Nat.gcd_dvd_right _ q))
              (Nat.dvd_gcd ((Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_right A.natAbs B.natAbs)) (Nat.gcd_dvd_right _ q))
  have hweil := Conjectures.SieveParity.KloostermanGeneralWeilBound q m n hq
  dsimp only at hweil
  simp only [hq0, ↓reduceDIte] at hweil
  rw [hgcd_eq] at hweil
  have hsum_eq :
      (∑ x : (ZMod q)ˣ,
        eC ((((A : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((B : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ))) =
      ∑ x : (ZMod q)ˣ,
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
          (((m * (x : ZMod q).val + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ))) := by
    apply Finset.sum_congr rfl
    intro x _
    have hAdiv : (q : ℤ) ∣ (A - (m : ℤ)) := by
      rw [hm_eq]; exact ⟨A / (q : ℤ), by have := Int.mul_ediv_add_emod A (q : ℤ); omega⟩
    have hBdiv : (q : ℤ) ∣ (B - (n : ℤ)) := by
      rw [hn_eq]; exact ⟨B / (q : ℤ), by have := Int.mul_ediv_add_emod B (q : ℤ); omega⟩
    obtain ⟨ka, hka⟩ := hAdiv
    obtain ⟨kb, hkb⟩ := hBdiv
    have harg_eq :
        eC ((((A : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((B : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) =
        eC ((((m : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((n : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) := by
      apply eC_eq_of_int_sub (k := ka * ((x : ZMod q).val : ℤ) + kb * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ))
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
      have hkaR : (A : ℝ) - (m : ℝ) = (q : ℝ) * (ka : ℝ) := by exact_mod_cast hka
      have hkbR : (B : ℝ) - (n : ℝ) = (q : ℝ) * (kb : ℝ) := by exact_mod_cast hkb
      push_cast
      field_simp [hqR]
      nlinarith
    rw [harg_eq]
    unfold eC
    congr 1
    push_cast
    ring
  rw [hsum_eq]
  exact hweil

private noncomputable def completeAPSum (q k : ℕ) [NeZero q] (b A : ℤ) (r : ℕ) : ℂ :=
  ∑ y ∈ (Finset.range q).filter (fun y : ℕ => IsUnit (((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)),
    eC (((A : ℝ) * (((((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ) +
      (r : ℝ) * (y : ℝ)) / (q : ℝ))

private lemma incomplete_ap_eq_complete_sum
    (q L k : ℕ) [NeZero q] (b A : ℤ) (α : ℝ) :
    (∑ t ∈ (Finset.range L).filter (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)),
        eC (α * (t : ℝ)) *
          eC (((A : ℝ) * (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))) =
    (1 / (q : ℂ)) * ∑ r ∈ Finset.range q,
      (∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))) *
        completeAPSum q k b A r := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let Yset : Finset ℕ :=
    (Finset.range q).filter (fun y : ℕ => IsUnit (((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q))
  have horth : ∀ (t y : ℕ),
      (if (t : ZMod q) = (y : ZMod q) then (1 : ℂ) else 0) =
        (1 / (q : ℂ)) * ∑ r ∈ Finset.range q, eC (((r : ℝ) * ((y : ℝ) - (t : ℝ))) / (q : ℝ)) := by
    intro t y
    by_cases hty : (t : ZMod q) = (y : ZMod q)
    · simp only [hty, ↓reduceIte]
      have hdvd : (q : ℤ) ∣ ((y : ℤ) - (t : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hty, sub_self]
      obtain ⟨c, hc⟩ := hdvd
      have hterm : ∀ r ∈ Finset.range q, eC (((r : ℝ) * ((y : ℝ) - (t : ℝ))) / (q : ℝ)) = 1 := by
        intro r _
        have hcR : (y : ℝ) - (t : ℝ) = (q : ℝ) * (c : ℝ) := by exact_mod_cast hc
        rw [hcR]
        have heq : (r : ℝ) * ((q : ℝ) * (c : ℝ)) / (q : ℝ) = ((r * c : ℤ) : ℝ) := by
          push_cast; field_simp [hqpos.ne']
        rw [heq]
        exact eC_int (r * c)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
      field_simp [hqC]
    · simp only [hty, ↓reduceIte]
      have hndvd : ¬ ((q : ℤ) ∣ ((y : ℤ) - (t : ℤ))) := by
        intro hdvd
        have hzero : (((y : ℤ) - (t : ℤ) : ℤ) : ZMod q) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
        push_cast at hzero
        exact hty (sub_eq_zero.mp hzero).symm
      have hzero : ∑ r ∈ Finset.range q, eC (((r : ℝ) * ((y : ℝ) - (t : ℝ))) / (q : ℝ)) = 0 := by
        have hrew : ∑ r ∈ Finset.range q, eC (((r : ℝ) * ((y : ℝ) - (t : ℝ))) / (q : ℝ)) =
            ∑ r ∈ Finset.range q, eC (((((y : ℤ) - (t : ℤ) : ℤ) : ℝ) * (r : ℝ)) / (q : ℝ)) := by
          apply Finset.sum_congr rfl; intro r _; congr 1; push_cast; ring
        rw [hrew]
        exact sum_eC_div_eq_zero hq hndvd
      rw [hzero, mul_zero]
  have hstep1 :
      (∑ t ∈ (Finset.range L).filter (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)),
          eC (α * (t : ℝ)) *
            eC (((A : ℝ) * (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))) =
      ∑ t ∈ Finset.range L,
        ∑ y ∈ Yset,
          (if (t : ZMod q) = (y : ZMod q) then (1 : ℂ) else 0) *
            (eC (α * (t : ℝ)) *
              eC (((A : ℝ) * (((((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    have hy0_lt : t % q < q := Nat.mod_lt t (by omega)
    have hy0_mod : (t : ZMod q) = ((t % q : ℕ) : ZMod q) := (ZMod.natCast_mod t q).symm
    by_cases hu : IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)
    · simp only [hu, ↓reduceIte]
      have hu' : IsUnit (((k : ℤ) * ((t % q : ℕ) : ℤ) + b : ℤ) : ZMod q) := by
        convert hu using 1
        push_cast
        rfl
      have hmem : t % q ∈ Yset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy0_lt, hu'⟩
      rw [Finset.sum_eq_single (t % q)]
      · simp only [hy0_mod, ↓reduceIte, one_mul]
        have harg : (((k : ℤ) * ((t % q : ℕ) : ℤ) + b : ℤ) : ZMod q) =
            (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q) := by
          push_cast; rfl
        rw [harg]
      · intro y hy hne
        have hy_lt : y < q := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        have hneq : (t : ZMod q) ≠ (y : ZMod q) := by
          intro heq
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hy_lt] at hv
          exact hne hv.symm
        simp [hneq]
      · intro hnot; exact absurd hmem hnot
    · simp only [hu, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro y hy
      have hyu : IsUnit (((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q) := (Finset.mem_filter.mp hy).2
      have hneq : (t : ZMod q) ≠ (y : ZMod q) := by
        intro heq
        apply hu
        convert hyu using 1
        push_cast
        rw [heq]
      simp [hneq]
  have hstep2 :
      (∑ t ∈ Finset.range L,
        ∑ y ∈ Yset,
          ((1 / (q : ℂ)) * ∑ r ∈ Finset.range q, eC (((r : ℝ) * ((y : ℝ) - (t : ℝ))) / (q : ℝ))) *
            (eC (α * (t : ℝ)) *
              eC (((A : ℝ) * (((((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ)))) =
      (1 / (q : ℂ)) * ∑ t ∈ Finset.range L,
        ∑ y ∈ Yset,
          ∑ r ∈ Finset.range q,
            eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ)) *
              eC (((A : ℝ) * (((((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ) +
                (r : ℝ) * (y : ℝ)) / (q : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg ((1 / (q : ℂ)) * ·)
    apply Finset.sum_congr rfl
    intro r _
    rw [← eC_add, ← eC_add, ← eC_add]
    congr 1
    ring
  have hstep3 :
      (∑ t ∈ Finset.range L,
        ∑ y ∈ Yset,
          ∑ r ∈ Finset.range q,
            eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ)) *
              eC (((A : ℝ) * (((((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ) +
                (r : ℝ) * (y : ℝ)) / (q : ℝ))) =
      ∑ r ∈ Finset.range q,
        (∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))) *
          completeAPSum q k b A r := by
    have hswap_yr : ∀ t : ℕ,
        ∑ y ∈ Yset, ∑ r ∈ Finset.range q,
          eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ)) *
            eC (((A : ℝ) * (((((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ) +
              (r : ℝ) * (y : ℝ)) / (q : ℝ)) =
        ∑ r ∈ Finset.range q, ∑ y ∈ Yset,
          eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ)) *
            eC (((A : ℝ) * (((((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ) +
              (r : ℝ) * (y : ℝ)) / (q : ℝ)) := fun _ => Finset.sum_comm
    simp_rw [hswap_yr]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum]
    rfl
  rw [hstep1]
  simp_rw [horth]
  rw [hstep2, hstep3]

private lemma completeAPSum_eq_kloosterman
    (q k : ℕ) [NeZero q] (b A : ℤ) (hcop : Nat.Coprime k q) (r : ℕ) :
    completeAPSum q k b A r =
      eC (((-(r : ℤ) * (((k : ZMod q)⁻¹).val : ℤ) * b : ℤ) : ℝ) / (q : ℝ)) *
        ∑ x : (ZMod q)ˣ,
          eC ((((A : ℝ) * ((x : ZMod q).val : ℝ)) +
            ((((r : ℤ) * (((k : ZMod q)⁻¹).val : ℤ) : ℤ) : ℝ) *
              (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hunit_k : IsUnit (k : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hcop
  rw [Finset.mul_sum]
  dsimp only [completeAPSum]
  refine Finset.sum_bij (fun y hy => ((Finset.mem_filter.mp hy).2.unit)⁻¹) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 : (((k : ℤ) * (y₁ : ℤ) + b : ℤ) : ZMod q) = (((k : ℤ) * (y₂ : ℤ) + b : ℤ) : ZMod q) := by
      have hinv := congrArg (fun u : (ZMod q)ˣ => ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) heq
      simpa using hinv
    push_cast at h1
    have h2 : (k : ZMod q) * (y₁ : ZMod q) = (k : ZMod q) * (y₂ : ZMod q) := by linear_combination h1
    have h3 : (y₁ : ZMod q) = (y₂ : ZMod q) := hunit_k.mul_left_cancel h2
    have hv := congrArg ZMod.val h3
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy₁).1),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy₂).1)] at hv
    exact hv
  · intro x _
    let yz : ZMod q := (k : ZMod q)⁻¹ * (((x⁻¹ : (ZMod q)ˣ) : ZMod q) - (b : ZMod q))
    have hy_lt : yz.val < q := ZMod.val_lt yz
    have hkyb : (((k : ℤ) * (yz.val : ℤ) + b : ℤ) : ZMod q) = ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      dsimp only [yz]
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hunit_k, one_mul, sub_add_cancel]
    have hu : IsUnit (((k : ℤ) * (yz.val : ℤ) + b : ℤ) : ZMod q) := by
      rw [hkyb]; exact (x⁻¹).isUnit
    refine ⟨yz.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hu⟩, ?_⟩
    apply Units.ext
    have hinv_eq : (((hu.unit)⁻¹ : (ZMod q)ˣ) : ZMod q) = ((((k : ℤ) * (yz.val : ℤ) + b : ℤ) : ZMod q)⁻¹) := by
      have h1 : (((hu.unit : (ZMod q)ˣ) : ZMod q)) = (((k : ℤ) * (yz.val : ℤ) + b : ℤ) : ZMod q) := rfl
      have h2 : (((hu.unit)⁻¹ : (ZMod q)ˣ) : ZMod q) * (((hu.unit : (ZMod q)ˣ) : ZMod q)) = 1 := by
        norm_cast; simp
      have h3 : (((k : ℤ) * (yz.val : ℤ) + b : ℤ) : ZMod q)⁻¹ * (((k : ℤ) * (yz.val : ℤ) + b : ℤ) : ZMod q) = 1 :=
        ZMod.inv_mul_of_unit _ hu
      rw [h1] at h2
      exact hu.mul_right_cancel (h2.trans h3.symm)
    rw [hinv_eq, hkyb]
    have h4 : (((x⁻¹ : (ZMod q)ˣ) : ZMod q)⁻¹) = (x : ZMod q) := by
      have hx1 := (x⁻¹).isUnit
      have h5 : (x : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by norm_cast; simp
      have h6 : (((x⁻¹ : (ZMod q)ˣ) : ZMod q)⁻¹) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 :=
        ZMod.inv_mul_of_unit _ hx1
      exact hx1.mul_right_cancel (h6.trans h5.symm)
    exact h4
  · intro y hy
    set u : (ZMod q)ˣ := (Finset.mem_filter.mp hy).2.unit
    have hu_val : (u : ZMod q) = (((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q) := rfl
    have hinv_u : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = (((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹ := by
      have hu_is : IsUnit (u : ZMod q) := u.isUnit
      have h1 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) = 1 := by norm_cast; simp
      have h2 : (u : ZMod q)⁻¹ * (u : ZMod q) = 1 := ZMod.inv_mul_of_unit _ hu_is
      rw [← hu_val]
      exact hu_is.mul_right_cancel (h1.trans h2.symm)
    have hinv_inv : (((u⁻¹)⁻¹ : (ZMod q)ˣ) : ZMod q) = (u : ZMod q) := by rw [inv_inv]
    rw [← eC_add]
    have hmod_y : ((y : ℤ) : ZMod q) =
        ((((k : ZMod q)⁻¹).val : ℤ) : ZMod q) * ((u : ZMod q).val : ZMod q) -
          ((((k : ZMod q)⁻¹).val : ℤ) : ZMod q) * (b : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hu_val]
      push_cast
      rw [← mul_sub, add_sub_cancel_right, ← mul_assoc, ZMod.inv_mul_of_unit _ hunit_k, one_mul]
    have hz : (((A * (((((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℤ) + (r : ℤ) * (y : ℤ)) -
        ((-(r : ℤ) * (((k : ZMod q)⁻¹).val : ℤ) * b) +
          (A * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) +
            ((r : ℤ) * (((k : ZMod q)⁻¹).val : ℤ)) * ((((u⁻¹)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ))) : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [hinv_u, hinv_inv]
      push_cast
      have hy' : (y : ZMod q) = (((k : ZMod q)⁻¹).val : ZMod q) * ((u : ZMod q).val : ZMod q) -
          (((k : ZMod q)⁻¹).val : ZMod q) * (b : ZMod q) := by
        simpa using hmod_y
      linear_combination (r : ZMod q) * hy'
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
    apply eC_eq_of_int_sub (k := c)
    have hcR : ((A : ℝ) * (((((k : ℤ) * (y : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ) + (r : ℝ) * (y : ℝ)) -
        (((-(r : ℤ) * (((k : ZMod q)⁻¹).val : ℤ) * b : ℤ) : ℝ) +
          ((A : ℝ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) +
            (((r : ℤ) * (((k : ZMod q)⁻¹).val : ℤ) : ℤ) : ℝ) * ((((u⁻¹)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) =
        (q : ℝ) * (c : ℝ) := by
      exact_mod_cast hc
    field_simp [hqpos.ne']
    linarith

/- Twisted incomplete Kloosterman sum bound along an arithmetic progression k*t + b (t in range L)
with (k, q) = 1. -/
theorem incomplete_kloosterman_ap_bound
    (q L k : ℕ) [NeZero q] (b A : ℤ) (α : ℝ)
    (hcop : Nat.Coprime k q) :
    ‖∑ t ∈ (Finset.range L).filter (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)),
        eC (α * (t : ℝ)) *
          eC (((A : ℝ) * (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))‖ ≤
      ((L : ℝ) / (q : ℝ)) * ((Nat.divisors q).card : ℝ) * (Nat.gcd A.natAbs q : ℝ) +
        ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
          ((L : ℝ) / (q : ℝ) + 2 * (Real.log (q : ℝ) + 2)) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hS0 : ‖completeAPSum q k b A 0‖ ≤ ((Nat.divisors q).card : ℝ) * (Nat.gcd A.natAbs q : ℝ) := by
    rw [completeAPSum_eq_kloosterman q k b A hcop 0, norm_mul, norm_eC, one_mul]
    have h0 : ∑ x : (ZMod q)ˣ,
        eC ((((A : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((((0 : ℕ) : ℤ) * (((k : ZMod q)⁻¹).val : ℤ) : ℤ) : ℝ) *
            (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ)) / (q : ℝ)) =
        ∑ x : (ZMod q)ˣ, eC (((A : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ)) := by
      apply Finset.sum_congr rfl; intro x _; simp
    rw [h0]
    exact norm_ramanujan_sum_le q A
  have hSr : ∀ r : ℕ, ‖completeAPSum q k b A r‖ ≤
      ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) := by
    intro r
    rw [completeAPSum_eq_kloosterman q k b A hcop r, norm_mul, norm_eC, one_mul]
    let B : ℤ := (r : ℤ) * (((k : ZMod q)⁻¹).val : ℤ)
    have h1 := norm_complete_kloosterman_int_le q A B
    have hgcd_le : Nat.gcd (Nat.gcd A.natAbs B.natAbs) q ≤ Nat.gcd A.natAbs q := by
      apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
      exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
    have hsqrt_le : Real.sqrt ((Nat.gcd (Nat.gcd A.natAbs B.natAbs) q : ℝ) * (q : ℝ)) ≤
        Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) := by
      apply Real.sqrt_le_sqrt
      gcongr
    exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _))
  rw [incomplete_ap_eq_complete_sum q L k b A α, norm_mul]
  have hqinv : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_natCast, one_div]
  rw [hqinv]
  have h0_mem : 0 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have htri := norm_add_le
    ((∑ t ∈ Finset.range L, eC ((α - ((0 : ℕ) : ℝ) / (q : ℝ)) * (t : ℝ))) * completeAPSum q k b A 0)
    (∑ r ∈ (Finset.range q).erase 0,
      (∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))) * completeAPSum q k b A r)
  have ht0 : ‖(∑ t ∈ Finset.range L, eC ((α - ((0 : ℕ) : ℝ) / (q : ℝ)) * (t : ℝ))) * completeAPSum q k b A 0‖ ≤
      (L : ℝ) * (((Nat.divisors q).card : ℝ) * (Nat.gcd A.natAbs q : ℝ)) := by
    rw [norm_mul]
    exact mul_le_mul (norm_geom_sum_eC_le_min L _).1 hS0 (norm_nonneg _) (Nat.cast_nonneg L)
  have htr : ‖∑ r ∈ (Finset.range q).erase 0,
        (∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))) * completeAPSum q k b A r‖ ≤
      ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
        ∑ r ∈ Finset.range q, ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖ := by
    calc ‖∑ r ∈ (Finset.range q).erase 0,
            (∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))) * completeAPSum q k b A r‖
        ≤ ∑ r ∈ (Finset.range q).erase 0,
            ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖ * ‖completeAPSum q k b A r‖ := by
          refine (norm_sum_le _ _).trans ?_
          apply Finset.sum_le_sum; intro r _; rw [norm_mul]
      _ ≤ ∑ r ∈ (Finset.range q).erase 0,
            ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖ *
              (((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ))) := by
          apply Finset.sum_le_sum
          intro r _
          exact mul_le_mul_of_nonneg_left (hSr r) (norm_nonneg _)
      _ = ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
            ∑ r ∈ (Finset.range q).erase 0,
              ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
            ∑ r ∈ Finset.range q,
              ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _) (fun _ _ _ => norm_nonneg _)
  have hgeom_avg := sum_geom_eC_mod_q_le q L hq α
  calc (1 / (q : ℝ)) * ‖(∑ t ∈ Finset.range L, eC ((α - ((0 : ℕ) : ℝ) / (q : ℝ)) * (t : ℝ))) * completeAPSum q k b A 0 +
          ∑ r ∈ (Finset.range q).erase 0,
            (∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))) * completeAPSum q k b A r‖
      ≤ (1 / (q : ℝ)) * ((L : ℝ) * (((Nat.divisors q).card : ℝ) * (Nat.gcd A.natAbs q : ℝ)) +
          ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
            ∑ r ∈ Finset.range q, ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖) := by
        apply mul_le_mul_of_nonneg_left (htri.trans (add_le_add ht0 htr)) (by positivity)
    _ = ((L : ℝ) / (q : ℝ)) * ((Nat.divisors q).card : ℝ) * (Nat.gcd A.natAbs q : ℝ) +
          ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
            ((1 / (q : ℝ)) * ∑ r ∈ Finset.range q,
              ‖∑ t ∈ Finset.range L, eC ((α - (r : ℝ) / (q : ℝ)) * (t : ℝ))‖) := by
        ring
    _ ≤ ((L : ℝ) / (q : ℝ)) * ((Nat.divisors q).card : ℝ) * (Nat.gcd A.natAbs q : ℝ) +
          ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
            ((L : ℝ) / (q : ℝ) + 2 * (Real.log (q : ℝ) + 2)) := by
        gcongr

private theorem farey_prod_rpow_eq {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (r : ℝ) :
    (∏ x ∈ S, f x) ^ r = ∏ x ∈ S, (f x) ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

theorem farey_divisors_card_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ M * (n : ℝ) ^ δ := by
  have h2δ : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  set c : ℝ := (2 : ℝ) ^ δ - 1
  have hc_pos : 0 < c := by linarith
  set B : ℝ := max 1 (1 / c)
  have hB1 : 1 ≤ B := le_max_left _ _
  set P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  refine ⟨B ^ P₀, one_le_pow₀ hB1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard_prod : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
      Nat.card_divisors hn0
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hn_prod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have h1 : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self hn0).symm
      conv_lhs => rw [h1]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
    rw [hfac, farey_prod_rpow_eq _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
  have hratio : (n.divisors.card : ℝ) / (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    rw [hcard_prod, hn_prod, Finset.prod_div_distrib]
  have hfactor_le : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) ≤
        if p < P₀ then B else 1 := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    set e := n.factorization p
    have hpow_pos : (0 : ℝ) < ((p : ℝ) ^ δ) ^ e := by positivity
    split_ifs with hlt
    · have hbase : 1 + c ≤ (p : ℝ) ^ δ := by
        have : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
        linarith
      have hbern : 1 + (e : ℝ) * c ≤ ((p : ℝ) ^ δ) ^ e := by
        have h1 : 1 + (e : ℝ) * c ≤ (1 + c) ^ e := one_add_mul_le_pow (by linarith) e
        exact h1.trans (pow_le_pow_left₀ (by linarith) hbase e)
      rw [div_le_iff₀ hpow_pos]
      have hB_ge_inv : 1 / c ≤ B := le_max_right _ _
      have hBc : 1 ≤ B * c := by
        have := mul_le_mul_of_nonneg_right hB_ge_inv hc_pos.le
        rwa [one_div_mul_cancel hc_pos.ne'] at this
      calc
        (e : ℝ) + 1 ≤ B * 1 + (e : ℝ) * (B * c) := by nlinarith
        _ = B * (1 + (e : ℝ) * c) := by ring
        _ ≤ B * ((p : ℝ) ^ δ) ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)
    · have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have : Nat.ceil ((2 : ℝ) ^ (1 / δ)) ≤ p := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have hbase2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
      rw [div_le_one hpow_pos]
      have he2 : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) e
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
        linarith
      exact he2.trans (pow_le_pow_left₀ (by norm_num) hbase2 e)
  have hprod_le : (n.divisors.card : ℝ) / (n : ℝ) ^ δ ≤ B ^ P₀ := by
    rw [hratio]
    calc
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p)
          ≤ ∏ p ∈ n.primeFactors, (if p < P₀ then B else 1) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hfactor_le
      _ = ∏ p ∈ n.primeFactors.filter (fun p => p < P₀), B := by
            rw [← Finset.prod_filter]
      _ = B ^ (n.primeFactors.filter (fun p => p < P₀)).card := by
            rw [Finset.prod_const]
      _ ≤ B ^ P₀ := by
            refine pow_le_pow_right₀ hB1 ?_
            have hsub : n.primeFactors.filter (fun p => p < P₀) ⊆ Finset.range P₀ := fun p hp =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) δ)] at hprod_le
private noncomputable def summand (q : ℕ) (a : ℤ) (n : ℕ) : ℂ := by
  classical
  exact if IsUnit (n : ZMod q) then
    eC (((a : ℝ) * (((n : ZMod q)⁻¹).val : ℝ)) / (q : ℝ)) else 0

private noncomputable def block (q : ℕ) (a : ℤ) (b L : ℕ) : ℂ :=
  ∑ t ∈ Finset.range L, summand q a (t+b)

private theorem block_full (q : ℕ) [NeZero q] (a : ℤ) (b : ℕ)
    (ha : a.natAbs.Coprime q) : ‖block q a b q‖ ≤ 1 := by
  classical
  have eqn : block q a b q = completeAPSum q 1 b a 0 := by
    unfold block summand completeAPSum
    rw [Finset.sum_filter]
    simp
  rw [eqn, completeAPSum_eq_kloosterman q 1 b a (by simp) 0]
  simpa [eC_zero, norm_mul] using norm_ramanujan_coprime q a ha

private theorem block_short (q : ℕ) [NeZero q] (a : ℤ) (b L : ℕ)
    (ha : a.natAbs.Coprime q) :
    ‖block q a b L‖ ≤ (L:ℝ)/q * q.divisors.card +
       (q.divisors.card:ℝ) * Real.sqrt q * ((L:ℝ)/q + 2*(Real.log q + 2)) := by
  classical
  have hb := incomplete_kloosterman_ap_bound q L 1 (b:ℤ) a 0 (by simp)
  rw [Finset.sum_filter] at hb
  simpa [block, summand, ha.gcd_eq_one, eC_zero] using hb

private theorem block_split (q : ℕ) [NeZero q] (a : ℤ) (ha : a.natAbs.Coprime q)
    (B : ℝ) (r : ℕ) (hr : ∀ b, ‖block q a b r‖ ≤ B) (d b : ℕ) :
    ‖block q a b (d*q+r)‖ ≤ (d:ℝ) + B := by
  induction d generalizing b with
  | zero => simpa using hr b
  | succ d ih =>
    have he : block q a b ((d+1)*q+r) =
        block q a b q + block q a (q+b) (d*q+r) := by
      unfold block
      rw [show (d+1)*q+r = q+(d*q+r) by ring, Finset.sum_range_add]
      simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rw [he]
    have h := (norm_add_le _ _).trans (add_le_add (block_full q a b ha) (ih (q+b)))
    push_cast
    linarith

end InverseCompletion

open InverseCompletion in
theorem Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (q M N : ℕ) (a : ℤ),
      2 ≤ q → 1 ≤ N → Nat.Coprime a.natAbs q →
      ‖∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n : ℕ => Nat.Coprime n q),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((a * ((n : ZMod q)⁻¹.val : ℤ)) : ℂ) / (q : ℂ))‖ ≤
        C * (((N : ℝ) / (q : ℝ)) + ((q : ℝ) ^ (((1 : ℝ) / 2) + ε)))) := by
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨D,hD,hτ⟩ := farey_divisors_card_le_rpow δ hδ
  let K := D*(6+2/δ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1+K, by positivity, ?_⟩
  intro q M N a hq _hN ha
  classical
  letI : NeZero q := ⟨by omega⟩
  have hqR : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hp : 1 ≤ (q:ℝ)^δ := Real.one_le_rpow hqR hδ.le
  have hs : 1 ≤ Real.sqrt q := by exact Real.one_le_sqrt.mpr hqR
  have hlog := Real.log_le_rpow_div (Nat.cast_nonneg q) hδ
  have hshort (b : ℕ) : ‖block q a b (N % q)‖ ≤ K * (q:ℝ)^(1/2+ε:ℝ) := by
    have hfrac : ((N % q:ℕ):ℝ)/q ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast (Nat.mod_lt N (by omega : 0 < q)).le)
    have hbound := block_short q a b (N % q) ha
    have ht := hτ q (by omega)
    have hsum : ((N % q:ℕ):ℝ)/q + 2*(Real.log q + 2) ≤ (5+2/δ)*(q:ℝ)^δ := by
      linarith [hlog, show (2/δ)*(q:ℝ)^δ = 2*((q:ℝ)^δ/δ) by ring]
    have hpow : (q:ℝ)^(1/2+ε:ℝ) = Real.sqrt q * ((q:ℝ)^δ * (q:ℝ)^δ) := by
      rw [Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
      congr 2
      dsimp [δ]; ring
    rw [hpow]
    calc
      _ ≤ _ := hbound
      _ ≤ 1 * (D*(q:ℝ)^δ) + (D*(q:ℝ)^δ) * Real.sqrt q * ((5+2/δ)*(q:ℝ)^δ) := by
        gcongr
      _ ≤ K * (Real.sqrt q * ((q:ℝ)^δ*(q:ℝ)^δ)) := by
        have hsmall : 1*(D*(q:ℝ)^δ) ≤ (D*(q:ℝ)^δ)*(Real.sqrt q*(q:ℝ)^δ) := by
          rw [one_mul]
          exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hs hp)
        dsimp [K]; linarith only [hsmall]
  have h := block_split q a ha _ (N % q) hshort (N/q) (M+1)
  rw [Nat.div_add_mod'] at h
  have hd : ((N/q:ℕ):ℝ) ≤ (N:ℝ)/q := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self N q
  letI : DecidablePred (fun n : ℕ => Nat.Coprime n q) := fun _ => Classical.propDecidable _
  have he : (∑ n ∈ (Finset.Ioc M (M+N)).filter (fun n : ℕ => Nat.Coprime n q),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((a * ((n : ZMod q)⁻¹.val : ℤ)) : ℂ) / (q : ℂ))) = block q a (M+1) N := by
    rw [Finset.sum_filter]
    symm
    unfold block
    refine Finset.sum_bij (fun t _ => t+(M+1)) ?_ ?_ ?_ ?_
    · intro t ht; have := Finset.mem_range.mp ht; exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ hij; omega
    · intro n hn; obtain ⟨hn₁,hn₂⟩ := Finset.mem_Ioc.mp hn
      exact ⟨n-(M+1),Finset.mem_range.mpr (by omega),by omega⟩
    · intro t _
      unfold summand
      by_cases ht : Nat.Coprime (t+(M+1)) q
      · rw [if_pos ((ZMod.isUnit_iff_coprime _ _).mpr ht), if_pos ht]
        unfold eC
        congr 1
        push_cast
        ring
      · rw [if_neg (mt (ZMod.isUnit_iff_coprime _ _).mp ht), if_neg ht]
  rw [he]
  calc
    _ ≤ _ := h
    _ ≤ (N:ℝ)/q + K*(q:ℝ)^(1/2+ε:ℝ) := by linarith
    _ ≤ _ := by nlinarith [show 0 ≤ K*((N:ℝ)/q) by positivity, show 0 ≤ (q:ℝ)^(1/2+ε:ℝ) by positivity]
