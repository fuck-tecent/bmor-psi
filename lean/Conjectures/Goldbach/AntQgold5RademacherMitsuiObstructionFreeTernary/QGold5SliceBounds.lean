import Mathlib
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Arithmetic
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Torus
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Shared
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Vaughan
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Spacing

namespace QGold5Mitsui

open scoped BigOperators Classical
open Complex Real Filter

/-! ### Section 1: Dual frequencies and product-character factorization -/

noncomputable def freq1 (t1 t2 : ℝ) (w : QGold) : ℝ :=
  t1 * (w.re : ℝ) + t2 * (w.im : ℝ)

noncomputable def freq2 (t1 t2 : ℝ) (w : QGold) : ℝ :=
  t1 * (w.im : ℝ) + t2 * ((w.re + w.im : ℤ) : ℝ)

lemma e2_mul_eq (t1 t2 : ℝ) (w y : QGold) :
    e2 t1 t2 (w * y) = e1 (freq1 t1 t2 w * (y.re : ℝ)) * e1 (freq2 t1 t2 w * (y.im : ℝ)) := by
  unfold e2 freq1 freq2
  rw [← e1_add]
  congr 1
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul,
    one_mul]
  ring

/-! ### Section 2: Geometry of `d * y ∈ primeBox z` -/

lemma isTP_of_mul_mem_primeBox {z d y : QGold} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsPrimary d) (hdy : d * y ∈ primeBox z) : IsTP y := by
  have htp := isTP_of_mem_primeBox hz hN hdy
  have h1 : 0 < emb1 d * emb1 y := by rw [← emb1_mul]; exact htp.emb1_pos
  have h2 : 0 < emb2 d * emb2 y := by rw [← emb2_mul]; exact htp.emb2_pos
  rw [isTP_iff_emb]
  exact ⟨pos_of_mul_pos_right h1 hd.emb1_pos.le, pos_of_mul_pos_right h2 hd.emb2_pos.le⟩

lemma emb_bounds_of_mul_mem_primeBox {z d y : QGold} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsPrimary d) (hdy : d * y ∈ primeBox z) :
    Real.sqrt (qnorm z : ℝ) / (20 * Real.sqrt (qnorm d : ℝ)) ≤ emb1 y ∧
    emb1 y ≤ Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) ∧
    Real.sqrt (qnorm z : ℝ) / (20 * Real.sqrt (qnorm d : ℝ)) ≤ emb2 y ∧
    emb2 y ≤ 2 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) := by
  set M : ℝ := Real.sqrt (qnorm z : ℝ)
  set D : ℝ := Real.sqrt (qnorm d : ℝ)
  have hd_pos : 0 < qnorm d := (qnorm_pos_iff d).mpr hd.ne_zero
  have hDpos : 0 < D := Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
  have hMpos : 0 < M := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := emb_bounds_of_mem_primeBox hz hN hdy
  obtain ⟨hd2lo, hd2hi, hd1lo, hd1hi⟩ := hd.emb_bounds
  rw [emb1_mul] at h1lo h1hi
  rw [emb2_mul] at h2lo h2hi
  have hp2 : phi ^ 2 < 4 := by nlinarith [phi_lt_two, phi_pos]
  have hy1pos : 0 < emb1 y := (isTP_of_mul_mem_primeBox hz hN hd hdy).emb1_pos
  have hy2pos : 0 < emb2 y := (isTP_of_mul_mem_primeBox hz hN hd hdy).emb2_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have : emb1 d ≤ 4 * D := by nlinarith
    nlinarith
  · rw [le_div_iff₀ hDpos]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ hDpos]
    have h2 : D / 4 < emb2 d := by
      have : D / 4 < D / phi ^ 2 := div_lt_div_of_pos_left hDpos (pow_pos phi_pos 2) hp2
      linarith
    nlinarith

lemma coord_bounds_of_mul_mem_primeBox {z d y : QGold} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsPrimary d) (hdy : d * y ∈ primeBox z) :
    |(y.re : ℝ)| ≤ 3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) ∧
    |(y.im : ℝ)| ≤ 3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) := by
  set R : ℝ := Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ)
  have hRpos : 0 < R := by
    have h1 : 0 < Real.sqrt (qnorm z : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
    have h2 : 0 < Real.sqrt (qnorm d : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (qnorm_pos_iff d).mpr hd.ne_zero)
    exact div_pos h1 h2
  obtain ⟨_, hy1hi, _, hy2hi⟩ := emb_bounds_of_mul_mem_primeBox hz hN hd hdy
  have htp := isTP_of_mul_mem_primeBox hz hN hd hdy
  have hy1 : 0 < emb1 y := htp.emb1_pos
  have hy2 : 0 < emb2 y := htp.emb2_pos
  constructor
  · rw [re_eq_emb_comb, abs_div, abs_of_pos sqrt5_pos, div_le_iff₀ sqrt5_pos]
    have hnum : |phi * emb2 y - phiBar * emb1 y| ≤ 2 * emb2 y + 1 * emb1 y := by
      calc |phi * emb2 y - phiBar * emb1 y|
          ≤ |phi * emb2 y| + |phiBar * emb1 y| := abs_sub _ _
        _ = phi * emb2 y + (-phiBar) * emb1 y := by
            rw [abs_mul, abs_mul, abs_of_pos phi_pos, abs_of_pos hy2,
              abs_of_neg phiBar_neg, abs_of_pos hy1]
        _ ≤ 2 * emb2 y + 1 * emb1 y := by nlinarith [phi_lt_two, neg_one_lt_phiBar]
    have h5 : 2 * emb2 y + 1 * emb1 y ≤ 5 * R := by
      have h2' : emb2 y ≤ 2 * R := by dsimp [R]; linarith [mul_div_assoc (2 : ℝ) (Real.sqrt (qnorm z : ℝ)) (Real.sqrt (qnorm d : ℝ))]
      have h1' : emb1 y ≤ R := hy1hi
      linarith
    have h6 : 6 * R ≤ 3 * R * Real.sqrt 5 := by nlinarith [sqrt5_gt_two]
    have hgoal : 3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) * Real.sqrt 5 = 3 * R * Real.sqrt 5 := by
      dsimp [R]; ring
    rw [hgoal]; linarith
  · rw [im_eq_emb_sub, abs_div, abs_of_pos sqrt5_pos, div_le_iff₀ sqrt5_pos]
    have hnum : |emb1 y - emb2 y| ≤ emb1 y + emb2 y := by
      calc |emb1 y - emb2 y| ≤ |emb1 y| + |emb2 y| := abs_sub _ _
        _ = emb1 y + emb2 y := by rw [abs_of_pos hy1, abs_of_pos hy2]
    have h3 : emb1 y + emb2 y ≤ 3 * R := by
      have h2' : emb2 y ≤ 2 * R := by dsimp [R]; linarith [mul_div_assoc (2 : ℝ) (Real.sqrt (qnorm z : ℝ)) (Real.sqrt (qnorm d : ℝ))]
      have h1' : emb1 y ≤ R := hy1hi
      linarith
    have h6 : 6 * R ≤ 3 * R * Real.sqrt 5 := by nlinarith [sqrt5_gt_two]
    have hgoal : 3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) * Real.sqrt 5 = 3 * R * Real.sqrt 5 := by
      dsimp [R]; ring
    rw [hgoal]; linarith

lemma unit_shift_of_mul_mem_primeBox {z d y : QGold} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsPrimary d) (hdy : d * y ∈ primeBox z) :
    ∃ k : ℤ, (-3 ≤ k ∧ k ≤ 3) ∧ IsPrimary (epsZpow k * y) := by
  have htp := isTP_of_mul_mem_primeBox hz hN hd hdy
  rcases exists_unique_epsZpow_isPrimary htp with ⟨k, hk, _⟩
  refine ⟨k, ⟨?_, ?_⟩, hk⟩
  all_goals
    obtain ⟨hy1lo, hy1hi, hy2lo, hy2hi⟩ := emb_bounds_of_mul_mem_primeBox hz hN hd hdy
    have hRpos : 0 < Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) := by
      have h1 : 0 < Real.sqrt (qnorm z : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
      have h2 : 0 < Real.sqrt (qnorm d : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (qnorm_pos_iff d).mpr hd.ne_zero)
      exact div_pos h1 h2
    have hphi2_ge : (5 / 2 : ℝ) < phi ^ 2 := by
      rw [phi_sq]; unfold phi; linarith [sqrt5_gt_two]
    have hphi4_ge : (6 : ℝ) < phi ^ 4 := by
      have : phi ^ 4 = (phi ^ 2) ^ 2 := by ring
      rw [this]; nlinarith
    have hphi12_ge : (216 : ℝ) < phi ^ 12 := by
      have h1 : (6 : ℝ) ^ 3 < (phi ^ 4) ^ 3 := pow_lt_pow_left₀ hphi4_ge (by norm_num) (by norm_num)
      have h2 : (phi ^ 4) ^ 3 = phi ^ 12 := by ring
      norm_num at h1; linarith
    have hphi16_ge : (1296 : ℝ) < phi ^ 16 := by
      have : phi ^ 16 = phi ^ 4 * phi ^ 12 := by ring
      rw [this]; nlinarith
  · -- Show -3 ≤ k (since emb1 y ≤ 20 * emb2 y and phi^16 > 1296 > 20)
    by_contra hlt
    push Not at hlt
    have hk_le : k ≤ -4 := by omega
    have he1 : emb1 (epsZpow k * y) = phi ^ (2 * k) * emb1 y := by rw [emb1_mul, emb1_epsZpow]
    have he2 : emb2 (epsZpow k * y) = phi ^ (-(2 * k)) * emb2 y := by rw [emb2_mul, emb2_epsZpow]
    have hge1 : emb2 (epsZpow k * y) ≤ emb1 (epsZpow k * y) := hk.2.1
    rw [he1, he2] at hge1
    have hpos : 0 < phi ^ (-(2 * k)) := zpow_pos phi_pos _
    have hmul : phi ^ (-(4 * k)) * emb2 y ≤ emb1 y := by
      have h2 := mul_le_mul_of_nonneg_left hge1 hpos.le
      have hc1 : phi ^ (-(2 * k)) * (phi ^ (-(2 * k)) * emb2 y) = phi ^ (-(4 * k)) * emb2 y := by
        rw [← mul_assoc, ← zpow_add₀ phi_pos.ne']; congr 2; ring
      have hc2 : phi ^ (-(2 * k)) * (phi ^ (2 * k) * emb1 y) = emb1 y := by
        rw [← mul_assoc, ← zpow_add₀ phi_pos.ne', neg_add_cancel, zpow_zero, one_mul]
      linarith
    have hpow : phi ^ (16 : ℤ) ≤ phi ^ (-(4 * k)) := zpow_le_zpow_right₀ one_lt_phi.le (by omega)
    have h16 : (1296 : ℝ) < phi ^ (16 : ℤ) := by simpa using hphi16_ge
    have hrat : emb1 y ≤ 20 * emb2 y := by
      have h20 : Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) =
          20 * (Real.sqrt (qnorm z : ℝ) / (20 * Real.sqrt (qnorm d : ℝ))) := by ring
      linarith
    have h1296 : 1296 * emb2 y < phi ^ (-(4 * k)) * emb2 y :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le h16 hpow) htp.emb2_pos
    linarith [htp.emb2_pos]
  · -- Show k ≤ 3 (since emb2 y ≤ 40 * emb1 y and phi^12 > 216 > 40)
    by_contra hlt
    push Not at hlt
    have hk_ge : 4 ≤ k := by omega
    have he1 : emb1 (epsZpow k * y) = phi ^ (2 * k) * emb1 y := by rw [emb1_mul, emb1_epsZpow]
    have he2 : emb2 (epsZpow k * y) = phi ^ (-(2 * k)) * emb2 y := by rw [emb2_mul, emb2_epsZpow]
    have hlt4 : emb1 (epsZpow k * y) < phi ^ 4 * emb2 (epsZpow k * y) := hk.2.2
    rw [he1, he2] at hlt4
    have hpos : 0 < phi ^ (2 * k) := zpow_pos phi_pos _
    have h2 := mul_lt_mul_of_pos_left hlt4 hpos
    have hc1 : phi ^ (2 * k) * (phi ^ (2 * k) * emb1 y) = phi ^ (4 * k) * emb1 y := by
      rw [← mul_assoc, ← zpow_add₀ phi_pos.ne']; congr 2; ring
    have hc2 : phi ^ (2 * k) * (phi ^ 4 * (phi ^ (-(2 * k)) * emb2 y)) = phi ^ 4 * emb2 y := by
      have : phi ^ (2 * k) * phi ^ (-(2 * k)) = 1 := by
        rw [← zpow_add₀ phi_pos.ne', add_neg_cancel, zpow_zero]
      calc phi ^ (2 * k) * (phi ^ 4 * (phi ^ (-(2 * k)) * emb2 y))
          = (phi ^ (2 * k) * phi ^ (-(2 * k))) * (phi ^ 4 * emb2 y) := by ring
        _ = phi ^ 4 * emb2 y := by rw [this, one_mul]
    rw [hc1, hc2] at h2
    have hpow : phi ^ (4 : ℤ) * phi ^ (12 : ℤ) ≤ phi ^ (4 * k) := by
      rw [← zpow_add₀ phi_pos.ne']
      exact zpow_le_zpow_right₀ one_lt_phi.le (by omega)
    have h12 : (216 : ℝ) < phi ^ (12 : ℤ) := by simpa using hphi12_ge
    have h4 : (phi ^ 4 : ℝ) = phi ^ (4 : ℤ) := by norm_cast
    have hrat : emb2 y ≤ 40 * emb1 y := by
      have h40 : 2 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) =
          40 * (Real.sqrt (qnorm z : ℝ) / (20 * Real.sqrt (qnorm d : ℝ))) := by ring
      linarith
    have hle1 : phi ^ 4 * phi ^ (12 : ℤ) * emb1 y ≤ phi ^ (4 * k) * emb1 y := by
      rw [h4]; exact mul_le_mul_of_nonneg_right hpow htp.emb1_pos.le
    have hp4pos : 0 < phi ^ 4 := pow_pos phi_pos 4
    have hlt_final : phi ^ (12 : ℤ) * emb1 y < emb2 y := by nlinarith
    have h216 : 216 * emb1 y < phi ^ (12 : ℤ) * emb1 y :=
      mul_lt_mul_of_pos_right h12 htp.emb1_pos
    linarith [htp.emb1_pos]

/-! ### Section 3: Order convexity and 2D slice exponential sum bounds -/

lemma mul_mem_primeBox_re_convex {z m : QGold} {b a1 a2 a3 : ℤ}
    (h1 : m * ⟨a1, b⟩ ∈ primeBox z) (h3 : m * ⟨a3, b⟩ ∈ primeBox z)
    (ha1 : a1 ≤ a2) (ha2 : a2 ≤ a3) : m * ⟨a2, b⟩ ∈ primeBox z := by
  rcases mem_primeBox.mp h1 with ⟨h1r1, h1r2, h1i1, h1i2⟩
  rcases mem_primeBox.mp h3 with ⟨h3r1, h3r2, h3i1, h3i2⟩
  rw [mem_primeBox]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul] at h1r1 h1r2 h1i1 h1i2 h3r1 h3r2 h3i1 h3i2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_total 0 m.re with hm | hm <;> nlinarith
  · rcases le_total 0 m.re with hm | hm <;> nlinarith
  · rcases le_total 0 m.im with hm | hm <;> nlinarith
  · rcases le_total 0 m.im with hm | hm <;> nlinarith

lemma mul_mem_primeBox_im_convex {z m : QGold} {a b1 b2 b3 : ℤ}
    (h1 : m * ⟨a, b1⟩ ∈ primeBox z) (h3 : m * ⟨a, b3⟩ ∈ primeBox z)
    (hb1 : b1 ≤ b2) (hb2 : b2 ≤ b3) : m * ⟨a, b2⟩ ∈ primeBox z := by
  rcases mem_primeBox.mp h1 with ⟨h1r1, h1r2, h1i1, h1i2⟩
  rcases mem_primeBox.mp h3 with ⟨h3r1, h3r2, h3i1, h3i2⟩
  rw [mem_primeBox]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul] at h1r1 h1r2 h1i1 h1i2 h3r1 h3r2 h3i1 h3i2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_total 0 m.im with hm | hm <;> nlinarith
  · rcases le_total 0 m.im with hm | hm <;> nlinarith
  · rcases le_total 0 (m.re + m.im) with hm | hm <;> nlinarith
  · rcases le_total 0 (m.re + m.im) with hm | hm <;> nlinarith

lemma qnorm_re_mono_of_isTP {b a1 a2 : ℤ} (h1 : IsTP ⟨a1, b⟩) (ha : a1 ≤ a2) :
    qnorm ⟨a1, b⟩ ≤ qnorm ⟨a2, b⟩ := by
  have he1 : emb1 ⟨a1, b⟩ ≤ emb1 ⟨a2, b⟩ := by
    simp only [emb1]; have : (a1 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast ha
    linarith
  have he2 : emb2 ⟨a1, b⟩ ≤ emb2 ⟨a2, b⟩ := by
    simp only [emb2]; have : (a1 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast ha
    linarith
  have h2tp : IsTP ⟨a2, b⟩ := by
    rw [isTP_iff_emb]; exact ⟨lt_of_lt_of_le h1.emb1_pos he1, lt_of_lt_of_le h1.emb2_pos he2⟩
  have hmul : (qnorm ⟨a1, b⟩ : ℝ) ≤ (qnorm ⟨a2, b⟩ : ℝ) := by
    rw [h1.norm_eq_qnorm, h2tp.norm_eq_qnorm]
    exact mul_le_mul he1 he2 h1.emb2_pos.le (lt_of_lt_of_le h1.emb1_pos he1).le
  exact_mod_cast hmul

lemma norm_sum_e2_mul_of_re_convex {S : Finset QGold} {H0 : ℕ}
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hconv : ∀ b a1 a3 a2 : ℤ,
      (⟨a1, b⟩ : QGold) ∈ S → (⟨a3, b⟩ : QGold) ∈ S → a1 ≤ a2 → a2 ≤ a3 → (⟨a2, b⟩ : QGold) ∈ S)
    (t1 t2 : ℝ) (w : QGold) :
    ‖∑ y ∈ S, e2 t1 t2 (w * y)‖ ≤
      (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by
  set I := Finset.Icc (-(H0 : ℤ)) (H0 : ℤ)
  have hI_card : (I.card : ℝ) = 2 * (H0 : ℝ) + 1 := by
    dsimp [I]; rw [Int.card_Icc]
    have : ((H0 : ℤ) + 1 - -(H0 : ℤ)).toNat = 2 * H0 + 1 := by omega
    rw [this]; push_cast; ring
  have hrew : ∑ y ∈ S, e2 t1 t2 (w * y) =
      ∑ b ∈ I, e1 (freq2 t1 t2 w * (b : ℝ)) *
        ∑ a ∈ I.filter (fun a => (⟨a, b⟩ : QGold) ∈ S), e1 (freq1 t1 t2 w * (a : ℝ)) := by
    have hrect : ∑ y ∈ S, e2 t1 t2 (w * y) =
        ∑ y ∈ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ),
          if y ∈ S then e2 t1 t2 (w * y) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun hy => ⟨hsub hy, hy⟩, fun h => h.2⟩
    rw [hrect]
    unfold rectBox
    rw [Finset.sum_image]
    · rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · rw [e2_mul_eq]; ring
      · simp
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  rw [hrew]
  calc ‖∑ b ∈ I, e1 (freq2 t1 t2 w * (b : ℝ)) *
          ∑ a ∈ I.filter (fun a => (⟨a, b⟩ : QGold) ∈ S), e1 (freq1 t1 t2 w * (a : ℝ))‖
      ≤ ∑ b ∈ I, ‖e1 (freq2 t1 t2 w * (b : ℝ)) *
          ∑ a ∈ I.filter (fun a => (⟨a, b⟩ : QGold) ∈ S), e1 (freq1 t1 t2 w * (a : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _b ∈ I, geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul, norm_e1, one_mul]
        set Sb := I.filter (fun a => (⟨a, b⟩ : QGold) ∈ S)
        have hSb_conv : ∀ a1 ∈ Sb, ∀ a3 ∈ Sb, ∀ a2 : ℤ, a1 ≤ a2 → a2 ≤ a3 → a2 ∈ Sb := by
          intro a1 ha1 a3 ha3 a2 hle1 hle2
          rcases Finset.mem_filter.mp ha1 with ⟨h1I, h1S⟩
          rcases Finset.mem_filter.mp ha3 with ⟨h3I, h3S⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1I).1.trans hle1,
            hle2.trans (Finset.mem_Icc.mp h3I).2⟩, hconv b a1 a3 a2 h1S h3S hle1 hle2⟩
        rcases finset_int_eq_Icc_of_convex Sb hSb_conv with hemp | ⟨L, R, hLR⟩
        · rw [hemp, Finset.sum_empty, norm_zero]
          exact geomCap_nonneg (by positivity) _
        · rw [hLR]
          have hcard_le : ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 := by
            rw [← hLR, ← hI_card]
            exact_mod_cast Finset.card_filter_le I _
          exact norm_sum_Icc_e1_le (freq1 t1 t2 w) L R hcard_le
    _ = (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by
        rw [Finset.sum_const, nsmul_eq_mul, hI_card]

lemma norm_sum_e2_mul_of_im_convex {S : Finset QGold} {H0 : ℕ}
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hconv : ∀ a b1 b3 b2 : ℤ,
      (⟨a, b1⟩ : QGold) ∈ S → (⟨a, b3⟩ : QGold) ∈ S → b1 ≤ b2 → b2 ≤ b3 → (⟨a, b2⟩ : QGold) ∈ S)
    (t1 t2 : ℝ) (w : QGold) :
    ‖∑ y ∈ S, e2 t1 t2 (w * y)‖ ≤
      (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by
  set I := Finset.Icc (-(H0 : ℤ)) (H0 : ℤ)
  have hI_card : (I.card : ℝ) = 2 * (H0 : ℝ) + 1 := by
    dsimp [I]; rw [Int.card_Icc]
    have : ((H0 : ℤ) + 1 - -(H0 : ℤ)).toNat = 2 * H0 + 1 := by omega
    rw [this]; push_cast; ring
  have hrew : ∑ y ∈ S, e2 t1 t2 (w * y) =
      ∑ a ∈ I, e1 (freq1 t1 t2 w * (a : ℝ)) *
        ∑ b ∈ I.filter (fun b => (⟨a, b⟩ : QGold) ∈ S), e1 (freq2 t1 t2 w * (b : ℝ)) := by
    have hrect : ∑ y ∈ S, e2 t1 t2 (w * y) =
        ∑ y ∈ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ),
          if y ∈ S then e2 t1 t2 (w * y) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun hy => ⟨hsub hy, hy⟩, fun h => h.2⟩
    rw [hrect]
    unfold rectBox
    rw [Finset.sum_image]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [e2_mul_eq]
      · simp
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  rw [hrew]
  calc ‖∑ a ∈ I, e1 (freq1 t1 t2 w * (a : ℝ)) *
          ∑ b ∈ I.filter (fun b => (⟨a, b⟩ : QGold) ∈ S), e1 (freq2 t1 t2 w * (b : ℝ))‖
      ≤ ∑ a ∈ I, ‖e1 (freq1 t1 t2 w * (a : ℝ)) *
          ∑ b ∈ I.filter (fun b => (⟨a, b⟩ : QGold) ∈ S), e1 (freq2 t1 t2 w * (b : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ I, geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, norm_e1, one_mul]
        set Sa := I.filter (fun b => (⟨a, b⟩ : QGold) ∈ S)
        have hSa_conv : ∀ b1 ∈ Sa, ∀ b3 ∈ Sa, ∀ b2 : ℤ, b1 ≤ b2 → b2 ≤ b3 → b2 ∈ Sa := by
          intro b1 hb1 b3 hb3 b2 hle1 hle2
          rcases Finset.mem_filter.mp hb1 with ⟨h1I, h1S⟩
          rcases Finset.mem_filter.mp hb3 with ⟨h3I, h3S⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1I).1.trans hle1,
            hle2.trans (Finset.mem_Icc.mp h3I).2⟩, hconv a b1 b3 b2 h1S h3S hle1 hle2⟩
        rcases finset_int_eq_Icc_of_convex Sa hSa_conv with hemp | ⟨L, R, hLR⟩
        · rw [hemp, Finset.sum_empty, norm_zero]
          exact geomCap_nonneg (by positivity) _
        · rw [hLR]
          have hcard_le : ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 := by
            rw [← hLR, ← hI_card]
            exact_mod_cast Finset.card_filter_le I _
          exact norm_sum_Icc_e1_le (freq2 t1 t2 w) L R hcard_le
    _ = (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by
        rw [Finset.sum_const, nsmul_eq_mul, hI_card]

lemma norm_sum_log_e2_mul_of_re_convex {S : Finset QGold} {H0 : ℕ} {Mlog : ℝ} (hMlog : 0 ≤ Mlog)
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hTP : ∀ y ∈ S, IsTP y)
    (hlog_le : ∀ y ∈ S, Real.log (qnorm y : ℝ) ≤ Mlog)
    (hconv : ∀ b a1 a3 a2 : ℤ,
      (⟨a1, b⟩ : QGold) ∈ S → (⟨a3, b⟩ : QGold) ∈ S → a1 ≤ a2 → a2 ≤ a3 → (⟨a2, b⟩ : QGold) ∈ S)
    (t1 t2 : ℝ) (w : QGold) :
    ‖∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y)‖ ≤
      3 * Mlog * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by
  set I := Finset.Icc (-(H0 : ℤ)) (H0 : ℤ)
  have hI_card : (I.card : ℝ) = 2 * (H0 : ℝ) + 1 := by
    dsimp [I]; rw [Int.card_Icc]
    have : ((H0 : ℤ) + 1 - -(H0 : ℤ)).toNat = 2 * H0 + 1 := by omega
    rw [this]; push_cast; ring
  have hrew : ∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y) =
      ∑ b ∈ I, e1 (freq2 t1 t2 w * (b : ℝ)) *
        ∑ a ∈ I.filter (fun a => (⟨a, b⟩ : QGold) ∈ S),
          (Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ) : ℂ) * e1 (freq1 t1 t2 w * (a : ℝ)) := by
    have hrect : ∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y) =
        ∑ y ∈ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ),
          if y ∈ S then (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun hy => ⟨hsub hy, hy⟩, fun h => h.2⟩
    rw [hrect]
    unfold rectBox
    rw [Finset.sum_image]
    · rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · rw [e2_mul_eq]; ring
      · simp
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  rw [hrew]
  calc ‖∑ b ∈ I, e1 (freq2 t1 t2 w * (b : ℝ)) *
          ∑ a ∈ I.filter (fun a => (⟨a, b⟩ : QGold) ∈ S),
            (Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ) : ℂ) * e1 (freq1 t1 t2 w * (a : ℝ))‖
      ≤ ∑ b ∈ I, ‖e1 (freq2 t1 t2 w * (b : ℝ)) *
          ∑ a ∈ I.filter (fun a => (⟨a, b⟩ : QGold) ∈ S),
            (Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ) : ℂ) * e1 (freq1 t1 t2 w * (a : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _b ∈ I, (3 * Mlog * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul, norm_e1, one_mul]
        set Sb := I.filter (fun a => (⟨a, b⟩ : QGold) ∈ S)
        have hSb_conv : ∀ a1 ∈ Sb, ∀ a3 ∈ Sb, ∀ a2 : ℤ, a1 ≤ a2 → a2 ≤ a3 → a2 ∈ Sb := by
          intro a1 ha1 a3 ha3 a2 hle1 hle2
          rcases Finset.mem_filter.mp ha1 with ⟨h1I, h1S⟩
          rcases Finset.mem_filter.mp ha3 with ⟨h3I, h3S⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1I).1.trans hle1,
            hle2.trans (Finset.mem_Icc.mp h3I).2⟩, hconv b a1 a3 a2 h1S h3S hle1 hle2⟩
        rcases finset_int_eq_Icc_of_convex Sb hSb_conv with hemp | ⟨L, R, hLR⟩
        · rw [hemp, Finset.sum_empty, norm_zero]
          exact mul_nonneg (by positivity) (geomCap_nonneg (by positivity) _)
        · by_cases hleLR : L ≤ R
          · rw [hLR]
            set Bcap := geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w)
            have hBnn : 0 ≤ Bcap := geomCap_nonneg (by positivity) _
            have hpart : ∀ m ∈ Finset.Icc L R,
                ‖∑ a ∈ Finset.Icc L m, e1 (freq1 t1 t2 w * (a : ℝ))‖ ≤ Bcap := by
              intro m hm
              have hcard_le : ((Finset.Icc L m).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 := by
                have hsubm : Finset.Icc L m ⊆ Sb := by
                  rw [hLR]; exact Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hm).2
                have h1 : (Finset.Icc L m).card ≤ I.card :=
                  (Finset.card_le_card hsubm).trans (Finset.card_filter_le I _)
                rw [← hI_card]; exact_mod_cast h1
              exact norm_sum_Icc_e1_le (freq1 t1 t2 w) L m hcard_le
            have habel := norm_sum_Icc_abel_tv L R hleLR
              (fun a => Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ))
              (fun a => e1 (freq1 t1 t2 w * (a : ℝ))) hBnn hpart
            have hmemS : ∀ a ∈ Finset.Icc L R, (⟨a, b⟩ : QGold) ∈ S := by
              intro a ha
              have ha' : a ∈ Sb := by rw [hLR]; exact ha
              exact (Finset.mem_filter.mp ha').2
            have htv : |Real.log (qnorm (⟨R, b⟩ : QGold) : ℝ)| +
                ∑ a ∈ Finset.Ico L R,
                  |Real.log (qnorm (⟨a + 1, b⟩ : QGold) : ℝ) -
                   Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ)| ≤ 3 * Mlog := by
              refine tv_unimodal_le (m0 := R + 1) hleLR ?_ ?_ ?_ ?_
              · intro a ha
                have haS := hmemS a ha
                have hpos : 1 ≤ qnorm (⟨a, b⟩ : QGold) := (qnorm_pos_iff _).mpr (hTP _ haS).ne_zero
                exact Real.log_nonneg (by exact_mod_cast hpos)
              · intro a ha
                exact hlog_le _ (hmemS a ha)
              · intro a ha _
                have haS := hmemS a (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.le⟩)
                have htp_a := hTP _ haS
                have hmono := qnorm_re_mono_of_isTP htp_a (by omega : a ≤ a + 1)
                exact Real.log_le_log (by exact_mod_cast (qnorm_pos_iff _).mpr htp_a.ne_zero)
                  (by exact_mod_cast hmono)
              · intro a ha hge
                have := (Finset.mem_Ico.mp ha).2; omega
            calc ‖∑ a ∈ Finset.Icc L R,
                    (Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ) : ℂ) * e1 (freq1 t1 t2 w * (a : ℝ))‖
                ≤ (|Real.log (qnorm (⟨R, b⟩ : QGold) : ℝ)| +
                    ∑ a ∈ Finset.Ico L R,
                      |Real.log (qnorm (⟨a + 1, b⟩ : QGold) : ℝ) -
                       Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ)|) * Bcap := habel
              _ ≤ (3 * Mlog) * Bcap := mul_le_mul_of_nonneg_right htv hBnn
          · rw [hLR, Finset.Icc_eq_empty hleLR, Finset.sum_empty, norm_zero]
            exact mul_nonneg (by positivity) (geomCap_nonneg (by positivity) _)
    _ = 3 * Mlog * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by
        rw [Finset.sum_const, nsmul_eq_mul, hI_card]; ring

lemma norm_sum_log_e2_mul_of_im_convex {S : Finset QGold} {H0 : ℕ} {Mlog : ℝ} (hMlog : 0 ≤ Mlog)
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hTP : ∀ y ∈ S, IsTP y)
    (hlog_le : ∀ y ∈ S, Real.log (qnorm y : ℝ) ≤ Mlog)
    (hconv : ∀ a b1 b3 b2 : ℤ,
      (⟨a, b1⟩ : QGold) ∈ S → (⟨a, b3⟩ : QGold) ∈ S → b1 ≤ b2 → b2 ≤ b3 → (⟨a, b2⟩ : QGold) ∈ S)
    (t1 t2 : ℝ) (w : QGold) :
    ‖∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y)‖ ≤
      3 * Mlog * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by
  set I := Finset.Icc (-(H0 : ℤ)) (H0 : ℤ)
  have hI_card : (I.card : ℝ) = 2 * (H0 : ℝ) + 1 := by
    dsimp [I]; rw [Int.card_Icc]
    have : ((H0 : ℤ) + 1 - -(H0 : ℤ)).toNat = 2 * H0 + 1 := by omega
    rw [this]; push_cast; ring
  have hrew : ∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y) =
      ∑ a ∈ I, e1 (freq1 t1 t2 w * (a : ℝ)) *
        ∑ b ∈ I.filter (fun b => (⟨a, b⟩ : QGold) ∈ S),
          (Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ) : ℂ) * e1 (freq2 t1 t2 w * (b : ℝ)) := by
    have hrect : ∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y) =
        ∑ y ∈ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ),
          if y ∈ S then (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun hy => ⟨hsub hy, hy⟩, fun h => h.2⟩
    rw [hrect]
    unfold rectBox
    rw [Finset.sum_image]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [e2_mul_eq]; ring
      · simp
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  rw [hrew]
  calc ‖∑ a ∈ I, e1 (freq1 t1 t2 w * (a : ℝ)) *
          ∑ b ∈ I.filter (fun b => (⟨a, b⟩ : QGold) ∈ S),
            (Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ) : ℂ) * e1 (freq2 t1 t2 w * (b : ℝ))‖
      ≤ ∑ a ∈ I, ‖e1 (freq1 t1 t2 w * (a : ℝ)) *
          ∑ b ∈ I.filter (fun b => (⟨a, b⟩ : QGold) ∈ S),
            (Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ) : ℂ) * e1 (freq2 t1 t2 w * (b : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ I, (3 * Mlog * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, norm_e1, one_mul]
        set Sa := I.filter (fun b => (⟨a, b⟩ : QGold) ∈ S)
        have hSa_conv : ∀ b1 ∈ Sa, ∀ b3 ∈ Sa, ∀ b2 : ℤ, b1 ≤ b2 → b2 ≤ b3 → b2 ∈ Sa := by
          intro b1 hb1 b3 hb3 b2 hle1 hle2
          rcases Finset.mem_filter.mp hb1 with ⟨h1I, h1S⟩
          rcases Finset.mem_filter.mp hb3 with ⟨h3I, h3S⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1I).1.trans hle1,
            hle2.trans (Finset.mem_Icc.mp h3I).2⟩, hconv a b1 b3 b2 h1S h3S hle1 hle2⟩
        rcases finset_int_eq_Icc_of_convex Sa hSa_conv with hemp | ⟨L, R, hLR⟩
        · rw [hemp, Finset.sum_empty, norm_zero]
          exact mul_nonneg (by positivity) (geomCap_nonneg (by positivity) _)
        · by_cases hleLR : L ≤ R
          · rw [hLR]
            set Bcap := geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w)
            have hBnn : 0 ≤ Bcap := geomCap_nonneg (by positivity) _
            have hpart : ∀ m ∈ Finset.Icc L R,
                ‖∑ b ∈ Finset.Icc L m, e1 (freq2 t1 t2 w * (b : ℝ))‖ ≤ Bcap := by
              intro m hm
              have hcard_le : ((Finset.Icc L m).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 := by
                have hsubm : Finset.Icc L m ⊆ Sa := by
                  rw [hLR]; exact Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hm).2
                have h1 : (Finset.Icc L m).card ≤ I.card :=
                  (Finset.card_le_card hsubm).trans (Finset.card_filter_le I _)
                rw [← hI_card]; exact_mod_cast h1
              exact norm_sum_Icc_e1_le (freq2 t1 t2 w) L m hcard_le
            have habel := norm_sum_Icc_abel_tv L R hleLR
              (fun b => Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ))
              (fun b => e1 (freq2 t1 t2 w * (b : ℝ))) hBnn hpart
            have hmemS : ∀ b ∈ Finset.Icc L R, (⟨a, b⟩ : QGold) ∈ S := by
              intro b hb
              have hb' : b ∈ Sa := by rw [hLR]; exact hb
              exact (Finset.mem_filter.mp hb').2
            have htv : |Real.log (qnorm (⟨a, R⟩ : QGold) : ℝ)| +
                ∑ b ∈ Finset.Ico L R,
                  |Real.log (qnorm (⟨a, b + 1⟩ : QGold) : ℝ) -
                   Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ)| ≤ 3 * Mlog := by
              refine tv_unimodal_le (m0 := a / 2) hleLR ?_ ?_ ?_ ?_
              · intro b hb
                have hbS := hmemS b hb
                have hpos : 1 ≤ qnorm (⟨a, b⟩ : QGold) := (qnorm_pos_iff _).mpr (hTP _ hbS).ne_zero
                exact Real.log_nonneg (by exact_mod_cast hpos)
              · intro b hb
                exact hlog_le _ (hmemS b hb)
              · intro b hb hlt
                have hbS := hmemS b (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hb).1, (Finset.mem_Ico.mp hb).2.le⟩)
                have hb1S := hmemS (b + 1) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hb).1; omega,
                  by have := (Finset.mem_Ico.mp hb).2; omega⟩)
                have htp0 := hTP _ hbS
                have htp1 := hTP _ hb1S
                have hle_norm : (qnorm (⟨a, b⟩ : QGold) : ℤ) ≤ (qnorm (⟨a, b + 1⟩ : QGold) : ℤ) := by
                  have hn0 : (qnorm (⟨a, b⟩ : QGold) : ℤ) = (⟨a, b⟩ : QGold).norm := by
                    dsimp [qnorm]; exact Int.natAbs_of_nonneg htp0.2.le
                  have hn1 : (qnorm (⟨a, b + 1⟩ : QGold) : ℤ) = (⟨a, b + 1⟩ : QGold).norm := by
                    dsimp [qnorm]; exact Int.natAbs_of_nonneg htp1.2.le
                  rw [hn0, hn1, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def]
                  simp only [one_mul]
                  have : 2 * b + 1 ≤ a := by omega
                  nlinarith
                exact Real.log_le_log (by exact_mod_cast (qnorm_pos_iff _).mpr htp0.ne_zero)
                  (by exact_mod_cast hle_norm)
              · intro b hb hge
                have hbS := hmemS b (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hb).1, (Finset.mem_Ico.mp hb).2.le⟩)
                have hb1S := hmemS (b + 1) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hb).1; omega,
                  by have := (Finset.mem_Ico.mp hb).2; omega⟩)
                have htp0 := hTP _ hbS
                have htp1 := hTP _ hb1S
                have hle_norm : (qnorm (⟨a, b + 1⟩ : QGold) : ℤ) ≤ (qnorm (⟨a, b⟩ : QGold) : ℤ) := by
                  have hn0 : (qnorm (⟨a, b⟩ : QGold) : ℤ) = (⟨a, b⟩ : QGold).norm := by
                    dsimp [qnorm]; exact Int.natAbs_of_nonneg htp0.2.le
                  have hn1 : (qnorm (⟨a, b + 1⟩ : QGold) : ℤ) = (⟨a, b + 1⟩ : QGold).norm := by
                    dsimp [qnorm]; exact Int.natAbs_of_nonneg htp1.2.le
                  rw [hn0, hn1, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def]
                  simp only [one_mul]
                  have : a ≤ 2 * b + 1 := by omega
                  nlinarith
                exact Real.log_le_log (by exact_mod_cast (qnorm_pos_iff _).mpr htp1.ne_zero)
                  (by exact_mod_cast hle_norm)
            calc ‖∑ b ∈ Finset.Icc L R,
                    (Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ) : ℂ) * e1 (freq2 t1 t2 w * (b : ℝ))‖
                ≤ (|Real.log (qnorm (⟨a, R⟩ : QGold) : ℝ)| +
                    ∑ b ∈ Finset.Ico L R,
                      |Real.log (qnorm (⟨a, b + 1⟩ : QGold) : ℝ) -
                       Real.log (qnorm (⟨a, b⟩ : QGold) : ℝ)|) * Bcap := habel
              _ ≤ (3 * Mlog) * Bcap := mul_le_mul_of_nonneg_right htv hBnn
          · rw [hLR, Finset.Icc_eq_empty hleLR, Finset.sum_empty, norm_zero]
            exact mul_nonneg (by positivity) (geomCap_nonneg (by positivity) _)
    _ = 3 * Mlog * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by
        rw [Finset.sum_const, nsmul_eq_mul, hI_card]; ring

/-! ### Section 4: Master 2D box sum of `geomCap` on minor arcs -/

lemma sum_rectBox_geomCap_freq1_1d {t1 t2 : ℝ} {q K : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hqK : q ≤ K) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |t1 - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (K : ℝ)))
    {H : ℝ} (hH : 0 ≤ H) (B : ℕ) :
    ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
      (2 * (B : ℝ) + 1) *
        (5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
         2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) +
         5 * H + 2 * (K : ℝ) * (Real.log (K : ℝ) + 1)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (hq.trans hqK)
  have happrox_sq : |t1 - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happrox.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hqle : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast hqK
    nlinarith
  set I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI_eq : I = Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ)) := by
    ext x; simp only [I, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hI_card : (I.card : ℝ) = 2 * (B : ℝ) + 1 := by
    dsimp [I]; rw [Int.card_Icc]
    have : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
    rw [this]; push_cast; ring
  have hrew : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) =
      ∑ w2 ∈ I, ∑ w1 ∈ I, geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ)) := by
    unfold rectBox
    rw [Finset.sum_image]
    · rw [Finset.sum_product_right]
      rfl
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  rw [hrew]
  have hlog_le : Real.log (q : ℝ) ≤ Real.log (K : ℝ) :=
    Real.log_le_log hqpos (by exact_mod_cast hqK)
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (hq.trans hqK))
  have hqleK : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast hqK
  have hline : ∀ w2 : ℤ,
      ∑ w1 ∈ I, geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ)) ≤
        5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
        2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) +
        5 * H + 2 * (K : ℝ) * (Real.log (K : ℝ) + 1) := by
    intro w2
    rw [hI_eq]
    have hv := vinogradov_1d_spacing hq hcop happrox_sq hH (-(B : ℤ)) (2 * B + 1) (t2 * (w2 : ℝ))
    have hcast : ((2 * B + 1 : ℕ) : ℝ) = 2 * (B : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hv
    have hexpand : ((2 * (B : ℝ) + 1) / (q : ℝ) + 1) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) =
        5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
        2 * (2 * (B : ℝ) + 1) * (Real.log (q : ℝ) + 1) +
        5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
      field_simp [hqpos.ne']; ring
    rw [hexpand] at hv
    have h1 : 2 * (2 * (B : ℝ) + 1) * (Real.log (q : ℝ) + 1) ≤
        2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) := by
      have : 0 ≤ 2 * (2 * (B : ℝ) + 1) := by positivity
      nlinarith
    have h2 : 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) ≤ 2 * (K : ℝ) * (Real.log (K : ℝ) + 1) := by
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      nlinarith
    linarith
  calc ∑ w2 ∈ I, ∑ w1 ∈ I, geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ))
      ≤ ∑ _w2 ∈ I, (5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
          2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) +
          5 * H + 2 * (K : ℝ) * (Real.log (K : ℝ) + 1)) :=
        Finset.sum_le_sum fun w2 _ => hline w2
    _ = (2 * (B : ℝ) + 1) * _ := by rw [Finset.sum_const, nsmul_eq_mul, hI_card]

lemma sum_rectBox_geomCap_freq1_1d_swap {t1 t2 : ℝ} {q K : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hqK : q ≤ K) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |t2 - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (K : ℝ)))
    {H : ℝ} (hH : 0 ≤ H) (B : ℕ) :
    ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
      (2 * (B : ℝ) + 1) *
        (5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
         2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) +
         5 * H + 2 * (K : ℝ) * (Real.log (K : ℝ) + 1)) := by
  have hsym : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) =
      ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t2 t1 w) := by
    refine Finset.sum_bij (fun w _ => (⟨w.im, w.re⟩ : QGold)) ?_ ?_ ?_ ?_
    · intro w hw
      rcases mem_rectBox.mp hw with ⟨h1, h2, h3, h4⟩
      exact mem_rectBox.mpr ⟨h3, h4, h1, h2⟩
    · intro w1 _ w2 _ heq
      ext
      · exact congrArg QuadraticAlgebra.im heq
      · exact congrArg QuadraticAlgebra.re heq
    · intro w hw
      rcases mem_rectBox.mp hw with ⟨h1, h2, h3, h4⟩
      exact ⟨⟨w.im, w.re⟩, mem_rectBox.mpr ⟨h3, h4, h1, h2⟩, by ext <;> rfl⟩
    · intro w _
      unfold freq1; congr 1; ring
  rw [hsym]
  exact sum_rectBox_geomCap_freq1_1d hq hqK hcop happrox hH B

/-- Unified minor-arc box bound for `∑_{w ∈ rectBox (-B) B (-B) B} geomCap H (freq1 t1 t2 w)`. -/
lemma minor_arc_box_geomCap_sum {t1 t2 : ℝ} (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1)
    (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1) {Q T K : ℕ} {δ : ℝ}
    (hminor : (t1, t2) ∉ majorUnion Q δ)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hK : 1 ≤ K) (hKδ : 1 / (K : ℝ) ≤ δ)
    (h4T2K : 4 * T ^ 2 ≤ K) (hT2K : T ^ 2 ≤ K)
    {H : ℝ} (hH : 0 ≤ H) (B : ℕ) :
    ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
      let S : ℝ := 2 * (B : ℝ) + 1
      let Λ : ℝ := Real.log (K : ℝ) + 1
      5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
      5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
      4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ := by
  rcases minor_arc_dirichlet ht10 ht11 ht20 ht21 hminor hK hKδ with
    ⟨q1, q2, a1, a2, hq1_1, hq1_K, hcop1, ha1, hq2_1, hq2_K, hcop2, ha2, hQlt⟩
  set S : ℝ := 2 * (B : ℝ) + 1
  set Λ : ℝ := Real.log (K : ℝ) + 1
  have hSnn : 0 ≤ S := by dsimp [S]; positivity
  have hΛnn : 0 ≤ Λ := by
    have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
    dsimp [Λ]; linarith
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  by_cases hcase : T < q1 ∨ T < q2
  · rcases hcase with hTq1 | hTq2
    · have hbd := sum_rectBox_geomCap_freq1_1d (t2 := t2) hq1_1 hq1_K hcop1 ha1 hH B
      have hq1_ge : (T : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hTq1.le
      have hdiv_le : 5 * S * H / (q1 : ℝ) ≤ 5 * S * H / (T : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hTpos hq1_ge
      have h1 : S * (5 * S * H / (q1 : ℝ) + 2 * S * Λ + 5 * H + 2 * (K : ℝ) * Λ) ≤
          5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ := by
        have hmul := mul_le_mul_of_nonneg_left hdiv_le hSnn
        have : S * (5 * S * H / (T : ℝ)) = 5 * S ^ 2 * H / (T : ℝ) := by ring
        nlinarith
      have hrest : 0 ≤ 5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
          4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ := by positivity
      change _ ≤ 5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
        5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
        4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ
      have hbd' : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
          S * (5 * S * H / (q1 : ℝ) + 2 * S * Λ + 5 * H + 2 * (K : ℝ) * Λ) := hbd
      linarith
    · have hbd := sum_rectBox_geomCap_freq1_1d_swap (t1 := t1) hq2_1 hq2_K hcop2 ha2 hH B
      have hq2_ge : (T : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast hTq2.le
      have hdiv_le : 5 * S * H / (q2 : ℝ) ≤ 5 * S * H / (T : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hTpos hq2_ge
      have h1 : S * (5 * S * H / (q2 : ℝ) + 2 * S * Λ + 5 * H + 2 * (K : ℝ) * Λ) ≤
          5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ := by
        have hmul := mul_le_mul_of_nonneg_left hdiv_le hSnn
        have : S * (5 * S * H / (T : ℝ)) = 5 * S ^ 2 * H / (T : ℝ) := by ring
        nlinarith
      have hrest : 0 ≤ 5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
          4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ := by positivity
      change _ ≤ 5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
        5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
        4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ
      have hbd' : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
          S * (5 * S * H / (q2 : ℝ) + 2 * S * Λ + 5 * H + 2 * (K : ℝ) * Λ) := hbd
      linarith
  · push Not at hcase
    rcases hcase with ⟨hq1T, hq2T⟩
    set g := Nat.gcd q1 q2
    set q := Nat.lcm q1 q2
    set q2' := q2 / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q2 (by omega)
    have hq2g : q2' * g = q2 := Nat.div_mul_cancel (Nat.gcd_dvd_right q1 q2)
    have hq_prod : q1 * q2' = q := by
      have hmul := Nat.gcd_mul_lcm q1 q2
      have h1 : g * (q1 * q2') = g * q := by
        calc g * (q1 * q2') = q1 * (q2' * g) := by ring
          _ = q1 * q2 := by rw [hq2g]
          _ = g * q := hmul.symm
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hq2'_le : q2' ≤ T := (Nat.div_le_self q2 g).trans hq2T
    have hq2'_pos : 1 ≤ q2' :=
      Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hq2g; omega
    have hq_le_T2 : q ≤ T ^ 2 := by
      rw [← hq_prod, sq]; exact Nat.mul_le_mul hq1T hq2'_le
    have h4qK : 4 * q ≤ K := (Nat.mul_le_mul_left 4 hq_le_T2).trans h4T2K
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hrew : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) =
        ∑ w1 ∈ Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ)),
          ∑ w2 ∈ Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ)),
            geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ)) := by
      unfold rectBox
      rw [Finset.sum_image]
      · rw [Finset.sum_product]
        have hI : Finset.Icc (-(B : ℤ)) (B : ℤ) =
            Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hI]; rfl
      · intro p1 _ p2 _ heq
        exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
    rw [hrew]
    have h2d := vinogradov_2d_crt_spacing hq1_1 hq2_1 hK hcop1 hcop2 ha1 ha2 h4qK hH
      (-(B : ℤ)) (-(B : ℤ)) (2 * B + 1) (2 * B + 1)
    have hcastS : ((2 * B + 1 : ℕ) : ℝ) = S := by dsimp [S]; push_cast; ring
    rw [hcastS] at h2d
    have hq1R : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_1
    have hq2'R : (0 : ℝ) < (q2' : ℝ) := by exact_mod_cast hq2'_pos
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hq_prodR : (q1 : ℝ) * (q2' : ℝ) = (q : ℝ) := by exact_mod_cast hq_prod
    have hlogq : Real.log (q : ℝ) + 1 ≤ Λ := by
      dsimp [Λ]
      have : Real.log (q : ℝ) ≤ Real.log (K : ℝ) :=
        Real.log_le_log hqR (by exact_mod_cast hq_le_T2.trans hT2K)
      linarith
    have hqQ : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQlt.le
    have hq1_lb : (Q : ℝ) / (T : ℝ) ≤ (q1 : ℝ) := by
      rw [div_le_iff₀ hTpos]
      have hq2'T : (q2' : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq2'_le
      nlinarith
    have hq2'_lb : (Q : ℝ) / (T : ℝ) ≤ (q2' : ℝ) := by
      rw [div_le_iff₀ hTpos]
      have hq1TR : (q1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq1T
      nlinarith
    have hstep1 : ((S / (q1 : ℝ) + 1) * (S / (q2' : ℝ) + 1)) * (5 * H + 2 * (q : ℝ) * Λ) =
        5 * S ^ 2 * H / (q : ℝ) + 5 * S * H / (q1 : ℝ) + 5 * S * H / (q2' : ℝ) + 5 * H +
        2 * S ^ 2 * Λ + 2 * S * (q2' : ℝ) * Λ + 2 * S * (q1 : ℝ) * Λ + 2 * (q : ℝ) * Λ := by
      field_simp [hq1R.ne', hq2'R.ne', hqR.ne']
      rw [← hq_prodR]; ring
    have hle_Λ : ((S / (q1 : ℝ) + 1) * (S / (q2' : ℝ) + 1)) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) ≤
        ((S / (q1 : ℝ) + 1) * (S / (q2' : ℝ) + 1)) * (5 * H + 2 * (q : ℝ) * Λ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlogq (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
      linarith only [hmul]
    have ht1 : 5 * S ^ 2 * H / (q : ℝ) ≤ 5 * S ^ 2 * H / (Q : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hQpos hqQ
    have ht2 : 5 * S * H / (q1 : ℝ) ≤ 5 * S * H * (T : ℝ) / (Q : ℝ) := by
      calc 5 * S * H / (q1 : ℝ) ≤ 5 * S * H / ((Q : ℝ) / (T : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hq1_lb
        _ = 5 * S * H * (T : ℝ) / (Q : ℝ) := by field_simp [hQpos.ne', hTpos.ne']
    have ht3 : 5 * S * H / (q2' : ℝ) ≤ 5 * S * H * (T : ℝ) / (Q : ℝ) := by
      calc 5 * S * H / (q2' : ℝ) ≤ 5 * S * H / ((Q : ℝ) / (T : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hq2'_lb
        _ = 5 * S * H * (T : ℝ) / (Q : ℝ) := by field_simp [hQpos.ne', hTpos.ne']
    have ht4 : 2 * S * (q2' : ℝ) * Λ + 2 * S * (q1 : ℝ) * Λ ≤ 4 * S * (T : ℝ) * Λ := by
      have h1 : (q1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq1T
      have h2 : (q2' : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq2'_le
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 h1) (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * S) hΛnn)
      linarith only [h3]
    have ht5 : 2 * (q : ℝ) * Λ ≤ 2 * (T : ℝ) ^ 2 * Λ := by
      have h1 : (q : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast hq_le_T2
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) hΛnn
      linarith only [h2]
    have hrest : 0 ≤ 5 * S ^ 2 * H / (T : ℝ) + 5 * S * H + 2 * S * (K : ℝ) * Λ := by positivity
    refine h2d.trans ?_
    change ((S / (q1 : ℝ) + 1) * (S / (q2' : ℝ) + 1)) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) ≤
      5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
      5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
      4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ
    have h55 : 5 * S * H * (T : ℝ) / (Q : ℝ) + 5 * S * H * (T : ℝ) / (Q : ℝ) =
        10 * S * H * (T : ℝ) / (Q : ℝ) := by ring
    linarith only [hle_Λ, hstep1, ht1, ht2, ht3, ht4, ht5, hrest, h55]

/-! ### Section 5: Asymptotic large-`N` parameter package -/

structure LargeNCond (N : ℕ) : Prop where
  hN_ge : 1000000 ≤ N
  hL_ge : (100 : ℝ) ≤ Real.log (N : ℝ)
  hL_rpow : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 300 : ℝ)

lemma exists_N_min_largeNCond : ∃ N_min : ℕ, 10000 ≤ N_min ∧ ∀ N : ℕ, N_min ≤ N → LargeNCond N := by
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 300)).bound
    (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at hlo
  rcases hlo with ⟨X0, hX0⟩
  set N_min : ℕ := max 1000000 (max (Nat.ceil X0) (Nat.ceil (Real.exp 100)))
  refine ⟨N_min, by omega, fun N hN => ?_⟩
  have hN1m : 1000000 ≤ N := (le_max_left _ _).trans hN
  have hNX0 : X0 ≤ (N : ℝ) := (Nat.le_ceil X0).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
  have hNexp : Real.exp 100 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hL100 : (100 : ℝ) ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 100) hNexp
    rwa [Real.log_exp] at this
  have hLr : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 300 : ℝ) := by
    have hb := hX0 (N : ℝ) hNX0
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)] at hb
    exact hb
  exact ⟨hN1m, hL100, hLr⟩

lemma LargeNCond.log_pow_le_rpow {N : ℕ} (h : LargeNCond N) (k : ℕ) :
    (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ ((k : ℝ) / 300) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by have := h.hN_ge; omega : 0 < N)
  have h1 : (Real.log (N : ℝ)) ^ k ≤ ((N : ℝ) ^ (1 / 300 : ℝ)) ^ k :=
    pow_le_pow_left₀ (by linarith [h.hL_ge]) h.hL_rpow k
  have h2 : ((N : ℝ) ^ (1 / 300 : ℝ)) ^ k = (N : ℝ) ^ ((k : ℝ) / 300) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1; ring
  linarith

lemma LargeNCond.rpow_le_rpow {N : ℕ} (h : LargeNCond N) {a b : ℝ} (hab : a ≤ b) :
    (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by have := h.hN_ge; omega : 1 ≤ N)) hab

lemma LargeNCond.log_pow_le_sqrt_rpow {N : ℕ} (h : LargeNCond N) {k : ℕ} (hk : k ≤ 50) :
    (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
  have h1 := h.log_pow_le_rpow k
  have h2 : (k : ℝ) / 300 ≤ 1 / 6 := by
    have : (k : ℝ) ≤ 50 := by exact_mod_cast hk
    linarith
  exact h1.trans (h.rpow_le_rpow h2)

lemma LargeNCond.log_pow_le_sqrt {N : ℕ} (h : LargeNCond N) {k : ℕ} (hk : k ≤ 150) :
    (Real.log (N : ℝ)) ^ k ≤ Real.sqrt (N : ℝ) := by
  have h1 := h.log_pow_le_rpow k
  have h2 : (k : ℝ) / 300 ≤ 1 / 2 := by
    have : (k : ℝ) ≤ 150 := by exact_mod_cast hk
    linarith
  have h3 := h1.trans (h.rpow_le_rpow h2)
  rwa [← Real.sqrt_eq_rpow] at h3

end QGold5Mitsui
