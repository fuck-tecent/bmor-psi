import Mathlib
import Conjectures.Cuts.Refute82904f2da4fcd91b9fbb1f81.Defs
import Conjectures.Cuts.Refute82904f2da4fcd91b9fbb1f81.Density
import Conjectures.Cuts.Refute82904f2da4fcd91b9fbb1f81.Fourier

/-!
Geometric sum decay, major-arc band lower bounds on ‖fc E k‖^2, fc D approximation on
bands S_{q,a} (q in {3, 5, 7, 15}), and final refutation of L-triangle-log-saving-la5.
-/

noncomputable section
namespace RefuteLa5

open Filter Finset Real Complex
open scoped Topology Classical

lemma norm_eC_sub_one_le (t : ℝ) : ‖eC t - 1‖ ≤ 2 * Real.pi * |t| := by
  have hhalf : eC t - 1 = eC (t / 2) * (eC (t / 2) - eC (-(t / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have h1' : t / 2 + t / 2 = t := by ring
    have h2' : t / 2 + -(t / 2) = 0 := by ring
    rw [h1', h2']
    simp [eC]
  rw [hhalf, norm_mul, eC_norm, one_mul]
  have hsin : eC (t / 2) - eC (-(t / 2)) = 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    unfold eC
    rw [Complex.ofReal_sin, Complex.sin]
    have h1' : 2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2' : 2 * Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ) = -(((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1', h2']
    have hI2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [hI2]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hle : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hle
  linarith

lemma norm_eC_sub_one_ge {t : ℝ} (ht : |t| ≤ 1 / 2) : 4 * |t| ≤ ‖eC t - 1‖ := by
  have hhalf : eC t - 1 = eC (t / 2) * (eC (t / 2) - eC (-(t / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have h1' : t / 2 + t / 2 = t := by ring
    have h2' : t / 2 + -(t / 2) = 0 := by ring
    rw [h1', h2']
    simp [eC]
  rw [hhalf, norm_mul, eC_norm, one_mul]
  have hsin : eC (t / 2) - eC (-(t / 2)) = 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    unfold eC
    rw [Complex.ofReal_sin, Complex.sin]
    have h1' : 2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2' : 2 * Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ) = -(((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1', h2']
    have hI2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [hI2]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hmul : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have harg : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin_ge := Real.mul_le_sin (by positivity) harg
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |t|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have habs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (by simpa [abs_of_nonneg h] using hsin_nn)]
      · rw [abs_of_neg h] at hsin_nn ⊢
        rw [show Real.pi * t = -(Real.pi * -t) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg hsin_nn]
    rw [habs]
    calc 2 * |t| = 2 / Real.pi * (Real.pi * |t|) := by field_simp [Real.pi_ne_zero]
      _ ≤ Real.sin (Real.pi * |t|) := hsin_ge
  linarith

lemma geom_dft_bound {Hval q a k : ℕ} (hH : 0 < Hval)
    (hd : 0 < |(k : ℝ) - (a : ℝ) * Hval / q|)
    (hdist : |(k : ℝ) - (a : ℝ) * Hval / q| ≤ (Hval : ℝ) / 2) :
    ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ ≤
      1 / (2 * |(k : ℝ) - (a : ℝ) * Hval / q|) := by
  let δ : ℝ := (k : ℝ) / Hval - (a : ℝ) / q
  have hH_pos : (0 : ℝ) < Hval := by exact_mod_cast hH
  have hδ_eq : |δ| = |(k : ℝ) - (a : ℝ) * Hval / q| / Hval := by
    dsimp only [δ]
    rw [show (k : ℝ) / Hval - (a : ℝ) / q = ((k : ℝ) - (a : ℝ) * Hval / q) / Hval by
      field_simp [hH_pos.ne']]
    rw [abs_div, abs_of_pos hH_pos]
  have hδ_pos : 0 < |δ| := by rw [hδ_eq]; positivity
  have hδ_le : |δ| ≤ 1 / 2 := by
    rw [hδ_eq, div_le_iff₀ hH_pos]; linarith
  have hden_ge : 4 * |δ| ≤ ‖eC δ - 1‖ := norm_eC_sub_one_ge hδ_le
  have hden_ne : eC δ - 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden_ge; linarith
  have hsum : (∑ x ∈ Finset.range Hval, eC (δ * x)) = (eC δ ^ Hval - 1) / (eC δ - 1) := by
    have hpow : ∀ x : ℕ, eC (δ * x) = (eC δ) ^ x := by
      intro x; rw [eC_pow]; congr 1; ring
    simp only [hpow]
    exact eq_div_of_mul_eq hden_ne (geom_sum_mul (eC δ) Hval)
  change ‖(∑ x ∈ Finset.range Hval, eC (δ * x)) / (Hval : ℂ)‖ ≤ _
  rw [hsum, norm_div, norm_div, Complex.norm_natCast]
  have hnum_le : ‖eC δ ^ Hval - 1‖ ≤ 2 := by
    calc ‖eC δ ^ Hval - 1‖ ≤ ‖eC δ ^ Hval‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, eC_norm, one_pow, norm_one]; norm_num
  calc ‖eC δ ^ Hval - 1‖ / ‖eC δ - 1‖ / (Hval : ℝ)
      ≤ 2 / (4 * |δ|) / (Hval : ℝ) := by gcongr
    _ = 1 / (2 * |(k : ℝ) - (a : ℝ) * Hval / q|) := by
        rw [hδ_eq]; field_simp [hH_pos.ne', hd.ne']; ring

lemma geom_dft_bound_wrapped {Hval q a k : ℕ} (hH : 0 < Hval) (hq : 0 < q) (ha : a < q)
    (hk : k < Hval)
    (hd : 0 < min (|(k : ℝ) - (a : ℝ) * Hval / q|) ((Hval : ℝ) - |(k : ℝ) - (a : ℝ) * Hval / q|)) :
    ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ ≤
      1 / (2 * min (|(k : ℝ) - (a : ℝ) * Hval / q|) ((Hval : ℝ) - |(k : ℝ) - (a : ℝ) * Hval / q|)) := by
  let t : ℝ := (k : ℝ) - (a : ℝ) * Hval / q
  let m : ℝ := min |t| ((Hval : ℝ) - |t|)
  have hH_pos : (0 : ℝ) < Hval := by exact_mod_cast hH
  have ht_lt : |t| < Hval := by
    rw [abs_lt]
    have hk' : (k : ℝ) < Hval := by exact_mod_cast hk
    have ha0 : (0 : ℝ) ≤ (a : ℝ) * Hval / q := by positivity
    have ha1 : (a : ℝ) * Hval / q < Hval := by
      have : (a : ℝ) < q := by exact_mod_cast ha
      rw [div_lt_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)]
      nlinarith
    constructor <;> dsimp only [t] <;> linarith
  by_cases hle : |t| ≤ (Hval : ℝ) / 2
  · have hm : m = |t| := min_eq_left (by linarith)
    change _ ≤ 1 / (2 * m)
    rw [hm]
    exact geom_dft_bound hH (by linarith [hm ▸ hd]) hle
  · push Not at hle
    have hm : m = (Hval : ℝ) - |t| := min_eq_right (by linarith)
    have hHmt_pos : 0 < (Hval : ℝ) - |t| := by linarith
    let δ : ℝ := (k : ℝ) / Hval - (a : ℝ) / q
    have hδ_eq : δ = t / Hval := by dsimp only [δ, t]; field_simp [hH_pos.ne']
    let s : ℤ := if 0 ≤ t then -1 else 1
    let δ' : ℝ := δ + (s : ℝ)
    have hδ'_abs : |δ'| = ((Hval : ℝ) - |t|) / Hval := by
      dsimp only [δ', s]
      split_ifs with h0
      · have habs : |t| = t := abs_of_nonneg h0
        have hneg : t / Hval + ((-1 : ℤ) : ℝ) < 0 := by
          push_cast
          have hdiv_lt : t / Hval < 1 := (div_lt_one hH_pos).mpr (by linarith)
          linarith
        rw [hδ_eq, abs_of_neg hneg, habs]
        push_cast; field_simp [hH_pos.ne']; ring
      · push Not at h0
        have habs : |t| = -t := abs_of_neg h0
        have hpos : 0 < t / Hval + ((1 : ℤ) : ℝ) := by
          push_cast
          have hdiv_gt : -(1 : ℝ) < t / Hval := by
            rw [lt_div_iff₀ hH_pos]; linarith
          linarith
        rw [hδ_eq, abs_of_pos hpos, habs]
        push_cast; field_simp [hH_pos.ne']; ring
    have heC_eq : eC δ = eC δ' := by
      dsimp only [δ']
      rw [eC_add, eC_int, mul_one]
    have hδ'_pos : 0 < |δ'| := by rw [hδ'_abs]; exact div_pos hHmt_pos hH_pos
    have hδ'_le : |δ'| ≤ 1 / 2 := by rw [hδ'_abs, div_le_iff₀ hH_pos]; linarith
    have hden_ge : 4 * |δ'| ≤ ‖eC δ - 1‖ := by rw [heC_eq]; exact norm_eC_sub_one_ge hδ'_le
    have hden_ne : eC δ - 1 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hden_ge; linarith
    have hsum : (∑ x ∈ Finset.range Hval, eC (δ * x)) = (eC δ ^ Hval - 1) / (eC δ - 1) := by
      have hpow : ∀ x : ℕ, eC (δ * x) = (eC δ) ^ x := fun x => by rw [eC_pow]; congr 1; ring
      simp only [hpow]
      exact eq_div_of_mul_eq hden_ne (geom_sum_mul (eC δ) Hval)
    change ‖(∑ x ∈ Finset.range Hval, eC (δ * x)) / (Hval : ℂ)‖ ≤ 1 / (2 * m)
    rw [hsum, norm_div, norm_div, Complex.norm_natCast]
    have hnum_le : ‖eC δ ^ Hval - 1‖ ≤ 2 := by
      calc ‖eC δ ^ Hval - 1‖ ≤ ‖eC δ ^ Hval‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, eC_norm, one_pow, norm_one]; norm_num
    calc ‖eC δ ^ Hval - 1‖ / ‖eC δ - 1‖ / (Hval : ℝ)
        ≤ 2 / (4 * |δ'|) / (Hval : ℝ) := by gcongr
      _ = 1 / (2 * m) := by
          rw [hδ'_abs, hm]
          field_simp [hH_pos.ne', hHmt_pos.ne']; ring

lemma inv_sq_sum_le {L K : ℕ} (hL : 2 ≤ L) :
    (∑ j ∈ Finset.Icc L K, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 1 / ((L - 1 : ℕ) : ℝ) := by
  by_cases hLK : K < L
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · push Not at hLK
    have htel : ∀ j ∈ Finset.Icc L K,
        (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := by
      intro j hj
      have hjL : 2 ≤ j := le_trans hL (Finset.mem_Icc.mp hj).1
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hj_pos : (0 : ℝ) < j := by positivity
      have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
        have : (2 : ℝ) ≤ j := by exact_mod_cast hjL
        linarith
      rw [hj1, div_sub_div _ _ hj1_pos.ne' hj_pos.ne', one_mul, mul_one,
        show (j : ℝ) - ((j : ℝ) - 1) = 1 by ring]
      rw [div_le_div_iff₀ (by positivity) (mul_pos hj1_pos hj_pos)]
      nlinarith
    have htele_eq : ∀ n : ℕ, L ≤ n →
        (∑ j ∈ Finset.Icc L n, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ))) =
          1 / ((L - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        simp only [Nat.add_sub_cancel]
        ring
    calc ∑ j ∈ Finset.Icc L K, (1 : ℝ) / (j : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.Icc L K, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) :=
          Finset.sum_le_sum htel
      _ = 1 / ((L - 1 : ℕ) : ℝ) - 1 / (K : ℝ) := htele_eq K hLK
      _ ≤ 1 / ((L - 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
          linarith

lemma single_tail_bound {Hval q a L : ℕ} (hq3 : 3 ≤ q) (ha : a ∈ unitsQ q)
    (hL : 2 ≤ L) (hHbig : 2 * q * (L + 2) ≤ Hval) :
    (∑ k ∈ (Finset.range Hval) \ band Hval q a L,
      ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ ^ 2) ≤
      1 / ((L - 1 : ℕ) : ℝ) := by
  have hq_pos : 0 < q := by omega
  have hH_pos : 0 < Hval := by nlinarith
  have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have ha_pos : 1 ≤ a := by
    have hcop := (Finset.mem_filter.mp ha).2
    by_contra h0; push Not at h0
    have : a = 0 := by omega
    subst this; rw [Nat.coprime_zero_left] at hcop; omega
  let c : ℝ := (a : ℝ) * Hval / q
  let mdist (k : ℕ) : ℝ := min |(k : ℝ) - c| ((Hval : ℝ) - |(k : ℝ) - c|)
  let jmap (k : ℕ) : ℕ := ⌊mdist k⌋₊
  have hc_lo : (L + 2 : ℝ) ≤ c := by
    dsimp only [c]
    rw [le_div_iff₀ (by exact_mod_cast hq_pos : (0 : ℝ) < q)]
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
    have h2 : ((L + 2) * q : ℝ) ≤ Hval := by exact_mod_cast show (L + 2) * q ≤ Hval by nlinarith
    nlinarith
  have hc_hi : c ≤ (Hval : ℝ) - (L + 2) := by
    dsimp only [c]
    have ha_le : (a : ℝ) ≤ (q : ℝ) - 1 := by
      have : a + 1 ≤ q := by omega
      have hR : ((a + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    have h2 : ((L + 2) * q : ℝ) ≤ Hval := by exact_mod_cast show (L + 2) * q ≤ Hval by nlinarith
    have hq_pos_R : (0 : ℝ) < q := by exact_mod_cast hq_pos
    rw [div_le_iff₀ hq_pos_R]
    nlinarith
  have hmdist_ge : ∀ k ∈ (Finset.range Hval) \ band Hval q a L, (L : ℝ) ≤ mdist k := by
    intro k hk
    have hk_s := Finset.mem_sdiff.mp hk
    have hk_lt : k < Hval := Finset.mem_range.mp hk_s.1
    have hgt : (L : ℝ) < |(k : ℝ) - c| := by
      by_contra hle; push Not at hle
      exact hk_s.2 (Finset.mem_filter.mpr ⟨hk_s.1, hle⟩)
    have hwrap : (L : ℝ) ≤ (Hval : ℝ) - |(k : ℝ) - c| := by
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hkH : (k : ℝ) ≤ (Hval : ℝ) := by exact_mod_cast hk_lt.le
      have : |(k : ℝ) - c| ≤ (Hval : ℝ) - (L + 2) := by
        rw [abs_le]; constructor <;> linarith
      linarith
    exact le_min hgt.le hwrap
  have hterm : ∀ k ∈ (Finset.range Hval) \ band Hval q a L,
      ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ ^ 2 ≤
        (1 : ℝ) / (4 * ((jmap k : ℕ) : ℝ) ^ 2) := by
    intro k hk
    have hklt : k < Hval := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
    have hmdL : (L : ℝ) ≤ mdist k := hmdist_ge k hk
    have hmd_pos : 0 < mdist k := lt_of_lt_of_le (by exact_mod_cast show 0 < L by omega) hmdL
    have hbnd := geom_dft_bound_wrapped hH_pos hq_pos ha_lt hklt hmd_pos
    have hj_le : ((jmap k : ℕ) : ℝ) ≤ mdist k := Nat.floor_le hmd_pos.le
    have hj_pos : (0 : ℝ) < (jmap k : ℕ) := by
      have : L ≤ jmap k := (Nat.le_floor_iff hmd_pos.le).mpr hmdL
      exact_mod_cast (show 0 < jmap k by omega)
    have h1 : 1 / (2 * mdist k) ≤ 1 / (2 * ((jmap k : ℕ) : ℝ)) := by gcongr
    have h2 := hbnd.trans h1
    have hsq := sq_le_sq' (by linarith [norm_nonneg ((∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ))]) h2
    convert hsq using 1
    ring
  have hfiber : ∀ j : ℕ, (((Finset.range Hval) \ band Hval q a L).filter fun k => jmap k = j).card ≤ 4 := by
    intro j
    let S := ((Finset.range Hval) \ band Hval q a L).filter fun k => jmap k = j
    let S1 : Finset ℕ := S.filter fun (k : ℕ) => c ≤ (k : ℝ) ∧ (k : ℝ) - c ≤ (Hval : ℝ) / 2
    let S2 : Finset ℕ := S.filter fun (k : ℕ) => (k : ℝ) < c ∧ c - (k : ℝ) ≤ (Hval : ℝ) / 2
    let S3 : Finset ℕ := S.filter fun (k : ℕ) => c ≤ (k : ℝ) ∧ (Hval : ℝ) / 2 < (k : ℝ) - c
    let S4 : Finset ℕ := S.filter fun (k : ℕ) => (k : ℝ) < c ∧ (Hval : ℝ) / 2 < c - (k : ℝ)
    have hcov : S ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
      intro k hk
      simp only [S1, S2, S3, S4, mem_union, mem_filter]
      by_cases h1 : c ≤ (k : ℝ)
      · by_cases h2 : (k : ℝ) - c ≤ (Hval : ℝ) / 2
        · left; left; left; exact ⟨hk, h1, h2⟩
        · left; right; exact ⟨hk, h1, lt_of_not_ge h2⟩
      · push Not at h1
        by_cases h2 : c - (k : ℝ) ≤ (Hval : ℝ) / 2
        · left; left; right; exact ⟨hk, h1, h2⟩
        · right; exact ⟨hk, h1, lt_of_not_ge h2⟩
    have hclose : ∀ x y : ℕ, (x : ℝ) - (y : ℝ) < 1 → (y : ℝ) - (x : ℝ) < 1 → x = y := by
      intro x y h1 h2
      have h1Z : (x : ℤ) - (y : ℤ) < 1 := by exact_mod_cast h1
      have h2Z : (y : ℤ) - (x : ℤ) < 1 := by exact_mod_cast h2
      omega
    have h1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      simp only [S1, S, mem_filter] at hx hy
      have hx_m : mdist x = (x : ℝ) - c := by
        dsimp only [mdist]; rw [abs_of_nonneg (by linarith [hx.2.1])]
        exact min_eq_left (by linarith [hx.2.2])
      have hy_m : mdist y = (y : ℝ) - c := by
        dsimp only [mdist]; rw [abs_of_nonneg (by linarith [hy.2.1])]
        exact min_eq_left (by linarith [hy.2.2])
      have hxj := (Nat.floor_eq_iff (by linarith [hx.2.1, hx_m] : 0 ≤ mdist x)).mp hx.1.2
      have hyj := (Nat.floor_eq_iff (by linarith [hy.2.1, hy_m] : 0 ≤ mdist y)).mp hy.1.2
      rw [hx_m] at hxj; rw [hy_m] at hyj
      exact hclose x y (by linarith) (by linarith)
    have h2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      simp only [S2, S, mem_filter] at hx hy
      have hx_m : mdist x = c - (x : ℝ) := by
        dsimp only [mdist]; rw [abs_of_neg (by linarith [hx.2.1]), neg_sub]
        exact min_eq_left (by linarith [hx.2.2])
      have hy_m : mdist y = c - (y : ℝ) := by
        dsimp only [mdist]; rw [abs_of_neg (by linarith [hy.2.1]), neg_sub]
        exact min_eq_left (by linarith [hy.2.2])
      have hxj := (Nat.floor_eq_iff (by linarith [hx.2.1, hx_m] : 0 ≤ mdist x)).mp hx.1.2
      have hyj := (Nat.floor_eq_iff (by linarith [hy.2.1, hy_m] : 0 ≤ mdist y)).mp hy.1.2
      rw [hx_m] at hxj; rw [hy_m] at hyj
      exact hclose x y (by linarith) (by linarith)
    have h3 : S3.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      simp only [S3, S, mem_filter] at hx hy
      have hx_m : mdist x = (Hval : ℝ) - ((x : ℝ) - c) := by
        dsimp only [mdist]; rw [abs_of_nonneg (by linarith [hx.2.1])]
        exact min_eq_right (by linarith [hx.2.2])
      have hy_m : mdist y = (Hval : ℝ) - ((y : ℝ) - c) := by
        dsimp only [mdist]; rw [abs_of_nonneg (by linarith [hy.2.1])]
        exact min_eq_right (by linarith [hy.2.2])
      have hxnn : 0 ≤ mdist x := by
        have := hmdist_ge x hx.1.1; linarith [show (0 : ℝ) ≤ L by positivity]
      have hynn : 0 ≤ mdist y := by
        have := hmdist_ge y hy.1.1; linarith [show (0 : ℝ) ≤ L by positivity]
      have hxj := (Nat.floor_eq_iff hxnn).mp hx.1.2
      have hyj := (Nat.floor_eq_iff hynn).mp hy.1.2
      rw [hx_m] at hxj; rw [hy_m] at hyj
      exact hclose x y (by linarith) (by linarith)
    have h4 : S4.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      simp only [S4, S, mem_filter] at hx hy
      have hx_m : mdist x = (Hval : ℝ) - (c - (x : ℝ)) := by
        dsimp only [mdist]; rw [abs_of_neg (by linarith [hx.2.1]), neg_sub]
        exact min_eq_right (by linarith [hx.2.2])
      have hy_m : mdist y = (Hval : ℝ) - (c - (y : ℝ)) := by
        dsimp only [mdist]; rw [abs_of_neg (by linarith [hy.2.1]), neg_sub]
        exact min_eq_right (by linarith [hy.2.2])
      have hxnn : 0 ≤ mdist x := by
        have := hmdist_ge x hx.1.1; linarith [show (0 : ℝ) ≤ L by positivity]
      have hynn : 0 ≤ mdist y := by
        have := hmdist_ge y hy.1.1; linarith [show (0 : ℝ) ≤ L by positivity]
      have hxj := (Nat.floor_eq_iff hxnn).mp hx.1.2
      have hyj := (Nat.floor_eq_iff hynn).mp hy.1.2
      rw [hx_m] at hxj; rw [hy_m] at hyj
      exact hclose x y (by linarith) (by linarith)
    calc S.card ≤ (S1 ∪ S2 ∪ S3 ∪ S4).card := Finset.card_le_card hcov
      _ ≤ S1.card + S2.card + S3.card + S4.card := by
          have := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
          have := Finset.card_union_le (S1 ∪ S2) S3
          have := Finset.card_union_le S1 S2
          omega
      _ ≤ 4 := by omega
  have hj_mem : ∀ k ∈ (Finset.range Hval) \ band Hval q a L, jmap k ∈ Finset.Icc L Hval := by
    intro k hk
    have hmdL := hmdist_ge k hk
    have hmd_pos : 0 ≤ mdist k := le_trans (by positivity) hmdL
    have hj_lo : L ≤ jmap k := (Nat.le_floor_iff hmd_pos).mpr hmdL
    have hj_hi : jmap k ≤ Hval := by
      apply Nat.floor_le_of_le
      have h1 : mdist k ≤ (Hval : ℝ) - |(k : ℝ) - c| := min_le_right _ _
      linarith [abs_nonneg ((k : ℝ) - c)]
    exact Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩
  calc ∑ k ∈ (Finset.range Hval) \ band Hval q a L,
        ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ ^ 2
      ≤ ∑ k ∈ (Finset.range Hval) \ band Hval q a L, (1 : ℝ) / (4 * ((jmap k : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.Icc L Hval,
          ∑ k ∈ ((Finset.range Hval) \ band Hval q a L).filter (fun k => jmap k = j),
            (1 : ℝ) / (4 * ((j : ℕ) : ℝ) ^ 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to hj_mem]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => by
          rw [(Finset.mem_filter.mp hk).2]
    _ ≤ ∑ j ∈ Finset.Icc L Hval, (1 : ℝ) / (j : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hf : ((((Finset.range Hval) \ band Hval q a L).filter (fun k => jmap k = j)).card : ℝ) ≤ 4 := by
          exact_mod_cast hfiber j
        have hnn : (0 : ℝ) ≤ 1 / (4 * (j : ℝ) ^ 2) := by positivity
        calc ((((Finset.range Hval) \ band Hval q a L).filter (fun k => jmap k = j)).card : ℝ) *
              (1 / (4 * (j : ℝ) ^ 2))
            ≤ 4 * (1 / (4 * (j : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hf hnn
          _ = 1 / (j : ℝ) ^ 2 := by ring
    _ ≤ 1 / ((L - 1 : ℕ) : ℝ) := inv_sq_sum_le hL

lemma ramQ_tail_bound {Hval q L : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hL : 2 ≤ L) (hHbig : 2 * q * (L + 2) ≤ Hval) :
    (∑ k ∈ (Finset.range Hval) \ bandQ Hval q L, ‖dft Hval (ramQ q Hval) k‖ ^ 2) ≤
      (q.totient : ℝ) ^ 2 / ((L - 1 : ℕ) : ℝ) := by
  have hterm : ∀ k ∈ (Finset.range Hval) \ bandQ Hval q L,
      ‖dft Hval (ramQ q Hval) k‖ ^ 2 ≤
        (q.totient : ℝ) * ∑ a ∈ unitsQ q,
          ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ ^ 2 := by
    intro k _
    have hdft_eq : dft Hval (ramQ q Hval) k =
        ∑ a ∈ unitsQ q, omegaQ q Hval a *
          ((∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)) := by
      unfold dft
      simp only [ramQ_eq_units_sum hq, Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_div]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, mul_div_assoc]
      apply congrArg (omegaQ q Hval a * ·)
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      apply congrArg (· / (Hval : ℂ))
      rw [← eC_add]; congr 1; ring
    rw [hdft_eq]
    have htri : ‖∑ a ∈ unitsQ q, omegaQ q Hval a *
          ((∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ))‖ ≤
        ∑ a ∈ unitsQ q,
          ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ := by
      calc ‖∑ a ∈ unitsQ q, omegaQ q Hval a *
            ((∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ))‖
          ≤ ∑ a ∈ unitsQ q, ‖omegaQ q Hval a *
              ((∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ a ∈ unitsQ q,
              ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ := by
            refine Finset.sum_congr rfl fun a _ => by rw [norm_mul, omegaQ_norm, one_mul]
    have hcs := sq_sum_le_card_mul_sum_sq (s := unitsQ q)
      (f := fun a => ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖)
    rw [card_unitsQ] at hcs
    exact (sq_le_sq' (by linarith [norm_nonneg (∑ a ∈ unitsQ q, omegaQ q Hval a *
      ((∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)))]) htri).trans hcs
  calc ∑ k ∈ (Finset.range Hval) \ bandQ Hval q L, ‖dft Hval (ramQ q Hval) k‖ ^ 2
      ≤ ∑ k ∈ (Finset.range Hval) \ bandQ Hval q L,
          (q.totient : ℝ) * ∑ a ∈ unitsQ q,
            ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (q.totient : ℝ) * ∑ a ∈ unitsQ q,
          ∑ k ∈ (Finset.range Hval) \ bandQ Hval q L,
            ‖(∑ x ∈ Finset.range Hval, eC (((k : ℝ) / Hval - (a : ℝ) / q) * x)) / (Hval : ℂ)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (q.totient : ℝ) * ∑ a ∈ unitsQ q, (1 / ((L - 1 : ℕ) : ℝ)) := by
        gcongr with a ha
        have hsub : (Finset.range Hval) \ bandQ Hval q L ⊆ (Finset.range Hval) \ band Hval q a L := by
          intro k hk
          have hks := Finset.mem_sdiff.mp hk
          refine Finset.mem_sdiff.mpr ⟨hks.1, fun hka => hks.2 ?_⟩
          exact Finset.mem_biUnion.mpr ⟨a, ha, hka⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans
          (single_tail_bound hq3 ha hL hHbig)
    _ = (q.totient : ℝ) ^ 2 / ((L - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, card_unitsQ, nsmul_eq_mul]; ring

lemma bandQ_fcE_lower {q M L : ℕ} (hq : q ∈ ({3, 5, 7, 15} : Finset ℕ))
    (hM : 26 ≤ M) (hL : 2 ≤ L) (hHbig : 2 * q * (L + 2) ≤ H M)
    (hEne : 0 < (Eset M).card)
    (hEbound : (H M : ℝ) / ((Eset M).card : ℝ) ≤ (M : ℝ))
    (hsmall : (q.totient : ℝ) ^ 2 * (M : ℝ) / ((L - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 10000)
    (hHrem : (q : ℝ) * (q.totient : ℝ) ^ 2 / (H M : ℝ) ≤ (q.totient : ℝ) / 1000) :
    ((99 : ℝ) / 100) ^ 2 / ((1001 : ℝ) / 1000 * (q.totient : ℝ)) ≤
      ∑ k ∈ bandQ (H M) q L, ‖fc (H M) (Eset M) k‖ ^ 2 := by
  have hq_odd : Odd q := by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  have hq3 : 3 ≤ q := by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  have hEsub : Eset M ⊆ Finset.range (H M) := Finset.filter_subset _ _
  have hpair := dft_pairing (H_pos M) hEsub (ramQ q (H M))
  have havg_norm : ‖(∑ x ∈ Eset M, ramQ q (H M) x) / ((Eset M).card : ℂ)‖ = 1 := by
    have hconst : ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ x ∈ Eset M, ramQ q (H M) x = s := by
      have hmf_cop : ∀ x ∈ Eset M, Nat.Coprime (nval M x) q := by
        intro x hx
        have hE := (Finset.mem_filter.mp hx).2.1
        have hmf_gt15 : 15 < (nval M x).minFac := by
          by_contra hle; push Not at hle
          have h1 : (nval M x).minFac ^ 7 ≤ 15 ^ 7 := Nat.pow_le_pow_left hle 7
          have h2 : 15 ^ 7 < Nval M := by
            rw [Nval_eq]
            have hpow : 2 ^ 28 ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h15 : 15 ^ 7 < 2 ^ 28 := by decide
            omega
          omega
        have hcop_prime : ∀ p : ℕ, p.Prime → p ≤ 15 → ¬ p ∣ nval M x := by
          intro p hp hple hdvd; have := Nat.minFac_le_of_dvd hp.two_le hdvd; omega
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (hcop_prime 3 (by decide) (by decide))).symm
        · exact ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (hcop_prime 5 (by decide) (by decide))).symm
        · exact ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (hcop_prime 7 (by decide) (by decide))).symm
        · exact Nat.Coprime.mul_right
            (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (hcop_prime 3 (by decide) (by decide))).symm)
            (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (hcop_prime 5 (by decide) (by decide))).symm)
      have hrew : ∀ x, ramQ q (H M) x = ∑ c ∈ unitsQ q, eC (-((c : ℝ) * (nval M x) / q)) := by
        intro x; unfold ramQ; refine Finset.sum_congr rfl fun c _ => by rw [nval_eq]; push_cast; rfl
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨-1, by norm_num, fun x hx => by rw [hrew, ram_prime_eq_neg_one (by decide) (hmf_cop x hx)]⟩
      · exact ⟨-1, by norm_num, fun x hx => by rw [hrew, ram_prime_eq_neg_one (by decide) (hmf_cop x hx)]⟩
      · exact ⟨-1, by norm_num, fun x hx => by rw [hrew, ram_prime_eq_neg_one (by decide) (hmf_cop x hx)]⟩
      · exact ⟨1, by norm_num, fun x hx => by rw [hrew]; simpa using ram_fifteen_eq_one (hmf_cop x hx)⟩
    obtain ⟨s, hs, hval⟩ := hconst
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hEneC : ((Eset M).card : ℂ) ≠ 0 := by exact_mod_cast hEne.ne'
    rw [mul_div_cancel_left₀ s hEneC, hs]
  have hBsub : bandQ (H M) q L ⊆ Finset.range (H M) := by
    intro k hk
    simp only [bandQ, band, mem_biUnion, mem_filter] at hk
    rcases hk with ⟨_, _, hk1, _⟩; exact hk1
  have hsplit : (∑ k ∈ Finset.range (H M), dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k) =
      (∑ k ∈ bandQ (H M) q L, dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k) +
      (∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L, dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k) := by
    rw [← Finset.sum_sdiff hBsub, add_comm]
  have htail_cs : ‖∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L,
      dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k‖ ≤ (1 : ℝ) / 100 := by
    have h1 : ‖∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L,
        dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k‖ ≤
        ∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L,
          ‖dft (H M) (ramQ q (H M)) k‖ * ‖fc (H M) (Eset M) k‖ := by
      calc _ ≤ ∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L,
            ‖dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k‖ := norm_sum_le _ _
        _ = _ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.range (H M)) \ bandQ (H M) q L)
      (fun k => ‖dft (H M) (ramQ q (H M)) k‖) (fun k => ‖fc (H M) (Eset M) k‖)
    have htail_r := ramQ_tail_bound hq_odd hq3 hL hHbig
    have htail_e : (∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L, ‖fc (H M) (Eset M) k‖ ^ 2) ≤ (M : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _).trans
        ((fc_parseval (H_pos M) hEsub hEne).le.trans hEbound)
    have hsq_le : (∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L,
        ‖dft (H M) (ramQ q (H M)) k‖ * ‖fc (H M) (Eset M) k‖) ^ 2 ≤ ((1 : ℝ) / 100) ^ 2 := by
      calc _ ≤ (∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L, ‖dft (H M) (ramQ q (H M)) k‖ ^ 2) *
              (∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L, ‖fc (H M) (Eset M) k‖ ^ 2) := hcs
        _ ≤ ((q.totient : ℝ) ^ 2 / ((L - 1 : ℕ) : ℝ)) * (M : ℝ) := by gcongr
        _ = (q.totient : ℝ) ^ 2 * (M : ℝ) / ((L - 1 : ℕ) : ℝ) := by ring
        _ ≤ 1 / 10000 := hsmall
        _ = ((1 : ℝ) / 100) ^ 2 := by norm_num
    have hnn : 0 ≤ ∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L,
        ‖dft (H M) (ramQ q (H M)) k‖ * ‖fc (H M) (Eset M) k‖ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h2 : ∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L,
        ‖dft (H M) (ramQ q (H M)) k‖ * ‖fc (H M) (Eset M) k‖ ≤ 1 / 100 := by nlinarith
    exact h1.trans h2
  have hband_ge : (99 : ℝ) / 100 ≤
      ∑ k ∈ bandQ (H M) q L, ‖dft (H M) (ramQ q (H M)) k‖ * ‖fc (H M) (Eset M) k‖ := by
    have htri : 1 ≤ ‖∑ k ∈ bandQ (H M) q L, dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k‖ +
        ‖∑ k ∈ (Finset.range (H M)) \ bandQ (H M) q L, dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k‖ := by
      rw [← havg_norm, ← hpair, hsplit]
      exact norm_add_le _ _
    have h1 : ‖∑ k ∈ bandQ (H M) q L, dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k‖ ≤
        ∑ k ∈ bandQ (H M) q L, ‖dft (H M) (ramQ q (H M)) k‖ * ‖fc (H M) (Eset M) k‖ := by
      calc _ ≤ ∑ k ∈ bandQ (H M) q L, ‖dft (H M) (ramQ q (H M)) k * fc (H M) (Eset M) k‖ :=
            norm_sum_le _ _
        _ = _ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    linarith
  have hcs_band := Finset.sum_mul_sq_le_sq_mul_sq (bandQ (H M) q L)
    (fun k => ‖dft (H M) (ramQ q (H M)) k‖) (fun k => ‖fc (H M) (Eset M) k‖)
  have hr_band_ub : (∑ k ∈ bandQ (H M) q L, ‖dft (H M) (ramQ q (H M)) k‖ ^ 2) ≤
      (1001 : ℝ) / 1000 * (q.totient : ℝ) := by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hBsub fun _ _ _ => sq_nonneg _).trans
      (ramQ_parseval_bound hq_odd (H_pos M))
    linarith
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [div_le_iff₀ (mul_pos (by norm_num) htot_pos)]
  calc ((99 : ℝ) / 100) ^ 2
      ≤ (∑ k ∈ bandQ (H M) q L, ‖dft (H M) (ramQ q (H M)) k‖ * ‖fc (H M) (Eset M) k‖) ^ 2 := by
        gcongr
    _ ≤ (∑ k ∈ bandQ (H M) q L, ‖dft (H M) (ramQ q (H M)) k‖ ^ 2) *
        (∑ k ∈ bandQ (H M) q L, ‖fc (H M) (Eset M) k‖ ^ 2) := hcs_band
    _ ≤ ((1001 : ℝ) / 1000 * (q.totient : ℝ)) *
        (∑ k ∈ bandQ (H M) q L, ‖fc (H M) (Eset M) k‖ ^ 2) := by gcongr
    _ = (∑ k ∈ bandQ (H M) q L, ‖fc (H M) (Eset M) k‖ ^ 2) *
        ((1001 : ℝ) / 1000 * (q.totient : ℝ)) := by ring

lemma fc_D_approx {q a M L k : ℕ} (hq : q ∈ ({3, 5, 7, 15} : Finset ℕ))
    (h12 : 12 ∣ M) (hM : 2000 ≤ M) (hk : k ∈ band (H M) q a L)
    (hLexp : 2 * Real.pi * (L : ℝ) / (2 : ℝ) ^ (M / 1000) ≤ (1 : ℝ) / 2000) :
    ‖fc (H M) (Dset M) k - gD q a‖ ≤ 1 / 400 := by
  have hD_card : (Dset M).card = M := by
    unfold Dset
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num : 2 ≤ 2)),
      Finset.card_range]
  have hfcD : fc (H M) (Dset M) k =
      (∑ j ∈ Finset.range M, eC (-((k : ℝ) * (2 ^ j : ℕ) / H M))) / (M : ℂ) := by
    rw [fc_eq_eC, hD_card]
    apply congrArg (· / (M : ℂ))
    unfold Dset
    rw [Finset.sum_image]
    intro i₁ _ i₂ _ heq
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq
  rw [hfcD, ← gD_periodic_avg hq h12 (by omega), ← sub_div, ← Finset.sum_sub_distrib, norm_div,
    Complex.norm_natCast]
  let t : ℕ := M / 1000
  have hsplit : (∑ j ∈ Finset.range M,
      (eC (-((k : ℝ) * (2 ^ j : ℕ) / H M)) - eC (-((a : ℝ) * (2 ^ j : ℕ) / q)))) =
      (∑ j ∈ Finset.range (M - t),
        (eC (-((k : ℝ) * (2 ^ j : ℕ) / H M)) - eC (-((a : ℝ) * (2 ^ j : ℕ) / q)))) +
      (∑ j ∈ Finset.Ico (M - t) M,
        (eC (-((k : ℝ) * (2 ^ j : ℕ) / H M)) - eC (-((a : ℝ) * (2 ^ j : ℕ) / q)))) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le M t)]
  have hk_dist : |(k : ℝ) - (a : ℝ) * H M / q| ≤ (L : ℝ) := (Finset.mem_filter.mp hk).2
  have hpart1 : ‖∑ j ∈ Finset.range (M - t),
      (eC (-((k : ℝ) * (2 ^ j : ℕ) / H M)) - eC (-((a : ℝ) * (2 ^ j : ℕ) / q)))‖ ≤
      (M : ℝ) * (2 * Real.pi * (L : ℝ) / (2 : ℝ) ^ t) := by
    calc _ ≤ ∑ j ∈ Finset.range (M - t),
          ‖eC (-((k : ℝ) * (2 ^ j : ℕ) / H M)) - eC (-((a : ℝ) * (2 ^ j : ℕ) / q))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (M - t), (2 * Real.pi * (L : ℝ) / (2 : ℝ) ^ t) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjlt : j < M - t := Finset.mem_range.mp hj
          have hfac : eC (-((k : ℝ) * (2 ^ j : ℕ) / H M)) - eC (-((a : ℝ) * (2 ^ j : ℕ) / q)) =
              eC (-((a : ℝ) * (2 ^ j : ℕ) / q)) *
                (eC (((a : ℝ) / q - (k : ℝ) / H M) * (2 ^ j : ℕ)) - 1) := by
            rw [mul_sub, mul_one, ← eC_add]; congr 2; ring
          rw [hfac, norm_mul, eC_norm, one_mul]
          have hb := norm_eC_sub_one_le (((a : ℝ) / q - (k : ℝ) / H M) * (2 ^ j : ℕ))
          have hH_pos : (0 : ℝ) < H M := H_real_pos M
          have hdiff : |(a : ℝ) / q - (k : ℝ) / H M| ≤ (L : ℝ) / (H M : ℝ) := by
            rw [show (a : ℝ) / q - (k : ℝ) / H M = -(((k : ℝ) - (a : ℝ) * H M / q) / H M) by
              field_simp [hH_pos.ne']; ring, abs_neg, abs_div, abs_of_pos hH_pos]
            gcongr
          have hpow_le : ((2 ^ j : ℕ) : ℝ) / (H M : ℝ) ≤ 1 / (2 : ℝ) ^ t := by
            have h1 : (2 : ℝ) ^ j * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ M := by
              rw [← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            rw [div_le_div_iff₀ hH_pos (by positivity)]
            unfold H; push_cast; linarith
          calc ‖eC (((a : ℝ) / q - (k : ℝ) / H M) * (2 ^ j : ℕ)) - 1‖
              ≤ 2 * Real.pi * |((a : ℝ) / q - (k : ℝ) / H M) * (2 ^ j : ℕ)| := hb
            _ = 2 * Real.pi * (|(a : ℝ) / q - (k : ℝ) / H M| * ((2 ^ j : ℕ) : ℝ)) := by
                rw [abs_mul, show |((2 ^ j : ℕ) : ℝ)| = ((2 ^ j : ℕ) : ℝ) from
                  abs_of_nonneg (Nat.cast_nonneg _)]
            _ ≤ 2 * Real.pi * (((L : ℝ) / (H M : ℝ)) * ((2 ^ j : ℕ) : ℝ)) := by gcongr
            _ = 2 * Real.pi * (L : ℝ) * (((2 ^ j : ℕ) : ℝ) / (H M : ℝ)) := by ring
            _ ≤ 2 * Real.pi * (L : ℝ) * (1 / (2 : ℝ) ^ t) := by gcongr
            _ = 2 * Real.pi * (L : ℝ) / (2 : ℝ) ^ t := by ring
      _ = ((M - t : ℕ) : ℝ) * (2 * Real.pi * (L : ℝ) / (2 : ℝ) ^ t) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (2 * Real.pi * (L : ℝ) / (2 : ℝ) ^ t) := by
          gcongr; exact_mod_cast Nat.sub_le M t
  have hpart2 : ‖∑ j ∈ Finset.Ico (M - t) M,
      (eC (-((k : ℝ) * (2 ^ j : ℕ) / H M)) - eC (-((a : ℝ) * (2 ^ j : ℕ) / q)))‖ ≤
      2 * (t : ℝ) := by
    calc _ ≤ ∑ j ∈ Finset.Ico (M - t) M,
          ‖eC (-((k : ℝ) * (2 ^ j : ℕ) / H M)) - eC (-((a : ℝ) * (2 ^ j : ℕ) / q))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico (M - t) M, (2 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc _ ≤ ‖eC (-((k : ℝ) * (2 ^ j : ℕ) / H M))‖ + ‖eC (-((a : ℝ) * (2 ^ j : ℕ) / q))‖ :=
                norm_sub_le _ _
            _ = 2 := by rw [eC_norm, eC_norm]; norm_num
      _ = 2 * (t : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, show M - (M - t) = t by omega, nsmul_eq_mul]; ring
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have ht_ub : 2 * (t : ℝ) / (M : ℝ) ≤ 1 / 500 := by
    rw [div_le_iff₀ hM_pos]
    have : (1000 * t : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.mul_div_le M 1000
    linarith
  rw [hsplit]
  calc ‖(∑ j ∈ Finset.range (M - t), _) + (∑ j ∈ Finset.Ico (M - t) M, _)‖ / (M : ℝ)
      ≤ ((M : ℝ) * (2 * Real.pi * (L : ℝ) / (2 : ℝ) ^ t) + 2 * (t : ℝ)) / (M : ℝ) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
    _ = 2 * Real.pi * (L : ℝ) / (2 : ℝ) ^ t + 2 * (t : ℝ) / (M : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hM_pos.ne']
    _ ≤ 1 / 2000 + 1 / 500 := add_le_add hLexp ht_ub
    _ = 1 / 400 := by norm_num

lemma poly_div_exp_small :
    ∀ᶠ M : ℕ in atTop,
      2 * Real.pi * ((1000000 * M ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ (M / 1000) ≤ (1 : ℝ) / 2000 := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  have hcomp : Tendsto (fun M : ℕ => (((M / 1000 : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ (M / 1000)) atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun b => ⟨1000 * b, fun n hn => (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)⟩)
  have hscaled : Tendsto (fun M : ℕ =>
      (8 * Real.pi * 1000000 * 1000 ^ 2) * ((((M / 1000 : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ (M / 1000)))
      atTop (𝓝 0) := by
    simpa using hcomp.const_mul (8 * Real.pi * 1000000 * 1000 ^ 2)
  filter_upwards [eventually_ge_atTop 2000,
    hscaled.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2000 by norm_num))] with M hM hlt
  have hM_le : (M : ℝ) ≤ 2 * 1000 * ((M / 1000 : ℕ) : ℝ) := by
    have : M ≤ 2000 * (M / 1000) := by omega
    exact_mod_cast this
  have hsq : ((M : ℝ) ^ 2) ≤ 4 * (1000 : ℝ) ^ 2 * ((M / 1000 : ℕ) : ℝ) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have h1 : 2 * Real.pi * ((1000000 * M ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ (M / 1000) ≤
      (8 * Real.pi * 1000000 * 1000 ^ 2) * ((((M / 1000 : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ (M / 1000)) := by
    push_cast
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hnum : 2 * Real.pi * (1000000 * (M : ℝ) ^ 2) ≤
        2 * Real.pi * (1000000 * (4 * (1000 : ℝ) ^ 2 * ((M / 1000 : ℕ) : ℝ) ^ 2)) := by
      have hpi_nn : 0 ≤ 2 * Real.pi * 1000000 := by positivity
      calc 2 * Real.pi * (1000000 * (M : ℝ) ^ 2)
          = (2 * Real.pi * 1000000) * (M : ℝ) ^ 2 := by ring
        _ ≤ (2 * Real.pi * 1000000) * (4 * (1000 : ℝ) ^ 2 * ((M / 1000 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hpi_nn
        _ = 2 * Real.pi * (1000000 * (4 * (1000 : ℝ) ^ 2 * ((M / 1000 : ℕ) : ℝ) ^ 2)) := by ring
    linarith
  linarith

lemma H_beats_poly :
    ∀ᶠ M : ℕ in atTop,
      2 * 15 * (1000000 * M ^ 2 + 2) ≤ H M ∧
      225 * (2 * (1000000 * M ^ 2) + 1) < H M ∧
      15 * 64 * 1000 ≤ H M := by
  have hlim : Tendsto (fun M : ℕ => ((M : ℝ) ^ 2) / (2 : ℝ) ^ M) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop 30,
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (1000000000 : ℝ) by norm_num))] with M hM hlt
  have h2M : (1000000000 : ℝ) * (M : ℝ) ^ 2 < (2 : ℝ) ^ M := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have := (div_lt_iff₀ hpos).mp hlt
    linarith
  have h2M_nat : 1000000000 * M ^ 2 < H M := by
    unfold H
    have : ((1000000000 * M ^ 2 : ℕ) : ℝ) < ((2 ^ M : ℕ) : ℝ) := by push_cast; exact h2M
    exact_mod_cast this
  have hM2 : 900 ≤ M ^ 2 := by nlinarith
  refine ⟨by omega, by omega, by omega⟩

def lbDVal (q : ℕ) : ℝ :=
  if q = 3 then 247 / 1000 else if q = 5 then 61 / 1000 else if q = 7 then 219 / 1000 else 247 / 1000

lemma lbDVal_sum_ge :
    (201 : ℝ) / 1000 ≤
      ∑ q ∈ ({3, 5, 7, 15} : Finset ℕ),
        lbDVal q * (((99 : ℝ) / 100) ^ 2 / ((1001 : ℝ) / 1000 * (q.totient : ℝ))) := by
  have ht3 : (3 : ℕ).totient = 2 := by decide
  have ht5 : (5 : ℕ).totient = 4 := by decide
  have ht7 : (7 : ℕ).totient = 6 := by decide
  have ht15 : (15 : ℕ).totient = 8 := by decide
  have h1 : (3 : ℕ) ∉ ({5, 7, 15} : Finset ℕ) := by simp
  have h2 : (5 : ℕ) ∉ ({7, 15} : Finset ℕ) := by simp
  have h3 : (7 : ℕ) ∉ ({15} : Finset ℕ) := by simp
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  simp only [lbDVal, ht3, ht5, ht7, ht15]
  norm_num

private lemma major_arc_disj {M L : ℕ} (hH2 : 225 * (2 * L + 1) < H M) :
    Set.PairwiseDisjoint (({3, 5, 7, 15} : Finset ℕ) : Set ℕ) (fun q => bandQ (H M) q L) := by
  intro q₁ hq₁ q₂ hq₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  simp only [bandQ, band, mem_biUnion, mem_filter] at hk₁ hk₂
  rcases hk₁ with ⟨a₁, ha₁, _, hd₁⟩
  rcases hk₂ with ⟨a₂, ha₂, _, hd₂⟩
  have hq1_mem : q₁ ∈ ({3, 5, 7, 15} : Finset ℕ) := Finset.mem_coe.mp hq₁
  have hq2_mem : q₂ ∈ ({3, 5, 7, 15} : Finset ℕ) := Finset.mem_coe.mp hq₂
  have hq1_pos : 0 < q₁ := by
    simp only [mem_insert, mem_singleton] at hq1_mem
    rcases hq1_mem with rfl | rfl | rfl | rfl <;> omega
  have hq2_pos : 0 < q₂ := by
    simp only [mem_insert, mem_singleton] at hq2_mem
    rcases hq2_mem with rfl | rfl | rfl | rfl <;> omega
  have hq1_le : q₁ ≤ 15 := by
    simp only [mem_insert, mem_singleton] at hq1_mem
    rcases hq1_mem with rfl | rfl | rfl | rfl <;> omega
  have hq2_le : q₂ ≤ 15 := by
    simp only [mem_insert, mem_singleton] at hq2_mem
    rcases hq2_mem with rfl | rfl | rfl | rfl <;> omega
  have hcop1 := (Finset.mem_filter.mp ha₁).2
  have hcop2 := (Finset.mem_filter.mp ha₂).2
  have hfrac_ne : a₁ * q₂ ≠ a₂ * q₁ := by
    intro heq
    have h1 : q₁ ∣ q₂ := hcop1.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
    have h2 : q₂ ∣ q₁ := hcop2.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
    exact hne (Nat.dvd_antisymm h1 h2)
  have hdiff_ge1 : (1 : ℝ) ≤ |((a₁ * q₂ : ℕ) : ℝ) - ((a₂ * q₁ : ℕ) : ℝ)| := by
    have hZ : (1 : ℤ) ≤ |(a₁ * q₂ : ℤ) - (a₂ * q₁ : ℤ)| := by
      have hneZ : (a₁ * q₂ : ℤ) ≠ (a₂ * q₁ : ℤ) := by exact_mod_cast hfrac_ne
      by_cases h : (a₁ * q₂ : ℤ) ≤ (a₂ * q₁ : ℤ)
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    exact_mod_cast hZ
  have hsep : (H M : ℝ) / 225 ≤ |(a₁ : ℝ) * H M / q₁ - (a₂ : ℝ) * H M / q₂| := by
    have hq1R : (0 : ℝ) < q₁ := by exact_mod_cast hq1_pos
    have hq2R : (0 : ℝ) < q₂ := by exact_mod_cast hq2_pos
    have heq : (a₁ : ℝ) * H M / q₁ - (a₂ : ℝ) * H M / q₂ =
        (((a₁ * q₂ : ℕ) : ℝ) - ((a₂ * q₁ : ℕ) : ℝ)) * (H M : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      push_cast; field_simp [hq1R.ne', hq2R.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos (H_real_pos M), abs_of_pos (mul_pos hq1R hq2R)]
    have hq12 : (q₁ : ℝ) * (q₂ : ℝ) ≤ 225 := by
      have h1 : (q₁ : ℝ) ≤ 15 := by exact_mod_cast hq1_le
      have h2 : (q₂ : ℝ) ≤ 15 := by exact_mod_cast hq2_le
      nlinarith
    calc (H M : ℝ) / 225 ≤ 1 * (H M : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
          rw [one_mul]; exact div_le_div_of_nonneg_left (H_real_pos M).le (mul_pos hq1R hq2R) hq12
      _ ≤ |((a₁ * q₂ : ℕ) : ℝ) - ((a₂ * q₁ : ℕ) : ℝ)| * (H M : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
          gcongr
  have htri : |(a₁ : ℝ) * H M / q₁ - (a₂ : ℝ) * H M / q₂| ≤ 2 * (L : ℝ) := by
    have h1 : (a₁ : ℝ) * H M / q₁ - (a₂ : ℝ) * H M / q₂ =
        ((k : ℝ) - (a₂ : ℝ) * H M / q₂) - ((k : ℝ) - (a₁ : ℝ) * H M / q₁) := by ring
    rw [h1]
    exact (abs_sub _ _).trans (by linarith)
  have hcontraN : H M ≤ 225 * (2 * L) := by
    have : (H M : ℝ) ≤ ((225 * (2 * L) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

lemma major_arc_sum_lb :
    ∀ᶠ M : ℕ in atTop, 12 ∣ M →
      (201 : ℝ) / 1000 ≤ ∑ k ∈ Jset M, ‖fc (H M) (Dset M) k‖ ^ 2 * ‖fc (H M) (Eset M) k‖ ^ 2 := by
  filter_upwards [eventually_ge_atTop 2000, E_card_lower, poly_div_exp_small, H_beats_poly] with
    M hM hE hLexp hHbig h12
  obtain ⟨hEne, hEinv⟩ := hE
  let L : ℕ := 1000000 * M ^ 2
  have hL2 : 2 ≤ L := by dsimp only [L]; nlinarith
  have hEbound : (H M : ℝ) / ((Eset M).card : ℝ) ≤ (M : ℝ) := by
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hE_pos : (0 : ℝ) < (Eset M).card := by exact_mod_cast hEne
    have h1 : (H M : ℝ) / ((M : ℝ) * ((Eset M).card : ℝ)) ≤ 1 := by linarith
    have h2 := (div_le_iff₀ (mul_pos hM_pos hE_pos)).mp h1
    rw [div_le_iff₀ hE_pos]
    nlinarith
  let Qs : Finset ℕ := {3, 5, 7, 15}
  let lbD := lbDVal
  have hmem_J_and_lb : ∀ q ∈ Qs, ∀ k ∈ bandQ (H M) q L,
      k ∈ Jset M ∧ lbD q ≤ ‖fc (H M) (Dset M) k‖ ^ 2 := by
    intro q hq k hk
    simp only [bandQ, mem_biUnion] at hk
    rcases hk with ⟨a, ha, hka⟩
    have hk_range : k < H M := Finset.mem_range.mp (Finset.mem_filter.mp hka).1
    have hk_dist : |(k : ℝ) - (a : ℝ) * H M / q| ≤ (L : ℝ) := (Finset.mem_filter.mp hka).2
    have hq_le15 : q ≤ 15 := by
      simp only [Qs, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> omega
    have hq_pos : 0 < q := by
      simp only [Qs, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> omega
    have ha_pos : 1 ≤ a := by
      have hcop := (Finset.mem_filter.mp ha).2
      by_contra h0; push Not at h0
      have : a = 0 := by omega
      subst this; rw [Nat.coprime_zero_left] at hcop
      simp only [Qs, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> omega
    have hk_ne0 : k ≠ 0 := by
      intro hk0; subst hk0
      simp only [Nat.cast_zero, zero_sub, abs_neg] at hk_dist
      have hpos : (0 : ℝ) ≤ (a : ℝ) * H M / q := by positivity
      rw [abs_of_nonneg hpos, div_le_iff₀ (by exact_mod_cast hq_pos : (0 : ℝ) < q)] at hk_dist
      have h1 : (H M : ℝ) ≤ (L : ℝ) * 15 := by
        have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
        have hq15 : (q : ℝ) ≤ 15 := by exact_mod_cast hq_le15
        nlinarith [H_real_pos M]
      have h2 : H M ≤ 15 * L := by
        have : (H M : ℝ) ≤ ((15 * L : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h3 : 2 * 15 * (L + 2) ≤ H M := hHbig.1
      omega
    have happrox := fc_D_approx hq h12 hM hka hLexp
    have hg_sq := gD_norm_sq_exact hq ha
    have hnorm_lo : ‖gD q a‖ - 1 / 400 ≤ ‖fc (H M) (Dset M) k‖ := by
      have := norm_sub_norm_le (gD q a) (fc (H M) (Dset M) k)
      rw [norm_sub_rev] at this
      linarith
    have hnorm_hi : ‖fc (H M) (Dset M) k‖ ≤ ‖gD q a‖ + 1 / 400 := by
      have := norm_sub_norm_le (fc (H M) (Dset M) k) (gD q a)
      linarith
    have hnorm_le_half : ‖gD q a‖ ≤ 1 / 2 := by
      have hsq_le : ‖gD q a‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [hg_sq]; unfold gDNormSq
        simp only [Qs, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> norm_num
      nlinarith [norm_nonneg (gD q a)]
    have hkJ : k ∈ Jset M := by
      simp only [Jset, G, mem_filter, mem_range]
      exact ⟨hk_range, hk_ne0, by linarith⟩
    refine ⟨hkJ, ?_⟩
    simp only [Qs, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · have hg_eq : ‖gD 3 a‖ = 1 / 2 := by
        rw [gDNormSq] at hg_sq; simp at hg_sq
        nlinarith [norm_nonneg (gD 3 a)]
      dsimp only [lbD, lbDVal]; simp; nlinarith
    · have hg_eq : ‖gD 5 a‖ = 1 / 4 := by
        rw [gDNormSq] at hg_sq; simp at hg_sq
        nlinarith [norm_nonneg (gD 5 a)]
      dsimp only [lbD, lbDVal]; simp; nlinarith
    · have hg_ge : (471 : ℝ) / 1000 ≤ ‖gD 7 a‖ := by
        rw [gDNormSq] at hg_sq; simp at hg_sq
        nlinarith [norm_nonneg (gD 7 a)]
      dsimp only [lbD, lbDVal]; simp; nlinarith
    · have hg_eq : ‖gD 15 a‖ = 1 / 2 := by
        rw [gDNormSq] at hg_sq; simp at hg_sq
        nlinarith [norm_nonneg (gD 15 a)]
      dsimp only [lbD, lbDVal]; simp; nlinarith
  have hdisj : Set.PairwiseDisjoint (Qs : Set ℕ) (fun q => bandQ (H M) q L) :=
    major_arc_disj hHbig.2.1
  have hsubJ : Qs.biUnion (fun q => bandQ (H M) q L) ⊆ Jset M := by
    intro k hk
    simp only [mem_biUnion] at hk
    rcases hk with ⟨q, hq, hkq⟩
    exact (hmem_J_and_lb q hq k hkq).1
  have hband_lb : ∀ q ∈ Qs,
      lbD q * (((99 : ℝ) / 100) ^ 2 / ((1001 : ℝ) / 1000 * (q.totient : ℝ))) ≤
        ∑ k ∈ bandQ (H M) q L, ‖fc (H M) (Dset M) k‖ ^ 2 * ‖fc (H M) (Eset M) k‖ ^ 2 := by
    intro q hq
    have hq_le15 : q ≤ 15 := by
      simp only [Qs, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> omega
    have hq_tot_le8 : q.totient ≤ 8 := by
      simp only [Qs, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide
    have hq_tot_pos : 1 ≤ q.totient := by
      simp only [Qs, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide
    have hlb_nn : 0 ≤ lbD q := by
      dsimp only [lbD, lbDVal]; split_ifs <;> norm_num
    have hHbig_q : 2 * q * (L + 2) ≤ H M := by
      have : 2 * q * (L + 2) ≤ 2 * 15 * (L + 2) := by gcongr
      exact this.trans hHbig.1
    have hsmall_q : (q.totient : ℝ) ^ 2 * (M : ℝ) / ((L - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 10000 := by
      have hL1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < L - 1 by omega)
      rw [div_le_iff₀ hL1_pos]
      have htot8 : (q.totient : ℝ) ^ 2 ≤ 64 := by
        have : (q.totient : ℝ) ≤ 8 := by exact_mod_cast hq_tot_le8
        nlinarith
      have hM_le : (64 * 10000 : ℝ) * (M : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
        have hnat : 640000 * M + 1 ≤ L := by dsimp only [L]; nlinarith
        have : 640000 * M ≤ L - 1 := by omega
        have hR : ((640000 * M : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
    have hHrem_q : (q : ℝ) * (q.totient : ℝ) ^ 2 / (H M : ℝ) ≤ (q.totient : ℝ) / 1000 := by
      rw [div_le_div_iff₀ (H_real_pos M) (by norm_num)]
      have h1 : q * q.totient ^ 2 * 1000 ≤ q.totient * H M := by
        have hq1 : q * q.totient * 1000 ≤ 15 * 64 * 1000 := by nlinarith
        have hq2 : 15 * 64 * 1000 ≤ H M := hHbig.2.2
        have : q * q.totient * 1000 ≤ H M := le_trans hq1 hq2
        nlinarith
      have h1R : ((q * q.totient ^ 2 * 1000 : ℕ) : ℝ) ≤ ((q.totient * H M : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h1R
      linarith
    have hM26 : 26 ≤ M := le_trans (by decide) hM
    have hfcE := bandQ_fcE_lower hq hM26 hL2 hHbig_q hEne hEbound hsmall_q hHrem_q
    calc lbD q * (((99 : ℝ) / 100) ^ 2 / ((1001 : ℝ) / 1000 * (q.totient : ℝ)))
        ≤ lbD q * (∑ k ∈ bandQ (H M) q L, ‖fc (H M) (Eset M) k‖ ^ 2) := by gcongr
      _ = ∑ k ∈ bandQ (H M) q L, lbD q * ‖fc (H M) (Eset M) k‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ bandQ (H M) q L, ‖fc (H M) (Dset M) k‖ ^ 2 * ‖fc (H M) (Eset M) k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right (hmem_J_and_lb q hq k hk).2 (sq_nonneg _)
  calc (201 : ℝ) / 1000
      ≤ ∑ q ∈ Qs, lbD q * (((99 : ℝ) / 100) ^ 2 / ((1001 : ℝ) / 1000 * (q.totient : ℝ))) := lbDVal_sum_ge
    _ ≤ ∑ q ∈ Qs, ∑ k ∈ bandQ (H M) q L,
          ‖fc (H M) (Dset M) k‖ ^ 2 * ‖fc (H M) (Eset M) k‖ ^ 2 :=
        Finset.sum_le_sum hband_lb
    _ = ∑ k ∈ Qs.biUnion (fun q => bandQ (H M) q L),
          ‖fc (H M) (Dset M) k‖ ^ 2 * ‖fc (H M) (Eset M) k‖ ^ 2 :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ k ∈ Jset M, ‖fc (H M) (Dset M) k‖ ^ 2 * ‖fc (H M) (Eset M) k‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubJ fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem la5_false :
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
      0 < (Eset M).card ∧
      (∑ k ∈ Jset M, (‖fc (H M) (Dset M) k‖ ^ 2 - 1 / (M : ℝ)) * ‖fc (H M) (Eset M) k‖ ^ 2) ≤
        147 / 2500 - c) := by
  rintro ⟨c, hc, m₀, _, hmain⟩
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (E_card_lower.and major_arc_sum_lb)
  let M : ℕ := 12 * (max m₀ (max M₁ 1))
  have hMm0 : m₀ ≤ M := by dsimp only [M]; omega
  have hMM1 : M₁ ≤ M := by dsimp only [M]; omega
  have hM12 : 12 ∣ M := ⟨max m₀ (max M₁ 1), rfl⟩
  have hMpos : 0 < M := by dsimp only [M]; omega
  obtain ⟨⟨hEne, hEinv⟩, hmaj⟩ := hM₁ M hMM1
  have hmaj' := hmaj hM12
  have hle := (hmain M hMm0).2
  have hneg_ub : (1 / (M : ℝ)) * (∑ k ∈ Jset M, ‖fc (H M) (Eset M) k‖ ^ 2) ≤ 14 / 100 := by
    have hJsub : Jset M ⊆ Finset.range (H M) := fun k hk => by
      simp only [Jset, G, Finset.mem_filter] at hk
      exact hk.1
    have hEsub : Eset M ⊆ Finset.range (H M) := Finset.filter_subset _ _
    have hsum_le : (∑ k ∈ Jset M, ‖fc (H M) (Eset M) k‖ ^ 2) ≤ (H M : ℝ) / ((Eset M).card : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hJsub fun _ _ _ => sq_nonneg _).trans
        (fc_parseval (H_pos M) hEsub hEne).le
    calc (1 / (M : ℝ)) * (∑ k ∈ Jset M, ‖fc (H M) (Eset M) k‖ ^ 2)
        ≤ (1 / (M : ℝ)) * ((H M : ℝ) / ((Eset M).card : ℝ)) := by gcongr
      _ = (H M : ℝ) / ((M : ℝ) * ((Eset M).card : ℝ)) := by ring
      _ ≤ 14 / 100 := hEinv
  have hsplit : (∑ k ∈ Jset M, (‖fc (H M) (Dset M) k‖ ^ 2 - 1 / (M : ℝ)) * ‖fc (H M) (Eset M) k‖ ^ 2) =
      (∑ k ∈ Jset M, ‖fc (H M) (Dset M) k‖ ^ 2 * ‖fc (H M) (Eset M) k‖ ^ 2) -
      (1 / (M : ℝ)) * (∑ k ∈ Jset M, ‖fc (H M) (Eset M) k‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

end RefuteLa5
end
