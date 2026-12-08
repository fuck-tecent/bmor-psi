import Mathlib

open Finset

noncomputable section

namespace Conjectures.Erdos.P177Aux

-- ============================================================
-- BLOCK 1: PARAMETERS, MODULATION (MOD 12), AND COMPACTNESS
-- ============================================================

private def Mval (d : ℕ) : ℕ :=
  if d = 1 then 1350
  else if d ≤ 4 then 100000
  else if d = 5 then 1620
  else d ^ 7 / 48

private def Bval (d : ℕ) : ℕ := 4 * Mval d

private def Sval (d : ℕ) : ℕ := 2 * Mval d

private def chi12 (r : ℕ) : ℝ := if r < 6 then 1 else -1

private lemma chi12_sign (r : ℕ) : chi12 r = 1 ∨ chi12 r = -1 := by
  unfold chi12
  split_ifs
  · left; rfl
  · right; rfl

private lemma abs_chi12 (r : ℕ) : |chi12 r| = 1 := by
  rcases chi12_sign r with h | h <;> simp only [h, abs_one, abs_neg]

private lemma Mval_pos (d : ℕ) : 0 < Mval d := by
  unfold Mval
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · have h6 : 6 ≤ d := by omega
    have hpow : 6 ^ 7 ≤ d ^ 7 := Nat.pow_le_pow_left h6 7
    omega

private lemma sum_range_mod_decomp {p : ℕ} (hp : 0 < p) (m : ℕ) (h : ℕ → ℝ) :
    ∑ i ∈ range m, h i =
      ∑ r ∈ range p, ∑ j ∈ range (if r < m then (m - 1 - r) / p + 1 else 0),
        h (r + j * p) := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty, Nat.not_lt_zero, ↓reduceIte, sum_const_zero]
  | succ m ih =>
    rw [sum_range_succ, ih]
    set r0 := m % p with hr0_def
    have hr0_lt : r0 < p := Nat.mod_lt m hp
    have hmem : r0 ∈ range p := mem_range.mpr hr0_lt
    have hterm : ∀ r ∈ range p,
        (∑ j ∈ range (if r < m + 1 then (m + 1 - 1 - r) / p + 1 else 0), h (r + j * p)) =
        (∑ j ∈ range (if r < m then (m - 1 - r) / p + 1 else 0), h (r + j * p)) +
          if r = r0 then h m else 0 := by
      intro r hr
      have hr_lt : r < p := mem_range.mp hr
      by_cases hreq : r = r0
      · subst hreq
        have hm_eq : r0 + (m / p) * p = m := by
          have hdiv := Nat.mod_add_div m p
          linarith
        have hlen1 : (m + 1 - 1 - r0) / p + 1 = m / p + 1 := by
          have : m - r0 = (m / p) * p := by omega
          rw [show m + 1 - 1 - r0 = m - r0 by omega, this, Nat.mul_div_cancel _ hp]
        by_cases hrm : r0 < m
        · have hlen0 : (m - 1 - r0) / p + 1 = m / p := by
            have hq_pos : 0 < m / p := by
              by_contra hq0
              have hq0' : m / p = 0 := Nat.eq_zero_of_not_pos hq0
              rw [hq0', zero_mul, add_zero] at hm_eq
              omega
            have h1 : m - 1 - r0 = p * (m / p - 1) + (p - 1) := by
              have h2 : p * (m / p - 1) + p = (m / p) * p := by
                have h3 : m / p - 1 + 1 = m / p := Nat.sub_add_cancel hq_pos
                calc p * (m / p - 1) + p = (m / p - 1 + 1) * p := by ring
                  _ = (m / p) * p := by rw [h3]
              omega
            rw [h1, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p)]
            omega
          simp only [show r0 < m + 1 by omega, hrm, ↓reduceIte, hlen1, hlen0, sum_range_succ, hm_eq]
        · have hm_eq_r0 : m = r0 := by
            have : r0 ≤ m := Nat.mod_le m p
            omega
          have hq0 : m / p = 0 := Nat.div_eq_of_lt (by omega)
          rw [hm_eq_r0]
          have hsub0 : r0 + 1 - 1 - r0 = 0 := by omega
          simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false,
            hsub0, Nat.zero_div, zero_add, range_one, sum_singleton,
            zero_mul, add_zero, range_zero, sum_empty]
      · have hne : r ≠ r0 := hreq
        simp only [hne, ↓reduceIte, add_zero]
        by_cases hrm : r < m
        · have hlen_eq : (m + 1 - 1 - r) / p = (m - 1 - r) / p := by
            have hsub : m + 1 - 1 - r = m - r := by omega
            rw [hsub]
            have hndiv : ¬ p ∣ (m - r) := by
              intro hdvd
              have h1 : m % p = r % p := by
                obtain ⟨k, hk⟩ := hdvd
                have : m = r + p * k := by omega
                rw [this, Nat.add_mul_mod_self_left]
              rw [Nat.mod_eq_of_lt hr_lt] at h1
              exact hne h1.symm
            have hmod_pos : 0 < (m - r) % p := by
              have h0 : (m - r) % p ≠ 0 := fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
              omega
            have hdiv_eq := Nat.div_add_mod (m - r) p
            have hmod_lt : (m - r) % p < p := Nat.mod_lt (m - r) hp
            have hpred : m - 1 - r = p * ((m - r) / p) + ((m - r) % p - 1) := by omega
            rw [hpred, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : (m - r) % p - 1 < p), add_zero]
          simp only [show r < m + 1 by omega, hrm, ↓reduceIte, hlen_eq]
        · have hrm1 : ¬ (r < m + 1) := by
            intro hlt
            have hrmeq : r = m := by omega
            have : r0 = m := by
              rw [hr0_def, Nat.mod_eq_of_lt (by omega : m < p)]
            exact hne (by omega)
          simp only [hrm1, hrm, ↓reduceIte]
    rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq' (range p) r0 (fun _ => h m)]
    simp only [hmem, ↓reduceIte]

private lemma sum_range_block_cancel {k : ℕ} (hk : 0 < k) (h : ℕ → ℝ)
    (hbnd : ∀ i, |h i| ≤ 1)
    (hpair : ∀ q t, t < k → h (q * (2 * k) + t) + h (q * (2 * k) + (t + k)) = 0) :
    ∀ L : ℕ, |∑ i ∈ range L, h i| ≤ (2 * k : ℝ) := by
  intro L
  have h2k : 0 < 2 * k := by omega
  set q := L / (2 * k)
  set rem := L % (2 * k)
  have hL : L = q * (2 * k) + rem := by
    rw [Nat.mul_comm q (2 * k)]
    exact (Nat.div_add_mod L (2 * k)).symm
  have hrem_lt : rem < 2 * k := Nat.mod_lt L h2k
  have hblock : ∀ j : ℕ, ∑ t ∈ range (2 * k), h (j * (2 * k) + t) = 0 := by
    intro j
    rw [show 2 * k = k + k by omega, sum_range_add, ← sum_add_distrib]
    refine sum_eq_zero ?_
    intro t ht
    have ht_lt : t < k := mem_range.mp ht
    rw [show j * (k + k) + (k + t) = j * (2 * k) + (t + k) by ring,
      show j * (k + k) + t = j * (2 * k) + t by ring]
    exact hpair j t ht_lt
  have hfull : ∀ q' : ℕ, ∑ i ∈ range (q' * (2 * k)), h i = 0 := by
    intro q'
    induction q' with
    | zero => simp only [zero_mul, range_zero, sum_empty]
    | succ q' ih =>
      rw [show (q' + 1) * (2 * k) = q' * (2 * k) + 2 * k by ring, sum_range_add, ih, zero_add]
      exact hblock q'
  rw [hL, sum_range_add, hfull q, zero_add]
  calc |∑ t ∈ range rem, h (q * (2 * k) + t)|
      ≤ ∑ t ∈ range rem, |h (q * (2 * k) + t)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ range rem, (1 : ℝ) := sum_le_sum (fun t _ => hbnd _)
    _ = (rem : ℝ) := by simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    _ ≤ (2 * k : ℝ) := by exact_mod_cast Nat.le_of_lt hrem_lt

private lemma small_d_bound {g : ℕ → ℝ} (hg : ∀ n, g n = 1 ∨ g n = -1)
    {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 6) (a m : ℕ) :
    |∑ i ∈ range m, chi12 ((a + i * d) % 12) * g ((a + i * d) / 12)| ≤ (d : ℝ) ^ 7 := by
  have hd_pos : 0 < d := by omega
  have hd_dvd : d ∣ 6 := by rcases hd with rfl | rfl | rfl <;> norm_num
  set k := 6 / d with hk_def
  have hkd : k * d = 6 := Nat.div_mul_cancel hd_dvd
  have hk_pos : 0 < k := by
    by_contra h0
    have h0' : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hkd
    omega
  set a0 := 12 * (a / 12) + a % d
  set s := (a % 12) / d
  have ha_eq : a = a0 + s * d := by
    have h1 : a = 12 * (a / 12) + a % 12 := (Nat.div_add_mod a 12).symm
    have h2 : (a % 12) % d = a % d := by
      have h12 : d ∣ 12 := dvd_trans hd_dvd (by norm_num)
      exact Nat.mod_mod_of_dvd a h12
    have h3 : d * s + a % d = a % 12 := by
      rw [← h2]
      exact Nat.div_add_mod (a % 12) d
    have hmul : d * s = s * d := Nat.mul_comm d s
    dsimp only [a0]
    omega
  let h : ℕ → ℝ := fun i => chi12 ((a0 + i * d) % 12) * g ((a0 + i * d) / 12)
  have hbnd : ∀ i, |h i| ≤ 1 := by
    intro i
    dsimp only [h]
    rw [abs_mul, abs_chi12, one_mul]
    rcases hg ((a0 + i * d) / 12) with h1 | h1 <;> simp only [h1, abs_one, abs_neg, le_refl]
  have hpair : ∀ q t, t < k → h (q * (2 * k) + t) + h (q * (2 * k) + (t + k)) = 0 := by
    intro q t ht
    dsimp only [h]
    set r := a % d
    have hr_lt : r < d := Nat.mod_lt a hd_pos
    have hrt_lt : r + t * d < 6 := by
      have h1 : (t + 1) * d ≤ k * d := Nat.mul_le_mul_right d ht
      linarith
    have hrt12 : r + t * d < 12 := by omega
    have hrt6_12 : r + t * d + 6 < 12 := by omega
    have hidx1 : a0 + (q * (2 * k) + t) * d = 12 * (a / 12 + q) + (r + t * d) := by
      have : 2 * k * d = 12 := by linarith
      dsimp only [a0]
      calc 12 * (a / 12) + r + (q * (2 * k) + t) * d
          = 12 * (a / 12) + q * (2 * k * d) + (r + t * d) := by ring
        _ = 12 * (a / 12) + q * 12 + (r + t * d) := by rw [this]
        _ = 12 * (a / 12 + q) + (r + t * d) := by ring
    have hidx2 : a0 + (q * (2 * k) + (t + k)) * d = 12 * (a / 12 + q) + (r + t * d + 6) := by
      have : 2 * k * d = 12 := by linarith
      dsimp only [a0]
      calc 12 * (a / 12) + r + (q * (2 * k) + (t + k)) * d
          = 12 * (a / 12) + q * (2 * k * d) + (r + t * d + k * d) := by ring
        _ = 12 * (a / 12) + q * 12 + (r + t * d + 6) := by rw [this, hkd]
        _ = 12 * (a / 12 + q) + (r + t * d + 6) := by ring
    have hmod1 : (a0 + (q * (2 * k) + t) * d) % 12 = r + t * d := by
      rw [hidx1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrt12]
    have hmod2 : (a0 + (q * (2 * k) + (t + k)) * d) % 12 = r + t * d + 6 := by
      rw [hidx2, Nat.mul_add_mod, Nat.mod_eq_of_lt hrt6_12]
    have hdiv1 : (a0 + (q * (2 * k) + t) * d) / 12 = a / 12 + q := by
      rw [hidx1, Nat.mul_add_div (by omega : 0 < 12), Nat.div_eq_of_lt hrt12, add_zero]
    have hdiv2 : (a0 + (q * (2 * k) + (t + k)) * d) / 12 = a / 12 + q := by
      rw [hidx2, Nat.mul_add_div (by omega : 0 < 12), Nat.div_eq_of_lt hrt6_12, add_zero]
    rw [hmod1, hmod2, hdiv1, hdiv2]
    unfold chi12
    simp only [hrt_lt, ↓reduceIte, show ¬ (r + t * d + 6 < 6) by omega]
    ring
  have hshift : ∑ i ∈ range m, chi12 ((a + i * d) % 12) * g ((a + i * d) / 12) =
      (∑ i ∈ range (s + m), h i) - (∑ i ∈ range s, h i) := by
    rw [sum_range_add, add_sub_cancel_left]
    refine sum_congr rfl ?_
    intro i _
    dsimp only [h]
    rw [show a + i * d = a0 + (s + i) * d by rw [ha_eq]; ring]
  rw [hshift]
  have h1 := sum_range_block_cancel hk_pos h hbnd hpair (s + m)
  have h2 := sum_range_block_cancel hk_pos h hbnd hpair s
  have htri : |(∑ i ∈ range (s + m), h i) - ∑ i ∈ range s, h i| ≤
      |∑ i ∈ range (s + m), h i| + |∑ i ∈ range s, h i| := abs_sub _ _
  have h4k : (4 * k : ℝ) ≤ (d : ℝ) ^ 7 := by
    have hnat : 4 * k ≤ d ^ 7 := by
      rcases hd with rfl | rfl | rfl <;> norm_num [hk_def]
    exact_mod_cast hnat
  linarith

private lemma general_d_arith {d : ℕ} (hd2 : 2 ≤ d) (hnot : d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 6) :
    (12 / Nat.gcd d 12) * Bval (d / Nat.gcd d 12) ≤ d ^ 7 := by
  set g0 := Nat.gcd d 12 with hg0_def
  set p := 12 / g0
  set d' := d / g0
  have hg0_dvd_d : g0 ∣ d := Nat.gcd_dvd_left d 12
  have hg0_dvd_12 : g0 ∣ 12 := Nat.gcd_dvd_right d 12
  have hg0_pos : 0 < g0 := Nat.pos_of_dvd_of_pos hg0_dvd_12 (by omega)
  have hg0_le : g0 ≤ 12 := Nat.le_of_dvd (by omega) hg0_dvd_12
  have hd_eq : g0 * d' = d := Nat.mul_div_cancel' hg0_dvd_d
  have hp_le : p ≤ 12 := Nat.div_le_self 12 g0
  by_cases hd6 : 6 ≤ d'
  · have hB : Bval d' ≤ d' ^ 7 / 12 := by
      unfold Bval Mval
      simp only [show ¬ (d' = 1) by omega, show ¬ (d' ≤ 4) by omega,
        show ¬ (d' = 5) by omega, ↓reduceIte]
      omega
    have hmul : p * Bval d' ≤ 12 * (d' ^ 7 / 12) := Nat.mul_le_mul hp_le hB
    have hdiv : 12 * (d' ^ 7 / 12) ≤ d' ^ 7 := Nat.mul_div_le (d' ^ 7) 12
    have hpow : d' ^ 7 ≤ d ^ 7 := Nat.pow_le_pow_left (Nat.div_le_self d g0) 7
    omega
  · have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) hg0_dvd_d) hg0_pos
    have hg0_eq : g0 = 1 ∨ g0 = 2 ∨ g0 = 3 ∨ g0 = 4 ∨ g0 = 6 ∨ g0 = 12 := by
      rcases hg0_dvd_12 with ⟨k, hk⟩
      have hk_le : k ≤ 12 := by nlinarith
      interval_cases k <;> omega
    have hcop : Nat.Coprime d' p := by
      have := Nat.coprime_div_gcd_div_gcd hg0_pos (m := d) (n := 12)
      simpa only [← hg0_def] using this
    change (12 / g0) * Bval d' ≤ d ^ 7
    rw [← hd_eq]
    have hg0_cases : ∀ x ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
        ∀ y ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        Nat.Coprime y (12 / x) → 2 ≤ x * y → x * y ≠ 2 → x * y ≠ 3 → x * y ≠ 6 →
        (12 / x) * Bval y ≤ (x * y) ^ 7 := by decide
    exact hg0_cases g0 (by rcases hg0_eq with h | h | h | h | h | h <;> simp [h])
      d' (by interval_cases d' <;> simp) hcop (by omega) (by omega) (by omega) (by omega)

private lemma modulation_step {g : ℕ → ℝ} (hg_sign : ∀ n, g n = 1 ∨ g n = -1)
    (hg_bnd : ∀ d : ℕ, 1 ≤ d → ∀ a m : ℕ,
      |∑ i ∈ range m, g (a + i * d)| ≤ (Bval d : ℝ)) :
    ∃ f : ℕ → ℝ, (∀ n, f n = 1 ∨ f n = -1) ∧
      ∀ d : ℕ, 2 ≤ d → ∀ a m : ℕ, 1 ≤ a →
        |∑ i ∈ range m, f (a + i * d)| ≤ (d : ℝ) ^ (7 : ℝ) := by
  refine ⟨fun n => chi12 (n % 12) * g (n / 12), ?_, ?_⟩
  · intro n
    rcases chi12_sign (n % 12) with h1 | h1 <;>
    rcases hg_sign (n / 12) with h2 | h2 <;>
    simp only [h1, h2, mul_one, mul_neg, neg_neg, true_or, or_true]
  · intro d hd a m _
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    by_cases hsm : d = 2 ∨ d = 3 ∨ d = 6
    · exact small_d_bound hg_sign hsm a m
    · have hnot : d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 6 := by tauto
      set g0 := Nat.gcd d 12 with hg0_def
      set p := 12 / g0
      set d' := d / g0
      have hg0_dvd_d : g0 ∣ d := Nat.gcd_dvd_left d 12
      have hg0_dvd_12 : g0 ∣ 12 := Nat.gcd_dvd_right d 12
      have hg0_pos : 0 < g0 := Nat.pos_of_dvd_of_pos hg0_dvd_12 (by omega)
      have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd (by omega) hg0_dvd_12) hg0_pos
      have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) hg0_dvd_d) hg0_pos
      have hpd : p * d = 12 * d' := by
        have h1 : g0 * p = 12 := Nat.mul_div_cancel' hg0_dvd_12
        have h2 : g0 * d' = d := Nat.mul_div_cancel' hg0_dvd_d
        calc p * d = p * (g0 * d') := by rw [h2]
          _ = (g0 * p) * d' := by ring
          _ = 12 * d' := by rw [h1]
      rw [sum_range_mod_decomp hp_pos m (fun i => chi12 ((a + i * d) % 12) * g ((a + i * d) / 12))]
      calc |∑ r ∈ range p, ∑ j ∈ range (if r < m then (m - 1 - r) / p + 1 else 0),
              chi12 ((a + (r + j * p) * d) % 12) * g ((a + (r + j * p) * d) / 12)|
          ≤ ∑ r ∈ range p, |∑ j ∈ range (if r < m then (m - 1 - r) / p + 1 else 0),
              chi12 ((a + (r + j * p) * d) % 12) * g ((a + (r + j * p) * d) / 12)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ range p, (Bval d' : ℝ) := by
            refine sum_le_sum ?_
            intro r _
            have heq : ∀ j, chi12 ((a + (r + j * p) * d) % 12) * g ((a + (r + j * p) * d) / 12) =
                chi12 ((a + r * d) % 12) * g ((a + r * d) / 12 + j * d') := by
              intro j
              have hidx : a + (r + j * p) * d = (a + r * d) + 12 * (j * d') := by
                calc a + (r + j * p) * d = (a + r * d) + j * (p * d) := by ring
                  _ = (a + r * d) + j * (12 * d') := by rw [hpd]
                  _ = (a + r * d) + 12 * (j * d') := by ring
              rw [hidx, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < 12)]
            rw [sum_congr rfl (fun j _ => heq j), ← mul_sum, abs_mul, abs_chi12, one_mul]
            exact hg_bnd d' hd'_pos ((a + r * d) / 12) _
        _ = (p : ℝ) * (Bval d' : ℝ) := by simp only [sum_const, card_range, nsmul_eq_mul]
        _ ≤ (d : ℝ) ^ 7 := by
            have hnat := general_d_arith hd hnot
            exact_mod_cast hnat

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma boolSign_sign (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

private lemma compactness_step
    (hfin : ∀ N : ℕ, ∃ g : ℕ → ℝ, (∀ i, g i = 1 ∨ g i = -1) ∧
      ∀ d : ℕ, 1 ≤ d → ∀ a m : ℕ, a + m * d ≤ N →
        |∑ i ∈ range m, g (a + i * d)| ≤ (Bval d : ℝ)) :
    ∃ g : ℕ → ℝ, (∀ n, g n = 1 ∨ g n = -1) ∧
      ∀ d : ℕ, 1 ≤ d → ∀ a m : ℕ,
        |∑ i ∈ range m, g (a + i * d)| ≤ (Bval d : ℝ) := by
  let K : ℕ → Set (ℕ → Bool) := fun N =>
    { c | ∀ d : ℕ, 1 ≤ d → ∀ a m : ℕ, a + m * d ≤ N →
      |∑ i ∈ range m, boolSign (c (a + i * d))| ≤ (Bval d : ℝ) }
  have hK_closed : ∀ N, IsClosed (K N) := by
    intro N
    have hEq : K N = ⋂ (d : ℕ) (_ : 1 ≤ d) (a : ℕ) (m : ℕ) (_ : a + m * d ≤ N),
        { c : ℕ → Bool | |∑ i ∈ range m, boolSign (c (a + i * d))| ≤ (Bval d : ℝ) } := by
      ext c
      simp [K]
    rw [hEq]
    refine isClosed_iInter fun d => isClosed_iInter fun _ =>
      isClosed_iInter fun a => isClosed_iInter fun m => isClosed_iInter fun _ => ?_
    have hcont : Continuous (fun c : ℕ → Bool => |∑ i ∈ range m, boolSign (c (a + i * d))|) := by
      refine Continuous.abs ?_
      have hsum : ∀ s : Finset ℕ, Continuous (fun c : ℕ → Bool => ∑ i ∈ s, boolSign (c (a + i * d))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa only [sum_empty] using continuous_const
        | @insert i s hi ih =>
          have h1 : Continuous (fun c : ℕ → Bool => boolSign (c (a + i * d))) :=
            (continuous_of_discreteTopology (f := boolSign)).comp (continuous_apply (a + i * d))
          have heq : (fun c : ℕ → Bool => ∑ j ∈ insert i s, boolSign (c (a + j * d))) =
              (fun c : ℕ → Bool => boolSign (c (a + i * d)) + ∑ j ∈ s, boolSign (c (a + j * d))) :=
            funext fun c => sum_insert hi
          rw [heq]
          exact h1.add ih
      exact hsum (range m)
    exact isClosed_le hcont continuous_const
  have hK_compact : ∀ N, IsCompact (K N) := fun N => (hK_closed N).isCompact
  have hK_anti : Antitone K := by
    intro M N hMN c hc d hd a m ham
    exact hc d hd a m (le_trans ham hMN)
  have hK_nonempty : ∀ N, (K N).Nonempty := by
    intro N
    obtain ⟨g, hg_sign, hg_bnd⟩ := hfin N
    refine ⟨fun n => decide (g n = 1), ?_⟩
    intro d hd a m ham
    have hcongr : ∀ i ∈ range m, boolSign (decide (g (a + i * d) = 1)) = g (a + i * d) := by
      intro i _
      rcases hg_sign (a + i * d) with h1 | h1
      · simp [boolSign, h1]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [boolSign, h1, hne]
    rw [sum_congr rfl hcongr]
    exact hg_bnd d hd a m ham
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K (fun N => hK_anti (Nat.le_succ N)) hK_nonempty (hK_compact 0) hK_closed
  refine ⟨fun n => boolSign (c n), fun n => boolSign_sign (c n), ?_⟩
  intro d hd a m
  have hcN : c ∈ K (a + m * d) := Set.mem_iInter.mp hc (a + m * d)
  exact hcN d hd a m (le_refl _)

-- ============================================================
-- BLOCK 2: DISCRETE 1D TENT AND PRODUCT SHIFT DISTANCE
-- ============================================================

private def tentQ (K : ℕ) (n : ℤ) : ℝ := max ((K : ℝ) - |(n : ℝ)|) 0

private lemma tentQ_nonneg (K : ℕ) (n : ℤ) : 0 ≤ tentQ K n := le_max_right _ _

private lemma tentQ_neg (K : ℕ) (n : ℤ) : tentQ K (-n) = tentQ K n := by
  unfold tentQ
  simp only [Int.cast_neg, abs_neg]

private lemma tentQ_eq_zero_of_ge (K : ℕ) (n : ℤ) (h : (K : ℤ) ≤ |n|) : tentQ K n = 0 := by
  unfold tentQ
  apply max_eq_right
  have h' : (K : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h
  linarith

private def tentZ (K : ℕ) : ℝ := ∑ n ∈ Icc (-(K : ℤ)) K, (tentQ K n) ^ 2

private lemma tentZ_formula (K : ℕ) :
    tentZ K = (K : ℝ) ^ 2 + 2 * ∑ j ∈ range K, (j : ℝ) ^ 2 := by
  induction K with
  | zero =>
    unfold tentZ tentQ
    simp
  | succ K ih =>
    have hsplit : Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert (((K + 1 : ℕ) : ℤ)) (Icc (-(K : ℤ)) K)) := by
      ext x
      simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have h1 : ∀ n ∈ Icc (-(K : ℤ)) K,
        (tentQ (K + 1) n) ^ 2 = ((K + 1 : ℝ) - |(n : ℝ)|) ^ 2 := by
      intro n hn
      have habs : |(n : ℝ)| ≤ (K : ℝ) := by
        rw [abs_le]
        have hn' := mem_Icc.mp hn
        constructor <;> exact_mod_cast (by omega : _)
      unfold tentQ
      rw [Nat.cast_add, Nat.cast_one, max_eq_left (by linarith)]
    have hZ : tentZ (K + 1) = ∑ n ∈ Icc (-(K : ℤ)) K, ((K + 1 : ℝ) - |(n : ℝ)|) ^ 2 := by
      unfold tentZ
      rw [hsplit]
      have hnot1 : -((K + 1 : ℕ) : ℤ) ∉ insert (((K + 1 : ℕ) : ℤ)) (Icc (-(K : ℤ)) K) := by
        simp only [mem_insert, mem_Icc, Nat.cast_add, Nat.cast_one]; omega
      have hnot2 : ((K + 1 : ℕ) : ℤ) ∉ Icc (-(K : ℤ)) K := by
        simp only [mem_Icc, Nat.cast_add, Nat.cast_one]; omega
      rw [sum_insert hnot1, sum_insert hnot2,
        tentQ_eq_zero_of_ge (K + 1) (-((K + 1 : ℕ) : ℤ)) (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]),
        tentQ_eq_zero_of_ge (K + 1) ((K + 1 : ℕ) : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg _)])]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact sum_congr rfl h1
    have hpair : ∀ n ∈ Icc (-(K : ℤ)) K,
        ((K + 1 : ℝ) - |(n : ℝ)|) ^ 2 = (tentQ K n) ^ 2 + 2 * ((K : ℝ) - |(n : ℝ)|) + 1 := by
      intro n hn
      have habs : |(n : ℝ)| ≤ (K : ℝ) := by
        rw [abs_le]
        have hn' := mem_Icc.mp hn
        constructor <;> exact_mod_cast (by omega : _)
      unfold tentQ
      rw [max_eq_left (by linarith)]
      ring
    have hlin_all : ∀ t : ℕ, ∑ n ∈ Icc (-(t : ℤ)) t, ((t : ℝ) - |(n : ℝ)|) = (t : ℝ) ^ 2 := by
      intro t
      induction t with
      | zero => simp
      | succ m ihm =>
        have hsp : Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
            insert (-((m + 1 : ℕ) : ℤ)) (insert (((m + 1 : ℕ) : ℤ)) (Icc (-(m : ℤ)) m)) := by
          ext x
          simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
          omega
        have hn1 : -((m + 1 : ℕ) : ℤ) ∉ insert (((m + 1 : ℕ) : ℤ)) (Icc (-(m : ℤ)) m) := by
          simp only [mem_insert, mem_Icc, Nat.cast_add, Nat.cast_one]; omega
        have hn2 : ((m + 1 : ℕ) : ℤ) ∉ Icc (-(m : ℤ)) m := by
          simp only [mem_Icc, Nat.cast_add, Nat.cast_one]; omega
        rw [hsp, sum_insert hn1, sum_insert hn2]
        have h0a : ((m + 1 : ℕ) : ℝ) - |(((-((m + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| = 0 := by
          push_cast; rw [abs_neg, abs_of_nonneg (by positivity), sub_self]
        have h0b : ((m + 1 : ℕ) : ℝ) - |((((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = 0 := by
          push_cast; rw [abs_of_nonneg (by positivity), sub_self]
        rw [h0a, h0b, zero_add, zero_add]
        have hstep : ∀ n ∈ Icc (-(m : ℤ)) m,
            ((m + 1 : ℕ) : ℝ) - |(n : ℝ)| = ((m : ℝ) - |(n : ℝ)|) + 1 := by
          intro n _
          push_cast; ring
        rw [sum_congr rfl hstep, sum_add_distrib, ihm]
        have hcard : (Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
          rw [Int.card_Icc]; omega
        simp only [sum_const, hcard, nsmul_eq_mul, mul_one]
        push_cast; ring
    have hlin : ∑ n ∈ Icc (-(K : ℤ)) K, ((K : ℝ) - |(n : ℝ)|) = (K : ℝ) ^ 2 := hlin_all K
    have hcard : (Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
      rw [Int.card_Icc]; omega
    rw [hZ, sum_congr rfl hpair, sum_add_distrib, sum_add_distrib, ← mul_sum, hlin]
    change tentZ K + 2 * (K : ℝ) ^ 2 + ∑ _n ∈ Icc (-(K : ℤ)) K, (1 : ℝ) = _
    rw [ih, sum_range_succ]
    simp only [sum_const, hcard, nsmul_eq_mul, mul_one]
    push_cast; ring

private lemma tentZ_ge (K : ℕ) : (2 / 3 : ℝ) * (K : ℝ) ^ 3 ≤ tentZ K := by
  induction K with
  | zero =>
    rw [tentZ_formula]; norm_num
  | succ K ih =>
    have hstep : tentZ (K + 1) = tentZ K + 2 * (K : ℝ) ^ 2 + 2 * (K : ℝ) + 1 := by
      rw [tentZ_formula (K + 1), tentZ_formula K, sum_range_succ]
      push_cast; ring
    rw [hstep]
    push_cast
    nlinarith

private lemma tentZ_pos {K : ℕ} (hK : 1 ≤ K) : 0 < tentZ K := by
  have h1 := tentZ_ge K
  have hK' : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpow : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK'
  linarith

private lemma tentQ_diff_one_le (K : ℕ) (n : ℤ) :
    |tentQ K n - tentQ K (n - 1)| ≤ 1 := by
  unfold tentQ
  have h1 : |((K : ℝ) - |(n : ℝ)|) - ((K : ℝ) - |((n - 1 : ℤ) : ℝ)|)| ≤ 1 := by
    rw [show ((K : ℝ) - |(n : ℝ)|) - ((K : ℝ) - |((n - 1 : ℤ) : ℝ)|) =
        |((n - 1 : ℤ) : ℝ)| - |(n : ℝ)| by ring]
    have h2 : abs (|((n - 1 : ℤ) : ℝ)| - |(n : ℝ)|) ≤ |((n - 1 : ℤ) : ℝ) - (n : ℝ)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    have h3 : ((n - 1 : ℤ) : ℝ) - (n : ℝ) = -1 := by push_cast; ring
    rw [h3, abs_neg, abs_one] at h2
    exact h2
  have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := by
    intro a b
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
      rw [abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb]
  exact le_trans (hmax _ _) h1

private lemma tentQ_diff_one_sum_sq (K : ℕ) (S : Finset ℤ) :
    ∑ n ∈ S, (tentQ K n - tentQ K (n - 1)) ^ 2 ≤ 2 * (K : ℝ) := by
  let J : Finset ℤ := Icc (-(K : ℤ) + 1) K
  have hzero : ∀ n : ℤ, n ∉ J → (tentQ K n - tentQ K (n - 1)) ^ 2 = 0 := by
    intro n hn
    simp only [J, mem_Icc, not_and_or, not_le] at hn
    have h1 : tentQ K n = 0 := tentQ_eq_zero_of_ge K n (by rw [le_abs]; omega)
    have h2 : tentQ K (n - 1) = 0 := tentQ_eq_zero_of_ge K (n - 1) (by rw [le_abs]; omega)
    rw [h1, h2, sub_self, zero_pow (by norm_num)]
  calc ∑ n ∈ S, (tentQ K n - tentQ K (n - 1)) ^ 2
      ≤ ∑ n ∈ S ∪ J, (tentQ K n - tentQ K (n - 1)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)
    _ = ∑ n ∈ J, (tentQ K n - tentQ K (n - 1)) ^ 2 := by
        symm
        refine sum_subset subset_union_right ?_
        intro n _ hn
        exact hzero n hn
    _ ≤ ∑ _n ∈ J, (1 : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        have h := tentQ_diff_one_le K n
        rw [← sq_abs]
        nlinarith [abs_nonneg (tentQ K n - tentQ K (n - 1))]
    _ = (J.card : ℝ) := by simp only [sum_const, nsmul_eq_mul, mul_one]
    _ = 2 * (K : ℝ) := by
        have hc : J.card = 2 * K := by
          dsimp only [J]
          rw [Int.card_Icc]; omega
        rw [hc]; push_cast; ring

private lemma tentQ_diff_nat_sum_sq (K : ℕ) (s : ℕ) (S : Finset ℤ) :
    ∑ n ∈ S, (tentQ K n - tentQ K (n - (s : ℤ))) ^ 2 ≤ 2 * (K : ℝ) * (s : ℝ) ^ 2 := by
  have htel : ∀ n : ℤ,
      tentQ K n - tentQ K (n - (s : ℤ)) =
        ∑ j ∈ range s, (tentQ K (n - (j : ℤ)) - tentQ K (n - (j : ℤ) - 1)) := by
    intro n
    induction s with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← ih]
      push_cast; ring
  have hcs : ∀ n ∈ S,
      (tentQ K n - tentQ K (n - (s : ℤ))) ^ 2 ≤
        (s : ℝ) * ∑ j ∈ range s, (tentQ K (n - (j : ℤ)) - tentQ K (n - (j : ℤ) - 1)) ^ 2 := by
    intro n _
    rw [htel n]
    have h := sq_sum_le_card_mul_sum_sq (s := range s)
      (f := fun j => tentQ K (n - (j : ℤ)) - tentQ K (n - (j : ℤ) - 1))
    simpa only [card_range] using h
  calc ∑ n ∈ S, (tentQ K n - tentQ K (n - (s : ℤ))) ^ 2
      ≤ ∑ n ∈ S, ((s : ℝ) * ∑ j ∈ range s, (tentQ K (n - (j : ℤ)) - tentQ K (n - (j : ℤ) - 1)) ^ 2) :=
        sum_le_sum hcs
    _ = (s : ℝ) * ∑ j ∈ range s, ∑ n ∈ S, (tentQ K (n - (j : ℤ)) - tentQ K (n - (j : ℤ) - 1)) ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ (s : ℝ) * ∑ _j ∈ range s, (2 * (K : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg s)
        let S' : Finset ℤ := S.image (fun n => n - (j : ℤ))
        have hbij : ∑ n ∈ S, (tentQ K (n - (j : ℤ)) - tentQ K (n - (j : ℤ) - 1)) ^ 2 =
            ∑ m ∈ S', (tentQ K m - tentQ K (m - 1)) ^ 2 := by
          dsimp only [S']
          rw [sum_image (by intro a _ b _ hab; exact sub_left_inj.mp hab)]
        rw [hbij]
        exact tentQ_diff_one_sum_sq K S'
    _ = 2 * (K : ℝ) * (s : ℝ) ^ 2 := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

private lemma tentQ_diff_int_sum_sq (K : ℕ) (s : ℤ) (S : Finset ℤ) :
    ∑ n ∈ S, (tentQ K n - tentQ K (n - s)) ^ 2 ≤ 2 * (K : ℝ) * (s : ℝ) ^ 2 := by
  by_cases hs : 0 ≤ s
  · lift s to ℕ using hs
    simpa only [Int.cast_natCast] using tentQ_diff_nat_sum_sq K s S
  · have hneg : 0 ≤ -s := by omega
    lift -s to ℕ using hneg with t ht
    have hs_eq : s = -(t : ℤ) := by omega
    rw [hs_eq]
    let S' : Finset ℤ := S.image (fun n => n + (t : ℤ))
    have hbij : ∑ n ∈ S, (tentQ K n - tentQ K (n - -(t : ℤ))) ^ 2 =
        ∑ m ∈ S', (tentQ K m - tentQ K (m - (t : ℤ))) ^ 2 := by
      dsimp only [S']
      rw [sum_image (by intro a _ b _ hab; exact add_right_cancel hab)]
      refine sum_congr rfl fun n _ => ?_
      rw [show n + (t : ℤ) - (t : ℤ) = n by omega, show n - -(t : ℤ) = n + (t : ℤ) by omega]
      ring
    rw [hbij]
    have h := tentQ_diff_nat_sum_sq K t S'
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using h

private def tentP (K : ℕ) (n : ℤ) : ℝ := (tentQ K n) ^ 2 / tentZ K

private lemma tentP_nonneg {K : ℕ} (hK : 1 ≤ K) (n : ℤ) : 0 ≤ tentP K n :=
  div_nonneg (sq_nonneg _) (le_of_lt (tentZ_pos hK))

private lemma tentP_eq_zero_of_ge (K : ℕ) (n : ℤ) (h : (K : ℤ) ≤ |n|) : tentP K n = 0 := by
  unfold tentP
  rw [tentQ_eq_zero_of_ge K n h, zero_pow (by norm_num), zero_div]

private lemma tentP_sum_eq_one {K : ℕ} (hK : 1 ≤ K) :
    ∑ n ∈ Icc (-(K : ℤ)) K, tentP K n = 1 := by
  unfold tentP
  rw [← sum_div]
  exact div_self (ne_of_gt (tentZ_pos hK))

private lemma tentP_mean_zero (K : ℕ) :
    ∑ n ∈ Icc (-(K : ℤ)) K, tentP K n * (n : ℝ) = 0 := by
  have hneg : ∑ n ∈ Icc (-(K : ℤ)) K, tentP K n * (n : ℝ) =
      -(∑ n ∈ Icc (-(K : ℤ)) K, tentP K n * (n : ℝ)) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_Icc] at hn ⊢; omega
    · intro a _ b _ hab; omega
    · intro b hb
      exact ⟨-b, by simp only [mem_Icc] at hb ⊢; omega, neg_neg b⟩
    · intro n _
      unfold tentP
      rw [tentQ_neg, Int.cast_neg]
      ring
  linarith

private lemma tentP_hellinger_ge {K : ℕ} (hK : 1 ≤ K) (s : ℤ) :
    1 - 3 * (s : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) ≤
      ∑ n ∈ Icc (-(K : ℤ)) K, Real.sqrt (tentP K n * tentP K (n - s)) := by
  let I : Finset ℤ := Icc (-(K : ℤ)) K
  let S : Finset ℤ := I ∪ I.image (fun n => n + s)
  have hZpos : 0 < tentZ K := tentZ_pos hK
  have hsqrt : ∀ n : ℤ, Real.sqrt (tentP K n * tentP K (n - s)) =
      tentQ K n * tentQ K (n - s) / tentZ K := by
    intro n
    unfold tentP
    rw [div_mul_div_comm, ← mul_pow, ← sq, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (tentQ_nonneg K n) (tentQ_nonneg K (n - s))),
      Real.sqrt_sq (le_of_lt hZpos)]
  have hsum_ext : ∑ n ∈ I, Real.sqrt (tentP K n * tentP K (n - s)) =
      ∑ n ∈ S, tentQ K n * tentQ K (n - s) / tentZ K := by
    rw [sum_congr rfl (fun n _ => hsqrt n)]
    refine sum_subset subset_union_left ?_
    intro n _ hn
    have h0 : tentQ K n = 0 := tentQ_eq_zero_of_ge K n (by
      simp only [I, mem_Icc, not_and_or, not_le] at hn; rw [le_abs]; omega)
    rw [h0, zero_mul, zero_div]
  have hsum1 : ∑ n ∈ S, (tentQ K n) ^ 2 = tentZ K := by
    symm
    refine sum_subset subset_union_left ?_
    intro n _ hn
    have h0 : tentQ K n = 0 := tentQ_eq_zero_of_ge K n (by
      simp only [mem_Icc, not_and_or, not_le] at hn; rw [le_abs]; omega)
    rw [h0, zero_pow (by norm_num)]
  have hsum2 : ∑ n ∈ S, (tentQ K (n - s)) ^ 2 = tentZ K := by
    have hshift : ∑ n ∈ I.image (fun m => m + s), (tentQ K (n - s)) ^ 2 = tentZ K := by
      rw [sum_image (by intro a _ b _ hab; exact add_right_cancel hab)]
      exact sum_congr rfl fun m _ => by rw [show m + s - s = m by omega]
    rw [← hshift]
    symm
    refine sum_subset subset_union_right ?_
    intro n _ hn
    have h0 : tentQ K (n - s) = 0 := tentQ_eq_zero_of_ge K (n - s) (by
      by_contra hlt
      apply hn
      have hlt' : |n - s| < (K : ℤ) := not_le.mp hlt
      have hab := abs_lt.mp hlt'
      exact mem_image.mpr ⟨n - s, mem_Icc.mpr (by omega), by omega⟩)
    rw [h0, zero_pow (by norm_num)]
  have hid : ∑ n ∈ S, tentQ K n * tentQ K (n - s) / tentZ K =
      1 - (∑ n ∈ S, (tentQ K n - tentQ K (n - s)) ^ 2) / (2 * tentZ K) := by
    have hlin : ∀ n ∈ S, tentQ K n * tentQ K (n - s) =
        ((tentQ K n) ^ 2 + (tentQ K (n - s)) ^ 2 - (tentQ K n - tentQ K (n - s)) ^ 2) / 2 := by
      intro n _; ring
    rw [← sum_div, sum_congr rfl hlin, ← sum_div, sum_sub_distrib, sum_add_distrib,
      hsum1, hsum2]
    have hZne : tentZ K ≠ 0 := ne_of_gt hZpos
    have h2 : (tentZ K + tentZ K - ∑ n ∈ S, (tentQ K n - tentQ K (n - s)) ^ 2) / 2 / tentZ K =
        (2 * tentZ K) / (2 * tentZ K) -
          (∑ n ∈ S, (tentQ K n - tentQ K (n - s)) ^ 2) / (2 * tentZ K) := by
      ring
    rw [h2, div_self (by positivity)]
  rw [hsum_ext, hid]
  have hdiff := tentQ_diff_int_sum_sq K s S
  have hZge := tentZ_ge K
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hfrac : (∑ n ∈ S, (tentQ K n - tentQ K (n - s)) ^ 2) / (2 * tentZ K) ≤
      3 * (s : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (∑ n ∈ S, (tentQ K n - tentQ K (n - s)) ^ 2) * (2 * (K : ℝ) ^ 2) ≤
        (2 * (K : ℝ) * (s : ℝ) ^ 2) * (2 * (K : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hdiff (by positivity)
    have hmul2 : (2 * (K : ℝ) * (s : ℝ) ^ 2) * (2 * (K : ℝ) ^ 2) =
        3 * (s : ℝ) ^ 2 * (2 * ((2 / 3 : ℝ) * (K : ℝ) ^ 3)) := by ring
    have hmul3 : 3 * (s : ℝ) ^ 2 * (2 * ((2 / 3 : ℝ) * (K : ℝ) ^ 3)) ≤
        3 * (s : ℝ) ^ 2 * (2 * tentZ K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZge (by norm_num)) (by positivity)
    linarith
  linarith

private lemma prod_sub_ge_one_sub_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hi0 : 0 ≤ a i := ha0 i (mem_insert_self i s)
    have hi1 : a i ≤ 1 := ha1 i (mem_insert_self i s)
    have hs0 : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha0 j (mem_insert_of_mem hj)
    have hs1 : ∀ j ∈ s, a j ≤ 1 := fun j hj => ha1 j (mem_insert_of_mem hj)
    have hih := ih hs0 hs1
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, a j := sum_nonneg hs0
    have hmul : (1 - a i) * (1 - ∑ j ∈ s, a j) ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private def boxZ (D K : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset (fun _ : Fin D => Icc (-(K : ℤ)) K)

private def prodTent (D K : ℕ) (x : Fin D → ℤ) : ℝ :=
  ∏ i : Fin D, tentP K (x i)

private lemma prodTent_nonneg {D K : ℕ} (hK : 1 ≤ K) (x : Fin D → ℤ) :
    0 ≤ prodTent D K x :=
  prod_nonneg fun i _ => tentP_nonneg hK (x i)

private lemma prodTent_eq_zero_of_not_mem {D K : ℕ} {x : Fin D → ℤ} (hx : x ∉ boxZ D K) :
    prodTent D K x = 0 := by
  simp only [boxZ, Fintype.mem_piFinset, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  unfold prodTent
  refine prod_eq_zero (mem_univ i) ?_
  exact tentP_eq_zero_of_ge K (x i) (by simp only [mem_Icc, not_and_or, not_le] at hi; rw [le_abs]; omega)

private lemma prodTent_sum_eq_one {D K : ℕ} (hK : 1 ≤ K) :
    ∑ x ∈ boxZ D K, prodTent D K x = 1 := by
  unfold boxZ prodTent
  rw [← Finset.prod_univ_sum]
  exact prod_eq_one fun i _ => tentP_sum_eq_one hK

private lemma prodTent_mean_zero {D K : ℕ} (_hK : 1 ≤ K) (i0 : Fin D) :
    ∑ x ∈ boxZ D K, prodTent D K x * (x i0 : ℝ) = 0 := by
  have hfac : ∀ x : Fin D → ℤ,
      prodTent D K x * (x i0 : ℝ) =
        ∏ i : Fin D, (if i = i0 then tentP K (x i) * (x i : ℝ) else tentP K (x i)) := by
    intro x
    unfold prodTent
    rw [← prod_erase_mul univ _ (mem_univ i0), ← prod_erase_mul univ _ (mem_univ i0)]
    simp only [↓reduceIte]
    have hcongr : ∏ i ∈ univ.erase i0,
        (if i = i0 then tentP K (x i) * (x i : ℝ) else tentP K (x i)) =
        ∏ i ∈ univ.erase i0, tentP K (x i) := by
      refine prod_congr rfl fun i hi => ?_
      have hne : i ≠ i0 := (mem_erase.mp hi).1
      simp only [hne, ↓reduceIte]
    rw [hcongr]; ring
  rw [sum_congr rfl (fun x _ => hfac x)]
  unfold boxZ
  rw [← Finset.prod_univ_sum (t := fun _ : Fin D => Icc (-(K : ℤ)) K)
    (f := fun i n => if i = i0 then tentP K n * (n : ℝ) else tentP K n)]
  refine prod_eq_zero (mem_univ i0) ?_
  simp only [↓reduceIte]
  exact tentP_mean_zero K

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have hfi : 0 ≤ f i := hf i (mem_insert_self i s)
    have hfgi : f i ≤ g i := hfg i (mem_insert_self i s)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (mem_insert_of_mem hj)
    have hfgs : ∀ j ∈ s, f j ≤ g j := fun j hj => hfg j (mem_insert_of_mem hj)
    exact mul_le_mul hfgi (ih hfs hfgs) (prod_nonneg hfs) (le_trans hfi hfgi)

private lemma prodTent_tv_shift_le {D K : ℕ} (hK : 1 ≤ K) (u : Fin D → ℤ) :
    (1 / 2 : ℝ) * ∑ x ∈ boxZ D K ∪ (boxZ D K).image (fun y => y + u),
        |prodTent D K x - prodTent D K (x - u)| ≤
      Real.sqrt (3 * ∑ i : Fin D, (u i : ℝ) ^ 2) / (K : ℝ) := by
  let S : Finset (Fin D → ℤ) := boxZ D K ∪ (boxZ D K).image (fun y => y + u)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsumP : ∑ x ∈ S, prodTent D K x = 1 := by
    rw [← prodTent_sum_eq_one (D := D) hK]
    symm
    refine sum_subset subset_union_left ?_
    intro x _ hx
    exact prodTent_eq_zero_of_not_mem hx
  have hsumPu : ∑ x ∈ S, prodTent D K (x - u) = 1 := by
    have hshift : ∑ x ∈ (boxZ D K).image (fun y => y + u), prodTent D K (x - u) = 1 := by
      rw [sum_image (by intro a _ b _ hab; exact add_right_cancel hab)]
      rw [sum_congr rfl (fun y _ => by rw [add_sub_cancel_right])]
      exact prodTent_sum_eq_one hK
    rw [← hshift]
    symm
    refine sum_subset subset_union_right ?_
    intro x _ hx
    refine prodTent_eq_zero_of_not_mem ?_
    intro hmem
    exact hx (mem_image.mpr ⟨x - u, hmem, sub_add_cancel x u⟩)
  set rho : ℝ := ∑ x ∈ S, Real.sqrt (prodTent D K x * prodTent D K (x - u))
  have hrho_le1 : rho ≤ 1 := by
    have hle : ∀ x ∈ S, Real.sqrt (prodTent D K x * prodTent D K (x - u)) ≤
        (prodTent D K x + prodTent D K (x - u)) / 2 := by
      intro x _
      have ha := prodTent_nonneg (D := D) hK x
      have hb := prodTent_nonneg (D := D) hK (x - u)
      have hsq : (Real.sqrt (prodTent D K x) - Real.sqrt (prodTent D K (x - u))) ^ 2 ≥ 0 := sq_nonneg _
      rw [Real.sqrt_mul ha]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    calc rho ≤ ∑ x ∈ S, (prodTent D K x + prodTent D K (x - u)) / 2 := sum_le_sum hle
      _ = (∑ x ∈ S, prodTent D K x + ∑ x ∈ S, prodTent D K (x - u)) / 2 := by
          rw [← sum_div, sum_add_distrib]
      _ = 1 := by rw [hsumP, hsumPu]; norm_num
  have hrho_nonneg : 0 ≤ rho := sum_nonneg fun x _ => Real.sqrt_nonneg _
  have hrho_ge : 1 - 3 * (∑ i : Fin D, (u i : ℝ) ^ 2) / (2 * (K : ℝ) ^ 2) ≤ rho := by
    have hprod_eq : rho = ∏ i : Fin D, ∑ n ∈ Icc (-(K : ℤ)) K,
        Real.sqrt (tentP K n * tentP K (n - u i)) := by
      have hsub : rho = ∑ x ∈ boxZ D K, Real.sqrt (prodTent D K x * prodTent D K (x - u)) := by
        symm
        refine sum_subset subset_union_left ?_
        intro x _ hx
        rw [prodTent_eq_zero_of_not_mem hx, zero_mul, Real.sqrt_zero]
      rw [hsub]
      have hpt : ∀ x : Fin D → ℤ,
          Real.sqrt (prodTent D K x * prodTent D K (x - u)) =
            ∏ i : Fin D, Real.sqrt (tentP K (x i) * tentP K (x i - u i)) := by
        intro x
        unfold prodTent
        rw [← prod_mul_distrib]
        have hnn : ∀ i ∈ univ, 0 ≤ tentP K (x i) * tentP K ((x - u) i) :=
          fun i _ => mul_nonneg (tentP_nonneg hK _) (tentP_nonneg hK _)
        have hsq1 : (∏ i : Fin D, Real.sqrt (tentP K (x i) * tentP K (x i - u i))) ^ 2 =
            ∏ i : Fin D, (tentP K (x i) * tentP K ((x - u) i)) := by
          rw [← prod_pow]
          refine prod_congr rfl fun i _ => ?_
          exact Real.sq_sqrt (mul_nonneg (tentP_nonneg hK _) (tentP_nonneg hK _))
        rw [← hsq1, Real.sqrt_sq (prod_nonneg fun i _ => Real.sqrt_nonneg _)]
      rw [sum_congr rfl (fun x _ => hpt x)]
      unfold boxZ
      rw [← Finset.prod_univ_sum (t := fun _ : Fin D => Icc (-(K : ℤ)) K)
        (f := fun i n => Real.sqrt (tentP K n * tentP K (n - u i)))]
    rw [hprod_eq]
    by_cases hbig : 1 ≤ 3 * (∑ i : Fin D, (u i : ℝ) ^ 2) / (2 * (K : ℝ) ^ 2)
    · have hnn : 0 ≤ ∏ i : Fin D, ∑ n ∈ Icc (-(K : ℤ)) K,
          Real.sqrt (tentP K n * tentP K (n - u i)) :=
        prod_nonneg fun i _ => sum_nonneg fun n _ => Real.sqrt_nonneg _
      linarith
    · have hlt_big : 3 * (∑ i : Fin D, (u i : ℝ) ^ 2) / (2 * (K : ℝ) ^ 2) < 1 := not_le.mp hbig
      have ha1 : ∀ i ∈ univ, 3 * (u i : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) ≤ 1 := by
        intro i _
        have hle : (u i : ℝ) ^ 2 ≤ ∑ j : Fin D, (u j : ℝ) ^ 2 :=
          single_le_sum (fun j _ => sq_nonneg (u j : ℝ)) (mem_univ i)
        have h1 : 3 * (u i : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) ≤
            3 * (∑ j : Fin D, (u j : ℝ) ^ 2) / (2 * (K : ℝ) ^ 2) := by
          gcongr
        linarith
      calc 1 - 3 * (∑ i : Fin D, (u i : ℝ) ^ 2) / (2 * (K : ℝ) ^ 2)
          = 1 - ∑ i : Fin D, (3 * (u i : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)) := by
              rw [← sum_div, ← mul_sum]
        _ ≤ ∏ i : Fin D, (1 - 3 * (u i : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)) :=
            prod_sub_ge_one_sub_sum univ _ (fun i _ => by positivity) ha1
        _ ≤ ∏ i : Fin D, ∑ n ∈ Icc (-(K : ℤ)) K, Real.sqrt (tentP K n * tentP K (n - u i)) :=
            prod_le_prod_nonneg univ _ _
              (fun i _ => by linarith [ha1 i (mem_univ i)])
              (fun i _ => tentP_hellinger_ge hK (u i))
  set tv : ℝ := (1 / 2 : ℝ) * ∑ x ∈ S, |prodTent D K x - prodTent D K (x - u)|
  have htv_sq : tv ^ 2 ≤ 2 * (1 - rho) := by
    have hcs : (∑ x ∈ S, |prodTent D K x - prodTent D K (x - u)|) ^ 2 ≤
        (∑ x ∈ S, (Real.sqrt (prodTent D K x) - Real.sqrt (prodTent D K (x - u))) ^ 2) *
        (∑ x ∈ S, (Real.sqrt (prodTent D K x) + Real.sqrt (prodTent D K (x - u))) ^ 2) := by
      have hfactor : ∀ x ∈ S, |prodTent D K x - prodTent D K (x - u)| =
          |Real.sqrt (prodTent D K x) - Real.sqrt (prodTent D K (x - u))| *
          (Real.sqrt (prodTent D K x) + Real.sqrt (prodTent D K (x - u))) := by
        intro x _
        have ha := prodTent_nonneg (D := D) hK x
        have hb := prodTent_nonneg (D := D) hK (x - u)
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
        congr 1
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      rw [sum_congr rfl hfactor]
      have h := sum_mul_sq_le_sq_mul_sq S
        (fun x => |Real.sqrt (prodTent D K x) - Real.sqrt (prodTent D K (x - u))|)
        (fun x => Real.sqrt (prodTent D K x) + Real.sqrt (prodTent D K (x - u)))
      simpa only [sq_abs] using h
    have hminus : ∑ x ∈ S, (Real.sqrt (prodTent D K x) - Real.sqrt (prodTent D K (x - u))) ^ 2 =
        2 - 2 * rho := by
      have heq : ∀ x ∈ S, (Real.sqrt (prodTent D K x) - Real.sqrt (prodTent D K (x - u))) ^ 2 =
          prodTent D K x + prodTent D K (x - u) -
            2 * Real.sqrt (prodTent D K x * prodTent D K (x - u)) := by
        intro x _
        have ha := prodTent_nonneg (D := D) hK x
        have hb := prodTent_nonneg (D := D) hK (x - u)
        rw [Real.sqrt_mul ha]
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      rw [sum_congr rfl heq, sum_sub_distrib, sum_add_distrib, ← mul_sum, hsumP, hsumPu]
      ring
    have hplus : ∑ x ∈ S, (Real.sqrt (prodTent D K x) + Real.sqrt (prodTent D K (x - u))) ^ 2 =
        2 + 2 * rho := by
      have heq : ∀ x ∈ S, (Real.sqrt (prodTent D K x) + Real.sqrt (prodTent D K (x - u))) ^ 2 =
          prodTent D K x + prodTent D K (x - u) +
            2 * Real.sqrt (prodTent D K x * prodTent D K (x - u)) := by
        intro x _
        have ha := prodTent_nonneg (D := D) hK x
        have hb := prodTent_nonneg (D := D) hK (x - u)
        rw [Real.sqrt_mul ha]
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      rw [sum_congr rfl heq, sum_add_distrib, sum_add_distrib, ← mul_sum, hsumP, hsumPu]
      ring
    rw [hminus, hplus] at hcs
    dsimp only [tv]
    nlinarith
  have htv_sq2 : tv ^ 2 ≤ (Real.sqrt (3 * ∑ i : Fin D, (u i : ℝ) ^ 2) / (K : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have h1 : 2 * (1 - rho) ≤ 3 * (∑ i : Fin D, (u i : ℝ) ^ 2) / (K : ℝ) ^ 2 := by
      have h1a : 2 * (1 - rho) ≤ 2 * (3 * (∑ i : Fin D, (u i : ℝ) ^ 2) / (2 * (K : ℝ) ^ 2)) := by
        linarith
      have h1b : 2 * (3 * (∑ i : Fin D, (u i : ℝ) ^ 2) / (2 * (K : ℝ) ^ 2)) =
          3 * (∑ i : Fin D, (u i : ℝ) ^ 2) / (K : ℝ) ^ 2 := by ring
      linarith
    exact le_trans htv_sq h1
  have htv_nn : 0 ≤ tv := mul_nonneg (by norm_num) (sum_nonneg fun x _ => abs_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (3 * ∑ i : Fin D, (u i : ℝ) ^ 2) / (K : ℝ) := by positivity
  nlinarith

-- ============================================================
-- BLOCK 3: KARINGULA-LOVETT SPLITTING AND SHIFTED PULLBACK
-- ============================================================

private abbrev State (D N : ℕ) := (Fin D → ℤ) × (Fin N → Bool)

private lemma min_max_lip (a b a' b' : ℝ) :
    |min a b - min a' b'| + |max a b - max a' b'| ≤ |a - a'| + |b - b'| := by
  have h1 : ∀ x y x' y' : ℝ, x ≤ y → y' ≤ x' →
      |x - y'| + |y - x'| ≤ |x - x'| + |y - y'| := by
    intro x y x' y' hxy hxy'
    rcases le_total x y' with h1 | h1 <;> rcases le_total y x' with h2 | h2
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith [neg_le_abs (y - y')]
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - y'), abs_of_nonneg (by linarith : 0 ≤ y - x'),
        abs_of_nonneg (by linarith : 0 ≤ y - y')]
      linarith [le_abs_self (x - x')]
  rcases le_total a b with hab | hab <;> rcases le_total a' b' with hab' | hab'
  · rw [min_eq_left hab, min_eq_left hab', max_eq_right hab, max_eq_right hab']
  · rw [min_eq_left hab, min_eq_right hab', max_eq_right hab, max_eq_left hab']
    exact h1 a b a' b' hab hab'
  · rw [min_eq_right hab, min_eq_left hab', max_eq_left hab, max_eq_right hab']
    have := h1 b a b' a' hab hab'
    linarith
  · rw [min_eq_right hab, min_eq_right hab', max_eq_left hab, max_eq_left hab']
    linarith

private def IsProb {D N : ℕ} (P : State D N →₀ ℝ) : Prop :=
  (∀ s, 0 ≤ P s) ∧ ∑ s ∈ P.support, P s = 1

private def shiftX {D N : ℕ} (w : Fin D → ℤ) (s : State D N) : State D N :=
  (s.1 + w, s.2)

private lemma shiftX_inj {D N : ℕ} (w : Fin D → ℤ) :
    Function.Injective (shiftX (D := D) (N := N) w) := by
  intro a b hab
  unfold shiftX at hab
  cases a; cases b
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext (add_right_cancel hab.1) hab.2

private def shiftDist {D N : ℕ} (P : State D N →₀ ℝ) (w : Fin D → ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s ∈ P.support ∪ P.support.image (shiftX w), |P s - P (s.1 - w, s.2)|

private lemma shiftDist_eq_of_subset {D N : ℕ} (P : State D N →₀ ℝ) (w : Fin D → ℤ)
    {T : Finset (State D N)} (hT : P.support ∪ P.support.image (shiftX w) ⊆ T) :
    shiftDist P w = (1 / 2 : ℝ) * ∑ s ∈ T, |P s - P (s.1 - w, s.2)| := by
  unfold shiftDist
  congr 1
  refine sum_subset hT ?_
  intro s _ hs
  have h1 : s ∉ P.support := fun h => hs (mem_union_left _ h)
  have h2 : (s.1 - w, s.2) ∉ P.support := by
    intro h
    apply hs
    refine mem_union_right _ (mem_image.mpr ⟨(s.1 - w, s.2), h, ?_⟩)
    unfold shiftX
    exact Prod.ext (sub_add_cancel s.1 w) rfl
  rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2, sub_self, abs_zero]

private lemma shiftDist_neg {D N : ℕ} (P : State D N →₀ ℝ) (w : Fin D → ℤ) :
    shiftDist P (-w) = shiftDist P w := by
  let T := P.support ∪ P.support.image (shiftX w) ∪ P.support.image (shiftX (-w))
  rw [shiftDist_eq_of_subset P (-w) (T := T) (by
    intro s hs; simp only [T, mem_union] at hs ⊢; tauto)]
  rw [shiftDist_eq_of_subset P w (T := T) (by
    intro s hs
    simp only [T, mem_union] at hs ⊢
    rcases hs with h | h
    · left; left; exact h
    · left; right; exact h)]
  congr 1
  let T' := T.image (shiftX w)
  have hsub : P.support ∪ P.support.image (shiftX w) ⊆ T' := by
    intro s hs
    simp only [T', mem_image]
    rcases mem_union.mp hs with h | h
    · refine ⟨(s.1 - w, s.2), ?_, Prod.ext (sub_add_cancel s.1 w) rfl⟩
      simp only [T, mem_union]
      right
      exact mem_image.mpr ⟨s, h, Prod.ext (by dsimp only [shiftX]; abel) rfl⟩
    · rcases mem_image.mp h with ⟨p, hp, rfl⟩
      refine ⟨p, ?_, rfl⟩
      simp only [T, mem_union]
      left; left; exact hp
  have heq : ∑ s ∈ T, |P s - P (s.1 - -w, s.2)| = ∑ s ∈ T', |P s - P (s.1 - w, s.2)| := by
    dsimp only [T']
    rw [sum_image (fun a _ b _ hab => shiftX_inj w hab)]
    refine sum_congr rfl fun s _ => ?_
    unfold shiftX
    rw [add_sub_cancel_right, sub_neg_eq_add, abs_sub_comm]
  rw [heq]
  have h1 := shiftDist_eq_of_subset P w (T := T') hsub
  have h2 := shiftDist_eq_of_subset P w (T := T) (by
    intro s hs; simp only [T, mem_union] at hs ⊢; tauto)
  linarith

private def splitFun {D N : ℕ} (P : State D N →₀ ℝ) (k : Fin N) (u : Fin D → ℤ)
    (s : State D N) : ℝ :=
  if s.2 k then
    (1 / 2 : ℝ) * max (P (s.1 - u, Function.update s.2 k false))
      (P (s.1 + u, Function.update s.2 k false))
  else
    (1 / 2 : ℝ) * min (P (s.1 - u, s.2)) (P (s.1 + u, s.2))

private def splitCand {D N : ℕ} (P : State D N →₀ ℝ) (k : Fin N) (u : Fin D → ℤ) :
    Finset (State D N) :=
  let T := P.support.image (shiftX u) ∪ P.support.image (shiftX (-u))
  T ∪ T.image (fun s => (s.1, Function.update s.2 k true))

private def splitDist {D N : ℕ} (P : State D N →₀ ℝ) (k : Fin N) (u : Fin D → ℤ) :
    State D N →₀ ℝ :=
  Finsupp.onFinset (splitCand P k u) (splitFun P k u) (by
    intro s hs
    unfold splitFun at hs
    unfold splitCand
    by_cases hsk : s.2 k = true
    · simp only [hsk, ↓reduceIte] at hs
      have hne : P (s.1 - u, Function.update s.2 k false) ≠ 0 ∨
          P (s.1 + u, Function.update s.2 k false) ≠ 0 := by
        by_contra h0
        push Not at h0
        rw [h0.1, h0.2, max_self, mul_zero] at hs
        exact hs rfl
      refine mem_union_right _ (mem_image.mpr ⟨(s.1, Function.update s.2 k false), ?_, ?_⟩)
      · rcases hne with h1 | h2
        · refine mem_union_left _ (mem_image.mpr ⟨(s.1 - u, Function.update s.2 k false),
            Finsupp.mem_support_iff.mpr h1, Prod.ext (sub_add_cancel s.1 u) rfl⟩)
        · refine mem_union_right _ (mem_image.mpr ⟨(s.1 + u, Function.update s.2 k false),
            Finsupp.mem_support_iff.mpr h2, Prod.ext (by dsimp only [shiftX]; abel) rfl⟩)
      · refine Prod.ext rfl (funext fun j => ?_)
        by_cases hjk : j = k
        · subst hjk; simp [hsk]
        · simp [Function.update, hjk]
    · have hskf : s.2 k = false := by cases h : s.2 k <;> simp_all
      simp only [hskf, Bool.false_eq_true, ↓reduceIte] at hs
      have hne : P (s.1 - u, s.2) ≠ 0 ∨ P (s.1 + u, s.2) ≠ 0 := by
        by_contra h0
        push Not at h0
        rw [h0.1, h0.2, min_self, mul_zero] at hs
        exact hs rfl
      refine mem_union_left _ ?_
      rcases hne with h1 | h2
      · refine mem_union_left _ (mem_image.mpr ⟨(s.1 - u, s.2),
          Finsupp.mem_support_iff.mpr h1, Prod.ext (sub_add_cancel s.1 u) rfl⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨(s.1 + u, s.2),
          Finsupp.mem_support_iff.mpr h2, Prod.ext (by dsimp only [shiftX]; abel) rfl⟩)
  )

private lemma splitDist_apply {D N : ℕ} (P : State D N →₀ ℝ) (k : Fin N) (u : Fin D → ℤ)
    (s : State D N) : splitDist P k u s = splitFun P k u s := rfl

private lemma splitDist_nonneg {D N : ℕ} {P : State D N →₀ ℝ} (hP : ∀ s, 0 ≤ P s)
    (k : Fin N) (u : Fin D → ℤ) (s : State D N) : 0 ≤ splitDist P k u s := by
  rw [splitDist_apply]
  unfold splitFun
  split_ifs
  · exact mul_nonneg (by norm_num) (le_max_of_le_left (hP _))
  · exact mul_nonneg (by norm_num) (le_min (hP _) (hP _))

private lemma splitDist_sum_pair {D N : ℕ} (P : State D N →₀ ℝ) (k : Fin N) (u : Fin D → ℤ)
    (T : Finset (State D N))
    (_hT_sub : P.support.image (shiftX u) ∪ P.support.image (shiftX (-u)) ⊆ T)
    (hT_false : ∀ s ∈ T, s.2 k = false)
    (F : State D N → ℝ)
    (hF_zero : ∀ s, s ∉ T ∪ T.image (fun p => (p.1, Function.update p.2 k true)) → F s = 0) :
    ∑ s ∈ T ∪ T.image (fun p => (p.1, Function.update p.2 k true)), F s =
      ∑ s ∈ T, (F s + F (s.1, Function.update s.2 k true)) := by
  have hdisj : Disjoint T (T.image (fun p => (p.1, Function.update p.2 k true))) := by
    rw [disjoint_left]
    intro s hsT hsImg
    rcases mem_image.mp hsImg with ⟨p, _, rfl⟩
    have h1 := hT_false _ hsT
    simp only [Function.update_self] at h1
    exact Bool.noConfusion h1
  have hinj : ∀ a ∈ T, ∀ b ∈ T,
      (a.1, Function.update a.2 k true) = (b.1, Function.update b.2 k true) → a = b := by
    intro a ha b hb hab
    cases a with | mk ax ab =>
    cases b with | mk bx bb =>
    simp only [Prod.mk.injEq] at hab
    refine Prod.ext hab.1 (funext fun j => ?_)
    by_cases hjk : j = k
    · subst hjk
      rw [hT_false _ ha, hT_false _ hb]
    · have := congr_fun hab.2 j
      simpa only [Function.update, hjk, ↓reduceDIte] using this
  rw [sum_union hdisj, sum_image hinj, ← sum_add_distrib]

private lemma splitDist_support_sub {D N : ℕ} (P : State D N →₀ ℝ) (k : Fin N) (u : Fin D → ℤ)
    (T : Finset (State D N))
    (hT_sub : P.support.image (shiftX u) ∪ P.support.image (shiftX (-u)) ⊆ T) :
    (splitDist P k u).support ⊆ T ∪ T.image (fun p => (p.1, Function.update p.2 k true)) := by
  intro s hs
  have hc : s ∈ splitCand P k u := Finsupp.support_onFinset_subset hs
  unfold splitCand at hc
  rcases mem_union.mp hc with h1 | h2
  · exact mem_union_left _ (hT_sub h1)
  · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩
    exact mem_union_right _ (mem_image.mpr ⟨p, hT_sub hp, rfl⟩)

private lemma splitDist_isProb {D N : ℕ} {P : State D N →₀ ℝ} (hP : IsProb P)
    (k : Fin N) (u : Fin D → ℤ) (hfresh : ∀ s ∈ P.support, s.2 k = false) :
    IsProb (splitDist P k u) := by
  refine ⟨splitDist_nonneg hP.1 k u, ?_⟩
  let T := P.support.image (shiftX u) ∪ P.support.image (shiftX (-u))
  have hT_false : ∀ s ∈ T, s.2 k = false := by
    intro s hs
    rcases mem_union.mp hs with h1 | h2
    · rcases mem_image.mp h1 with ⟨p, hp, rfl⟩; exact hfresh p hp
    · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩; exact hfresh p hp
  have hsub := splitDist_support_sub P k u T subset_rfl
  rw [sum_subset hsub (fun s _ hs => Finsupp.notMem_support_iff.mp hs)]
  rw [splitDist_sum_pair P k u T subset_rfl hT_false (fun s => splitDist P k u s)
    (fun s hs => Finsupp.notMem_support_iff.mp (fun h => hs (hsub h)))]
  have hpair : ∀ s ∈ T, splitDist P k u s + splitDist P k u (s.1, Function.update s.2 k true) =
      (1 / 2 : ℝ) * (P (s.1 - u, s.2) + P (s.1 + u, s.2)) := by
    intro s hs
    have hsf := hT_false s hs
    rw [splitDist_apply, splitDist_apply]
    unfold splitFun
    have hupd : Function.update (Function.update s.2 k true) k false = s.2 := by
      funext j
      by_cases hjk : j = k
      · subst hjk; simp [hsf]
      · simp [Function.update, hjk]
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, Function.update_self, hupd]
    linarith [min_add_max (P (s.1 - u, s.2)) (P (s.1 + u, s.2))]
  rw [sum_congr rfl hpair, ← mul_sum, sum_add_distrib]
  have hsum1 : ∑ s ∈ T, P (s.1 - u, s.2) = 1 := by
    have hsub1 : P.support.image (shiftX u) ⊆ T := subset_union_left
    rw [← sum_subset hsub1 (fun s _ hs => by
      refine Finsupp.notMem_support_iff.mp fun h => hs ?_
      exact mem_image.mpr ⟨(s.1 - u, s.2), h, Prod.ext (sub_add_cancel s.1 u) rfl⟩)]
    rw [sum_image (fun a _ b _ hab => shiftX_inj u hab)]
    have hc1 : ∀ p ∈ P.support, P ((shiftX u p).1 - u, (shiftX u p).2) = P p := fun p _ => by
      congr 1; exact Prod.ext (by dsimp only [shiftX]; abel) rfl
    rw [sum_congr rfl hc1]
    exact hP.2
  have hsum2 : ∑ s ∈ T, P (s.1 + u, s.2) = 1 := by
    have hsub2 : P.support.image (shiftX (-u)) ⊆ T := subset_union_right
    rw [← sum_subset hsub2 (fun s _ hs => by
      refine Finsupp.notMem_support_iff.mp fun h => hs ?_
      exact mem_image.mpr ⟨(s.1 + u, s.2), h, Prod.ext (by dsimp only [shiftX]; abel) rfl⟩)]
    rw [sum_image (fun a _ b _ hab => shiftX_inj (-u) hab)]
    have hc2 : ∀ p ∈ P.support, P ((shiftX (-u) p).1 + u, (shiftX (-u) p).2) = P p := fun p _ => by
      congr 1; exact Prod.ext (by dsimp only [shiftX]; abel) rfl
    rw [sum_congr rfl hc2]
    exact hP.2
  rw [hsum1, hsum2]; norm_num

private lemma splitDist_fresh {D N : ℕ} (P : State D N →₀ ℝ) (k j : Fin N) (hjk : j ≠ k)
    (u : Fin D → ℤ) (hfj : ∀ s ∈ P.support, s.2 j = false) :
    ∀ s ∈ (splitDist P k u).support, s.2 j = false := by
  intro s hs
  have hc : s ∈ splitCand P k u := Finsupp.support_onFinset_subset hs
  unfold splitCand at hc
  rcases mem_union.mp hc with h1 | h2
  · rcases mem_union.mp h1 with h1a | h1b
    · rcases mem_image.mp h1a with ⟨p, hp, rfl⟩; exact hfj p hp
    · rcases mem_image.mp h1b with ⟨p, hp, rfl⟩; exact hfj p hp
  · rcases mem_image.mp h2 with ⟨q, hq, rfl⟩
    simp only [Function.update, hjk, ↓reduceDIte]
    rcases mem_union.mp hq with h1a | h1b
    · rcases mem_image.mp h1a with ⟨p, hp, rfl⟩; exact hfj p hp
    · rcases mem_image.mp h1b with ⟨p, hp, rfl⟩; exact hfj p hp

private lemma splitDist_meanX {D N : ℕ} {P : State D N →₀ ℝ} (hP : IsProb P)
    (k : Fin N) (u : Fin D → ℤ) (hfresh : ∀ s ∈ P.support, s.2 k = false) (i : Fin D) :
    ∑ s ∈ (splitDist P k u).support, splitDist P k u s * (s.1 i : ℝ) =
      ∑ s ∈ P.support, P s * (s.1 i : ℝ) := by
  let T := P.support.image (shiftX u) ∪ P.support.image (shiftX (-u))
  have hT_false : ∀ s ∈ T, s.2 k = false := by
    intro s hs
    rcases mem_union.mp hs with h1 | h2
    · rcases mem_image.mp h1 with ⟨p, hp, rfl⟩; exact hfresh p hp
    · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩; exact hfresh p hp
  have hsub := splitDist_support_sub P k u T subset_rfl
  rw [sum_subset hsub (fun s _ hs => by rw [Finsupp.notMem_support_iff.mp hs, zero_mul])]
  rw [splitDist_sum_pair P k u T subset_rfl hT_false (fun s => splitDist P k u s * (s.1 i : ℝ))
    (fun s hs => by rw [Finsupp.notMem_support_iff.mp (fun h => hs (hsub h)), zero_mul])]
  have hpair : ∀ s ∈ T,
      splitDist P k u s * (s.1 i : ℝ) +
        splitDist P k u (s.1, Function.update s.2 k true) * (s.1 i : ℝ) =
      (1 / 2 : ℝ) * (P (s.1 - u, s.2) * (s.1 i : ℝ) + P (s.1 + u, s.2) * (s.1 i : ℝ)) := by
    intro s hs
    have hsf := hT_false s hs
    rw [splitDist_apply, splitDist_apply]
    unfold splitFun
    have hupd : Function.update (Function.update s.2 k true) k false = s.2 := by
      funext j
      by_cases hjk : j = k
      · subst hjk; simp [hsf]
      · simp [Function.update, hjk]
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, Function.update_self, hupd]
    have hm := min_add_max (P (s.1 - u, s.2)) (P (s.1 + u, s.2))
    linear_combination (1 / 2 : ℝ) * (s.1 i : ℝ) * hm
  rw [sum_congr rfl hpair, ← mul_sum, sum_add_distrib]
  have hsum1 : ∑ s ∈ T, P (s.1 - u, s.2) * (s.1 i : ℝ) =
      (∑ p ∈ P.support, P p * (p.1 i : ℝ)) + (u i : ℝ) := by
    have hsub1 : P.support.image (shiftX u) ⊆ T := subset_union_left
    rw [← sum_subset hsub1 (fun s _ hs => by
      have h0 : P (s.1 - u, s.2) = 0 := Finsupp.notMem_support_iff.mp fun h => hs
        (mem_image.mpr ⟨(s.1 - u, s.2), h, Prod.ext (sub_add_cancel s.1 u) rfl⟩)
      rw [h0, zero_mul])]
    rw [sum_image (fun a _ b _ hab => shiftX_inj u hab)]
    have hcongr : ∀ p ∈ P.support, P ((shiftX u p).1 - u, (shiftX u p).2) * ((shiftX u p).1 i : ℝ) =
        P p * (p.1 i : ℝ) + P p * (u i : ℝ) := by
      intro p _
      simp only [shiftX, add_sub_cancel_right, Pi.add_apply, Int.cast_add]
      ring
    rw [sum_congr rfl hcongr, sum_add_distrib, ← sum_mul, hP.2, one_mul]
  have hsum2 : ∑ s ∈ T, P (s.1 + u, s.2) * (s.1 i : ℝ) =
      (∑ p ∈ P.support, P p * (p.1 i : ℝ)) - (u i : ℝ) := by
    have hsub2 : P.support.image (shiftX (-u)) ⊆ T := subset_union_right
    rw [← sum_subset hsub2 (fun s _ hs => by
      have h0 : P (s.1 + u, s.2) = 0 := Finsupp.notMem_support_iff.mp fun h => hs
        (mem_image.mpr ⟨(s.1 + u, s.2), h, Prod.ext (by dsimp only [shiftX]; abel) rfl⟩)
      rw [h0, zero_mul])]
    rw [sum_image (fun a _ b _ hab => shiftX_inj (-u) hab)]
    have hcongr : ∀ p ∈ P.support, P ((shiftX (-u) p).1 + u, (shiftX (-u) p).2) * ((shiftX (-u) p).1 i : ℝ) =
        P p * (p.1 i : ℝ) - P p * (u i : ℝ) := by
      intro p _
      have hp1 : ((shiftX (-u) p).1 + u, (shiftX (-u) p).2) = p := Prod.ext (by simp [shiftX]) rfl
      rw [hp1]
      simp only [shiftX, Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg]
      ring
    rw [sum_congr rfl hcongr, sum_sub_distrib, ← sum_mul, hP.2, one_mul]
  rw [hsum1, hsum2]; ring

private lemma splitDist_meanB_ne {D N : ℕ} (P : State D N →₀ ℝ)
    (k j : Fin N) (hjk : j ≠ k) (u : Fin D → ℤ) (hfresh : ∀ s ∈ P.support, s.2 k = false) :
    ∑ s ∈ (splitDist P k u).support, splitDist P k u s * (if s.2 j then (1 : ℝ) else 0) =
      ∑ s ∈ P.support, P s * (if s.2 j then (1 : ℝ) else 0) := by
  let T := P.support.image (shiftX u) ∪ P.support.image (shiftX (-u))
  have hT_false : ∀ s ∈ T, s.2 k = false := by
    intro s hs
    rcases mem_union.mp hs with h1 | h2
    · rcases mem_image.mp h1 with ⟨p, hp, rfl⟩; exact hfresh p hp
    · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩; exact hfresh p hp
  have hsub := splitDist_support_sub P k u T subset_rfl
  rw [sum_subset hsub (fun s _ hs => by rw [Finsupp.notMem_support_iff.mp hs, zero_mul])]
  rw [splitDist_sum_pair P k u T subset_rfl hT_false
    (fun s => splitDist P k u s * (if s.2 j then (1 : ℝ) else 0))
    (fun s hs => by rw [Finsupp.notMem_support_iff.mp (fun h => hs (hsub h)), zero_mul])]
  have hpair : ∀ s ∈ T,
      splitDist P k u s * (if s.2 j then (1 : ℝ) else 0) +
        splitDist P k u (s.1, Function.update s.2 k true) *
          (if Function.update s.2 k true j then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * (P (s.1 - u, s.2) * (if s.2 j then (1 : ℝ) else 0) +
        P (s.1 + u, s.2) * (if s.2 j then (1 : ℝ) else 0)) := by
    intro s hs
    have hsf := hT_false s hs
    rw [splitDist_apply, splitDist_apply]
    unfold splitFun
    have hupd : Function.update (Function.update s.2 k true) k false = s.2 := by
      funext l
      by_cases hlk : l = k
      · subst hlk; simp [hsf]
      · simp [Function.update, hlk]
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, Function.update_self, hupd,
      Function.update_of_ne hjk]
    have hm := min_add_max (P (s.1 - u, s.2)) (P (s.1 + u, s.2))
    linear_combination (1 / 2 : ℝ) * (if s.2 j then (1 : ℝ) else 0) * hm
  rw [sum_congr rfl hpair, ← mul_sum, sum_add_distrib]
  have hsum1 : ∑ s ∈ T, P (s.1 - u, s.2) * (if s.2 j then (1 : ℝ) else 0) =
      ∑ p ∈ P.support, P p * (if p.2 j then (1 : ℝ) else 0) := by
    have hsub1 : P.support.image (shiftX u) ⊆ T := subset_union_left
    rw [← sum_subset hsub1 (fun s _ hs => by
      have h0 : P (s.1 - u, s.2) = 0 := Finsupp.notMem_support_iff.mp fun h => hs
        (mem_image.mpr ⟨(s.1 - u, s.2), h, Prod.ext (sub_add_cancel s.1 u) rfl⟩)
      rw [h0, zero_mul])]
    rw [sum_image (fun a _ b _ hab => shiftX_inj u hab)]
    refine sum_congr rfl fun p _ => ?_
    simp only [shiftX, add_sub_cancel_right]; rfl
  have hsum2 : ∑ s ∈ T, P (s.1 + u, s.2) * (if s.2 j then (1 : ℝ) else 0) =
      ∑ p ∈ P.support, P p * (if p.2 j then (1 : ℝ) else 0) := by
    have hsub2 : P.support.image (shiftX (-u)) ⊆ T := subset_union_right
    rw [← sum_subset hsub2 (fun s _ hs => by
      have h0 : P (s.1 + u, s.2) = 0 := Finsupp.notMem_support_iff.mp fun h => hs
        (mem_image.mpr ⟨(s.1 + u, s.2), h, Prod.ext (by dsimp only [shiftX]; abel) rfl⟩)
      rw [h0, zero_mul])]
    rw [sum_image (fun a _ b _ hab => shiftX_inj (-u) hab)]
    refine sum_congr rfl fun p _ => ?_
    have hp1 : ((shiftX (-u) p).1 + u, (shiftX (-u) p).2) = p := Prod.ext (by simp [shiftX]) rfl
    rw [hp1]; rfl
  rw [hsum1, hsum2]; ring

private lemma splitDist_meanB_eq {D N : ℕ} {P : State D N →₀ ℝ} (hP : IsProb P)
    (k : Fin N) (u : Fin D → ℤ) (hfresh : ∀ s ∈ P.support, s.2 k = false) :
    ∑ s ∈ (splitDist P k u).support, splitDist P k u s * (if s.2 k then (1 : ℝ) else 0) =
      (1 + shiftDist P (u + u)) / 2 := by
  let T := P.support.image (shiftX u) ∪ P.support.image (shiftX (-u))
  have hT_false : ∀ s ∈ T, s.2 k = false := by
    intro s hs
    rcases mem_union.mp hs with h1 | h2
    · rcases mem_image.mp h1 with ⟨p, hp, rfl⟩; exact hfresh p hp
    · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩; exact hfresh p hp
  have hsub := splitDist_support_sub P k u T subset_rfl
  rw [sum_subset hsub (fun s _ hs => by rw [Finsupp.notMem_support_iff.mp hs, zero_mul])]
  rw [splitDist_sum_pair P k u T subset_rfl hT_false
    (fun s => splitDist P k u s * (if s.2 k then (1 : ℝ) else 0))
    (fun s hs => by rw [Finsupp.notMem_support_iff.mp (fun h => hs (hsub h)), zero_mul])]
  have hpair : ∀ s ∈ T,
      splitDist P k u s * (if s.2 k then (1 : ℝ) else 0) +
        splitDist P k u (s.1, Function.update s.2 k true) *
          (if Function.update s.2 k true k then (1 : ℝ) else 0) =
      (1 / 4 : ℝ) * (P (s.1 - u, s.2) + P (s.1 + u, s.2) + |P (s.1 - u, s.2) - P (s.1 + u, s.2)|) := by
    intro s hs
    have hsf := hT_false s hs
    rw [splitDist_apply, splitDist_apply]
    unfold splitFun
    have hupd : Function.update (Function.update s.2 k true) k false = s.2 := by
      funext l
      by_cases hlk : l = k
      · subst hlk; simp [hsf]
      · simp [Function.update, hlk]
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, Function.update_self,
      mul_one, hupd]
    rcases le_total (P (s.1 - u, s.2)) (P (s.1 + u, s.2)) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  rw [sum_congr rfl hpair, ← mul_sum, sum_add_distrib, sum_add_distrib]
  have hsum1 : ∑ s ∈ T, P (s.1 - u, s.2) = 1 := by
    have hsub1 : P.support.image (shiftX u) ⊆ T := subset_union_left
    rw [← sum_subset hsub1 (fun s _ hs => Finsupp.notMem_support_iff.mp fun h => hs
      (mem_image.mpr ⟨(s.1 - u, s.2), h, Prod.ext (sub_add_cancel s.1 u) rfl⟩))]
    rw [sum_image (fun a _ b _ hab => shiftX_inj u hab)]
    have hc1 : ∀ p ∈ P.support, P ((shiftX u p).1 - u, (shiftX u p).2) = P p := fun p _ => by
      congr 1; exact Prod.ext (by dsimp only [shiftX]; abel) rfl
    rw [sum_congr rfl hc1]
    exact hP.2
  have hsum2 : ∑ s ∈ T, P (s.1 + u, s.2) = 1 := by
    have hsub2 : P.support.image (shiftX (-u)) ⊆ T := subset_union_right
    rw [← sum_subset hsub2 (fun s _ hs => Finsupp.notMem_support_iff.mp fun h => hs
      (mem_image.mpr ⟨(s.1 + u, s.2), h, Prod.ext (by dsimp only [shiftX]; abel) rfl⟩))]
    rw [sum_image (fun a _ b _ hab => shiftX_inj (-u) hab)]
    have hc2 : ∀ p ∈ P.support, P ((shiftX (-u) p).1 + u, (shiftX (-u) p).2) = P p := fun p _ => by
      congr 1; exact Prod.ext (by dsimp only [shiftX]; abel) rfl
    rw [sum_congr rfl hc2]
    exact hP.2
  have hsum3 : ∑ s ∈ T, |P (s.1 - u, s.2) - P (s.1 + u, s.2)| = 2 * shiftDist P (u + u) := by
    let T2 := T.image (shiftX (-u))
    have hbij : ∑ s ∈ T, |P (s.1 - u, s.2) - P (s.1 + u, s.2)| =
        ∑ q ∈ T2, |P q - P (q.1 - (-(u + u)), q.2)| := by
      dsimp only [T2]
      rw [sum_image (fun a _ b _ hab => shiftX_inj (-u) hab)]
      refine sum_congr rfl fun s _ => ?_
      have h1 : shiftX (-u) s = (s.1 - u, s.2) := Prod.ext (by dsimp only [shiftX]; abel) rfl
      have h2 : ((shiftX (-u) s).1 - -(u + u), (shiftX (-u) s).2) = (s.1 + u, s.2) :=
        Prod.ext (by dsimp only [shiftX]; abel) rfl
      rw [h2, h1]
    rw [hbij]
    have hsub2 : P.support ∪ P.support.image (shiftX (-(u + u))) ⊆ T2 := by
      intro q hq
      simp only [T2, mem_image]
      rcases mem_union.mp hq with h1 | h2
      · refine ⟨shiftX u q, mem_union_left _ (mem_image.mpr ⟨q, h1, rfl⟩),
          Prod.ext (by simp [shiftX]) rfl⟩
      · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩
        refine ⟨shiftX (-u) p, mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩),
          Prod.ext (by simp [shiftX]; abel) rfl⟩
    have hsd := shiftDist_eq_of_subset P (-(u + u)) hsub2
    rw [shiftDist_neg] at hsd
    linarith
  rw [hsum1, hsum2, hsum3]; ring

private lemma splitDist_shiftDist_le {D N : ℕ} (P : State D N →₀ ℝ)
    (k : Fin N) (u w : Fin D → ℤ) (hfresh : ∀ s ∈ P.support, s.2 k = false) :
    shiftDist (splitDist P k u) w ≤ shiftDist P w := by
  let Q := splitDist P k u
  let T0 := P.support.image (shiftX u) ∪ P.support.image (shiftX (-u))
  let T := T0 ∪ T0.image (shiftX w)
  have hT_false : ∀ s ∈ T, s.2 k = false := by
    intro s hs
    have hT0_f : ∀ q ∈ T0, q.2 k = false := by
      intro q hq
      rcases mem_union.mp hq with h1 | h2
      · rcases mem_image.mp h1 with ⟨p, hp, rfl⟩; exact hfresh p hp
      · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩; exact hfresh p hp
    rcases mem_union.mp hs with h1 | h2
    · exact hT0_f s h1
    · rcases mem_image.mp h2 with ⟨q, hq, rfl⟩; exact hT0_f q hq
  have hsubT : Q.support ∪ Q.support.image (shiftX w) ⊆
      T ∪ T.image (fun p => (p.1, Function.update p.2 k true)) := by
    intro s hs
    have hQsub := splitDist_support_sub P k u T0 subset_rfl
    rcases mem_union.mp hs with h1 | h2
    · rcases mem_union.mp (hQsub h1) with ha | hb
      · exact mem_union_left _ (mem_union_left _ ha)
      · rcases mem_image.mp hb with ⟨p, hp, rfl⟩
        exact mem_union_right _ (mem_image.mpr ⟨p, mem_union_left _ hp, rfl⟩)
    · rcases mem_image.mp h2 with ⟨q, hq, rfl⟩
      rcases mem_union.mp (hQsub hq) with ha | hb
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨q, ha, rfl⟩))
      · rcases mem_image.mp hb with ⟨p, hp, rfl⟩
        exact mem_union_right _ (mem_image.mpr ⟨shiftX w p, mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩), rfl⟩)
  rw [shiftDist_eq_of_subset Q w hsubT]
  rw [splitDist_sum_pair P k u T subset_union_left hT_false
    (fun s => |Q s - Q (s.1 - w, s.2)|)
    (fun s hs => by
      have h1 : s ∉ Q.support := fun h => hs (hsubT (mem_union_left _ h))
      have h2 : (s.1 - w, s.2) ∉ Q.support := fun h => hs (hsubT (mem_union_right _
        (mem_image.mpr ⟨(s.1 - w, s.2), h, Prod.ext (sub_add_cancel s.1 w) rfl⟩)))
      rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2, sub_self, abs_zero])]
  have hlip : ∀ s ∈ T,
      |Q s - Q (s.1 - w, s.2)| +
        |Q (s.1, Function.update s.2 k true) - Q (s.1 - w, Function.update s.2 k true)| ≤
      (1 / 2 : ℝ) * (|P (s.1 - u, s.2) - P (s.1 - w - u, s.2)| +
        |P (s.1 + u, s.2) - P (s.1 - w + u, s.2)|) := by
    intro s hs
    have hsf := hT_false s hs
    have hupd : Function.update (Function.update s.2 k true) k false = s.2 := by
      funext l
      by_cases hlk : l = k
      · subst hlk; simp [hsf]
      · simp [Function.update, hlk]
    dsimp only [Q]
    rw [splitDist_apply, splitDist_apply, splitDist_apply, splitDist_apply]
    unfold splitFun
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, Function.update_self, hupd]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (min_max_lip _ _ _ _) (by norm_num)
  have hsum_le : ∑ s ∈ T, (|Q s - Q (s.1 - w, s.2)| +
        |Q (s.1, Function.update s.2 k true) - Q (s.1 - w, Function.update s.2 k true)|) ≤
      (1 / 2 : ℝ) * (∑ s ∈ T, |P (s.1 - u, s.2) - P (s.1 - w - u, s.2)| +
        ∑ s ∈ T, |P (s.1 + u, s.2) - P (s.1 - w + u, s.2)|) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum hlip
  have hsum1 : (1 / 2 : ℝ) * ∑ s ∈ T, |P (s.1 - u, s.2) - P (s.1 - w - u, s.2)| = shiftDist P w := by
    let T1 := T.image (shiftX (-u))
    have hsub1 : P.support ∪ P.support.image (shiftX w) ⊆ T1 := by
      intro q hq
      simp only [T1, mem_image]
      rcases mem_union.mp hq with h1 | h2
      · exact ⟨shiftX u q, mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨q, h1, rfl⟩)),
          Prod.ext (by simp [shiftX]) rfl⟩
      · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩
        exact ⟨shiftX w (shiftX u p),
          mem_union_right _ (mem_image.mpr ⟨shiftX u p, mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩), rfl⟩),
          Prod.ext (by simp [shiftX]; abel) rfl⟩
    rw [shiftDist_eq_of_subset P w hsub1]
    congr 1
    dsimp only [T1]
    rw [sum_image (fun a _ b _ hab => shiftX_inj (-u) hab)]
    refine sum_congr rfl fun s _ => ?_
    have h1 : shiftX (-u) s = (s.1 - u, s.2) := Prod.ext (by dsimp only [shiftX]; abel) rfl
    have h2 : ((shiftX (-u) s).1 - w, (shiftX (-u) s).2) = (s.1 - w - u, s.2) :=
      Prod.ext (by dsimp only [shiftX]; abel) rfl
    rw [h2, h1]
  have hsum2 : (1 / 2 : ℝ) * ∑ s ∈ T, |P (s.1 + u, s.2) - P (s.1 - w + u, s.2)| = shiftDist P w := by
    let T2 := T.image (shiftX u)
    have hsub2 : P.support ∪ P.support.image (shiftX w) ⊆ T2 := by
      intro q hq
      simp only [T2, mem_image]
      rcases mem_union.mp hq with h1 | h2
      · exact ⟨shiftX (-u) q, mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨q, h1, rfl⟩)),
          Prod.ext (by simp [shiftX]) rfl⟩
      · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩
        exact ⟨shiftX w (shiftX (-u) p),
          mem_union_right _ (mem_image.mpr ⟨shiftX (-u) p, mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩), rfl⟩),
          Prod.ext (by simp [shiftX]; abel) rfl⟩
    rw [shiftDist_eq_of_subset P w hsub2]
    congr 1
    dsimp only [T2]
    rw [sum_image (fun a _ b _ hab => shiftX_inj u hab)]
    refine sum_congr rfl fun s _ => ?_
    have h1 : shiftX u s = (s.1 + u, s.2) := rfl
    have h2 : ((shiftX u s).1 - w, (shiftX u s).2) = (s.1 - w + u, s.2) :=
      Prod.ext (by dsimp only [shiftX]; abel) rfl
    rw [h2, h1]
  linarith

private lemma splitDist_support_false {D N : ℕ} {P : State D N →₀ ℝ} (hP : ∀ s, 0 ≤ P s)
    (k : Fin N) (u : Fin D → ℤ) {s : State D N}
    (hs : s ∈ (splitDist P k u).support) (hsk : s.2 k = false) :
    (s.1 - u, s.2) ∈ P.support ∧ (s.1 + u, s.2) ∈ P.support := by
  have hne : splitDist P k u s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [splitDist_apply] at hne
  unfold splitFun at hne
  simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hne
  have hm : min (P (s.1 - u, s.2)) (P (s.1 + u, s.2)) ≠ 0 := fun h => hne (by rw [h, mul_zero])
  have hpos : 0 < min (P (s.1 - u, s.2)) (P (s.1 + u, s.2)) :=
    lt_of_le_of_ne (le_min (hP _) (hP _)) (Ne.symm hm)
  exact ⟨Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le hpos (min_le_left _ _))),
    Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le hpos (min_le_right _ _)))⟩

private lemma splitDist_support_true {D N : ℕ} {P : State D N →₀ ℝ} (_hP : ∀ s, 0 ≤ P s)
    (k : Fin N) (u : Fin D → ℤ) {s : State D N}
    (hs : s ∈ (splitDist P k u).support) (hsk : s.2 k = true) :
    (s.1 - u, Function.update s.2 k false) ∈ P.support ∨
      (s.1 + u, Function.update s.2 k false) ∈ P.support := by
  have hne : splitDist P k u s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [splitDist_apply] at hne
  unfold splitFun at hne
  simp only [hsk, ↓reduceIte] at hne
  by_contra h0
  push Not at h0
  rw [Finsupp.notMem_support_iff.mp h0.1, Finsupp.notMem_support_iff.mp h0.2, max_self, mul_zero] at hne
  exact hne rfl

private def InConvHull {D N : ℕ} (S : Finset (State D N))
    (y : Fin D → ℝ) (β : Fin N → ℝ) : Prop :=
  ∃ w : State D N → ℝ,
    (∀ s ∈ S, 0 ≤ w s) ∧
    (∑ s ∈ S, w s = 1) ∧
    (∀ i : Fin D, ∑ s ∈ S, w s * (s.1 i : ℝ) = y i) ∧
    (∀ j : Fin N, ∑ s ∈ S, w s * (if s.2 j then (1 : ℝ) else 0) = β j)

private lemma mean_inConvHull {D N : ℕ} {P : State D N →₀ ℝ} (hP : IsProb P) :
    InConvHull P.support
      (fun i => ∑ s ∈ P.support, P s * (s.1 i : ℝ))
      (fun j => ∑ s ∈ P.support, P s * (if s.2 j then (1 : ℝ) else 0)) :=
  ⟨fun s => P s, fun s _ => hP.1 s, hP.2, fun _ => rfl, fun _ => rfl⟩

private lemma pullback_step {D N : ℕ} {P : State D N →₀ ℝ} (hP : ∀ s, 0 ≤ P s)
    (k : Fin N) (u : Fin D → ℤ) (hfresh : ∀ s ∈ P.support, s.2 k = false)
    {y : Fin D → ℝ} {β : Fin N → ℝ}
    (hconv : InConvHull (splitDist P k u).support y β)
    (hβk : β k ≤ 8 / 13) {q : ℝ} (hq : |q| ≤ 1 / 4) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      InConvHull P.support
        (fun i => y i + (4 / 13 : ℝ) * (q + ε) * (u i : ℝ))
        (Function.update β k 0) := by
  let Q := splitDist P k u
  obtain ⟨w, hw0, hw1, hwy, hwβ⟩ := hconv
  let sgn : State D N → ℤ := fun s =>
    if (s.1 + u, Function.update s.2 k false) ∈ P.support then 1 else -1
  let mapT : State D N → State D N := fun s =>
    (s.1 + sgn s • u, Function.update s.2 k false)
  have hmapT_mem : ∀ s ∈ Q.support, s.2 k = true → mapT s ∈ P.support := by
    intro s hs hsk
    dsimp only [mapT, sgn]
    split_ifs with hmem
    · simpa only [one_zsmul] using hmem
    · rcases splitDist_support_true hP k u hs hsk with hminus | hplus
      · simpa only [neg_smul, one_zsmul, ← sub_eq_add_neg] using hminus
      · exact absurd hplus hmem
  have hsgn_abs : ∀ s, |(sgn s : ℝ)| = 1 := by
    intro s; dsimp only [sgn]; split_ifs <;> norm_num
  let QT := Q.support.filter (fun s => s.2 k = true)
  let QF := Q.support.filter (fun s => s.2 k = false)
  have hβk_eq : β k = ∑ s ∈ QT, w s := by
    rw [← hwβ k]
    have : ∑ s ∈ Q.support, w s * (if s.2 k then (1 : ℝ) else 0) =
        ∑ s ∈ Q.support, if s.2 k = true then w s else 0 := by
      refine sum_congr rfl fun s _ => ?_
      cases s.2 k <;> simp
    rw [this, sum_filter]
  have hα0_eq : 1 - β k = ∑ s ∈ QF, w s := by
    have hpart : ∑ s ∈ QT, w s + ∑ s ∈ QF, w s = ∑ s ∈ Q.support, w s := by
      have hdisj : Disjoint QT QF := by
        rw [disjoint_left]
        intro s h1 h2
        have a1 := (mem_filter.mp h1).2
        have a2 := (mem_filter.mp h2).2
        rw [a1] at a2; exact Bool.noConfusion a2
      have hunion : QT ∪ QF = Q.support := by
        ext s
        simp only [QT, QF, mem_union, mem_filter]
        cases s.2 k <;> simp
      rw [← sum_union hdisj, hunion]
    linarith
  let S1 : ℝ := ∑ s ∈ QT, w s * (sgn s : ℝ)
  have hS1_abs : |S1| ≤ β k := by
    calc |S1| ≤ ∑ s ∈ QT, |w s * (sgn s : ℝ)| := abs_sum_le_sum_abs _ _
      _ = ∑ s ∈ QT, w s := by
          refine sum_congr rfl fun s hs => ?_
          rw [abs_mul, abs_of_nonneg (hw0 s (mem_filter.mp hs).1), hsgn_abs s, mul_one]
      _ = β k := hβk_eq.symm
  let ε : ℝ := if 0 ≤ S1 then 1 else -1
  have hε_sign : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> tauto
  let target : ℝ := (4 / 13 : ℝ) * (q + ε)
  let α0 : ℝ := 1 - β k
  have hα0_pos : 0 < α0 := by linarith
  have hdiff_le : |target - S1| ≤ α0 := by
    have hq_lo : -(1 / 4 : ℝ) ≤ q := (abs_le.mp hq).1
    have hq_hi : q ≤ 1 / 4 := (abs_le.mp hq).2
    have hS1_lo : -β k ≤ S1 := (abs_le.mp hS1_abs).1
    have hS1_hi : S1 ≤ β k := (abs_le.mp hS1_abs).2
    dsimp only [target, ε, α0]
    split_ifs with hS1_nn
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  let t : ℝ := (1 + (target - S1) / α0) / 2
  have ht0 : 0 ≤ t := by
    have h1 : -1 ≤ (target - S1) / α0 := by
      rw [le_div_iff₀ hα0_pos]; linarith [(abs_le.mp hdiff_le).1]
    dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by
    have h1 : (target - S1) / α0 ≤ 1 := by
      rw [div_le_iff₀ hα0_pos]; linarith [(abs_le.mp hdiff_le).2]
    dsimp only [t]; linarith
  have h2t : (2 * t - 1) * α0 = target - S1 := by
    dsimp only [t]
    have hαne : α0 ≠ 0 := ne_of_gt hα0_pos
    calc (2 * ((1 + (target - S1) / α0) / 2) - 1) * α0
        = ((target - S1) / α0) * α0 := by ring
      _ = target - S1 := div_mul_cancel₀ _ hαne
  let w' : State D N → ℝ := fun p =>
    ∑ s ∈ Q.support,
      if s.2 k then
        if p = mapT s then w s else 0
      else
        (if p = (s.1 + u, s.2) then t * w s else 0) +
        (if p = (s.1 - u, s.2) then (1 - t) * w s else 0)
  refine ⟨ε, hε_sign, w', ?_, ?_, ?_, ?_⟩
  · intro p _
    refine sum_nonneg fun s hs => ?_
    have hws := hw0 s hs
    split_ifs <;> nlinarith
  · -- ∑ p ∈ P.support, w' p = 1
    dsimp only [w']
    rw [sum_comm]
    have hinner : ∀ s ∈ Q.support,
        ∑ p ∈ P.support,
          (if s.2 k then if p = mapT s then w s else 0
           else (if p = (s.1 + u, s.2) then t * w s else 0) +
                (if p = (s.1 - u, s.2) then (1 - t) * w s else 0)) = w s := by
      intro s hs
      by_cases hsk : s.2 k = true
      · simp only [hsk, ↓reduceIte, sum_ite_eq', hmapT_mem s hs hsk]
      · have hsf : s.2 k = false := by cases h : s.2 k <;> simp_all
        have hmem := splitDist_support_false hP k u hs hsf
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, sum_add_distrib, sum_ite_eq',
          hmem.1, hmem.2]
        ring
    rw [sum_congr rfl hinner, hw1]
  · -- ∑ p ∈ P.support, w' p * p.1 i = y i + target * u i
    intro i
    dsimp only [w']
    have hswap : ∑ p ∈ P.support,
        (∑ s ∈ Q.support,
          if s.2 k then if p = mapT s then w s else 0
          else (if p = (s.1 + u, s.2) then t * w s else 0) +
               (if p = (s.1 - u, s.2) then (1 - t) * w s else 0)) * (p.1 i : ℝ) =
        ∑ s ∈ Q.support, ∑ p ∈ P.support,
          (if s.2 k then if p = mapT s then w s * (p.1 i : ℝ) else 0
           else (if p = (s.1 + u, s.2) then t * w s * (p.1 i : ℝ) else 0) +
                (if p = (s.1 - u, s.2) then (1 - t) * w s * (p.1 i : ℝ) else 0)) := by
      have h1 : ∀ p ∈ P.support,
          (∑ s ∈ Q.support,
            if s.2 k then if p = mapT s then w s else 0
            else (if p = (s.1 + u, s.2) then t * w s else 0) +
                 (if p = (s.1 - u, s.2) then (1 - t) * w s else 0)) * (p.1 i : ℝ) =
          ∑ s ∈ Q.support,
            (if s.2 k then if p = mapT s then w s * (p.1 i : ℝ) else 0
             else (if p = (s.1 + u, s.2) then t * w s * (p.1 i : ℝ) else 0) +
                  (if p = (s.1 - u, s.2) then (1 - t) * w s * (p.1 i : ℝ) else 0)) := by
        intro p _
        rw [sum_mul]
        refine sum_congr rfl fun s _ => ?_
        split_ifs <;> ring
      rw [sum_congr rfl h1, sum_comm]
    rw [hswap]
    have hinner : ∀ s ∈ Q.support,
        ∑ p ∈ P.support,
          (if s.2 k then if p = mapT s then w s * (p.1 i : ℝ) else 0
           else (if p = (s.1 + u, s.2) then t * w s * (p.1 i : ℝ) else 0) +
                (if p = (s.1 - u, s.2) then (1 - t) * w s * (p.1 i : ℝ) else 0)) =
        w s * (s.1 i : ℝ) +
          (if s.2 k then w s * (sgn s : ℝ) else (2 * t - 1) * w s) * (u i : ℝ) := by
      intro s hs
      by_cases hsk : s.2 k = true
      · simp only [hsk, ↓reduceIte, sum_ite_eq', hmapT_mem s hs hsk]
        have hmap1 : ((mapT s).1 i : ℝ) = (s.1 i : ℝ) + (sgn s : ℝ) * (u i : ℝ) := by
          dsimp only [mapT, sgn]
          split_ifs
          · simp only [one_zsmul, Pi.add_apply, Int.cast_add, Int.cast_one, one_mul]
          · simp only [neg_smul, one_zsmul, Pi.add_apply, Pi.neg_apply, Int.cast_add,
              Int.cast_neg, Int.cast_one]; ring
        rw [hmap1]; ring
      · have hsf : s.2 k = false := by cases h : s.2 k <;> simp_all
        have hmem := splitDist_support_false hP k u hs hsf
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, sum_add_distrib, sum_ite_eq',
          hmem.1, hmem.2, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
        ring
    rw [sum_congr rfl hinner, sum_add_distrib, hwy i, ← sum_mul]
    have hcoeff : ∑ s ∈ Q.support, (if s.2 k then w s * (sgn s : ℝ) else (2 * t - 1) * w s) =
        S1 + (2 * t - 1) * α0 := by
      have hsplit : ∑ s ∈ Q.support, (if s.2 k then w s * (sgn s : ℝ) else (2 * t - 1) * w s) =
          (∑ s ∈ Q.support, if s.2 k = true then w s * (sgn s : ℝ) else 0) +
          (∑ s ∈ Q.support, if s.2 k = false then (2 * t - 1) * w s else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        cases s.2 k <;> simp
      rw [hsplit, ← sum_filter, ← sum_filter, ← mul_sum, ← hα0_eq]
    rw [hcoeff, h2t]
    dsimp only [target]; ring
  · -- ∑ p ∈ P.support, w' p * (if p.2 j then 1 else 0) = Function.update β k 0 j
    intro j
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self]
      refine sum_eq_zero fun p hp => ?_
      rw [hfresh p hp]; simp
    · rw [Function.update_of_ne hjk]
      dsimp only [w']
      have hswap : ∑ p ∈ P.support,
          (∑ s ∈ Q.support,
            if s.2 k then if p = mapT s then w s else 0
            else (if p = (s.1 + u, s.2) then t * w s else 0) +
                 (if p = (s.1 - u, s.2) then (1 - t) * w s else 0)) *
            (if p.2 j then (1 : ℝ) else 0) =
          ∑ s ∈ Q.support, ∑ p ∈ P.support,
            (if s.2 k then if p = mapT s then w s * (if p.2 j then (1 : ℝ) else 0) else 0
             else (if p = (s.1 + u, s.2) then t * w s * (if p.2 j then (1 : ℝ) else 0) else 0) +
                  (if p = (s.1 - u, s.2) then (1 - t) * w s * (if p.2 j then (1 : ℝ) else 0) else 0)) := by
        have h1 : ∀ p ∈ P.support,
            (∑ s ∈ Q.support,
              if s.2 k then if p = mapT s then w s else 0
              else (if p = (s.1 + u, s.2) then t * w s else 0) +
                   (if p = (s.1 - u, s.2) then (1 - t) * w s else 0)) *
              (if p.2 j then (1 : ℝ) else 0) =
            ∑ s ∈ Q.support,
              (if s.2 k then if p = mapT s then w s * (if p.2 j then (1 : ℝ) else 0) else 0
               else (if p = (s.1 + u, s.2) then t * w s * (if p.2 j then (1 : ℝ) else 0) else 0) +
                    (if p = (s.1 - u, s.2) then (1 - t) * w s * (if p.2 j then (1 : ℝ) else 0) else 0)) := by
          intro p _
          rw [sum_mul]
          refine sum_congr rfl fun s _ => ?_
          split_ifs <;> ring
        rw [sum_congr rfl h1, sum_comm]
      rw [hswap]
      have hinner : ∀ s ∈ Q.support,
          ∑ p ∈ P.support,
            (if s.2 k then if p = mapT s then w s * (if p.2 j then (1 : ℝ) else 0) else 0
             else (if p = (s.1 + u, s.2) then t * w s * (if p.2 j then (1 : ℝ) else 0) else 0) +
                  (if p = (s.1 - u, s.2) then (1 - t) * w s * (if p.2 j then (1 : ℝ) else 0) else 0)) =
          w s * (if s.2 j then (1 : ℝ) else 0) := by
        intro s hs
        by_cases hsk : s.2 k = true
        · simp only [hsk, ↓reduceIte, sum_ite_eq', hmapT_mem s hs hsk]
          dsimp only [mapT]
          simp only [Function.update_of_ne hjk]
        · have hsf : s.2 k = false := by cases h : s.2 k <;> simp_all
          have hmem := splitDist_support_false hP k u hs hsf
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, sum_add_distrib, sum_ite_eq',
            hmem.1, hmem.2]
          ring
      rw [sum_congr rfl hinner, hwβ j]

private def initTentDist (D N K : ℕ) : State D N →₀ ℝ :=
  Finsupp.onFinset ((boxZ D K).image (fun x => (x, fun _ : Fin N => false)))
    (fun s => if s.2 = (fun _ : Fin N => false) then prodTent D K s.1 else 0)
    (by
      intro s hs
      by_cases h2 : s.2 = (fun _ : Fin N => false)
      · simp only [h2, ↓reduceIte] at hs
        refine mem_image.mpr ⟨s.1, ?_, Prod.ext rfl h2.symm⟩
        by_contra hnot
        exact hs (prodTent_eq_zero_of_not_mem hnot)
      · simp only [h2, ↓reduceIte] at hs
        exact absurd rfl hs)

private lemma initTentDist_isProb {D N K : ℕ} (hK : 1 ≤ K) :
    IsProb (initTentDist D N K) := by
  refine ⟨?_, ?_⟩
  · intro s
    unfold initTentDist
    simp only [Finsupp.onFinset_apply]
    split_ifs
    · exact prodTent_nonneg hK s.1
    · exact le_refl 0
  · let T := (boxZ D K).image (fun x => (x, fun _ : Fin N => false))
    have hsub : (initTentDist D N K).support ⊆ T := Finsupp.support_onFinset_subset
    rw [sum_subset hsub (fun s _ hs => Finsupp.notMem_support_iff.mp hs)]
    dsimp only [T]
    rw [sum_image (by intro a _ b _ hab; exact (Prod.mk.inj hab).1)]
    have hcongr : ∀ x ∈ boxZ D K, initTentDist D N K (x, fun _ => false) = prodTent D K x := by
      intro x _; simp [initTentDist]
    rw [sum_congr rfl hcongr]
    exact prodTent_sum_eq_one hK

private lemma initTentDist_fresh (D N K : ℕ) (k : Fin N) :
    ∀ s ∈ (initTentDist D N K).support, s.2 k = false := by
  intro s hs
  have hc := Finsupp.support_onFinset_subset hs
  rcases mem_image.mp hc with ⟨x, _, rfl⟩
  rfl

private lemma initTentDist_meanX {D N K : ℕ} (hK : 1 ≤ K) (i : Fin D) :
    ∑ s ∈ (initTentDist D N K).support, initTentDist D N K s * (s.1 i : ℝ) = 0 := by
  let T := (boxZ D K).image (fun x => (x, fun _ : Fin N => false))
  have hsub : (initTentDist D N K).support ⊆ T := Finsupp.support_onFinset_subset
  rw [sum_subset hsub (fun s _ hs => by rw [Finsupp.notMem_support_iff.mp hs, zero_mul])]
  dsimp only [T]
  rw [sum_image (by intro a _ b _ hab; exact (Prod.mk.inj hab).1)]
  have hcongr : ∀ x ∈ boxZ D K,
      initTentDist D N K (x, fun _ => false) * (x i : ℝ) = prodTent D K x * (x i : ℝ) := by
    intro x _; simp [initTentDist]
  rw [sum_congr rfl hcongr]
  exact prodTent_mean_zero hK i

private lemma initTentDist_shiftDist_le {D N K : ℕ} (hK : 1 ≤ K) (u : Fin D → ℤ) :
    shiftDist (initTentDist D N K) u ≤
      Real.sqrt (3 * ∑ i : Fin D, (u i : ℝ) ^ 2) / (K : ℝ) := by
  let Sx := boxZ D K ∪ (boxZ D K).image (fun y => y + u)
  let T := Sx.image (fun x => (x, fun _ : Fin N => false))
  have hsub : (initTentDist D N K).support ∪ (initTentDist D N K).support.image (shiftX u) ⊆ T := by
    intro s hs
    rcases mem_union.mp hs with h1 | h2
    · rcases mem_image.mp (Finsupp.support_onFinset_subset h1) with ⟨x, hx, rfl⟩
      exact mem_image.mpr ⟨x, mem_union_left _ hx, rfl⟩
    · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩
      rcases mem_image.mp (Finsupp.support_onFinset_subset hp) with ⟨x, hx, rfl⟩
      exact mem_image.mpr ⟨x + u, mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩), rfl⟩
  rw [shiftDist_eq_of_subset _ _ hsub]
  dsimp only [T]
  rw [sum_image (by intro a _ b _ hab; exact (Prod.mk.inj hab).1)]
  have hcongr : ∀ x ∈ Sx,
      |initTentDist D N K (x, fun _ => false) - initTentDist D N K (x - u, fun _ => false)| =
      |prodTent D K x - prodTent D K (x - u)| := by
    intro x _; simp [initTentDist]
  rw [sum_congr rfl hcongr]
  exact prodTent_tv_shift_le hK u

private lemma shifted_komlos {N M : ℕ}
    (P : Fin N → Fin N → ℝ) (hPlt : ∀ i j : Fin N, i.1 ≤ j.1 → P i j = 0)
    (A : Fin M → Fin N → ℝ)
    (hcol : ∀ j : Fin N,
      ∑ i : Fin N, (4 * P i j) ^ 2 + ∑ k : Fin M, (A k j) ^ 2 ≤ (1 / 52 : ℝ) ^ 2) :
    ∃ (ε x : Fin N → ℝ),
      (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∀ i, x i = (∑ j : Fin N, P i j * x j) + ε i) ∧
      (∀ i, |∑ j : Fin N, P i j * x j| ≤ 1 / 4) ∧
      (∀ k, |∑ j : Fin N, A k j * x j| ≤ 1) := by
  let D : ℕ := N + M
  let V : Fin D → Fin N → ℝ := fun d j =>
    if h : d.1 < N then 4 * P ⟨d.1, h⟩ j else A ⟨d.1 - N, by omega⟩ j
  have hVcol : ∀ j : Fin N, ∑ d : Fin D, (V d j) ^ 2 ≤ (1 / 52 : ℝ) ^ 2 := by
    intro j
    have hsplit := Fin.sum_univ_add (a := N) (b := M) (f := fun d : Fin (N + M) => (V d j) ^ 2)
    rw [hsplit]
    have h1 : ∑ i : Fin N, (V (Fin.castAdd M i) j) ^ 2 = ∑ i : Fin N, (4 * P i j) ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      dsimp only [V]
      simp only [Fin.val_castAdd, i.2, ↓reduceDIte, Fin.eta]
    have h2 : ∑ k : Fin M, (V (Fin.natAdd N k) j) ^ 2 = ∑ k : Fin M, (A k j) ^ 2 := by
      refine sum_congr rfl fun k _ => ?_
      dsimp only [V]
      have hnot : ¬ (N + k.1 < N) := by omega
      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    rw [h1, h2]
    exact hcol j
  let base : ℕ := 100 * (N + 1) * (D + 1)
  let L : ℕ := 100 * base
  let K : ℕ := 97 * base
  have hbase_pos : 1 ≤ base := by
    dsimp only [base]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos N)) (Nat.succ_pos D)
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by dsimp only [L]; omega : 0 < L)
  have hK_eq : (K : ℝ) = (97 / 100 : ℝ) * (L : ℝ) := by
    dsimp only [K, L]; push_cast; ring
  let u : Fin N → Fin D → ℤ := fun j d => round ((13 / 4 : ℝ) * (L : ℝ) * V d j)
  have hu_err : ∀ j d, |(u j d : ℝ) - (13 / 4 : ℝ) * (L : ℝ) * V d j| ≤ 1 / 2 := by
    intro j d
    dsimp only [u]
    rw [abs_sub_comm]
    exact abs_sub_round _
  have hsd_u : ∀ j : Fin N, shiftDist (initTentDist D N K) (u j + u j) ≤ 3 / 13 := by
    intro j
    have h1 := initTentDist_shiftDist_le (D := D) (N := N) hK_pos (u j + u j)
    refine le_trans h1 ?_
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [div_le_iff₀ hKposR]
    have hrhs_nn : 0 ≤ (3 / 13 : ℝ) * (K : ℝ) := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hpt : ∀ d : Fin D, ((u j d + u j d : ℤ) : ℝ) ^ 2 ≤
        (101 / 100 : ℝ) * ((13 / 2 : ℝ) * (L : ℝ) * V d j) ^ 2 + 101 := by
      intro d
      set a : ℝ := (13 / 2 : ℝ) * (L : ℝ) * V d j
      set e : ℝ := 2 * ((u j d : ℝ) - (13 / 4 : ℝ) * (L : ℝ) * V d j)
      have he : |e| ≤ 1 := by
        dsimp only [e]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [hu_err j d]
      have he2 : e ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg e]
      have hsum : ((u j d + u j d : ℤ) : ℝ) = a + e := by
        dsimp only [a, e]; push_cast; ring
      rw [hsum]
      have hcs : (a / 10 - 10 * e) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith
    have hsum_le : ∑ d : Fin D, ((u j + u j) d : ℝ) ^ 2 ≤
        (101 / 100 : ℝ) * ((13 / 2 : ℝ) * (L : ℝ)) ^ 2 * (1 / 52 : ℝ) ^ 2 + 101 * (D : ℝ) := by
      calc ∑ d : Fin D, ((u j + u j) d : ℝ) ^ 2
          ≤ ∑ d : Fin D, ((101 / 100 : ℝ) * ((13 / 2 : ℝ) * (L : ℝ) * V d j) ^ 2 + 101) :=
            sum_le_sum fun d _ => hpt d
        _ = (101 / 100 : ℝ) * ((13 / 2 : ℝ) * (L : ℝ)) ^ 2 * (∑ d : Fin D, (V d j) ^ 2) +
            101 * (D : ℝ) := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hfac : ∀ d : Fin D,
                (101 / 100 : ℝ) * ((13 / 2 : ℝ) * (L : ℝ) * V d j) ^ 2 =
                ((101 / 100 : ℝ) * ((13 / 2 : ℝ) * (L : ℝ)) ^ 2) * (V d j) ^ 2 := by
              intro d; ring
            rw [sum_congr rfl (fun d _ => hfac d), ← mul_sum]
            ring
        _ ≤ _ := by
            gcongr
            exact hVcol j
    have hDL : (D : ℝ) ≤ (L : ℝ) ^ 2 / 1000000 := by
      have hLge : 10000 * (D + 1) ≤ L := by
        have h2 : 10000 ≤ 100 * (100 * (N + 1)) := by omega
        have h1 : 10000 * (D + 1) ≤ (100 * (100 * (N + 1))) * (D + 1) :=
          Nat.mul_le_mul_right (D + 1) h2
        have hLeq : L = (100 * (100 * (N + 1))) * (D + 1) := by dsimp only [L, base]; ring
        rw [hLeq]
        exact h1
      have hLgeR : (10000 : ℝ) * ((D : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast hLge
      have hLsq : ((10000 : ℝ) * ((D : ℝ) + 1)) ^ 2 ≤ (L : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hLgeR 2
      have hDsq : (D : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
        calc (D : ℝ) = (D : ℝ) * 1 := (mul_one _).symm
          _ ≤ ((D : ℝ) + 1) * ((D : ℝ) + 1) :=
              mul_le_mul (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) D]) (by norm_num) (by positivity)
          _ = ((D : ℝ) + 1) ^ 2 := (sq _).symm
      have hLsq2 : (100000000 : ℝ) * ((D : ℝ) + 1) ^ 2 ≤ (L : ℝ) ^ 2 := by
        have : ((10000 : ℝ) * ((D : ℝ) + 1)) ^ 2 = (100000000 : ℝ) * ((D : ℝ) + 1) ^ 2 := by ring
        linarith
      linarith
    rw [hK_eq]
    have hL2 : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
    have hlhs : (101 / 100 : ℝ) * ((13 / 2 : ℝ) * (L : ℝ)) ^ 2 * (1 / 52 : ℝ) ^ 2 +
        101 * ((L : ℝ) ^ 2 / 1000000) ≤ ((3 / 13 : ℝ) * ((97 / 100 : ℝ) * (L : ℝ))) ^ 2 := by
      have hcoef : (101 / 100 : ℝ) * (13 / 2 : ℝ) ^ 2 * (1 / 52 : ℝ) ^ 2 + 101 / 1000000 ≤
          ((3 / 13 : ℝ) * (97 / 100 : ℝ)) ^ 2 := by norm_num
      calc (101 / 100 : ℝ) * ((13 / 2 : ℝ) * (L : ℝ)) ^ 2 * (1 / 52 : ℝ) ^ 2 +
            101 * ((L : ℝ) ^ 2 / 1000000)
          = ((101 / 100 : ℝ) * (13 / 2 : ℝ) ^ 2 * (1 / 52 : ℝ) ^ 2 + 101 / 1000000) * (L : ℝ) ^ 2 := by ring
        _ ≤ ((3 / 13 : ℝ) * (97 / 100 : ℝ)) ^ 2 * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcoef hL2
        _ = ((3 / 13 : ℝ) * ((97 / 100 : ℝ) * (L : ℝ))) ^ 2 := by ring
    linarith
  -- Build split sequence in reverse order: step t splits index N - 1 - t
  let seq : ∀ t : ℕ, t ≤ N → (State D N →₀ ℝ) := fun t =>
    Nat.rec (fun _ => initTentDist D N K)
      (fun m rec hm =>
        splitDist (rec (by omega)) ⟨N - 1 - m, by omega⟩ (u ⟨N - 1 - m, by omega⟩)) t
  have hseq_props : ∀ t (ht : t ≤ N),
      IsProb (seq t ht) ∧
      (∀ j : Fin N, j.1 < N - t → ∀ s ∈ (seq t ht).support, s.2 j = false) ∧
      (∀ i : Fin D, ∑ s ∈ (seq t ht).support, seq t ht s * (s.1 i : ℝ) = 0) ∧
      (∀ w : Fin D → ℤ, shiftDist (seq t ht) w ≤ shiftDist (initTentDist D N K) w) ∧
      (∀ j : Fin N, N - t ≤ j.1 →
        ∑ s ∈ (seq t ht).support, seq t ht s * (if s.2 j then (1 : ℝ) else 0) ≤ 8 / 13) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨initTentDist_isProb hK_pos, ?_, ?_, ?_, ?_⟩
      · intro j _ s hs; exact initTentDist_fresh D N K j s hs
      · intro i; exact initTentDist_meanX hK_pos i
      · intro w; exact le_refl _
      · intro j hj; omega
    | succ m ih =>
      intro hm
      obtain ⟨hprob, hfresh, hmeanX, hsd, hβ⟩ := ih (by omega)
      set idx : Fin N := ⟨N - 1 - m, by omega⟩
      have hidx_fresh : ∀ s ∈ (seq m (by omega)).support, s.2 idx = false :=
        hfresh idx (by dsimp only [idx]; omega)
      refine ⟨splitDist_isProb hprob idx (u idx) hidx_fresh, ?_, ?_, ?_, ?_⟩
      · intro j hj s hs
        have hne : j ≠ idx := by intro heq; rw [heq] at hj; dsimp only [idx] at hj; omega
        exact splitDist_fresh _ idx j hne (u idx) (hfresh j (by omega)) s hs
      · intro i
        rw [splitDist_meanX hprob idx (u idx) hidx_fresh i, hmeanX i]
      · intro w
        exact le_trans (splitDist_shiftDist_le _ idx (u idx) w hidx_fresh) (hsd w)
      · intro j hj
        by_cases hjeq : j = idx
        · subst hjeq
          rw [splitDist_meanB_eq hprob idx (u idx) hidx_fresh]
          have hle1 := hsd (u idx + u idx)
          have hle2 := hsd_u idx
          linarith
        · rw [splitDist_meanB_ne _ idx j hjeq (u idx) hidx_fresh]
          have hj' : N - m ≤ j.1 := by
            have : j.1 ≠ N - 1 - m := fun h => hjeq (Fin.ext h)
            omega
          exact hβ j hj'
  -- Forward pullback from m = 0 to m = N
  let β_init : Fin N → ℝ := fun j =>
    ∑ s ∈ (seq N (le_refl N)).support, seq N (le_refl N) s * (if s.2 j then (1 : ℝ) else 0)
  have hβ_init_le : ∀ j : Fin N, β_init j ≤ 8 / 13 :=
    fun j => (hseq_props N (le_refl N)).2.2.2.2 j (by omega)
  let clip : ℝ → ℝ := fun r => max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) r)
  have hclip_abs : ∀ r : ℝ, |clip r| ≤ 1 / 4 := by
    intro r
    dsimp only [clip]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpull : ∀ m (hm : m ≤ N),
      ∃ (ε x : Fin N → ℝ),
        (∀ j : Fin N, j.1 < m → (ε j = 1 ∨ ε j = -1)) ∧
        (∀ j : Fin N, j.1 < m → x j = clip (∑ l : Fin N, P j l * x l) + ε j) ∧
        InConvHull (seq (N - m) (by omega)).support
          (fun d => ∑ j ∈ range m,
            if hj : j < N then x ⟨j, hj⟩ * ((4 / 13 : ℝ) * (u ⟨j, hj⟩ d : ℝ)) else 0)
          (fun j => if j.1 < m then 0 else β_init j) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => 1, fun _ => 0, fun j hj => by omega, fun j hj => by omega, ?_⟩
      have hconv0 := mean_inConvHull (hseq_props N (le_refl N)).1
      have hEqX : (fun d => ∑ s ∈ (seq N (le_refl N)).support, seq N (le_refl N) s * (s.1 d : ℝ)) =
          (fun d => ∑ j ∈ range 0,
            if hj : j < N then (0 : ℝ) * ((4 / 13 : ℝ) * (u ⟨j, hj⟩ d : ℝ)) else 0) := by
        funext d
        simp only [range_zero, sum_empty]
        exact (hseq_props N (le_refl N)).2.2.1 d
      have hEqB : (fun j => ∑ s ∈ (seq N (le_refl N)).support,
            seq N (le_refl N) s * (if s.2 j then (1 : ℝ) else 0)) =
          (fun j : Fin N => if j.1 < 0 then 0 else β_init j) := by
        funext j
        simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
      simpa only [Nat.sub_zero, hEqX, hEqB] using hconv0
    | succ m ih =>
      intro hm
      obtain ⟨ε, x, hεm, hxm, hconvm⟩ := ih (by omega)
      set idx : Fin N := ⟨m, by omega⟩
      let q : ℝ := clip (∑ l : Fin N, P idx l * x l)
      have hq_abs : |q| ≤ 1 / 4 := hclip_abs _
      -- seq (N - m) = splitDist (seq (N - (m + 1))) idx (u idx)
      have hseq_eq : seq (N - m) (by omega) =
          splitDist (seq (N - (m + 1)) (by omega)) idx (u idx) := by
        have hnm : N - m = (N - (m + 1)) + 1 := by omega
        have hidx_eq : (⟨N - 1 - (N - (m + 1)), by omega⟩ : Fin N) = idx :=
          Fin.ext (by dsimp only [idx]; omega)
        have hstep : ∀ k (hk : k + 1 ≤ N),
            seq (k + 1) hk = splitDist (seq k (by omega)) ⟨N - 1 - k, by omega⟩ (u ⟨N - 1 - k, by omega⟩) :=
          fun _ _ => rfl
        have hseq_congr : ∀ a b (ha : a ≤ N) (hb : b ≤ N), a = b → seq a ha = seq b hb := by
          intro a b ha hb hab; subst hab; rfl
        rw [hseq_congr (N - m) ((N - (m + 1)) + 1) (by omega) (by omega) hnm]
        rw [hstep (N - (m + 1)) (by omega), hidx_eq]
      rw [hseq_eq] at hconvm
      have hfresh_prev : ∀ s ∈ (seq (N - (m + 1)) (by omega)).support, s.2 idx = false :=
        (hseq_props (N - (m + 1)) (by omega)).2.1 idx (by dsimp only [idx]; omega)
      have hβ_at : (if idx.1 < m then 0 else β_init idx) ≤ 8 / 13 := by
        simp only [idx, lt_self_iff_false, ↓reduceIte]
        exact hβ_init_le idx
      obtain ⟨ε_new, hε_new, hconv_next⟩ :=
        pullback_step (hseq_props (N - (m + 1)) (by omega)).1.1 idx (u idx) hfresh_prev
          hconvm hβ_at hq_abs
      let ε' : Fin N → ℝ := Function.update ε idx ε_new
      let x' : Fin N → ℝ := Function.update x idx (q + ε_new)
      refine ⟨ε', x', ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjeq : j = idx
        · subst hjeq; simp only [ε', Function.update_self]; exact hε_new
        · simp only [ε', Function.update_of_ne hjeq]
          exact hεm j (by have : j.1 ≠ m := fun h => hjeq (Fin.ext h); omega)
      · intro j hj
        have hPx_eq : ∑ l : Fin N, P j l * x' l = ∑ l : Fin N, P j l * x l := by
          refine sum_congr rfl fun l _ => ?_
          by_cases hleq : l = idx
          · subst hleq
            have h0 : P j idx = 0 := hPlt j idx (by dsimp only [idx]; omega)
            rw [h0, zero_mul, zero_mul]
          · simp only [x', Function.update_of_ne hleq]
        rw [hPx_eq]
        by_cases hjeq : j = idx
        · subst hjeq
          simp only [x', ε', Function.update_self]; rfl
        · simp only [x', ε', Function.update_of_ne hjeq]
          exact hxm j (by have : j.1 ≠ m := fun h => hjeq (Fin.ext h); omega)
      · have hEqX : (fun d => (∑ j ∈ range m,
              if hj : j < N then x ⟨j, hj⟩ * ((4 / 13 : ℝ) * (u ⟨j, hj⟩ d : ℝ)) else 0) +
              (4 / 13 : ℝ) * (q + ε_new) * (u idx d : ℝ)) =
            (fun d => ∑ j ∈ range (m + 1),
              if hj : j < N then x' ⟨j, hj⟩ * ((4 / 13 : ℝ) * (u ⟨j, hj⟩ d : ℝ)) else 0) := by
          funext d
          rw [sum_range_succ]
          simp only [show m < N by omega, ↓reduceDIte]
          have hprev : ∑ j ∈ range m,
              (if hj : j < N then x ⟨j, hj⟩ * ((4 / 13 : ℝ) * (u ⟨j, hj⟩ d : ℝ)) else 0) =
              ∑ j ∈ range m,
              (if hj : j < N then x' ⟨j, hj⟩ * ((4 / 13 : ℝ) * (u ⟨j, hj⟩ d : ℝ)) else 0) := by
            refine sum_congr rfl fun j hj => ?_
            have hjm : j < m := mem_range.mp hj
            have hne : (⟨j, by omega⟩ : Fin N) ≠ idx := fun h => by
              have := congr_arg Fin.val h; dsimp only [idx] at this; omega
            simp only [show j < N by omega, ↓reduceDIte, x', Function.update_of_ne hne]
          rw [hprev]
          have hidx' : (⟨m, by omega⟩ : Fin N) = idx := rfl
          simp only [hidx', x', Function.update_self]
          ring
        have hEqB : Function.update (fun j : Fin N => if j.1 < m then 0 else β_init j) idx 0 =
            (fun j : Fin N => if j.1 < m + 1 then 0 else β_init j) := by
          funext j
          by_cases hjeq : j = idx
          · subst hjeq; simp [idx]
          · rw [Function.update_of_ne hjeq]
            have hne : j.1 ≠ m := fun h => hjeq (Fin.ext h)
            by_cases hlt : j.1 < m
            · simp only [hlt, show j.1 < m + 1 by omega, ↓reduceIte]
            · simp only [hlt, show ¬ (j.1 < m + 1) by omega, ↓reduceIte]
        rwa [hEqX, hEqB] at hconv_next
  obtain ⟨ε, x, hεN, hxN, hconv_end⟩ := hpull N (le_refl N)
  have hε_all : ∀ j : Fin N, ε j = 1 ∨ ε j = -1 := fun j => hεN j j.2
  have hx_clip : ∀ j : Fin N, x j = clip (∑ l : Fin N, P j l * x l) + ε j := fun j => hxN j j.2
  have hx_abs : ∀ j : Fin N, |x j| ≤ 5 / 4 := by
    intro j
    rw [hx_clip j]
    have h1 := hclip_abs (∑ l : Fin N, P j l * x l)
    have h2 : |ε j| = 1 := by rcases hε_all j with h | h <;> simp [h]
    linarith [abs_add_le (clip (∑ l : Fin N, P j l * x l)) (ε j)]
  have hVx_bnd : ∀ d : Fin D, |∑ j : Fin N, V d j * x j| ≤ 1 := by
    intro d
    obtain ⟨w, hw0, hw1, hwy, _⟩ := hconv_end
    have hK_bnd : |∑ j ∈ range N,
        if hj : j < N then x ⟨j, hj⟩ * ((4 / 13 : ℝ) * (u ⟨j, hj⟩ d : ℝ)) else 0| ≤ (K : ℝ) := by
      have hwyd := hwy d
      dsimp only at hwyd
      rw [← hwyd]
      have hsup : seq (N - N) (by omega) = initTentDist D N K := by
        simp only [Nat.sub_self]; rfl
      rw [hsup]
      calc |∑ s ∈ (initTentDist D N K).support, w s * (s.1 d : ℝ)|
          ≤ ∑ s ∈ (initTentDist D N K).support, |w s * (s.1 d : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ (initTentDist D N K).support, w s * (K : ℝ) := by
            refine sum_le_sum fun s hs => ?_
            have hws := hw0 s (by rw [hsup]; exact hs)
            rw [abs_mul, abs_of_nonneg hws]
            refine mul_le_mul_of_nonneg_left ?_ hws
            have hmem := Finsupp.support_onFinset_subset hs
            rcases mem_image.mp hmem with ⟨x0, hx0, rfl⟩
            have hxd := mem_Icc.mp (Fintype.mem_piFinset.mp hx0 d)
            rw [abs_le]
            exact ⟨by exact_mod_cast hxd.1, by exact_mod_cast hxd.2⟩
        _ = (K : ℝ) := by rw [← sum_mul, ← hsup, hw1, one_mul]
    have hsum_fin : (∑ j ∈ range N,
        if hj : j < N then x ⟨j, hj⟩ * ((4 / 13 : ℝ) * (u ⟨j, hj⟩ d : ℝ)) else 0) =
        ∑ j : Fin N, x j * ((4 / 13 : ℝ) * (u j d : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < N then x ⟨j, hj⟩ * ((4 / 13 : ℝ) * (u ⟨j, hj⟩ d : ℝ)) else 0)]
      refine sum_congr rfl fun j _ => ?_
      simp only [j.2, ↓reduceDIte, Fin.eta]
    rw [hsum_fin] at hK_bnd
    have happrox : |∑ j : Fin N, x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ))| ≤ 97 / 100 := by
      have hdiv : (∑ j : Fin N, x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ))) =
          (∑ j : Fin N, x j * ((4 / 13 : ℝ) * (u j d : ℝ))) / (L : ℝ) := by
        rw [sum_div]
        refine sum_congr rfl fun j _ => by ring
      rw [hdiv, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos, ← hK_eq]
      exact hK_bnd
    have herr : |∑ j : Fin N, (V d j * x j - x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ)))| ≤ 3 / 100 := by
      calc |∑ j : Fin N, (V d j * x j - x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ)))|
          ≤ ∑ j : Fin N, |V d j * x j - x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (5 / 4 : ℝ) * ((2 / 13 : ℝ) / (L : ℝ)) := by
            refine sum_le_sum fun j _ => ?_
            have hfac : V d j * x j - x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ)) =
                x j * (-(4 / 13 : ℝ) * ((u j d : ℝ) - (13 / 4 : ℝ) * (L : ℝ) * V d j) / (L : ℝ)) := by
              have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
              have h1 : (L : ℝ) * V d j / (L : ℝ) = V d j := mul_div_cancel_left₀ _ hLne
              calc V d j * x j - x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ))
                  = x j * ((L : ℝ) * V d j / (L : ℝ) - (4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ)) := by
                    rw [h1]; ring
                _ = x j * (-(4 / 13 : ℝ) * ((u j d : ℝ) - (13 / 4 : ℝ) * (L : ℝ) * V d j) / (L : ℝ)) := by
                    ring
            rw [hfac, abs_mul, abs_div, abs_of_pos hL_pos, abs_mul, abs_neg,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 13)]
            have h1 := hx_abs j
            have h2 := hu_err j d
            have h3 : (4 / 13 : ℝ) * |(u j d : ℝ) - (13 / 4 : ℝ) * (L : ℝ) * V d j| / (L : ℝ) ≤
                (2 / 13 : ℝ) / (L : ℝ) := by
              rw [div_le_div_iff_of_pos_right hL_pos]; linarith
            exact mul_le_mul h1 h3 (by positivity) (by norm_num)
        _ = (N : ℝ) * ((5 / 4 : ℝ) * ((2 / 13 : ℝ) / (L : ℝ))) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 3 / 100 := by
            have hNL : (N : ℝ) ≤ (L : ℝ) / 10000 := by
              have hNle : 10000 * N ≤ L := by
                dsimp only [L, base]
                have hD1 : 1 ≤ D + 1 := by omega
                nlinarith
              have hNleR : (10000 : ℝ) * (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hNle
              linarith
            have hdiv : (N : ℝ) / (L : ℝ) ≤ 1 / 10000 := by
              rw [div_le_iff₀ hL_pos]; linarith
            have hrew : (N : ℝ) * ((5 / 4 : ℝ) * ((2 / 13 : ℝ) / (L : ℝ))) =
                (10 / 52 : ℝ) * ((N : ℝ) / (L : ℝ)) := by ring
            rw [hrew]; linarith
    have hsplit_sum : ∑ j : Fin N, V d j * x j =
        (∑ j : Fin N, x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ))) +
        (∑ j : Fin N, (V d j * x j - x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ)))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [hsplit_sum]
    linarith [abs_add_le
      (∑ j : Fin N, x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ)))
      (∑ j : Fin N, (V d j * x j - x j * ((4 / 13 : ℝ) * (u j d : ℝ) / (L : ℝ))))]
  have hPx_bnd : ∀ i : Fin N, |∑ j : Fin N, P i j * x j| ≤ 1 / 4 := by
    intro i
    have h1 := hVx_bnd (Fin.castAdd M i)
    have h2 : ∑ j : Fin N, V (Fin.castAdd M i) j * x j = 4 * ∑ j : Fin N, P i j * x j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [V]
      simp only [Fin.val_castAdd, i.2, ↓reduceDIte, Fin.eta]
      ring
    rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h1
    linarith
  refine ⟨ε, x, hε_all, ?_, hPx_bnd, ?_⟩
  · intro i
    rw [hx_clip i]
    have hb := abs_le.mp (hPx_bnd i)
    dsimp only [clip]
    rw [min_eq_right hb.2, max_eq_right hb.1]
  · intro k
    have h1 := hVx_bnd (Fin.natAdd N k)
    have h2 : ∑ j : Fin N, V (Fin.natAdd N k) j * x j = ∑ j : Fin N, A k j * x j := by
      refine sum_congr rfl fun j _ => ?_
      dsimp only [V]
      have hnot : ¬ (N + k.1 < N) := by omega
      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    rwa [h2] at h1

-- ============================================================
-- BLOCK 4A: FINITE DFT PARSEVAL AND DISCRETE L2 TRIANGLE
-- ============================================================

private def rootQ (Q : ℕ) : ℂ :=
  Complex.exp ((((2 * Real.pi / (Q : ℝ)) : ℝ) : ℂ) * Complex.I)

private lemma norm_rootQ (Q : ℕ) : ‖rootQ Q‖ = 1 := by
  unfold rootQ
  exact Complex.norm_exp_ofReal_mul_I _

private lemma rootQ_pow_Q {Q : ℕ} (hQ : 0 < Q) : rootQ Q ^ Q = 1 := by
  unfold rootQ
  rw [← Complex.exp_nat_mul]
  have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (Q : ℂ) * ((((2 * Real.pi / (Q : ℝ)) : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    have hdiv : (Q : ℂ) * (2 * (Real.pi : ℂ) / (Q : ℂ)) = 2 * (Real.pi : ℂ) :=
      mul_div_cancel₀ _ hQne
    calc (Q : ℂ) * (2 * (Real.pi : ℂ) / (Q : ℂ) * Complex.I)
        = (Q : ℂ) * (2 * (Real.pi : ℂ) / (Q : ℂ)) * Complex.I := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I := by rw [hdiv]
  rw [harg]
  exact Complex.exp_two_pi_mul_I

private lemma rootQ_pow_ne_one {Q k : ℕ} (hk0 : 0 < k) (hkQ : k < Q) : rootQ Q ^ k ≠ 1 := by
  intro heq
  unfold rootQ at heq
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have him := congr_arg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, mul_one, zero_mul, add_zero] at him
  have hpi : 0 < 2 * Real.pi := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hfrac : (k : ℝ) / (Q : ℝ) = (n : ℝ) := by
    have h1 : ((k : ℝ) / (Q : ℝ)) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
      have : (k : ℝ) * (2 * Real.pi / (Q : ℝ)) = ((k : ℝ) / (Q : ℝ)) * (2 * Real.pi) := by ring
      linarith
    exact mul_right_cancel₀ (ne_of_gt hpi) h1
  have hmul : (k : ℝ) = (n : ℝ) * (Q : ℝ) := by
    rw [← hfrac, div_mul_cancel₀ _ (ne_of_gt hQpos)]
  have hint : (k : ℤ) = n * (Q : ℤ) := by exact_mod_cast hmul
  have hn_pos : 0 < n := by
    by_contra hle
    have : n * (Q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  have : (Q : ℤ) ≤ n * (Q : ℤ) := by nlinarith
  omega

private lemma mul_conj_rootQ_pow (Q a : ℕ) :
    rootQ Q ^ a * starRingEnd ℂ (rootQ Q ^ a) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_rootQ, one_pow]
  norm_num

private lemma rootQ_sum_orth {Q m n : ℕ} (hQ : 0 < Q) (hm : m < Q) (hn : n < Q) :
    ∑ l ∈ range Q, (rootQ Q ^ l) ^ m * starRingEnd ℂ ((rootQ Q ^ l) ^ n) =
      if m = n then (Q : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hterm : ∀ l ∈ range Q, (rootQ Q ^ l) ^ m * starRingEnd ℂ ((rootQ Q ^ l) ^ m) = 1 := by
      intro l _
      rw [← pow_mul]
      exact mul_conj_rootQ_pow Q (l * m)
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, mul_one]
  · simp only [hmn, ↓reduceIte]
    have hgt : ∀ a b : ℕ, a < Q → b < Q → b < a →
        ∑ l ∈ range Q, (rootQ Q ^ l) ^ a * starRingEnd ℂ ((rootQ Q ^ l) ^ b) = 0 := by
      intro a b ha _ hba
      set k := a - b
      have hk0 : 0 < k := by omega
      have hkQ : k < Q := by omega
      have hterm : ∀ l ∈ range Q,
          (rootQ Q ^ l) ^ a * starRingEnd ℂ ((rootQ Q ^ l) ^ b) = (rootQ Q ^ k) ^ l := by
        intro l _
        have haeq : a = b + k := by omega
        rw [haeq, pow_add, ← pow_mul, ← pow_mul]
        calc (rootQ Q ^ (l * b) * rootQ Q ^ (l * k)) * starRingEnd ℂ (rootQ Q ^ (l * b))
            = (rootQ Q ^ (l * b) * starRingEnd ℂ (rootQ Q ^ (l * b))) * rootQ Q ^ (l * k) := by ring
          _ = 1 * rootQ Q ^ (l * k) := by rw [mul_conj_rootQ_pow]
          _ = (rootQ Q ^ k) ^ l := by rw [one_mul, ← pow_mul, Nat.mul_comm]
      rw [sum_congr rfl hterm, geom_sum_eq (rootQ_pow_ne_one hk0 hkQ)]
      rw [← pow_mul, Nat.mul_comm k Q, pow_mul, rootQ_pow_Q hQ, one_pow, sub_self, zero_div]
    rcases lt_or_gt_of_ne hmn with hlt | hgt'
    · have h0 := hgt n m hn hm hlt
      have hconj := congr_arg (starRingEnd ℂ) h0
      rw [map_sum, map_zero] at hconj
      have hterm : ∀ l ∈ range Q,
          starRingEnd ℂ ((rootQ Q ^ l) ^ n * starRingEnd ℂ ((rootQ Q ^ l) ^ m)) =
          (rootQ Q ^ l) ^ m * starRingEnd ℂ ((rootQ Q ^ l) ^ n) := by
        intro l _
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      rwa [sum_congr rfl hterm] at hconj
    · exact hgt m n hm hn hgt'

private lemma dft_parseval (p : Polynomial ℝ) {Q : ℕ} (hQ : p.natDegree < Q) :
    ∑ m ∈ range Q, (p.coeff m) ^ 2 =
      (1 / (Q : ℝ)) * ∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) p‖ ^ 2 := by
  have hQpos : 0 < Q := by omega
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hsumC : ((∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) p‖ ^ 2 : ℝ) : ℂ) =
      (Q : ℂ) * ((∑ m ∈ range Q, (p.coeff m) ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm : ∀ l ∈ range Q,
        ((‖Polynomial.aeval (rootQ Q ^ l) p‖ : ℂ) ^ 2) =
        ∑ m ∈ range Q, ∑ n ∈ range Q,
          ((p.coeff m : ℂ) * (p.coeff n : ℂ)) *
            ((rootQ Q ^ l) ^ m * starRingEnd ℂ ((rootQ Q ^ l) ^ n)) := by
      intro l _
      have hnorm : ((‖Polynomial.aeval (rootQ Q ^ l) p‖ : ℂ) ^ 2) =
          Polynomial.aeval (rootQ Q ^ l) p * starRingEnd ℂ (Polynomial.aeval (rootQ Q ^ l) p) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [hnorm, Polynomial.aeval_eq_sum_range' hQ]
      simp only [Complex.real_smul]
      rw [map_sum]
      have hconj : ∑ n ∈ range Q, starRingEnd ℂ ((p.coeff n : ℂ) * (rootQ Q ^ l) ^ n) =
          ∑ n ∈ range Q, (p.coeff n : ℂ) * starRingEnd ℂ ((rootQ Q ^ l) ^ n) := by
        refine sum_congr rfl fun n _ => ?_
        rw [map_mul, Complex.conj_ofReal]
      rw [hconj, sum_mul]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      ring
    rw [sum_congr rfl hterm, sum_comm]
    have hswap : ∑ m ∈ range Q, ∑ l ∈ range Q, ∑ n ∈ range Q,
          ((p.coeff m : ℂ) * (p.coeff n : ℂ)) *
            ((rootQ Q ^ l) ^ m * starRingEnd ℂ ((rootQ Q ^ l) ^ n)) =
        ∑ m ∈ range Q, ∑ n ∈ range Q,
          ((p.coeff m : ℂ) * (p.coeff n : ℂ)) *
            ∑ l ∈ range Q, ((rootQ Q ^ l) ^ m * starRingEnd ℂ ((rootQ Q ^ l) ^ n)) := by
      refine sum_congr rfl fun m _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sum]
    rw [hswap]
    have hinner : ∀ m ∈ range Q,
        ∑ n ∈ range Q, ((p.coeff m : ℂ) * (p.coeff n : ℂ)) *
            ∑ l ∈ range Q, ((rootQ Q ^ l) ^ m * starRingEnd ℂ ((rootQ Q ^ l) ^ n)) =
          (Q : ℂ) * (p.coeff m : ℂ) ^ 2 := by
      intro m hm
      have hinner2 : ∀ n ∈ range Q,
          ((p.coeff m : ℂ) * (p.coeff n : ℂ)) *
              ∑ l ∈ range Q, ((rootQ Q ^ l) ^ m * starRingEnd ℂ ((rootQ Q ^ l) ^ n)) =
            if m = n then (Q : ℂ) * (p.coeff m : ℂ) ^ 2 else 0 := by
        intro n hn
        rw [rootQ_sum_orth hQpos (mem_range.mp hm) (mem_range.mp hn)]
        split_ifs with hmn
        · subst hmn; ring
        · ring
      rw [sum_congr rfl hinner2, sum_ite_eq (range Q) m]
      simp only [hm, ↓reduceIte]
    rw [sum_congr rfl hinner, ← mul_sum]
  have hsumR : ∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) p‖ ^ 2 =
      (Q : ℝ) * ∑ m ∈ range Q, (p.coeff m) ^ 2 := by
    exact_mod_cast hsumC
  rw [hsumR, ← mul_assoc, one_div_mul_cancel (ne_of_gt hQposR), one_mul]

private lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    Real.sqrt (∑ i ∈ s, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (u i) ^ 2) + Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
  have hsu : 0 ≤ ∑ i ∈ s, (u i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hsv : 0 ≤ ∑ i ∈ s, (v i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i ∈ s, (u i) ^ 2) + Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
    positivity
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  have hcs : ∑ i ∈ s, u i * v i ≤
      Real.sqrt (∑ i ∈ s, (u i) ^ 2) * Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
    have hnn : 0 ≤ ∑ i ∈ s, u i * v i := sum_nonneg fun i hi => mul_nonneg (hu i hi) (hv i hi)
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul hsu]
    exact Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq s u v)
  have hexp : ∑ i ∈ s, (u i + v i) ^ 2 =
      (∑ i ∈ s, (u i) ^ 2) + 2 * (∑ i ∈ s, u i * v i) + (∑ i ∈ s, (v i) ^ 2) := by
    have h1 : ∀ i ∈ s, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 := fun i _ => by ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hsu, Real.sq_sqrt hsv]
  linarith

private lemma sqrt_sum_sq_finset_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (f : κ → ι → ℝ) (hf : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i) :
    Real.sqrt (∑ i ∈ s, (∑ k ∈ t, f k i) ^ 2) ≤
      ∑ k ∈ t, Real.sqrt (∑ i ∈ s, (f k i) ^ 2) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hf_t : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i := fun k hk => hf k (mem_insert_of_mem hk)
    have hrew : ∑ i ∈ s, (∑ k ∈ insert a t, f k i) ^ 2 =
        ∑ i ∈ s, (f a i + ∑ k ∈ t, f k i) ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_insert ha]
    rw [hrew, sum_insert ha]
    have hstep := sqrt_sum_sq_add_le s (f a) (fun i => ∑ k ∈ t, f k i)
      (hf a (mem_insert_self a t))
      (fun i hi => sum_nonneg fun k hk => hf_t k hk i hi)
    linarith [ih hf_t]

-- ============================================================
-- BLOCK 4B: TOEPLITZ MATRICES AND EXACT POLYNOMIAL CANCELLATION
-- ============================================================

private def toepMat (L : ℕ) (p : Polynomial ℝ) (i j : Fin L) : ℝ :=
  if j.1 ≤ i.1 then p.coeff (i.1 - j.1) else 0

private lemma toepMat_congr_lt {L : ℕ} {p q : Polynomial ℝ}
    (h : ∀ m < L, p.coeff m = q.coeff m) : toepMat L p = toepMat L q := by
  funext i j
  unfold toepMat
  split_ifs with hji
  · exact h (i.1 - j.1) (by omega)
  · rfl

private lemma toepMat_mul (L : ℕ) (p q : Polynomial ℝ) (x : Fin L → ℝ) (i : Fin L) :
    ∑ j : Fin L, toepMat L p i j * (∑ k : Fin L, toepMat L q j k * x k) =
      ∑ k : Fin L, toepMat L (p * q) i k * x k := by
  have hswap : ∑ j : Fin L, toepMat L p i j * (∑ k : Fin L, toepMat L q j k * x k) =
      ∑ k : Fin L, (∑ j : Fin L, toepMat L p i j * toepMat L q j k) * x k := by
    have h1 : ∀ j : Fin L, toepMat L p i j * (∑ k : Fin L, toepMat L q j k * x k) =
        ∑ k : Fin L, (toepMat L p i j * toepMat L q j k) * x k := by
      intro j
      rw [mul_sum]
      refine sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl (fun j _ => h1 j), sum_comm]
    refine sum_congr rfl fun k _ => by rw [sum_mul]
  rw [hswap]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  unfold toepMat
  by_cases hki : k.1 ≤ i.1
  · simp only [hki, ↓reduceIte]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)]
    set d := i.1 - k.1
    have hsub : ∑ j : Fin L,
        (if j.1 ≤ i.1 then p.coeff (i.1 - j.1) else 0) *
        (if k.1 ≤ j.1 then q.coeff (j.1 - k.1) else 0) =
        ∑ t ∈ range (d + 1), p.coeff (d - t) * q.coeff t := by
      have hL : ∑ j : Fin L,
          (if j.1 ≤ i.1 then p.coeff (i.1 - j.1) else 0) *
          (if k.1 ≤ j.1 then q.coeff (j.1 - k.1) else 0) =
          ∑ j ∈ (univ : Finset (Fin L)).filter (fun j : Fin L => k.1 ≤ j.1 ∧ j.1 ≤ i.1),
            p.coeff (i.1 - j.1) * q.coeff (j.1 - k.1) := by
        rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h1 : j.1 ≤ i.1 <;> by_cases h2 : k.1 ≤ j.1 <;> simp [h1, h2]
      rw [hL]
      refine sum_nbij (fun j : Fin L => j.1 - k.1) ?_ ?_ ?_ ?_
      · intro j hj
        have h' := (mem_filter.mp hj).2
        exact mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq
        have h1 := (mem_filter.mp hj1).2
        have h2 := (mem_filter.mp hj2).2
        dsimp only at heq
        exact Fin.ext (by omega)
      · intro t ht
        have ht' : t < d + 1 := mem_range.mp ht
        refine ⟨⟨k.1 + t, by omega⟩, ?_, by dsimp only; omega⟩
        rw [Finset.mem_coe, mem_filter]
        exact ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro j hj
        have h' := (mem_filter.mp hj).2
        have hsub_eq : i.1 - j.1 = d - (j.1 - k.1) := by omega
        rw [hsub_eq]
    rw [hsub]
    have hrev := Finset.sum_range_reflect (fun t => p.coeff (d - t) * q.coeff t) (d + 1)
    rw [← hrev]
    refine sum_congr rfl fun t ht => ?_
    have ht' : t < d + 1 := mem_range.mp ht
    have h1 : d - (d + 1 - 1 - t) = t := by omega
    have h2 : d + 1 - 1 - t = d - t := by omega
    rw [h1, h2]
  · simp only [hki, ↓reduceIte]
    refine sum_eq_zero fun j _ => ?_
    by_cases h1 : j.1 ≤ i.1
    · have h2 : ¬ (k.1 ≤ j.1) := by omega
      simp [h2]
    · simp [h1]

private def geomPoly (d K : ℕ) (r : ℝ) : Polynomial ℝ :=
  ∑ k ∈ range (K + 1), Polynomial.C (r ^ k) * Polynomial.X ^ (k * d)

private def Ftilde (d K : ℕ) (η : ℝ) : Polynomial ℝ :=
  1 - Polynomial.C η * ∑ k ∈ range K, Polynomial.C ((1 - η) ^ k) * Polynomial.X ^ ((k + 1) * d)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ k ∈ s, f k).coeff m = ∑ k ∈ s, (f k).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, Polynomial.coeff_add, ih]

private lemma Ftilde_coeff_zero {d K : ℕ} (hd : 1 ≤ d) (η : ℝ) :
    (Ftilde d K η).coeff 0 = 1 := by
  unfold Ftilde
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    coeff_finset_sum]
  simp only [↓reduceIte]
  have hzero : ∑ k ∈ range K, (Polynomial.C ((1 - η) ^ k) * Polynomial.X ^ ((k + 1) * d)).coeff 0 = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : (0 : ℕ) ≠ (k + 1) * d := by
      have : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd
      omega
    simp [hne]
  rw [hzero, mul_zero, sub_zero]

private lemma one_sub_mul_geomPoly (d K : ℕ) (r : ℝ) :
    (1 - Polynomial.C r * Polynomial.X ^ d) * geomPoly d K r =
      1 - Polynomial.C (r ^ (K + 1)) * Polynomial.X ^ ((K + 1) * d) := by
  unfold geomPoly
  rw [mul_sum]
  have hterm : ∀ k ∈ range (K + 1),
      (1 - Polynomial.C r * Polynomial.X ^ d) * (Polynomial.C (r ^ k) * Polynomial.X ^ (k * d)) =
      Polynomial.C (r ^ k) * Polynomial.X ^ (k * d) -
        Polynomial.C (r ^ (k + 1)) * Polynomial.X ^ ((k + 1) * d) := by
    intro k _
    have hpow : Polynomial.X ^ d * Polynomial.X ^ (k * d) = (Polynomial.X : Polynomial ℝ) ^ ((k + 1) * d) := by
      rw [← pow_add, show d + k * d = (k + 1) * d by ring]
    have hC : Polynomial.C r * Polynomial.C (r ^ k) = Polynomial.C (r ^ (k + 1)) := by
      rw [← map_mul, pow_succ']
    calc (1 - Polynomial.C r * Polynomial.X ^ d) * (Polynomial.C (r ^ k) * Polynomial.X ^ (k * d))
        = Polynomial.C (r ^ k) * Polynomial.X ^ (k * d) -
            (Polynomial.C r * Polynomial.C (r ^ k)) * (Polynomial.X ^ d * Polynomial.X ^ (k * d)) := by ring
      _ = Polynomial.C (r ^ k) * Polynomial.X ^ (k * d) -
            Polynomial.C (r ^ (k + 1)) * Polynomial.X ^ ((k + 1) * d) := by rw [hC, hpow]
  rw [sum_congr rfl hterm, sum_range_sub' (fun k => Polynomial.C (r ^ k) * Polynomial.X ^ (k * d))]
  simp only [pow_zero, map_one, zero_mul, one_mul]

private lemma one_sub_mul_Ftilde (d K : ℕ) (η : ℝ) :
    (1 - Polynomial.C (1 - η) * Polynomial.X ^ d) * Ftilde d K η =
      1 - Polynomial.X ^ d + Polynomial.C (η * (1 - η) ^ K) * Polynomial.X ^ ((K + 1) * d) := by
  unfold Ftilde
  set r := 1 - η
  have hsum : (1 - Polynomial.C r * Polynomial.X ^ d) *
        (∑ k ∈ range K, Polynomial.C (r ^ k) * Polynomial.X ^ ((k + 1) * d)) =
      Polynomial.X ^ d - Polynomial.C (r ^ K) * Polynomial.X ^ ((K + 1) * d) := by
    rw [mul_sum]
    have hterm : ∀ k ∈ range K,
        (1 - Polynomial.C r * Polynomial.X ^ d) * (Polynomial.C (r ^ k) * Polynomial.X ^ ((k + 1) * d)) =
        Polynomial.C (r ^ k) * Polynomial.X ^ ((k + 1) * d) -
          Polynomial.C (r ^ (k + 1)) * Polynomial.X ^ ((k + 2) * d) := by
      intro k _
      have hpow : Polynomial.X ^ d * Polynomial.X ^ ((k + 1) * d) =
          (Polynomial.X : Polynomial ℝ) ^ ((k + 2) * d) := by
        rw [← pow_add, show d + (k + 1) * d = (k + 2) * d by ring]
      have hC : Polynomial.C r * Polynomial.C (r ^ k) = Polynomial.C (r ^ (k + 1)) := by
        rw [← map_mul, pow_succ']
      calc (1 - Polynomial.C r * Polynomial.X ^ d) * (Polynomial.C (r ^ k) * Polynomial.X ^ ((k + 1) * d))
          = Polynomial.C (r ^ k) * Polynomial.X ^ ((k + 1) * d) -
              (Polynomial.C r * Polynomial.C (r ^ k)) * (Polynomial.X ^ d * Polynomial.X ^ ((k + 1) * d)) := by ring
        _ = Polynomial.C (r ^ k) * Polynomial.X ^ ((k + 1) * d) -
              Polynomial.C (r ^ (k + 1)) * Polynomial.X ^ ((k + 2) * d) := by rw [hC, hpow]
    rw [sum_congr rfl hterm, sum_range_sub' (fun k => Polynomial.C (r ^ k) * Polynomial.X ^ ((k + 1) * d))]
    simp only [pow_zero, map_one, zero_add, one_mul]
  have hCr : Polynomial.C r + Polynomial.C η = 1 := by
    rw [← map_add]; dsimp only [r]; simp only [sub_add_cancel, map_one]
  have hCm : Polynomial.C η * Polynomial.C (r ^ K) = Polynomial.C (η * r ^ K) := (map_mul _ _ _).symm
  calc (1 - Polynomial.C r * Polynomial.X ^ d) *
          (1 - Polynomial.C η * ∑ k ∈ range K, Polynomial.C (r ^ k) * Polynomial.X ^ ((k + 1) * d))
      = (1 - Polynomial.C r * Polynomial.X ^ d) -
          Polynomial.C η * ((1 - Polynomial.C r * Polynomial.X ^ d) *
            ∑ k ∈ range K, Polynomial.C (r ^ k) * Polynomial.X ^ ((k + 1) * d)) := by ring
    _ = (1 - Polynomial.C r * Polynomial.X ^ d) -
          Polynomial.C η * (Polynomial.X ^ d - Polynomial.C (r ^ K) * Polynomial.X ^ ((K + 1) * d)) := by
          rw [hsum]
    _ = 1 - (Polynomial.C r + Polynomial.C η) * Polynomial.X ^ d +
          (Polynomial.C η * Polynomial.C (r ^ K)) * Polynomial.X ^ ((K + 1) * d) := by ring
    _ = 1 - Polynomial.X ^ d + Polynomial.C (η * r ^ K) * Polynomial.X ^ ((K + 1) * d) := by
          rw [hCr, hCm, one_mul]

private lemma geom_mul_Ftilde_coeff_eq {d K L : ℕ} (hd : 1 ≤ d) (hL : L ≤ (K + 1) * d) (η : ℝ) :
    ∀ m < L, (geomPoly d K 1 * Ftilde d K η).coeff m = (geomPoly d K (1 - η)).coeff m := by
  set r := 1 - η
  set H := geomPoly d K 1 * Ftilde d K η - geomPoly d K r
  have hHmul : (1 - Polynomial.C r * Polynomial.X ^ d) * H =
      Polynomial.X ^ ((K + 1) * d) *
        (geomPoly d K 1 * Polynomial.C (η * r ^ K) + Polynomial.C (r ^ (K + 1)) - 1) := by
    have h1 := one_sub_mul_Ftilde d K η
    have h2 := one_sub_mul_geomPoly d K 1
    simp only [map_one, one_mul, one_pow] at h2
    have h3 := one_sub_mul_geomPoly d K r
    calc (1 - Polynomial.C r * Polynomial.X ^ d) * H
        = geomPoly d K 1 * ((1 - Polynomial.C r * Polynomial.X ^ d) * Ftilde d K η) -
            (1 - Polynomial.C r * Polynomial.X ^ d) * geomPoly d K r := by dsimp only [H]; ring
      _ = geomPoly d K 1 * (1 - Polynomial.X ^ d + Polynomial.C (η * r ^ K) * Polynomial.X ^ ((K + 1) * d)) -
            (1 - Polynomial.C (r ^ (K + 1)) * Polynomial.X ^ ((K + 1) * d)) := by rw [h1, h3]
      _ = ((1 - Polynomial.X ^ d) * geomPoly d K 1) +
            geomPoly d K 1 * Polynomial.C (η * r ^ K) * Polynomial.X ^ ((K + 1) * d) -
            1 + Polynomial.C (r ^ (K + 1)) * Polynomial.X ^ ((K + 1) * d) := by ring
      _ = (1 - Polynomial.X ^ ((K + 1) * d)) +
            geomPoly d K 1 * Polynomial.C (η * r ^ K) * Polynomial.X ^ ((K + 1) * d) -
            1 + Polynomial.C (r ^ (K + 1)) * Polynomial.X ^ ((K + 1) * d) := by rw [h2]
      _ = Polynomial.X ^ ((K + 1) * d) *
            (geomPoly d K 1 * Polynomial.C (η * r ^ K) + Polynomial.C (r ^ (K + 1)) - 1) := by ring
  have hH_zero : ∀ m, m < (K + 1) * d → H.coeff m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have h0 : ((1 - Polynomial.C r * Polynomial.X ^ d) * H).coeff m = 0 := by
        rw [hHmul, Polynomial.coeff_X_pow_mul']
        have hnot : ¬ ((K + 1) * d ≤ m) := by omega
        simp [hnot]
      have hexp : ((1 - Polynomial.C r * Polynomial.X ^ d) * H).coeff m =
          H.coeff m - r * (Polynomial.X ^ d * H).coeff m := by
        have hrew : (1 - Polynomial.C r * Polynomial.X ^ d) * H =
            H - Polynomial.C r * (Polynomial.X ^ d * H) := by ring
        rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rw [hexp, Polynomial.coeff_X_pow_mul'] at h0
      by_cases hdm : d ≤ m
      · simp only [hdm, ↓reduceIte] at h0
        have hprev : H.coeff (m - d) = 0 := ih (m - d) (by omega) (by omega)
        rw [hprev, mul_zero, sub_zero] at h0
        exact h0
      · simp only [hdm, ↓reduceIte, mul_zero, sub_zero] at h0
        exact h0
  intro m hm
  have h0 := hH_zero m (by omega)
  dsimp only [H] at h0
  rw [Polynomial.coeff_sub] at h0
  linarith

private lemma geomPoly_one_coeff {d K m : ℕ} (hd : 1 ≤ d) (hm : m < (K + 1) * d) :
    (geomPoly d K 1).coeff m = if m % d = 0 then 1 else 0 := by
  unfold geomPoly
  rw [coeff_finset_sum]
  have hterm : ∀ k ∈ range (K + 1),
      (Polynomial.C ((1 : ℝ) ^ k) * Polynomial.X ^ (k * d)).coeff m =
      if m = k * d then 1 else 0 := by
    intro k _
    rw [one_pow, Polynomial.coeff_C_mul_X_pow]
  rw [sum_congr rfl hterm]
  by_cases hdiv : m % d = 0
  · simp only [hdiv, ↓reduceIte]
    have hq_lt : m / d < K + 1 := by
      have h1 := Nat.div_add_mod m d
      rw [hdiv, add_zero] at h1
      have : d * (m / d) < d * (K + 1) := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have heq : ∀ k ∈ range (K + 1), (if m = k * d then (1 : ℝ) else 0) =
        if m / d = k then 1 else 0 := by
      intro k _
      have hiff : m = k * d ↔ m / d = k := by
        constructor
        · intro h
          rw [h, Nat.mul_div_cancel k hd]
        · intro h
          have h1 := Nat.div_add_mod m d
          rw [hdiv, add_zero, h] at h1
          linarith
      simp only [hiff]
    rw [sum_congr rfl heq, sum_ite_eq (range (K + 1)) (m / d)]
    simp [mem_range.mpr hq_lt]
  · simp only [hdiv, ↓reduceIte]
    refine sum_eq_zero fun k _ => ?_
    have hne : m ≠ k * d := by
      intro heq
      apply hdiv
      rw [heq]
      exact Nat.mul_mod_left k d
    simp [hne]

private lemma sum_sq_coeff_Ftilde_sub_one {d K Q : ℕ} (hd : 1 ≤ d) (hQ : K * d < Q) (η : ℝ) :
    ∑ m ∈ range Q, ((Ftilde d K η - 1).coeff m) ^ 2 =
      ∑ k ∈ range K, (η * (1 - η) ^ k) ^ 2 := by
  have hrew : Ftilde d K η - 1 =
      -(Polynomial.C η * ∑ k ∈ range K, Polynomial.C ((1 - η) ^ k) * Polynomial.X ^ ((k + 1) * d)) := by
    unfold Ftilde; ring
  have hcoeff : ∀ m, ((Ftilde d K η - 1).coeff m) ^ 2 =
      (∑ k ∈ range K, if m = (k + 1) * d then η * (1 - η) ^ k else 0) ^ 2 := by
    intro m
    rw [hrew, Polynomial.coeff_neg, neg_sq, Polynomial.coeff_C_mul, coeff_finset_sum,
      mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> ring
  rw [sum_congr rfl (fun m _ => hcoeff m)]
  have himg : ∀ k ∈ range K, (k + 1) * d ∈ range Q := by
    intro k hk
    have hk' : k < K := mem_range.mp hk
    have : (k + 1) * d ≤ K * d := Nat.mul_le_mul_right d hk'
    exact mem_range.mpr (by omega)
  have hinj : ∀ a ∈ range K, ∀ b ∈ range K, (a + 1) * d = (b + 1) * d → a = b := by
    intro a _ b _ hab
    have h1 := Nat.eq_of_mul_eq_mul_right hd hab
    omega
  have hsub : (range K).image (fun k => (k + 1) * d) ⊆ range Q := by
    intro m hm
    rcases mem_image.mp hm with ⟨k, hk, rfl⟩
    exact himg k hk
  rw [← sum_subset hsub (fun m _ hm => by
    have h0 : ∑ k ∈ range K, (if m = (k + 1) * d then η * (1 - η) ^ k else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hne : m ≠ (k + 1) * d := fun h => hm (mem_image.mpr ⟨k, hk, h.symm⟩)
      simp [hne]
    rw [h0, zero_pow (by norm_num)])]
  rw [sum_image hinj]
  refine sum_congr rfl fun k hk => ?_
  congr 1
  have heq : ∀ j ∈ range K,
      (if (k + 1) * d = (j + 1) * d then η * (1 - η) ^ j else 0) =
      if k = j then η * (1 - η) ^ j else 0 := by
    intro j hj
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (k + 1) * d ≠ (j + 1) * d := fun h => hkj (hinj k hk j hj h)
      simp [hkj, hne]
  rw [sum_congr rfl heq, sum_ite_eq (range K) k]
  simp [hk]

private lemma sum_sq_coeff_geomPoly {d K Q : ℕ} (hd : 1 ≤ d) (hQ : K * d < Q) (r : ℝ) :
    ∑ m ∈ range Q, ((geomPoly d K r).coeff m) ^ 2 =
      ∑ k ∈ range (K + 1), (r ^ k) ^ 2 := by
  have hcoeff : ∀ m, (geomPoly d K r).coeff m =
      ∑ k ∈ range (K + 1), if m = k * d then r ^ k else 0 := by
    intro m
    unfold geomPoly
    rw [coeff_finset_sum]
    refine sum_congr rfl fun k _ => Polynomial.coeff_C_mul_X_pow _ _ _
  rw [sum_congr rfl (fun m _ => by rw [hcoeff m])]
  have hinj : ∀ a ∈ range (K + 1), ∀ b ∈ range (K + 1), a * d = b * d → a = b :=
    fun _ _ _ _ hab => Nat.eq_of_mul_eq_mul_right hd hab
  have hsub : (range (K + 1)).image (fun k => k * d) ⊆ range Q := by
    intro m hm
    rcases mem_image.mp hm with ⟨k, hk, rfl⟩
    have hk' : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have : k * d ≤ K * d := Nat.mul_le_mul_right d hk'
    exact mem_range.mpr (by omega)
  rw [← sum_subset hsub (fun m _ hm => by
    have h0 : ∑ k ∈ range (K + 1), (if m = k * d then r ^ k else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hne : m ≠ k * d := fun h => hm (mem_image.mpr ⟨k, hk, h.symm⟩)
      simp [hne]
    rw [h0, zero_pow (by norm_num)])]
  rw [sum_image hinj]
  refine sum_congr rfl fun k hk => ?_
  congr 1
  have heq : ∀ j ∈ range (K + 1),
      (if k * d = j * d then r ^ j else 0) = if k = j then r ^ j else 0 := by
    intro j hj
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : k * d ≠ j * d := fun h => hkj (hinj k hk j hj h)
      simp [hkj, hne]
  rw [sum_congr rfl heq, sum_ite_eq (range (K + 1)) k]
  simp [hk]

-- ============================================================
-- BLOCK 4C: UNIT CIRCLE BOUNDS, WEIERSTRASS, AND MVAL SUM
-- ============================================================

private lemma Mval_ge_1350 (d : ℕ) : 1350 ≤ Mval d := by
  unfold Mval
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · have h6 : 6 ≤ d := by omega
    have hpow : 6 ^ 7 ≤ d ^ 7 := Nat.pow_le_pow_left h6 7
    omega

private lemma Mval_ge_400_mul {d : ℕ} (hd : 7 ≤ d) : 400 * d * (d - 1) ≤ Mval d := by
  unfold Mval
  simp only [show ¬ (d = 1) by omega, show ¬ (d ≤ 4) by omega, show ¬ (d = 5) by omega, ↓reduceIte]
  by_cases h7 : d = 7
  · subst h7; norm_num
  · have h8 : 8 ≤ d := by omega
    have hpow5 : 8 ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left h8 5
    have h1 : 48 * (400 * d * (d - 1)) ≤ d ^ 7 := by
      have h2 : 19200 ≤ d ^ 5 := by omega
      have h3 : 19200 * d ^ 2 ≤ d ^ 5 * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) h2
      have h4 : d * (d - 1) ≤ d ^ 2 := by
        have : d - 1 ≤ d := Nat.sub_le d 1
        calc d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d this
          _ = d ^ 2 := (sq d).symm
      have h5 : 48 * (400 * d * (d - 1)) = 19200 * (d * (d - 1)) := by ring
      have h6 : d ^ 5 * d ^ 2 = d ^ 7 := by ring
      nlinarith
    omega

private lemma sum_inv_Mval_lt (N : ℕ) :
    ∑ d ∈ Icc 1 N, (1 : ℝ) / (Mval d : ℝ) < 1 / 500 := by
  have hsplit : ∑ d ∈ Icc 1 N, (1 : ℝ) / (Mval d : ℝ) ≤
      (∑ d ∈ Icc 1 6, (1 : ℝ) / (Mval d : ℝ)) +
      (∑ d ∈ Icc 7 (max N 6), (1 : ℝ) / (Mval d : ℝ)) := by
    have hsub : Icc 1 N ⊆ Icc 1 6 ∪ Icc 7 (max N 6) := by
      intro d hd
      have hd' := mem_Icc.mp hd
      by_cases h6 : d ≤ 6
      · exact mem_union_left _ (mem_Icc.mpr ⟨hd'.1, h6⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, le_max_of_le_left hd'.2⟩)
    have hdisj : Disjoint (Icc 1 6) (Icc 7 (max N 6)) := by
      rw [disjoint_left]
      intro d h1 h2
      have a1 := mem_Icc.mp h1
      have a2 := mem_Icc.mp h2
      omega
    rw [← sum_union hdisj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity
  have hsmall : ∑ d ∈ Icc 1 6, (1 : ℝ) / (Mval d : ℝ) =
      1 / 1350 + 1 / 100000 + 1 / 100000 + 1 / 100000 + 1 / 1620 + 1 / 5832 := by
    have hset : Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [hset]
    simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, sum_singleton]
    norm_num [Mval]
  have htail : ∑ d ∈ Icc 7 (max N 6), (1 : ℝ) / (Mval d : ℝ) ≤ 1 / 2400 := by
    set T := max N 6 - 6
    have hIcc : Icc 7 (max N 6) = (range T).image (fun k => k + 7) := by
      ext d
      simp only [mem_Icc, mem_image, mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨d - 7, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hIcc, sum_image (fun a _ b _ hab => by omega)]
    calc ∑ k ∈ range T, (1 : ℝ) / (Mval (k + 7) : ℝ)
        ≤ ∑ k ∈ range T, (1 / 400 : ℝ) * ((1 : ℝ) / ((k + 6 : ℕ) : ℝ) - (1 : ℝ) / ((k + 7 : ℕ) : ℝ)) := by
          refine sum_le_sum fun k _ => ?_
          have hge := Mval_ge_400_mul (d := k + 7) (by omega)
          have hsub6 : k + 7 - 1 = k + 6 := by omega
          rw [hsub6] at hge
          have hgeR : (400 : ℝ) * ((k + 7 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) ≤ (Mval (k + 7) : ℝ) := by
            exact_mod_cast hge
          have hpos1 : (0 : ℝ) < (400 : ℝ) * ((k + 7 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) := by positivity
          have hdiff : (1 / 400 : ℝ) * ((1 : ℝ) / ((k + 6 : ℕ) : ℝ) - (1 : ℝ) / ((k + 7 : ℕ) : ℝ)) =
              1 / ((400 : ℝ) * ((k + 7 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ)) := by
            have ha : ((k + 6 : ℕ) : ℝ) ≠ 0 := by positivity
            have hb : ((k + 7 : ℕ) : ℝ) ≠ 0 := by positivity
            have hsub1 : ((k + 7 : ℕ) : ℝ) - ((k + 6 : ℕ) : ℝ) = 1 := by push_cast; ring
            calc (1 / 400 : ℝ) * ((1 : ℝ) / ((k + 6 : ℕ) : ℝ) - (1 : ℝ) / ((k + 7 : ℕ) : ℝ))
                = (1 / 400 : ℝ) * ((((k + 7 : ℕ) : ℝ) - ((k + 6 : ℕ) : ℝ)) /
                    (((k + 6 : ℕ) : ℝ) * ((k + 7 : ℕ) : ℝ))) := by
                    congr 1; rw [div_sub_div _ _ ha hb, one_mul, mul_one]
              _ = 1 / ((400 : ℝ) * ((k + 7 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ)) := by
                    rw [hsub1]; ring
          rw [hdiff]
          exact one_div_le_one_div_of_le hpos1 hgeR
      _ = (1 / 400 : ℝ) * ∑ k ∈ range T, ((1 : ℝ) / ((k + 6 : ℕ) : ℝ) - (1 : ℝ) / ((k + 7 : ℕ) : ℝ)) := by
          rw [← mul_sum]
      _ = (1 / 400 : ℝ) * ((1 : ℝ) / (6 : ℝ) - (1 : ℝ) / ((T + 6 : ℕ) : ℝ)) := by
          congr 1
          have htele := sum_range_sub' (fun k => (1 : ℝ) / ((k + 6 : ℕ) : ℝ)) T
          simpa only [zero_add, Nat.cast_ofNat] using htele
      _ ≤ 1 / 2400 := by
          have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((T + 6 : ℕ) : ℝ) := by positivity
          linarith
  linarith

private def etaVal (d : ℕ) : ℝ := 4 / ((Mval d : ℝ) ^ 2)

private lemma etaVal_pos (d : ℕ) : 0 < etaVal d := by
  unfold etaVal
  have hM : (0 : ℝ) < (Mval d : ℝ) := by exact_mod_cast Mval_pos d
  positivity

private lemma etaVal_le (d : ℕ) : etaVal d ≤ 4 / (1350 : ℝ) ^ 2 := by
  unfold etaVal
  have hM : (1350 : ℝ) ≤ (Mval d : ℝ) := by exact_mod_cast Mval_ge_1350 d
  have hsq : (1350 : ℝ) ^ 2 ≤ (Mval d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hM 2
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq

private lemma sum_etaVal_lt (N : ℕ) : ∑ d ∈ Icc 1 N, etaVal d < 1 / 200 := by
  have h1 : ∀ d ∈ Icc 1 N, etaVal d ≤ (4 / 1350 : ℝ) * ((1 : ℝ) / (Mval d : ℝ)) := by
    intro d _
    unfold etaVal
    have hM : (1350 : ℝ) ≤ (Mval d : ℝ) := by exact_mod_cast Mval_ge_1350 d
    have hMpos : (0 : ℝ) < (Mval d : ℝ) := by linarith
    have hinv : (1 : ℝ) / (Mval d : ℝ) ≤ 1 / 1350 := one_div_le_one_div_of_le (by norm_num) hM
    calc 4 / (Mval d : ℝ) ^ 2
        = (4 * ((1 : ℝ) / (Mval d : ℝ))) * ((1 : ℝ) / (Mval d : ℝ)) := by ring
      _ ≤ (4 * (1 / 1350 : ℝ)) * ((1 : ℝ) / (Mval d : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (4 / 1350 : ℝ) * ((1 : ℝ) / (Mval d : ℝ)) := by ring
  calc ∑ d ∈ Icc 1 N, etaVal d
      ≤ ∑ d ∈ Icc 1 N, (4 / 1350 : ℝ) * ((1 : ℝ) / (Mval d : ℝ)) := sum_le_sum h1
    _ = (4 / 1350 : ℝ) * ∑ d ∈ Icc 1 N, (1 : ℝ) / (Mval d : ℝ) := by rw [← mul_sum]
    _ < (4 / 1350 : ℝ) * (1 / 500 : ℝ) := mul_lt_mul_of_pos_left (sum_inv_Mval_lt N) (by norm_num)
    _ ≤ 1 / 200 := by norm_num

private lemma norm_one_sub_mul_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    {w : ℂ} (hw : ‖w‖ = 1) :
    η ≤ ‖1 - ((1 - η : ℝ) : ℂ) * w‖ ∧
      ‖1 - w‖ ≤ (1 + 3 / 4 * η) * ‖1 - ((1 - η : ℝ) : ℂ) * w‖ := by
  set r := 1 - η
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq w
    rw [hw, one_pow, Complex.normSq_apply] at h1
    nlinarith
  have hns1 : ‖1 - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hns2 : ‖1 - (r : ℂ) * w‖ ^ 2 = η ^ 2 + r * ‖1 - w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hns1]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub]
    dsimp only [r]
    nlinarith [hw2]
  constructor
  · have hsq : η ^ 2 ≤ ‖1 - (r : ℂ) * w‖ ^ 2 := by
      rw [hns2]
      have : 0 ≤ r * ‖1 - w‖ ^ 2 := mul_nonneg hr0 (sq_nonneg _)
      linarith
    have hnn : 0 ≤ ‖1 - (r : ℂ) * w‖ := norm_nonneg _
    nlinarith
  · have hcoef : 1 ≤ (1 + 3 / 4 * η) ^ 2 * r := by
      dsimp only [r]
      nlinarith [sq_nonneg η]
    have hsq : ‖1 - w‖ ^ 2 ≤ ((1 + 3 / 4 * η) * ‖1 - (r : ℂ) * w‖) ^ 2 := by
      rw [mul_pow, hns2]
      have h1 : ‖1 - w‖ ^ 2 ≤ (1 + 3 / 4 * η) ^ 2 * (r * ‖1 - w‖ ^ 2) := by
        calc ‖1 - w‖ ^ 2 = 1 * ‖1 - w‖ ^ 2 := (one_mul _).symm
          _ ≤ ((1 + 3 / 4 * η) ^ 2 * r) * ‖1 - w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          _ = (1 + 3 / 4 * η) ^ 2 * (r * ‖1 - w‖ ^ 2) := by ring
      have h2 : 0 ≤ (1 + 3 / 4 * η) ^ 2 * η ^ 2 := by positivity
      linarith
    have hnn : 0 ≤ (1 + 3 / 4 * η) * ‖1 - (r : ℂ) * w‖ := by positivity
    nlinarith [norm_nonneg (1 - w)]

private lemma norm_Ftilde_le {d K : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hK : (1 - η) ^ K ≤ η / 4) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Polynomial.aeval z (Ftilde d K η)‖ ≤ 1 + η := by
  set w : ℂ := z ^ d
  have hw : ‖w‖ = 1 := by dsimp only [w]; rw [norm_pow, hz, one_pow]
  obtain ⟨hden, hrat⟩ := norm_one_sub_mul_bounds hη0 hη1 hw
  have hden_pos : 0 < ‖1 - ((1 - η : ℝ) : ℂ) * w‖ := lt_of_lt_of_le hη0 hden
  have heval := congr_arg (Polynomial.aeval z) (one_sub_mul_Ftilde d K η)
  simp only [map_mul, map_add, map_sub, map_one, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X] at heval
  have heval' : (1 - ((1 - η : ℝ) : ℂ) * w) * Polynomial.aeval z (Ftilde d K η) =
      (1 - w) + ((η * (1 - η) ^ K : ℝ) : ℂ) * z ^ ((K + 1) * d) := by
    have halg : ∀ x : ℝ, (algebraMap ℝ ℂ) x = (x : ℂ) := fun _ => rfl
    simp only [halg] at heval
    dsimp only [w]
    push_cast at heval ⊢
    exact heval
  have hnorm_eq : ‖1 - ((1 - η : ℝ) : ℂ) * w‖ * ‖Polynomial.aeval z (Ftilde d K η)‖ =
      ‖(1 - w) + ((η * (1 - η) ^ K : ℝ) : ℂ) * z ^ ((K + 1) * d)‖ := by
    rw [← norm_mul]
    exact congr_arg norm heval'
  have htri : ‖(1 - w) + ((η * (1 - η) ^ K : ℝ) : ℂ) * z ^ ((K + 1) * d)‖ ≤
      ‖1 - w‖ + η * (1 - η) ^ K := by
    calc ‖(1 - w) + ((η * (1 - η) ^ K : ℝ) : ℂ) * z ^ ((K + 1) * d)‖
        ≤ ‖1 - w‖ + ‖((η * (1 - η) ^ K : ℝ) : ℂ) * z ^ ((K + 1) * d)‖ := norm_add_le _ _
      _ = ‖1 - w‖ + η * (1 - η) ^ K := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz, one_pow, mul_one,
            abs_of_nonneg (mul_nonneg (le_of_lt hη0) (pow_nonneg (by linarith) K))]
  have htail : η * (1 - η) ^ K ≤ (η / 4) * ‖1 - ((1 - η : ℝ) : ℂ) * w‖ := by
    calc η * (1 - η) ^ K ≤ ‖1 - ((1 - η : ℝ) : ℂ) * w‖ * (η / 4) :=
          mul_le_mul hden hK (pow_nonneg (by linarith) K) (norm_nonneg _)
      _ = (η / 4) * ‖1 - ((1 - η : ℝ) : ℂ) * w‖ := by ring
  have hprod : ‖1 - ((1 - η : ℝ) : ℂ) * w‖ * ‖Polynomial.aeval z (Ftilde d K η)‖ ≤
      ‖1 - ((1 - η : ℝ) : ℂ) * w‖ * (1 + η) := by
    linarith
  exact le_of_mul_le_mul_left hprod hden_pos

private lemma weierstrass_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1 / 2) :
    ∏ i ∈ s, (1 + a i) ≤ 1 + 2 * ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx, sum_insert hx]
    rw [sum_insert hx] at hsum
    have hx_nn : 0 ≤ a x := ha x (mem_insert_self x s)
    have hs_nn : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
    have hsum_s : ∑ i ∈ s, a i ≤ 1 / 2 := by linarith
    have hP_nn : 0 ≤ ∏ i ∈ s, (1 + a i) := prod_nonneg fun i hi => by linarith [hs_nn i hi]
    have hih := ih hs_nn hsum_s
    nlinarith

private lemma norm_Ftilde_prod_le {N K : ℕ}
    (hK : ∀ d ∈ Icc 1 N, (1 - etaVal d) ^ K ≤ etaVal d / 4)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 N) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∏ d ∈ s, Polynomial.aeval z (Ftilde d K (etaVal d))‖ ≤ 101 / 100 := by
  rw [norm_prod]
  have hterm : ∀ d ∈ s, ‖Polynomial.aeval z (Ftilde d K (etaVal d))‖ ≤ 1 + etaVal d := by
    intro d hd
    have hdN := hs hd
    have hη1 : etaVal d ≤ 1 / 4 := le_trans (etaVal_le d) (by norm_num)
    exact norm_Ftilde_le (etaVal_pos d) hη1 (hK d hdN) hz
  have hsum_le : ∑ d ∈ s, etaVal d ≤ 1 / 200 := by
    have h1 : ∑ d ∈ s, etaVal d ≤ ∑ d ∈ Icc 1 N, etaVal d :=
      sum_le_sum_of_subset_of_nonneg hs fun d _ _ => le_of_lt (etaVal_pos d)
    linarith [sum_etaVal_lt N]
  have hprod_mono : ∀ (t : Finset ℕ) (f g : ℕ → ℝ),
      (∀ i ∈ t, 0 ≤ f i) → (∀ i ∈ t, f i ≤ g i) → ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i := by
    intro t f g
    induction t using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a t ha ih =>
      intro hf hfg
      rw [prod_insert ha, prod_insert ha]
      have h1 := ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi))
      have hnn1 : 0 ≤ ∏ i ∈ t, f i := prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)
      have hnn2 : 0 ≤ g a := le_trans (hf a (mem_insert_self a t)) (hfg a (mem_insert_self a t))
      exact mul_le_mul (hfg a (mem_insert_self a t)) h1 hnn1 hnn2
  calc ∏ d ∈ s, ‖Polynomial.aeval z (Ftilde d K (etaVal d))‖
      ≤ ∏ d ∈ s, (1 + etaVal d) := hprod_mono s _ _ (fun _ _ => norm_nonneg _) hterm
    _ ≤ 1 + 2 * ∑ d ∈ s, etaVal d :=
        weierstrass_prod_le s etaVal (fun d _ => le_of_lt (etaVal_pos d)) (by linarith)
    _ ≤ 101 / 100 := by linarith

private lemma prod_Icc_sub_one (N : ℕ) (f : ℕ → Polynomial ℝ) :
    (∏ d ∈ Icc 1 N, f d) - 1 =
      ∑ d ∈ Icc 1 N, (∏ j ∈ Icc 1 (d - 1), f j) * (f d - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : N + 1 ∉ Icc 1 N := by simp only [mem_Icc]; omega
    rw [hIcc, prod_insert hnot, sum_insert hnot, Nat.add_sub_cancel]
    have hrew : f (N + 1) * (∏ d ∈ Icc 1 N, f d) - 1 =
        ((∏ d ∈ Icc 1 N, f d) - 1) + (∏ j ∈ Icc 1 N, f j) * (f (N + 1) - 1) := by ring
    rw [hrew, ih]
    ring

-- ============================================================
-- BLOCK 5: MATRIX CONSTRUCTION, COLUMN BUDGET, AND COLORING
-- ============================================================

private lemma sum_abs_sub_range_le {S t : ℕ} (ht : t < S) :
    2 * ∑ t' ∈ range S, |(t : ℝ) - (t' : ℝ)| ≤ (S : ℝ) * (S : ℝ) := by
  have hsplit : ∑ t' ∈ range S, |(t : ℝ) - (t' : ℝ)| =
      (∑ t' ∈ range t, ((t : ℝ) - (t' : ℝ))) +
      (∑ k ∈ range (S - t), (k : ℝ)) := by
    have hS : S = t + (S - t) := by omega
    conv_lhs => rw [hS, sum_range_add]
    congr 1
    · refine sum_congr rfl fun t' ht' => ?_
      have hlt : (t' : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_of_lt (mem_range.mp ht')
      exact abs_of_nonneg (by linarith)
    · refine sum_congr rfl fun k _ => ?_
      have hge : (t : ℝ) ≤ ((t + k : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [abs_of_nonpos (by linarith)]
      push_cast; ring
  have hsum_id : ∀ n : ℕ, 2 * ∑ k ∈ range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast; ring
  have hleft : 2 * ∑ t' ∈ range t, ((t : ℝ) - (t' : ℝ)) = (t : ℝ) * ((t : ℝ) + 1) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub, hsum_id t]
    ring
  rw [hsplit, mul_add, hleft, hsum_id (S - t)]
  have hSt : ((S - t : ℕ) : ℝ) = (S : ℝ) - (t : ℝ) := by
    have hle : t ≤ S := le_of_lt ht
    exact Nat.cast_sub hle
  rw [hSt]
  have htR : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hSR : (t : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast ht
  nlinarith

private def FprodPoly (N K : ℕ) : Polynomial ℝ :=
  ∏ d ∈ Icc 1 N, Ftilde d K (etaVal d)

private def FwithoutPoly (N K d : ℕ) : Polynomial ℝ :=
  ∏ j ∈ (Icc 1 N).erase d, Ftilde j K (etaVal j)

private def WtildePoly (N K d : ℕ) : Polynomial ℝ :=
  geomPoly d K (1 - etaVal d) * FwithoutPoly N K d

private def Pmat (N Npad K : ℕ) (i j : Fin Npad) : ℝ :=
  if j.1 < i.1 then -((FprodPoly N K).coeff (i.1 - j.1)) else 0

private def rowsDSet (Npad d : ℕ) : Finset (ℕ × ℕ) :=
  ((range d) ×ˢ (range Npad)).filter (fun rb => rb.1 + (rb.2 * Sval d + Sval d - 1) * d < Npad)

private def rowsSet (N Npad : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 N).biUnion fun d => (rowsDSet Npad d).image fun rb => (d, rb.1, rb.2)

private def ArowVal (N Npad K : ℕ) (row : ℕ × ℕ × ℕ) (j : Fin Npad) : ℝ :=
  let d := row.1
  let r := row.2.1
  let b := row.2.2
  (1 / ((Mval d : ℝ) * (Sval d : ℝ))) *
    ∑ t ∈ range (Sval d),
      if h : r + (b * Sval d + t) * d < Npad then
        toepMat Npad (WtildePoly N K d) ⟨r + (b * Sval d + t) * d, h⟩ j
      else 0

private lemma col_norm_P_le {N Npad K : ℕ}
    (hK_decay : ∀ d ∈ Icc 1 N, (1 - etaVal d) ^ K ≤ etaVal d / 4) (j : Fin Npad) :
    ∑ i : Fin Npad, (4 * Pmat N Npad K i j) ^ 2 ≤
      16 * ((101 / 100 : ℝ) * (10 / 7 : ℝ) * (1 / 500 : ℝ)) ^ 2 := by
  let Q : ℕ := max (max (FprodPoly N K - 1).natDegree (K * N)) Npad + 2
  have hQ_F : (FprodPoly N K - 1).natDegree < Q := by omega
  have hQ_Npad : Npad ≤ Q := by omega
  have hP_to_coeff : ∑ i : Fin Npad, (Pmat N Npad K i j) ^ 2 ≤
      ∑ m ∈ range Q, ((FprodPoly N K - 1).coeff m) ^ 2 := by
    have h1 : ∑ i : Fin Npad, (Pmat N Npad K i j) ^ 2 =
        ∑ i ∈ (univ : Finset (Fin Npad)).filter (fun i : Fin Npad => j.1 < i.1),
          ((FprodPoly N K - 1).coeff (i.1 - j.1)) ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      unfold Pmat
      by_cases hij : j.1 < i.1
      · simp only [hij, ↓reduceIte, neg_sq]
        rw [Polynomial.coeff_sub, Polynomial.coeff_one]
        have hne : i.1 - j.1 ≠ 0 := by omega
        simp [hne]
      · simp [hij]
    rw [h1]
    have hsub : ((univ : Finset (Fin Npad)).filter (fun i : Fin Npad => j.1 < i.1)).image
        (fun i : Fin Npad => i.1 - j.1) ⊆ range Q := by
      intro m hm
      rcases mem_image.mp hm with ⟨i, _, rfl⟩
      exact mem_range.mpr (by omega)
    have hinj : ∀ a ∈ (univ : Finset (Fin Npad)).filter (fun i : Fin Npad => j.1 < i.1),
        ∀ b ∈ (univ : Finset (Fin Npad)).filter (fun i : Fin Npad => j.1 < i.1),
        a.1 - j.1 = b.1 - j.1 → a = b := by
      intro a ha b hb hab
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      exact Fin.ext (by omega)
    rw [← sum_image (f := fun m => ((FprodPoly N K - 1).coeff m) ^ 2) hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => sq_nonneg _
  have hsqrt_le : Real.sqrt (∑ m ∈ range Q, ((FprodPoly N K - 1).coeff m) ^ 2) ≤
      (101 / 100 : ℝ) * (10 / 7 : ℝ) * (1 / 500 : ℝ) := by
    rw [dft_parseval (FprodPoly N K - 1) hQ_F]
    have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have htele : ∀ l ∈ range Q,
        ‖Polynomial.aeval (rootQ Q ^ l) (FprodPoly N K - 1)‖ ≤
        ∑ d ∈ Icc 1 N, (101 / 100 : ℝ) * ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖ := by
      intro l _
      have hFsub : FprodPoly N K - 1 =
          ∑ d ∈ Icc 1 N, (∏ j ∈ Icc 1 (d - 1), Ftilde j K (etaVal j)) *
            (Ftilde d K (etaVal d) - 1) := prod_Icc_sub_one N (fun d => Ftilde d K (etaVal d))
      rw [hFsub, map_sum]
      calc ‖∑ d ∈ Icc 1 N, Polynomial.aeval (rootQ Q ^ l)
              ((∏ j ∈ Icc 1 (d - 1), Ftilde j K (etaVal j)) * (Ftilde d K (etaVal d) - 1))‖
          ≤ ∑ d ∈ Icc 1 N, ‖Polynomial.aeval (rootQ Q ^ l)
              ((∏ j ∈ Icc 1 (d - 1), Ftilde j K (etaVal j)) * (Ftilde d K (etaVal d) - 1))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ Icc 1 N, (101 / 100 : ℝ) *
              ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖ := by
            refine sum_le_sum fun d hd => ?_
            rw [map_mul, map_prod, norm_mul]
            have hsub_d : Icc 1 (d - 1) ⊆ Icc 1 N := by
              intro x hx; have hx' := mem_Icc.mp hx; have hd' := mem_Icc.mp hd
              exact mem_Icc.mpr ⟨hx'.1, by omega⟩
            have hz1 : ‖rootQ Q ^ l‖ = 1 := by rw [norm_pow, norm_rootQ, one_pow]
            exact mul_le_mul_of_nonneg_right
              (norm_Ftilde_prod_le hK_decay _ hsub_d hz1) (norm_nonneg _)
    have hsq_le : ∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) (FprodPoly N K - 1)‖ ^ 2 ≤
        ∑ l ∈ range Q, (∑ d ∈ Icc 1 N,
          (101 / 100 : ℝ) * ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖) ^ 2 := by
      refine sum_le_sum fun l hl => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (htele l hl) 2
    have htri := sqrt_sum_sq_finset_le (range Q) (Icc 1 N)
      (fun d l => (101 / 100 : ℝ) * ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖)
      (fun d _ l _ => by positivity)
    have hstep1 : Real.sqrt ((1 / (Q : ℝ)) * ∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) (FprodPoly N K - 1)‖ ^ 2) ≤
        ∑ d ∈ Icc 1 N, (101 / 100 : ℝ) *
          Real.sqrt ((1 / (Q : ℝ)) * ∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity)]
      calc Real.sqrt (1 / (Q : ℝ)) * Real.sqrt (∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) (FprodPoly N K - 1)‖ ^ 2)
          ≤ Real.sqrt (1 / (Q : ℝ)) * ∑ d ∈ Icc 1 N,
              Real.sqrt (∑ l ∈ range Q, ((101 / 100 : ℝ) *
                ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_trans (Real.sqrt_le_sqrt hsq_le) htri) (Real.sqrt_nonneg _)
        _ = ∑ d ∈ Icc 1 N, (101 / 100 : ℝ) *
              Real.sqrt ((1 / (Q : ℝ)) * ∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖ ^ 2) := by
            rw [mul_sum]
            refine sum_congr rfl fun d _ => ?_
            have hfac : ∑ l ∈ range Q, ((101 / 100 : ℝ) *
                  ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖) ^ 2 =
                (101 / 100 : ℝ) ^ 2 * ∑ l ∈ range Q,
                  ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖ ^ 2 := by
              rw [mul_sum]
              refine sum_congr rfl fun l _ => by ring
            rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
              Real.sqrt_mul (by positivity)]
            ring
    have hterm_d : ∀ d ∈ Icc 1 N,
        Real.sqrt ((1 / (Q : ℝ)) * ∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) (Ftilde d K (etaVal d) - 1)‖ ^ 2) ≤
        (10 / 7 : ℝ) * ((1 : ℝ) / (Mval d : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hdN : d ≤ N := (mem_Icc.mp hd).2
      have hKdQ : K * d < Q := by
        have : K * d ≤ K * N := Nat.mul_le_mul_left K hdN
        omega
      have hdeg : (Ftilde d K (etaVal d) - 1).natDegree < Q := by
        have hrew : Ftilde d K (etaVal d) - 1 =
            -(Polynomial.C (etaVal d) * ∑ k ∈ range K,
              Polynomial.C ((1 - etaVal d) ^ k) * Polynomial.X ^ ((k + 1) * d)) := by
          unfold Ftilde; ring
        rw [hrew, Polynomial.natDegree_neg]
        refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
        have hsum_deg : (∑ k ∈ range K,
            Polynomial.C ((1 - etaVal d) ^ k) * Polynomial.X ^ ((k + 1) * d)).natDegree ≤ K * d := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
          have hk' : k < K := mem_range.mp hk
          have hle : (k + 1) * d ≤ K * d := Nat.mul_le_mul_right d hk'
          exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hle
        omega
      rw [← dft_parseval _ hdeg, sum_sq_coeff_Ftilde_sub_one hd1 hKdQ (etaVal d)]
      have hη0 := etaVal_pos d
      have hη_le := etaVal_le d
      set η := etaVal d
      set r := 1 - η
      have hr0 : 0 < r := by dsimp only [r]; linarith [hη_le]
      have hr1 : r < 1 := by dsimp only [r]; linarith
      have hgeom : ∑ k ∈ range K, (η * r ^ k) ^ 2 ≤ η / (2 - η) := by
        have h1 : ∑ k ∈ range K, (η * r ^ k) ^ 2 = η ^ 2 * ∑ k ∈ range K, (r ^ 2) ^ k := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => by ring
        rw [h1]
        have hr2_lt : r ^ 2 < 1 := by nlinarith
        have hgs : ∑ k ∈ range K, (r ^ 2) ^ k = (1 - (r ^ 2) ^ K) / (1 - r ^ 2) := by
          rw [geom_sum_eq (ne_of_lt hr2_lt)]
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
        have hgs_le : ∑ k ∈ range K, (r ^ 2) ^ k ≤ 1 / (1 - r ^ 2) := by
          rw [hgs]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg r) K]) (by linarith)
        have hden : 1 - r ^ 2 = η * (2 - η) := by dsimp only [r]; ring
        calc η ^ 2 * ∑ k ∈ range K, (r ^ 2) ^ k
            ≤ η ^ 2 * (1 / (1 - r ^ 2)) := mul_le_mul_of_nonneg_left hgs_le (sq_nonneg _)
          _ = η / (2 - η) := by
              rw [hden]
              have hne : η ≠ 0 := ne_of_gt hη0
              rw [← mul_div_assoc, mul_one, sq, mul_div_mul_left η (2 - η) hne]
      have h2η : (196 / 100 : ℝ) ≤ 2 - η := by linarith [hη_le]
      have hdiv_le : η / (2 - η) ≤ ((10 / 7 : ℝ) * ((1 : ℝ) / (Mval d : ℝ))) ^ 2 := by
        have h1 : η / (2 - η) ≤ η / (196 / 100 : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hη0) (by norm_num) h2η
        have h2 : η / (196 / 100 : ℝ) = ((10 / 7 : ℝ) * ((1 : ℝ) / (Mval d : ℝ))) ^ 2 := by
          dsimp only [η, etaVal]; ring
        linarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (10 / 7 : ℝ) * ((1 : ℝ) / (Mval d : ℝ)))]
      exact Real.sqrt_le_sqrt (le_trans hgeom hdiv_le)
    calc Real.sqrt ((1 / (Q : ℝ)) * ∑ l ∈ range Q, ‖Polynomial.aeval (rootQ Q ^ l) (FprodPoly N K - 1)‖ ^ 2)
        ≤ ∑ d ∈ Icc 1 N, (101 / 100 : ℝ) * ((10 / 7 : ℝ) * ((1 : ℝ) / (Mval d : ℝ))) :=
          le_trans hstep1 (sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hterm_d d hd) (by norm_num))
      _ = (101 / 100 : ℝ) * (10 / 7 : ℝ) * ∑ d ∈ Icc 1 N, (1 : ℝ) / (Mval d : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun d _ => by ring
      _ ≤ (101 / 100 : ℝ) * (10 / 7 : ℝ) * (1 / 500 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt (sum_inv_Mval_lt N)) (by norm_num)
  have hsq_final : ∑ m ∈ range Q, ((FprodPoly N K - 1).coeff m) ^ 2 ≤
      ((101 / 100 : ℝ) * (10 / 7 : ℝ) * (1 / 500 : ℝ)) ^ 2 := by
    have hnn : 0 ≤ ∑ m ∈ range Q, ((FprodPoly N K - 1).coeff m) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sq_sqrt hnn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have h16 : ∑ i : Fin Npad, (4 * Pmat N Npad K i j) ^ 2 = 16 * ∑ i : Fin Npad, (Pmat N Npad K i j) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
  rw [h16]
  exact mul_le_mul_of_nonneg_left (le_trans hP_to_coeff hsq_final) (by norm_num)

private lemma col_norm_Wtilde_le {N Npad K d : ℕ} (hd : d ∈ Icc 1 N)
    (hK_decay : ∀ d' ∈ Icc 1 N, (1 - etaVal d') ^ K ≤ etaVal d' / 4) (j : Fin Npad) :
    ∑ n : Fin Npad, (toepMat Npad (WtildePoly N K d) n j) ^ 2 ≤
      (101 / 100 : ℝ) ^ 2 / (etaVal d * (196 / 100 : ℝ)) := by
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  let Qd : ℕ := max (max (WtildePoly N K d).natDegree (K * d)) Npad + 2
  have hQd_W : (WtildePoly N K d).natDegree < Qd := by omega
  have hQd_K : K * d < Qd := by omega
  have hQd_g : (geomPoly d K (1 - etaVal d)).natDegree < Qd := by
    unfold geomPoly
    have hsum_deg : (∑ k ∈ range (K + 1),
        Polynomial.C ((1 - etaVal d) ^ k) * Polynomial.X ^ (k * d)).natDegree ≤ K * d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      have hk' : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.mul_le_mul_right d hk')
    omega
  have hcol_W : ∑ n : Fin Npad, (toepMat Npad (WtildePoly N K d) n j) ^ 2 ≤
      ∑ m ∈ range Qd, ((WtildePoly N K d).coeff m) ^ 2 := by
    have h2 : ∑ n : Fin Npad, (toepMat Npad (WtildePoly N K d) n j) ^ 2 =
        ∑ n ∈ (univ : Finset (Fin Npad)).filter (fun n : Fin Npad => j.1 ≤ n.1),
          ((WtildePoly N K d).coeff (n.1 - j.1)) ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      unfold toepMat
      split_ifs <;> simp
    rw [h2]
    have hinj : ∀ a ∈ (univ : Finset (Fin Npad)).filter (fun n : Fin Npad => j.1 ≤ n.1),
        ∀ b ∈ (univ : Finset (Fin Npad)).filter (fun n : Fin Npad => j.1 ≤ n.1),
        a.1 - j.1 = b.1 - j.1 → a = b := by
      intro a ha b hb hab
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      exact Fin.ext (by omega)
    have hsub : ((univ : Finset (Fin Npad)).filter (fun n : Fin Npad => j.1 ≤ n.1)).image
        (fun n : Fin Npad => n.1 - j.1) ⊆ range Qd := by
      intro m hm
      rcases mem_image.mp hm with ⟨n, _, rfl⟩
      exact mem_range.mpr (by omega)
    rw [← sum_image (f := fun m => ((WtildePoly N K d).coeff m) ^ 2) hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => sq_nonneg _
  have hW_parseval : ∑ m ∈ range Qd, ((WtildePoly N K d).coeff m) ^ 2 ≤
      (101 / 100 : ℝ) ^ 2 / (etaVal d * (196 / 100 : ℝ)) := by
    rw [dft_parseval (WtildePoly N K d) hQd_W]
    have hterm : ∀ l ∈ range Qd,
        ‖Polynomial.aeval (rootQ Qd ^ l) (WtildePoly N K d)‖ ^ 2 ≤
        (101 / 100 : ℝ) ^ 2 * ‖Polynomial.aeval (rootQ Qd ^ l) (geomPoly d K (1 - etaVal d))‖ ^ 2 := by
      intro l _
      unfold WtildePoly FwithoutPoly
      rw [map_mul, map_prod, norm_mul, mul_pow, mul_comm]
      have hz1 : ‖rootQ Qd ^ l‖ = 1 := by rw [norm_pow, norm_rootQ, one_pow]
      have hF := norm_Ftilde_prod_le hK_decay ((Icc 1 N).erase d) (erase_subset d (Icc 1 N)) hz1
      have hF2 : ‖∏ j ∈ (Icc 1 N).erase d, Polynomial.aeval (rootQ Qd ^ l) (Ftilde j K (etaVal j))‖ ^ 2 ≤
          (101 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF 2
      exact mul_le_mul_of_nonneg_right hF2 (sq_nonneg _)
    have hle1 : (1 / (Qd : ℝ)) * ∑ l ∈ range Qd, ‖Polynomial.aeval (rootQ Qd ^ l) (WtildePoly N K d)‖ ^ 2 ≤
        (101 / 100 : ℝ) ^ 2 * ∑ m ∈ range Qd, ((geomPoly d K (1 - etaVal d)).coeff m) ^ 2 := by
      rw [dft_parseval _ hQd_g]
      calc (1 / (Qd : ℝ)) * ∑ l ∈ range Qd, ‖Polynomial.aeval (rootQ Qd ^ l) (WtildePoly N K d)‖ ^ 2
          ≤ (1 / (Qd : ℝ)) * ∑ l ∈ range Qd,
              (101 / 100 : ℝ) ^ 2 * ‖Polynomial.aeval (rootQ Qd ^ l) (geomPoly d K (1 - etaVal d))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
        _ = (101 / 100 : ℝ) ^ 2 * ((1 / (Qd : ℝ)) *
              ∑ l ∈ range Qd, ‖Polynomial.aeval (rootQ Qd ^ l) (geomPoly d K (1 - etaVal d))‖ ^ 2) := by
            rw [← mul_sum]; ring
    rw [sum_sq_coeff_geomPoly hd1 hQd_K (1 - etaVal d)] at hle1
    set η := etaVal d
    set r := 1 - η
    have hη0 := etaVal_pos d
    have hη_le := etaVal_le d
    have hr0 : 0 < r := by dsimp only [r]; linarith [hη_le]
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hgs : ∑ k ∈ range (K + 1), (r ^ k) ^ 2 ≤ 1 / (η * (196 / 100 : ℝ)) := by
      have h1 : ∑ k ∈ range (K + 1), (r ^ k) ^ 2 = ∑ k ∈ range (K + 1), (r ^ 2) ^ k :=
        sum_congr rfl fun k _ => by ring
      rw [h1, geom_sum_eq (ne_of_lt hr2_lt), ← neg_div_neg_eq, neg_sub, neg_sub]
      have hden : 1 - r ^ 2 = η * (2 - η) := by dsimp only [r]; ring
      rw [hden]
      have hnum : 1 - (r ^ 2) ^ (K + 1) ≤ 1 := by linarith [pow_nonneg (sq_nonneg r) (K + 1)]
      have hden_ge : η * (196 / 100 : ℝ) ≤ η * (2 - η) :=
        mul_le_mul_of_nonneg_left (by linarith [hη_le]) (le_of_lt hη0)
      exact le_trans
        (div_le_div_of_nonneg_right hnum (mul_nonneg (le_of_lt hη0) (by linarith [hη_le])))
        (one_div_le_one_div_of_le (by positivity) hden_ge)
    calc (1 / (Qd : ℝ)) * ∑ l ∈ range Qd, ‖Polynomial.aeval (rootQ Qd ^ l) (WtildePoly N K d)‖ ^ 2
        ≤ (101 / 100 : ℝ) ^ 2 * (1 / (η * (196 / 100 : ℝ))) :=
          le_trans hle1 (mul_le_mul_of_nonneg_left hgs (sq_nonneg _))
      _ = (101 / 100 : ℝ) ^ 2 / (η * (196 / 100 : ℝ)) := by ring
  exact le_trans hcol_W hW_parseval

private lemma col_norm_A_le {N Npad K : ℕ}
    (hK_decay : ∀ d ∈ Icc 1 N, (1 - etaVal d) ^ K ≤ etaVal d / 4) (j : Fin Npad) :
    ∑ row ∈ rowsSet N Npad, (ArowVal N Npad K row j) ^ 2 ≤
      (101 / 100 : ℝ) ^ 2 / (8 * (196 / 100 : ℝ)) * (1 / 500 : ℝ) := by
  have hdisj : Set.PairwiseDisjoint (Icc 1 N : Set ℕ)
      (fun d => (rowsDSet Npad d).image fun rb => (d, rb.1, rb.2)) := by
    intro d1 _ d2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨rb1, _, rfl⟩
    rcases mem_image.mp hx2 with ⟨rb2, _, hEq⟩
    exact hne (congr_arg Prod.fst hEq).symm
  unfold rowsSet
  rw [sum_biUnion hdisj]
  have hper_d : ∀ d ∈ Icc 1 N,
      ∑ row ∈ (rowsDSet Npad d).image (fun rb => (d, rb.1, rb.2)), (ArowVal N Npad K row j) ^ 2 ≤
        (101 / 100 : ℝ) ^ 2 / (8 * (196 / 100 : ℝ)) * ((1 : ℝ) / (Mval d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hMd_pos : (0 : ℝ) < (Mval d : ℝ) := by exact_mod_cast Mval_pos d
    have hSd_pos : (0 : ℝ) < (Sval d : ℝ) := by dsimp only [Sval]; push_cast; linarith
    have hinj_img : ∀ a ∈ rowsDSet Npad d, ∀ b ∈ rowsDSet Npad d,
        (d, a.1, a.2) = (d, b.1, b.2) → a = b := by
      intro a _ b _ hab
      cases a; cases b
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.2.1 hab.2.2
    rw [sum_image hinj_img]
    have hcs : ∀ rb ∈ rowsDSet Npad d,
        (ArowVal N Npad K (d, rb.1, rb.2) j) ^ 2 ≤
          (1 / ((Mval d : ℝ) ^ 2 * (Sval d : ℝ))) *
            ∑ t ∈ range (Sval d),
              (if h : rb.1 + (rb.2 * Sval d + t) * d < Npad then
                toepMat Npad (WtildePoly N K d) ⟨rb.1 + (rb.2 * Sval d + t) * d, h⟩ j
              else 0) ^ 2 := by
      intro rb _
      unfold ArowVal
      dsimp only
      rw [mul_pow]
      have hsq := sq_sum_le_card_mul_sum_sq (s := range (Sval d))
        (f := fun t => if h : rb.1 + (rb.2 * Sval d + t) * d < Npad then
          toepMat Npad (WtildePoly N K d) ⟨rb.1 + (rb.2 * Sval d + t) * d, h⟩ j else 0)
      rw [card_range] at hsq
      have hcoef_eq : (1 / ((Mval d : ℝ) * (Sval d : ℝ))) ^ 2 * (Sval d : ℝ) =
          1 / ((Mval d : ℝ) ^ 2 * (Sval d : ℝ)) := by
        have hne : (Sval d : ℝ) ≠ 0 := ne_of_gt hSd_pos
        calc (1 / ((Mval d : ℝ) * (Sval d : ℝ))) ^ 2 * (Sval d : ℝ)
            = ((Sval d : ℝ) / (Sval d : ℝ)) * (1 / ((Mval d : ℝ) ^ 2 * (Sval d : ℝ))) := by ring
          _ = 1 / ((Mval d : ℝ) ^ 2 * (Sval d : ℝ)) := by rw [div_self hne, one_mul]
      calc (1 / ((Mval d : ℝ) * (Sval d : ℝ))) ^ 2 *
            (∑ t ∈ range (Sval d),
              if h : rb.1 + (rb.2 * Sval d + t) * d < Npad then
                toepMat Npad (WtildePoly N K d) ⟨rb.1 + (rb.2 * Sval d + t) * d, h⟩ j
              else 0) ^ 2
          ≤ (1 / ((Mval d : ℝ) * (Sval d : ℝ))) ^ 2 *
              ((Sval d : ℝ) * ∑ t ∈ range (Sval d),
                (if h : rb.1 + (rb.2 * Sval d + t) * d < Npad then
                  toepMat Npad (WtildePoly N K d) ⟨rb.1 + (rb.2 * Sval d + t) * d, h⟩ j
                else 0) ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (1 / ((Mval d : ℝ) ^ 2 * (Sval d : ℝ))) * _ := by rw [← mul_assoc, hcoef_eq]
    let fcol : ℕ → ℝ := fun n =>
      if h : n < Npad then (toepMat Npad (WtildePoly N K d) ⟨n, h⟩ j) ^ 2 else 0
    have hfcol_eq : ∀ (rb : ℕ × ℕ) (t : ℕ),
        (if h : rb.1 + (rb.2 * Sval d + t) * d < Npad then
          toepMat Npad (WtildePoly N K d) ⟨rb.1 + (rb.2 * Sval d + t) * d, h⟩ j else 0) ^ 2 =
        fcol (rb.1 + (rb.2 * Sval d + t) * d) := by
      intro rb t
      dsimp only [fcol]
      split_ifs <;> simp
    have hblocks_le : ∑ rb ∈ rowsDSet Npad d, ∑ t ∈ range (Sval d), fcol (rb.1 + (rb.2 * Sval d + t) * d) ≤
        ∑ n ∈ range Npad, fcol n := by
      rw [← sum_product']
      let idxMap : (ℕ × ℕ) × ℕ → ℕ := fun p => p.1.1 + (p.1.2 * Sval d + p.2) * d
      have hinj : ∀ p1 ∈ rowsDSet Npad d ×ˢ range (Sval d), ∀ p2 ∈ rowsDSet Npad d ×ˢ range (Sval d),
          idxMap p1 = idxMap p2 → p1 = p2 := by
        intro ⟨⟨r1, b1⟩, t1⟩ hp1 ⟨⟨r2, b2⟩, t2⟩ hp2 heq
        dsimp only [idxMap] at heq
        have hr1 : r1 < d := mem_range.mp (mem_product.mp (mem_filter.mp (mem_product.mp hp1).1).1).1
        have hr2 : r2 < d := mem_range.mp (mem_product.mp (mem_filter.mp (mem_product.mp hp2).1).1).1
        have ht1 : t1 < Sval d := mem_range.mp (mem_product.mp hp1).2
        have ht2 : t2 < Sval d := mem_range.mp (mem_product.mp hp2).2
        have hSd_nat : 0 < Sval d := by dsimp only [Sval]; have := Mval_pos d; omega
        have hmod_r : r1 = r2 := by
          have h1 : (r1 + (b1 * Sval d + t1) * d) % d = r1 := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1]
          have h2 : (r2 + (b2 * Sval d + t2) * d) % d = r2 := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]
          rw [← h1, heq, h2]
        subst hmod_r
        have hq_eq : b1 * Sval d + t1 = b2 * Sval d + t2 := by
          have h1 : (b1 * Sval d + t1) * d = (b2 * Sval d + t2) * d := by omega
          exact Nat.eq_of_mul_eq_mul_right hd1 h1
        have ht_eq : t1 = t2 := by
          have h1 : (b1 * Sval d + t1) % Sval d = t1 := by
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt ht1]
          have h2 : (b2 * Sval d + t2) % Sval d = t2 := by
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt ht2]
          rw [← h1, hq_eq, h2]
        subst ht_eq
        have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_right hSd_nat (by omega)
        subst hb_eq
        rfl
      have hsub : (rowsDSet Npad d ×ˢ range (Sval d)).image idxMap ⊆ range Npad := by
        intro n hn
        rcases mem_image.mp hn with ⟨⟨⟨r, b⟩, t⟩, hp, rfl⟩
        have hfilt := (mem_filter.mp (mem_product.mp hp).1).2
        dsimp only at hfilt
        have ht : t < Sval d := mem_range.mp (mem_product.mp hp).2
        dsimp only [idxMap]
        have hle : b * Sval d + t ≤ b * Sval d + Sval d - 1 := by omega
        have hmul := Nat.mul_le_mul_right d hle
        exact mem_range.mpr (by omega)
      rw [← sum_image (f := fcol) hinj]
      exact sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by dsimp only [fcol]; split_ifs <;> positivity
    have hrange_eq : ∑ n ∈ range Npad, fcol n =
        ∑ n : Fin Npad, (toepMat Npad (WtildePoly N K d) n j) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range fcol]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [fcol]
      simp only [n.2, ↓reduceDIte, Fin.eta]
    have halg : (1 / ((Mval d : ℝ) ^ 2 * (Sval d : ℝ))) *
          ((101 / 100 : ℝ) ^ 2 / (etaVal d * (196 / 100 : ℝ))) =
        (101 / 100 : ℝ) ^ 2 / (8 * (196 / 100 : ℝ)) * ((1 : ℝ) / (Mval d : ℝ)) := by
      dsimp only [Sval, etaVal]
      have hMne : (Mval d : ℝ) ≠ 0 := ne_of_gt hMd_pos
      have hM2ne : (Mval d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hMne
      push_cast
      have h1 : (4 / (Mval d : ℝ) ^ 2) * (196 / 100 : ℝ) = (4 * (196 / 100 : ℝ)) / (Mval d : ℝ) ^ 2 := by ring
      rw [h1, div_div_eq_mul_div]
      have h2 : (1 / ((Mval d : ℝ) ^ 2 * (2 * (Mval d : ℝ)))) *
            ((101 / 100 : ℝ) ^ 2 * (Mval d : ℝ) ^ 2 / (4 * (196 / 100 : ℝ))) =
          ((Mval d : ℝ) ^ 2 * (101 / 100 : ℝ) ^ 2) /
            ((Mval d : ℝ) ^ 2 * (2 * (Mval d : ℝ) * (4 * (196 / 100 : ℝ)))) := by ring
      rw [h2, mul_div_mul_left _ _ hM2ne]
      ring
    calc ∑ rb ∈ rowsDSet Npad d, (ArowVal N Npad K (d, rb.1, rb.2) j) ^ 2
        ≤ ∑ rb ∈ rowsDSet Npad d, (1 / ((Mval d : ℝ) ^ 2 * (Sval d : ℝ))) *
            ∑ t ∈ range (Sval d), fcol (rb.1 + (rb.2 * Sval d + t) * d) := by
          refine sum_le_sum fun rb hrb => ?_
          have h1 := hcs rb hrb
          simpa only [hfcol_eq] using h1
      _ = (1 / ((Mval d : ℝ) ^ 2 * (Sval d : ℝ))) *
            ∑ rb ∈ rowsDSet Npad d, ∑ t ∈ range (Sval d), fcol (rb.1 + (rb.2 * Sval d + t) * d) := by
          rw [← mul_sum]
      _ ≤ (1 / ((Mval d : ℝ) ^ 2 * (Sval d : ℝ))) *
            ((101 / 100 : ℝ) ^ 2 / (etaVal d * (196 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (le_trans hblocks_le (by rw [hrange_eq]; exact col_norm_Wtilde_le hd hK_decay j))
            (by positivity)
      _ = (101 / 100 : ℝ) ^ 2 / (8 * (196 / 100 : ℝ)) * ((1 : ℝ) / (Mval d : ℝ)) := halg
  calc ∑ d ∈ Icc 1 N, ∑ row ∈ (rowsDSet Npad d).image (fun rb => (d, rb.1, rb.2)), (ArowVal N Npad K row j) ^ 2
      ≤ ∑ d ∈ Icc 1 N, (101 / 100 : ℝ) ^ 2 / (8 * (196 / 100 : ℝ)) * ((1 : ℝ) / (Mval d : ℝ)) :=
        sum_le_sum hper_d
    _ = (101 / 100 : ℝ) ^ 2 / (8 * (196 / 100 : ℝ)) * ∑ d ∈ Icc 1 N, (1 : ℝ) / (Mval d : ℝ) := by
        rw [← mul_sum]
    _ ≤ (101 / 100 : ℝ) ^ 2 / (8 * (196 / 100 : ℝ)) * (1 / 500 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt (sum_inv_Mval_lt N)) (by norm_num)

private lemma exists_finite_coloring (N : ℕ) :
    ∃ g : ℕ → ℝ, (∀ i, g i = 1 ∨ g i = -1) ∧
      ∀ d : ℕ, 1 ≤ d → ∀ a m : ℕ, a + m * d ≤ N →
        |∑ i ∈ range m, g (a + i * d)| ≤ (Bval d : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    intro d hd a m ham
    have hm0 : m = 0 := by nlinarith
    subst hm0
    simp only [range_zero, sum_empty, abs_zero]
    exact Nat.cast_nonneg _
  have hN1 : 1 ≤ N := by omega
  set Npad : ℕ := N + N * (200000 + N ^ 7) with hNpad_def
  have hNpad_pos : 1 ≤ Npad := by omega
  have hexK : ∀ d : ℕ, ∃ k0 : ℕ, ∀ k ≥ k0, (1 - etaVal d) ^ k ≤ etaVal d / 4 := by
    intro d
    have hη0 := etaVal_pos d
    have hη1 : etaVal d ≤ 1 / 4 := le_trans (etaVal_le d) (by norm_num)
    have hlt := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - etaVal d) (by linarith) (by linarith)
    obtain ⟨k0, hk0⟩ := Metric.tendsto_atTop.mp hlt (etaVal d / 4) (by linarith)
    refine ⟨k0, fun k hk => ?_⟩
    have hdist := hk0 k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) k)] at hdist
    exact le_of_lt hdist
  let K : ℕ := max Npad ((Icc 1 N).sup fun d => Classical.choose (hexK d))
  have hK_ge_Npad : Npad ≤ K := le_max_left _ _
  have hK_decay : ∀ d ∈ Icc 1 N, (1 - etaVal d) ^ K ≤ etaVal d / 4 := by
    intro d hd
    exact Classical.choose_spec (hexK d) K
      (le_trans (Finset.le_sup (f := fun d => Classical.choose (hexK d)) hd) (le_max_right _ _))
  have hFprod_zero : (FprodPoly N K).coeff 0 = 1 := by
    unfold FprodPoly
    have hgen : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
        (∏ d ∈ s, Ftilde d K (etaVal d)).coeff 0 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        rw [prod_insert ha, Polynomial.mul_coeff_zero,
          Ftilde_coeff_zero (hs a (mem_insert_self a s)),
          ih (fun d hd => hs d (mem_insert_of_mem hd)), mul_one]
    exact hgen (Icc 1 N) (fun d hd => (mem_Icc.mp hd).1)
  let P : Fin Npad → Fin Npad → ℝ := Pmat N Npad K
  have hPlt : ∀ i j : Fin Npad, i.1 ≤ j.1 → P i j = 0 := by
    intro i j hij
    dsimp only [P, Pmat]
    simp [show ¬ (j.1 < i.1) by omega]
  let rows : Finset (ℕ × ℕ × ℕ) := rowsSet N Npad
  let M : ℕ := rows.card
  let rowEquiv : Fin M ≃ { x // x ∈ rows } := (rows.equivFin).symm
  let A : Fin M → Fin Npad → ℝ := fun k j => ArowVal N Npad K (rowEquiv k).1 j
  have hcol : ∀ j : Fin Npad,
      ∑ i : Fin Npad, (4 * P i j) ^ 2 + ∑ k : Fin M, (A k j) ^ 2 ≤ (1 / 52 : ℝ) ^ 2 := by
    intro j
    have hP : ∑ i : Fin Npad, (4 * P i j) ^ 2 ≤
        16 * ((101 / 100 : ℝ) * (10 / 7 : ℝ) * (1 / 500 : ℝ)) ^ 2 := col_norm_P_le hK_decay j
    have hA : ∑ k : Fin M, (A k j) ^ 2 ≤
        (101 / 100 : ℝ) ^ 2 / (8 * (196 / 100 : ℝ)) * (1 / 500 : ℝ) := by
      have hreidx : ∑ k : Fin M, (A k j) ^ 2 = ∑ row ∈ rows, (ArowVal N Npad K row j) ^ 2 := by
        dsimp only [A]
        rw [Fintype.sum_equiv rowEquiv _ (fun x : { x // x ∈ rows } => (ArowVal N Npad K x.1 j) ^ 2) (fun _ => rfl)]
        exact Finset.sum_coe_sort rows (fun row => (ArowVal N Npad K row j) ^ 2)
      rw [hreidx]
      exact col_norm_A_le hK_decay j
    have hnum : 16 * ((101 / 100 : ℝ) * (10 / 7 : ℝ) * (1 / 500 : ℝ)) ^ 2 +
        (101 / 100 : ℝ) ^ 2 / (8 * (196 / 100 : ℝ)) * (1 / 500 : ℝ) ≤ (1 / 52 : ℝ) ^ 2 := by
      norm_num
    linarith
  -- Invoke shifted_komlos!
  obtain ⟨ε, x, hε_sign, hx_eq, _, hAx_bnd⟩ := shifted_komlos P hPlt A hcol
  -- Exact identity: toepMat FprodPoly * x = ε
  have hFx_eq : ∀ i : Fin Npad, ∑ j : Fin Npad, toepMat Npad (FprodPoly N K) i j * x j = ε i := by
    intro i
    have hsplit : ∑ j : Fin Npad, toepMat Npad (FprodPoly N K) i j * x j =
        (FprodPoly N K).coeff 0 * x i +
        ∑ j ∈ (univ : Finset (Fin Npad)).erase i, toepMat Npad (FprodPoly N K) i j * x j := by
      rw [← add_sum_erase univ _ (mem_univ i)]
      congr 1
      unfold toepMat
      simp only [le_refl, ↓reduceIte, Nat.sub_self]
    have hrest : ∑ j ∈ (univ : Finset (Fin Npad)).erase i, toepMat Npad (FprodPoly N K) i j * x j =
        -(∑ j : Fin Npad, P i j * x j) := by
      rw [← sum_neg_distrib]
      have hP0 : P i i * x i = 0 := by rw [hPlt i i (le_refl _), zero_mul]
      rw [← add_sum_erase univ (fun j => -(P i j * x j)) (mem_univ i), hP0, neg_zero, zero_add]
      refine sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := (mem_erase.mp hj).1
      have hne_val : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
      dsimp only [P, Pmat]
      unfold toepMat
      by_cases hlt : j.1 < i.1
      · simp only [hlt, le_of_lt hlt, ↓reduceIte]; ring
      · have hnot : ¬ (j.1 ≤ i.1) := by omega
        simp only [hlt, hnot, ↓reduceIte, zero_mul, neg_zero]
    rw [hsplit, hFprod_zero, one_mul, hrest, hx_eq i]
    ring
  let Usum : ℕ → Fin Npad → ℝ := fun d n =>
    ∑ j : Fin Npad, toepMat Npad (geomPoly d K 1) n j * ε j
  have hU_eq_W : ∀ d ∈ Icc 1 N, ∀ n : Fin Npad,
      Usum d n = ∑ k : Fin Npad, toepMat Npad (WtildePoly N K d) n k * x k := by
    intro d hd n
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    dsimp only [Usum]
    have h1 : ∑ j : Fin Npad, toepMat Npad (geomPoly d K 1) n j * ε j =
        ∑ j : Fin Npad, toepMat Npad (geomPoly d K 1) n j *
          (∑ k : Fin Npad, toepMat Npad (FprodPoly N K) j k * x k) :=
      sum_congr rfl fun j _ => by rw [hFx_eq j]
    rw [h1, toepMat_mul]
    have hFfactor : FprodPoly N K = Ftilde d K (etaVal d) * FwithoutPoly N K d := by
      unfold FprodPoly FwithoutPoly
      exact (mul_prod_erase (Icc 1 N) (fun j => Ftilde j K (etaVal j)) hd).symm
    have hL : Npad ≤ (K + 1) * d := by
      have : K + 1 ≤ (K + 1) * d := Nat.le_mul_of_pos_right (K + 1) hd1
      omega
    have hcongr_gf : toepMat Npad (geomPoly d K 1 * Ftilde d K (etaVal d)) =
        toepMat Npad (geomPoly d K (1 - etaVal d)) :=
      toepMat_congr_lt (geom_mul_Ftilde_coeff_eq hd1 hL (etaVal d))
    have hmul_eq : ∀ k : Fin Npad,
        toepMat Npad (geomPoly d K 1 * FprodPoly N K) n k = toepMat Npad (WtildePoly N K d) n k := by
      intro k
      have hW_eq : ∑ l : Fin Npad, toepMat Npad (geomPoly d K 1 * FprodPoly N K) n l *
            (if l = k then (1 : ℝ) else 0) =
          ∑ l : Fin Npad, toepMat Npad (WtildePoly N K d) n l * (if l = k then (1 : ℝ) else 0) := by
        unfold WtildePoly
        rw [hFfactor, ← mul_assoc, ← toepMat_mul, hcongr_gf, toepMat_mul]
      simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] using hW_eq
    exact sum_congr rfl fun k _ => by rw [hmul_eq k]
  -- Define final coloring g : ℕ → ℝ
  let g : ℕ → ℝ := fun i => if h : i < Npad then ε ⟨i, h⟩ else 1
  have hg_sign : ∀ i, g i = 1 ∨ g i = -1 := by
    intro i
    dsimp only [g]
    split_ifs with h
    · exact hε_sign ⟨i, h⟩
    · left; rfl
  have hg_abs : ∀ i, |g i| ≤ 1 := by
    intro i
    rcases hg_sign i with h | h <;> simp [h]
  -- Explicit formula for Usum d n in terms of g
  have hU_explicit : ∀ d ∈ Icc 1 N, ∀ n : Fin Npad,
      Usum d n = ∑ k ∈ range (n.1 / d + 1), g (n.1 % d + k * d) := by
    intro d hd n
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    dsimp only [Usum]
    have hK_lt : ∀ m < Npad, (geomPoly d K 1).coeff m = if m % d = 0 then 1 else 0 := by
      intro m hm
      have : Npad ≤ (K + 1) * d := by
        have : K + 1 ≤ (K + 1) * d := Nat.le_mul_of_pos_right (K + 1) hd1
        omega
      exact geomPoly_one_coeff hd1 (by omega)
    have hfilt : ∑ j : Fin Npad, toepMat Npad (geomPoly d K 1) n j * ε j =
        ∑ j ∈ (univ : Finset (Fin Npad)).filter (fun j : Fin Npad => j.1 ≤ n.1 ∧ (n.1 - j.1) % d = 0),
          ε j := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      unfold toepMat
      by_cases hjn : j.1 ≤ n.1
      · simp only [hjn, ↓reduceIte, true_and, hK_lt (n.1 - j.1) (by omega)]
        split_ifs <;> ring
      · simp [hjn]
    rw [hfilt]
    have hmod_eq : ∀ j : Fin Npad, j.1 ≤ n.1 → (n.1 - j.1) % d = 0 →
        j.1 % d = n.1 % d := by
      intro j hjn h0
      have hdvd : d ∣ (n.1 - j.1) := Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨q, hq⟩
      have hne : n.1 = j.1 + d * q := by omega
      have := Nat.add_mul_mod_self_left j.1 d q
      rw [← hne] at this
      exact this.symm
    refine sum_nbij (fun j : Fin Npad => j.1 / d) ?_ ?_ ?_ ?_
    · intro j hj
      have hjn := (mem_filter.mp hj).2.1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hjn))
    · intro j1 hj1 j2 hj2 heq
      have h1 := (mem_filter.mp hj1).2
      have h2 := (mem_filter.mp hj2).2
      have hm1 := hmod_eq j1 h1.1 h1.2
      have hm2 := hmod_eq j2 h2.1 h2.2
      have hd1_eq := Nat.div_add_mod j1.1 d
      have hd2_eq := Nat.div_add_mod j2.1 d
      dsimp only at heq
      have : j1.1 = j2.1 := by rw [← hd1_eq, ← hd2_eq, heq, hm1, hm2]
      exact Fin.ext this
    · intro k hk
      have hk_le : k ≤ n.1 / d := Nat.lt_succ_iff.mp (mem_range.mp hk)
      set j0 := n.1 % d + k * d
      have hj0_le : j0 ≤ n.1 := by
        have h1 : k * d ≤ (n.1 / d) * d := Nat.mul_le_mul_right d hk_le
        have h2 := Nat.div_add_mod n.1 d
        dsimp only [j0]
        linarith
      have hj0_lt : j0 < Npad := lt_of_le_of_lt hj0_le n.2
      refine ⟨⟨j0, hj0_lt⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_filter]
        refine ⟨mem_univ _, hj0_le, ?_⟩
        dsimp only
        have hsub : n.1 - j0 = (n.1 / d - k) * d := by
          have h2 : (n.1 / d) * d + n.1 % d = n.1 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod n.1 d
          have h3 : (n.1 / d - k) * d + k * d = (n.1 / d) * d := by
            rw [← add_mul, Nat.sub_add_cancel hk_le]
          dsimp only [j0]
          omega
        rw [hsub]
        exact Nat.mul_mod_left (n.1 / d - k) d
      · have hr_lt : n.1 % d < d := Nat.mod_lt n.1 hd1
        have hdiv : (n.1 % d + k * d) / d = k := by
          rw [Nat.add_mul_div_right _ _ hd1, Nat.div_eq_of_lt hr_lt, zero_add]
        exact hdiv
    · intro j hj
      have h1 := (mem_filter.mp hj).2
      have hm := hmod_eq j h1.1 h1.2
      have hj_eq : n.1 % d + (j.1 / d) * d = j.1 := by
        have hdiv := Nat.div_add_mod j.1 d
        rw [hm] at hdiv
        linarith
      dsimp only [g]
      have hlt : n.1 % d + (j.1 / d) * d < Npad := by rw [hj_eq]; exact j.2
      simp only [hlt, ↓reduceDIte]
      congr 1
      exact Fin.ext hj_eq.symm
  refine ⟨g, hg_sign, ?_⟩
  intro d hd a m ham
  by_cases hm0 : m = 0
  · subst hm0; simp [Nat.cast_nonneg]
  by_cases hdN : N < d
  · have hm_pos : 1 ≤ m := by omega
    have hmd : d ≤ m * d := by
      calc d = 1 * d := (one_mul d).symm
        _ ≤ m * d := Nat.mul_le_mul_right d hm_pos
    omega
  have hd_mem : d ∈ Icc 1 N := mem_Icc.mpr ⟨hd, by omega⟩
  -- Helper: difference of two initial sums of g along mod d
  have hinit_diff : ∀ r m1 m2 : ℕ,
      |(∑ k ∈ range m1, g (r + k * d)) - (∑ k ∈ range m2, g (r + k * d))| ≤
        |(m1 : ℝ) - (m2 : ℝ)| := by
    have hle_case : ∀ r p q : ℕ, p ≤ q →
        |(∑ k ∈ range q, g (r + k * d)) - (∑ k ∈ range p, g (r + k * d))| ≤ (q : ℝ) - (p : ℝ) := by
      intro r p q hpq
      have hq : q = p + (q - p) := by omega
      have hsub_sum : ∀ A B : ℝ, (A + B) - A = B := fun A B => by ring
      conv_lhs => rw [hq, sum_range_add, hsub_sum]
      calc |∑ k ∈ range (q - p), g (r + (p + k) * d)|
          ≤ ∑ k ∈ range (q - p), |g (r + (p + k) * d)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range (q - p), (1 : ℝ) := sum_le_sum fun _ _ => hg_abs _
        _ = ((q - p : ℕ) : ℝ) := by simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
        _ = (q : ℝ) - (p : ℝ) := Nat.cast_sub hpq
    intro r m1 m2
    rcases le_total m2 m1 with h | h
    · have h1 := hle_case r m2 m1 h
      have hR : (m2 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast h
      rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (m1 : ℝ) - (m2 : ℝ))]
    · have h1 := hle_case r m1 m2 h
      have hR : (m1 : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm (∑ k ∈ range m1, g (r + k * d)),
        abs_of_nonpos (by linarith : (m1 : ℝ) - (m2 : ℝ) ≤ 0)]
      linarith
  -- For any n < N, |Usum d ⟨n, _⟩| <= 2 * Mval d
  have hU_bnd : ∀ n : ℕ, (hn : n < N) → |Usum d ⟨n, by omega⟩| ≤ 2 * (Mval d : ℝ) := by
    intro n hn
    set r := n % d
    set q := n / d
    set b := q / Sval d
    set t0 := q % Sval d
    have hSd_pos : 0 < Sval d := by unfold Sval; have := Mval_pos d; omega
    have hSd_posR : (0 : ℝ) < (Sval d : ℝ) := by exact_mod_cast hSd_pos
    have hMd_posR : (0 : ℝ) < (Mval d : ℝ) := by exact_mod_cast Mval_pos d
    have hr_lt : r < d := Nat.mod_lt n hd
    have ht0_lt : t0 < Sval d := Nat.mod_lt q hSd_pos
    have hq_eq : b * Sval d + t0 = q := by
      dsimp only [b, t0]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod q (Sval d)
    have hn_eq : r + (b * Sval d + t0) * d = n := by
      rw [hq_eq]
      dsimp only [r, q]
      rw [Nat.mul_comm, Nat.add_comm]
      exact Nat.div_add_mod n d
    have hSval_le : Sval d ≤ 200000 + N ^ 7 := by
      unfold Sval Mval
      split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · have hpow : d ^ 7 ≤ N ^ 7 := Nat.pow_le_pow_left (by omega) 7
        omega
    have hblock_in : r + (b * Sval d + Sval d - 1) * d < Npad := by
      have h1 : r + (b * Sval d) * d ≤ n := by
        have : (b * Sval d) * d ≤ (b * Sval d + t0) * d := Nat.mul_le_mul_right d (by omega)
        omega
      have h2 : (Sval d - 1) * d ≤ N * (200000 + N ^ 7) := by
        calc (Sval d - 1) * d ≤ Sval d * d := Nat.mul_le_mul_right d (by omega)
          _ ≤ (200000 + N ^ 7) * N := Nat.mul_le_mul hSval_le (by omega)
          _ = N * (200000 + N ^ 7) := Nat.mul_comm _ _
      have h3 : r + (b * Sval d + Sval d - 1) * d = (r + (b * Sval d) * d) + (Sval d - 1) * d := by
        have hsub : b * Sval d + Sval d - 1 = b * Sval d + (Sval d - 1) := by omega
        rw [hsub]; ring
      omega
    have hb_lt : b < Npad := by
      have : b ≤ q := Nat.div_le_self q (Sval d)
      have : q ≤ n := Nat.div_le_self n d
      omega
    have hrow_mem : (d, r, b) ∈ rows := by
      dsimp only [rows]
      unfold rowsSet
      refine mem_biUnion.mpr ⟨d, hd_mem, mem_image.mpr ⟨(r, b), ?_, rfl⟩⟩
      unfold rowsDSet
      rw [mem_filter, mem_product, mem_range, mem_range]
      exact ⟨⟨hr_lt, hb_lt⟩, hblock_in⟩
    let k0 : Fin M := rowEquiv.symm ⟨(d, r, b), hrow_mem⟩
    have hAx0 : |∑ j : Fin Npad, A k0 j * x j| ≤ 1 := hAx_bnd k0
    have hAk0 : ∀ j : Fin Npad, A k0 j = ArowVal N Npad K (d, r, b) j := by
      intro j
      dsimp only [A, k0]
      rw [Equiv.apply_symm_apply]
    have hblock_idx : ∀ t ∈ range (Sval d), r + (b * Sval d + t) * d < Npad := by
      intro t ht
      have ht' : t < Sval d := mem_range.mp ht
      have hle : b * Sval d + t ≤ b * Sval d + Sval d - 1 := by omega
      have := Nat.mul_le_mul_right d hle
      omega
    let uVal : ℕ → ℝ := fun idx => if h : idx < Npad then Usum d ⟨idx, h⟩ else 0
    have huVal_block : ∀ t ∈ range (Sval d),
        uVal (r + (b * Sval d + t) * d) = ∑ k ∈ range (b * Sval d + t + 1), g (r + k * d) := by
      intro t ht
      have hlt := hblock_idx t ht
      dsimp only [uVal]
      simp only [hlt, ↓reduceDIte]
      rw [hU_explicit d hd_mem ⟨r + (b * Sval d + t) * d, hlt⟩]
      have hmod : (r + (b * Sval d + t) * d) % d = r := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      have hdiv : (r + (b * Sval d + t) * d) / d = b * Sval d + t := by
        rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr_lt, zero_add]
      rw [hmod, hdiv]
    have hmean_eq : ∑ j : Fin Npad, A k0 j * x j =
        (1 / ((Mval d : ℝ) * (Sval d : ℝ))) *
          ∑ t ∈ range (Sval d), uVal (r + (b * Sval d + t) * d) := by
      have h1 : ∑ j : Fin Npad, A k0 j * x j =
          ∑ j : Fin Npad, (1 / ((Mval d : ℝ) * (Sval d : ℝ))) *
            (∑ t ∈ range (Sval d),
              (if h : r + (b * Sval d + t) * d < Npad then
                toepMat Npad (WtildePoly N K d) ⟨r + (b * Sval d + t) * d, h⟩ j * x j
              else 0)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [hAk0 j]
        unfold ArowVal
        dsimp only
        rw [mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
      rw [h1, ← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      have hlt := hblock_idx t ht
      dsimp only [uVal]
      simp only [hlt, ↓reduceDIte]
      rw [hU_eq_W d hd_mem ⟨r + (b * Sval d + t) * d, hlt⟩]
    have hmean_bnd : |(1 / (Sval d : ℝ)) * ∑ t ∈ range (Sval d), uVal (r + (b * Sval d + t) * d)| ≤
        (Mval d : ℝ) := by
      rw [hmean_eq] at hAx0
      have hrew : (1 / ((Mval d : ℝ) * (Sval d : ℝ))) *
            ∑ t ∈ range (Sval d), uVal (r + (b * Sval d + t) * d) =
          (1 / (Mval d : ℝ)) * ((1 / (Sval d : ℝ)) *
            ∑ t ∈ range (Sval d), uVal (r + (b * Sval d + t) * d)) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Mval d : ℝ))] at hAx0
      have hmul := mul_le_mul_of_nonneg_left hAx0 (le_of_lt hMd_posR)
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hMd_posR), one_mul, mul_one] at hmul
      exact hmul
    have hu_n : Usum d ⟨n, by omega⟩ = uVal (r + (b * Sval d + t0) * d) := by
      dsimp only [uVal]
      have hlt : r + (b * Sval d + t0) * d < Npad := by rw [hn_eq]; omega
      simp only [hlt, ↓reduceDIte]
      congr 1
      exact Fin.ext hn_eq.symm
    have hdecomp : uVal (r + (b * Sval d + t0) * d) =
        ((1 / (Sval d : ℝ)) * ∑ t ∈ range (Sval d), uVal (r + (b * Sval d + t) * d)) +
        ((1 / (Sval d : ℝ)) * ∑ t ∈ range (Sval d),
          (uVal (r + (b * Sval d + t0) * d) - uVal (r + (b * Sval d + t) * d))) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have hne : (Sval d : ℝ) ≠ 0 := ne_of_gt hSd_posR
      calc uVal (r + (b * Sval d + t0) * d)
          = (1 / (Sval d : ℝ)) * ((Sval d : ℝ) * uVal (r + (b * Sval d + t0) * d)) := by
              rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
        _ = ((1 / (Sval d : ℝ)) * ∑ t ∈ range (Sval d), uVal (r + (b * Sval d + t) * d)) +
            ((1 / (Sval d : ℝ)) * ((Sval d : ℝ) * uVal (r + (b * Sval d + t0) * d) -
              ∑ t ∈ range (Sval d), uVal (r + (b * Sval d + t) * d))) := by ring
    have hdev_bnd : |(1 / (Sval d : ℝ)) * ∑ t ∈ range (Sval d),
        (uVal (r + (b * Sval d + t0) * d) - uVal (r + (b * Sval d + t) * d))| ≤ (Mval d : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Sval d : ℝ))]
      have hsum_le : |∑ t ∈ range (Sval d),
          (uVal (r + (b * Sval d + t0) * d) - uVal (r + (b * Sval d + t) * d))| ≤
          ∑ t ∈ range (Sval d), |(t0 : ℝ) - (t : ℝ)| := by
        calc |∑ t ∈ range (Sval d),
                (uVal (r + (b * Sval d + t0) * d) - uVal (r + (b * Sval d + t) * d))|
            ≤ ∑ t ∈ range (Sval d),
                |uVal (r + (b * Sval d + t0) * d) - uVal (r + (b * Sval d + t) * d)| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ range (Sval d), |(t0 : ℝ) - (t : ℝ)| := by
              refine sum_le_sum fun t ht => ?_
              rw [huVal_block t0 (mem_range.mpr ht0_lt), huVal_block t ht]
              have h1 := hinit_diff r (b * Sval d + t0 + 1) (b * Sval d + t + 1)
              have heq : ((b * Sval d + t0 + 1 : ℕ) : ℝ) - ((b * Sval d + t + 1 : ℕ) : ℝ) =
                  (t0 : ℝ) - (t : ℝ) := by push_cast; ring
              rwa [heq] at h1
      have havg := sum_abs_sub_range_le ht0_lt
      have hhalf : (1 / (Sval d : ℝ)) * ∑ t ∈ range (Sval d), |(t0 : ℝ) - (t : ℝ)| ≤ (Mval d : ℝ) := by
        have hSd_eq : (Sval d : ℝ) = 2 * (Mval d : ℝ) := by unfold Sval; push_cast; ring
        have hne : (Sval d : ℝ) ≠ 0 := ne_of_gt hSd_posR
        calc (1 / (Sval d : ℝ)) * ∑ t ∈ range (Sval d), |(t0 : ℝ) - (t : ℝ)|
            ≤ (1 / (Sval d : ℝ)) * ((Sval d : ℝ) * (Sval d : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ((Sval d : ℝ) / (Sval d : ℝ)) * ((Sval d : ℝ) / 2) := by ring
          _ = (Mval d : ℝ) := by rw [div_self hne, one_mul, hSd_eq]; ring
      exact le_trans (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hhalf
    rw [hu_n, hdecomp]
    linarith [abs_add_le
      ((1 / (Sval d : ℝ)) * ∑ t ∈ range (Sval d), uVal (r + (b * Sval d + t) * d))
      ((1 / (Sval d : ℝ)) * ∑ t ∈ range (Sval d),
        (uVal (r + (b * Sval d + t0) * d) - uVal (r + (b * Sval d + t) * d)))]
  -- Conclude via difference of two initial sums
  have hm1 : 1 ≤ m := by omega
  set n1 := a + (m - 1) * d
  have hn1_lt : n1 < N := by
    have h1 : (m - 1) * d + d = m * d := by
      have : m - 1 + 1 = m := Nat.sub_add_cancel hm1
      calc (m - 1) * d + d = (m - 1 + 1) * d := by ring
        _ = m * d := by rw [this]
    dsimp only [n1]
    omega
  have hBval_eq : (Bval d : ℝ) = 4 * (Mval d : ℝ) := by unfold Bval; push_cast; ring
  by_cases ha_lt : a < d
  · have hsum_eq : ∑ i ∈ range m, g (a + i * d) = Usum d ⟨n1, by omega⟩ := by
      rw [hU_explicit d hd_mem ⟨n1, by omega⟩]
      have hmod : n1 % d = a := by
        dsimp only [n1]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]
      have hdiv : n1 / d = m - 1 := by
        dsimp only [n1]
        rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt ha_lt, zero_add]
      rw [hmod, hdiv, Nat.sub_add_cancel hm1]
    rw [hsum_eq, hBval_eq]
    have hMnn : (0 : ℝ) ≤ (Mval d : ℝ) := Nat.cast_nonneg _
    linarith [hU_bnd n1 hn1_lt]
  · have hda : d ≤ a := by omega
    set n0 := a - d
    have hn0_lt : n0 < N := by omega
    set r := a % d
    set q0 := n0 / d
    have hr_lt : r < d := Nat.mod_lt a hd
    have ha_decomp : r + (q0 + 1) * d = a := by
      have h1 : n0 % d = r := by
        have : a = n0 + 1 * d := by dsimp only [n0]; omega
        dsimp only [r]
        rw [this, Nat.add_mul_mod_self_right]
      have h2 := Nat.div_add_mod n0 d
      rw [h1] at h2
      have h3 : (q0 + 1) * d = d * q0 + d := by ring
      have h4 : a - d + d = a := Nat.sub_add_cancel hda
      dsimp only [q0, n0] at h2 h3 ⊢
      omega
    have hsum_eq : ∑ i ∈ range m, g (a + i * d) =
        Usum d ⟨n1, by omega⟩ - Usum d ⟨n0, by omega⟩ := by
      rw [hU_explicit d hd_mem ⟨n1, by omega⟩, hU_explicit d hd_mem ⟨n0, by omega⟩]
      have hmod0 : n0 % d = r := by
        have : a = n0 + 1 * d := by dsimp only [n0]; omega
        dsimp only [r]
        rw [this, Nat.add_mul_mod_self_right]
      have hn1_eq : n1 = r + (q0 + m) * d := by
        dsimp only [n1]
        have h1 : (q0 + 1) * d + (m - 1) * d = (q0 + m) * d := by
          have : q0 + 1 + (m - 1) = q0 + m := by omega
          rw [← add_mul, this]
        linarith
      have hmod1 : n1 % d = r := by
        rw [hn1_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      have hdiv1 : n1 / d = q0 + m := by
        rw [hn1_eq, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr_lt, zero_add]
      have hsub_sum : ∀ A B : ℝ, (A + B) - A = B := fun A B => by ring
      rw [hmod0, hmod1, hdiv1, show q0 + m + 1 = (q0 + 1) + m by omega, sum_range_add, hsub_sum]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      have : r + (q0 + 1 + i) * d = (r + (q0 + 1) * d) + i * d := by ring
      rw [this, ha_decomp]
    rw [hsum_eq, hBval_eq]
    have h1 := hU_bnd n1 hn1_lt
    have h0 := hU_bnd n0 hn0_lt
    linarith [abs_sub (Usum d ⟨n1, by omega⟩) (Usum d ⟨n0, by omega⟩)]

theorem main_proof :
    (letI := Classical.propDecidable;
    ∃ c : ℝ, 0 < c ∧ c < 8 ∧ ∃ f : ℕ → ℝ, (∀ n : ℕ, f n = 1 ∨ f n = -1) ∧
      ∀ d : ℕ, 2 ≤ d → ∀ a m : ℕ, 1 ≤ a →
        |∑ i ∈ Finset.range m, f (a + i * d)| ≤ (d : ℝ) ^ c) := by
  obtain ⟨g, hg_sign, hg_bnd⟩ := compactness_step exists_finite_coloring
  obtain ⟨f, hf_sign, hf_bnd⟩ := modulation_step hg_sign hg_bnd
  exact ⟨7, by norm_num, by norm_num, f, hf_sign, hf_bnd⟩

end Conjectures.Erdos.P177Aux

end

theorem Conjectures.Erdos.P177 : ((
letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧ c < 8 ∧ ∃ f : ℕ → ℝ, (∀ n : ℕ, f n = 1 ∨ f n = -1) ∧
  ∀ d : ℕ, 2 ≤ d → ∀ a m : ℕ, 1 ≤ a →
    |∑ i ∈ Finset.range m, f (a + i * d)| ≤ (d : ℝ) ^ c
)) := by
  exact Conjectures.Erdos.P177Aux.main_proof
