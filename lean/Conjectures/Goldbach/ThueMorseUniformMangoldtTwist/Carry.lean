import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Diff

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

lemma carry_truncation_mul_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {lam M₁ M N₁ N r : ℕ} {Δ : ℝ}
    (hrN : ((r * (N₁ + N) : ℕ) : ℝ) ≤ ((q ^ lam : ℕ) : ℝ) * Δ) :
    let Q := q ^ lam
    let I_M := Finset.Ico M₁ (M₁ + M)
    let I_N := Finset.Ico N₁ (N₁ + N)
    ∑ m ∈ I_M, ‖∑ n ∈ I_N, fDigit q α ((m + r) * n) * star (fDigit q α (m * n))‖ ^ 2 ≤
      2 * ∑ m ∈ I_M, ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ^ 2 +
      8 * (N : ℝ) * (((I_M ×ˢ I_N).filter
        (fun p => (Q : ℝ) * (1 - Δ) ≤ ((p.1 * p.2 % Q : ℕ) : ℝ))).card : ℝ) := by
  intro Q I_M I_N
  have hQpos : 0 < Q := pow_pos (by omega) lam

  have hno_carry : ∀ m n : ℕ, n ∈ I_N →
      ((m * n % Q : ℕ) : ℝ) < (Q : ℝ) * (1 - Δ) →
      fDigit q α ((m + r) * n) * star (fDigit q α (m * n)) =
      fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n)) := by
    intro m n hn hgood
    have hn_lt : n < N₁ + N := (Finset.mem_Ico.mp hn).2
    have hrn_le : ((r * n : ℕ) : ℝ) ≤ (Q : ℝ) * Δ := by
      have h1 : r * n ≤ r * (N₁ + N) := Nat.mul_le_mul_left r (le_of_lt hn_lt)
      exact le_trans (by exact_mod_cast h1) hrN
    have hsum_lt : m * n % Q + r * n < Q := by
      have hR : ((m * n % Q + r * n : ℕ) : ℝ) < (Q : ℝ) := by
        rw [Nat.cast_add]; linarith
      exact_mod_cast hR
    set a := m * n / Q
    set b := m * n % Q
    have hb_lt : b < Q := Nat.mod_lt (m * n) hQpos
    have hmn_eq : m * n = a * Q + b := by
      have h := Nat.div_add_mod (m * n) Q
      rw [mul_comm] at h; exact h.symm
    have hmrn_eq : (m + r) * n = a * Q + (b + r * n) := by
      calc (m + r) * n = m * n + r * n := by ring
        _ = a * Q + b + r * n := by rw [hmn_eq]
        _ = a * Q + (b + r * n) := by ring
    have hf1 : fDigit q α (m * n) = fDigit q (α * q ^ lam) a * fDigit q α b := by
      rw [hmn_eq]; exact fDigit_mul_pow_add hq α lam a b hb_lt
    have hf2 : fDigit q α ((m + r) * n) = fDigit q (α * q ^ lam) a * fDigit q α (b + r * n) := by
      rw [hmrn_eq]; exact fDigit_mul_pow_add hq α lam a (b + r * n) hsum_lt
    have ht1 : fTrunc q α lam (m * n) = fDigit q α b := rfl
    have ht2 : fTrunc q α lam ((m + r) * n) = fDigit q α (b + r * n) := by
      unfold fTrunc
      have hmod : (m + r) * n % Q = b + r * n := by
        rw [hmrn_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsum_lt]
      rw [hmod]
    rw [hf1, hf2, ht1, ht2, star_mul]
    have hunit : fDigit q (α * q ^ lam) a * star (fDigit q (α * q ^ lam) a) = 1 := by
      unfold fDigit
      rw [star_eAdd, ← eAdd_add, add_neg_cancel, eAdd_zero]
    calc fDigit q (α * q ^ lam) a * fDigit q α (b + r * n) * (star (fDigit q α b) * star (fDigit q (α * q ^ lam) a))
        = (fDigit q (α * q ^ lam) a * star (fDigit q (α * q ^ lam) a)) * (fDigit q α (b + r * n) * star (fDigit q α b)) := by ring
      _ = fDigit q α (b + r * n) * star (fDigit q α b) := by rw [hunit, one_mul]

  have hper_m : ∀ m ∈ I_M,
      ‖∑ n ∈ I_N, fDigit q α ((m + r) * n) * star (fDigit q α (m * n))‖ ^ 2 ≤
      2 * ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ^ 2 +
      8 * (N : ℝ) * (((I_N.filter (fun n => (Q : ℝ) * (1 - Δ) ≤ ((m * n % Q : ℕ) : ℝ))).card : ℝ)) := by
    intro m _
    set A := ∑ n ∈ I_N, fDigit q α ((m + r) * n) * star (fDigit q α (m * n))
    set B := ∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))
    have htri : ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by
      simpa only [add_sub_cancel] using norm_add_le B (A - B)
    have hsq : ‖A‖ ^ 2 ≤ 2 * ‖B‖ ^ 2 + 2 * ‖A - B‖ ^ 2 := by
      have h1 : ‖A‖ ^ 2 ≤ (‖B‖ + ‖A - B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖B‖ - ‖A - B‖)]
    set bad_m := I_N.filter (fun n => (Q : ℝ) * (1 - Δ) ≤ ((m * n % Q : ℕ) : ℝ))
    have hdiff : ‖A - B‖ ≤ 2 * (bad_m.card : ℝ) := by
      have hsub : A - B = ∑ n ∈ bad_m,
          (fDigit q α ((m + r) * n) * star (fDigit q α (m * n)) -
           fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))) := by
        simp only [A, B, ← Finset.sum_sub_distrib]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        split_ifs with hbad
        · rfl
        · push_neg at hbad
          rw [hno_carry m n hn hbad, sub_self]
      rw [hsub]
      calc ‖∑ n ∈ bad_m, _‖
          ≤ ∑ n ∈ bad_m, ‖fDigit q α ((m + r) * n) * star (fDigit q α (m * n)) -
              fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ bad_m, (2 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              calc _ ≤ ‖fDigit q α ((m + r) * n) * star (fDigit q α (m * n))‖ +
                      ‖fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ := norm_sub_le _ _
                _ = 2 := by
                      rw [norm_mul, norm_star, norm_mul, norm_star,
                        norm_fDigit, norm_fDigit, norm_fTrunc, norm_fTrunc]; norm_num
        _ = 2 * (bad_m.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_le : (bad_m.card : ℝ) ≤ (N : ℝ) := by
      have h1 : bad_m.card ≤ I_N.card := Finset.card_filter_le _ _
      rw [Nat.card_Ico, show N₁ + N - N₁ = N by omega] at h1
      exact_mod_cast h1
    have hdiff_sq : 2 * ‖A - B‖ ^ 2 ≤ 8 * (N : ℝ) * (bad_m.card : ℝ) := by
      have h1 : ‖A - B‖ ^ 2 ≤ (2 * (bad_m.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      nlinarith [show (0 : ℝ) ≤ (bad_m.card : ℝ) by positivity]
    linarith
  have hsum := Finset.sum_le_sum hper_m
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hcard_eq :
      ∑ m ∈ I_M, ((I_N.filter (fun n => (Q : ℝ) * (1 - Δ) ≤ ((m * n % Q : ℕ) : ℝ))).card : ℝ) =
      (((I_M ×ˢ I_N).filter (fun p => (Q : ℝ) * (1 - Δ) ≤ ((p.1 * p.2 % Q : ℕ) : ℝ))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
  rwa [hcard_eq] at hsum

lemma sum_Ico_periodic_le {Q M₁ M : ℕ} (hQ : 0 < Q) (g : ℕ → ℝ) (hg_nn : ∀ m, 0 ≤ g m)
    (hg_per : ∀ m, g (m + Q) = g m) :
    ∑ m ∈ Finset.Ico M₁ (M₁ + M), g m ≤
      ((M / Q + 1 : ℕ) : ℝ) * ∑ m₀ ∈ range Q, g m₀ := by
  have hg_mod : ∀ m, g m = g (m % Q) := by
    intro m
    have hmul : ∀ k n : ℕ, g (n + k * Q) = g n := by
      intro k n
      induction k with
      | zero => simp
      | succ k ih =>
        have : n + (k + 1) * Q = (n + k * Q) + Q := by ring
        rw [this, hg_per, ih]
    have hdm := Nat.div_add_mod m Q
    calc g m = g (m % Q + (m / Q) * Q) := by congr 1; linarith
      _ = g (m % Q) := hmul (m / Q) (m % Q)
  have hblock : ∀ a : ℕ, ∑ m ∈ Finset.Ico a (a + Q), g m = ∑ m₀ ∈ range Q, g m₀ := by
    intro a
    refine Finset.sum_bij (fun m _ => m % Q) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt m hQ)
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_Ico] at hm₁ hm₂
      have h1 := Nat.div_add_mod m₁ Q
      have h2 := Nat.div_add_mod m₂ Q
      have hlt1 : m₁ < m₂ + Q := by omega
      have hlt2 : m₂ < m₁ + Q := by omega
      have hqeq : m₁ / Q = m₂ / Q := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : Q * (m₁ / Q + 1) ≤ Q * (m₂ / Q) := Nat.mul_le_mul_left Q hlt
          linarith
        · have : Q * (m₂ / Q + 1) ≤ Q * (m₁ / Q) := Nat.mul_le_mul_left Q hgt
          linarith
      rw [← h1, ← h2, hqeq, heq]
    · intro r hr
      have hrlt : r < Q := Finset.mem_range.mp hr
      set m := if a % Q ≤ r then a + (r - a % Q) else a + Q + r - a % Q
      have hm_mem : m ∈ Finset.Ico a (a + Q) := by
        simp only [Finset.mem_Ico, m]
        have ha_lt : a % Q < Q := Nat.mod_lt a hQ
        split_ifs <;> omega
      refine ⟨m, hm_mem, ?_⟩
      simp only [m]
      have hdm := Nat.div_add_mod a Q
      rw [mul_comm] at hdm
      have ha_lt : a % Q < Q := Nat.mod_lt a hQ
      split_ifs with hle
      · have hmeq : a + (r - a % Q) = (a / Q) * Q + r := by omega
        rw [hmeq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
      · have hmeq : a + Q + r - a % Q = (a / Q + 1) * Q + r := by
          have : (a / Q + 1) * Q = (a / Q) * Q + Q := by ring
          omega
        rw [hmeq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
    · intro m _; exact hg_mod m
  set K := M / Q + 1
  have hM_le : M ≤ K * Q := by
    have h1 := Nat.div_add_mod M Q
    have h2 : M % Q < Q := Nat.mod_lt M hQ
    have h3 : K * Q = Q * (M / Q) + Q := by simp only [K]; ring
    omega
  have hsub : Finset.Ico M₁ (M₁ + M) ⊆ Finset.Ico M₁ (M₁ + K * Q) := by
    intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
  have hle1 : ∑ m ∈ Finset.Ico M₁ (M₁ + M), g m ≤ ∑ m ∈ Finset.Ico M₁ (M₁ + K * Q), g m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hg_nn m
  have hK_eq : ∀ k : ℕ, ∑ m ∈ Finset.Ico M₁ (M₁ + k * Q), g m = (k : ℝ) * ∑ m₀ ∈ range Q, g m₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsp : Finset.Ico M₁ (M₁ + (k + 1) * Q) =
          Finset.Ico M₁ (M₁ + k * Q) ∪ Finset.Ico (M₁ + k * Q) (M₁ + k * Q + Q) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Ico]
        have : (k + 1) * Q = k * Q + Q := by ring
        omega
      have hdisj : Disjoint (Finset.Ico M₁ (M₁ + k * Q)) (Finset.Ico (M₁ + k * Q) (M₁ + k * Q + Q)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hdisj, ih, hblock (M₁ + k * Q), Nat.cast_add, Nat.cast_one]
      ring
  rw [hK_eq K] at hle1
  exact hle1

def CosetBound (q : ℕ) (α : ℝ) (lam : ℕ) (η : ℝ) : Prop :=
  ∀ d : ℕ, d ∣ q ^ lam → ∀ c : ℕ, c < d →
    let Q := q ^ lam
    let C := (range Q).filter (fun x => x % d = c)
    (d:ℝ) * (∑ h ∈ C, ‖fHat q α lam (h:ℤ)‖)^2 ≤
      (4 * (Q:ℝ) * ((Q:ℝ)/d)^(-η)) * ∑ h ∈ C, ‖fHat q α lam (h:ℤ)‖^2

lemma coset_double_sum_mul_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {lam N r d : ℕ}
    (hN : 1 ≤ N) (hNQ : N ≤ q ^ lam) (hr : 1 ≤ r) (hd : 1 ≤ d) (hdQ : d ∣ q ^ lam)
    {C₂ η₂ : ℝ} (hC₂ : 0 ≤ C₂) (hη₂ : 0 < η₂)
    (hBoost : CosetBound q α lam η₂)
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ lam → 1 ≤ w →
      ∑ x ∈ (range (q ^ lam)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α lam (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ lam
    ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
      ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
        mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) ≤
      10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 *
        ((Q : ℝ) / (r : ℝ)) ^ (-η₂) := by
  intro Q
  have hQpos : 0 < Q := pow_pos (by omega) lam
  have hQ1 : 1 ≤ Q := hQpos

  have hgroup :
      ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
          mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) ≤
      (4 * (Q:ℝ) * ((Q:ℝ)/d)^(-η₂)) * ∑ c ∈ range d,
        mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
          ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 := by
    have hfib :
        ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
            mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) =
        ∑ c ∈ range d,
          (d : ℝ) * mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
            (∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖) ^ 2 := by
      have hpart :
          ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
              mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) =
          ∑ c ∈ range d, ∑ h ∈ (range Q).filter (fun x => x % d = c),
            ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
              ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) :=
        (Finset.sum_fiberwise_of_maps_to (g := fun h => h % d)
          (fun h _ => Finset.mem_range.mpr (Nat.mod_lt h (by omega))) _).symm
      rw [hpart]
      refine Finset.sum_congr rfl fun c hc => ?_
      set C_c := (range Q).filter (fun x => x % d = c)
      have hinner : ∀ h ∈ C_c,
          ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
              mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) =
          (d : ℝ) * mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
            (‖fHat q α lam (h : ℤ)‖ * ∑ k ∈ C_c, ‖fHat q α lam (k : ℤ)‖) := by
        intro h hh
        have hhd : h % d = c := (Finset.mem_filter.mp hh).2
        have hfilt_eq : (range Q).filter (fun k => k % d = h % d) = C_c := by
          simp only [C_c, hhd]
        have hmct_eq : mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) =
            mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) := by
          have hdm_eq : distMod d ((h : ℤ) * (r : ℤ)) = distMod d ((c : ℤ) * (r : ℤ)) := by
            unfold distMod
            have hmod : ((h : ℤ) * (r : ℤ)) % (d : ℤ) = ((c : ℤ) * (r : ℤ)) % (d : ℤ) := by
              have h1 : (h : ℤ) % (d : ℤ) = (c : ℤ) % (d : ℤ) := by
                rw [← Int.natCast_emod, ← Int.natCast_emod, hhd,
                  Nat.mod_eq_of_lt (Finset.mem_range.mp hc)]
              rw [Int.mul_emod, h1, ← Int.mul_emod]
            rw [hmod]
          unfold mainCosetTerm
          rw [hdm_eq]
        rw [hfilt_eq, hmct_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfib, Finset.mul_sum]

    refine Finset.sum_le_sum fun c hc => ?_
    have hu := mul_le_mul_of_nonneg_left (hBoost d hdQ c (mem_range.mp hc))
      (mainCosetTerm_nonneg Q N d ((c : ℤ) * (r : ℤ)))
    convert hu using 1 <;> ring

  set T₀ := Q / (2 * N) + 1
  set J := Nat.log 2 (Q + 1) + 1
  set v := Nat.gcd r d
  set w := d / v
  have hv_dvd_r : v ∣ r := Nat.gcd_dvd_left r d
  have hv_dvd_d : v ∣ d := Nat.gcd_dvd_right r d
  have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hv_dvd_d (by omega)
  have hv_le_r : v ≤ r := Nat.le_of_dvd (by omega) hv_dvd_r
  have hd_eq : d = v * w := (Nat.mul_div_cancel' hv_dvd_d).symm
  have hw_dvd_d : w ∣ d := ⟨v, by linarith⟩
  have hw_dvd_Q : w ∣ Q := dvd_trans hw_dvd_d hdQ
  have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd_eq; omega)
  set r' := r / v
  have hr_eq : r = v * r' := (Nat.mul_div_cancel' hv_dvd_r).symm
  have hcop_rw : Nat.Coprime r' w := by
    have h1 : Nat.gcd (v * r') (v * w) = v * Nat.gcd r' w := Nat.gcd_mul_left v r' w
    rw [← hr_eq, ← hd_eq] at h1
    change v = v * Nat.gcd r' w at h1
    nlinarith
  let hsOf : ℤ → ℕ := fun s => ((Nat.gcdA r' w * (s / (v : ℤ))) % (w : ℤ)).toNat
  have hsol_w : ∀ (c : ℕ) (s : ℤ), (d : ℤ) ∣ ((c : ℤ) * (r : ℤ) - s) →
      (v : ℤ) ∣ s ∧ c % w = hsOf s % w := by
    intro c s hdvd
    have hv_dvd_s : (v : ℤ) ∣ s := by
      have hv_d : (v : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hv_dvd_d
      have hv_cr : (v : ℤ) ∣ ((c : ℤ) * (r : ℤ)) :=
        dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hv_dvd_r) (c : ℤ)
      have hs_eq : s = (c : ℤ) * (r : ℤ) - ((c : ℤ) * (r : ℤ) - s) := by ring
      rw [hs_eq]
      exact dvd_sub hv_cr (dvd_trans hv_d hdvd)
    refine ⟨hv_dvd_s, ?_⟩
    set s' : ℤ := s / (v : ℤ)
    have hs_eq : s = (v : ℤ) * s' := (Int.mul_ediv_cancel' hv_dvd_s).symm
    have hw_dvd_rs : (w : ℤ) ∣ ((r' : ℤ) * (c : ℤ) - s') := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hvZ : (v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrZ : (r : ℤ) = (v : ℤ) * (r' : ℤ) := by exact_mod_cast hr_eq
      have hdZ : (d : ℤ) = (v : ℤ) * (w : ℤ) := by exact_mod_cast hd_eq
      have h1 : (v : ℤ) * ((r' : ℤ) * (c : ℤ) - s') = (v : ℤ) * ((w : ℤ) * t) := by
        calc (v : ℤ) * ((r' : ℤ) * (c : ℤ) - s')
            = (c : ℤ) * ((v : ℤ) * (r' : ℤ)) - (v : ℤ) * s' := by ring
          _ = (c : ℤ) * (r : ℤ) - s := by rw [← hrZ, ← hs_eq]
          _ = (d : ℤ) * t := ht
          _ = (v : ℤ) * ((w : ℤ) * t) := by rw [hdZ]; ring
      exact mul_left_cancel₀ hvZ h1
    have hbez : (r' : ℤ) * Nat.gcdA r' w + (w : ℤ) * Nat.gcdB r' w = 1 := by
      have h1 := Nat.gcd_eq_gcd_ab r' w
      rw [hcop_rw.gcd_eq_one, Nat.cast_one] at h1; linarith
    have hwZ : (0 : ℤ) < (w : ℤ) := by exact_mod_cast hw1
    have hhsZ : (hsOf s : ℤ) = (Nat.gcdA r' w * s') % (w : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hwZ))
    have hdvd_c : (w : ℤ) ∣ ((c : ℤ) - (hsOf s : ℤ)) := by
      have hm1 : (r' : ℤ) * (c : ℤ) ≡ s' [ZMOD (w : ℤ)] := (Int.modEq_iff_dvd.mpr hw_dvd_rs).symm
      have hm2 := hm1.mul_left (Nat.gcdA r' w)
      have hm3 : (c : ℤ) ≡ Nat.gcdA r' w * ((r' : ℤ) * (c : ℤ)) [ZMOD (w : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-Nat.gcdB r' w * (c : ℤ), ?_⟩
        nlinarith
      have hm4 : Nat.gcdA r' w * s' ≡ (hsOf s : ℤ) [ZMOD (w : ℤ)] := by
        rw [hhsZ]; exact (Int.mod_modEq _ _).symm
      exact Int.modEq_iff_dvd.mp ((hm3.trans hm2).trans hm4).symm
    have hmodZ : (hsOf s : ℤ) % (w : ℤ) = (c : ℤ) % (w : ℤ) := Int.modEq_iff_dvd.mpr hdvd_c
    have hmodN : ((hsOf s % w : ℕ) : ℤ) = ((c % w : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hmodZ
    exact (Nat.cast_inj.mp hmodN).symm
  have hw_ge : (d : ℝ) / (r : ℝ) ≤ (w : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < r)]
    have hdR : (d : ℝ) = (v : ℝ) * (w : ℝ) := by exact_mod_cast hd_eq
    have hvrR : (v : ℝ) ≤ (r : ℝ) := by exact_mod_cast hv_le_r
    nlinarith only [hdR, hvrR, show (0 : ℝ) ≤ w by positivity]
  have hrpow_w : (w : ℝ) ^ (-η₂) ≤ ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by
    have hbase_pos : 0 < (d : ℝ) / (r : ℝ) := by positivity
    rw [Real.rpow_neg (Nat.cast_nonneg w), Real.rpow_neg (le_of_lt hbase_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos η₂)
      (Real.rpow_le_rpow (le_of_lt hbase_pos) hw_ge (le_of_lt hη₂))

  have hj_bound : ∀ j ∈ range (J + 1),
      ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) *
        ∑ c ∈ range d, (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then
          ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) ≤
      10 * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by
    intro j _
    set S := 2 ^ j * T₀
    set goodS := (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)
    have hby_s :
        ∑ c ∈ range d, (if distMod d ((c : ℤ) * (r : ℤ)) ≤ S then
          ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) ≤
        ∑ s ∈ goodS,
          ∑ h ∈ (range Q).filter (fun x => x % w = hsOf s % w), ‖fHat q α lam (h : ℤ)‖ ^ 2 := by
      have hpt : ∀ c ∈ range d,
          (if distMod d ((c : ℤ) * (r : ℤ)) ≤ S then
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) ≤
          ∑ s ∈ goodS, (if c % w = hsOf s % w then
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) := by
        intro c _
        have hnn : 0 ≤ ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        split_ifs with hcond
        · rcases distMod_le_iff_exists_dvd (by omega : 0 < d) ((c : ℤ) * (r : ℤ)) hcond with ⟨s₀, hs₀_mem, hs₀_dvd⟩
          rcases hsol_w c s₀ hs₀_dvd with ⟨hv_s₀, hcw⟩
          have hs₀_good : s₀ ∈ goodS := Finset.mem_filter.mpr ⟨hs₀_mem, hv_s₀⟩
          have hsingle := Finset.single_le_sum
            (f := fun s => if c % w = hsOf s % w then
              ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0)
            (fun _ _ => by split_ifs <;> linarith) hs₀_good
          simpa only [hcw, ite_true] using hsingle
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      calc _ ≤ ∑ c ∈ range d, ∑ s ∈ goodS, (if c % w = hsOf s % w then
                ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) :=
              Finset.sum_le_sum hpt
        _ = ∑ s ∈ goodS, ∑ c ∈ range d, (if c % w = hsOf s % w then
              ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun s _ => ?_
              have hre : ∀ c ∈ range d,
                  (if c % w = hsOf s % w then
                    ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) =
                  ∑ h ∈ range Q,
                    if h % d = c ∧ c % w = hsOf s % w then ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0 := by
                intro c _
                rw [Finset.sum_filter]
                by_cases hcw : c % w = hsOf s % w
                · simp [hcw]
                · simp [hcw]
              rw [Finset.sum_congr rfl hre, Finset.sum_comm, Finset.sum_filter]
              refine Finset.sum_congr rfl fun h _ => ?_
              have hmd_lt : h % d ∈ range d := Finset.mem_range.mpr (Nat.mod_lt h (by omega))
              rw [Finset.sum_eq_single (h % d)]
              · have hmod_mod : (h % d) % w = h % w := Nat.mod_mod_of_dvd h hw_dvd_d
                rw [hmod_mod]; simp
              · intro c _ hne; simp [Ne.symm hne]
              · intro hnot; exact (hnot hmd_lt).elim
    have hsum_s :
        ∑ s ∈ goodS, ∑ h ∈ (range Q).filter (fun x => x % w = hsOf s % w), ‖fHat q α lam (h : ℤ)‖ ^ 2 ≤
        (2 * (S : ℝ) / (v : ℝ) + 1) * (C₂ * (w : ℝ) ^ (-η₂)) := by
      have hfac_nn : 0 ≤ C₂ * (w : ℝ) ^ (-η₂) := mul_nonneg hC₂ (Real.rpow_nonneg (Nat.cast_nonneg w) _)
      calc _ ≤ ∑ _s ∈ goodS, (C₂ * (w : ℝ) ^ (-η₂)) :=
              Finset.sum_le_sum fun s _ => hL2 w (hsOf s) hw_dvd_Q hw1
        _ = (goodS.card : ℝ) * (C₂ * (w : ℝ) ^ (-η₂)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (card_Icc_dvd_le S hv1) hfac_nn
    have hcoef : ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (S : ℝ) / (v : ℝ) + 1) ≤ 10 * (Q : ℝ) := by
      have hNT0 : (N : ℝ) * (T₀ : ℝ) ≤ 2 * (Q : ℝ) := by
        have h1 : N * (Q / (2 * N)) ≤ Q := by
          have := Nat.mul_div_le Q (2 * N); nlinarith
        have h2 : N * T₀ ≤ 2 * Q := by
          change N * (Q / (2 * N) + 1) ≤ 2 * Q; rw [mul_add, mul_one]; omega
        exact_mod_cast h2
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
      have hSR : (S : ℝ) = (2 : ℝ) ^ j * (T₀ : ℝ) := by simp only [S, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpart1 : ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (S : ℝ) / (v : ℝ)) ≤ 8 * (Q : ℝ) := by
        have heq : ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (S : ℝ) / (v : ℝ)) =
            4 * ((N : ℝ) * (T₀ : ℝ)) / (v : ℝ) := by
          rw [hSR]; field_simp [ne_of_gt h2j_pos, show (v : ℝ) ≠ 0 by positivity]; ring
        rw [heq]
        calc 4 * ((N : ℝ) * (T₀ : ℝ)) / (v : ℝ)
            ≤ 4 * ((N : ℝ) * (T₀ : ℝ)) := div_le_self (by positivity) hv_ge1
          _ ≤ 4 * (2 * (Q : ℝ)) := mul_le_mul_of_nonneg_left hNT0 (by norm_num)
          _ = 8 * (Q : ℝ) := by ring
      have hpart2 : ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) ≤ 2 * (Q : ℝ) := by
        have hN_le_Q : (N : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hNQ
        calc (2 * (N : ℝ)) / ((2 : ℝ) ^ j)
            ≤ 2 * (N : ℝ) := div_le_self (by positivity) h2j_ge1
          _ ≤ 2 * (Q : ℝ) := by linarith
      linarith
    have hfac_nn : 0 ≤ C₂ * (w : ℝ) ^ (-η₂) := mul_nonneg hC₂ (Real.rpow_nonneg (Nat.cast_nonneg w) _)
    calc ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) *
          ∑ c ∈ range d, (if distMod d ((c : ℤ) * (r : ℤ)) ≤ S then
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0)
        ≤ ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * ((2 * (S : ℝ) / (v : ℝ) + 1) * (C₂ * (w : ℝ) ^ (-η₂))) :=
          mul_le_mul_of_nonneg_left (le_trans hby_s hsum_s) (by positivity)
      _ = (((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (S : ℝ) / (v : ℝ) + 1)) * (C₂ * (w : ℝ) ^ (-η₂)) := by ring
      _ ≤ (10 * (Q : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂)) := mul_le_mul_of_nonneg_right hcoef hfac_nn
      _ ≤ (10 * (Q : ℝ)) * (C₂ * ((d : ℝ) / (r : ℝ)) ^ (-η₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_w hC₂) (by positivity)
      _ = 10 * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by ring

  have hdyad_sum :
      ∑ c ∈ range d, mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
        ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 ≤
      10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by
    have h1 :
        ∑ c ∈ range d, mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
          ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 ≤
        ∑ j ∈ range (J + 1), ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) *
          ∑ c ∈ range d, (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) := by
      have hpt : ∀ c ∈ range d,
          mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 ≤
          ∑ j ∈ range (J + 1),
            (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then (2 * (N : ℝ)) / ((2 : ℝ) ^ j) else 0) *
              ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 := by
        intro c _
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (dyadic_mainCosetTerm_bound hQ1 hN hd hdQ ((c : ℤ) * (r : ℤ)))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc _ ≤ ∑ c ∈ range d, ∑ j ∈ range (J + 1),
                (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then (2 * (N : ℝ)) / ((2 : ℝ) ^ j) else 0) *
                  ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 :=
              Finset.sum_le_sum hpt
        _ = ∑ j ∈ range (J + 1), ∑ c ∈ range d,
              (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then (2 * (N : ℝ)) / ((2 : ℝ) ^ j) else 0) *
                ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    calc _ ≤ ∑ _j ∈ range (J + 1), (10 * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂)) :=
            le_trans h1 (Finset.sum_le_sum hj_bound)
      _ = ((J + 1 : ℕ) : ℝ) * (10 * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by
            have hJ1 : J + 1 = Nat.log 2 (Q + 1) + 2 := by omega
            rw [hJ1]; ring

  have hh : ((Q:ℝ)/d)^(-η₂) * ((d:ℝ)/r)^(-η₂) = ((Q:ℝ)/r)^(-η₂) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  calc _ ≤ (4 * (Q:ℝ) * ((Q:ℝ)/d)^(-η₂)) * (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂)) :=
          le_trans hgroup (mul_le_mul_of_nonneg_left hdyad_sum (by positivity))
    _ = _ := by rw [← hh]; ring

end
end UniformTM
