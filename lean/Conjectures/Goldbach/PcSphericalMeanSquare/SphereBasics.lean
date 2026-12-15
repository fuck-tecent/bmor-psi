import Conjectures.Goldbach.PcSphericalMeanSquare.Basic

namespace SphMS
noncomputable section
open Finset
open scoped Classical

namespace PCSphere

def euler_term (b : ℕ) (N : ℤ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ ¬ p ∣ b then
    ((if (p : ℤ) ∣ N then (p : ℝ) else 0) - 1) / ((p : ℝ) - 1) ^ 2
  else 0

def sing_of (b dstep : ℕ) {h : ℕ} (hpos : 0 < h) (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) : ℝ :=
  let j₀ : Fin h := ⟨0, hpos⟩
  let a_unit : ℤ := (b : ℤ) - 1 + σ j₀ * ((dstep * (ℓ j₀ + r j₀) : ℕ) : ℤ)
  let I₀ := Icc (Int.toNat (max 0 (a_unit - (b : ℤ) + 1))) (Int.toNat (min ((b : ℤ) - 1) a_unit))
  let N := N_of b dstep σ ℓ r eps
  let ρ : ℝ := ((I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card : ℝ) / (I₀.card : ℝ)
  if N ≠ 0 ∧ Even N ∧ 0 < ρ then
    ρ * ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 *
      ∏' p : ℕ, (if Nat.Prime p ∧ ¬ p ∣ b then
        1 + ((if (p : ℤ) ∣ N then (p : ℝ) else 0) - 1) / ((p : ℝ) - 1) ^ 2 else 1)
  else 0

def sphere_of (K : ℕ) {h : ℕ} (J : Finset (Fin h)) (r₀ : Fin h → ℕ) (t : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset (fun _ : Fin h => range (K + 1))).filter
    (fun r => (∀ j : Fin h, j ∉ J → r j = r₀ j) ∧ (J.filter (fun j => r j ≠ r₀ j)).card = t)

theorem sing_tprod_eq (b : ℕ) (N : ℤ) :
    (∏' p : ℕ, (if Nat.Prime p ∧ ¬ p ∣ b then
      1 + ((if (p : ℤ) ∣ N then (p : ℝ) else 0) - 1) / ((p : ℝ) - 1) ^ 2 else 1)) =
    ∏' p : ℕ, (1 + euler_term b N p) := by
  refine tprod_congr fun p => ?_
  unfold euler_term
  split_ifs <;> ring

theorem euler_term_summable_norm (b : ℕ) (N : ℤ) (hN : N ≠ 0) :
    Summable (fun p : ℕ => ‖euler_term b N p‖) := by
  have hbase : Summable (fun p : ℕ => 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    refine hs.congr fun n => ?_
    push_cast
    rw [add_sub_cancel_right, one_div]
  let M := N.natAbs + 3
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_nat_add_iff M).mpr hbase)
  let p := n + M
  change ‖euler_term b N p‖ ≤ 1 / ((p : ℝ) - 1) ^ 2
  have hp_gt : N.natAbs < p := by dsimp [p, M]; omega
  have hndvd : ¬ ((p : ℤ) ∣ N) := by
    intro hdvd
    have hnat : p ∣ N.natAbs := Int.natCast_dvd.mp hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hnat
    omega
  by_cases hc : Nat.Prime p ∧ ¬ p ∣ b
  · unfold euler_term
    rw [ite_eq_left_iff.mpr fun h => (h hc).elim, ite_eq_right_iff.mpr fun h => (hndvd h).elim]
    simp only [zero_sub, Real.norm_eq_abs, abs_div, abs_neg, abs_one]
    rw [abs_of_nonneg (sq_nonneg ((p : ℝ) - 1))]
  · unfold euler_term
    rw [ite_eq_right_iff.mpr fun h => (hc h).elim, norm_zero]
    positivity

theorem euler_multipliable (b : ℕ) (N : ℤ) (hN : N ≠ 0) :
    Multipliable (fun p : ℕ => 1 + euler_term b N p) :=
  Real.multipliable_one_add_of_summable (euler_term_summable_norm b N hN).of_norm

theorem wallis_prod_lower (k : ℕ) :
    (((k : ℝ) + 2) / (2 * ((k : ℝ) + 1))) ≤
      ∏ n ∈ range k, (1 - 1 / ((n : ℝ) + 2) ^ 2) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, range_zero, prod_empty]
    norm_num
  | succ k ih =>
    rw [prod_range_succ]
    have hpos : 0 < (k : ℝ) + 2 := by positivity
    have hpos1 : 0 < (k : ℝ) + 1 := by positivity
    have hfac : 0 ≤ 1 - 1 / ((k : ℝ) + 2) ^ 2 := by
      rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hpos)]
      nlinarith
    have hid : (((k : ℝ) + 1 + 2) / (2 * ((k : ℝ) + 1 + 1))) =
        (((k : ℝ) + 2) / (2 * ((k : ℝ) + 1))) * (1 - 1 / ((k : ℝ) + 2) ^ 2) := by
      field_simp
      ring
    push_cast
    rw [hid]
    exact mul_le_mul_of_nonneg_right ih hfac

theorem euler_factor_ge (b : ℕ) (N : ℤ) (heven : Even N) (p : ℕ) :
    0 < 1 + euler_term b N p ∧
      (p < 3 → 1 ≤ 1 + euler_term b N p) ∧
      (p = 2 → ¬ 2 ∣ b → 2 ≤ 1 + euler_term b N p) ∧
      (3 ≤ p → 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 + euler_term b N p) := by
  have h2dvd : (2 : ℤ) ∣ N := by
    obtain ⟨m, rfl⟩ := heven
    exact ⟨m, by ring⟩
  by_cases hp3 : 3 ≤ p
  · have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hlow : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      rw [sub_pos, div_lt_iff₀ (by nlinarith)]
      nlinarith
    have hge : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 + euler_term b N p := by
      have hsub1 : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
        rw [sub_le_self_iff]; positivity
      unfold euler_term
      split_ifs with h1 h2
      · have : 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
          apply div_nonneg <;> nlinarith
        linarith
      · ring_nf; exact le_rfl
      · linarith
    refine ⟨lt_of_lt_of_le hlow hge, fun h => by omega, fun h => by omega, fun _ => hge⟩
  · interval_cases p
    · have : euler_term b N 0 = 0 := by simp [euler_term, Nat.not_prime_zero]
      rw [this]; norm_num
    · have : euler_term b N 1 = 0 := by simp [euler_term, Nat.not_prime_one]
      rw [this]; norm_num
    · unfold euler_term
      by_cases hd2 : 2 ∣ b
      · simp [hd2]
      · have h2c : ((2 : ℕ) : ℤ) ∣ N := h2dvd
        simp only [Nat.prime_two, hd2, not_false_eq_true, and_self, h2c, ite_true]
        norm_num

theorem finset_euler_lower (b : ℕ) (N : ℤ) (heven : Even N) (s : Finset ℕ) :
    (if 2 ∈ s ∧ ¬ 2 ∣ b then (1 : ℝ) else 1 / 2) ≤
      ∏ p ∈ s, (1 + euler_term b N p) := by
  let S_low := s.filter (fun p => p < 3)
  let S_hi := s.filter (fun p => 3 ≤ p)
  have hsplit : ∏ p ∈ s, (1 + euler_term b N p) =
      (∏ p ∈ S_low, (1 + euler_term b N p)) * (∏ p ∈ S_hi, (1 + euler_term b N p)) := by
    simpa only [S_low, S_hi, not_lt] using
      (prod_filter_mul_prod_filter_not s (fun p => p < 3) (fun p => 1 + euler_term b N p)).symm
  rw [hsplit]
  have hhi_ge : (1 / 2 : ℝ) ≤ ∏ p ∈ S_hi, (1 + euler_term b N p) := by
    let M := s.sup id
    let T := (range (M + 1)).image (fun n => n + 3)
    have hsub : S_hi ⊆ T := by
      intro p hp
      obtain ⟨hps, hp3⟩ := mem_filter.mp hp
      have hle : p ≤ M := le_sup (f := id) hps
      exact mem_image.mpr ⟨p - 3, mem_range.mpr (by omega), by omega⟩
    have step1 : ∏ p ∈ S_hi, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
        ∏ p ∈ S_hi, (1 + euler_term b N p) := by
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => (euler_factor_ge b N heven p).2.2.2 (mem_filter.mp hp).2)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      rw [sub_nonneg, div_le_iff₀ (by nlinarith)]
      nlinarith
    have step2 : ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
        ∏ p ∈ S_hi, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      refine prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp => ?_) (fun p _ _ => ?_)
      · obtain ⟨n, _, rfl⟩ := mem_image.mp hp
        have hn : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
        rw [sub_nonneg, div_le_iff₀ (by nlinarith)]
        nlinarith
      · rw [sub_le_self_iff]; positivity
    have hinj : Set.InjOn (fun n : ℕ => n + 3) ((range (M + 1) : Finset ℕ) : Set ℕ) :=
      fun a _ c _ (h : a + 3 = c + 3) => by omega
    have hTeq : ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
        ∏ n ∈ range (M + 1), (1 - 1 / ((n : ℝ) + 2) ^ 2) := by
      dsimp only [T]
      rw [prod_image hinj]
      refine prod_congr rfl fun n _ => ?_
      push_cast
      ring
    have hw := wallis_prod_lower (M + 1)
    have hhalf : (1 / 2 : ℝ) ≤ (((M + 1 : ℕ) : ℝ) + 2) / (2 * (((M + 1 : ℕ) : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact hhalf.trans (hw.trans (hTeq ▸ step2.trans step1))
  by_cases h2 : 2 ∈ s ∧ ¬ 2 ∣ b
  · rw [ite_eq_left_iff.mpr fun h => (h h2).elim]
    have h2mem : 2 ∈ S_low := mem_filter.mpr ⟨h2.1, by decide⟩
    have hlow_ge : (2 : ℝ) ≤ ∏ p ∈ S_low, (1 + euler_term b N p) := by
      rw [← mul_prod_erase _ _ h2mem]
      have hf2 := (euler_factor_ge b N heven 2).2.2.1 rfl h2.2
      have hrest : (1 : ℝ) ≤ ∏ p ∈ S_low.erase 2, (1 + euler_term b N p) :=
        one_le_prod₀ fun p hp => (euler_factor_ge b N heven p).2.1 (mem_filter.mp (mem_erase.mp hp).2).2
      nlinarith
    nlinarith
  · rw [ite_eq_right_iff.mpr fun h => (h2 h).elim]
    have hlow_ge : (1 : ℝ) ≤ ∏ p ∈ S_low, (1 + euler_term b N p) :=
      one_le_prod₀ fun p hp => (euler_factor_ge b N heven p).2.1 (mem_filter.mp hp).2
    nlinarith

theorem euler_tprod_ge_half (b : ℕ) (N : ℤ) (hN : N ≠ 0) (heven : Even N) :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, (1 + euler_term b N p) := by
  refine ge_of_tendsto (euler_multipliable b N hN).hasProd ?_
  refine Filter.Eventually.of_forall fun s => ?_
  have h := finset_euler_lower b N heven s
  split_ifs at h <;> linarith

theorem euler_tprod_ge_one_of_odd (b : ℕ) (hb : Odd b) (N : ℤ) (hN : N ≠ 0) (heven : Even N) :
    (1 : ℝ) ≤ ∏' p : ℕ, (1 + euler_term b N p) := by
  have hnd2 : ¬ 2 ∣ b := by
    obtain ⟨k, rfl⟩ := hb
    omega
  refine ge_of_tendsto (euler_multipliable b N hN).hasProd ?_
  rw [SummationFilter.unconditional_filter, Filter.eventually_atTop]
  refine ⟨{2}, fun s hs => ?_⟩
  have h2 : 2 ∈ s ∧ ¬ 2 ∣ b := ⟨hs (mem_singleton_self 2), hnd2⟩
  have h := finset_euler_lower b N heven s
  rw [ite_eq_left_iff.mpr fun hc => (hc h2).elim] at h
  exact h

theorem sing_of_lower_part1 {b dstep K : ℕ} {h : ℕ} {hpos : 0 < h}
    {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j, r j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (hsing : 0 < sing_of b dstep hpos σ ℓ r eps) :
    1 / (2 * (b : ℝ)) ≤ sing_of b dstep hpos σ ℓ r eps := by
  have hb : 100 ≤ b := PCDist.base_large hc
  let j₀ : Fin h := ⟨0, hpos⟩
  have hI0_le : (I_set b dstep σ ℓ r j₀).card ≤ b := by
    rw [(I_set_eq (hs j₀) (m_len_bounds hc (hr j₀) (hl j₀)).2.1).2.2]
    exact (m_len_bounds hc (hr j₀) (hl j₀)).2.2.2.1
  have hI0_pos : 0 < (I_set b dstep σ ℓ r j₀).card := by
    rw [(I_set_eq (hs j₀) (m_len_bounds hc (hr j₀) (hl j₀)).2.1).2.2]
    have := (m_len_bounds hc (hr j₀) (hl j₀)).2.2.1
    omega
  unfold sing_of at hsing ⊢
  dsimp only at hsing ⊢
  split_ifs at hsing ⊢ with hadm
  · obtain ⟨hN, heven, hρ⟩ := hadm
    rw [sing_tprod_eq]
    have hI0_def : Icc (Int.toNat (max 0 ((b : ℤ) - 1 + σ j₀ * ((dstep * (ℓ j₀ + r j₀) : ℕ) : ℤ) - (b : ℤ) + 1)))
        (Int.toNat (min ((b : ℤ) - 1) ((b : ℤ) - 1 + σ j₀ * ((dstep * (ℓ j₀ + r j₀) : ℕ) : ℤ)))) =
        I_set b dstep σ ℓ r j₀ := rfl
    rw [hI0_def] at hρ ⊢
    let good_pred : ℕ → Prop := fun u =>
      Nat.Coprime u b ∧ Int.gcd (N_of b dstep σ ℓ r eps + eps * (u : ℤ)) (b : ℤ) = 1
    change 0 < (((I_set b dstep σ ℓ r j₀).filter good_pred).card : ℝ) /
      ((I_set b dstep σ ℓ r j₀).card : ℝ) at hρ
    have hcnt_pos : 0 < ((I_set b dstep σ ℓ r j₀).filter good_pred).card := by
      have hdiv_pos : 0 < (((I_set b dstep σ ℓ r j₀).filter good_pred).card : ℝ) :=
        (div_pos_iff_of_pos_right (by exact_mod_cast hI0_pos)).mp hρ
      exact_mod_cast hdiv_pos
    have hρ_ge : (1 : ℝ) / (b : ℝ) ≤
        (((I_set b dstep σ ℓ r j₀).filter good_pred).card : ℝ) /
          ((I_set b dstep σ ℓ r j₀).card : ℝ) := by
      have h1 : (1 : ℝ) ≤ (((I_set b dstep σ ℓ r j₀).filter good_pred).card : ℝ) := by
        exact_mod_cast hcnt_pos
      have h2 : ((I_set b dstep σ ℓ r j₀).card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hI0_le
      exact (div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hI0_pos) h2).trans
        (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _))
    have htot_ge : (1 : ℝ) ≤ ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 := by
      have hle : (Nat.totient b : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.totient_le b
      have hpos_t : 0 < (Nat.totient b : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      exact one_le_pow₀ ((one_le_div hpos_t).mpr hle)
    have hprod_ge := euler_tprod_ge_half b (N_of b dstep σ ℓ r eps) hN heven
    have hmul1 : (1 : ℝ) / (b : ℝ) ≤
        (((I_set b dstep σ ℓ r j₀).filter good_pred).card : ℝ) / ((I_set b dstep σ ℓ r j₀).card : ℝ) *
          ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 :=
      hρ_ge.trans (le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) htot_ge)
    have hmul1_nn : 0 ≤ (((I_set b dstep σ ℓ r j₀).filter good_pred).card : ℝ) /
        ((I_set b dstep σ ℓ r j₀).card : ℝ) * ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 :=
      le_trans (by positivity) hmul1
    calc
      1 / (2 * (b : ℝ)) = (1 / (b : ℝ)) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hmul1 hprod_ge (by norm_num) hmul1_nn
  · linarith

theorem sing_of_lower_part2 {b K : ℕ} {h : ℕ} {hpos : 0 < h}
    {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ}
    (hb : 4001 ≤ b) (hp : Nat.Prime b) (hk1 : b / 100 ≤ K) (hk2 : K ≤ b / 50)
    (hs : ∀ j, σ j = 1 ∨ σ j = -1) (hr : ∀ j, r j ≤ K)
    (hl : ∀ j, ℓ j + K ≤ b / 50) (he : eps = -1 ∨ eps = 1)
    (hsing : 0 < sing_of b 2 hpos σ ℓ r eps) :
    (1 / 2 : ℝ) ≤ sing_of b 2 hpos σ ℓ r eps := by
  have hc : PCDist.Cases b 2 K := prime_regime_cases hb hp hk1 hk2
  have hcaps : ∀ j, PCDist.Caps b 2 K (ℓ j) := fun j => prime_regime_caps (by omega) (hl j)
  have hodd : Odd b := hp.odd_of_ne_two (by omega)
  let j₀ : Fin h := ⟨0, hpos⟩
  have hm := m_len_bounds hc (hr j₀) (hcaps j₀)
  have hI0_card : (I_set b 2 σ ℓ r j₀).card = m_len b 2 (ℓ j₀) (r j₀) :=
    (I_set_eq (hs j₀) hm.2.1).2.2
  have hI0_ge : 3800 ≤ (I_set b 2 σ ℓ r j₀).card := by
    rw [hI0_card]
    have := hm.2.2.2.2
    omega
  unfold sing_of at hsing ⊢
  dsimp only at hsing ⊢
  split_ifs at hsing ⊢ with hadm
  · obtain ⟨hN, heven, _⟩ := hadm
    rw [sing_tprod_eq]
    have hI0_def : Icc (Int.toNat (max 0 ((b : ℤ) - 1 + σ j₀ * ((2 * (ℓ j₀ + r j₀) : ℕ) : ℤ) - (b : ℤ) + 1)))
        (Int.toNat (min ((b : ℤ) - 1) ((b : ℤ) - 1 + σ j₀ * ((2 * (ℓ j₀ + r j₀) : ℕ) : ℤ)))) =
        I_set b 2 σ ℓ r j₀ := rfl
    rw [hI0_def]
    let N := N_of b 2 σ ℓ r eps
    let I₀ := I_set b 2 σ ℓ r j₀
    let bad := I₀.filter (fun u => ¬ (Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1))
    have hI0_sub : I₀ ⊆ range b := by
      intro u hu
      have hhi := (mem_Icc.mp hu).2
      have hhi_lt : I_hi b 2 σ ℓ r j₀ < b := by
        rw [(I_set_eq (hs j₀) hm.2.1).2.1]
        split_ifs <;> omega
      exact mem_range.mpr (lt_of_le_of_lt hhi hhi_lt)
    let r_mod : ℕ := (Int.emod (-eps * N) (b : ℤ)).toNat
    have hbad_sub : bad ⊆ {0, r_mod} := by
      intro u hu
      obtain ⟨huI, hnot⟩ := mem_filter.mp hu
      have hub : u < b := mem_range.mp (hI0_sub huI)
      by_cases hcop : Nat.Coprime u b
      · have hngcd : Int.gcd (N + eps * (u : ℤ)) (b : ℤ) ≠ 1 := fun hg => hnot ⟨hcop, hg⟩
        have hdvd_nat : b ∣ (N + eps * (u : ℤ)).natAbs := by
          have hg_dvd : Int.gcd (N + eps * (u : ℤ)) (b : ℤ) ∣ b :=
            Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (N + eps * (u : ℤ)) (b : ℤ))
          rcases (Nat.dvd_prime hp).mp hg_dvd with h1 | h1
          · exact (hngcd h1).elim
          · rw [← h1]
            exact Int.natCast_dvd.mp (Int.gcd_dvd_left (N + eps * (u : ℤ)) (b : ℤ))
        have hdvd_int : (b : ℤ) ∣ (N + eps * (u : ℤ)) := Int.natCast_dvd.mpr hdvd_nat
        have heps_sq : eps * eps = 1 := by rcases he with rfl | rfl <;> norm_num
        have hdvd2 : (b : ℤ) ∣ (-eps * N - (u : ℤ)) := by
          have hmul : (b : ℤ) ∣ (-eps) * (N + eps * (u : ℤ)) := dvd_mul_of_dvd_right hdvd_int (-eps)
          have hrew : (-eps) * (N + eps * (u : ℤ)) = -eps * N - (u : ℤ) := by
            calc
              (-eps) * (N + eps * (u : ℤ)) = -eps * N - (eps * eps) * (u : ℤ) := by ring
              _ = -eps * N - 1 * (u : ℤ) := by rw [heps_sq]
              _ = -eps * N - (u : ℤ) := by ring
          rwa [hrew] at hmul
        have hmod_eq : Int.emod (u : ℤ) (b : ℤ) = Int.emod (-eps * N) (b : ℤ) :=
          Int.ModEq.eq (Int.modEq_iff_dvd.mpr hdvd2)
        have hu_mod : Int.emod (u : ℤ) (b : ℤ) = (u : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg u) (by exact_mod_cast hub)
        have hur : u = r_mod := by
          dsimp only [r_mod]
          rw [← hmod_eq, hu_mod]
          exact (Int.toNat_natCast u).symm
        simp [hur]
      · have hbu : b ∣ u := hp.dvd_iff_not_coprime.mpr fun hc' => hcop hc'.symm
        have hu0 : u = 0 := Nat.eq_zero_of_dvd_of_lt hbu hub
        simp [hu0]
    have hbad_card : bad.card ≤ 2 :=
      (card_le_card hbad_sub).trans (card_insert_le 0 {r_mod})
    have hgood_add : (I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card +
        bad.card = I₀.card :=
      Finset.card_filter_add_card_filter_not _
    have hI0_ge' : 3800 ≤ I₀.card := hI0_ge
    have hρ_ge : (1 / 2 : ℝ) ≤
        ((I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card : ℝ) /
          (I₀.card : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < I₀.card by omega))]
      have hgood_ge : I₀.card ≤ 2 * (I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card := by
        omega
      have hcast : (I₀.card : ℝ) ≤ 2 * ((I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card : ℝ) := by
        exact_mod_cast hgood_ge
      linarith
    have htot_ge : (1 : ℝ) ≤ ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 := by
      have hle : (Nat.totient b : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.totient_le b
      have hpos_t : 0 < (Nat.totient b : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      exact one_le_pow₀ ((one_le_div hpos_t).mpr hle)
    have hprod_ge := euler_tprod_ge_one_of_odd b hodd N hN heven
    let good2 : ℕ → Prop := fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1
    change (1 / 2 : ℝ) ≤ (((I₀.filter good2).card : ℝ) / (I₀.card : ℝ)) *
      ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 * ∏' p : ℕ, (1 + euler_term b N p)
    have hmul1 : (1 / 2 : ℝ) ≤
        (((I₀.filter good2).card : ℝ) / (I₀.card : ℝ)) * ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 :=
      hρ_ge.trans (le_mul_of_one_le_right (le_trans (by norm_num) hρ_ge) htot_ge)
    exact hmul1.trans (le_mul_of_one_le_right (le_trans (by norm_num) hmul1) hprod_ge)
  · linarith

theorem mem_sphere_le {K : ℕ} {h : ℕ} {J : Finset (Fin h)} {r₀ : Fin h → ℕ} {t : ℕ}
    {r : Fin h → ℕ} (hr : r ∈ sphere_of K J r₀ t) : ∀ j, r j ≤ K := by
  intro j
  have hpi := Fintype.mem_piFinset.mp (mem_filter.mp hr).1 j
  exact Nat.lt_succ_iff.mp (mem_range.mp hpi)

theorem two_val_symm {h : ℕ} (J : Finset (Fin h)) (r₀ : Fin h → ℕ) (t : ℕ)
    (ht : t ≤ J.card) (hr₀ : ∀ j, r₀ j ≤ 1) :
    let r₀' : Fin h → ℕ := fun j => if j ∈ J then 1 - r₀ j else r₀ j
    (∀ j, r₀' j ≤ 1) ∧ sphere_of 1 J r₀' (J.card - t) = sphere_of 1 J r₀ t := by
  intro r₀'
  refine ⟨fun j => by have := hr₀ j; dsimp only [r₀']; split_ifs <;> omega, ?_⟩
  ext r
  simp only [sphere_of, mem_filter, Fintype.mem_piFinset, mem_range]
  refine and_congr_right fun hr_lt => ?_
  have houtside : (∀ j, j ∉ J → r j = r₀' j) ↔ (∀ j, j ∉ J → r j = r₀ j) := by
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    simp [r₀', hj]
  refine and_congr houtside ?_
  have hpart : (J.filter (fun j => r j ≠ r₀' j)).card +
      (J.filter (fun j => r j ≠ r₀ j)).card = J.card := by
    have heq : J.filter (fun j => r j ≠ r₀' j) = J.filter (fun j => ¬ (r j ≠ r₀ j)) := by
      refine filter_congr fun j hj => ?_
      have h1 := hr_lt j
      have h2 := hr₀ j
      dsimp only [r₀']
      rw [ite_eq_left_iff.mpr fun h => (h hj).elim]
      omega
    rw [heq, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hle1 : (J.filter (fun j => r j ≠ r₀ j)).card ≤ J.card := card_filter_le _ _
  omega

theorem sphere_card {K : ℕ} {h : ℕ} (J : Finset (Fin h)) (r₀ : Fin h → ℕ) (t : ℕ)
    (_ht : t ≤ J.card) (hr₀ : ∀ j, r₀ j ≤ K) :
    (sphere_of K J r₀ t).card = J.card.choose t * K ^ t := by
  let slice : Finset (Fin h) → Finset (Fin h → ℕ) := fun S =>
    Fintype.piFinset (fun j : Fin h => if j ∈ S then (range (K + 1)).erase (r₀ j) else {r₀ j})
  have hbij : sphere_of K J r₀ t = (J.powersetCard t).biUnion slice := by
    ext r
    simp only [sphere_of, mem_filter, Fintype.mem_piFinset, mem_biUnion, mem_powersetCard, slice]
    constructor
    · rintro ⟨hr_rng, hout, hcard⟩
      refine ⟨J.filter (fun j => r j ≠ r₀ j), ⟨filter_subset _ _, hcard⟩, fun j => ?_⟩
      by_cases hj : j ∈ J.filter (fun j => r j ≠ r₀ j)
      · simp only [hj, ite_true, mem_erase]
        exact ⟨(mem_filter.mp hj).2, hr_rng j⟩
      · simp only [hj, ite_false, mem_singleton]
        by_cases hjJ : j ∈ J
        · by_contra hne
          exact hj (mem_filter.mpr ⟨hjJ, hne⟩)
        · exact hout j hjJ
    · rintro ⟨S, ⟨hSJ, hSc⟩, hrS⟩
      have hr_rng : ∀ j, r j ∈ range (K + 1) := by
        intro j
        have h := hrS j
        by_cases hjS : j ∈ S
        · simp only [hjS, ite_true, mem_erase] at h
          exact h.2
        · simp only [hjS, ite_false, mem_singleton] at h
          rw [h]
          exact mem_range.mpr (Nat.lt_succ_of_le (hr₀ j))
      have hout : ∀ j, j ∉ J → r j = r₀ j := by
        intro j hjJ
        have hjS : j ∉ S := fun h => hjJ (hSJ h)
        have h := hrS j
        simpa only [hjS, ite_false, mem_singleton] using h
      have hfil : J.filter (fun j => r j ≠ r₀ j) = S := by
        ext j
        simp only [mem_filter]
        constructor
        · rintro ⟨_, hne⟩
          by_contra hjS
          have h := hrS j
          simp only [hjS, ite_false, mem_singleton] at h
          exact hne h
        · intro hjS
          refine ⟨hSJ hjS, ?_⟩
          have h := hrS j
          simp only [hjS, ite_true, mem_erase] at h
          exact h.1
      exact ⟨hr_rng, hout, by rw [hfil, hSc]⟩
  have hdisj : Set.PairwiseDisjoint ((J.powersetCard t : Finset (Finset (Fin h))) : Set (Finset (Fin h))) slice := by
    intro S₁ h₁ S₂ h₂ hne
    rw [Function.onFun, disjoint_left]
    intro r hr₁ hr₂
    apply hne
    ext j
    have p₁ := Fintype.mem_piFinset.mp hr₁ j
    have p₂ := Fintype.mem_piFinset.mp hr₂ j
    by_cases hj₁ : j ∈ S₁ <;> by_cases hj₂ : j ∈ S₂
    · simp [hj₁, hj₂]
    · simp only [hj₁, ite_true, mem_erase, hj₂, ite_false, mem_singleton] at p₁ p₂
      exact (p₁.1 p₂).elim
    · simp only [hj₁, ite_false, mem_singleton, hj₂, ite_true, mem_erase] at p₁ p₂
      exact (p₂.1 p₁).elim
    · simp [hj₁, hj₂]
  rw [hbij, card_biUnion hdisj]
  have hslice_card : ∀ S ∈ J.powersetCard t, (slice S).card = K ^ t := by
    intro S hS
    have hSc := (mem_powersetCard.mp hS).2
    dsimp only [slice]
    rw [Fintype.card_piFinset]
    have hprod_eq : (∏ j : Fin h, (if j ∈ S then (range (K + 1)).erase (r₀ j) else {r₀ j}).card) =
        ∏ j ∈ S, K := by
      rw [← prod_filter_mul_prod_filter_not univ (fun j : Fin h => j ∈ S)]
      have h1 : univ.filter (fun j : Fin h => j ∈ S) = S := by
        ext j; simp
      rw [h1]
      have hp1 : (∏ j ∈ S, (if j ∈ S then (range (K + 1)).erase (r₀ j) else {r₀ j}).card) =
          ∏ j ∈ S, K := by
        refine prod_congr rfl fun j hj => ?_
        simp only [hj, ite_true]
        rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le (hr₀ j))), card_range]
        omega
      have hp2 : (∏ j ∈ univ.filter (fun j : Fin h => j ∉ S),
          (if j ∈ S then (range (K + 1)).erase (r₀ j) else {r₀ j}).card) = 1 := by
        refine prod_eq_one fun j hj => ?_
        have hjS := (mem_filter.mp hj).2
        simp [hjS]
      rw [hp1, hp2, mul_one]
    rw [hprod_eq, prod_const, hSc]
  rw [sum_congr rfl hslice_card, sum_const, card_powersetCard, smul_eq_mul]

theorem two_pow_le_choose {n t : ℕ} (ht : 2 * t ≤ n) : 2 ^ t ≤ n.choose t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := ih (n := m) (by omega)
    have hrec := Nat.add_one_mul_choose_eq m t
    have hmul : (t + 1) * (2 ^ (t + 1)) ≤ (t + 1) * (m + 1).choose (t + 1) := by
      calc
        (t + 1) * (2 ^ (t + 1)) = (2 * (t + 1)) * 2 ^ t := by ring
        _ ≤ (m + 1) * m.choose t := Nat.mul_le_mul ht h1
        _ = (t + 1) * (m + 1).choose (t + 1) := by rw [hrec]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

theorem zero_target_frac {b dstep K : ℕ} {h : ℕ} {J : Finset (Fin h)}
    {σ : Fin h → ℤ} {ℓ r₀ : Fin h → ℕ} {eps : ℤ} {t : ℕ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr₀ : ∀ j, r₀ j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (ht2 : t ≤ J.card / 2) :
    (((sphere_of K J r₀ t).filter (fun r => N_of b dstep σ ℓ r eps = 0)).card : ℝ) /
      ((sphere_of K J r₀ t).card : ℝ) ≤ Real.exp (-Real.log 2 * (t : ℝ)) := by
  have hK1 : 1 ≤ K := by
    unfold PCDist.Cases at hc
    omega
  have ht_le : t ≤ J.card := by omega
  have hcard_le1 : ((sphere_of K J r₀ t).filter (fun r => N_of b dstep σ ℓ r eps = 0)).card ≤ 1 := by
    rw [card_le_one_iff]
    intro r₁ r₂ hr₁ hr₂
    obtain ⟨h1s, h1z⟩ := mem_filter.mp hr₁
    obtain ⟨h2s, h2z⟩ := mem_filter.mp hr₂
    exact N_of_injective hc hs (mem_sphere_le h1s) (mem_sphere_le h2s) hl (h1z.trans h2z.symm)
  have hsph_ge : 2 ^ t ≤ (sphere_of K J r₀ t).card := by
    rw [sphere_card J r₀ t ht_le hr₀]
    calc
      2 ^ t = 2 ^ t * 1 := (Nat.mul_one _).symm
      _ ≤ J.card.choose t * K ^ t :=
        Nat.mul_le_mul (two_pow_le_choose (by omega)) (Nat.one_le_pow t K hK1)
  have hsph_pos : 0 < ((sphere_of K J r₀ t).card : ℝ) := by
    have : 0 < 2 ^ t := Nat.pow_pos (by decide)
    exact_mod_cast lt_of_lt_of_le this hsph_ge
  have hexp_eq : Real.exp (-Real.log 2 * (t : ℝ)) = (1 : ℝ) / ((2 : ℝ) ^ t) := by
    rw [neg_mul, Real.exp_neg, one_div, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hexp_eq]
  have h1 : (((sphere_of K J r₀ t).filter (fun r => N_of b dstep σ ℓ r eps = 0)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard_le1
  have h2 : ((2 : ℝ) ^ t) ≤ ((sphere_of K J r₀ t).card : ℝ) := by exact_mod_cast hsph_ge
  exact (div_le_div_of_nonneg_right h1 hsph_pos.le).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity) h2)

end PCSphere
end
end SphMS
