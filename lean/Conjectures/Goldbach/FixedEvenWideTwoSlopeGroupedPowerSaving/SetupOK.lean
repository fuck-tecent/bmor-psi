import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.SetupDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.TauBound

/-! Verification of the uniform hypotheses for a pair of distinct directions. -/

open Finset
namespace Slope

private lemma coprime_parts {r b : ℕ} {A : ℤ}
    (h : Int.gcd (r : ℤ) ((b:ℤ) * A) = 1) :
    r.Coprime b ∧ r.Coprime A.natAbs := by
  rw [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
  exact Nat.coprime_mul_iff_right.mp h

private lemma shift_not_dvd {a b N : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hbN : b.Coprime N) (hne : b ≠ a) : ¬ (b:ℤ) ∣ shift N a b := by
  intro h
  apply hne
  apply (Nat.dvd_prime_two_le ha hb.two_le).mp
  apply hbN.dvd_of_dvd_mul_left
  rw [← Int.ofNat_dvd, Nat.cast_mul]
  unfold shift at h
  rw [mul_sub] at h
  have hd := dvd_sub (dvd_mul_left (b:ℤ) (N:ℤ)) h
  rwa [sub_sub_cancel] at hd

private lemma shift_size {X : ℝ} {N a b : ℕ} (hN : (N:ℝ) = 2 * X^60000)
    (ha : a ∈ dy (X^9000)) (hb : b ∈ dy (X^9000)) :
    |(shift N a b : ℝ)| ≤ 4 * X^69000 := by
  have hh : |(b:ℝ) - a| ≤ 2 * X^9000 := by
    apply abs_sub_le_iff.mpr
    exact ⟨(sub_le_self _ (Nat.cast_nonneg a)).trans (dy_upper hb),
      (sub_le_self _ (Nat.cast_nonneg b)).trans (dy_upper ha)⟩
  rw [shift, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)).trans
  rw [hN, show 69000 = 60000 + 9000 by rfl, pow_add, mul_mul_mul_comm]
  norm_num

private lemma ceil_window {Q M : ℝ} (hQ : 0 < Q) (hM : Q ≤ M) :
    3 * M ≤ (⌈3 * M / Q⌉₊ : ℝ) * Q ∧ (⌈3 * M / Q⌉₊ : ℝ) * Q ≤ 4 * M := by
  have h0 := hQ.trans_le hM
  refine ⟨(div_le_iff₀ hQ).mp (Nat.le_ceil _), ?_⟩
  have h := Nat.ceil_lt_add_one (show 0 ≤ 3 * M / Q by positivity)
  apply (mul_le_mul_of_nonneg_right h.le hQ.le).trans
  rw [add_mul, div_mul_cancel₀ _ hQ.ne', one_mul]
  linarith

private lemma q_window {Q M : ℝ} (hQ : 0 < Q) (hM : Q ≤ M)
    {q : ℕ} (hq : q ∈ dy Q) :
    2 * M ≤ (q:ℝ) * ⌈3*M/Q⌉₊ ∧ (q:ℝ) * ⌈3*M/Q⌉₊ ≤ 10*M := by
  have h0 := hQ.trans_le hM
  obtain ⟨hl, hu⟩ := ceil_window hQ hM
  rw [mul_comm (q:ℝ)]
  constructor
  · exact (show 2*M ≤ 3*M by linarith).trans
      (hl.trans (mul_le_mul_of_nonneg_left (dy_lower hq).le (Nat.cast_nonneg _)))
  · apply (mul_le_mul_of_nonneg_left (dy_upper hq) (Nat.cast_nonneg _)).trans
    rw [mul_left_comm]
    linarith

private lemma D_bounds {X M : ℝ} (e : ℕ) (he : 20075 + e ≤ 39999)
    (he' : 40001 + 1 ≤ 20080 + e) (hX : 1000000 ≤ X)
    (hM : X^39999 ≤ M) (hM' : M ≤ X^40001) :
    X^20075 ≤ (⌈3*M/X^e⌉₊:ℝ) ∧ (⌈3*M/X^e⌉₊:ℝ) ≤ X^20080 := by
  have h1 : 1 ≤ X := by linarith
  have h0 : 0 < X := by linarith
  have hq := pow_pos h0 e
  have hqm := (pow_le_pow_right₀ h1 (show e ≤ 39999 by omega)).trans hM
  have hmp := hq.trans_le hqm
  obtain ⟨hl, hu⟩ := ceil_window hq hqm
  constructor
  · apply (mul_le_mul_iff_left₀ hq).mp
    rw [← pow_add]
    apply (pow_le_pow_right₀ h1 he).trans
    exact hM.trans ((show M ≤ 3*M by linarith only [hmp]).trans hl)
  · apply (mul_le_mul_iff_left₀ hq).mp
    rw [← pow_add]
    apply hu.trans
    apply (mul_le_mul (show 4 ≤ X by linarith only [hX]) hM' hmp.le h0.le).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 he'

private lemma u_bound {Y : ℝ} {u : ℕ} (hu : u ∈ Icc 1 ⌊2*Y⌋₊) :
    0 < u ∧ (u:ℝ) ≤ 2*Y := by
  have hp : 0 < u := (mem_Icc.mp hu).1
  exact ⟨hp, (Nat.le_floor_iff' hp.ne').mp (mem_Icc.mp hu).2⟩

private lemma u_card {Y : ℝ} (hY : 0 ≤ Y) {U : Finset ℕ}
    (hu : U ⊆ Icc 1 ⌊2*Y⌋₊) : (U.card:ℝ) ≤ 2*Y := by
  apply le_trans _ (Nat.floor_le (show 0 ≤ 2*Y by positivity))
  exact Nat.cast_le.mpr ((card_le_card hu).trans (by simp))

private lemma s_large {Y : ℝ} (hY : 4 ≤ Y) {s : ℕ} (hs : s ∈ dy Y) : 4 < s := by
  have h := hY.trans_lt (dy_lower hs)
  exact_mod_cast h

theorem setup_ok {X : ℝ} (hX : 1000000 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ X^200000 → (m.divisors.card:ℝ) ≤ X)
    {M : ℝ} (hM : X^39999 ≤ M) (hM' : M ≤ X^40001)
    {N a b : ℕ} (hN : (N:ℝ) = 2*X^60000) (ha : a ∈ dir X N) (hb : b ∈ (dir X N).erase a)
    {Y : Finset ℕ} (hY : Y ⊆ dy (X^20000))
    (g L α β : ℕ → ℂ) (hg : ∀ j, ‖g j‖ ≤ 1) (hL : ∀ j, ‖L j‖ ≤ 1)
    (hα : ∀ j, ‖α j‖ ≤ 1) (hβ : ∀ j, ‖β j‖ ≤ 1) :
    (setup X M N a b Y g L α β).OK := by
  obtain ⟨hne, hb'⟩ := mem_erase.mp hb
  obtain ⟨ha', hpa, _⟩ := mem_filter.mp ha
  obtain ⟨hb'', hpb, hbN⟩ := mem_filter.mp hb'
  have hbad := shift_not_dvd hpa hpb hbN hne
  have hneA : shift N a b ≠ 0 := fun h => hbad (h.symm ▸ dvd_zero _)
  have h1 : 1 ≤ X := by linarith only [hX]
  have h0 : 0 < X := by linarith only [hX]
  have hqm := (pow_le_pow_right₀ h1 (show 19923 ≤ 39999 by decide)).trans hM
  obtain ⟨hDl, hDu⟩ := D_bounds 19923 (by decide) (by decide) hX hM hM'
  have hs : 4 ≤ X^10080 := by
    apply (show 4 ≤ X by linarith only [hX]).trans
    exact le_self_pow₀ h1 (by decide)
  have hsize := shift_size hN ha' hb''
  have hq1 := one_le_pow₀ h1 (n := 19923)
  have ht0 := pow_nonneg h0.le 20000
  -- Keep the large power scales abstract during field verification.
  dsimp only [Data.OK, setup]
  generalize X ^ 19923 = Q at *
  generalize X ^ 9000 = A at *
  generalize X ^ 20000 = T at *
  generalize X ^ 10080 = W at *
  exact {
    big := hX
    tau := hτ
    a_pos := hpa.pos
    b_pos := hpb.pos
    a_lo := dy_lower ha'
    b_lo := dy_lower hb''
    b_hi := dy_upper hb''
    A_ne := hneA
    A_hi := hsize
    b_bad := hbad
    M_lo := hM
    M_hi := hM'
    D_lo := hDl
    D_hi := hDu
    u_range := fun _ hu => u_bound (mem_filter.mp hu).1
    q_pos := fun _ hu => dy_pos (mem_filter.mp hu).2.1
    q_lo := fun _ hu => dy_lower (mem_filter.mp hu).2.1
    q_hi := fun _ hu => dy_upper (mem_filter.mp hu).2.1
    q_win := fun _ hu => q_window (zero_lt_one.trans_le hq1) hqm (mem_filter.mp hu).2.1
    q_b := fun _ hu => (coprime_parts (mem_filter.mp hu).2.2).1
    q_A := fun _ hu => (coprime_parts (mem_filter.mp hu).2.2).2
    y_pos := fun _ hy => dy_pos (hY hy)
    y_lo := fun _ hy => dy_lower (hY hy)
    y_hi := fun _ hy => dy_upper (hY hy)
    prime := fun _ ht => (mem_filter.mp ht).2.1
    s_big := fun _ ht => s_large hs (mem_filter.mp ht).1
    s_lo := fun _ ht => dy_lower (mem_filter.mp ht).1
    s_hi := fun _ ht => dy_upper (mem_filter.mp ht).1
    s_b := fun _ ht => (coprime_parts (mem_filter.mp ht).2.2.2).1
    s_A := fun _ ht => (coprime_parts (mem_filter.mp ht).2.2.2).2
    U_card := u_card (pow_nonneg h0.le _) (filter_subset _ _)
    Y_card := (Nat.cast_le.mpr (card_le_card hY)).trans (dy_card ht0)
    S_card := (Nat.cast_le.mpr (card_filter_le _ _)).trans (dy_card (by linarith only [hs]))
    g_le := hg
    L_le := hL
    α_le := hα
    β_le := hβ
    a_hi := dy_upper ha'
  }

end Slope
