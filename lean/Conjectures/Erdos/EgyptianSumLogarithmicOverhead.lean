import Mathlib
import Conjectures.Erdos.P148

namespace EgyptianOverhead

open Finset OAI.Problem337

private def initSegSum (N M : ℕ) : ℚ := ∑ d ∈ Ico N M, 1 / (d : ℚ)

/-- Compare each summand with the increment of the logarithm. -/
private theorem log_le_initSeg {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    Real.log M - Real.log N ≤ (initSegSum N M : ℝ) := by
  unfold initSegSum
  push_cast
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hm : (0 : ℝ) < M := by exact_mod_cast hN.trans_le hNM
    have hstep : Real.log ((M : ℝ) + 1) - Real.log M ≤ 1 / (M : ℝ) := by
      rw [← Real.log_div (by positivity) hm.ne']
      apply (Real.log_le_sub_one_of_pos (by positivity)).trans
      rw [add_div, div_self hm.ne']
      linarith
    rw [sum_Ico_succ_top hNM, Nat.cast_add, Nat.cast_one]
    linarith

/-- Stop just before the first term that brings the sum to at least one. -/
private theorem cutoff {N : ℕ} (hN : 0 < N) :
    ∃ M : ℕ, N ≤ M ∧ initSegSum N M < 1 ∧ 1 - initSegSum N M ≤ 1 / (M : ℚ) := by
  have hex : ∃ m : ℕ, N ≤ m ∧ 1 ≤ initSegSum N (m + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (1 + Real.log N))
    refine ⟨N + k, by omega, ?_⟩
    have h : 1 + Real.log N < Real.log (↑(N + k + 1) : ℝ) := by
      apply (Real.lt_log_iff_exp_lt (by positivity)).2
      exact hk.trans_le (Nat.cast_le.mpr (by omega))
    have h' := log_le_initSeg hN (show N ≤ N + k + 1 by omega)
    have hle : (1 : ℝ) ≤ (initSegSum N (N + k + 1) : ℝ) := by linarith
    exact_mod_cast hle
  let M := Nat.find hex
  have hspec : N ≤ M ∧ 1 ≤ initSegSum N (M + 1) := Nat.find_spec hex
  obtain ⟨hNM, hcross⟩ := hspec
  refine ⟨M, hNM, ?_, ?_⟩
  · rcases hNM.eq_or_lt with heq | hlt
    · rw [← heq]
      simp [initSegSum]
    · apply lt_of_not_ge
      intro h
      apply Nat.find_min hex (show M - 1 < M by omega)
      exact ⟨by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ M)]⟩
  · unfold initSegSum at hcross ⊢
    rw [sum_Ico_succ_top hNM] at hcross
    linarith

/-- The unreduced denominator M! is convenient: it is both large enough
for the asymptotic estimate and small enough on the double-log scale. -/
private theorem deficit {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M)
    (hp : initSegSum N M < 1) (hx : 1 - initSegSum N M ≤ 1 / (M : ℚ)) :
    ∃ a : ℕ, 1 ≤ a ∧ a < M.factorial ∧
      (a : ℚ) / M.factorial = 1 - initSegSum N M := by
  let s := ∑ d ∈ Ico N M, M.factorial / d
  have hb : (0 : ℚ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  have hclear : (s : ℚ) = initSegSum N M * (M.factorial : ℚ) := by
    unfold s initSegSum
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro d hd
    obtain ⟨hdN, hdM⟩ := mem_Ico.mp hd
    rw [Nat.cast_div_charZero (Nat.dvd_factorial (by omega : 0 < d) hdM.le)]
    ring
  have hs : s < M.factorial := by
    have h : (s : ℚ) < M.factorial := by
      rw [hclear]
      exact mul_lt_of_lt_one_left hb hp
    exact_mod_cast h
  have heq : (↑(M.factorial - s) : ℚ) / M.factorial = 1 - initSegSum N M := by
    rw [Nat.cast_sub hs.le, hclear, div_eq_iff hb.ne']
    ring
  refine ⟨M.factorial - s, by omega, ?_, heq⟩
  apply (Nat.cast_lt (α := ℚ)).mp
  apply (div_lt_one hb).mp
  rw [heq]
  have hm : (1 : ℚ) < M := by exact_mod_cast (show 1 < M by omega)
  exact hx.trans_lt ((div_lt_one (zero_lt_one.trans hm)).mpr hm)

/-- Every denominator in a positive expansion of the deficit is at least M,
even when the deficit equals 1/M. -/
private theorem tail_set {a b M : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hx : (a : ℚ) / b ≤ 1 / (M : ℚ)) :
    ∃ T : Finset ℕ, (∀ d ∈ T, M ≤ d) ∧
      (∑ d ∈ T, 1 / (d : ℚ)) = (a : ℚ) / b ∧ T.card ≤ maxEgyptianLength b := by
  obtain ⟨f, hf, hmono, hsum⟩ := egyptianLength_attained_of_exists
    (a := a) (b := b) ⟨a, egyptian_expansion_length_numerator a b ha hab⟩
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    have hi : 1 / (f i : ℚ) ≤ (a : ℚ) / b := by
      rw [← hsum]
      exact single_le_sum (f := fun j => 1 / (f j : ℚ))
        (fun j _ => by positivity) (mem_univ i)
    have hfi : (0 : ℚ) < f i := by exact_mod_cast (show 0 < f i by have := hf i; omega)
    exact_mod_cast le_of_one_div_le_one_div hfi (hi.trans hx)
  · rw [sum_image hmono.injective.injOn]
    exact hsum
  · rw [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]
    exact egyptianLength_le_max ha hab

private theorem estimates {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M) (hp : initSegSum N M < 1) :
    (M : ℝ) < Real.exp 1 * N ∧
      Real.log (Real.log (M.factorial : ℝ)) ≤ 4 * Real.log N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm : (0 : ℝ) < M := hn.trans_le (Nat.cast_le.mpr hNM)
  have hlog : Real.log M < 1 + Real.log N := by
    have h1 := log_le_initSeg (show 0 < N by omega) hNM
    have h2 : (initSegSum N M : ℝ) < 1 := by exact_mod_cast hp
    linarith
  constructor
  · have h := (Real.log_lt_iff_lt_exp hm).mp hlog
    rwa [Real.exp_add, Real.exp_log hn] at h
  · have hnlog : 1 < Real.log N :=
      (Real.lt_log_iff_exp_lt hn).mpr
        (Real.exp_one_lt_three.trans_le (by exact_mod_cast hN))
    have hb : (1 : ℝ) < M.factorial := by
      exact_mod_cast (show 1 < M by omega).trans_le (Nat.self_le_factorial M)
    calc
      _ ≤ Real.log ((M : ℝ) ^ 2) := by
        apply Real.log_le_log (Real.log_pos hb)
        calc
          _ ≤ Real.log ((M : ℝ) ^ M) :=
            Real.log_le_log (by linarith) (by exact_mod_cast Nat.factorial_le_pow M)
          _ = M * Real.log M := Real.log_pow _ _
          _ ≤ (M : ℝ) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (Real.log_le_self hm.le) hm.le
      _ ≤ 4 * Real.log N := by
        rw [Real.log_pow]
        norm_num
        linarith

end EgyptianOverhead

open EgyptianOverhead OAI.Problem337

theorem Conjectures.Erdos.EgyptianSumLogarithmicOverhead : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ S : Finset ℕ,
      (∀ d ∈ S, N ≤ d) ∧ (∑ d ∈ S, 1 / (d : ℚ)) = 1 ∧
        (S.card : ℝ) ≤ (Real.exp 1-1)*N + C*Real.log N) := by
  obtain ⟨DM, L, c, K, r, hDM, hL, hc, hK, hr, hKr, hsupply⟩ :=
    exists_raw_density_supply
  obtain ⟨A, hA, b₀, hupper⟩ :=
    main_upper_of_raw_density_supply DM L c K r hDM hL hc hK hr hKr hsupply
  refine ⟨4 * A, by positivity, max 3 b₀, ?_⟩
  intro N hN
  obtain ⟨h3, hb₀⟩ := max_le_iff.mp hN
  obtain ⟨M, hNM, hp, hx⟩ := cutoff (show 0 < N by omega)
  obtain ⟨a, ha, hab, heq⟩ := deficit h3 hNM hp hx
  obtain ⟨T, hT, hsum, hcard⟩ := tail_set ha hab (heq.trans_le hx)
  obtain ⟨hM, hlog⟩ := estimates h3 hNM hp
  have hd : Disjoint (Finset.Ico N M) T := by
    apply Finset.disjoint_left.mpr
    intro d hd ht
    exact (Finset.mem_Ico.mp hd).2.not_ge (hT d ht)
  refine ⟨Finset.Ico N M ∪ T, ?_, ?_, ?_⟩
  · intro d hd'
    rcases Finset.mem_union.mp hd' with h | h
    · exact (Finset.mem_Ico.mp h).1
    · exact hNM.trans (hT d h)
  · rw [Finset.sum_union hd, hsum, heq]
    unfold initSegSum
    ring
  · have ht : (T.card : ℝ) ≤ A * (4 * Real.log N) :=
      (Nat.cast_le.mpr hcard).trans
        ((hupper M.factorial (hb₀.trans (hNM.trans (Nat.self_le_factorial M)))).trans
          (mul_le_mul_of_nonneg_left hlog hA.le))
    rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, Nat.cast_add, Nat.cast_sub hNM]
    linarith
