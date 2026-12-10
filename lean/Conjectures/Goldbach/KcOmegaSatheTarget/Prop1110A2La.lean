import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A2U

/-!
# Part (a) of Step 4 of Proposition 11.10 (KOP): `M` as an exact sum over `n`

`M = Σ_{n ≤ N} [Q(e_n, q_n)] S(N; e_n) w•(e_n)`, with `q_n = P⁺(n)`, `e_n = n / q_n`,
`Q` the condition of `π^λ_e(I)`, and `w•(e) = Σ_J Σ_{a ∈ A_J, a ∣ e} c⋆•_J(e / a)` (11.12).
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOP2L

open KOP2U

/-- `w•(e)` of (11.12) -/
def wS (flat : Bool) (Bs : ℝ) (N k j e : ℕ) : ℝ :=
  ∑ J ∈ chains k (BOf Bs N), ∑ a ∈ (AJ (lam0Of Bs N) N J).filter (fun a => a ∣ e),
    cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J (e / a)

lemma Qc_basic {lam η : ℝ} {N n : ℕ} (hQ : Qc lam η N (n / Pplus n) (Pplus n)) :
    n ≠ 0 ∧ Pplus n ∣ n ∧ n / Pplus n * Pplus n = n ∧ 1 ≤ n / Pplus n ∧ n / Pplus n ≤ N := by
  obtain ⟨hqd, hn0⟩ := Pplus_prime_dvd n hQ.1
  have hmul : n / Pplus n * Pplus n = n := Nat.div_mul_cancel hqd
  have he0 : n / Pplus n ≠ 0 := by intro h; rw [h, zero_mul] at hmul; exact hn0 hmul.symm
  have hlt := hQ.2.1
  rw [hmul] at hlt
  have : n / Pplus n ≤ n := Nat.div_le_self n _
  exact ⟨hn0, hqd, hmul, Nat.one_le_iff_ne_zero.mpr he0, by omega⟩

lemma sum_Tm_eq (lam η : ℝ) (N : ℕ) (cs : ℕ → ℝ) (a n : ℕ) (ha : 1 ≤ a) :
    ∑ d ∈ Finset.Icc 1 N, Tm lam η N cs a n d =
      if Qc lam η N (n / Pplus n) (Pplus n) ∧ a ∣ n / Pplus n then
        cs (n / Pplus n / a) * SNe N (n / Pplus n) else 0 := by
  by_cases h : Qc lam η N (n / Pplus n) (Pplus n) ∧ a ∣ n / Pplus n
  · rw [if_pos h]
    obtain ⟨hQ, had⟩ := h
    obtain ⟨hn0, hqd, hmul, he1, heN⟩ := Qc_basic hQ
    set e := n / Pplus n with he
    set d0 := e / a with hd0
    have hae : a * d0 = e := Nat.mul_div_cancel' had
    have hd01 : 1 ≤ d0 := by
      rcases Nat.eq_zero_or_pos d0 with h0 | h0
      · rw [h0, mul_zero] at hae; omega
      · exact h0
    have hd0N : d0 ≤ N := le_trans (Nat.div_le_self e a) heN
    have hmem : d0 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hd01, hd0N⟩
    rw [Finset.sum_eq_single_of_mem d0 hmem]
    · unfold Tm
      have hen : e ∣ n := Nat.div_dvd_of_dvd hqd
      have hq : n / e = Pplus n := by
        rw [he]; exact Nat.div_div_self hqd hn0
      rw [hae, if_pos ⟨hen, by rw [hq]; exact hQ⟩, mul_one]
    · intro d hd hne
      by_contra hT
      obtain ⟨-, -, he', -⟩ := Tm_spec lam η N cs a n d ha (Finset.mem_Icc.mp hd).1 hT
      apply hne
      rw [hd0, he, he']; exact (Nat.mul_div_cancel_left d ha).symm
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro d hd
    by_contra hT
    obtain ⟨hQ, -, he', -⟩ := Tm_spec lam η N cs a n d ha (Finset.mem_Icc.mp hd).1 hT
    exact h ⟨hQ, ⟨d, he'⟩⟩

/-- **(a)**: `M = Σ_{n ≤ N} [Q(e_n, q_n)] S(N; e_n) w•(e_n)` -/
theorem Mfun_eq_w (flat : Bool) (lam η Bs : ℝ) (N k j : ℕ) :
    Mfun flat lam η Bs N k j = ∑ n ∈ Finset.range (N + 1),
      if Qc lam η N (n / Pplus n) (Pplus n) then
        SNe N (n / Pplus n) * wS flat Bs N k j (n / Pplus n) else 0 := by
  rw [Mfun_eq]
  apply Finset.sum_congr rfl
  intro n _
  have h1 : ∀ J ∈ chains k (BOf Bs N), ∀ a ∈ AJ (lam0Of Bs N) N J,
      ∑ d ∈ Finset.Icc 1 N, Tm lam η N (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J) a n d =
        if Qc lam η N (n / Pplus n) (Pplus n) ∧ a ∣ n / Pplus n then
          cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J (n / Pplus n / a) *
            SNe N (n / Pplus n) else 0 :=
    fun J _ a ha => sum_Tm_eq lam η N _ a n (AJ_pos ha)
  rw [Finset.sum_congr rfl (fun J hJ => Finset.sum_congr rfl (h1 J hJ))]
  by_cases hQ : Qc lam η N (n / Pplus n) (Pplus n)
  · simp only [hQ, true_and, if_true]
    unfold wS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  · simp only [hQ, false_and, if_false, Finset.sum_const_zero]

end KOP2L

end

end KcSatheTarget
