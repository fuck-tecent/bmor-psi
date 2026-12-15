import Mathlib

namespace ProbeWitness

def factorCheck (a d : ℕ) : Bool :=
  decide (1 < d) && decide (d < a) && (Nat.mod a d == 0)

theorem exclude {a d : ℕ} (h : factorCheck a d = true) : ¬ Nat.Prime a := by
  simp only [factorCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.not_prime_of_dvd_of_ne (Nat.dvd_of_mod_eq_zero h.2)
    (ne_of_gt h.1.1) (ne_of_lt h.1.2)

def verify (p : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => ((p == 271) || factorCheck p d || factorCheck (127350458 - p) d)
      && verify (p + 1) ds

theorem checked (ds : List ℕ) (p q : ℕ) (h : verify p ds = true)
    (lo : p ≤ q) (hi : q < p + ds.length) (hq : Nat.Prime q)
    (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  induction ds generalizing p with
  | nil => simp only [List.length_nil] at hi; omega
  | cons d ds ih =>
    simp only [verify, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    by_cases e : p = q
    · subst p
      rcases h.1 with (a | a) | a
      · exact a
      · exact (exclude a hq).elim
      · exact (exclude a hr).elim
    · rw [List.length_cons] at hi
      exact ih (p + 1) h.2 (by omega) (by omega)

theorem part3 (q : ℕ) (l : 3 ≤ q) (u : q < 93)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [5, 2, 3, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 257, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 97, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2] 3 q (by decide +kernel) l u hq hr

theorem part93 (q : ℕ) (l : 93 ≤ q) (u : q < 183)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 53, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 449, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5849, 2] 93 q (by decide +kernel) l u hq hr

theorem part183 (q : ℕ) (l : 183 ≤ q) (u : q < 273)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 109, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 151, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 1, 2] 183 q (by decide +kernel) l u hq hr

theorem part273 (q : ℕ) (l : 273 ≤ q) (u : q < 363)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 149, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 61, 2, 3, 2, 5, 2, 251, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 3821, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2] 273 q (by decide +kernel) l u hq hr

theorem part363 (q : ℕ) (l : 363 ≤ q) (u : q < 453)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 157, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 1439, 2, 3, 2, 3, 2, 13, 2, 3, 2, 11, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 563, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 653, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2] 363 q (by decide +kernel) l u hq hr

theorem part453 (q : ℕ) (l : 453 ≤ q) (u : q < 543)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 2477, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 1451, 2] 453 q (by decide +kernel) l u hq hr

theorem part543 (q : ℕ) (l : 543 ≤ q) (u : q < 633)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 5791, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 137, 2, 3, 2, 5, 2, 199, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 11, 2] 543 q (by decide +kernel) l u hq hr

theorem part633 (q : ℕ) (l : 633 ≤ q) (u : q < 723)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 1109, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 31, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 19, 2, 3, 2, 7, 2, 4591, 2, 3, 2, 23, 2, 5, 2, 3, 2, 3, 2, 7, 2] 633 q (by decide +kernel) l u hq hr

theorem part723 (q : ℕ) (l : 723 ≤ q) (u : q < 813)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 41, 2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 1669, 2, 3, 2, 5, 2, 29, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 13, 2, 3, 2, 3, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 19, 2] 723 q (by decide +kernel) l u hq hr

theorem part813 (q : ℕ) (l : 813 ≤ q) (u : q < 903)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2] 813 q (by decide +kernel) l u hq hr

theorem part903 (q : ℕ) (l : 903 ≤ q) (u : q < 993)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 7, 2, 463, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 5113, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 23, 2, 7, 2] 903 q (by decide +kernel) l u hq hr

theorem part993 (q : ℕ) (l : 993 ≤ q) (u : q < 1083)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 47, 2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2, 37, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 139, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 17, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 53, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 3527, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2] 993 q (by decide +kernel) l u hq hr

theorem part1083 (q : ℕ) (l : 1083 ≤ q) (u : q < 1173)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 179, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 13, 2] 1083 q (by decide +kernel) l u hq hr

theorem part1173 (q : ℕ) (l : 1173 ≤ q) (u : q < 1263)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 71, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 13, 2] 1173 q (by decide +kernel) l u hq hr

theorem part1263 (q : ℕ) (l : 1263 ≤ q) (u : q < 1353)
    (hq : Nat.Prime q) (hr : Nat.Prime (127350458 - q)) : q = 271 := by
  exact checked [3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 131, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2] 1263 q (by decide +kernel) l u hq hr

theorem uniqueProbe (p : ℕ) (hp : p ∈ (Finset.Icc 3 (2 * 26^2)).filter Nat.Prime)
    (hr : Nat.Prime (127350458 - p)) : p = 271 := by
  obtain ⟨hb, hq⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hb
  change p ≤ 1352 at hu
  by_cases b3 : p < 93
  · exact part3 p (by omega) b3 hq hr
  by_cases b93 : p < 183
  · exact part93 p (by omega) b93 hq hr
  by_cases b183 : p < 273
  · exact part183 p (by omega) b183 hq hr
  by_cases b273 : p < 363
  · exact part273 p (by omega) b273 hq hr
  by_cases b363 : p < 453
  · exact part363 p (by omega) b363 hq hr
  by_cases b453 : p < 543
  · exact part453 p (by omega) b453 hq hr
  by_cases b543 : p < 633
  · exact part543 p (by omega) b543 hq hr
  by_cases b633 : p < 723
  · exact part633 p (by omega) b633 hq hr
  by_cases b723 : p < 813
  · exact part723 p (by omega) b723 hq hr
  by_cases b813 : p < 903
  · exact part813 p (by omega) b813 hq hr
  by_cases b903 : p < 993
  · exact part903 p (by omega) b903 hq hr
  by_cases b993 : p < 1083
  · exact part993 p (by omega) b993 hq hr
  by_cases b1083 : p < 1173
  · exact part1083 p (by omega) b1083 hq hr
  by_cases b1173 : p < 1263
  · exact part1173 p (by omega) b1173 hq hr
  exact part1263 p (by omega) (by omega) hq hr

end ProbeWitness

theorem Conjectures.Cuts.Refute41bd8db72ab4e9461f33e645 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 18 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let I := Finset.range (k^2)
        let D := (Finset.Icc 3 (2*k^2)).filter Nat.Prime
        ∀ w : ℕ → ℝ,
          (∀ p ∈ D, ∀ q ∈ D, p < q →
            (∑ i ∈ I, if Nat.Prime (n+2*i-p) ∧ Nat.Prime (n+2*i-q) then w i else 0) = 0) →
          ∀ i ∈ I, w i = 0) := by
  intro h
  let w : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  have hw := h 26 (by decide) 127350458 (by decide) (by decide)
    ⟨63675229, by decide⟩ w
  have bad : w 0 = 0 := by
    apply hw _ 0 (by simp)
    intro p hp q hq hpq
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i hit
      by_cases hi : i = 0
      · subst i
        simp only [mul_zero, Nat.add_zero] at hit
        exact (hpq.ne ((ProbeWitness.uniqueProbe p hp hit.1).trans
          (ProbeWitness.uniqueProbe q hq hit.2).symm)).elim
      · simp [w, hi]
    · rfl
  simp [w] at bad
