import Mathlib

namespace AnfWitness

-- Trial division up to 40 suffices below 41².
private def test (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 41).all fun m =>
    decide (m < 2 ∨ p ≤ m ∨ p % m ≠ 0)

private theorem test_sound (p : ℕ) (hp : p < 1628) (ht : test p = true) : p.Prime := by
  unfold test at ht
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  refine Nat.prime_def_le_sqrt.mpr ⟨ht.1, ?_⟩
  intro m hm hsq hd
  have h₁ : Nat.sqrt p < 41 := Nat.sqrt_lt.mpr (by omega)
  have h₂ := Nat.sqrt_lt_self (show 1 < p from ht.1)
  have h := ht.2 m (List.mem_range.mpr (hsq.trans_lt h₁))
  rw [decide_eq_true_eq] at h
  have := Nat.mod_eq_zero_of_dvd hd
  omega

set_option maxHeartbeats 4000000 in
private theorem enough : 258 ≤ Nat.count Nat.Prime 1628 := by
  have hc : Nat.count (fun p => test p = true) 1628 = 258 := by decide +kernel
  exact hc.ge.trans (Nat.count_mono_left test_sound)

-- At each p the entry is a proper divisor of p or of its complement.
private def check : ℕ → List ℕ → Bool
  | _, [] => true
  | p, d :: ds =>
    decide (2 ≤ d ∧ ((d < p ∧ p % d = 0) ∨
        (d < 3733858922 - p ∧ (3733858922 - p) % d = 0))) && check (p + 1) ds

private def excluded (a b : ℕ) : Prop :=
  ∀ p, a ≤ p → p < b → p.Prime → ¬ Nat.Prime (3733858922 - p)

private theorem sound (a : ℕ) (ds : List ℕ) (h : check a ds = true) :
    excluded a (a + ds.length) := by
  induction ds generalizing a with
  | nil =>
    intro p hl hu
    simp only [List.length_nil] at hu
    omega
  | cons d ds ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hl hu hp
    simp only [List.length_cons] at hu
    rcases hl.eq_or_lt with he|he
    · subst p
      rcases h.1 with ⟨hd, h₁|h₂⟩
      · exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h₁.2) hd h₁.1 hp).elim
      · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h₂.2) hd h₂.1
    · exact ih (a+1) h.2 p he (by omega) hp

private theorem join {a b c : ℕ} (l : excluded a b) (r : excluded b c) : excluded a c := by
  intro p hl hu
  rcases lt_or_ge p b with h|h
  · exact l p hl h
  · exact r p h hu

private theorem block2 : excluded 2 102 := by
  exact sound 2 [2, 7, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 43, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3] (by decide +kernel)

private theorem block102 : excluded 102 202 := by
  exact sound 102 [2, 15859, 2, 3, 2, 3, 2, 4643, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 661, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 2063, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 227, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 2347, 2, 3, 2, 3, 2, 7, 2, 3] (by decide +kernel)

private theorem block202 : excluded 202 302 := by
  exact sound 202 [2, 7, 2, 5, 2, 3, 2, 11, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 17, 2, 3, 2, 3, 2, 313, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 12517, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 7, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 7] (by decide +kernel)

private theorem block302 : excluded 302 402 := by
  exact sound 302 [2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 2879, 2, 3, 2, 5, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 13597, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 13, 2, 601, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3] (by decide +kernel)

private theorem block402 : excluded 402 502 := by
  exact sound 402 [2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 83, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 29, 2, 3, 2, 19, 2, 59, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 47, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 7, 2, 1471, 2, 3] (by decide +kernel)

private theorem block502 : excluded 502 602 := by
  exact sound 502 [2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 613, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 379, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19] (by decide +kernel)

private theorem block602 : excluded 602 702 := by
  exact sound 602 [2, 3, 2, 5, 2, 5, 2, 3, 2, 13, 2, 157, 2, 3, 2, 3, 2, 7, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 587, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 181, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3] (by decide +kernel)

private theorem block702 : excluded 702 802 := by
  exact sound 702 [2, 19, 2, 3, 2, 7, 2, 15583, 2, 3, 2, 23, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 17, 2, 17, 2, 3, 2, 11, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 139, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 6451, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 3, 2, 17, 2, 3] (by decide +kernel)

private theorem block802 : excluded 802 902 := by
  exact sound 802 [2, 11, 2, 5, 2, 3, 2, 3, 2, 23, 2, 3, 2, 5, 2, 19, 2, 3, 2, 3, 2, 293, 2, 3, 2, 3, 2, 7, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 41, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 127, 2, 3, 2, 3, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17] (by decide +kernel)

private theorem block902 : excluded 902 1002 := by
  exact sound 902 [2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 7, 2, 53, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 23, 2, 34513, 2, 3, 2, 5, 2, 5, 2, 3, 2, 7] (by decide +kernel)

private theorem block1002 : excluded 1002 1102 := by
  exact sound 1002 [2, 17, 2, 3, 2, 19, 2, 839, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 149, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 337, 2, 3, 2, 17, 2, 7, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 467, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 937, 2, 3, 2, 11, 2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 7, 2, 3] (by decide +kernel)

private theorem block1102 : excluded 1102 1202 := by
  exact sound 1102 [2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 7, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 3, 2, 107, 2, 3, 2, 13, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 11] (by decide +kernel)

private theorem block1202 : excluded 1202 1302 := by
  exact sound 1202 [2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 193, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 641, 2, 3, 2, 5, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 7, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 3, 2, 167, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3] (by decide +kernel)

private theorem block1302 : excluded 1302 1402 := by
  exact sound 1302 [2, 29, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 1499, 2, 3, 2, 5, 2, 5, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 37, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 55589, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 11, 2, 3] (by decide +kernel)

private theorem block1402 : excluded 1402 1502 := by
  exact sound 1402 [2, 23, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 131, 2, 3, 2, 3, 2, 4703, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 281, 2, 3, 2, 31, 2, 7, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 3677, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 31123, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19] (by decide +kernel)

private theorem block1502 : excluded 1502 1602 := by
  exact sound 1502 [2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 11, 2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2, 7, 2, 3, 2, 7, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 19, 2, 79, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 5, 2, 3, 2, 3] (by decide +kernel)

private theorem block1602 : excluded 1602 1628 := by
  exact sound 1602 [2, 7, 2, 3, 2, 3, 2, 43, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 857, 2, 3, 2, 5, 2, 5] (by decide +kernel)

private theorem allExcluded : excluded 2 1628 :=
  (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join block2 block102) block202) block302) block402) block502) block602) block702) block802) block902) block1002) block1102) block1202) block1302) block1402) block1502) block1602)

theorem inactive (i : ℕ) (hi : i < 256) :
    ¬ Nat.Prime (3733858922 - Nat.nth Nat.Prime (i+2)) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i+2)
  have hb : i + 2 < Nat.count Nat.Prime 1628 := lt_of_lt_of_le (by omega) enough
  exact allExcluded _ (Nat.Prime.two_le hp) (Nat.nth_lt_of_lt_count hb) hp

end AnfWitness

theorem Conjectures.Cuts.Refutef132721bf990ff019b755835 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let h := Nat.log 2 k
        let T := k^3
        let D := (Finset.range T).filter (fun i => Nat.Prime (n - Nat.nth Nat.Prime (i+2)))
        let V := Finset.range (3*h)
        ∀ C ⊆ V, C.card = h → ∀ B ⊆ C,
          ∃ S ⊆ V \ C, h < S.card ∧
            Odd (S.powerset.filter (fun U => (∑ j ∈ B ∪ U, (2:ℕ)^j) ∈ D)).card) := by
  classical
  intro claim
  have h := claim 31 (by decide) 3733858922 (by decide) (by decide)
    ⟨1866929461, by decide⟩
  let C : Finset ℕ := {8, 9, 10, 11}
  obtain ⟨S, hS, _, hodd⟩ := h C (by unfold C; decide) (by unfold C; decide)
    ∅ (Finset.empty_subset _)
  have hsub : Finset.range (3 * Nat.log 2 31) \ C ⊆ Finset.range 8 := by
    unfold C
    decide
  have bound : (∑ j ∈ Finset.range 8, (2:ℕ)^j) < 256 := by decide +kernel
  revert hodd
  rw [Finset.filter_false_of_mem]
  · simp
  · intro U hU hmem
    have hu := (Finset.mem_powerset.mp hU).trans (hS.trans hsub)
    have hle : (∑ j ∈ U, (2:ℕ)^j) ≤ ∑ j ∈ Finset.range 8, (2:ℕ)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)
    rw [Finset.empty_union] at hmem
    exact AnfWitness.inactive _ (hle.trans_lt bound) (Finset.mem_filter.mp hmem).2
