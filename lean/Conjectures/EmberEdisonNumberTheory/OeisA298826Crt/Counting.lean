import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Formalized the complete-period divisibility count from the A298826 notes.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisA298826Crt

/-- The finite set of `j` with `1 ≤ j ≤ n`, `e ∣ j` and `f ∣ j + h`. -/
def solSet (e f h n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun j => e ∣ j ∧ f ∣ j + h

theorem mem_solSet {e f h n j : ℕ} :
    j ∈ solSet e f h n ↔ 1 ≤ j ∧ j ≤ n ∧ e ∣ j ∧ f ∣ j + h := by
  simp [solSet, and_assoc]

/-- The no-solution direction: a solution forces `gcd e f ∣ h`. -/
theorem gcd_dvd_of_sol {e f h j : ℕ} (hj : e ∣ j) (hjh : f ∣ j + h) : e.gcd f ∣ h := by
  have h1 : j ≡ 0 [MOD e.gcd f] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left e f).trans hj)
  have h2 : j + h ≡ 0 [MOD e.gcd f] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_right e f).trans hjh)
  have h3 : h ≡ 0 [MOD e.gcd f] := h1.add_left_cancel (by simpa using h2)
  exact Nat.modEq_zero_iff_dvd.mp h3

/-- If `gcd e f ∤ h`, there is no solution in `[1, n]`. -/
theorem solSet_eq_empty_of_not_dvd {e f h n : ℕ} (hh : ¬ e.gcd f ∣ h) :
    solSet e f h n = ∅ := by
  ext j
  rw [mem_solSet]
  constructor
  · intro hj
    exact absurd (gcd_dvd_of_sol hj.2.2.1 hj.2.2.2) hh
  · simp

/-- Any two solutions lie in the same residue class modulo `lcm e f`. -/
theorem sol_modEq_sol {e f h j₁ j₂ : ℕ} (h₁ : e ∣ j₁ ∧ f ∣ j₁ + h)
    (h₂ : e ∣ j₂ ∧ f ∣ j₂ + h) : j₁ ≡ j₂ [MOD Nat.lcm e f] := by
  apply Nat.mod_lcm
  · exact (Nat.modEq_zero_iff_dvd.mpr h₁.1).trans (Nat.modEq_zero_iff_dvd.mpr h₂.1).symm
  · exact Nat.ModEq.add_right_cancel' h
      ((Nat.modEq_zero_iff_dvd.mpr h₁.2).trans (Nat.modEq_zero_iff_dvd.mpr h₂.2).symm)

theorem add_mul_modEq (a L b : ℕ) : a + L * b ≡ a [MOD L] := by
  have h : L * b ≡ 0 [MOD L] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right L b)
  simpa using h.add_left a

/-- A residue `b` such that `f ∣ j + h` is equivalent to `j ≡ b [MOD f]`. -/
theorem exists_neg_residue (f h : ℕ) (hf : 0 < f) :
    ∃ b : ℕ, b + h ≡ 0 [MOD f] ∧ ∀ j : ℕ, f ∣ j + h ↔ j ≡ b [MOD f] := by
  have hb : (f - h % f) % f + h ≡ 0 [MOD f] := by
    have h1 : h ≡ h % f [MOD f] := (Nat.mod_modEq h f).symm
    have h2 : (f - h % f) % f + h ≡ (f - h % f) % f + h % f [MOD f] := h1.add_left _
    have h3 : (f - h % f) % f + h % f ≡ (f - h % f) + h % f [MOD f] :=
      (Nat.mod_modEq (f - h % f) f).add_right _
    have h4 : (f - h % f) + h % f = f := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt h hf))
    rw [h4] at h3
    exact h2.trans (h3.trans Nat.modulus_modEq_zero)
  refine ⟨(f - h % f) % f, hb, fun j => ?_⟩
  constructor
  · intro hj
    have hj' : j + h ≡ 0 [MOD f] := Nat.modEq_zero_iff_dvd.mpr hj
    exact Nat.ModEq.add_right_cancel' h (hj'.trans hb.symm)
  · intro hj
    exact Nat.modEq_zero_iff_dvd.mp ((hj.add_right h).trans hb)

/-- If `gcd e f ∣ h`, the solutions are exactly one residue class modulo `lcm e f`. -/
theorem exists_residue {e f h : ℕ} (he : 0 < e) (hf : 0 < f) (hh : e.gcd f ∣ h) :
    ∃ x : ℕ, x < Nat.lcm e f ∧ ∀ j : ℕ, (e ∣ j ∧ f ∣ j + h) ↔ j ≡ x [MOD Nat.lcm e f] := by
  obtain ⟨b, hb, hbiff⟩ := exists_neg_residue f h hf
  have hcompat : 0 ≡ b [MOD e.gcd f] := by
    have h1 : b + h ≡ 0 [MOD e.gcd f] := hb.of_dvd (Nat.gcd_dvd_right e f)
    have h2 : h ≡ 0 [MOD e.gcd f] := Nat.modEq_zero_iff_dvd.mpr hh
    simpa using h1.symm.trans (h2.add_left b)
  let c := Nat.chineseRemainder' hcompat
  have hxe := c.property.1
  have hxf := c.property.2
  have hxlt : c.val < Nat.lcm e f := Nat.chineseRemainder'_lt_lcm hcompat he.ne' hf.ne'
  refine ⟨c.val, hxlt, fun j => ?_⟩
  constructor
  · rintro ⟨hj, hjh⟩
    have hje : j ≡ 0 [MOD e] := Nat.modEq_zero_iff_dvd.mpr hj
    have hjf : j ≡ b [MOD f] := (hbiff j).mp hjh
    exact Nat.mod_lcm (hje.trans hxe.symm) (hjf.trans hxf.symm)
  · intro hj
    have hje : j ≡ 0 [MOD e] := (hj.of_dvd (Nat.dvd_lcm_left e f)).trans hxe
    have hjf : j ≡ b [MOD f] := (hj.of_dvd (Nat.dvd_lcm_right e f)).trans hxf
    exact ⟨Nat.modEq_zero_iff_dvd.mp hje, (hbiff j).mpr hjf⟩

/-- If `gcd e f ∣ h`, a solution exists. -/
theorem exists_sol {e f h : ℕ} (he : 0 < e) (hf : 0 < f) (hh : e.gcd f ∣ h) :
    ∃ j : ℕ, e ∣ j ∧ f ∣ j + h := by
  obtain ⟨x, _, hx⟩ := exists_residue he hf hh
  exact ⟨x, (hx x).mpr (Nat.ModEq.refl x)⟩

/-- The representative in `[1, L]` of the class of `x` modulo `L`. -/
def rep (L x : ℕ) : ℕ := if x % L = 0 then L else x % L

theorem rep_pos (L x : ℕ) (hL : 0 < L) : 1 ≤ rep L x := by
  unfold rep
  split_ifs with h
  · exact hL
  · exact Nat.pos_of_ne_zero h

theorem rep_le (L x : ℕ) (hL : 0 < L) : rep L x ≤ L := by
  unfold rep
  split_ifs with h
  · exact le_rfl
  · exact le_of_lt (Nat.mod_lt x hL)

theorem rep_modEq (L x : ℕ) : rep L x ≡ x [MOD L] := by
  unfold rep
  split_ifs with h
  · have hx : x ≡ 0 [MOD L] := by
      rw [Nat.ModEq, Nat.zero_mod]
      exact h
    exact Nat.modulus_modEq_zero.trans hx.symm
  · exact Nat.mod_modEq x L

/-- Rectangle parametrization: in `[1, n]`, the class of `x` modulo `L` consists of
the numbers `rep L x + L * k` with `k < n / L`, when `L ∣ n`. -/
theorem mem_filter_Icc_modEq {L x n j : ℕ} (hL : 0 < L) (hLn : L ∣ n) :
    j ∈ (Finset.Icc 1 n).filter (fun j => j ≡ x [MOD L]) ↔
      ∃ k < n / L, rep L x + L * k = j := by
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hj1, hjn⟩, hjx⟩
    have hmod : j % L = x % L := by simpa [Nat.ModEq] using hjx
    have hcj : rep L x ≤ j := by
      unfold rep
      split_ifs with h0
      · have hj0 : j % L = 0 := hmod.trans h0
        by_contra hlt
        have hjmod : j % L = j := Nat.mod_eq_of_lt (lt_of_not_ge hlt)
        omega
      · rw [← hmod]
        exact Nat.mod_le j L
    have hcj_modEq : rep L x ≡ j [MOD L] := (rep_modEq L x).trans hjx.symm
    have hdvd : L ∣ j - rep L x := (Nat.modEq_iff_dvd' hcj).mp hcj_modEq
    have hk_eq : L * ((j - rep L x) / L) = j - rep L x :=
      (Nat.mul_comm L _).trans (Nat.div_mul_cancel hdvd)
    have hn : n = L * (n / L) := ((Nat.mul_comm L (n / L)).trans (Nat.div_mul_cancel hLn)).symm
    refine ⟨(j - rep L x) / L, ?_, ?_⟩
    · have hm : j - rep L x < L * (n / L) :=
        lt_of_lt_of_le (by have := rep_pos L x hL; omega) (hjn.trans hn.le)
      have hm' : (j - rep L x) / L * L < (n / L) * L := by
        calc (j - rep L x) / L * L = j - rep L x := Nat.div_mul_cancel hdvd
          _ < L * (n / L) := hm
          _ = (n / L) * L := Nat.mul_comm L (n / L)
      exact Nat.lt_of_mul_lt_mul_right hm'
    · exact ((Nat.sub_eq_iff_eq_add' hcj).mp hk_eq.symm).symm
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact le_trans (rep_pos L x hL) (Nat.le_add_right (rep L x) (L * k))
    · calc rep L x + L * k = L * k + rep L x := Nat.add_comm _ _
        _ ≤ L * k + L := Nat.add_le_add_left (rep_le L x hL) (L * k)
        _ = L * (k + 1) := (Nat.mul_succ L k).symm
        _ ≤ L * (n / L) := by
            apply Nat.mul_le_mul_left
            exact Nat.succ_le_of_lt hk
        _ = n := (Nat.mul_comm L (n / L)).trans (Nat.div_mul_cancel hLn)
    · exact (add_mul_modEq (rep L x) L k).trans (rep_modEq L x)

theorem filter_Icc_modEq_eq_image {L x n : ℕ} (hL : 0 < L) (hLn : L ∣ n) :
    (Finset.Icc 1 n).filter (fun j => j ≡ x [MOD L]) =
      (Finset.range (n / L)).image (fun k => rep L x + L * k) := by
  ext j
  rw [mem_filter_Icc_modEq hL hLn]
  simp [Finset.mem_image]

/-- In `[1, n]`, every residue class modulo `L` occurs `n / L` times when `L ∣ n`. -/
theorem card_filter_modEq_Icc {L x n : ℕ} (hL : 0 < L) (hLn : L ∣ n) :
    ((Finset.Icc 1 n).filter (fun j => j ≡ x [MOD L])).card = n / L := by
  have hcard : (Finset.range (n / L)).card =
      ((Finset.Icc 1 n).filter (fun j => j ≡ x [MOD L])).card := by
    refine Finset.card_bij (fun k _ => rep L x + L * k) ?_ ?_ ?_
    · intro k hk
      rw [mem_filter_Icc_modEq hL hLn]
      exact ⟨k, Finset.mem_range.mp hk, rfl⟩
    · intro k₁ _ k₂ _ hk
      exact Nat.mul_left_cancel hL (Nat.add_left_cancel hk)
    · intro j hj
      rw [mem_filter_Icc_modEq hL hLn] at hj
      obtain ⟨k, hk, hkj⟩ := hj
      exact ⟨k, Finset.mem_range.mpr hk, hkj⟩
  rw [Finset.card_range] at hcard
  exact hcard.symm

theorem solSet_eq_filter_modEq {e f h x : ℕ}
    (hx : ∀ j : ℕ, (e ∣ j ∧ f ∣ j + h) ↔ j ≡ x [MOD Nat.lcm e f]) (n : ℕ) :
    solSet e f h n = (Finset.Icc 1 n).filter fun j => j ≡ x [MOD Nat.lcm e f] := by
  ext j
  simp [mem_solSet, hx, and_assoc]

/-- Rectangle parametrization of the solution set when `gcd e f ∣ h` and `lcm e f ∣ n`. -/
theorem solSet_eq_image_range {e f h n : ℕ} (he : 0 < e) (hf : 0 < f) (hh : e.gcd f ∣ h)
    (hdvd : Nat.lcm e f ∣ n) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ Nat.lcm e f ∧
      solSet e f h n = (Finset.range (n / Nat.lcm e f)).image fun k => c + Nat.lcm e f * k := by
  obtain ⟨x, _, hx⟩ := exists_residue he hf hh
  have hL : 0 < Nat.lcm e f := Nat.pos_of_ne_zero (Nat.lcm_ne_zero he.ne' hf.ne')
  refine ⟨rep (Nat.lcm e f) x, rep_pos (Nat.lcm e f) x hL, rep_le (Nat.lcm e f) x hL, ?_⟩
  rw [solSet_eq_filter_modEq hx n, filter_Icc_modEq_eq_image hL hdvd]

/-- Exact count for an arbitrary shift `h`. -/
theorem card_solSet (e f h n : ℕ) (he : 0 < e) (hf : 0 < f) (hdvd : Nat.lcm e f ∣ n) :
    (solSet e f h n).card = if e.gcd f ∣ h then n / Nat.lcm e f else 0 := by
  split_ifs with hh
  · obtain ⟨x, _, hx⟩ := exists_residue he hf hh
    have hL : 0 < Nat.lcm e f := Nat.pos_of_ne_zero (Nat.lcm_ne_zero he.ne' hf.ne')
    rw [solSet_eq_filter_modEq hx n]
    exact card_filter_modEq_Icc hL hdvd
  · rw [solSet_eq_empty_of_not_dvd hh]
    simp

/-- Multiplicative form of the count in the solvable case. -/
theorem card_solSet_mul_lcm (e f h n : ℕ) (he : 0 < e) (hf : 0 < f) (hh : e.gcd f ∣ h)
    (hdvd : Nat.lcm e f ∣ n) :
    (solSet e f h n).card * Nat.lcm e f = n := by
  rw [card_solSet e f h n he hf hdvd, if_pos hh]
  exact Nat.div_mul_cancel hdvd

/-- The A298826 case: the shift is `h = 2`. -/
theorem card_solSet_two (e f n : ℕ) (he : 0 < e) (hf : 0 < f) (hdvd : Nat.lcm e f ∣ n) :
    (solSet e f 2 n).card = if e.gcd f ∣ 2 then n / Nat.lcm e f else 0 :=
  card_solSet e f 2 n he hf hdvd

end Conjectures.EmberEdisonNumberTheory.OeisA298826Crt
