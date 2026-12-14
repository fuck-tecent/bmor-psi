import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation,
lines 14993–15090 and 15462–15583.
-/

namespace CU

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section

/-- Split the shifted sum by the exact gcd of the input and the shift.
The inclusive cutoff scales by floor division, independently of the shift. -/
lemma gcd_split_liouville_sum (D T : ℕ) (hD : 1 ≤ D)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ g, g ∣ D → ∀ v, P (g * v) ↔ P v)
    (hQ : ∀ g, g ∣ D → ∀ v, Q (g * v) ↔ Q v) :
    (∑ n ∈ (Ioo 0 (T + 1)).filter (fun n => P (n - D) ∧ Q n),
      (liouville n : ℝ) * (liouville (n - D) : ℝ)) =
    ∑ g ∈ D.divisors,
      ∑ n' ∈ (Ioo 0 (T / g + 1)).filter (fun n' => n'.Coprime (D / g) ∧ P (n' - D / g) ∧ Q n'),
        (liouville n' : ℝ) * (liouville (n' - D / g) : ℝ) := by
  let S_rhs : Finset (ℕ × ℕ) := D.divisors.biUnion fun g =>
    ((Ioo 0 (T / g + 1)).filter (fun n' => n'.Coprime (D / g) ∧ P (n' - D / g) ∧ Q n')).image fun n' => (g, n')
  have hdisj : Set.PairwiseDisjoint (D.divisors : Set ℕ)
      (fun g => ((Ioo 0 (T / g + 1)).filter (fun n' => n'.Coprime (D / g) ∧ P (n' - D / g) ∧ Q n')).image fun n' => (g, n')) := by
    intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
    rcases mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases mem_image.mp h2 with ⟨_, _, h⟩
    injection h with hg _; exact hne hg.symm
  have hrhs_eq :
      (∑ g ∈ D.divisors,
        ∑ n' ∈ (Ioo 0 (T / g + 1)).filter (fun n' => n'.Coprime (D / g) ∧ P (n' - D / g) ∧ Q n'),
          (liouville n' : ℝ) * (liouville (n' - D / g) : ℝ)) =
      ∑ x ∈ S_rhs,
        (liouville x.2 : ℝ) * (liouville (x.2 - D / x.1) : ℝ) := by
    dsimp only [S_rhs]; rw [Finset.sum_biUnion hdisj]
    refine sum_congr rfl fun g _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
  rw [hrhs_eq]
  refine Finset.sum_nbij' (fun n => (Nat.gcd n D, n / Nat.gcd n D)) (fun x => x.1 * x.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rcases mem_filter.mp hn with ⟨hI, hPn, hQn⟩
    rcases mem_Ioo.mp hI with ⟨hn0, hnT⟩
    set g := Nat.gcd n D
    have hgD : g ∣ D := Nat.gcd_dvd_right n D
    have hgn : g ∣ n := Nat.gcd_dvd_left n D
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n (by omega)
    have hDg : g * (D / g) = D := Nat.mul_div_cancel' hgD
    have hng : g * (n / g) = n := Nat.mul_div_cancel' hgn
    have hsub : n - D = g * (n / g - D / g) := by rw [Nat.mul_sub_left_distrib, hDg, hng]
    have hlt : n / g < T / g + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hnT))
    have hpos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn0 hgn) hg_pos
    have hcop : (n / g).Coprime (D / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hP' : P (n / g - D / g) := (hP g hgD _).mp (hsub ▸ hPn)
    have hQ' : Q (n / g) := (hQ g hgD (n / g)).mp (hng.symm ▸ hQn)
    dsimp only [S_rhs]
    exact mem_biUnion.mpr ⟨g, Nat.mem_divisors.mpr ⟨hgD, by omega⟩,
      mem_image.mpr ⟨n / g, mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpos, hlt⟩, hcop, hP', hQ'⟩, rfl⟩⟩
  · intro x hx
    dsimp only [S_rhs] at hx
    rcases mem_biUnion.mp hx with ⟨g, hg, hx1⟩
    rcases mem_image.mp hx1 with ⟨n', hn', rfl⟩
    have hgD : g ∣ D := (Nat.mem_divisors.mp hg).1
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgD (by omega)
    rcases mem_filter.mp hn' with ⟨hI, _, hP', hQ'⟩
    rcases mem_Ioo.mp hI with ⟨hn'0, hn'lt⟩
    have hDg : g * (D / g) = D := Nat.mul_div_cancel' hgD
    have hsub : g * n' - D = g * (n' - D / g) := by rw [Nat.mul_sub_left_distrib, hDg]
    have hle : g * n' ≤ T := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hg_pos).mp (Nat.le_of_lt_succ hn'lt)
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨Nat.mul_pos hg_pos hn'0, Nat.lt_succ_of_le hle⟩,
      hsub.symm ▸ (hP g hgD _).mpr hP', (hQ g hgD _).mpr hQ'⟩
  · intro n _
    have hgn : Nat.gcd n D ∣ n := Nat.gcd_dvd_left n D
    exact Nat.mul_div_cancel' hgn
  · intro x hx
    dsimp only [S_rhs] at hx
    rcases mem_biUnion.mp hx with ⟨g, hg, hx1⟩
    rcases mem_image.mp hx1 with ⟨n', hn', rfl⟩
    have hgD : g ∣ D := (Nat.mem_divisors.mp hg).1
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgD (by omega)
    have hcop : n'.Coprime (D / g) := (mem_filter.mp hn').2.1
    have hgcd : Nat.gcd (g * n') D = g := by
      have hDg : g * (D / g) = D := Nat.mul_div_cancel' hgD
      rw [← hDg, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    exact Prod.ext hgcd (by rw [hgcd, Nat.mul_div_cancel_left n' hg_pos])
  · intro n _
    set g := Nat.gcd n D
    have hgD : g ∣ D := Nat.gcd_dvd_right n D
    have hgn : g ∣ n := Nat.gcd_dvd_left n D
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n (by omega)
    have hDg : g * (D / g) = D := Nat.mul_div_cancel' hgD
    have hng : g * (n / g) = n := Nat.mul_div_cancel' hgn
    have hsub : n - D = g * (n / g - D / g) := by rw [Nat.mul_sub_left_distrib, hDg, hng]
    have hlg_sq : (liouville g : ℝ) * (liouville g : ℝ) = 1 := by
      rw [liouville_apply hg_pos.ne']
      push_cast; rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hlhs_rw : (liouville n : ℝ) * (liouville (n - D) : ℝ) =
        (liouville (g * (n / g)) : ℝ) * (liouville (g * (n / g - D / g)) : ℝ) := by
      rw [hng, ← hsub]
    rw [hlhs_rw]
    rw [liouville_apply_mul, liouville_apply_mul]
    push_cast
    calc ((liouville g : ℝ) * (liouville (n / g) : ℝ)) *
          ((liouville g : ℝ) * (liouville (n / g - D / g) : ℝ))
        = ((liouville g : ℝ) * (liouville g : ℝ)) *
          ((liouville (n / g) : ℝ) * (liouville (n / g - D / g) : ℝ)) := by ring
      _ = _ := by rw [hlg_sq, one_mul]

/-- Transfer the rough-part estimate by reversing its bounded test function
on the interval. The shift is unrestricted. -/
lemma excise_non_sqfree_rough_bound {X h z : ℕ} (hz : 4 ≤ z)
    (S : Finset ℕ) (hS : S ⊆ Ioo 0 X) (F : ℕ → ℝ) (hF : ∀ v, |F v| ≤ 1) :
    |(∑ n' ∈ S, (liouville n' : ℝ) * F (n' - h)) -
     (∑ n' ∈ S, (liouville (ChowlaCore.smoothPart z n') : ℝ) *
       (moebius (ChowlaCore.roughPart z n') : ℝ) * F (n' - h))| ≤
    2 * (X : ℝ) / (z : ℝ) := by
  have he := ChowlaLiouvilleTop.excise_non_sqfree_rough_bound hz S hS
    (fun v => F (X - v - h)) (fun _ => hF _)
  have hsum (f : ℕ → ℝ) :
      (∑ n' ∈ S, f n' * F (n' - h)) = ∑ n' ∈ S, f n' * F (X - (X - n') - h) := by
    refine sum_congr rfl fun n' hn' => ?_
    rw [Nat.sub_sub_self (mem_Ioo.mp (hS hn')).2.le]
  rw [hsum (fun n' => (liouville n' : ℝ)),
    hsum (fun n' => (liouville (ChowlaCore.smoothPart z n') : ℝ) *
      (moebius (ChowlaCore.roughPart z n') : ℝ))]
  exact he

end
end CU
