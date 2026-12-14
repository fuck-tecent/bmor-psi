import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Tuple

/-! The tuple domain is closed under coordinatewise divisors.
Both the original and the specialized coefficients increase on passing
to divisors. In the latter case some new summands may become admissible. -/

namespace FixedCluster
open Finset
variable {W R K : ℕ} {g : ℕ → ℝ}

theorem mem_tdom {d : Fin K → ℕ} : d ∈ tdom W R K ↔
    (∀ i, d i ∈ gDomain W R) ∧ Squarefree (tprod d) ∧ tprod d ≤ R := by
  rw [tdom, mem_filter, Fintype.mem_piFinset]

theorem tdom_coord_pos {d : Fin K → ℕ} (hd : d ∈ tdom W R K) (i : Fin K) : 0 < d i :=
  (mem_Icc.mp (mem_filter.mp ((mem_tdom.mp hd).1 i)).1).1

theorem tdom_of_dvd {d e : Fin K → ℕ} (hd : d ∈ tdom W R K)
    (he : ∀ i, e i ∣ d i) : e ∈ tdom W R K := by
  have hp := tdom_coord_pos hd
  obtain ⟨hd,hs,hR⟩ := mem_tdom.mp hd
  have hdiv : tprod e ∣ tprod d := prod_dvd_prod_of_dvd e d fun i _ => he i
  refine mem_tdom.mpr ⟨?_, Squarefree.squarefree_of_dvd hdiv hs,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hdiv).trans hR⟩
  intro i
  obtain ⟨hi,hsi,hci⟩ := mem_filter.mp (hd i)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (he i) (hp i),
    (Nat.le_of_dvd (hp i) (he i)).trans (mem_Icc.mp hi).2⟩,
    Squarefree.squarefree_of_dvd (he i) hsi, Nat.Coprime.of_dvd_left (he i) hci⟩

theorem y_nonneg (hg : ∀ n, 0 ≤ g n) (d : Fin K → ℕ) : 0 ≤ y g d :=
  prod_nonneg fun _ _ => hg _

theorem yj_nonneg (hg : ∀ n, 0 ≤ g n) (W R : ℕ) (j : Fin K) (d : Fin K → ℕ) :
    0 ≤ yj W R g j d := by
  unfold yj
  split
  · refine sum_nonneg fun i _ => ?_
    split
    · exact div_nonneg (y_nonneg hg _) (Nat.cast_nonneg _)
    · exact le_rfl
  · exact le_rfl

theorem y_anti (hg : ∀ n, 0 ≤ g n) (ha : Antitone g)
    {d e : Fin K → ℕ} (hd : d ∈ tdom W R K) (h : ∀ i, e i ∣ d i) : y g d ≤ y g e :=
  prod_le_prod₀ (fun _ _ => hg _) fun i _ => ha (Nat.le_of_dvd (tdom_coord_pos hd i) (h i))

theorem yj_anti (hg : ∀ n, 0 ≤ g n) (ha : Antitone g) (j : Fin K)
    {d e : Fin K → ℕ} (_hd : d ∈ tdom W R K) (h : ∀ i, e i ∣ d i) :
    yj W R g j d ≤ yj W R g j e := by
  by_cases hdj : d j = 1
  · have hej : e j = 1 := Nat.eq_one_of_dvd_one (hdj ▸ h j)
    rw [yj, ite_eq_left hdj, yj, ite_eq_left hej]
    refine sum_le_sum fun a _ => ?_
    have hu : ∀ i, Function.update e j a i ∣ Function.update d j a i := by
      intro i
      by_cases hi : i = j
      · simp [hi]
      · simpa only [Function.update_of_ne hi] using h i
    by_cases hd : Function.update d j a ∈ tdom W R K
    · rw [ite_eq_left hd, ite_eq_left (tdom_of_dvd hd hu)]
      exact div_le_div_of_nonneg_right (y_anti hg ha hd hu) (Nat.cast_nonneg _)
    · rw [ite_eq_right hd]
      split
      · exact div_nonneg (y_nonneg hg _) (Nat.cast_nonneg _)
      · exact le_rfl
  · rw [yj, ite_eq_right hdj]
    exact yj_nonneg hg W R j e

theorem yj_slot {d : Fin K → ℕ} {j : Fin K} (h : yj W R g j d ≠ 0) : d j = 1 := by
  by_contra hne
  exact h (ite_eq_right hne)

end FixedCluster
