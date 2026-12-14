import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.WeightF

open Finset ArithmeticFunction

namespace Slim

/-- Strip off the common divisor of a close pair. The first two coordinates
of the resulting triple have product dividing the original integer. -/
private theorem close_triples {s : ℕ} (hs : 0 < s) :
    closeCount s ≤ ∑ b ∈ s.divisors, ∑ d ∈ (s / b).divisors.filter (near b),
      (s / (b * d)).divisors.card := by
  let pairs := s.divisors.sigma fun b => s.divisors.filter (near b)
  let triples := s.divisors.sigma fun b =>
    ((s / b).divisors.filter (near b)).sigma fun d => (s / (b * d)).divisors
  suffices pairs.card ≤ triples.card by
    simpa only [pairs, triples, card_sigma, closeCount] using this
  apply card_le_card_of_surjOn (fun t => ⟨t.2.2 * t.1, t.2.2 * t.2.1⟩)
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy⟩ := mem_sigma.mp hxy
  obtain ⟨hy', hn⟩ := mem_filter.mp hy
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  have hxs : x ∣ s := Nat.dvd_of_mem_divisors hx
  have hys : y ∣ s := Nat.dvd_of_mem_divisors hy'
  let g := x.gcd y
  let b := x / g
  let d := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx0
  have hgx : g * b = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hgy : g * d = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hgs : g ∣ s := (Nat.gcd_dvd_left x y).trans hxs
  have hco : b.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  have hbd : b * d ∣ s / g := hco.mul_dvd_of_dvd_of_dvd
    ((Nat.dvd_div_iff_mul_dvd hgs).mpr (hgx ▸ hxs))
    ((Nat.dvd_div_iff_mul_dvd hgs).mpr (hgy ▸ hys))
  have hbdg : b * d * g ∣ s := by
    rw [mul_comm, ← Nat.dvd_div_iff_mul_dvd hgs]
    exact hbd
  have hbds : b * d ∣ s := dvd_trans (dvd_mul_right _ _) hbdg
  have hbs : b ∣ s := dvd_trans (dvd_mul_right _ _) hbds
  have hnear : near b d := by
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hg
      rw [hgx, mul_left_comm, hgy]
      exact hn.1
    · apply Nat.le_of_mul_le_mul_left _ hg
      rw [hgy, mul_left_comm, hgx]
      exact hn.2
  refine ⟨⟨b,d,g⟩, ?_, ?_⟩
  · simp only [triples, mem_coe, mem_sigma, mem_filter, Nat.mem_divisors]
    exact ⟨⟨hbs, hs.ne'⟩, ⟨⟨(Nat.dvd_div_iff_mul_dvd hbs).mpr hbds,
        Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hs hbs) (Nat.pos_of_dvd_of_pos hbs hs))⟩,
        hnear⟩, (Nat.dvd_div_iff_mul_dvd hbds).mpr hbdg,
        Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hs hbds) (Nat.pos_of_dvd_of_pos hbds hs))⟩
  · change (⟨g * b, g * d⟩ : Σ _ : ℕ, ℕ) = ⟨x, y⟩
    rw [hgx, hgy]

theorem close_le {s : ℕ} (hs : 0 < s) :
    (closeCount s : ℝ) ≤ 2 ^ cardFactors s * mass s := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (close_triples hs)
  simp only [Nat.cast_sum] at h
  refine le_trans h ?_
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hb0 := Nat.pos_of_mem_divisors hb
  have hd0 := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hbd0 := Nat.mul_pos hb0 hd0
  have hbd : b * d ∣ s := (Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hb)).mp
    (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
  have hu := Nat.div_pos (Nat.le_of_dvd hs hbd) hbd0
  refine (tau_le hu).trans ?_
  rw [← F_mul 1 hb0 hd0, F, one_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    ← pow_add, ← cardFactors_mul hu.ne' hbd0.ne', Nat.div_mul_cancel hbd]

theorem mass_nonneg (s : ℕ) : 0 ≤ mass s :=
  sum_nonneg fun b _ => sum_nonneg fun d _ => mul_nonneg (F_nonneg 1 b) (F_nonneg 1 d)

/-- Enlarge each divisor range to a common interval while retaining the
joint divisibility condition. -/
private theorem mass_enlarge {s Z : ℕ} (hs : 0 < s) (hz : s ≤ Z) :
    mass s ≤ ∑ b ∈ Icc 1 Z, ∑ d ∈ (Icc 1 Z).filter (near b),
      if b * d ∣ s then F 1 b * F 1 d else 0 := by
  have hpos (b d : ℕ) : 0 ≤ (if b * d ∣ s then F 1 b * F 1 d else 0) :=
    ite_nonneg (mul_nonneg (F_nonneg 1 b) (F_nonneg 1 d)) le_rfl
  have hsZ : s.divisors ⊆ Icc 1 Z := fun _ hb =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb,
      (Nat.le_of_dvd hs (Nat.dvd_of_mem_divisors hb)).trans hz⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsZ
    (fun b _ _ => sum_nonneg fun d _ => hpos b d))
  refine sum_le_sum fun b hb => ?_
  have hdiv {d : ℕ} (hd : d ∈ (s / b).divisors) : b * d ∣ s :=
    (Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hb)).mp (Nat.dvd_of_mem_divisors hd)
  have hsub : (s / b).divisors ⊆ Icc 1 Z := fun d hd =>
    hsZ (Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left d b) (hdiv hd), hs.ne'⟩)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter (near b) hsub)
    (fun d _ _ => hpos b d))
  apply le_of_eq
  exact sum_congr rfl fun d hd => (ite_eq_left (hdiv (mem_filter.mp hd).1)).symm

private theorem mass_fibre {S : Finset ℕ} {B E : ℝ} {Z : ℕ}
    (hB : 0 < B) (hE : 0 ≤ E) (hd : DivBound S B E Z) (f : ℕ → ℕ)
    (hf : ∀ u ∈ S, 0 < f u ∧ f u ∣ u ∧ f u ≤ Z)
    {b d : ℕ} (hb : 0 < b) (hd' : 0 < d) :
    (∑ u ∈ S, if b * d ∣ f u then F 1 b * F 1 d else 0) ≤
      B * (F 1 b / b * (F 1 d / d)) + E := by
  have hcount : ((S.filter (fun u => b * d ∣ f u)).card : ℝ) ≤ B / ((b * d : ℕ) : ℝ) + E := by
    by_cases hz : b * d ≤ Z
    · refine le_trans ?_ (hd _ (Nat.mul_pos hb hd') hz)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro u hu
      obtain ⟨hu, hr⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hu, hr.trans (hf u hu).2.1⟩
    · have hempty : (S.filter (fun u => b * d ∣ f u)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hu, hr⟩ := mem_filter.mp hu
        exact hz ((Nat.le_of_dvd (hf u hu).1 hr).trans (hf u hu).2.2)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount (mul_nonneg (F_nonneg 1 b) (F_nonneg 1 d))).trans ?_
  rw [Nat.cast_mul, add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [div_mul_div_comm]
    ring
  · exact mul_le_of_le_one_right hE
      ((mul_le_of_le_one_right (F_nonneg 1 b) (F_le_one 1 d)).trans (F_le_one 1 b))

/-- Average the joint divisibility condition over the sample. The error
budget allows one charge of size E for every point of the full square. -/
theorem mass_bound {S : Finset ℕ} {B E : ℝ} {Z : ℕ}
    (hB : 0 < B) (hE : 0 ≤ E) (he : E * (Z : ℝ)^2 ≤ B)
    (hd : DivBound S B E Z) (f : ℕ → ℕ)
    (hf : ∀ u ∈ S, 0 < f u ∧ f u ∣ u ∧ f u ≤ Z) :
    ∑ u ∈ S, mass (f u) ≤ B * ((∑ b ∈ Icc 1 Z, ∑ d ∈ (Icc 1 Z).filter (near b),
      F 1 b / b * (F 1 d / d)) + 1) := by
  refine (sum_le_sum fun u hu => mass_enlarge (hf u hu).1 (hf u hu).2.2).trans ?_
  rw [sum_comm, mul_add, mul_one, mul_sum]
  have hsq : (∑ _b ∈ Icc 1 Z, ∑ _d ∈ Icc 1 Z, E) ≤ B := by
    simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_trans (le_of_eq (by ring)) he
  refine le_trans ?_ (add_le_add le_rfl hsq)
  rw [← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  rw [sum_comm, mul_sum]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (filter_subset (near b) (Icc 1 Z)) (fun _ _ _ => hE)))
  rw [← sum_add_distrib]
  exact sum_le_sum fun d hd' => mass_fibre hB hE hd f hf (mem_Icc.mp hb).1
    (mem_Icc.mp (mem_filter.mp hd').1).1

end Slim
