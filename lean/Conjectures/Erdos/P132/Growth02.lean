import Mathlib
import Conjectures.Erdos.P132.Growth01
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

section

namespace OMA.Local132ConvexLayers
open Filter
open scoped Classical Topology
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

lemma dist_sq_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma pt_eq_of_coords {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma multiplicity_pos {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) :
    1 ≤ pairMultiplicity A d := by
  obtain ⟨⟨x, y⟩, hxy, hdist⟩ := Finset.mem_image.mp hd
  have hm := Finset.mem_offDiag.mp hxy
  have hyx : (y, x) ∈ A.offDiag :=
    Finset.mem_offDiag.mpr ⟨hm.2.1, hm.1, hm.2.2.symm⟩
  have hdistinct : (x, y) ≠ (y, x) := fun h => hm.2.2 (congrArg Prod.fst h)
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have hfirst : (x, y) ∈ F := Finset.mem_filter.mpr ⟨hxy, hdist⟩
  have hsecond : (y, x) ∈ F :=
    Finset.mem_filter.mpr ⟨hyx, (dist_comm y x).trans hdist⟩
  have hcard : 1 < F.card := Finset.one_lt_card.mpr ⟨_, hfirst, _, hsecond, hdistinct⟩
  change 1 ≤ F.card / 2
  omega

lemma dist_pos_of_mem_image {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) : 0 < d := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
  exact dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2

lemma distinct_lt_half_add_rare (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : 2 ≤ A.card) :
    (A.offDiag.image (fun p => dist p.1 p.2)).card < A.card / 2 + (rareDistances A).card := by
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p => dist p.1 p.2
  let D := A.offDiag.image f
  let B := D \ rareDistances A
  have hrare : rareDistances A ⊆ D := Finset.filter_subset _ _
  have hheavy (d : ℝ) (hd : d ∈ B) :
      2 * (A.card + 1) ≤ (A.offDiag.filter (fun p => f p = d)).card := by
    have hd' := Finset.mem_sdiff.mp hd
    have hpos := multiplicity_pos hd'.1
    have hlarge : A.card < pairMultiplicity A d := by
      by_contra! hsmall
      exact hd'.2 (Finset.mem_filter.mpr ⟨hd'.1, hpos, hsmall⟩)
    change A.card < (A.offDiag.filter (fun p => f p = d)).card / 2 at hlarge
    omega
  have hpairs : B.card * (2 * (A.card + 1)) ≤ A.card * (A.card - 1) := by
    calc
      B.card * (2 * (A.card + 1)) = ∑ _d ∈ B, 2 * (A.card + 1) := by simp
      _ ≤ ∑ d ∈ B, (A.offDiag.filter (fun p => f p = d)).card :=
        Finset.sum_le_sum fun d hd => hheavy d hd
      _ = (A.offDiag.filter (fun p => f p ∈ B)).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ A.offDiag.card := Finset.card_filter_le _ _
      _ = A.card * (A.card - 1) := by
        simp [Finset.offDiag_card, Nat.mul_sub_left_distrib]
  have hB : B.card < A.card / 2 := by
    by_contra! hlarge
    have hwidth : A.card - 1 ≤ B.card * 2 := by omega
    have hlt : A.card * (A.card - 1) < (A.card - 1) * (A.card + 1) := by
      rw [mul_comm (A.card - 1)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
    have hle := Nat.mul_le_mul_right (A.card + 1) hwidth
    rw [Nat.mul_assoc] at hle
    exact (not_le_of_gt hlt) (hle.trans hpairs)
  have hsplit : B.card + (rareDistances A).card = D.card :=
    Finset.card_sdiff_add_card_eq_card hrare
  change D.card < A.card / 2 + _
  omega

lemma card_circle_inter_le_two (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) (r₁ r₂ : ℝ) :
    (S.filter (fun x => dist x p = r₁ ∧ dist x q = r₂)).card ≤ 2 := by
  by_contra hgt
  have h2lt : 2 < (S.filter (fun x => dist x p = r₁ ∧ dist x q = r₂)).card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h2lt
  have hxp := (Finset.mem_filter.mp hx).2.1
  have hxq := (Finset.mem_filter.mp hx).2.2
  have hyp := (Finset.mem_filter.mp hy).2.1
  have hyq := (Finset.mem_filter.mp hy).2.2
  have hzp := (Finset.mem_filter.mp hz).2.1
  have hzq := (Finset.mem_filter.mp hz).2.2
  have hxp2 : (x.ofLp 0 - p.ofLp 0) ^ 2 + (x.ofLp 1 - p.ofLp 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hxp]
  have hxq2 : (x.ofLp 0 - q.ofLp 0) ^ 2 + (x.ofLp 1 - q.ofLp 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hxq]
  have hyp2 : (y.ofLp 0 - p.ofLp 0) ^ 2 + (y.ofLp 1 - p.ofLp 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hyp]
  have hyq2 : (y.ofLp 0 - q.ofLp 0) ^ 2 + (y.ofLp 1 - q.ofLp 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hyq]
  have hzp2 : (z.ofLp 0 - p.ofLp 0) ^ 2 + (z.ofLp 1 - p.ofLp 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hzp]
  have hzq2 : (z.ofLp 0 - q.ofLp 0) ^ 2 + (z.ofLp 1 - q.ofLp 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hzq]
  set dx := q.ofLp 0 - p.ofLp 0
  set dy := q.ofLp 1 - p.ofLp 1
  set a := y.ofLp 0 - x.ofLp 0
  set b := y.ofLp 1 - x.ofLp 1
  set c := z.ofLp 0 - x.ofLp 0
  set d := z.ofLp 1 - x.ofLp 1
  have hdpq : 0 < dx ^ 2 + dy ^ 2 := by
    have hne : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hpq (pt_eq_of_coords (by linarith only [h0.1]) (by linarith only [h0.2]))
    rcases hne with h0 | h1 <;> positivity
  have hab : 0 < a ^ 2 + b ^ 2 := by
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hxy (pt_eq_of_coords (by linarith only [h0.1]) (by linarith only [h0.2]))
    rcases hne with h0 | h1 <;> positivity
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    have hne : c ≠ 0 ∨ d ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hxz (pt_eq_of_coords (by linarith only [h0.1]) (by linarith only [h0.2]))
    rcases hne with h0 | h1 <;> positivity
  have horth1 : dx * a + dy * b = 0 := by
    linear_combination (hyp2 - hxp2 - hyq2 + hxq2) / 2
  have horth2 : dx * c + dy * d = 0 := by
    linear_combination (hzp2 - hxp2 - hzq2 + hxq2) / 2
  have hdet : a * d - b * c = 0 := by
    have h1 : dx * (a * d - b * c) = 0 := by linear_combination d * horth1 - b * horth2
    have h2 : dy * (a * d - b * c) = 0 := by linear_combination -c * horth1 + a * horth2
    have h3 : (dx ^ 2 + dy ^ 2) * (a * d - b * c) = 0 := by linear_combination dx * h1 + dy * h2
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hdpq)
  have hcirc1 : a ^ 2 + b ^ 2 + 2 * (x.ofLp 0 - p.ofLp 0) * a + 2 * (x.ofLp 1 - p.ofLp 1) * b = 0 := by
    linear_combination hyp2 - hxp2
  have hcirc2 : c ^ 2 + d ^ 2 + 2 * (x.ofLp 0 - p.ofLp 0) * c + 2 * (x.ofLp 1 - p.ofLp 1) * d = 0 := by
    linear_combination hzp2 - hxp2
  have heqA : (a - c) * (a * c + b * d) = 0 := by
    linear_combination c * hcirc1 - a * hcirc2 +
      (2 * (x.ofLp 1 - p.ofLp 1) + b + d) * hdet
  have heqB : (b - d) * (a * c + b * d) = 0 := by
    linear_combination d * hcirc1 - b * hcirc2 -
      (2 * (x.ofLp 0 - p.ofLp 0) + a + c) * hdet
  have hdot_sq : (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    linear_combination -(a * d - b * c) * hdet
  have hdot_ne : a * c + b * d ≠ 0 := by
    intro h0
    have hpos : 0 < (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := mul_pos hab hcd
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hdot_sq
    linarith only [hdot_sq, hpos]
  have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp heqA).resolve_right hdot_ne)
  have hbd : b = d := sub_eq_zero.mp ((mul_eq_zero.mp heqB).resolve_right hdot_ne)
  exact hyz (pt_eq_of_coords (by linarith only [hac]) (by linarith only [hbd]))

lemma card_sub_two_le_two_mul_sq (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : 2 ≤ A.card) :
    A.card - 2 ≤ 2 * (A.offDiag.image (fun p => dist p.1 p.2)).card ^ 2 := by
  have h1lt : 1 < A.card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1lt
  let D := A.offDiag.image (fun r => dist r.1 r.2)
  let R := (A.erase p).erase q
  let g : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x => (dist x p, dist x q)
  have hRcard : R.card = A.card - 2 := by
    have hq' : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp]
    omega
  have hImgSub : R.image g ⊆ D ×ˢ D := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
    have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
    have hxp : x ≠ p := hx'.1
    have hxA : x ∈ A := hx'.2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(x, p), Finset.mem_offDiag.mpr ⟨hxA, hp, hxp⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(x, q), Finset.mem_offDiag.mpr ⟨hxA, hq, hxq⟩, rfl⟩
  have hFiber : ∀ b ∈ R.image g, (R.filter (fun x => g x = b)).card ≤ 2 := by
    intro ⟨r₁, r₂⟩ _
    have hsub : R.filter (fun x => g x = (r₁, r₂)) ⊆
        R.filter (fun x => dist x p = r₁ ∧ dist x q = r₂) := by
      intro x hx
      have hm := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hm.1, Prod.mk.inj hm.2⟩
    exact (Finset.card_le_card hsub).trans (card_circle_inter_le_two R p q hpq r₁ r₂)
  have hstep := Finset.card_le_mul_card_image R 2 hFiber
  have himg : (R.image g).card ≤ D.card ^ 2 := by
    calc (R.image g).card ≤ (D ×ˢ D).card := Finset.card_le_card hImgSub
      _ = D.card * D.card := Finset.card_product D D
      _ = D.card ^ 2 := by ring
  rw [hRcard] at hstep
  exact hstep.trans (Nat.mul_le_mul_left 2 himg)

lemma three_neighbor_gt {v a₁ a₂ a₃ w : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (ha₁ : dist a₁ v = r) (ha₂ : dist a₂ v = r) (ha₃ : dist a₃ v = r)
    (hw : dist w a₂ = r) (hwv : w ≠ v)
    (hdet₁ : (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0)
    (hdet₃ : 0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) :
    r < dist w a₁ ∨ r < dist w a₃ := by
  set e0 := a₂.ofLp 0 - v.ofLp 0
  set e1 := a₂.ofLp 1 - v.ofLp 1
  set z10 := a₁.ofLp 0 - v.ofLp 0
  set z11 := a₁.ofLp 1 - v.ofLp 1
  set z30 := a₃.ofLp 0 - v.ofLp 0
  set z31 := a₃.ofLp 1 - v.ofLp 1
  set u0 := w.ofLp 0 - a₂.ofLp 0
  set u1 := w.ofLp 1 - a₂.ofLp 1
  have he2 : e0 ^ 2 + e1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₂]
  have hz12 : z10 ^ 2 + z11 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₁]
  have hz32 : z30 ^ 2 + z31 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₃]
  have hu2 : u0 ^ 2 + u1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, hw]
  have hwv_pos : 0 < (e0 + u0) ^ 2 + (e1 + u1) ^ 2 := by
    have h : (e0 + u0) ^ 2 + (e1 + u1) ^ 2 = dist w v ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [h]
    exact sq_pos_of_pos (dist_pos.mpr hwv)
  have hru_pos : 0 < r ^ 2 + (e0 * u0 + e1 * u1) := by
    have hexp : (e0 + u0) ^ 2 + (e1 + u1) ^ 2 = 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) := by
      linear_combination he2 + hu2
    linarith only [hwv_pos, hexp]
  have hz1_pos : 0 < r ^ 2 - (e0 * z10 + e1 * z11) := by
    have hexp : (e0 - z10) ^ 2 + (e1 - z11) ^ 2 = 2 * (r ^ 2 - (e0 * z10 + e1 * z11)) := by
      linear_combination he2 + hz12
    have hne : 0 < (e0 - z10) ^ 2 + (e1 - z11) ^ 2 := by
      have h0 : ¬ (e0 = z10 ∧ e1 = z11) := by
        rintro ⟨hx, hy⟩
        have hzero : e0 * z11 - e1 * z10 = 0 := by rw [hx, hy]; ring
        linarith only [hdet₁, hzero]
      by_cases hx : e0 = z10
      · have hy : e1 ≠ z11 := fun h => h0 ⟨hx, h⟩
        have hpos : 0 < (e1 - z11) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
        have hnn : 0 ≤ (e0 - z10) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
      · have hpos : 0 < (e0 - z10) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
        have hnn : 0 ≤ (e1 - z11) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
    linarith only [hne, hexp]
  have hz3_pos : 0 < r ^ 2 - (e0 * z30 + e1 * z31) := by
    have hexp : (e0 - z30) ^ 2 + (e1 - z31) ^ 2 = 2 * (r ^ 2 - (e0 * z30 + e1 * z31)) := by
      linear_combination he2 + hz32
    have hne : 0 < (e0 - z30) ^ 2 + (e1 - z31) ^ 2 := by
      have h0 : ¬ (e0 = z30 ∧ e1 = z31) := by
        rintro ⟨hx, hy⟩
        have hzero : e0 * z31 - e1 * z30 = 0 := by rw [hx, hy]; ring
        linarith only [hdet₃, hzero]
      by_cases hx : e0 = z30
      · have hy : e1 ≠ z31 := fun h => h0 ⟨hx, h⟩
        have hpos : 0 < (e1 - z31) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
        have hnn : 0 ≤ (e0 - z30) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
      · have hpos : 0 < (e0 - z30) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
        have hnn : 0 ≤ (e1 - z31) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
    linarith only [hne, hexp]
  have hid1 : r ^ 2 * (dist w a₁ ^ 2 - r ^ 2) =
      2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z10 + e1 * z11)) -
      2 * (e0 * z11 - e1 * z10) * (e0 * u1 - e1 * u0) := by
    have hdw1 : dist w a₁ ^ 2 = (e0 - z10 + u0) ^ 2 + (e1 - z11 + u1) ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [hdw1]
    linear_combination
      (r ^ 2 + 2 * (z10 * u0 + z11 * u1)) * he2 + r ^ 2 * hz12 + r ^ 2 * hu2
  have hid3 : r ^ 2 * (dist w a₃ ^ 2 - r ^ 2) =
      2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z30 + e1 * z31)) -
      2 * (e0 * z31 - e1 * z30) * (e0 * u1 - e1 * u0) := by
    have hdw3 : dist w a₃ ^ 2 = (e0 - z30 + u0) ^ 2 + (e1 - z31 + u1) ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [hdw3]
    linear_combination
      (r ^ 2 + 2 * (z30 * u0 + z31 * u1)) * he2 + r ^ 2 * hz32 + r ^ 2 * hu2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  by_cases hsign : 0 ≤ e0 * u1 - e1 * u0
  · left
    have hgt : 0 < r ^ 2 * (dist w a₁ ^ 2 - r ^ 2) := by
      rw [hid1]
      have hterm1 : 0 < 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z10 + e1 * z11)) := by
        positivity
      have hterm2 : 0 ≤ -(2 * (e0 * z11 - e1 * z10) * (e0 * u1 - e1 * u0)) := by
        nlinarith only [hdet₁, hsign]
      linarith only [hterm1, hterm2]
    have hsq : r ^ 2 < dist w a₁ ^ 2 := by nlinarith only [hr2, hgt]
    nlinarith only [hr, hsq, dist_nonneg (x := w) (y := a₁)]
  · right
    have hgt : 0 < r ^ 2 * (dist w a₃ ^ 2 - r ^ 2) := by
      rw [hid3]
      have hterm1 : 0 < 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z30 + e1 * z31)) := by
        positivity
      have hterm2 : 0 ≤ -(2 * (e0 * z31 - e1 * z30) * (e0 * u1 - e1 * u0)) := by
        nlinarith only [hdet₃, hsign]
      linarith only [hterm1, hterm2]
    have hsq : r ^ 2 < dist w a₃ ^ 2 := by nlinarith only [hr2, hgt]
    nlinarith only [hr, hsq, dist_nonneg (x := w) (y := a₃)]

lemma det_pos_of_circle_order {c2 s2 c3 s3 R : ℝ}
    (hcs2 : c2 ^ 2 + s2 ^ 2 = R) (hcs3 : c3 ^ 2 + s3 ^ 2 = R)
    (hc3_lt : c3 < c2) (h2pos : 0 < s2) (h3pos : 0 < s3) :
    0 < c2 * s3 - s2 * c3 := by
  by_cases hc2 : 0 ≤ c2
  · by_cases hc3 : 0 ≤ c3
    · have hs_lt : s2 < s3 := by nlinarith
      nlinarith
    · nlinarith
  · have hs_lt : s3 < s2 := by nlinarith
    nlinarith

lemma exists_sandwich_of_three_on_circle {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (T : Finset (EuclideanSpace ℝ (Fin 2))) (hT : 3 ≤ T.card)
    (hdist : ∀ a ∈ T, dist a v = r) :
    ∃ a₁ ∈ T, ∃ a₂ ∈ T, ∃ a₃ ∈ T,
      (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
        (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0 ∧
      0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
        (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hTne
  set e0 := a₀.ofLp 0 - v.ofLp 0
  set e1 := a₀.ofLp 1 - v.ofLp 1
  have he2 : e0 ^ 2 + e1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, hdist a₀ ha₀]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcol : ∀ x ∈ T,
      e0 * (x.ofLp 1 - v.ofLp 1) - e1 * (x.ofLp 0 - v.ofLp 0) = 0 →
      x = a₀ ∨ (x.ofLp 0 - v.ofLp 0 = -e0 ∧ x.ofLp 1 - v.ofLp 1 = -e1) := by
    intro x hx hdet
    have hx2 : (x.ofLp 0 - v.ofLp 0) ^ 2 + (x.ofLp 1 - v.ofLp 1) ^ 2 = r ^ 2 := by
      rw [← dist_sq_coords, hdist x hx]
    set x0 := x.ofLp 0 - v.ofLp 0
    set x1 := x.ofLp 1 - v.ofLp 1
    have hdot2 : (e0 * x0 + e1 * x1) ^ 2 = (r ^ 2) ^ 2 := by
      calc (e0 * x0 + e1 * x1) ^ 2
          = (e0 * x0 + e1 * x1) ^ 2 + (e0 * x1 - e1 * x0) ^ 2 := by rw [hdet]; ring
        _ = (e0 ^ 2 + e1 ^ 2) * (x0 ^ 2 + x1 ^ 2) := by ring
        _ = (r ^ 2) ^ 2 := by rw [he2, hx2]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdot2 with hpos | hneg
    · left
      have hsq : (x0 - e0) ^ 2 + (x1 - e1) ^ 2 = 0 := by
        linear_combination hx2 + he2 - 2 * hpos
      have h0 : x0 - e0 = 0 := by nlinarith only [hsq]
      have h1 : x1 - e1 = 0 := by nlinarith only [hsq]
      exact pt_eq_of_coords (by linarith only [h0]) (by linarith only [h1])
    · right
      have hsq : (x0 + e0) ^ 2 + (x1 + e1) ^ 2 = 0 := by
        linear_combination hx2 + he2 + 2 * hneg
      have h0 : x0 + e0 = 0 := by nlinarith only [hsq]
      have h1 : x1 + e1 = 0 := by nlinarith only [hsq]
      exact ⟨by linarith only [h0], by linarith only [h1]⟩
  by_cases hant : ∃ b ∈ T, b.ofLp 0 - v.ofLp 0 = -e0 ∧ b.ofLp 1 - v.ofLp 1 = -e1
  · obtain ⟨b, hb, hb0, hb1⟩ := hant
    have hba0 : b ≠ a₀ := by
      intro heq
      have h0 : e0 = -e0 := by rw [← hb0, heq]
      have h1 : e1 = -e1 := by rw [← hb1, heq]
      have he0z : e0 = 0 := by linarith only [h0]
      have he1z : e1 = 0 := by linarith only [h1]
      rw [he0z, he1z] at he2
      nlinarith only [he2, hr2]
    have hrem : ((T.erase a₀).erase b).Nonempty := by
      rw [← Finset.card_pos]
      have hb' : b ∈ T.erase a₀ := Finset.mem_erase.mpr ⟨hba0, hb⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha₀]
      omega
    obtain ⟨a₂, ha₂'⟩ := hrem
    have ha₂b : a₂ ≠ b := (Finset.mem_erase.mp ha₂').1
    have ha₂0 : a₂ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂').2).1
    have ha₂ : a₂ ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂').2).2
    have hne : (a₂.ofLp 0 - v.ofLp 0) * e1 - (a₂.ofLp 1 - v.ofLp 1) * e0 ≠ 0 := by
      intro hz
      rcases hcol a₂ ha₂ (by linarith only [hz]) with rfl | ⟨h0, h1⟩
      · exact ha₂0 rfl
      · exact ha₂b (pt_eq_of_coords (by linarith only [h0, hb0]) (by linarith only [h1, hb1]))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨a₀, ha₀, a₂, ha₂, b, hb, hlt, ?_⟩
      rw [hb0, hb1]; linarith only [hlt]
    · refine ⟨b, hb, a₂, ha₂, a₀, ha₀, ?_, hgt⟩
      rw [hb0, hb1]; linarith only [hgt]
  · push Not at hant
    let T' := T.erase a₀
    have hT'card : 2 ≤ T'.card := by
      rw [Finset.card_erase_of_mem ha₀]; omega
    have hdet_ne : ∀ x ∈ T', e0 * (x.ofLp 1 - v.ofLp 1) - e1 * (x.ofLp 0 - v.ofLp 0) ≠ 0 := by
      intro x hx hz
      have hxm := Finset.mem_erase.mp hx
      rcases hcol x hxm.2 hz with rfl | ⟨h0, h1⟩
      · exact hxm.1 rfl
      · exact hant x hxm.2 h0 h1
    by_cases hboth :
        (∃ a₁ ∈ T', e0 * (a₁.ofLp 1 - v.ofLp 1) - e1 * (a₁.ofLp 0 - v.ofLp 0) < 0) ∧
        (∃ a₃ ∈ T', 0 < e0 * (a₃.ofLp 1 - v.ofLp 1) - e1 * (a₃.ofLp 0 - v.ofLp 0))
    · obtain ⟨⟨a₁, ha₁, h1⟩, ⟨a₃, ha₃, h3⟩⟩ := hboth
      exact ⟨a₁, (Finset.mem_erase.mp ha₁).2, a₀, ha₀, a₃, (Finset.mem_erase.mp ha₃).2, h1, h3⟩
    · have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₂, ha₂', hmax⟩ := Finset.exists_max_image T'
        (fun x => e0 * (x.ofLp 0 - v.ofLp 0) + e1 * (x.ofLp 1 - v.ofLp 1)) hT'ne
      have hrem : (T'.erase a₂).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha₂']; omega
      obtain ⟨a₃, ha₃'⟩ := hrem
      have ha₃2 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃').1
      have ha₃T' : a₃ ∈ T' := (Finset.mem_erase.mp ha₃').2
      have ha₂T : a₂ ∈ T := (Finset.mem_erase.mp ha₂').2
      have ha₃T : a₃ ∈ T := (Finset.mem_erase.mp ha₃T').2
      set c2 := e0 * (a₂.ofLp 0 - v.ofLp 0) + e1 * (a₂.ofLp 1 - v.ofLp 1)
      set s2 := e0 * (a₂.ofLp 1 - v.ofLp 1) - e1 * (a₂.ofLp 0 - v.ofLp 0)
      set c3 := e0 * (a₃.ofLp 0 - v.ofLp 0) + e1 * (a₃.ofLp 1 - v.ofLp 1)
      set s3 := e0 * (a₃.ofLp 1 - v.ofLp 1) - e1 * (a₃.ofLp 0 - v.ofLp 0)
      have hc3_le : c3 ≤ c2 := hmax a₃ ha₃T'
      have hcs2 : c2 ^ 2 + s2 ^ 2 = (r ^ 2) ^ 2 := by
        have h2 : (a₂.ofLp 0 - v.ofLp 0) ^ 2 + (a₂.ofLp 1 - v.ofLp 1) ^ 2 = r ^ 2 := by
          rw [← dist_sq_coords, hdist a₂ ha₂T]
        calc c2 ^ 2 + s2 ^ 2
            = (e0 ^ 2 + e1 ^ 2) *
              ((a₂.ofLp 0 - v.ofLp 0) ^ 2 + (a₂.ofLp 1 - v.ofLp 1) ^ 2) := by ring
          _ = (r ^ 2) ^ 2 := by rw [he2, h2]; ring
      have hcs3 : c3 ^ 2 + s3 ^ 2 = (r ^ 2) ^ 2 := by
        have h3 : (a₃.ofLp 0 - v.ofLp 0) ^ 2 + (a₃.ofLp 1 - v.ofLp 1) ^ 2 = r ^ 2 := by
          rw [← dist_sq_coords, hdist a₃ ha₃T]
        calc c3 ^ 2 + s3 ^ 2
            = (e0 ^ 2 + e1 ^ 2) *
              ((a₃.ofLp 0 - v.ofLp 0) ^ 2 + (a₃.ofLp 1 - v.ofLp 1) ^ 2) := by ring
          _ = (r ^ 2) ^ 2 := by rw [he2, h3]; ring
      have hdet23 : r ^ 2 * ((a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
          (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) = c2 * s3 - s2 * c3 := by
        rw [← he2]; ring
      have hsame_pos_or_neg : (0 < s2 ∧ 0 < s3) ∨ (s2 < 0 ∧ s3 < 0) := by
        have hs2ne := hdet_ne a₂ ha₂'
        have hs3ne := hdet_ne a₃ ha₃T'
        rcases lt_or_gt_of_ne hs2ne with h2neg | h2pos
        · rcases lt_or_gt_of_ne hs3ne with h3neg | h3pos
          · exact Or.inr ⟨h2neg, h3neg⟩
          · exact False.elim (hboth ⟨⟨a₂, ha₂', h2neg⟩, ⟨a₃, ha₃T', h3pos⟩⟩)
        · rcases lt_or_gt_of_ne hs3ne with h3neg | h3pos
          · exact False.elim (hboth ⟨⟨a₃, ha₃T', h3neg⟩, ⟨a₂, ha₂', h2pos⟩⟩)
          · exact Or.inl ⟨h2pos, h3pos⟩
      have hc3_lt : c3 < c2 := by
        refine lt_of_le_of_ne hc3_le fun heqc => ?_
        have hs_eq : s3 = s2 := by
          have hsq : s3 ^ 2 = s2 ^ 2 := by linear_combination hcs3 - hcs2 - (c3 + c2) * heqc
          rcases hsame_pos_or_neg with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> nlinarith only [hsq, h2, h3]
        have hd0 : e0 * (a₃.ofLp 0 - a₂.ofLp 0) + e1 * (a₃.ofLp 1 - a₂.ofLp 1) = 0 := by
          linear_combination heqc
        have hd1 : e0 * (a₃.ofLp 1 - a₂.ofLp 1) - e1 * (a₃.ofLp 0 - a₂.ofLp 0) = 0 := by
          linear_combination hs_eq
        have hsq0 : r ^ 2 * ((a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2) = 0 := by
          calc r ^ 2 * ((a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2)
              = (e0 ^ 2 + e1 ^ 2) *
                ((a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2) := by rw [he2]
            _ = (e0 * (a₃.ofLp 0 - a₂.ofLp 0) + e1 * (a₃.ofLp 1 - a₂.ofLp 1)) ^ 2 +
                (e0 * (a₃.ofLp 1 - a₂.ofLp 1) - e1 * (a₃.ofLp 0 - a₂.ofLp 0)) ^ 2 := by ring
            _ = 0 := by rw [hd0, hd1]; ring
        have hzero : (a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2 = 0 :=
          (mul_eq_zero.mp hsq0).resolve_left (ne_of_gt hr2)
        have h0 : a₃.ofLp 0 - a₂.ofLp 0 = 0 := by nlinarith only [hzero]
        have h1 : a₃.ofLp 1 - a₂.ofLp 1 = 0 := by nlinarith only [hzero]
        exact ha₃2 (pt_eq_of_coords (by linarith only [h0]) (by linarith only [h1]))
      rcases hsame_pos_or_neg with ⟨h2pos, h3pos⟩ | ⟨h2neg, h3neg⟩
      · have hcs_pos : 0 < c2 * s3 - s2 * c3 :=
          det_pos_of_circle_order hcs2 hcs3 hc3_lt h2pos h3pos
        refine ⟨a₀, ha₀, a₂, ha₂T, a₃, ha₃T, ?_, ?_⟩
        · change (a₂.ofLp 0 - v.ofLp 0) * e1 - (a₂.ofLp 1 - v.ofLp 1) * e0 < 0
          linarith only [h2pos]
        · exact pos_of_mul_pos_right (hdet23.symm ▸ hcs_pos) (le_of_lt hr2)
      · have hcs_pos' : 0 < c2 * (-s3) - (-s2) * c3 :=
          det_pos_of_circle_order (R := (r ^ 2) ^ 2)
            (by rw [neg_sq]; exact hcs2) (by rw [neg_sq]; exact hcs3)
            hc3_lt (neg_pos.mpr h2neg) (neg_pos.mpr h3neg)
        have hcs_neg : c2 * s3 - s2 * c3 < 0 := by linarith only [hcs_pos']
        refine ⟨a₃, ha₃T, a₂, ha₂T, a₀, ha₀, ?_, ?_⟩
        · have hneg' : 0 < r ^ 2 * (-((a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
              (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0))) := by
            linarith only [hdet23, hcs_neg]
          have hpos' := pos_of_mul_pos_right hneg' (le_of_lt hr2)
          linarith only [hpos']
        · change 0 < (a₂.ofLp 0 - v.ofLp 0) * e1 - (a₂.ofLp 1 - v.ofLp 1) * e0
          linarith only [h2neg]

lemma deg_le_of_sandwich {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {d : ℝ} (hd : 0 < d) {m : ℕ}
    (hm : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m)
    {v a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ S) (ha₁ : a₁ ∈ S) (_ha₂ : a₂ ∈ S) (ha₃ : a₃ ∈ S)
    (hd₁ : dist a₁ v = d) (hd₂ : dist a₂ v = d) (hd₃ : dist a₃ v = d)
    (hdet₁ : (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0)
    (hdet₃ : 0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) :
    (S.filter (fun w => dist a₂ w = d)).card ≤ 4 * m + 1 := by
  let U := (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')
  have hUm : U.card ≤ m := hm
  let N := (S.filter (fun w => dist a₂ w = d)).erase v
  have ha₂₁ : a₂ ≠ a₁ := by
    intro h; rw [h] at hdet₁; linarith only [hdet₁]
  have ha₂₃ : a₂ ≠ a₃ := by
    intro h; rw [h] at hdet₃; linarith only [hdet₃]
  have hvmem : v ∈ S.filter (fun w => dist a₂ w = d) :=
    Finset.mem_filter.mpr ⟨hv, hd₂⟩
  have hsub : N ⊆ (S.filter (fun w => dist w a₂ = d ∧ dist w a₁ ∈ U)) ∪
      (S.filter (fun w => dist w a₂ = d ∧ dist w a₃ ∈ U)) := by
    intro w hw
    have hwm := Finset.mem_erase.mp hw
    have hwv : w ≠ v := hwm.1
    have hwf := Finset.mem_filter.mp hwm.2
    have hwa₂ : dist w a₂ = d := (dist_comm w a₂).trans hwf.2
    rcases three_neighbor_gt hd hd₁ hd₂ hd₃ hwa₂ hwv hdet₁ hdet₃ with hgt1 | hgt3
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwf.1, hwa₂, ?_⟩)
      have hne1 : w ≠ a₁ := dist_pos.mp (lt_trans hd hgt1)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(w, a₁), Finset.mem_offDiag.mpr ⟨hwf.1, ha₁, hne1⟩, rfl⟩, hgt1⟩
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwf.1, hwa₂, ?_⟩)
      have hne3 : w ≠ a₃ := dist_pos.mp (lt_trans hd hgt3)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(w, a₃), Finset.mem_offDiag.mpr ⟨hwf.1, ha₃, hne3⟩, rfl⟩, hgt3⟩
  have hbound : ∀ a ∈ S, a₂ ≠ a →
      (S.filter (fun w => dist w a₂ = d ∧ dist w a ∈ U)).card ≤ 2 * U.card := by
    intro a _ hne
    have hsplit : (S.filter (fun w => dist w a₂ = d ∧ dist w a ∈ U)).card =
        ∑ d' ∈ U, (S.filter (fun w => dist w a₂ = d ∧ dist w a = d')).card := by
      let S₀ := S.filter (fun w => dist w a₂ = d)
      have h1 : S.filter (fun w => dist w a₂ = d ∧ dist w a ∈ U) =
          S₀.filter (fun w => dist w a ∈ U) := by
        ext w; simp [S₀, and_assoc]
      rw [h1, ← Finset.sum_card_fiberwise_eq_card_filter]
      refine Finset.sum_congr rfl fun d' _ => ?_
      congr 1; ext w; simp [S₀, and_assoc]
    rw [hsplit]
    calc ∑ d' ∈ U, (S.filter (fun w => dist w a₂ = d ∧ dist w a = d')).card
        ≤ ∑ _d' ∈ U, 2 := Finset.sum_le_sum fun d' _ =>
          card_circle_inter_le_two S a₂ a hne d d'
      _ = 2 * U.card := by simp [mul_comm]
  have hN : N.card ≤ 4 * U.card := by
    calc N.card
        ≤ ((S.filter (fun w => dist w a₂ = d ∧ dist w a₁ ∈ U)) ∪
            (S.filter (fun w => dist w a₂ = d ∧ dist w a₃ ∈ U))).card :=
          Finset.card_le_card hsub
      _ ≤ (S.filter (fun w => dist w a₂ = d ∧ dist w a₁ ∈ U)).card +
          (S.filter (fun w => dist w a₂ = d ∧ dist w a₃ ∈ U)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * U.card + 2 * U.card :=
          Nat.add_le_add (hbound a₁ ha₁ ha₂₁) (hbound a₃ ha₃ ha₂₃)
      _ = 4 * U.card := by ring
  have hcard : (S.filter (fun w => dist a₂ w = d)).card = N.card + 1 :=
    (Finset.card_erase_add_one hvmem).symm
  omega

lemma offDiag_dist_card_le_of_upper_rank (n : ℕ) :
    ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (m : ℕ),
      S.card = n → 0 < d →
      ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m →
      (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2 * (4 * m + 1) * S.card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d m hScard hd hm
    by_cases hdeg : ∀ v ∈ S, (S.filter (fun u => dist v u = d)).card ≤ 2
    · have hsum : (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card =
          ∑ v ∈ S, (S.filter (fun u => dist v u = d)).card := by
        have hfilt : (S.offDiag.filter (fun p => dist p.1 p.2 = d)).filter
            (fun p => p.1 ∈ S) = S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
          ext ⟨x, y⟩; simp [Finset.mem_offDiag]; tauto
        rw [← hfilt, ← Finset.sum_card_fiberwise_eq_card_filter
          (s := S.offDiag.filter (fun p => dist p.1 p.2 = d)) (t := S) (g := Prod.fst)]
        refine Finset.sum_congr rfl fun v hv => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨x, y⟩ hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_offDiag.mp h2.1
          have hxv : x = v := h1.2
          rw [hxv] at h2
          exact Finset.mem_filter.mpr ⟨h3.2.1, h2.2⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          have hx₁ : x₁ = v := (Finset.mem_filter.mp hp₁).2
          have hx₂ : x₂ = v := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (hx₁.trans hx₂.symm) hEq
        · intro u hu
          have huf := Finset.mem_filter.mp hu
          have hvu : v ≠ u := dist_pos.mp (huf.2.symm ▸ hd)
          exact ⟨(v, u), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv, huf.1, hvu⟩, huf.2⟩, rfl⟩, rfl⟩
      rw [hsum]
      calc ∑ v ∈ S, (S.filter (fun u => dist v u = d)).card
          ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v hv => hdeg v hv
        _ = 2 * S.card := by simp [mul_comm]
        _ ≤ 2 * (4 * m + 1) * S.card := by
            have : 2 ≤ 2 * (4 * m + 1) := by omega
            exact Nat.mul_le_mul_right S.card this
    · push Not at hdeg
      obtain ⟨v, hv, hv3⟩ := hdeg
      let T := S.filter (fun u => dist u v = d)
      have hTcard : 3 ≤ T.card := by
        have hEq : T = S.filter (fun u => dist v u = d) := by
          ext u; simp [T, dist_comm]
        rw [hEq]; omega
      have hTdist : ∀ a ∈ T, dist a v = d := fun a ha => (Finset.mem_filter.mp ha).2
      obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hdet₁, hdet₃⟩ :=
        exists_sandwich_of_three_on_circle hd T hTcard hTdist
      have ha₁S : a₁ ∈ S := (Finset.mem_filter.mp ha₁).1
      have ha₂S : a₂ ∈ S := (Finset.mem_filter.mp ha₂).1
      have ha₃S : a₃ ∈ S := (Finset.mem_filter.mp ha₃).1
      have hdeg2 : (S.filter (fun w => dist a₂ w = d)).card ≤ 4 * m + 1 :=
        deg_le_of_sandwich hd hm hv ha₁S ha₂S ha₃S (hTdist a₁ ha₁) (hTdist a₂ ha₂)
          (hTdist a₃ ha₃) hdet₁ hdet₃
      let S' := S.erase a₂
      have hS'card : S'.card < n := by
        rw [← hScard, Finset.card_erase_of_mem ha₂S]
        have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a₂, ha₂S⟩
        omega
      have hm' : ((S'.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m := by
        refine (Finset.card_le_card ?_).trans hm
        intro x hx
        have hxm := Finset.mem_filter.mp hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxm.1
        have hpo := Finset.mem_offDiag.mp hp
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr
            ⟨Finset.mem_of_mem_erase hpo.1, Finset.mem_of_mem_erase hpo.2.1, hpo.2.2⟩, rfl⟩,
          hxm.2⟩
      have hIH := ih S'.card hS'card S' d m rfl hd hm'
      let E := S.offDiag.filter (fun p => dist p.1 p.2 = d)
      let E' := S'.offDiag.filter (fun p => dist p.1 p.2 = d)
      let E1 := E.filter (fun p => p.1 = a₂)
      let E2 := E.filter (fun p => p.2 = a₂)
      have hE'le : E'.card ≤ 2 * (4 * m + 1) * S'.card := hIH
      have hEsub : E ⊆ E' ∪ (E1 ∪ E2) := by
        intro ⟨x, y⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hpo := Finset.mem_offDiag.mp hpf.1
        by_cases hx : x = a₂
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hp, hx⟩))
        · by_cases hy : y = a₂
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hp, hy⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_offDiag.mpr
                ⟨Finset.mem_erase.mpr ⟨hx, hpo.1⟩, Finset.mem_erase.mpr ⟨hy, hpo.2.1⟩, hpo.2.2⟩,
              hpf.2⟩)
      have hE1 : E1.card ≤ (S.filter (fun w => dist a₂ w = d)).card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro ⟨x, y⟩ hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_offDiag.mp h2.1
          have hx : x = a₂ := h1.2
          rw [hx] at h2
          exact Finset.mem_filter.mpr ⟨h3.2.1, h2.2⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          have hx₁ : x₁ = a₂ := (Finset.mem_filter.mp hp₁).2
          have hx₂ : x₂ = a₂ := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (hx₁.trans hx₂.symm) hEq
      have hE2 : E2.card ≤ (S.filter (fun w => dist a₂ w = d)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro ⟨x, y⟩ hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_offDiag.mp h2.1
          have hy : y = a₂ := h1.2
          rw [hy] at h2
          exact Finset.mem_filter.mpr ⟨h3.1, (dist_comm a₂ x).trans h2.2⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          have hy₁ : y₁ = a₂ := (Finset.mem_filter.mp hp₁).2
          have hy₂ : y₂ = a₂ := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext hEq (hy₁.trans hy₂.symm)
      have hScard_eq : S'.card + 1 = S.card := Finset.card_erase_add_one ha₂S
      calc E.card
          ≤ (E' ∪ (E1 ∪ E2)).card := Finset.card_le_card hEsub
        _ ≤ E'.card + (E1 ∪ E2).card := Finset.card_union_le _ _
        _ ≤ E'.card + (E1.card + E2.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 2 * (4 * m + 1) * S'.card + ((4 * m + 1) + (4 * m + 1)) := by omega
        _ = 2 * (4 * m + 1) * (S'.card + 1) := by ring
        _ = 2 * (4 * m + 1) * S.card := by rw [hScard_eq]

lemma pairMultiplicity_le_of_upper_rank (S : Finset (EuclideanSpace ℝ (Fin 2)))
    {d : ℝ} (hd : 0 < d) {m : ℕ}
    (hm : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m) :
    pairMultiplicity S d ≤ (4 * m + 1) * S.card := by
  have h := offDiag_dist_card_le_of_upper_rank S.card S d m rfl hd hm
  change (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2 ≤ (4 * m + 1) * S.card
  rw [Nat.mul_assoc] at h
  exact Nat.div_le_of_le_mul h

lemma exists_dist_gt_of_mem_convexHull_erase
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)) :
    ∃ u ∈ S.erase x, dist x y < dist u y := by
  let t := S.erase x
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hwsum, hcm⟩ := hx
  rw [Finset.centerMass_eq_of_sum_1 t id hwsum] at hcm
  have hcoord : ∀ i : Fin 2, ∑ u ∈ t, w u * u.ofLp i = x.ofLp i := by
    intro i
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp i) hcm
    simpa [smul_eq_mul] using hi
  have hdiff0 : ∑ u ∈ t, w u * (u.ofLp 0 - x.ofLp 0) = 0 := by
    have : ∑ u ∈ t, w u * (u.ofLp 0 - x.ofLp 0) =
        (∑ u ∈ t, w u * u.ofLp 0) - (∑ u ∈ t, w u) * x.ofLp 0 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, hcoord 0, hwsum, one_mul, sub_self]
  have hdiff1 : ∑ u ∈ t, w u * (u.ofLp 1 - x.ofLp 1) = 0 := by
    have : ∑ u ∈ t, w u * (u.ofLp 1 - x.ofLp 1) =
        (∑ u ∈ t, w u * u.ofLp 1) - (∑ u ∈ t, w u) * x.ofLp 1 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, hcoord 1, hwsum, one_mul, sub_self]
  have hvar : ∑ u ∈ t, w u * dist u y ^ 2 =
      dist x y ^ 2 + ∑ u ∈ t, w u * dist u x ^ 2 := by
    have hpt : ∀ u ∈ t, w u * dist u y ^ 2 =
        w u * dist x y ^ 2 + w u * dist u x ^ 2 +
        2 * (x.ofLp 0 - y.ofLp 0) * (w u * (u.ofLp 0 - x.ofLp 0)) +
        2 * (x.ofLp 1 - y.ofLp 1) * (w u * (u.ofLp 1 - x.ofLp 1)) := by
      intro u _
      rw [dist_sq_coords u y, dist_sq_coords x y, dist_sq_coords u x]
      ring
    calc ∑ u ∈ t, w u * dist u y ^ 2
        = ∑ u ∈ t, (w u * dist x y ^ 2 + w u * dist u x ^ 2 +
            2 * (x.ofLp 0 - y.ofLp 0) * (w u * (u.ofLp 0 - x.ofLp 0)) +
            2 * (x.ofLp 1 - y.ofLp 1) * (w u * (u.ofLp 1 - x.ofLp 1))) :=
          Finset.sum_congr rfl hpt
      _ = (∑ u ∈ t, w u) * dist x y ^ 2 + (∑ u ∈ t, w u * dist u x ^ 2) +
          2 * (x.ofLp 0 - y.ofLp 0) * (∑ u ∈ t, w u * (u.ofLp 0 - x.ofLp 0)) +
          2 * (x.ofLp 1 - y.ofLp 1) * (∑ u ∈ t, w u * (u.ofLp 1 - x.ofLp 1)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = dist x y ^ 2 + ∑ u ∈ t, w u * dist u x ^ 2 := by
          rw [hwsum, one_mul, hdiff0, hdiff1]; ring
  have hexpos : ∃ u₀ ∈ t, 0 < w u₀ := by
    by_contra hall
    push Not at hall
    have hz : ∑ u ∈ t, w u = 0 :=
      Finset.sum_eq_zero fun u hu => le_antisymm (hall u hu) (hw0 u hu)
    linarith only [hwsum, hz]
  obtain ⟨u₀, hu₀, hwu₀⟩ := hexpos
  have hu₀_ne : u₀ ≠ x := (Finset.mem_erase.mp hu₀).1
  have hvar_pos : 0 < ∑ u ∈ t, w u * dist u x ^ 2 := by
    have hterm_pos : 0 < w u₀ * dist u₀ x ^ 2 :=
      mul_pos hwu₀ (sq_pos_of_pos (dist_pos.mpr hu₀_ne))
    have hle : w u₀ * dist u₀ x ^ 2 ≤ ∑ u ∈ t, w u * dist u x ^ 2 :=
      Finset.single_le_sum (f := fun u => w u * dist u x ^ 2)
        (fun u hu => mul_nonneg (hw0 u hu) (sq_nonneg _)) hu₀
    linarith only [hterm_pos, hle]
  have hstrict : dist x y ^ 2 < ∑ u ∈ t, w u * dist u y ^ 2 := by
    linarith only [hvar, hvar_pos]
  by_contra hnone
  push Not at hnone
  have hle : ∑ u ∈ t, w u * dist u y ^ 2 ≤ dist x y ^ 2 := by
    calc ∑ u ∈ t, w u * dist u y ^ 2
        ≤ ∑ u ∈ t, w u * dist x y ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ dist_nonneg (hnone u hu) 2) (hw0 u hu)
      _ = (∑ u ∈ t, w u) * dist x y ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = dist x y ^ 2 := by rw [hwsum, one_mul]
  linarith only [hstrict, hle]

lemma peel_iter_subset (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A ⊆ A := by
  induction k with
  | zero => exact Finset.Subset.refl A
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Finset.filter_subset _ _).trans ih

lemma upper_rank_ge_of_mem_peel (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (k : ℕ) {x y : EuclideanSpace ℝ (Fin 2)},
      x ∈ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
        S.filter (fun z => z ∈ convexHull ℝ ((S.erase z : Finset _) : Set _)))^[k] A →
      y ∈ A →
      k ≤ ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => dist x y < d')).card := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro x y hx hy
    rw [Function.iterate_succ_apply'] at hx
    let R := (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun z => z ∈ convexHull ℝ ((S.erase z : Finset _) : Set _)))^[k] A
    have hxf := Finset.mem_filter.mp hx
    obtain ⟨u, hu, hgt⟩ := exists_dist_gt_of_mem_convexHull_erase hxf.2
    have huR : u ∈ R := Finset.mem_of_mem_erase hu
    have huA : u ∈ A := peel_iter_subset A k huR
    have hIH := ih huR hy
    let D := A.offDiag.image (fun p => dist p.1 p.2)
    have huy_ne : u ≠ y := dist_pos.mp (lt_of_le_of_lt dist_nonneg hgt)
    have hduy_mem : dist u y ∈ D :=
      Finset.mem_image.mpr ⟨(u, y), Finset.mem_offDiag.mpr ⟨huA, hy, huy_ne⟩, rfl⟩
    have hsub : insert (dist u y) (D.filter (fun d' => dist u y < d')) ⊆
        D.filter (fun d' => dist x y < d') := by
      intro d' hd'
      rcases Finset.mem_insert.mp hd' with rfl | hd''
      · exact Finset.mem_filter.mpr ⟨hduy_mem, hgt⟩
      · have hm := Finset.mem_filter.mp hd''
        exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hgt hm.2⟩
    have hnotmem : dist u y ∉ D.filter (fun d' => dist u y < d') := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at hcard
    dsimp only [D] at hcard
    omega

lemma topK_card (D : Finset ℝ) {k : ℕ} (hk : k ≤ D.card) :
    (D.filter (fun d => (D.filter (fun d' => d < d')).card < k)).card = k := by
  let rank : ℝ → ℕ := fun d => (D.filter (fun d' => d < d')).card
  have hinj : Set.InjOn rank D := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hssub : D.filter (fun d' => b < d') ⊂ D.filter (fun d' => a < d') := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          have hm := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hlt hm.2⟩
        · intro heq
          have hb_in : b ∈ D.filter (fun d' => a < d') := Finset.mem_filter.mpr ⟨hb, hlt⟩
          rw [← heq] at hb_in
          exact lt_irrefl b (Finset.mem_filter.mp hb_in).2
      have hcard_lt : rank b < rank a := Finset.card_lt_card hssub
      omega
    · have hssub : D.filter (fun d' => a < d') ⊂ D.filter (fun d' => b < d') := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          have hm := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hgt hm.2⟩
        · intro heq
          have ha_in : a ∈ D.filter (fun d' => b < d') := Finset.mem_filter.mpr ⟨ha, hgt⟩
          rw [← heq] at ha_in
          exact lt_irrefl a (Finset.mem_filter.mp ha_in).2
      have hcard_lt : rank a < rank b := Finset.card_lt_card hssub
      omega
  have hmaps : D.image rank ⊆ Finset.range D.card := by
    intro r hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_range.mpr ?_
    have hssub : D.filter (fun d' => d < d') ⊂ D := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hdin : d ∈ D.filter (fun d' => d < d') := heq.symm ▸ hd
      exact lt_irrefl d (Finset.mem_filter.mp hdin).2
    exact Finset.card_lt_card hssub
  have himg_eq : D.image rank = Finset.range D.card := by
    refine Finset.eq_of_subset_of_card_le hmaps ?_
    rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have hfilt_img : (D.filter (fun d => rank d < k)).image rank = Finset.range k := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨d, ⟨_, hlt⟩, rfl⟩; exact hlt
    · intro hrk
      have hmem : r ∈ D.image rank := by
        rw [himg_eq]; exact Finset.mem_range.mpr (lt_of_lt_of_le hrk hk)
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨d, ⟨hd, hrk⟩, rfl⟩
  have hinj' : Set.InjOn rank (D.filter (fun d => rank d < k)) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  calc (D.filter (fun d => rank d < k)).card
      = ((D.filter (fun d => rank d < k)).image rank).card :=
        (Finset.card_image_of_injOn hinj').symm
    _ = (Finset.range k).card := by rw [hfilt_img]
    _ = k := Finset.card_range k

lemma rare_ge_of_small_peel (A : Finset (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 1 ≤ k) (hD : k ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card)
    (hpeel : (4 * k - 3) * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A).card ≤ A.card) :
    k ≤ (rareDistances A).card := by
  let P := (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
    S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A
  let S := A \ P
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let TopK := D.filter (fun d => (D.filter (fun d' => d < d')).card < k)
  have hTopSub : TopK ⊆ rareDistances A := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    have hdD : d ∈ D := hdm.1
    have hrank : ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card < k :=
      hdm.2
    refine Finset.mem_filter.mpr ⟨hdD, multiplicity_pos hdD, ?_⟩
    have hpair_eq : A.offDiag.filter (fun p => dist p.1 p.2 = d) =
        S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, S, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxA, hyA, hxy⟩, hdist⟩
        have hxnotP : x ∉ P := by
          intro hxP
          have hge := upper_rank_ge_of_mem_peel A k hxP hyA
          rw [hdist] at hge
          omega
        have hynotP : y ∉ P := by
          intro hyP
          have hge := upper_rank_ge_of_mem_peel A k hyP hxA
          rw [dist_comm, hdist] at hge
          omega
        exact ⟨⟨⟨hxA, hxnotP⟩, ⟨hyA, hynotP⟩, hxy⟩, hdist⟩
      · rintro ⟨⟨⟨hxA, _⟩, ⟨hyA, _⟩, hxy⟩, hdist⟩
        exact ⟨⟨hxA, hyA, hxy⟩, hdist⟩
    have hmult_eq : pairMultiplicity A d = pairMultiplicity S d := by
      unfold pairMultiplicity
      rw [hpair_eq]
    have hSsub : S ⊆ A := Finset.sdiff_subset
    have hmS : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤
        k - 1 := by
      have hsubD : (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d') ⊆
          (A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d') := by
        intro r hr
        have hrf := Finset.mem_filter.mp hr
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hrf.1
        have hpo := Finset.mem_offDiag.mp hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr ⟨hSsub hpo.1, hSsub hpo.2.1, hpo.2.2⟩, rfl⟩,
          hrf.2⟩
      have hle := Finset.card_le_card hsubD
      omega
    have hposd : 0 < d := dist_pos_of_mem_image hdD
    have hdeg := pairMultiplicity_le_of_upper_rank S hposd hmS
    have hcoef : 4 * (k - 1) + 1 = 4 * k - 3 := by omega
    rw [hmult_eq]
    rw [hcoef] at hdeg
    exact hdeg.trans hpeel
  calc k = TopK.card := (topK_card D hD).symm
    _ ≤ (rareDistances A).card := Finset.card_le_card hTopSub

end OMA.Local132ConvexLayers
end

section

namespace OMA.S_erdos_132
open Filter OMA.Local132ConvexLayers
open scoped Classical Topology

abbrev planarPoints := Finset (EuclideanSpace ℝ (Fin 2))
noncomputable def paletteSize (A : planarPoints) :=
  (A.offDiag.image (fun p => dist p.1 p.2)).card
noncomputable def outerLayers (A : planarPoints) (k : ℕ) :=
  A \ (fun S : planarPoints => S.filter (fun x => x ∈ convexHull ℝ
    ((S.erase x : Finset _) : Set _)))^[k] A

theorem large_convex_subset_of_thick_layers (A : planarPoints) (k : ℕ)
    (hk : 0 < k) (thick : A.card < (4*k-3)*(outerLayers A k).card) :
    ∃ S ⊆ A, A.card < ((4*k-3)*k)*S.card ∧
      ∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset _) : Set _) := by
  classical
  let peel (Y : planarPoints) := Y.filter (fun x =>
    x ∈ convexHull ℝ ((Y.erase x : Finset _) : Set _))
  let Y := fun i => peel^[i] A
  let L := fun i => Y i \ Y (i+1)
  have step (i : ℕ) : Y (i+1) = peel (Y i) := Function.iterate_succ_apply' _ _ _
  have sub (i : ℕ) : Y (i+1) ⊆ Y i := by rw [step]; exact Finset.filter_subset _ _
  have incl (i : ℕ) : Y i ⊆ A := by
    induction i with
    | zero => exact fun _ h => h
    | succ i ih => exact (sub i).trans ih
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range k) (fun j => (L j).card)
    (Finset.nonempty_range_iff.mpr (by omega))
  have tel (j : ℕ) (hj : j ≤ k) : A.card ≤ (Y j).card + j*(L i).card := by
    induction j with
    | zero => simp [Y]
    | succ j ih =>
      have prev := ih (by omega)
      have delta : (L j).card + (Y (j+1)).card = (Y j).card :=
        Finset.card_sdiff_add_card_eq_card (sub j)
      have top := hm j (Finset.mem_range.mpr (by omega))
      rw [Nat.succ_mul]
      omega
  have rem : (outerLayers A k).card + (Y k).card = A.card :=
    Finset.card_sdiff_add_card_eq_card (incl k)
  have all := tel k le_rfl
  have total : (outerLayers A k).card ≤ k*(L i).card := by omega
  refine ⟨L i, Finset.sdiff_subset.trans (incl i), thick.trans_le ?_, ?_⟩
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4*k-3) total
  · intro x hx hxHull
    obtain ⟨mem,notMem⟩ := Finset.mem_sdiff.mp hx
    apply notMem
    rw [step]
    apply Finset.mem_filter.mpr
    refine ⟨mem,convexHull_mono ?_ hxHull⟩
    intro z hz
    obtain ⟨nz,hm⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_erase.mpr ⟨nz,(Finset.mem_sdiff.mp hm).1⟩

def growthR2 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ A : planarPoints, N ≤ A.card →
  paletteSize A + 2 ≤ A.card / 2 + k →
  A.card < (4*k-3)*(outerLayers A k).card → k ≤ (rareDistances A).card

theorem asymptotic_of_growthR2 (h : growthR2) :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  apply tendsto_minRareCount_iff_uniform.mpr
  intro k
  let j := max 2 k
  have hj : 2 ≤ j := le_max_left _ _
  have hk : k ≤ j := le_max_right _ _
  obtain ⟨N,hN⟩ := h j hj
  refine ⟨max N (2*j^2+3),fun A hn => hk.trans ?_⟩
  have h₁ := (le_max_left N (2*j^2+3)).trans hn
  have h₂ := (le_max_right N (2*j^2+3)).trans hn
  by_cases small : paletteSize A + 2 ≤ A.card / 2 + j
  · by_cases thick : A.card < (4*j-3)*(outerLayers A j).card
    · exact hN A h₁ small thick
    · apply rare_ge_of_small_peel A (by omega) _ (le_of_not_gt thick)
      have hs := card_sub_two_le_two_mul_sq A (by omega)
      by_contra! bad
      have sq := Nat.pow_le_pow_left bad.le 2
      omega
  · have hc := distinct_lt_half_add_rare A (by omega)
    change paletteSize A < _ at hc
    omega

end OMA.S_erdos_132
end

section

namespace OMA.S_erdos_132
open Erdos132 Finset
open scoped Classical
noncomputable section

theorem acute_chain_of_thick_layers (A : planarPoints) (k : ℕ) (hk : 0 < k)
    (thick : A.card < (4*k-3)*(outerLayers A k).card) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ, Isometry f ∧
      ∃ H : AcuteChain (A.image f), A.card < (4*(4*k-3)*k)*H.ell := by
  classical
  obtain ⟨S,sA,large,indep⟩ := large_convex_subset_of_thick_layers A k hk thick
  let e := Complex.orthonormalBasisOneI.repr.symm
  have exposes (z : ℂ) (hz : z ∈ S.image e) :
      ∃ u v : ℝ, ∀ q ∈ S.image e, q ≠ z → u*q.re+v*q.im < u*z.re+v*z.im := by
    apply exposing_of_notMem_hull_erase
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    rw [← image_erase e.injective, coe_image]
    have hull := e.toLinearEquiv.toLinearMap.image_convexHull (↑(S.erase p) : Set _)
    change e '' convexHull ℝ (↑(S.erase p) : Set _) =
      convexHull ℝ (e '' (↑(S.erase p) : Set _)) at hull
    rw [← hull]
    rintro ⟨x,hx,ex⟩
    exact indep p hp (e.injective ex ▸ hx)
  obtain ⟨g, iso, H, len⟩ := chain_of_exposed_subset (A.image e) (S.image e)
    (image_subset_image sA) exposes
  rw [card_image_of_injective _ e.injective] at len
  refine ⟨g ∘ e, iso.comp e.isometry, ?_⟩
  rw [← image_image]
  refine ⟨H,large.trans_le ?_⟩
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    Nat.mul_le_mul_left ((4*k-3)*k) len

end
end OMA.S_erdos_132
end

section

namespace OMA.S_erdos_132
open Erdos132 Finset Matematyka.Erdos132
open scoped Classical
noncomputable section

theorem pairMultiplicity_le_sqMult_image (A : Finset Pt) (f : Pt → ℂ)
    (iso : Isometry f) (d : ℝ) :
    pairMultiplicity A d ≤ sqMult (A.image f) (d^2) := by
  classical
  rw [pairMultiplicity_eq_distMult]
  let back (e : Sym2 ℂ) := (e.map (Function.invFun f)).toFinset
  apply card_le_card_of_surjOn back
  intro s hs
  obtain ⟨hs,lab⟩ := mem_filter.mp hs
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
  obtain ⟨a,b,diff,rfl⟩ := card_eq_two.mp card
  have ha := sub (mem_insert_self a {b})
  have hb := sub (mem_insert_of_mem (mem_singleton_self b))
  have eq := (pairHasDist_pair_iff diff d).mp lab
  refine ⟨s(f a,f b),mem_filter.mpr ⟨mk_mem_sym2_iff.mpr
    ⟨mem_image_of_mem f ha,mem_image_of_mem f hb⟩,?_⟩,?_⟩
  · change dist (f a) (f b) ^ 2 = d ^ 2
    rw [iso.dist_eq,eq]
  · simp only [back,Sym2.map_mk,Sym2.toFinset_mk_eq,Function.leftInverse_invFun iso.injective a,
      Function.leftInverse_invFun iso.injective b]

theorem counts_of_few_rare (A : Finset Pt) (f : Pt → ℂ) (iso : Isometry f)
    (b : ℕ) (few : (OMA.S_erdos_132.rareDistances A).card ≤ b)
    (pos : 0 < A.card) (large : 2*b ≤ A.card) :
    BoundedFailureCounts (A.image f) b := by
  classical
  let X := A.image f
  let D := distSet A
  have size := card_image_of_injective A iso.injective
  have describes {t : ℝ} (ht : t ∈ sqLengths X X) :
      t = 0 ∨ ∃ d ∈ D, d^2 = t := by
    obtain ⟨⟨p,q⟩,hm,eq⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    change dist (f a) (f b) ^ 2 = t at eq
    rw [iso.dist_eq] at eq
    by_cases same : a=b
    · exact Or.inl (by simpa [same] using eq.symm)
    · exact Or.inr ⟨dist a b,(mem_distSet_iff A _).mpr ⟨a,ha,b,hb,same,rfl⟩,eq⟩
  have sub : sqLengths X X ⊆ insert 0 (D.image (·^2)) := by
    intro t ht
    rcases describes ht with rfl | ⟨d,hd,rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem _ hd)
  constructor
  · have room := palette_bound_of_few_rare pos few large
    have c := (card_le_card sub).trans (card_insert_le ..)
    change D.card + 1 ≤ A.card at room
    change (sqLengths X X).card ≤ (A.image f).card
    rw [size]
    exact c.trans ((Nat.add_le_add_right card_image_le 1).trans room)
  · refine ⟨(OMA.S_erdos_132.rareDistances A).image (·^2),card_image_le.trans few,?_⟩
    intro t ht nz outside
    obtain ⟨d,hd,rfl⟩ := (describes ht).resolve_left nz
    have multPos := distMult_pos_of_mem_distSet hd
    have heavy : A.card < pairMultiplicity A d := by
      by_contra! le
      apply outside
      apply mem_image_of_mem
      exact mem_filter.mpr ⟨hd,by rwa [pairMultiplicity_eq_distMult],le⟩
    rw [size]
    exact heavy.trans_le (pairMultiplicity_le_sqMult_image A f iso d)

end
end OMA.S_erdos_132
end

section

namespace OMA.S_erdos_132
open Erdos132 Finset Matematyka.Erdos132
open scoped Classical
noncomputable section

theorem distances_subset_isometric (A : Finset Pt) (f : Pt → ℂ) (iso : Isometry f) :
    distances (A.image f) ⊆ distSet A := by
  classical
  intro d hd
  obtain ⟨nz,hm⟩ := mem_erase.mp hd
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [iso.dist_eq] at nz ⊢
  exact (mem_distSet_iff A _).mpr ⟨a,ha,b,hb,fun eq => nz (by simp [eq]),rfl⟩

theorem few_rare_thick_structure (A : planarPoints) (k : ℕ) (hk : 0 < k)
    (big : 2*k ≤ A.card) (few : (OMA.S_erdos_132.rareDistances A).card ≤ k)
    (thick : A.card < (4*k-3)*(outerLayers A k).card) :
    ∃ X : Finset ℂ, X.card = A.card ∧ BoundedFailureCounts X k ∧
      (distances X).card ≤ X.card ∧ ∃ H : AcuteChain X, X.card < 4*(4*k-3)*k*H.ell := by
  classical
  obtain ⟨f,iso,H,hl⟩ := acute_chain_of_thick_layers A k hk thick
  have size := card_image_of_injective A iso.injective
  have palette := palette_bound_of_few_rare (by omega : 0 < A.card) few big
  refine ⟨A.image f,size,counts_of_few_rare A f iso k few (by omega) big,?_,H,?_⟩
  · rw [size]
    exact (card_le_card (distances_subset_isometric A f iso)).trans (by omega)
  · rwa [size]

end
end OMA.S_erdos_132
end

section

namespace Erdos132

def requiredBlocks (F : ℕ) := 100001+100000*F^4+200*F^2

theorem full_blocks {n ell s F : ℕ} (hs : 0 < s) (chain : n ≤ 24*ell)
    (large : 48*s*requiredBlocks F ≤ n) :
    let b := ell/(2*s)
    requiredBlocks F ≤ b ∧ b*(2*s) ≤ ell ∧ n ≤ 72*(b*s) := by
  let w := 2*s
  let b := ell/w
  have positive : 0 < w := by dsimp only [w]; omega
  have full : requiredBlocks F*w ≤ ell := by dsimp only [w]; nlinarith only [large,chain]
  have needed : requiredBlocks F ≤ b := (Nat.le_div_iff_mul_le positive).mpr full
  have pair : 2 ≤ b := (show 2 ≤ requiredBlocks F by dsimp [requiredBlocks]; omega).trans needed
  have rem : ell % w < w := Nat.mod_lt _ positive
  have chunk : w ≤ b*s := by simpa [w] using Nat.mul_le_mul_right s pair
  have pieces : ell % w + w*b = ell := Nat.mod_add_div ell w
  refine ⟨needed,Nat.div_mul_le_self ..,?_⟩
  change n ≤ 72*(b*s)
  dsimp only [w] at pieces
  have smaller := rem.trans_le chunk
  change ell % (2*s) < b*s at smaller
  nlinarith only [chain,pieces,smaller]

end Erdos132
namespace Erdos132
noncomputable section

def retention (Q J : ℕ) : ℕ := 8*72*(4*Q^2*J)

structure BlockParameters (tableLimit : ℕ → ℕ) (circleC : ℕ) where
  (k J Q K E M D r H₀ s F : ℕ)
  kLarge : 10^12 ≤ k
  jLarge : k+1 ≤ J
  qEq : Q=(k*J)^2
  positive : 0 < J ∧ 0 < Q ∧ 0 < retention Q J ∧ 0 < K ∧ 0 < M ∧ 0 < s ∧ 0 < F ∧ 0 < E
  constants : 10^6*retention Q J ≤ K ∧ E=100*K ∧ 8*K*(2*E) < M ∧
    2*E ≤ D ∧ 4*M ≤ D ∧ 2*((2*K*D)^2)^2 ≤ r
  scaleRoom : 100*tableLimit (4*r)*M^4 < H₀ ∧ 100*H₀*retention Q J < s
  sampleRoom : 2*J^2 < s ∧ 4096*Q^19*J < s ∧ 4*Q^2*J < s ∧
    circleC*k^3*(4*Q^2*J)^4 < s
  listRoom : 2*s^6 ≤ F

theorem select_growth_parameters (tableLimit : ℕ → ℕ) (extra : ℕ → ℕ → ℕ → ℕ)
    (circleC C : ℕ) (hc : 0 < C) :
    ∃ p : BlockParameters tableLimit circleC, 720000*(72*C)^2 ≤ p.k ∧
      10^6*(2*C*retention p.Q p.J) ≤ p.K ∧ 100*p.H₀*(2*C*retention p.Q p.J) < p.s ∧
      extra p.K p.D p.M ≤ p.H₀ := by
  let k : ℕ := 10^12 + 720000*(72*C)^2
  let J := k+2
  let Q := (k*J)^2
  let den := retention Q J
  let globalDen := 2*C*den
  let K := 10^6*globalDen
  let E := 100*K
  let M := 8*K*(2*E)+1
  let D := 2*E+4*M
  let r := 2*((2*K*D)^2)^2
  let H₀ := 100*tableLimit (4*r)*M^4+extra K D M+1
  let s := 2*J^2 + 4096*Q^19*J + 4*Q^2*J + circleC*k^3*(4*Q^2*J)^4 +
    100*H₀*globalDen + 1
  let F := 2*s^6
  have hk : 0 < k := by dsimp only [k]; omega
  have hj : 0 < J := by dsimp only [J]; omega
  have hq : 0 < Q := pow_pos (Nat.mul_pos hk hj) _
  have hd : 0 < den := by dsimp only [den,retention]; positivity
  have den_le : den ≤ globalDen := by
    change den ≤ 2*C*den
    simpa only [one_mul] using Nat.mul_le_mul_right den (show 1 ≤ 2*C by omega)
  have hK : 0 < K := Nat.mul_pos (by decide) (hd.trans_le den_le)
  have hE : 0 < E := Nat.mul_pos (by decide) hK
  have hM : 0 < M := Nat.zero_lt_succ _
  have hs : 0 < s := Nat.zero_lt_succ _
  have hF : 0 < F := Nat.mul_pos (by decide) (pow_pos hs _)
  have scale : 100*H₀*globalDen < s := by dsimp only [s]; omega
  let p : BlockParameters tableLimit circleC := {
    k := k, J := J, Q := Q, K := K, E := E, M := M, D := D, r := r, H₀ := H₀, s := s, F := F
    kLarge := Nat.le_add_right _ _
    jLarge := by dsimp only [J]; omega
    qEq := rfl
    positive := ⟨hj,hq,hd,hK,hM,hs,hF,hE⟩
    constants := ⟨Nat.mul_le_mul_left _ den_le,rfl,Nat.lt_succ_self _,
      Nat.le_add_right _ _,Nat.le_add_left _ _,le_rfl⟩
    scaleRoom := ⟨by dsimp [H₀]; omega,(Nat.mul_le_mul_left (100*H₀) den_le).trans_lt scale⟩
    sampleRoom := by dsimp only [s]; omega
    listRoom := le_rfl }
  exact ⟨p,Nat.le_add_left _ _,le_rfl,scale,by change extra K D M ≤ H₀; dsimp [H₀]; omega⟩

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

def circlePoint (o : ℂ) (r : ℝ) (z : Circle) := o+(r:ℂ)*(z:ℂ)
def pinBase (r : ℝ) (q : ℂ) := ‖q‖^2+r^2
def pinCoeff (r : ℝ) (q : ℂ) := (-2*(r:ℂ))*conj q

theorem pin_projection (q : ℂ) (r : ℝ) (z : Circle) :
    sqDist q ((r:ℂ)*(z:ℂ)) = pinBase r q+(pinCoeff r q*(z:ℂ)).re := by
  rw [sq_formula]
  simp [pinBase,pinCoeff,norm_mul,Circle.norm_coe,sq_abs,Complex.mul_re,Complex.mul_im]
  ring

theorem pin_projection_reversed (o : ℂ) (r t : ℝ) (x y : Circle) :
    sqDist (circlePoint o r x) ((t:ℂ)*(y:ℂ)) =
      pinBase r ((t:ℂ)*(y:ℂ)-o)+(pinCoeff r ((t:ℂ)*(y:ℂ)-o)*(x:ℂ)).re := by
  rw [←pin_projection]
  change dist (o+(r:ℂ)*(x:ℂ)) ((t:ℂ)*(y:ℂ))^2 = dist ((t:ℂ)*(y:ℂ)-o) ((r:ℂ)*(x:ℂ))^2
  rw [dist_comm (o+_), dist_eq_norm,dist_eq_norm]
  congr 2
  ring

private theorem unit_coe_injective : Function.Injective (fun z : Circle => (z:ℂ)) :=
  fun _ _ h => Circle.ext h

theorem phase_level_card (Y : Finset Circle) (u v c : ℂ) (nu : u≠0)
    (eq : ∀ z ∈ Y, u*(z:ℂ)+v*conj (z:ℂ)+c=0) : Y.card ≤ 2 := by
  rw [←card_image_of_injective Y unit_coe_injective]
  apply nonconstant_projection _ u v c nu
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact Circle.norm_coe _
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact eq z hz

def pinVector (o : ℂ) (t : ℝ) (y : Circle) := (t:ℂ)*(y:ℂ)-o
def sameDirection (z w : ℂ) : Prop := z*conj w=w*conj z

theorem thin_circle_parameters (Y : Finset Circle) (o : ℂ) (t : ℝ) (no : o≠0) (ht : 0 < t)
    (off : ∀ z ∈ Y, pinVector o t z≠0) :
    ∃ S ⊆ Y, Y.card ≤ 4*S.card ∧ (S:Set Circle).Pairwise
      (fun x y => ‖pinVector o t x‖≠‖pinVector o t y‖ ∧
        ¬sameDirection (pinVector o t x) (pinVector o t y)) := by
  let V := pinVector o t
  let bad := fun x y => ‖V x‖=‖V y‖ ∨ sameDirection (V x) (V y)
  letI : DecidableRel bad := fun _ _ => Classical.propDecidable _
  have sy : ∀ x y, bad x y → bad y x := by
    rintro x y (h|h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have nonzero : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  have fan (x : Circle) (hx : x ∈ Y) :
      (Y.filter (fun y => sameDirection (V x) (V y))).card ≤ 2 := by
    let u := (t:ℂ)*conj (V x)
    let v := -(V x*(t:ℂ))
    let c := V x*conj o-o*conj (V x)
    apply phase_level_card _ u v c (mul_ne_zero nonzero (by simpa using off x hx))
    intro z hz
    have h := (mem_filter.mp hz).2
    change V x*conj ((t:ℂ)*(z:ℂ)-o)=((t:ℂ)*(z:ℂ)-o)*conj (V x) at h
    simp only [map_sub,map_mul,Complex.conj_ofReal] at h
    dsimp only [u,v,c]
    linear_combination -h
  have radii (x : Circle) : (Y.filter (fun y => ‖V x‖=‖V y‖)).card ≤ 2 := by
    let Z := Y.filter (fun y => ‖V x‖=‖V y‖)
    let f := fun y : Circle => (t:ℂ)*(y:ℂ)
    have inj : Function.Injective f := fun _ _ h => Circle.ext (mul_left_cancel₀ nonzero h)
    rw [←card_image_of_injective Z inj]
    apply le_trans _ (circle_degree (Z.image f) t (by
      intro p hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
      simp [f,norm_mul,Circle.norm_coe,abs_of_pos ht]) o no (‖V x‖^2))
    apply card_le_card
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨mem_image_of_mem _ hy,?_⟩
    rw [sqDist,dist_comm,dist_eq_norm]
    exact congrArg (·^2) (mem_filter.mp hy).2.symm
  have bound (x : Circle) (hx : x ∈ Y) : (Y.filter (fun y => y=x ∨ bad x y)).card ≤ 4 := by
    have sub : Y.filter (fun y => y=x ∨ bad x y) ⊆
        Y.filter (fun y => ‖V x‖=‖V y‖) ∪ Y.filter (fun y => sameDirection (V x) (V y)) := by
      intro y hy
      obtain ⟨hm,h⟩ := mem_filter.mp hy
      rcases h with rfl | (h|h)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,rfl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (by have := fan x hx; have := radii x; omega))
  obtain ⟨S,sub,clean,size⟩ := select_without_conflicts Y bad sy 4 bound
  exact ⟨S,sub,size,fun x hx y hy diff => not_or.mp (clean hx hy diff)⟩

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem collisions_off_diagonal {α β γ : Type*} [DecidableEq β]
    (X : Finset α) (Y : Finset β) (L : α → β → γ) (d : ℕ)
    (fibres : ∀ y ∈ Y, ∀ x ∈ X, (X.filter (fun z => L z y=L x y)).card ≤ d) :
    distanceCollisions X Y L ≤
      (∑ p ∈ X ×ˢ X, (Y.offDiag.filter (fun q => L p.1 q.1 = L p.2 q.2)).card) +
        X.card*Y.card*d := by
  classical
  let off (p : α × α) := Y.offDiag.filter (fun q => L p.1 q.1=L p.2 q.2)
  let diag (p : α × α) := Y.filter (fun y => L p.2 y=L p.1 y)
  have split (p : α × α) : ((Y ×ˢ Y).filter (fun q => L p.1 q.1 = L p.2 q.2)).card ≤
      (off p).card+(diag p).card := by
    have sub : (Y ×ˢ Y).filter (fun q => L p.1 q.1 = L p.2 q.2) ⊆
        off p ∪ (diag p).image (fun y => (y,y)) := by
      rintro ⟨y,z⟩ h
      obtain ⟨mem,eq⟩ := mem_filter.mp h
      obtain ⟨hy,hz⟩ := mem_product.mp mem
      by_cases same : y=z
      · subst z
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hy,eq.symm⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hz,same⟩,eq⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have diagSum : ∑ p ∈ X ×ˢ X, (diag p).card =
      ∑ x ∈ X, ∑ y ∈ Y, (X.filter (fun z => L z y=L x y)).card := by
    simp only [diag,card_eq_sum_ones,sum_filter,sum_product]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have bound (x : α) (hx : x∈X) : ∑ y ∈ Y, (X.filter (fun z => L z y=L x y)).card ≤ Y.card*d := by
    simpa using sum_le_sum (fun y (hy : y∈Y) => fibres y hy x hx)
  have first := sum_le_sum (fun p (_ : p ∈ X ×ˢ X) => split p)
  rw [sum_add_distrib,diagSum] at first
  exact first.trans (Nat.add_le_add_left (by simpa [Nat.mul_assoc] using sum_le_sum bound) _)

theorem cube_bound_from_grid {n a b E D c k : ℕ} (hn : 0 < n)
    (ha : n ≤ k*a) (hb : n ≤ k*b) (energy : (a*b)^2 ≤ D*E)
    (grid : ∀ s : ℕ, 0 < s → E ≤ c*n^2*(n/s+1+s^2)) :
    n^4 ≤ (10*c*k^4)^3*D^3 := by
  let s := Nat.nthRoot 3 n
  have hs : 0 < s := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr (by change 1 ≤ n; omega)
  have low : s^3 ≤ n := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have high := Nat.lt_pow_nthRoot_add_one (by decide : 3≠0) n
  change n < (s+1)^3 at high
  have twice : s+1 ≤ 2*s := by omega
  have factor : n/s < 8*s^2 := (Nat.div_lt_iff_lt_mul hs).mpr (by
    calc n < (s+1)^3 := high
         _ ≤ (2*s)^3 := Nat.pow_le_pow_left twice _
         _ = _ := by ring)
  have room : n/s+1+s^2 ≤ 10*s^2 := by omega
  have eg := (grid s hs).trans (Nat.mul_le_mul_left _ room)
  have ab := Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) 2
  have two : n^2 ≤ (10*c*k^4)*D*s^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=n^2) _ (pow_pos hn _)
    calc
      n^2*n^2 = (n*n)^2 := by ring
      _ ≤ ((k*a)*(k*b))^2 := ab
      _ = k^4*(a*b)^2 := by ring
      _ ≤ k^4*(D*E) := Nat.mul_le_mul_left _ energy
      _ ≤ k^4*(D*((c*n^2)*(10*s^2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ eg)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right (c:=n^2) _ (pow_pos hn _)
  calc
    _ = (n^2)^3 := by ring
    _ ≤ ((10*c*k^4)*D*s^2)^3 := Nat.pow_le_pow_left two 3
    _ = ((10*c*k^4)^3*D^3)*(s^3)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2)

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

private theorem coeff_independent (r : ℝ) (hr : 0 < r) (z w : ℂ) (hn : ¬sameDirection z w) :
    pinCoeff r z*conj (pinCoeff r w)-pinCoeff r w*conj (pinCoeff r z)≠0 := by
  have scale : (-2*(r:ℂ))^2≠0 := by exact_mod_cast pow_ne_zero 2 (mul_ne_zero (by norm_num : (-2:ℝ)≠0) hr.ne')
  intro eq
  apply hn
  apply mul_left_cancel₀ scale
  simp only [pinCoeff,map_mul,map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_conj] at eq
  change (-2*(r:ℂ))^2*(z*conj w)=(-2*(r:ℂ))^2*(w*conj z)
  linear_combination -eq

def crossSquared (o : ℂ) (r t : ℝ) (x y : Circle) := sqDist (circlePoint o r x) ((t:ℂ)*(y:ℂ))

theorem nonconcentric_collisions (X Y : Finset Circle) (o : ℂ) (r t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (offX : ∀ x ∈ X, circlePoint o r x≠0) (offY : ∀ y ∈ Y, pinVector o t y≠0)
    (good : (Y:Set Circle).Pairwise (fun x y => ‖pinVector o t x‖≠‖pinVector o t y‖ ∧
      ¬sameDirection (pinVector o t x) (pinVector o t y))) (s : ℕ) (hs : 0 < s) :
    distanceCollisions X Y (crossSquared o r t) ≤
      (X.card*X.card)*((Y.card/s+1)*2+(Y.card/s+1)*2) + (Y.card*Y.card)*(s*s)*4 + X.card*Y.card*2 := by
  let L := crossSquared o r t
  let V := pinVector o t
  let U (y : Circle) := pinCoeff r (V y)
  let base (y : Circle) := pinBase r (V y)
  let C := X ×ˢ X
  have scale : (-2*(r:ℂ))≠0 := by exact_mod_cast mul_ne_zero (by norm_num : (-2:ℝ)≠0) hr.ne'
  have nU (y) (hy : y∈Y) : U y≠0 := mul_ne_zero scale (by simpa using offY y hy)
  have injectU : Function.Injective U := by
    intro x y eq
    have v : conj (V x)=conj (V y) := mul_left_cancel₀ scale eq
    have eq' : (t:ℂ)*(x:ℂ)-o=(t:ℂ)*(y:ℂ)-o := (starRingEnd ℂ).injective v
    exact Circle.ext (mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℂ)≠0) (sub_left_inj.mp eq'))
  have pinned (p : Circle × Circle) (y : Circle × Circle) (eq : L p.1 y.1=L p.2 y.2) :
      (U y.1*(p.1:ℂ)).re-(U y.2*(p.2:ℂ)).re=base y.2-base y.1 := by
    change crossSquared o r t p.1 y.1=crossSquared o r t p.2 y.2 at eq
    simp only [crossSquared,pin_projection_reversed] at eq
    dsimp only [U,base,V,pinVector]
    linarith
  let a (x : Circle) := pinBase t (circlePoint o r x)
  let u (x : Circle) := pinCoeff t (circlePoint o r x)
  have proj (x y : Circle) : L x y=a x+(u x*(y:ℂ)).re := pin_projection ..
  have nu (x : Circle) (hx : x∈X) : u x≠0 := mul_ne_zero
    (by exact_mod_cast mul_ne_zero (by norm_num : (-2:ℝ)≠0) ht.ne') (by simpa using offX x hx)
  have inc := circle_grid_incidence Y Y Y.offDiag C (fun p => a p.1) (fun p => a p.2)
    (fun p => u p.1) (fun p => u p.2) s 4 hs (fun p hp =>
      mem_product.mpr ⟨(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1⟩)
    (fun _ hp => nu _ (mem_product.mp hp).1) (fun _ hp => nu _ (mem_product.mp hp).2) (by
      intro p hp q hq diff
      obtain ⟨h1,h2,neq⟩ := mem_offDiag.mp hp
      obtain ⟨h3,h4,_⟩ := mem_offDiag.mp hq
      have delta : base p.2-base p.1≠0 := by
        intro hz
        have hnorm := (good h1 h2 neq).1
        apply hnorm
        dsimp only [base,pinBase] at hz
        nlinarith [norm_nonneg (V p.1),norm_nonneg (V p.2)]
      apply projection_pair_cap _ (U p.1) (U p.2) (U q.1) (U q.2)
        (base p.2-base p.1) (base q.2-base q.1) (nU _ h1) (nU _ h2) (Or.inl delta)
      · by_cases same : p.2=q.2
        · exact Or.inr ⟨congrArg U same,fun h => diff (Prod.ext (injectU h) same)⟩
        · exact Or.inl (coeff_independent r hr _ _ (good h2 h4 same).2)
      · intro z hz
        apply pinned
        simpa only [proj] using (mem_filter.mp hz).2.1
      · intro z hz
        apply pinned
        simpa only [proj] using (mem_filter.mp hz).2.2)
  have fibre (y : Circle) (hy : y ∈ Y) (x : Circle) (_hx : x∈X) : (X.filter (fun z => L z y=L x y)).card ≤ 2 := by
    let W := X.filter (fun z => L z y=L x y)
    let f := fun z : Circle => (r:ℂ)*(z:ℂ)
    have inj : Function.Injective f := fun _ _ eq =>
      Circle.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℂ)≠0) eq)
    rw [← card_image_of_injective W inj]
    apply le_trans _ (circle_degree (W.image f) r (by
      intro z hz; obtain ⟨w,hw,rfl⟩ := mem_image.mp hz; simp [f,norm_mul,Circle.norm_coe,abs_of_pos hr])
      (V y) (offY y hy) (L x y))
    apply card_le_card
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨mem_image_of_mem _ hw,?_⟩
    change sqDist (V y) ((r:ℂ)*(w:ℂ))=L x y
    rw [pin_projection]
    exact (pin_projection_reversed o r t w y).symm.trans (mem_filter.mp hw).2
  have total := collisions_off_diagonal X Y L 2 fibre
  have off : Y.offDiag.card ≤ Y.card*Y.card := (card_le_card (show Y.offDiag ⊆ Y ×ˢ Y from
    fun p h => mem_product.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩)).trans_eq (card_product _ _)
  rw [show C.card=X.card*X.card from card_product ..] at inc
  apply total.trans
  apply Nat.add_le_add_right
  simp only [proj]
  exact inc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right (s*s) off)) _)

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem remove_one_value {α β : Type*} (S : Finset α) (f : α → β) (v : β)
    (inj : Function.Injective f) : S.card ≤ (S.filter (fun z => f z≠v)).card+1 := by
  have partition := card_filter_add_card_filter_not (s:=S) (fun z => f z≠v)
  have small : (S.filter (fun z => ¬ f z≠v)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact inj ((not_not.mp (mem_filter.mp hx).2).trans (not_not.mp (mem_filter.mp hy).2).symm)
  omega

private theorem radius_phase (o : ℂ) (r : ℝ) (q : ℂ) (rad : dist q o=r) :
    (r:ℂ)*(phase (q-o):ℂ)=q-o := by
  rw [←rad,dist_eq_norm]
  exact Complex.norm_mul_exp_arg_mul_I _

private theorem circle_phases_count (A : Finset ℂ) (o : ℂ) (r : ℝ)
    (rad : ∀ a ∈ A, dist a o=r) : (A.image (fun a => phase (a-o))).card=A.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have same := congrArg (fun z : Circle => (r:ℂ)*(z:ℂ)) eq
  change (r:ℂ)*(phase (x-o):ℂ)=(r:ℂ)*(phase (y-o):ℂ) at same
  rwa [radius_phase o r x (rad _ hx),radius_phase o r y (rad _ hy),sub_left_inj] at same

theorem two_circles_input :
    ∃ C : ℕ, 0 < C ∧ ∀ (A B : Finset ℂ) (o p : ℂ) (r t : ℝ),
      o≠p → 0 < r → 0 < t → Disjoint A B → A.card=B.card →
      (∀ a ∈ A, dist a o=r) → (∀ b ∈ B, dist b p=t) →
      A.card^4 ≤ C*(lengths A B).card^3 := by
  let K : ℕ := (10*8*8^4)^3
  refine ⟨K,by decide,?_⟩
  intro A B o p r t diff hr ht _disjoint same radA radB
  let n := A.card
  by_cases many : 2 ≤ n
  swap
  · by_cases zero : n=0
    · change n^4 ≤ _; simp [zero]
    have n1 : A.card=1 := by change n=1; omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    have pos : 0 < (lengths A B).card := card_pos.mpr
      ⟨_,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
    rw [n1,one_pow]
    exact Nat.mul_pos (by decide) (pow_pos pos _)
  let d := o-p
  let X₀ := A.image (fun a => phase (a-o))
  let Y₀ := B.image (fun b => phase (b-p))
  let X := X₀.filter (fun x => circlePoint d r x≠0)
  let Y := Y₀.filter (fun y => pinVector d t y≠0)
  have nx : X₀.card=n := circle_phases_count _ _ _ radA
  have ny : Y₀.card=n := (circle_phases_count _ _ _ radB).trans same.symm
  have xi : Function.Injective (circlePoint d r) := fun _ _ eq =>
    Circle.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℂ)≠0) (add_left_cancel eq))
  have yi : Function.Injective (pinVector d t) := fun _ _ eq =>
    Circle.ext (mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℂ)≠0) (sub_left_inj.mp eq))
  have xs := remove_one_value X₀ (circlePoint d r) 0 xi
  have ys := remove_one_value Y₀ (pinVector d t) 0 yi
  change X₀.card ≤ X.card+1 at xs
  change Y₀.card ≤ Y.card+1 at ys
  obtain ⟨S,sub,dense,clean⟩ := thin_circle_parameters Y d t (sub_ne_zero.mpr diff) ht
    (fun y hy => (mem_filter.mp hy).2)
  let L := crossSquared d r t
  let E := distanceCollisions X S L
  let D := ((X ×ˢ S).image (fun z => L z.1 z.2)).card
  have xcap : X.card ≤ n := (card_filter_le ..).trans_eq nx
  have scap : S.card ≤ n := (card_le_card sub).trans ((card_filter_le ..).trans_eq ny)
  have energy : (X.card*S.card)^2 ≤ D*E := palette_times_collisions X S L
  have subset : (X ×ˢ S).image (fun z => L z.1 z.2) ⊆ (lengths A B).image (·^2) := by
    intro w hw
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_filter.mp (sub hy)).1
    refine mem_image.mpr ⟨dist a b,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
    dsimp only [L,crossSquared,circlePoint,sqDist,d]
    rw [radius_phase _ _ _ (radA _ ha),radius_phase _ _ _ (radB _ hb)]
    rw [dist_eq_norm,dist_eq_norm]
    congr 2; ring
  have palette : D ≤ (lengths A B).card := (card_le_card subset).trans card_image_le
  have grid (s : ℕ) (hs : 0 < s) : E ≤ 8*n^2*(n/s+1+s^2) := by
    have h := nonconcentric_collisions X S d r t hr ht (fun x hx => (mem_filter.mp hx).2)
      (fun y hy => (mem_filter.mp (sub hy)).2) clean s hs
    apply h.trans
    calc
      _ ≤ n^2*((n/s+1)*2+(n/s+1)*2) + n^2*(s*s)*4 + n^2*2 := by
        simp only [pow_two]
        gcongr <;> first | exact xcap | exact scap
      _ ≤ _ := by nlinarith only [Nat.zero_le (n^2*(n/s)),Nat.zero_le (n^2*s^2),Nat.zero_le (n^2)]
  have result := cube_bound_from_grid (n:=n) (c:=8) (k:=8) (by omega) (by omega : n ≤ 8*X.card)
    (by omega : n ≤ 8*S.card) energy grid
  exact result.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left palette 3))

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

def Good (H : EarlierSections) (w i j : ℕ) : Prop :=
  i ≠ j ∧ (palette H.R H.z (block w i) (block w j)).card ≤ H.K*w

def badPairs (H : EarlierSections) (b w : ℕ) : Finset (ℕ × ℕ) :=
  (range b ×ˢ range b).filter fun q => ¬Good H w q.1 q.2

private theorem charge_bound {α β : Type*} [DecidableEq β] (F : Finset α) (B : Finset β)
    (tiles : α → Finset β) (cost : β → ℕ) (cover : ∀ f ∈ F, tiles f ⊆ B)
    (overlap : ∀ z ∈ B, (F.filter (fun f => z ∈ tiles f)).card ≤ 9) :
    (∑ f ∈ F, ∑ z ∈ tiles f, cost z) ≤ 9*∑ z ∈ B, cost z := by
  have row (f) (hf : f ∈ F) :
      (∑ z ∈ tiles f, cost z) = ∑ z ∈ B, if z ∈ tiles f then cost z else 0 := by
    rw [← sum_filter]
    congr 1
    ext z
    simp only [mem_filter]
    exact ⟨fun hz => ⟨cover f hf hz,hz⟩,And.right⟩
  calc _ = ∑ f ∈ F, ∑ z ∈ B, if z ∈ tiles f then cost z else 0 := sum_congr rfl row
       _ = ∑ z ∈ B, ∑ f ∈ F, if z ∈ tiles f then cost z else 0 := sum_comm
       _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro z hz
        simpa only [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] using
          (Nat.mul_le_mul_right (cost z) (overlap z hz))

private theorem fringe_bound (b : ℕ) (bad : Finset (ℕ×ℕ))
    (belongs : bad ⊆ range b ×ˢ range b)
    (marginal : ∀ p ∈ bad, p.1=0 ∨ b ≤ p.1+1 ∨ p.2=0 ∨ b ≤ p.2+1 ∨
      (p.1 < p.2+3 ∧ p.2 < p.1+3)) : bad.card ≤ 9*b := by
  let E : Finset ℕ := {0,b-1}
  let band := (range b ×ˢ range b).filter (fun p => p.1 < p.2+3 ∧ p.2 < p.1+3)
  have sub : bad ⊆ ((E ×ˢ range b) ∪ (range b ×ˢ E)) ∪ band := by
    intro p hp
    obtain ⟨i,j⟩ := mem_product.mp (belongs hp)
    have bi := mem_range.mp i; have bj := mem_range.mp j
    rcases marginal p hp with h|h|h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨by simp [E,h],j⟩))
    · have eq : p.1=b-1 := by omega
      exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨by simp [E,eq],j⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨i,by simp [E,h]⟩))
    · have eq : p.2=b-1 := by omega
      exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨i,by simp [E,eq]⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨belongs hp,h⟩)
  have width : band.card ≤ (range b ×ˢ range 5).card := by
    apply card_le_card_of_injOn (fun q : ℕ×ℕ => (q.1,q.2+2-q.1))
    · intro q h
      obtain ⟨mem,x,y⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨(mem_product.mp mem).1,mem_range.mpr (by dsimp; omega)⟩
    · intro q h t ht eq
      obtain ⟨_,q1,q2⟩ := mem_filter.mp h
      obtain ⟨_,t1,t2⟩ := mem_filter.mp ht
      obtain ⟨first,last⟩ := Prod.mk.inj eq
      exact Prod.ext first (by omega)
  have ce : E.card ≤ 2 := by simpa [E] using (Finset.card_insert_le 0 ({b-1} : Finset ℕ))
  have a := card_union_le (E ×ˢ range b) (range b ×ˢ E)
  have c := card_union_le ((E ×ˢ range b) ∪ (range b ×ˢ E)) band
  have h := card_le_card sub
  simp only [card_product,card_range] at a width
  have e1 := Nat.mul_le_mul_right b ce; have e2 := Nat.mul_le_mul_left b ce
  omega

theorem paddedEstimate (H : EarlierSections) {b w : ℕ} (hw : 0 < w)
    (hN : b*w ≤ H.L) (hL : H.L ≤ 2*(b*w)) (hb : 10^6 ≤ b) :
    1000*(badPairs H b w).card < b^2 := by
  let B := badPairs H b w
  let eligible (p : ℕ×ℕ) := 0 < p.1 ∧ p.1+1 < b ∧ 0 < p.2 ∧ p.2+1 < b ∧
      (p.1+3 ≤ p.2 ∨ p.2+3 ≤ p.1)
  let I := B.filter eligible
  let tiles (p : ℕ×ℕ) := pad H.L w p.1 ×ˢ pad H.L w p.2
  have legal {p : ℕ×ℕ} (h : p ∈ B) : p ∈ range b ×ˢ range b :=
    (mem_filter.mp h).1
  have boundary : (B \ I).card ≤ 9*b := by
    apply fringe_bound b _ (fun p h => legal (mem_sdiff.mp h).1)
    intro p h
    obtain ⟨hp,out⟩ := mem_sdiff.mp h
    have ne : ¬eligible p := fun e => out (mem_filter.mpr ⟨hp,e⟩)
    dsimp only [eligible] at ne
    omega
  have lower (p : ℕ×ℕ) (hp : p∈I) : H.K*w*w ≤ ∑ z ∈ tiles p, H.weight z := by
    obtain ⟨bad,apart⟩ := mem_filter.mp hp
    obtain ⟨oi,ei,oj,ej,separated⟩ := apart
    have dist : p.1≠p.2 := by omega
    have high : H.K*w < (palette H.R H.z (block w p.1) (block w p.2)).card := by
      by_contra! h
      exact (mem_filter.mp bad).2 ⟨dist,h⟩
    calc H.K*w*w = w*(H.K*w) := Nat.mul_comm ..
         _ ≤ _ := (Nat.mul_le_mul_left w (show H.K*w ≤ (palette H.R H.z (block w p.1) (block w p.2)).card-1 by omega)).trans
           (H.corner w _ _ hw oi oj ((Nat.mul_le_mul_right w ei).trans hN)
             ((Nat.mul_le_mul_right w ej).trans hN) separated)
  have upper := charge_bound I (range H.L ×ˢ range H.L) tiles H.weight
    (fun p _ z hz => mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hz).1).1,
      (mem_filter.mp (mem_product.mp hz).2).1⟩) (by
      intro z _
      let box (x : ℕ) := Icc (x/w-1) (x/w+1)
      have center {x i : ℕ} (h : x ∈ pad H.L w i) : i ∈ box x := by
        obtain ⟨_,l,r⟩ := mem_filter.mp h
        apply mem_Icc.mpr; omega
      have cn (x : ℕ) : (box x).card ≤ 3 := by simp [box,Nat.card_Icc]; omega
      have incl : I.filter (fun p => z ∈ tiles p) ⊆ box z.1 ×ˢ box z.2 := by
        intro p h
        obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp h).2
        exact mem_product.mpr ⟨center l,center r⟩
      exact (card_le_card incl).trans (by rw [card_product]; exact Nat.mul_le_mul (cn _) (cn _)))
  have scale : I.card*(H.K*w*w) ≤ 9*(4*H.L*H.m) :=
    (by simpa using sum_le_sum lower : I.card*(H.K*w*w) ≤ _).trans
      (upper.trans (Nat.mul_le_mul_left 9 H.variation))
  have mass : H.m ≤ H.density * H.L := by have := H.chain.1; have := H.rankCount; omega
  have budget := Nat.mul_le_mul hL (mass.trans (Nat.mul_le_mul_left H.density hL))
  have fixed := H.constants.1
  have ample : 1000000*I.card ≤ 144*b^2 := by
    have scaleK := Nat.mul_le_mul_left (I.card*w^2) fixed
    apply Nat.le_of_mul_le_mul_right (c:=H.density*w^2) _ (Nat.mul_pos H.positive.2.1 (pow_pos hw _))
    nlinarith only [scale,scaleK,budget]
  have sizes := card_sdiff_add_card_eq_card (show I ⊆ B from filter_subset ..)
  change 1000*B.card < b^2
  have large := Nat.mul_le_mul_right b hb
  have bp : b > 0 := by omega
  nlinarith only [sizes,boundary,ample,large,bp]

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

def groupAt (H : EarlierSections) (w i : ℕ) (a : ℝ) := (block w i).filter (H.R · = a)
def Rich (H : EarlierSections) (k w i : ℕ) := ∃ a : ℝ, w ≤ k*(groupAt H w i a).card
def richSet (H : EarlierSections) (k b w : ℕ) := (range b).filter (Rich H k w)
def lights (H : EarlierSections) (b w : ℕ) := (range b).filter fun i => ¬Rich H H.E w i

theorem group_cap (H : EarlierSections) {b w i : ℕ} (hi : i < b) (fit : b*w ≤ H.L) (a : ℝ) :
    4000000*(2*H.E)*H.density*(groupAt H w i a).card ≤ H.n :=
  (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
    (block_in ((Nat.mul_le_mul_right w hi).trans fit))))).trans (H.occupancy a)

private theorem frontier (level : ℕ → ℕ → Prop) (depth b : ℕ)
    (top : ¬level b (2^depth)) (leaves : level (b*2^depth) 1) :
    ∃ k v, 0 < v ∧ k*(2*v)=b*2^depth ∧ ¬level k (2*v) ∧ level (2*k) v := by
  induction depth generalizing b with
  | zero => exact (top (by simpa using leaves)).elim
  | succ n ih =>
    by_cases h : level (2*b) (2^n)
    · exact ⟨b,2^n,by positivity,by ring,by simpa [pow_succ'] using top,h⟩
    · have eq : (2*b)*2^n=b*2^(n+1) := by ring
      obtain ⟨k,v,pos,vol,dark,bright⟩ := ih (2*b) h (eq.symm ▸ leaves)
      exact ⟨k,v,pos,vol.trans eq,dark,bright⟩

private theorem ascend (H : EarlierSections) {b v : ℕ} (pos : 0 < v) :
    (richSet H H.E (2*b) v).card ≤ 2*(richSet H (2*H.E) b (2*v)).card := by
  let kids := richSet H H.E (2*b) v
  let parents := richSet H (2*H.E) b (2*v)
  have parent (j) (hj : j ∈ kids) : j/2 ∈ parents := by
    obtain ⟨inRange,a,weight⟩ := mem_filter.mp hj
    have idx := mem_range.mp inRange
    have maps : block v j ⊆ block (2*v) (j/2) := by
      intro x hx
      apply (member_block (show 0 < 2*v by omega)).mpr
      rw [Nat.mul_comm 2 v,←Nat.div_div_eq_div_mul,(member_block pos).mp hx]
    have cap := Nat.mul_le_mul_left H.E (card_le_card (filter_subset_filter (H.R · = a) maps))
    change H.E*(groupAt H v j a).card ≤ H.E*(groupAt H (2*v) (j/2) a).card at cap
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),a,by nlinarith only [weight,cap]⟩
  have cover : kids ⊆ parents.biUnion (fun j => block 2 j) := fun j hj =>
    mem_biUnion.mpr ⟨j/2,parent j hj,(member_block (by decide : 0 < 2)).mpr rfl⟩
  exact (card_le_card cover).trans (card_biUnion_le.trans (by simp [parents,Nat.mul_comm]))

private theorem dark_cost (H : EarlierSections) {w b} (pos : 0 < w) (fit : b*w ≤ H.L) :
    (lights H b w).card ≤ (changes H.R H.L).card := by
  have one : 1 ≤ H.E := by have := H.constants.2.1; have := H.positive.2.2.2.1; omega
  have pays (i) (hi : i ∈ lights H b w) :
      ∃ p ∈ changes H.R H.L, p/w=i := by
    obtain ⟨inRange,dark⟩ := mem_filter.mp hi
    have full := (Nat.mul_le_mul_right w (mem_range.mp inRange)).trans fit
    have changesHere : ∃ d, d < w ∧ H.R (i*w+d)≠H.R (i*w) := by
      by_contra! flat
      apply dark
      refine ⟨H.R (i*w),?_⟩
      have eq : groupAt H w i (H.R (i*w)) = block w i := by
        apply filter_eq_self.mpr
        intro x hx
        obtain ⟨lo,up⟩ := mem_Ico.mp hx
        rw [Nat.add_mul,one_mul] at up
        simpa [Nat.add_sub_of_le lo] using flat (x-i*w) (by omega)
      rw [eq,card_block]
      simpa using Nat.mul_le_mul_right w one
    let n := Nat.find changesHere
    obtain ⟨bound,first⟩ := Nat.find_spec changesHere
    change n < w at bound
    change H.R (i*w+n)≠H.R (i*w) at first
    have positive : 0 < n := by
      by_contra! h
      have en : n=0 := by omega
      rw [en,Nat.add_zero] at first
      exact first rfl
    have prev : H.R (i*w+(n-1))=H.R (i*w) := by
      by_contra h
      have below := Nat.find_min' changesHere (show n-1 < w ∧ _ from ⟨by omega,h⟩)
      change n ≤ n-1 at below
      omega
    let p := i*w+(n-1)
    have inc : p+1=i*w+n := by dsimp [p]; omega
    have inside : p+1 < (i+1)*w := by rw [inc,Nat.add_mul,one_mul]; omega
    have lim := inside.trans_le full
    refine ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),lim,?_⟩,(member_block pos).mp ?_⟩
    · rw [inc]; exact fun eq => first (eq.symm.trans prev)
    · exact mem_Ico.mpr ⟨Nat.le_add_right ..,by omega⟩
  exact (card_le_card (show lights H b w ⊆ (changes H.R H.L).image (·/w) from
    fun i hi => mem_image.mpr (pays i hi))).trans card_image_le

set_option maxHeartbeats 1200000 in
theorem chosenScale (H : EarlierSections) :
    ∃ b w : ℕ, 0 < w ∧ H.H₀ < w ∧ 10^6 ≤ b ∧ b*w ≤ H.L ∧ H.L ≤ 2*(b*w) ∧
      b ≤ 2*(richSet H (2*H.E) b w).card ∧ b ≤ 2*(lights H b w).card := by
  obtain ⟨hn,hd,_,hk,_⟩ := H.positive
  have Epos : 0 < H.E := by have := H.constants.2.1; omega
  obtain ⟨density,changeLimit⟩ := H.chain
  have alive : H.L≠0 := by intro z; simp [z] at density; omega
  let n := H.L.log2
  let N := 2^n
  have fits : N ≤ H.L := Nat.log2_self_le alive
  have trim : H.L < 2*N := by
    simpa [N,pow_succ'] using (Nat.log2_lt alive).mp (show H.L.log2 < n+1 from Nat.lt_succ_self _)
  have Npos : 0 < N := pow_pos (by decide) _
  let level b w := b ≤ 2*(richSet H H.E b w).card
  have root : ¬level 1 N := by
    intro hit
    change 1 ≤ 2*(richSet H H.E 1 N).card at hit
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (richSet H H.E 1 N).card by omega)
    obtain ⟨inRange,a,mass⟩ := mem_filter.mp hi
    have cap := group_cap H (mem_range.mp inRange) (by simpa using fits : 1*N ≤ H.L) a
    have lower := Nat.mul_le_mul_left (8000000*H.density) mass
    have upper := Nat.mul_lt_mul_of_pos_left trim hd
    nlinarith only [cap,lower,upper,density,Nat.mul_pos hd Npos]
  have leaf : level (1*2^n) 1 := by
    have eq : richSet H H.E (1*2^n) 1 = range (1*2^n) := by
      apply filter_eq_self.mpr
      intro i _
      have h : i ∈ groupAt H 1 i (H.R i) := by simp [groupAt,block]
      have nonempty := card_pos.mpr ⟨i,h⟩
      exact ⟨_,by nlinarith [Nat.mul_le_mul (show 1 ≤ H.E from Epos) nonempty]⟩
    change _ ≤ 2*(richSet H H.E _ 1).card
    rw [eq,card_range]; omega
  obtain ⟨b,v,vpos,count,dark,kids⟩ := frontier level n 1 root leaf
  let w := 2*v
  have volume : b*w=N := by simpa [w,N] using count
  have full : b*w ≤ H.L := volume ▸ fits
  have close : H.L < 2*(b*w) := volume ▸ trim
  have bpos : 0 < b := by
    by_contra! h
    have z : b=0 := by omega
    rw [z,Nat.zero_mul] at volume
    omega
  have wpos : 0 < w := by dsimp [w]; omega
  have rich : b ≤ 2*(richSet H (2*H.E) b w).card := by
    change 2*b ≤ 2*(richSet H H.E (2*b) v).card at kids
    have h := ascend H (b:=b) vpos
    change _ ≤ 2*(richSet H (2*H.E) b w).card at h
    omega
  have lightsCount : b ≤ 2*(lights H b w).card := by
    change ¬b ≤ 2*(richSet H H.E b w).card at dark
    have partition := card_filter_add_card_filter_not (s:=range b) (Rich H H.E w)
    change (richSet H H.E b w).card+(lights H b w).card=(range b).card at partition
    rw [card_range] at partition; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (richSet H (2*H.E) b w).card by omega)
  obtain ⟨atBlock,a,enough⟩ := mem_filter.mp hi
  have cap := group_cap H (mem_range.mp atBlock) full a
  have ub := Nat.mul_lt_mul_of_pos_left close hd
  have capital := Nat.mul_le_mul_left (4000000*H.density) enough
  have many : 4000000*(H.density*w) < (2*b)*(H.density*w) := by
    nlinarith only [cap,ub,capital,density]
  have nb := Nat.lt_of_mul_lt_mul_right many
  have width : H.H₀ < w := by
    have low := dark_cost H wpos full
    have h : b ≤ 2*(changes H.R H.L).card := by omega
    have nonempty : 0 < (changes H.R H.L).card := by omega
    by_contra! lowW
    have vw := Nat.mul_le_mul h lowW
    have hs := Nat.mul_lt_mul_of_pos_left H.scaleRoom.2 nonempty
    have vv := Nat.mul_le_mul_left (2*H.density) vw
    nlinarith only [density,changeLimit,ub,hs,vv,Nat.zero_le ((changes H.R H.L).card*H.H₀*H.density)]
  exact ⟨b,w,wpos,width,by omega,full,close.le,rich,lightsCount⟩

end
end Erdos132
end

section

namespace Erdos132

theorem parameter_rigidity {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h : (a^2+b^2,a*b) = (c^2+e^2,c*e)) : (a=c ∧ b=e) ∨ (a=e ∧ b=c) := by
  obtain ⟨norm,prod⟩ := Prod.mk.inj h
  have totals : a+b=c+e := (sq_eq_sq₀ (by linarith) (by linarith)).mp
    (by nlinarith only [norm,prod])
  have spans : (a-b)^2=(c-e)^2 := by nlinarith only [norm,prod]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp spans with forward | backward
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

end Erdos132
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

theorem compareTables {H I J P Q a b c e w}
    (hi : Rim H I a) (hj : Rim H J b) (hp : Rim H P c) (hq : Rim H Q e)
    (ri : Ranked H I) (rj : Ranked H J) (rp : Ranked H P) (rq : Ranked H Q)
    (hw : H.H₀ < w) (jd : w ≤ H.D*J.card) (qd : w ≤ H.D*Q.card)
    (ij : (palette H.R H.z I J).card ≤ H.K*w) (pq : (palette H.R H.z P Q).card ≤ H.K*w)
    (neq : (a^2+b^2,a*b) ≠ (c^2+e^2,c*e)) :
    (palette H.R H.z I J ∩ palette H.R H.z P Q).card ≤ w/H.M^4 := by
  apply (Nat.le_div_iff_mul_le (pow_pos H.positive.2.2.2.2 4)).mpr
  rw [Nat.mul_comm]
  have hk := H.positive.2.2.2.1
  have hd : 0 < H.D := by have := H.constants.2.2.2.2.1; have := H.positive.2.2.2.2; omega
  let coef (x y : ℝ) : ℂ := ((-2*x*y : ℝ) : ℂ)
  have normC (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : ‖coef x y‖=2*x*y := by
    simp only [coef,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_neg (by nlinarith [mul_pos hx hy] : -2*x*y < 0)]
    ring
  have nz (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : coef x y≠0 := by
    apply norm_ne_zero_iff.mp
    rw [normC x y hx hy]; positivity
  have diff : a^2+b^2≠c^2+e^2 ∨ ‖coef a b‖≠‖coef c e‖ := by
    rw [normC _ _ hi.pos hj.pos,normC _ _ hp.pos hq.pos]
    by_contra! bad
    exact neq (Prod.ext bad.1 (by linarith [bad.2]))
  have witness {I J a b} (l : Rim H I a) (r : Rim H J b)
      {t} (ht : t ∈ palette H.R H.z I J) :
      ∃ z ∈ I.image H.z / J.image H.z, t=a^2+b^2+(coef a b*(z:ℂ)).re := by
    rw [←angle_image l r] at ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact ⟨z,hz,by simp [table,coef,Complex.mul_re]; ring⟩
  apply compare_finite_tables _ _ _ _ _ _ _ _ _ (nz _ _ hi.pos hj.pos) (nz _ _ hp.pos hq.pos)
    diff w ((2*H.K*H.D)^2) (2*H.K) H.D (H.M^4) (by omega) (by positivity)
    (by positivity) (H.phaseScale.trans hw.le) (hj.phases.symm ▸ jd) (hq.phases.symm ▸ qd) rj rq
  · exact (quotient_bound hi hj).trans (by nlinarith only [ij])
  · exact (quotient_bound hp hq).trans (by nlinarith only [pq])
  · exact fun _ ht => ⟨witness hi hj (mem_inter.mp ht).1,witness hp hq (mem_inter.mp ht).2⟩

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

def colours (H : EarlierSections) (w i : ℕ) := (block w i).image H.R

theorem table_error_room (H : EarlierSections) (w : ℕ) : H.M^4*(w/H.M^4) ≤ w :=
  Nat.mul_div_le ..

def kept (H : EarlierSections) (w i : ℕ) :=
  (colours H w i).filter (fun a => w ≤ 4*H.M*(groupAt H w i a).card)

theorem rim_of_colour {H w i a} (endBlock : (i+1)*w ≤ H.L) (h : a ∈ colours H w i) :
    Rim H (groupAt H w i a) a := by
  obtain ⟨x,hx,eq⟩ := mem_image.mp h
  exact ⟨⟨x,mem_filter.mpr ⟨hx,eq⟩⟩,(filter_subset ..).trans (block_in endBlock),
    fun _ h => (mem_filter.mp h).2⟩

theorem colour_of_rich {H k w i a} (hw : 0 < w) (size : w ≤ k*(groupAt H w i a).card) :
    a ∈ colours H w i := by
  have existsPoint : (groupAt H w i a).Nonempty := by
    by_contra! empty; simp [empty] at size; omega
  obtain ⟨p,hp⟩ := existsPoint
  exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem rank_in_blocks {H w i j a c} (di : (i+1)*w ≤ H.L) (dj : (j+1)*w ≤ H.L)
    (hw : 0 < w) (ha : w ≤ H.D*(groupAt H w i a).card) (hc : w ≤ H.D*(groupAt H w j c).card)
    (hg : Good H w i j) : Ranked H (groupAt H w i a) := by
  apply angularRank (rim_of_colour di (colour_of_rich hw ha)) (rim_of_colour dj (colour_of_rich hw hc)) ha hc
  exact (card_le_card (palette_mono H (filter_subset ..) (filter_subset ..))).trans hg.2

theorem few_colours {H w i j c} (di : (i+1)*w ≤ H.L) (dj : (j+1)*w ≤ H.L)
    (hw : H.H₀ < w) (hc : w ≤ (2*H.E)*(groupAt H w j c).card)
    (rank : Ranked H (groupAt H w j c)) (good : Good H w i j) : (colours H w i).card < H.M := by
  by_contra! large
  obtain ⟨A,inside,count⟩ := exists_subset_card_eq large
  let J := groupAt H w j c
  let V := palette H.R H.z (block w i) (block w j)
  have partner := rim_of_colour dj (colour_of_rich (Nat.zero_lt_of_lt hw) hc)
  choose! point member rad using fun a (h : a ∈ A) => mem_image.mp (inside h)
  let T (a : ℝ) := palette H.R H.z {point a} J
  have atom (a) (ha : a∈A) : Rim H {point a} a := by
    refine ⟨singleton_nonempty _,singleton_subset_iff.mpr (block_in di (member a ha)),?_⟩
    simpa using rad a ha
  have cover (a) (ha : a∈A) : T a ⊆ V :=
    palette_mono H (singleton_subset_iff.mpr (member a ha)) (filter_subset ..)
  have res (a) (ha : a∈A) : (T a).card ≤ H.K*w := (card_le_card (cover a ha)).trans good.2
  have sep (a) (ha : a∈A) (d) (hd : d∈A) (ne : a≠d) : (T a ∩ T d).card ≤ w/H.M^4 := by
    have big : w ≤ H.D*J.card := hc.trans (Nat.mul_le_mul_right _ H.constants.2.2.2.1)
    apply compareTables (atom _ ha) partner (atom _ hd) partner (single_ranked H _) rank
      (single_ranked H _) rank hw big big (res _ ha) (res _ hd)
    intro eq
    have prod := congrArg Prod.snd eq
    exact ne (mul_right_cancel₀ partner.pos.ne' prod)
  have upper := overlap_in A T V _ cover sep
  have mass (a) (ha : a∈A) : w ≤ (4*H.E)*(T a).card := by
    have twice := palette_right (atom _ ha) partner
    have scale := Nat.mul_le_mul_left (2*H.E) twice
    change J.card ≤ (T a).card*2 at twice
    exact hc.trans (by nlinarith only [scale])
  have lower := sum_floor A (fun a => 4*H.E*(T a).card) w mass
  rw [←mul_sum,count] at lower
  rw [count] at upper
  have mp := H.positive.2.2.2.2
  have powers : H.M^2 ≤ H.M^4 := Nat.pow_le_pow_right mp (by decide)
  have floor : H.M^2*(w/H.M^4) ≤ w :=
    (Nat.mul_le_mul_right _ powers).trans (by simpa [Nat.mul_comm] using Nat.div_mul_le_self w (H.M^4))
  have total := lower.trans (Nat.mul_le_mul_left (4*H.E) (upper.trans (Nat.add_le_add good.2 floor)))
  have growth := H.constants.2.2.1
  have positive := H.positive.2.2.2.1
  have step : 4*H.E*(H.K+1) < H.M := by
    nlinarith only [growth,Nat.mul_le_mul_left H.E positive]
  have bad := Nat.mul_lt_mul_of_pos_right step (Nat.zero_lt_of_lt hw)
  nlinarith only [bad,total]

theorem retained_mass {H w i} (hw : 0 < w) (dark : ¬Rich H H.E w i)
    (few : (colours H w i).card < H.M) :
    3*w ≤ 4*∑ a ∈ kept H w i, (groupAt H w i a).card ∧ 3*H.E ≤ 4*(kept H w i).card := by
  let S := colours H w i
  let K := kept H w i
  let f (a) := (groupAt H w i a).card
  have partition : (∑ a ∈ S, f a)=w := by
    have h := (card_eq_sum_card_image H.R (block w i)).symm
    simpa only [S,f,colours,groupAt,block,Nat.card_Ico,Nat.add_mul,one_mul,Nat.add_sub_cancel_left] using h
  have sub : K⊆S := filter_subset ..
  have sumBoth := sum_sdiff sub (f:=f)
  have low (a) (h : a∈S \ K) : (4*H.M)*f a ≤ w := by
    have e := mem_sdiff.mp h
    exact (lt_of_not_ge (fun large => e.2 (mem_filter.mpr ⟨e.1,large⟩))).le
  have tail := sum_cap (S \ K) (fun a => 4*H.M*f a) w low
  rw [←mul_sum] at tail
  have size := (card_le_card (sdiff_subset : S \ K ⊆ S)).trans few.le
  have tail' := tail.trans (Nat.mul_le_mul_right w size)
  have bounded : 4*(∑ a ∈ S \ K, f a) ≤ w := by
    apply Nat.le_of_mul_le_mul_left (c:=H.M) _ H.positive.2.2.2.2
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using tail'
  rw [partition] at sumBoth
  have first : 3*w ≤ 4*(∑ a ∈ K,f a) := by omega
  refine ⟨first,?_⟩
  have each (a) (_ : a∈K) : H.E*f a ≤ w := (lt_of_not_ge (fun h => dark ⟨a,h⟩)).le
  have top := sum_cap K (fun a => H.E*f a) w each
  rw [←mul_sum] at top
  apply Nat.le_of_mul_le_mul_right (c:=w) _ hw
  nlinarith only [Nat.mul_le_mul_left H.E first,Nat.mul_le_mul_left 4 top]

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem packing_with_bit {α β : Type*} [DecidableEq β]
    (P : Finset α) (V : Finset β) (F : α → Finset β) (bit : α → Bool) (err : ℕ)
    (sub : ∀ p ∈ P, F p ⊆ V)
    (cross : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → bit p = bit q → (F p ∩ F q).card ≤ err) :
    ∑ p ∈ P, (F p).card ≤ 2*V.card+P.card^2*err := by
  let boxes (p : α) := F p ×ˢ ({bit p} : Finset Bool)
  have sep (p) (hp : p ∈ P) (q) (hq : q ∈ P) (diff : p ≠ q) :
      (boxes p ∩ boxes q).card ≤ err := by
    by_cases same : bit p = bit q
    · have subBox : boxes p ∩ boxes q ⊆ (F p ∩ F q) ×ˢ ({bit p} : Finset Bool) := by
        intro v hv
        rcases mem_inter.mp hv with ⟨l,r⟩
        exact mem_product.mpr ⟨mem_inter.mpr ⟨(mem_product.mp l).1,(mem_product.mp r).1⟩,
          (mem_product.mp l).2⟩
      exact (card_le_card subBox).trans (by simpa using cross p hp q hq diff same)
    · have no : boxes p ∩ boxes q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have l := mem_singleton.mp (mem_product.mp (mem_inter.mp hv).1).2
        have r := mem_singleton.mp (mem_product.mp (mem_inter.mp hv).2).2
        exact same (l.symm.trans r)
      simp [no]
  have bound := overlap_in P boxes (V ×ˢ (univ : Finset Bool)) err
    (fun p hp => product_subset_product (sub p hp) (subset_univ _)) sep
  simpa [boxes,Nat.mul_comm 2 V.card] using bound

private def pairBit (p : ℝ × ℝ) : Bool := decide (p.1 ≤ p.2)

private theorem distinguish {p q : ℝ × ℝ}
    (pp : 0 < p.1) (pr : 0 < p.2) (qp : 0 < q.1) (qr : 0 < q.2)
    (diff : p ≠ q) (bit : pairBit p = pairBit q) :
    (p.1^2+p.2^2,p.1*p.2) ≠ (q.1^2+q.2^2,q.1*q.2) := by
  intro eq
  apply diff
  rcases parameter_rigidity pp pr qp qr eq with h | h
  · exact Prod.ext h.1 h.2
  · by_cases lo : p.1 ≤ p.2
    · have hi : q.1 ≤ q.2 := by simpa [pairBit,lo] using bit.symm
      apply Prod.ext <;> linarith only [h.1,h.2,lo,hi]
    · have hi : ¬ q.1 ≤ q.2 := by simpa [pairBit,lo] using bit.symm
      exfalso
      linarith only [h.1,h.2,lt_of_not_ge lo,lt_of_not_ge hi]

theorem finalCount {H : EarlierSections} {w i j : ℕ} (width : H.H₀ < w)
    (endI : (i+1)*w ≤ H.L) (endJ : (j+1)*w ≤ H.L)
    (darkI : ¬Rich H H.E w i) (darkJ : ¬Rich H H.E w j)
    (fewI : (colours H w i).card < H.M) (fewJ : (colours H w j).card < H.M)
    (good : Good H w i j) : False := by
  let A := kept H w i
  let B := kept H w j
  let P := A ×ˢ B
  let V := palette H.R H.z (block w i) (block w j)
  let tiles (p : ℝ × ℝ) := palette H.R H.z (groupAt H w i p.1) (groupAt H w j p.2)
  have wpos : 0 < w := by omega
  have mass := retained_mass wpos darkI fewI
  have nB := (retained_mass wpos darkJ fewJ).2
  have Kpos := H.positive.2.2.2.1
  have Eeq := H.constants.2.1
  have acc {k : ℕ} {a : ℝ} (mem : a ∈ kept H w k) :
      w ≤ H.D*(groupAt H w k a).card :=
    (mem_filter.mp mem).2.trans (Nat.mul_le_mul_right _ H.constants.2.2.2.2.1)
  have rim {k : ℕ} {a : ℝ} (full : (k+1)*w ≤ H.L) (mem : a ∈ kept H w k) :
      Rim H (groupAt H w k a) a := rim_of_colour full (mem_filter.mp mem).1
  have rev : Good H w j i := ⟨good.1.symm,by rw [palette_swap (H:=H)]; exact good.2⟩
  have sub (p : ℝ×ℝ) : tiles p ⊆ V := palette_mono H (filter_subset ..) (filter_subset ..)
  have ranks {p : ℝ×ℝ} (hp : p ∈ P) :=
    And.intro (rank_in_blocks endI endJ wpos (acc (mem_product.mp hp).1) (acc (mem_product.mp hp).2) good)
      (rank_in_blocks endJ endI wpos (acc (mem_product.mp hp).2) (acc (mem_product.mp hp).1) rev)
  have upper := packing_with_bit P V tiles pairBit (w/H.M^4) (fun p _ => sub p) (by
    intro p hp q hq diff bit
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp hq
    exact compareTables (rim endI a) (rim endJ b) (rim endI c) (rim endJ d)
      (ranks hp).1 (ranks hp).2 (ranks hq).1 (ranks hq).2 width (acc b) (acc d)
      ((card_le_card (sub p)).trans good.2) ((card_le_card (sub q)).trans good.2)
      (distinguish (rim endI a).pos (rim endJ b).pos (rim endI c).pos (rim endJ d).pos diff bit))
  have cap {k} : (kept H w k).card ≤ (colours H w k).card := card_filter_le ..
  have pairs : P.card ≤ H.M^2 := by
    simpa only [P,A,B,card_product,pow_two] using Nat.mul_le_mul (cap.trans fewI.le) (cap.trans fewJ.le)
  have errors : P.card^2*(w/H.M^4) ≤ w := by
    apply le_trans _ (table_error_room H w)
    apply Nat.mul_le_mul_right
    have prod := Nat.mul_le_mul pairs pairs
    nlinarith only [prod]
  let total := ∑ p ∈ P, (tiles p).card
  have upper' : total ≤ 2*(H.K*w)+w := upper.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 good.2) errors)
  have lower : B.card*(∑ a ∈ A, (groupAt H w i a).card) ≤ total*2 := by
    calc _ = ∑ p ∈ P, (groupAt H w i p.1).card := by simp [P,sum_product,mul_sum]
         _ ≤ ∑ p ∈ P, (tiles p).card*2 := sum_le_sum (fun p hp =>
            palette_left (rim endI (mem_product.mp hp).1) (rim endJ (mem_product.mp hp).2))
         _ = total*2 := (sum_mul ..).symm
  have product := Nat.mul_le_mul nB mass.1
  change 3*H.E*(3*w) ≤ (4*B.card)*(4*∑ a ∈ A,(groupAt H w i a).card) at product
  rw [Eeq] at product
  have kw : w ≤ H.K*w := by simpa using Nat.mul_le_mul_right w Kpos
  nlinarith only [upper',lower,product,kw,wpos]

end
end Erdos132
end

section

namespace RarePlane
open Finset

theorem four_vertices {α : Type*} [DecidableEq α]
    (B : Finset (α × α)) (R D : Finset α) {b : ℕ}
    (budget : 1000*B.card < b^2) (rich : b ≤ 2*R.card) (dark : b ≤ 2*D.card) :
    ∃ u ∈ R, ∃ v ∈ R, ∃ i ∈ D, ∃ j ∈ D,
      (u,v) ∉ B ∧ (u,i) ∉ B ∧ (u,j) ∉ B ∧ (i,j) ∉ B := by
  classical
  have pos : 0 < b := by by_contra! zero; simp [show b=0 by omega] at budget
  have rn : R.Nonempty := card_pos.mp (by omega)
  let row (a : α) := B.filter (fun xy => xy.1=a)
  obtain ⟨u,hu,minimal⟩ := R.exists_min_image (fun a => (row a).card) rn
  have allRows : (∑ a ∈ R, (row a).card) ≤ B.card := by
    change (∑ a ∈ R, (B.filter (fun xy => xy.1=a)).card) ≤ B.card
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le ..
  have least : R.card*(row u).card ≤ B.card :=
    (by simpa using (sum_le_sum minimal) : R.card*(row u).card ≤ ∑ a ∈ R, (row a).card).trans allRows
  have small : 8*(row u).card < b := by
    by_contra! inv
    have h := Nat.mul_le_mul rich inv
    nlinarith only [budget,h,least]
  let N := (row u).image Prod.snd
  have link {x : α} (out : x ∉ N) : (u,x) ∉ B := fun e =>
    out (mem_image.mpr ⟨(u,x),mem_filter.mpr ⟨e,rfl⟩,rfl⟩)
  have nc : N.card ≤ (row u).card := card_image_le
  have available : (R \ N).Nonempty := by
    apply card_pos.mp
    have := le_card_sdiff N R
    omega
  obtain ⟨v,hv⟩ := available
  let A := D \ N
  have al : b ≤ 4*A.card := by
    have h := le_card_sdiff N D
    dsimp [A]; omega
  have exterior : ¬ A ×ˢ A ⊆ B := by
    intro sub
    have h := card_le_card sub
    rw [card_product] at h
    have k := Nat.mul_le_mul al al
    nlinarith only [budget,h,k]
  obtain ⟨⟨i,j⟩,pts,edge⟩ := Finset.not_subset.mp exterior
  obtain ⟨iGood,jGood⟩ := mem_product.mp pts
  obtain ⟨hi,oi⟩ := mem_sdiff.mp iGood
  obtain ⟨hj,oj⟩ := mem_sdiff.mp jGood
  exact ⟨u,hu,v,(mem_sdiff.mp hv).1,i,hi,j,hj,link (mem_sdiff.mp hv).2,link oi,link oj,edge⟩

end RarePlane

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem section8 (H : EarlierSections) : False := by
  obtain ⟨b,w,hw,large,blocks,within,trim,rich,dark⟩ := chosenScale H
  have budget := paddedEstimate H hw within trim blocks
  obtain ⟨u,hu,v,hv,i,hi,j,hj,uv,ui,uj,ij⟩ :=
    RarePlane.four_vertices (badPairs H b w) (richSet H (2*H.E) b w) (lights H b w)
      budget rich dark
  obtain ⟨um,a,ha⟩ := mem_filter.mp hu
  obtain ⟨vm,c,hc⟩ := mem_filter.mp hv
  obtain ⟨im,noI⟩ := mem_filter.mp hi
  obtain ⟨jm,noJ⟩ := mem_filter.mp hj
  have ends {x : ℕ} (hx : x ∈ range b) : (x+1)*w ≤ H.L :=
    (Nat.mul_le_mul_right w (mem_range.mp hx)).trans within
  have good {x y : ℕ} (hx : x ∈ range b) (hy : y ∈ range b)
      (notBad : (x,y) ∉ badPairs H b w) : Good H w x y := by
    by_contra h
    exact notBad (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩)
  have reverse {x y} (edge : Good H w x y) : Good H w y x := by
    refine ⟨edge.1.symm,?_⟩
    rw [palette_swap]
    exact edge.2
  have promote (t : ℕ) : (2*H.E)*t ≤ H.D*t := Nat.mul_le_mul_right _ H.constants.2.2.2.1
  have angular := rank_in_blocks (ends um) (ends vm) hw (ha.trans (promote _))
    (hc.trans (promote _)) (good um vm uv)
  exact finalCount large (ends im) (ends jm) noI noJ
    (few_colours (ends im) (ends um) large ha angular (reverse (good um im ui)))
    (few_colours (ends jm) (ends um) large ha angular (reverse (good um jm uj)))
    (good im jm ij)

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem no_large_dense_chain_of_conic_sparsity (conic : AcuteNoncircleSparsity) (C t : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ (X : Finset ℂ), N ≤ X.card → BoundedFailureCounts X t →
      (distances X).card ≤ X.card → ∀ H : AcuteChain X, X.card ≤ C*H.ell → False := by
  obtain ⟨circleC,_,pdz⟩ := two_circles_input
  obtain ⟨p,pk,pK,ps,threshold⟩ := select_growth_parameters (fun _ => 0) blockTableThreshold circleC C hc
  let den := 2*C*retention p.Q p.J
  let loc := 200*p.F*C*72*p.s
  let occ := 4000000*(2*p.E)*den
  obtain ⟨hJ,hQ,hden,hK,hM,hs,hF,hE⟩ := p.positive
  have denPos : 0 < den := by dsimp only [den]; positivity
  have locPos : 0 < loc := by dsimp only [loc]; positivity
  have occPos : 0 < occ := by dsimp only [occ]; positivity
  obtain ⟨locusN,locus⟩ := finite_locus_from_conic conic loc t locPos
  refine ⟨1 + C*(48*p.s*requiredBlocks p.F) + locusN + finiteCircleCutoff occ t,?_⟩
  intro X big fail rank H chainSize
  have chainLarge : 48*p.s*requiredBlocks p.F ≤ H.ell :=
    Nat.le_of_mul_le_mul_left (le_trans (by omega : C*(48*p.s*requiredBlocks p.F) ≤ X.card)
      chainSize) hc
  let b := H.ell/(2*p.s)
  obtain ⟨blocks,full,density⟩ := full_blocks hs (show H.ell ≤ 24*H.ell by omega) chainLarge
  change requiredBlocks p.F ≤ b at blocks
  change H.ell ≤ 72*(b*p.s) at density
  dsimp only [requiredBlocks] at blocks
  have xBudget : X.card ≤ (72*C)*(b*p.s) := by
    calc X.card ≤ C*H.ell := chainSize
         _ ≤ C*(72*(b*p.s)) := Nat.mul_le_mul_left C density
         _ = _ := by ring
  have onLocus (f : Quad) (nz : ∃ z, f.atPoint z≠0) :
      200*p.F*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ b := by
    have h := locus X (by omega) fail rank H f nz
    apply Nat.le_of_mul_le_mul_right (c:=C*72*p.s) _ (by positivity)
    calc
      _ = loc*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card := by dsimp only [loc]; ring
      _ ≤ X.card := h
      _ ≤ (72*C)*(b*p.s) := xBudget
      _ = _ := by ring
  obtain ⟨sampleRoom,productRoom,centreRoom,pdzRoom⟩ := p.sampleRoom
  have inputs := block_inputs_of_density H (D:=72*C) hs (show 100000 < b by omega) pk
    (show 0 < p.k from (show 0 < 10^12 by decide).trans_le p.kLarge)
    p.listRoom p.jLarge sampleRoom full le_rfl density (H.length_le.trans xBudget)
    (rank.trans xBudget) onLocus
  obtain ⟨Z⟩ := section7 inputs p.qEq hQ hJ productRoom centreRoom (by omega) (by omega)
    pdzRoom pdz
  obtain ⟨weight,variation,corner⟩ := polar_budget H Z
  have chainOne : H.ell ≤ retention p.Q p.J*Z.L := Z.chain.1
  have dense : 2*X.card ≤ den*Z.L := by
    calc
      _ ≤ 2*(C*H.ell) := Nat.mul_le_mul_left 2 chainSize
      _ ≤ 2*(C*(retention p.Q p.J*Z.L)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C chainOne)
      _ = _ := by dsimp only [den]; ring
  have scale := p.scaleRoom.1
  exact section8 {
    n := 2*X.card, L := Z.L, m := (distances X).card, s := p.s
    density := den, K := p.K, E := p.E, M := p.M, D := p.D, r := p.r
    B := 0, H₀ := p.H₀, R := Z.R, z := Z.z
    positive := ⟨by omega,denPos,hs,hK,hM⟩
    constants := ⟨pK,p.constants.2⟩, scaleRoom := ⟨scale,ps⟩
    rankCount := Nat.mul_le_mul_left 2 rank
    chain := ⟨dense,Z.chain.2.trans (H.length_le.trans (by omega))⟩, points := Z.points
    occupancy := fun a => (radial_occupancy_from_circles
      (finite_circle_occupancy occ t occPos X fail (by omega)) Z H.mem H.injective a).trans (by omega)
    weight := weight, variation := variation, corner := corner
    phaseScale := threshold }

end
end Erdos132

namespace OMA.S_erdos_132
open Erdos132 Filter
open scoped Classical Topology

theorem tendsto_minRareCount_of_conic_sparsity (conic : AcuteNoncircleSparsity) :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  apply asymptotic_of_growthR2
  intro k hk
  let C := 4*(4*k-3)*k
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  obtain ⟨N,hN⟩ := no_large_dense_chain_of_conic_sparsity conic C k hc
  refine ⟨max N (2*k),?_⟩
  intro A big _ thick
  by_contra! fail
  obtain ⟨X,size,mult,rank,H,long⟩ := few_rare_thick_structure A k (by omega)
    ((le_max_right ..).trans big) fail.le thick
  exact hN X (size ▸ (le_max_left ..).trans big) mult rank H long.le

end OMA.S_erdos_132
end

section

namespace OMA.S_erdos_132
open Filter
open scoped Topology

theorem tendsto_minRareCount_atTop :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop :=
  tendsto_minRareCount_of_conic_sparsity Erdos132.acute_noncircle_sparsity

end OMA.S_erdos_132
end
