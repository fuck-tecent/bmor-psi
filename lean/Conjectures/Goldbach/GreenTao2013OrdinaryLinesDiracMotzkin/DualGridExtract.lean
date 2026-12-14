import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridNoWrap
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.GridComponents

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

def GoodTri.swapAB {P : Finset RP2} (T : GoodTri P) : GoodTri P :=
  ⟨T.σ, T.b, T.a, T.c, T.hab.symm, T.hca.symm, T.hbc.symm, T.hb, T.ha, T.hc⟩

lemma stepJO_swapAB {P : Finset RP2} (T : GoodTri P) :
    (stepJO T).swapAB = stepIO T.swapAB := by
  by_cases h2 : IsLGood P 2 T.σ
  · have h2s : IsLGood P 2 T.swapAB.σ := h2
    rw [stepJO_eq h2, stepIO_eq h2s]
    have hσ : (stepJ T h2).swapAB.σ = (stepI T.swapAB h2s).σ := rfl
    have ha : (stepJ T h2).swapAB.a = (stepI T.swapAB h2s).a := rfl
    have hb : (stepJ T h2).swapAB.b = (stepI T.swapAB h2s).b := by
      change (stepJ T h2).a = (stepI T.swapAB h2s).b
      rw [stepJ_a, stepI_b]; rfl
    exact GoodTri.ext_two_walls (isLGood_isGood (stepJ_good T h2)).1 hσ ha hb
  · simp only [stepJO, stepIO, GoodTri.swapAB, h2, ↓reduceDIte]

lemma stepJO_iter_swapAB {P : Finset RP2} (n : ℕ) (T : GoodTri P) :
    (stepJO^[n] T).swapAB = stepIO^[n] T.swapAB := by
  induction n generalizing T with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, stepJO_swapAB]

lemma stepJO_chain_no_wrap {P : Finset RP2} (T0 : GoodTri P) (t : ℕ)
    (hcard : 2 * t + 5 ≤ P.card) (hgood : IsLGood P (2 * t + 10) T0.σ) :
    ∀ s r : Fin (t + 1), s < r →
      (stepJO^[s.1] T0).c ≠ (stepJO^[r.1] T0).c ∧
      (stepJO^[s.1 + 1] T0).b ≠ (stepJO^[r.1 + 1] T0).b := by
  intro s r hsr
  have h := stepIO_chain_no_wrap T0.swapAB t hcard hgood s r hsr
  rw [← stepJO_iter_swapAB s.1 T0, ← stepJO_iter_swapAB r.1 T0,
      ← stepJO_iter_swapAB (s.1 + 1) T0, ← stepJO_iter_swapAB (r.1 + 1) T0] at h
  exact h

private lemma iterI_add_nat {P : Finset RP2} (a : ℤ) (k : ℕ) (T : GoodTri P)
    (h : IsLGood P (2 * (a.natAbs + k) + 10) T.σ) :
    iterI (a + k) T = stepIO^[k] (iterI a T) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : a + (m + 1 : ℕ) = (a + m) + 1 := by omega
    rw [hstep, iterI_add_one (a + m) (isLGood_mono (by omega) h),
        ih (isLGood_mono (by omega) h), Function.iterate_succ_apply']

private lemma iterJ_add_nat {P : Finset RP2} (a : ℤ) (k : ℕ) (T : GoodTri P)
    (h : IsLGood P (2 * (a.natAbs + k) + 10) T.σ) :
    iterJ (a + k) T = stepJO^[k] (iterJ a T) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : a + (m + 1 : ℕ) = (a + m) + 1 := by omega
    rw [hstep, iterJ_add_one (a + m) (isLGood_mono (by omega) h),
        ih (isLGood_mono (by omega) h), Function.iterate_succ_apply']

-- Extract a GoodTri from any good chamber σ0.
lemma exists_goodTri_of_isGood {P : Finset RP2} {σ : P → Bool} (hg : IsGoodChamber P σ) :
    ∃ T : GoodTri P, T.σ = σ := by
  have h3 : (wallSet P σ).card = 3 := hg.1.2
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp h3
  have ha : IsWall P σ a := (Finset.mem_filter.mp (show a ∈ wallSet P σ by rw [hset]; simp)).2
  have hb : IsWall P σ b := (Finset.mem_filter.mp (show b ∈ wallSet P σ by rw [hset]; simp)).2
  have hc : IsWall P σ c := (Finset.mem_filter.mp (show c ∈ wallSet P σ by rw [hset]; simp)).2
  exact ⟨⟨σ, a, b, c, hab, hbc, hac.symm, ha, hb, hc⟩, rfl⟩

-- Main extraction theorem: from any R-good chamber σ0 (with R = 16*m + 80) and |P| ≥ 4*m + 20,
-- extract a TriangularGrid (-2*L) (2*L) (-m) (-1) 1 m with DistinctGridPoints,
-- all grid points in P, and all 3 walls of σ0 in the grid!
theorem extract_triangularGrid_of_isLGood {P : Finset RP2} {L m : ℤ}
    (hL : 10 ≤ L) (hm : 10 * L ≤ m)
    (T0 : GoodTri P)
    (hcard : 4 * m.toNat + 20 ≤ P.card)
    (hgood : IsLGood P (16 * m.toNat + 80) T0.σ) :
    ∃ G : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m,
      DistinctGridPoints G ∧
      (∀ i, -2 * L ≤ i → i ≤ 2 * L → G.p i ∈ P) ∧
      (∀ j, -m ≤ j → j ≤ -1 → G.q j ∈ P) ∧
      (∀ k, 1 ≤ k → k ≤ m → G.r k ∈ P) ∧
      G.p 0 = T0.a.1 ∧ G.q (-2) = T0.b.1 ∧ G.r 1 = T0.c.1 ∧
      (∀ i, G.p i = (gridP (iterJ 2 T0) i).1) ∧
      (∀ j, G.q j = (gridQ (iterJ 2 T0) j).1) ∧
      (∀ k, G.r k = (gridR (iterJ 2 T0) k).1) := by
  let Tb : GoodTri P := iterJ 2 T0
  have hTb_good : IsLGood P (16 * m.toNat + 76) Tb.σ :=
    iterJ_good 2 (isLGood_mono (by change 16 * m.toNat + 76 + 2 * 2 ≤ 16 * m.toNat + 80; omega) hgood)
  have hm_pos : 0 < m := by omega
  have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hL_nat : (L.toNat : ℤ) = L := Int.toNat_of_nonneg (by omega)
  have hp_inj : ∀ i1 i2 : ℤ, -2 * L ≤ i1 → i1 ≤ 2 * L → -2 * L ≤ i2 → i2 ≤ 2 * L →
      (gridP Tb i1).1 = (gridP Tb i2).1 → i1 = i2 := by
    intro i1 i2 hi11 hi12 hi21 hi22 heq
    by_contra hne
    have hnw := stepIO_chain_no_wrap (iterI (-2 * L - 1) Tb) (4 * L.toNat) (by omega)
      (iterI_good (-2 * L - 1) (isLGood_mono (by omega) hTb_good))
    have hiter : ∀ i : ℤ, -2 * L ≤ i → i ≤ 2 * L →
        (stepIO^[(i + 2 * L).toNat + 1] (iterI (-2 * L - 1) Tb)).a = gridP Tb i := by
      intro i hi1 hi2
      have harg : (-2 * L - 1) + ((i + 2 * L).toNat + 1 : ℕ) = i := by omega
      have hadd := iterI_add_nat (-2 * L - 1) ((i + 2 * L).toNat + 1) Tb (isLGood_mono (by omega) hTb_good)
      rw [harg] at hadd; rw [← hadd]; rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneq := (hnw ⟨(i1 + 2 * L).toNat, by omega⟩ ⟨(i2 + 2 * L).toNat, by omega⟩
        (by show (i1 + 2 * L).toNat < (i2 + 2 * L).toNat; omega)).2
      rw [hiter i1 hi11 hi12, hiter i2 hi21 hi22] at hneq
      exact hneq (Subtype.ext heq)
    · have hneq := (hnw ⟨(i2 + 2 * L).toNat, by omega⟩ ⟨(i1 + 2 * L).toNat, by omega⟩
        (by show (i2 + 2 * L).toNat < (i1 + 2 * L).toNat; omega)).2
      rw [hiter i2 hi21 hi22, hiter i1 hi11 hi12] at hneq
      exact hneq (Subtype.ext heq.symm)
  have hq_inj : ∀ j1 j2 : ℤ, -m ≤ j1 → j1 ≤ -1 → -m ≤ j2 → j2 ≤ -1 →
      (gridQ Tb j1).1 = (gridQ Tb j2).1 → j1 = j2 := by
    intro j1 j2 hj11 hj12 hj21 hj22 heq
    by_contra hne
    have hnw := stepJO_chain_no_wrap (iterJ (-m - 1) Tb) (m.toNat - 1) (by omega)
      (iterJ_good (-m - 1) (isLGood_mono (by omega) hTb_good))
    have hiter : ∀ j : ℤ, -m ≤ j → j ≤ -1 →
        (stepJO^[(j + m).toNat + 1] (iterJ (-m - 1) Tb)).b = gridQ Tb j := by
      intro j hj1 hj2
      have harg : (-m - 1) + ((j + m).toNat + 1 : ℕ) = j := by omega
      have hadd := iterJ_add_nat (-m - 1) ((j + m).toNat + 1) Tb (isLGood_mono (by omega) hTb_good)
      rw [harg] at hadd; rw [← hadd]; rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneq := (hnw ⟨(j1 + m).toNat, by omega⟩ ⟨(j2 + m).toNat, by omega⟩
        (by show (j1 + m).toNat < (j2 + m).toNat; omega)).2
      rw [hiter j1 hj11 hj12, hiter j2 hj21 hj22] at hneq
      exact hneq (Subtype.ext heq)
    · have hneq := (hnw ⟨(j2 + m).toNat, by omega⟩ ⟨(j1 + m).toNat, by omega⟩
        (by show (j2 + m).toNat < (j1 + m).toNat; omega)).2
      rw [hiter j2 hj21 hj22, hiter j1 hj11 hj12] at hneq
      exact hneq (Subtype.ext heq.symm)
  have hr_inj : ∀ k1 k2 : ℤ, 1 ≤ k1 → k1 ≤ m → 1 ≤ k2 → k2 ≤ m →
      (gridR Tb k1).1 = (gridR Tb k2).1 → k1 = k2 := by
    intro k1 k2 hk11 hk12 hk21 hk22 heq
    by_contra hne
    have hnw := stepIO_chain_no_wrap (iterI (-1 - m) Tb) (m.toNat - 1) (by omega)
      (iterI_good (-1 - m) (isLGood_mono (by omega) hTb_good))
    have hiter : ∀ k : ℤ, 1 ≤ k → k ≤ m →
        (stepIO^[(m - k).toNat] (iterI (-1 - m) Tb)).c = gridR Tb k := by
      intro k hk1 hk2
      have harg : (-1 - m) + ((m - k).toNat : ℕ) = -1 - k := by omega
      have hadd := iterI_add_nat (-1 - m) (m - k).toNat Tb (isLGood_mono (by omega) hTb_good)
      rw [harg] at hadd; rw [← hadd]
      have hc := gridTri_c Tb (-1 - k) 0 (isLGood_mono (by omega) hTb_good)
      have hkc : -1 - (-1 - k) - 0 = k := by ring
      rw [hkc] at hc; simpa only [gridTri, iterJ, Function.iterate_zero_apply] using hc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneq := (hnw ⟨(m - k2).toNat, by omega⟩ ⟨(m - k1).toNat, by omega⟩
        (by show (m - k2).toNat < (m - k1).toNat; omega)).1
      rw [hiter k2 hk21 hk22, hiter k1 hk11 hk12] at hneq
      exact hneq (Subtype.ext heq.symm)
    · have hneq := (hnw ⟨(m - k1).toNat, by omega⟩ ⟨(m - k2).toNat, by omega⟩
        (by show (m - k1).toNat < (m - k2).toNat; omega)).1
      rw [hiter k1 hk11 hk12, hiter k2 hk21 hk22] at hneq
      exact hneq (Subtype.ext heq)
  have hpq_ne : ∀ i j : ℤ, -2 * L ≤ i → i ≤ 2 * L → -m ≤ j → j ≤ -1 → (gridP Tb i).1 ≠ (gridQ Tb j).1 := by
    intro i j hi1 hi2 hj1 hj2 heq
    have h1 := gridTri_a Tb i j
    have h2 := gridTri_b Tb i j (isLGood_mono (by omega) hTb_good)
    exact (gridTri Tb i j).hab (by rw [h1, h2]; exact Subtype.ext heq)
  have hpr_ne : ∀ i k : ℤ, -2 * L ≤ i → i ≤ 2 * L → 1 ≤ k → k ≤ m → (gridP Tb i).1 ≠ (gridR Tb k).1 := by
    intro i k hi1 hi2 hk1 hk2 heq
    let j := -1 - i - k
    have h1 := gridTri_a Tb i j
    have h2 := gridTri_c Tb i j (isLGood_mono (by omega) hTb_good)
    have hkc : -1 - i - j = k := by ring
    rw [hkc] at h2
    exact (gridTri Tb i j).hca (by rw [h1, h2]; exact Subtype.ext heq.symm)
  have hqr_ne : ∀ j k : ℤ, -m ≤ j → j ≤ -1 → 1 ≤ k → k ≤ m → (gridQ Tb j).1 ≠ (gridR Tb k).1 := by
    intro j k hj1 hj2 hk1 hk2 heq
    let i := -1 - j - k
    have h1 := gridTri_b Tb i j (isLGood_mono (by omega) hTb_good)
    have h2 := gridTri_c Tb i j (isLGood_mono (by omega) hTb_good)
    have hkc : -1 - i - j = k := by ring
    rw [hkc] at h2
    exact (gridTri Tb i j).hbc (by rw [h1, h2]; exact Subtype.ext heq)
  let G : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m :=
    { p := fun i => (gridP Tb i).1
      q := fun j => (gridQ Tb j).1
      r := fun k => (gridR Tb k).1
      dist_i := fun i j j' k k' hi1 hi2 hj1 hj2 hj1' hj2' hk1 hk2 hk1' hk2' hs hs' hne _ heq => by
        have hcol := grid_triple_collinear Tb i j k hs (isLGood_mono (by omega) hTb_good)
        have hinc : incident (gridQ Tb j').1 (join (gridP Tb i).1 (gridQ Tb j).1) := by
          rw [heq]; exact incident_join_right (hpq_ne i j' hi1 hi2 hj1' hj2')
        rcases hcol.2.2.2.2 (gridQ Tb j') hinc with h | h | h
        · exact hpq_ne i j' hi1 hi2 hj1' hj2' (congrArg Subtype.val h).symm
        · exact hne (hq_inj j' j hj1' hj2' hj1 hj2 (congrArg Subtype.val h)).symm
        · exact hqr_ne j' k hj1' hj2' hk1 hk2 (congrArg Subtype.val h)
      dist_j := fun i i' j k k' hi1 hi2 hi1' hi2' hj1 hj2 hk1 hk2 hk1' hk2' hs hs' hne _ heq => by
        have hcol := grid_triple_collinear Tb i j k hs (isLGood_mono (by omega) hTb_good)
        have hinc : incident (gridP Tb i').1 (join (gridP Tb i).1 (gridQ Tb j).1) := by
          rw [heq]; exact incident_join_left (hpq_ne i' j hi1' hi2' hj1 hj2)
        rcases hcol.2.2.2.2 (gridP Tb i') hinc with h | h | h
        · exact hne (hp_inj i' i hi1' hi2' hi1 hi2 (congrArg Subtype.val h)).symm
        · exact hpq_ne i' j hi1' hi2' hj1 hj2 (congrArg Subtype.val h)
        · exact hpr_ne i' k hi1' hi2' hk1 hk2 (congrArg Subtype.val h)
      dist_k := fun i i' j j' k hi1 hi2 hi1' hi2' hj1 hj2 hj1' hj2' hk1 hk2 hs hs' hne _ heq => by
        have hcol := grid_triple_collinear Tb i j k hs (isLGood_mono (by omega) hTb_good)
        have hinc : incident (gridP Tb i').1 (join (gridP Tb i).1 (gridQ Tb j).1) := by
          rw [heq]; exact incident_join_left (hpq_ne i' j' hi1' hi2' hj1' hj2')
        rcases hcol.2.2.2.2 (gridP Tb i') hinc with h | h | h
        · exact hne (hp_inj i' i hi1' hi2' hi1 hi2 (congrArg Subtype.val h)).symm
        · exact hpq_ne i' j hi1' hi2' hj1 hj2 (congrArg Subtype.val h)
        · exact hpr_ne i' k hi1' hi2' hk1 hk2 (congrArg Subtype.val h)
      collinear := fun i j k hi1 hi2 hj1 hj2 hk1 hk2 hsum => by
        have hcol := grid_triple_collinear Tb i j k hsum (isLGood_mono (by omega) hTb_good)
        exact ⟨Subtype.coe_ne_coe.mpr hcol.1, Subtype.coe_ne_coe.mpr hcol.2.1,
               Subtype.coe_ne_coe.mpr hcol.2.2.1, hcol.2.2.2.1⟩
      exclusive_p := fun i i' j k hi1 hi2 hi1' hi2' hj1 hj2 hk1 hk2 hsum hinc => by
        have hcol := grid_triple_collinear Tb i j k hsum (isLGood_mono (by omega) hTb_good)
        rcases hcol.2.2.2.2 (gridP Tb i') hinc with h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (congrArg Subtype.val h))
      exclusive_q := fun i j j' k hi1 hi2 hj1 hj2 hj1' hj2' hk1 hk2 hsum hinc => by
        have hcol := grid_triple_collinear Tb i j k hsum (isLGood_mono (by omega) hTb_good)
        rcases hcol.2.2.2.2 (gridQ Tb j') hinc with h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (congrArg Subtype.val h))
      exclusive_r := fun i j k k' hi1 hi2 hj1 hj2 hk1 hk2 hk1' hk2' hsum hinc => by
        have hcol := grid_triple_collinear Tb i j k hsum (isLGood_mono (by omega) hTb_good)
        rcases hcol.2.2.2.2 (gridR Tb k') hinc with h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (congrArg Subtype.val h)) }
  have hD : DistinctGridPoints G :=
    { p_inj := hp_inj
      q_inj := hq_inj
      r_inj := hr_inj
      pq_ne := fun i j hi1 hi2 hj1 hj2 heq => by
        have h1 := gridTri_a Tb i j
        have h2 := gridTri_b Tb i j (isLGood_mono (by omega) hTb_good)
        exact (gridTri Tb i j).hab (by rw [h1, h2]; exact Subtype.ext heq)
      pr_ne := fun i k hi1 hi2 hk1 hk2 heq => by
        let j := -1 - i - k
        have h1 := gridTri_a Tb i j
        have h2 := gridTri_c Tb i j (isLGood_mono (by omega) hTb_good)
        have hkc : -1 - i - j = k := by ring
        rw [hkc] at h2
        exact (gridTri Tb i j).hca (by rw [h1, h2]; exact Subtype.ext heq.symm)
      qr_ne := fun j k hj1 hj2 hk1 hk2 heq => by
        let i := -1 - j - k
        have h1 := gridTri_b Tb i j (isLGood_mono (by omega) hTb_good)
        have h2 := gridTri_c Tb i j (isLGood_mono (by omega) hTb_good)
        have hkc : -1 - i - j = k := by ring
        rw [hkc] at h2
        exact (gridTri Tb i j).hbc (by rw [h1, h2]; exact Subtype.ext heq) }
  have hback : iterJ (-2) Tb = T0 := by
    change stepJInvO (stepJInvO (stepJO (stepJO T0))) = T0
    have h4 : IsLGood P 4 (stepJO T0).σ := stepJO_good (isLGood_mono (by omega) hgood)
    rw [stepJInvO_stepJO h4, stepJInvO_stepJO (isLGood_mono (by omega) hgood)]
  refine ⟨G, hD, fun i _ _ => (gridP Tb i).2, fun j _ _ => (gridQ Tb j).2,
    fun k _ _ => (gridR Tb k).2, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · change (iterI 0 Tb).a.1 = T0.a.1
    simp only [iterI, Function.iterate_zero_apply, Tb, iterJ_a]
  · change (iterJ (-2) Tb).b.1 = T0.b.1
    rw [hback]
  · change (gridTri Tb 0 (-2)).c.1 = T0.c.1
    simp only [gridTri, iterI, Function.iterate_zero_apply, hback]

end Conjectures.Goldbach.GreenTao2013
