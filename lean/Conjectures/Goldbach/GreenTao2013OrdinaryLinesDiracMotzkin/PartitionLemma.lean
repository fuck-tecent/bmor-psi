import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridExtract
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.CubicZeroSet
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualLineOrder

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

-- A piece of the Lemma 5.2 partition of P \ {p} centered at p.
structure PartitionPiece (P : Finset RP2) (p : RP2) (L : ℕ) where
  pts : Finset RP2
  hsub : pts ⊆ P.erase p
  isLine : Bool
  line : RP2
  hline_p : isLine = true → incident p line
  hline_pts : isLine = true → ∀ q ∈ pts, incident q line
  comps : List IrredComp
  hcomps_len : isLine = false → comps.length ≤ 3
  hcomps_deg : isLine = false → (comps.map IrredComp.deg).sum ≤ 3
  hcomps_p : isLine = false → ∃ C ∈ comps, C.mem p
  hcomps_pts : isLine = false → ∀ q ∈ pts, ∃ C ∈ comps, C.mem q
  hcomps_size : isLine = false → ∀ C ∈ comps, L ≤ (P.filter (fun x => C.mem x)).card
  tripleLines : Finset RP2
  htriple_p : isLine = false → ∀ l ∈ tripleLines, incident p l
  htriple_card : isLine = false → ∀ l ∈ tripleLines, (linePoints P l).card = 3
  htriple_eq : isLine = false → pts = tripleLines.biUnion (fun l => (linePoints P l).erase p)

private lemma iterJ_stepJO {P : Finset RP2} (j : ℤ) {T : GoodTri P}
    (h : IsLGood P (2 * j.natAbs + 6) T.σ) :
    iterJ j (stepJO T) = iterJ (j + 1) T := by
  cases j with
  | ofNat n =>
    change stepJO^[n] (stepJO T) = stepJO^[n + 1] T
    rw [← Function.iterate_succ_apply]
  | negSucc n =>
    change stepJInvO^[n + 1] (stepJO T) = iterJ (Int.negSucc n + 1) T
    rw [Function.iterate_succ_apply]
    have h4 : IsLGood P 4 T.σ := isLGood_mono (by omega) h
    rw [stepJInvO_stepJO h4]
    cases n with
    | zero => rfl
    | succ m =>
      have harg : (Int.negSucc (m + 1) + 1 : ℤ) = Int.negSucc m := by omega
      rw [harg]; rfl

-- Two adjacent stepJO-related R-good triangles produce cubics with the exact same zero set.
private lemma stepJO_comps_same_union {P : Finset RP2} {L m : ℤ}
    (hL : 30 ≤ L) (hm : 10 * L + 2 ≤ m)
    {T : GoodTri P} (_hcard : 4 * m.toNat + 20 ≤ P.card)
    (h1 : IsLGood P (16 * m.toNat + 80) T.σ)
    (_h2 : IsLGood P (16 * m.toNat + 80) (stepJO T).σ)
    {cs1 cs2 : List IrredComp}
    {G1 : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m}
    {G2 : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m}
    (hp1 : ∀ i, G1.p i = (gridP (iterJ 2 T) i).1)
    (hq1 : ∀ j, G1.q j = (gridQ (iterJ 2 T) j).1)
    (hr1 : ∀ k, G1.r k = (gridR (iterJ 2 T) k).1)
    (hp2 : ∀ i, G2.p i = (gridP (iterJ 2 (stepJO T)) i).1)
    (hq2 : ∀ j, G2.q j = (gridQ (iterJ 2 (stepJO T)) j).1)
    (hr2 : ∀ k, G2.r k = (gridR (iterJ 2 (stepJO T)) k).1)
    (hlen1 : cs1.length ≤ 3) (hlen2 : cs2.length ≤ 3)
    (hcov1 : ∀ x ∈ gridPointSet G1, ∃ C ∈ cs1, C.mem x)
    (hcov2 : ∀ x ∈ gridPointSet G2, ∃ C ∈ cs2, C.mem x)
    (hsize1 : ∀ C ∈ cs1, L.toNat ≤ ((gridPointSet G1).filter (fun x => C.mem x)).card)
    (hsize2 : ∀ C ∈ cs2, L.toNat ≤ ((gridPointSet G2).filter (fun x => C.mem x)).card) :
    ∀ x : RP2, (∃ C ∈ cs1, C.mem x) ↔ (∃ C ∈ cs2, C.mem x) := by
  let Tb1 := iterJ 2 T
  have hTb1_good : IsLGood P (16 * m.toNat + 76) Tb1.σ :=
    iterJ_good 2 (isLGood_mono (by omega) h1)
  have hTb2_eq : iterJ 2 (stepJO T) = stepJO Tb1 := rfl
  have hp_eq : ∀ i, -2 * L ≤ i → i ≤ 2 * L → G2.p i = G1.p i := by
    intro i hi1 hi2
    rw [hp2, hp1, hTb2_eq]
    change (iterI i (iterJ 1 Tb1)).a.1 = (iterI i Tb1).a.1
    have hcomm := iterI_iterJ_comm i 1 (isLGood_mono (by omega) hTb1_good)
    rw [← hcomm, iterJ_a]
  have hq_eq : ∀ j, -m ≤ j → j ≤ -2 → G2.q j = G1.q (j + 1) := by
    intro j hj1 hj2
    rw [hq2, hq1, hTb2_eq]
    change (iterJ j (stepJO Tb1)).b.1 = (iterJ (j + 1) Tb1).b.1
    rw [iterJ_stepJO j (isLGood_mono (by omega) hTb1_good)]
  have hr_eq : ∀ k, 2 ≤ k → k ≤ m → G2.r k = G1.r (k - 1) := by
    intro k hk1 hk2
    rw [hr2, hr1, hTb2_eq]
    change (iterJ (-1 - k) (stepJO Tb1)).c.1 = (iterJ (-1 - (k - 1)) Tb1).c.1
    rw [iterJ_stepJO (-1 - k) (isLGood_mono (by omega) hTb1_good)]
    have harg : -1 - k + 1 = -1 - (k - 1) := by ring
    rw [harg]
  set S := gridPointSet G1 ∩ gridPointSet G2
  have hs1_sub : gridPointSet G1 \ S ⊆ {G1.q (-m), G1.r m} := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hnx : x ∉ gridPointSet G2 := fun h2x => hx.2 (Finset.mem_inter.mpr ⟨hx.1, h2x⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx
    rcases hx.1 with (⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) | ⟨k, ⟨hk1, hk2⟩, rfl⟩
    · exfalso; apply hnx
      simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      exact Or.inl (Or.inl ⟨i, ⟨hi1, hi2⟩, hp_eq i hi1 hi2⟩)
    · by_cases hjm : j = -m
      · exact Or.inl (by rw [hjm])
      · exfalso; apply hnx
        simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        refine Or.inl (Or.inr ⟨j - 1, ⟨by omega, by omega⟩, ?_⟩)
        have := hq_eq (j - 1) (by omega) (by omega)
        have hjadd : j - 1 + 1 = j := by ring
        rwa [hjadd] at this
    · by_cases hkm : k = m
      · exact Or.inr (by rw [hkm])
      · exfalso; apply hnx
        simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        refine Or.inr ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
        have := hr_eq (k + 1) (by omega) (by omega)
        have hksub : k + 1 - 1 = k := by ring
        rwa [hksub] at this
  have hs2_sub : gridPointSet G2 \ S ⊆ {G2.q (-1), G2.r 1} := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hnx : x ∉ gridPointSet G1 := fun h1x => hx.2 (Finset.mem_inter.mpr ⟨h1x, hx.1⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx
    rcases hx.1 with (⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) | ⟨k, ⟨hk1, hk2⟩, rfl⟩
    · exfalso; apply hnx
      simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      exact Or.inl (Or.inl ⟨i, ⟨hi1, hi2⟩, (hp_eq i hi1 hi2).symm⟩)
    · by_cases hj1' : j = -1
      · exact Or.inl (by rw [hj1'])
      · exfalso; apply hnx
        simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        exact Or.inl (Or.inr ⟨j + 1, ⟨by omega, by omega⟩, (hq_eq j hj1 (by omega)).symm⟩)
    · by_cases hk1' : k = 1
      · exact Or.inr (by rw [hk1'])
      · exfalso; apply hnx
        simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, (hr_eq k (by omega) hk2).symm⟩
  have hdiff1 : (gridPointSet G1 \ S).card ≤ 2 :=
    (Finset.card_le_card hs1_sub).trans (Finset.card_le_two)
  have hdiff2 : (gridPointSet G2 \ S).card ≤ 2 :=
    (Finset.card_le_card hs2_sub).trans (Finset.card_le_two)
  refine comps_same_union_of_overlap hlen1 hlen2
    (fun x hx => hcov1 x (Finset.mem_inter.mp hx).1)
    (fun x hx => hcov2 x (Finset.mem_inter.mp hx).2) ?_ ?_
  · intro C hC
    have hbig := hsize1 C hC
    have hsplit : ((gridPointSet G1).filter (fun x => C.mem x)).card ≤
        (S.filter (fun x => C.mem x)).card + (gridPointSet G1 \ S).card := by
      have hsub : (gridPointSet G1).filter (fun x => C.mem x) ⊆
          (S.filter (fun x => C.mem x)) ∪ (gridPointSet G1 \ S) := by
        intro x hx; rw [Finset.mem_filter] at hx
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, hx.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, hxS⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change 28 ≤ (S.filter (fun x => C.mem x)).card
    omega
  · intro C hC
    have hbig := hsize2 C hC
    have hsplit : ((gridPointSet G2).filter (fun x => C.mem x)).card ≤
        (S.filter (fun x => C.mem x)).card + (gridPointSet G2 \ S).card := by
      have hsub : (gridPointSet G2).filter (fun x => C.mem x) ⊆
          (S.filter (fun x => C.mem x)) ∪ (gridPointSet G2 \ S) := by
        intro x hx; rw [Finset.mem_filter] at hx
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, hx.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, hxS⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change 28 ≤ (S.filter (fun x => C.mem x)).card
    omega

-- Partition [k, d-1] into singleton false indices and maximal contiguous true runs.
private def runEnd (f : ℕ → Bool) (d : ℕ) (k : ℕ) : ℕ :=
  if h : k + 1 < d then
    if f (k + 1) = true then runEnd f d (k + 1) else k
  else k
termination_by d - k

private lemma runEnd_ge (f : ℕ → Bool) (d k : ℕ) : k ≤ runEnd f d k := by
  unfold runEnd
  split_ifs with h1 h2
  · have := runEnd_ge f d (k + 1); omega
  · omega
  · omega
termination_by d - k

private lemma runEnd_lt (f : ℕ → Bool) (d k : ℕ) (hk : k < d) : runEnd f d k < d := by
  unfold runEnd
  split_ifs with h1 h2
  · exact runEnd_lt f d (k + 1) h1
  · exact hk
  · exact hk
termination_by d - k

private lemma runEnd_all_true (f : ℕ → Bool) (d k : ℕ) (hfk : f k = true) :
    ∀ j, k ≤ j → j ≤ runEnd f d k → f j = true := by
  intro j hj1 hj2
  unfold runEnd at hj2
  split_ifs at hj2 with h1 h2
  · by_cases hjk : j = k
    · rwa [hjk]
    · exact runEnd_all_true f d (k + 1) h2 j (by omega) hj2
  · have : j = k := by omega
    rwa [this]
  · have : j = k := by omega
    rwa [this]
termination_by d - k

private lemma runEnd_next_false (f : ℕ → Bool) (d k : ℕ) (hnext : runEnd f d k + 1 < d) :
    f (runEnd f d k + 1) = false := by
  unfold runEnd at hnext ⊢
  split_ifs at hnext ⊢ with h1 h2
  · exact runEnd_next_false f d (k + 1) hnext
  · cases hf : f (k + 1)
    · rfl
    · exact (h2 hf).elim
  · omega
termination_by d - k

private def splitRunsAux (f : ℕ → Bool) (d : ℕ) (k : ℕ) : List (Bool × ℕ × ℕ) :=
  if hk : k < d then
    if f k = false then
      (true, k, k) :: splitRunsAux f d (k + 1)
    else
      let hi := runEnd f d k
      have _ : d - (hi + 1) < d - k := by have := runEnd_ge f d k; omega
      (false, k, hi) :: splitRunsAux f d (hi + 1)
  else []
termination_by d - k

private lemma splitRunsAux_spec (f : ℕ → Bool) (d k : ℕ) :
    (∀ iv ∈ splitRunsAux f d k, k ≤ iv.2.1 ∧ iv.2.1 ≤ iv.2.2 ∧ iv.2.2 < d) ∧
    (∀ iv ∈ splitRunsAux f d k,
      (iv.1 = true → iv.2.1 = iv.2.2 ∧ f iv.2.1 = false) ∧
      (iv.1 = false → ∀ j, iv.2.1 ≤ j → j ≤ iv.2.2 → f j = true)) ∧
    (∀ j, k ≤ j → j < d → ∃ iv ∈ splitRunsAux f d k, iv.2.1 ≤ j ∧ j ≤ iv.2.2) ∧
    (splitRunsAux f d k).Pairwise (fun a b => a.2.2 < b.2.1) ∧
    (splitRunsAux f d k).length ≤
      2 * ((Finset.Ico k d).filter (fun j => f j = false)).card + (if f k = true then 1 else 0) := by
  by_cases hk : k < d
  · by_cases hfk : f k = false
    · have hunf : splitRunsAux f d k = (true, k, k) :: splitRunsAux f d (k + 1) := by
        rw [splitRunsAux]; simp [hk, hfk]
      rw [hunf]
      have ih := splitRunsAux_spec f d (k + 1)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro iv hiv; simp only [List.mem_cons] at hiv
        rcases hiv with rfl | hiv
        · exact ⟨le_refl _, le_refl _, hk⟩
        · have h := ih.1 iv hiv; omega
      · intro iv hiv; simp only [List.mem_cons] at hiv
        rcases hiv with rfl | hiv
        · exact ⟨fun _ => ⟨rfl, hfk⟩, fun h => by simp at h⟩
        · exact ih.2.1 iv hiv
      · intro j hj1 hj2
        by_cases hjk : j = k
        · exact ⟨(true, k, k), by simp, by dsimp only; omega, by dsimp only; omega⟩
        · obtain ⟨iv, hiv, h1, h2⟩ := ih.2.2.1 j (by omega) hj2
          exact ⟨iv, List.mem_cons_of_mem _ hiv, h1, h2⟩
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih.2.2.2.1⟩
        have h := ih.1 b hb; dsimp only; omega
      · rw [List.length_cons]
        have hcard : ((Finset.Ico k d).filter (fun j => f j = false)).card =
            ((Finset.Ico (k + 1) d).filter (fun j => f j = false)).card + 1 := by
          have hdisj : k ∉ (Finset.Ico (k + 1) d).filter (fun j => f j = false) := by
            simp only [Finset.mem_filter, Finset.mem_Ico]; omega
          have heq : (Finset.Ico k d).filter (fun j => f j = false) =
              insert k ((Finset.Ico (k + 1) d).filter (fun j => f j = false)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
            constructor
            · rintro ⟨⟨h1, h2⟩, hf⟩
              by_cases hjk : j = k
              · exact Or.inl hjk
              · exact Or.inr ⟨⟨by omega, h2⟩, hf⟩
            · rintro (rfl | ⟨⟨h1, h2⟩, hf⟩)
              · exact ⟨⟨le_refl _, hk⟩, hfk⟩
              · exact ⟨⟨by omega, h2⟩, hf⟩
          rw [heq, Finset.card_insert_of_notMem hdisj]
        have hite : (if f k = true then 1 else 0) = 0 := by simp [hfk]
        have hih := ih.2.2.2.2
        have : (if f (k + 1) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
    · have hfk_true : f k = true := by cases hf : f k <;> simp_all
      let hi := runEnd f d k
      have hge : k ≤ hi := runEnd_ge f d k
      have hlt : hi < d := runEnd_lt f d k hk
      have _ : d - (hi + 1) < d - k := by omega
      have hunf : splitRunsAux f d k = (false, k, hi) :: splitRunsAux f d (hi + 1) := by
        rw [splitRunsAux]; simp [hk, hfk, hi]
      rw [hunf]
      have ih := splitRunsAux_spec f d (hi + 1)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro iv hiv; simp only [List.mem_cons] at hiv
        rcases hiv with rfl | hiv
        · exact ⟨le_refl _, hge, hlt⟩
        · have h := ih.1 iv hiv; omega
      · intro iv hiv; simp only [List.mem_cons] at hiv
        rcases hiv with rfl | hiv
        · exact ⟨fun h => by simp at h, fun _ => runEnd_all_true f d k hfk_true⟩
        · exact ih.2.1 iv hiv
      · intro j hj1 hj2
        by_cases hjhi : j ≤ hi
        · exact ⟨(false, k, hi), by simp, hj1, hjhi⟩
        · obtain ⟨iv, hiv, h1, h2⟩ := ih.2.2.1 j (by omega) hj2
          exact ⟨iv, List.mem_cons_of_mem _ hiv, h1, h2⟩
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih.2.2.2.1⟩
        have h := ih.1 b hb; dsimp only; omega
      · rw [List.length_cons]
        have hsub : (Finset.Ico (hi + 1) d).filter (fun j => f j = false) ⊆
            (Finset.Ico k d).filter (fun j => f j = false) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
          exact ⟨⟨by omega, hj.1.2⟩, hj.2⟩
        have hcle := Finset.card_le_card hsub
        have hih := ih.2.2.2.2
        have hite1 : (if f k = true then 1 else 0) = 1 := by simp [hfk_true]
        by_cases hnext : hi + 1 < d
        · have hnf : f (hi + 1) = false := runEnd_next_false f d k hnext
          have hite2 : (if f (hi + 1) = true then 1 else 0) = 0 := by simp [hnf]
          omega
        · have hemp : splitRunsAux f d (hi + 1) = [] := by
            rw [splitRunsAux]; simp [hnext]
          rw [hemp, List.length_nil]; omega
  · have hunf : splitRunsAux f d k = [] := by rw [splitRunsAux]; simp [hk]
    rw [hunf]
    refine ⟨by simp, by simp, fun j hj1 hj2 => by omega, by simp, by simp⟩
termination_by d - k

-- Lemma 5.2 (Green-Tao 2013): Partition of P \ {p} into line pieces and cubic pieces.
theorem partition_lemma_5_2 (P : Finset RP2) (hnc : ∀ l : RP2, linePoints P l ≠ P)
    (L : ℕ) (hL : 30 ≤ L) (hcard : 40 * L + 28 ≤ P.card) :
    ∃ (parts : ∀ p : ↥P, List (PartitionPiece P p.1 L)),
      (∀ p : ↥P,
        (∀ q ∈ P.erase p.1, ∃ piece ∈ parts p, q ∈ piece.pts) ∧
        (parts p).Pairwise (fun A B => Disjoint A.pts B.pts)) ∧
      (∑ p : ↥P, (parts p).length ≤
        4 * P.card + 160 * 3 ^ (160 * L + 113) * (ordinaryLines P).card) := by
  let Lz : ℤ := L
  let mz : ℤ := 10 * Lz + 2
  have hLz : 30 ≤ Lz := by omega
  have hmz : 10 * Lz + 2 ≤ mz := le_refl _
  have hm_nat : mz.toNat = 10 * L + 2 := by omega
  let R : ℕ := 16 * mz.toNat + 80
  have hR_eq : R = 160 * L + 112 := by omega
  have hcard' : 4 * mz.toNat + 20 ≤ P.card := by omega
  -- Construct the partition for each p ∈ P.
  have hper_p : ∀ p : ↥P,
      ∃ (ps : List (PartitionPiece P p.1 L)),
        (∀ q ∈ P.erase p.1, ∃ piece ∈ ps, q ∈ piece.pts) ∧
        ps.Pairwise (fun A B => Disjoint A.pts B.pts) ∧
        ps.length ≤ 4 + 4 * ((realizableSet P).filter (fun σ => ¬ IsLGood P R σ ∧ IsWall P σ p)).card := by
    intro p
    let Lp := (P.erase p.1).image (fun q => join p.1 q)
    have hLp_c : ((P.erase p.1).image (fun q => join p.1 q)).card = Lp.card := rfl
    obtain ⟨ls, σs, hls_inj, hls_mem, hls_surj, hreal, hwall, hσ_inj, hflip, hstep⟩ :=
      dual_line_chamber_chain p
    have hd_ge2 : 2 ≤ Lp.card := by
      by_contra hlt; push Not at hlt
      have hne_er : (P.erase p.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem p.2]; omega
      obtain ⟨q0, hq0⟩ := hne_er
      have h1 : 1 ≤ Lp.card := Finset.card_pos.mpr ⟨join p.1 q0, Finset.mem_image.mpr ⟨q0, hq0, rfl⟩⟩
      have hd1 : Lp.card = 1 := by omega
      apply hnc (join p.1 q0)
      ext r; simp only [linePoints, Finset.mem_filter, and_iff_left_iff_imp]
      intro hr
      by_cases hrp : r = p.1
      · rw [hrp]; exact incident_join_left (Finset.mem_erase.mp hq0).1.symm
      · have hmem1 : join p.1 r ∈ Lp := Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, rfl⟩
        have hmem0 : join p.1 q0 ∈ Lp := Finset.mem_image.mpr ⟨q0, hq0, rfl⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd1
        rw [hx, Finset.mem_singleton] at hmem1 hmem0
        rw [hmem0, ← hmem1]; exact incident_join_right (Ne.symm hrp)
    let f : ℕ → Bool := fun k =>
      if h : 1 ≤ k ∧ k + 1 < Lp.card then
        decide (IsLGood P R (σs ⟨k - 1, by omega⟩) ∧ IsLGood P R (σs ⟨k, by omega⟩))
      else false
    have hf0 : f 0 = false := by simp [f]
    let ivs := splitRunsAux f Lp.card 0
    have hivs := splitRunsAux_spec f Lp.card 0
    -- Build one PartitionPiece for each interval in ivs.
    have hpiece_of_iv : ∀ iv ∈ ivs, ∃ piece : PartitionPiece P p.1 L,
        piece.pts = (Finset.Icc iv.2.1 iv.2.2).biUnion
          (fun k => if hk : k < Lp.card then (linePoints P (ls ⟨k, hk⟩)).erase p.1 else ∅) := by
      intro iv hiv
      have hbd := hivs.1 iv hiv
      have hty := hivs.2.1 iv hiv
      by_cases hflag : iv.1 = true
      · obtain ⟨heq, _⟩ := hty.1 hflag
        let k0 : Fin Lp.card := ⟨iv.2.1, by omega⟩
        have hinc_p : incident p.1 (ls k0) := by
          obtain ⟨q0, hq0, hq0eq⟩ := Finset.mem_image.mp (hls_mem k0)
          rw [← hq0eq]; exact incident_join_left (Finset.mem_erase.mp hq0).1.symm
        let pts0 := (linePoints P (ls k0)).erase p.1
        refine ⟨⟨pts0, fun q hq => by
            rw [Finset.mem_erase] at hq ⊢
            exact ⟨hq.1, (Finset.mem_filter.mp hq.2).1⟩,
          true, ls k0, fun _ => hinc_p,
          fun _ q hq => (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2,
          [], fun h => by simp at h, fun h => by simp at h, fun h => by simp at h,
          fun h => by simp at h, fun h => by simp at h, ∅,
          fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩, ?_⟩
        ext q; simp only [pts0, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · intro hq; exact ⟨iv.2.1, ⟨le_refl _, by omega⟩, by simp [show iv.2.1 < Lp.card by omega, k0, hq]⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, hq⟩
          have hkk : k = iv.2.1 := by omega
          subst hkk; simp only [show iv.2.1 < Lp.card by omega, ↓reduceDIte] at hq; exact hq
      · have hflag_f : iv.1 = false := by cases h : iv.1 <;> simp_all
        have hall_true := hty.2 hflag_f
        have hgood_k : ∀ k, iv.2.1 ≤ k → k ≤ iv.2.2 →
            ∃ (hk1 : 1 ≤ k) (hk2 : k + 1 < Lp.card),
              IsLGood P R (σs ⟨k - 1, by omega⟩) ∧ IsLGood P R (σs ⟨k, by omega⟩) := by
          intro k hk1 hk2
          have hft := hall_true k hk1 hk2
          dsimp only [f] at hft
          by_cases hcond : 1 ≤ k ∧ k + 1 < Lp.card
          · simp only [hcond] at hft
            exact ⟨hcond.1, hcond.2, of_decide_eq_true hft⟩
          · simp only [hcond] at hft; simp at hft
        -- Starting triangle T0 at σs (iv.2.1 - 1) with T0.a = p and T0.c = a_{iv.2.1 - 1}.
        obtain ⟨ha1, ha2, hga0, hga1⟩ := hgood_k iv.2.1 (le_refl _) hbd.2.1
        have hb2 : iv.2.2 + 1 < Lp.card := (hgood_k iv.2.2 hbd.2.1 (le_refl _)).2.1
        have hstep0 := hstep (iv.2.1 - 1) (by omega) (isLGood_isGood hga0)
        obtain ⟨a0, c0, ha0p, hc0p, ha0c0, hwa0, hls0, hσ1⟩ := hstep0
        have hfin0 : (⟨iv.2.1 - 1 + 1, by omega⟩ : Fin Lp.card) = ⟨iv.2.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hls0' : ∀ q : ↥P, incident q.1 (ls ⟨iv.2.1, by omega⟩) ↔ q = p ∨ q = a0 ∨ q = c0 := by
          intro q; rw [← hfin0]; exact hls0 q
        obtain ⟨b0, hbp, hba0, hwb0⟩ : ∃ b0 : ↥P, b0 ≠ p ∧ b0 ≠ a0 ∧ IsWall P (σs ⟨iv.2.1 - 1, by omega⟩) b0 :=
          triangle_has_three_walls (isLGood_isGood hga0).1 ha0p.symm (hwall ⟨iv.2.1 - 1, by omega⟩) hwa0
        let T0 : GoodTri P := ⟨σs ⟨iv.2.1 - 1, by omega⟩, p, b0, a0,
          hbp.symm, hba0, ha0p, hwall _, hwb0, hwa0⟩
        -- By induction on t = 0 .. (iv.2.2 - iv.2.1), T_t := stepJO^[t] T0 tracks the chain!
        have hchain : ∀ (t : ℕ) (_ht : t ≤ iv.2.2 - iv.2.1),
            (stepJO^[t] T0).σ = σs ⟨iv.2.1 - 1 + t, by omega⟩ ∧
            (stepJO^[t] T0).a = p ∧
            (stepJO^[t + 1] T0).σ = σs ⟨iv.2.1 + t, by omega⟩ ∧
            (∀ q : ↥P, incident q.1 (ls ⟨iv.2.1 + t, by omega⟩) ↔
              q = p ∨ q = (stepJO^[t] T0).c ∨ q = (stepJO^[t + 1] T0).b) ∧
            (linePoints P (ls ⟨iv.2.1 + t, by omega⟩)).card = 3 := by
          intro t ht
          induction t with
          | zero =>
            simp only [Function.iterate_zero_apply, add_zero]
            have h2 : IsLGood P 2 T0.σ := isLGood_mono (by omega) hga0
            have hst_eq := stepJO_eq h2
            -- Compute (stepJ T0 h2).σ and .b
            have hc0_eq : thirdOnTriple T0.hca ((isLGood_isGood h2).2 T0.c T0.a T0.hca T0.hc T0.ha) = c0 := by
              have hsp := thirdOnTriple_spec T0.hca ((isLGood_isGood h2).2 T0.c T0.a T0.hca T0.hc T0.ha)
              have hj : join a0.1 p.1 = ls ⟨iv.2.1, by omega⟩ :=
                (join_unique (Subtype.coe_ne_coe.mpr ha0p)
                  ((hls0' a0).mpr (Or.inr (Or.inl rfl))) ((hls0' p).mpr (Or.inl rfl))).symm
              have hinc := hsp.2.2.1
              change incident _ (join a0.1 p.1) at hinc
              rw [hj] at hinc
              rcases (hls0' _).mp hinc with h | h | h
              · exact (hsp.2.1 h).elim
              · exact (hsp.1 h).elim
              · exact h
            have hstep_σ : (stepJO T0).σ = σs ⟨iv.2.1, by omega⟩ := by
              rw [hst_eq]; dsimp only [stepJ]; rw [hc0_eq]
              have heq1 : iv.2.1 - 1 + 1 = iv.2.1 := by omega
              convert hσ1.symm using 2; exact Fin.ext heq1.symm
            have hstep_b : (stepJO T0).b = c0 := by
              rw [hst_eq]; dsimp only [stepJ]; exact hc0_eq
            have hcard3 : (linePoints P (ls ⟨iv.2.1, by omega⟩)).card = 3 := by
              have hset : linePoints P (ls ⟨iv.2.1, by omega⟩) = {p.1, a0.1, c0.1} := by
                ext x; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro ⟨hxP, hinc⟩
                  rcases (hls0' ⟨x, hxP⟩).mp hinc with h | h | h
                  · exact Or.inl (congrArg Subtype.val h)
                  · exact Or.inr (Or.inl (congrArg Subtype.val h))
                  · exact Or.inr (Or.inr (congrArg Subtype.val h))
                · rintro (rfl | rfl | rfl)
                  · exact ⟨p.2, (hls0' p).mpr (Or.inl rfl)⟩
                  · exact ⟨a0.2, (hls0' a0).mpr (Or.inr (Or.inl rfl))⟩
                  · exact ⟨c0.2, (hls0' c0).mpr (Or.inr (Or.inr rfl))⟩
              rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Subtype.coe_ne_coe.mpr ha0c0]
              · simp [Subtype.coe_ne_coe.mpr ha0p.symm, Subtype.coe_ne_coe.mpr hc0p.symm]
            refine ⟨rfl, rfl, hstep_σ, fun q => ?_, hcard3⟩
            change incident q.1 (ls ⟨iv.2.1, by omega⟩) ↔ q = p ∨ q = a0 ∨ q = (stepJO T0).b; rw [hstep_b]; exact hls0' q
          | succ t' ih =>
            obtain ⟨hσt', hat', hσt1, hlst', _⟩ := ih (by omega)
            obtain ⟨hk1, hk2, hgt1, hgt2⟩ := hgood_k (iv.2.1 + (t' + 1)) (by omega) (by omega)
            have hstep_n := hstep (iv.2.1 + t') (by omega) (isLGood_isGood (by
              have heq : iv.2.1 + (t' + 1) - 1 = iv.2.1 + t' := by omega
              convert hgt1 using 2; exact Fin.ext heq))
            obtain ⟨an, cn, hanp, hcnp, hancn, hwan, hlsn, hσn⟩ := hstep_n
            let Tcur := stepJO^[t' + 1] T0
            have hTcur_σ : Tcur.σ = σs ⟨iv.2.1 + t', by omega⟩ := hσt1
            have hTcur_a : Tcur.a = p := by
              dsimp only [Tcur]; rw [Function.iterate_succ_apply', stepJO_a]; exact hat'
            -- Show an = Tcur.c (cannot be Tcur.b because Tcur.b lies on the previous line ls (iv.2.1 + t')).
            have hTcur_good : IsLGood P R Tcur.σ := by
              rw [hTcur_σ]
              have heq : iv.2.1 + (t' + 1) - 1 = iv.2.1 + t' := by omega
              convert hgt1 using 2; exact Fin.ext heq
            have han_eq : an = Tcur.c := by
              have htri := (isLGood_isGood hTcur_good).1
              have hwan' : IsWall P Tcur.σ an := by rw [hTcur_σ]; exact hwan
              rcases wall_eq_of_triangle htri Tcur.hab Tcur.hbc Tcur.hca Tcur.ha Tcur.hb Tcur.hc hwan' with h | h | h
              · exact (hanp (h.trans hTcur_a)).elim
              · exfalso
                have hinc_prev : incident an.1 (ls ⟨iv.2.1 + t', by omega⟩) :=
                  (hlst' an).mpr (Or.inr (Or.inr h))
                have hinc_next : incident an.1 (ls ⟨iv.2.1 + t' + 1, by omega⟩) :=
                  (hlsn an).mpr (Or.inr (Or.inl rfl))
                have hp_prev : incident p.1 (ls ⟨iv.2.1 + t', by omega⟩) :=
                  (hlst' p).mpr (Or.inl rfl)
                have hp_next : incident p.1 (ls ⟨iv.2.1 + t' + 1, by omega⟩) :=
                  (hlsn p).mpr (Or.inl rfl)
                have hleq : ls ⟨iv.2.1 + t', by omega⟩ = ls ⟨iv.2.1 + t' + 1, by omega⟩ := by
                  rw [join_unique (Subtype.coe_ne_coe.mpr hanp.symm) hp_prev hinc_prev,
                      join_unique (Subtype.coe_ne_coe.mpr hanp.symm) hp_next hinc_next]
                have := congrArg Fin.val (hls_inj hleq); dsimp only at this; omega
              · exact h
            have h2cur : IsLGood P 2 Tcur.σ := by
              rw [hTcur_σ]; apply isLGood_mono (by omega : 2 ≤ R)
              have heq : iv.2.1 + (t' + 1) - 1 = iv.2.1 + t' := by omega
              convert hgt1 using 2; exact Fin.ext heq
            have hst_eq := stepJO_eq h2cur
            have hcn_eq : thirdOnTriple Tcur.hca ((isLGood_isGood h2cur).2 Tcur.c Tcur.a Tcur.hca Tcur.hc Tcur.ha) = cn := by
              have hsp := thirdOnTriple_spec Tcur.hca ((isLGood_isGood h2cur).2 Tcur.c Tcur.a Tcur.hca Tcur.hc Tcur.ha)
              have hj : join Tcur.c.1 Tcur.a.1 = ls ⟨iv.2.1 + t' + 1, by omega⟩ := by
                rw [← han_eq, hTcur_a]
                exact (join_unique (Subtype.coe_ne_coe.mpr hanp)
                  ((hlsn an).mpr (Or.inr (Or.inl rfl))) ((hlsn p).mpr (Or.inl rfl))).symm
              have hinc := hsp.2.2.1; rw [hj] at hinc
              rcases (hlsn _).mp hinc with h | h | h
              · exact (hsp.2.1 (h.trans hTcur_a.symm)).elim
              · exact (hsp.1 (h.trans han_eq)).elim
              · exact h
            have hnext_σ : (stepJO Tcur).σ = σs ⟨iv.2.1 + (t' + 1), by omega⟩ := by
              rw [hst_eq]; dsimp only [stepJ]; rw [hcn_eq, ← han_eq, hTcur_σ]
              convert hσn.symm using 2
            have hnext_b : (stepJO Tcur).b = cn := by
              rw [hst_eq]; dsimp only [stepJ]; exact hcn_eq
            have hcard3 : (linePoints P (ls ⟨iv.2.1 + (t' + 1), by omega⟩)).card = 3 := by
              have hset : linePoints P (ls ⟨iv.2.1 + (t' + 1), by omega⟩) = {p.1, an.1, cn.1} := by
                ext x; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro ⟨hxP, hinc⟩
                  rcases (hlsn ⟨x, hxP⟩).mp hinc with h | h | h
                  · exact Or.inl (congrArg Subtype.val h)
                  · exact Or.inr (Or.inl (congrArg Subtype.val h))
                  · exact Or.inr (Or.inr (congrArg Subtype.val h))
                · rintro (rfl | rfl | rfl)
                  · exact ⟨p.2, (hlsn p).mpr (Or.inl rfl)⟩
                  · exact ⟨an.2, (hlsn an).mpr (Or.inr (Or.inl rfl))⟩
                  · exact ⟨cn.2, (hlsn cn).mpr (Or.inr (Or.inr rfl))⟩
              rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Subtype.coe_ne_coe.mpr hancn]
              · simp [Subtype.coe_ne_coe.mpr hanp.symm, Subtype.coe_ne_coe.mpr hcnp.symm]
            refine ⟨by convert hTcur_σ using 2; ext; dsimp only; omega, hTcur_a, ?_, fun q => ?_, hcard3⟩
            · rw [Function.iterate_succ_apply']; exact hnext_σ
            · rw [Function.iterate_succ_apply' stepJO (t' + 1) T0]; change incident q.1 (ls ⟨iv.2.1 + (t' + 1), by omega⟩) ↔ q = p ∨ q = Tcur.c ∨ q = (stepJO Tcur).b; rw [hnext_b, ← han_eq]; exact hlsn q
        -- Extract cubic components at each step t = 0 .. (iv.2.2 - iv.2.1 + 1), all sharing cs0!
        have hstep_good : ∀ t : ℕ, t ≤ iv.2.2 - iv.2.1 + 1 →
            IsLGood P R (stepJO^[t] T0).σ := by
          intro t ht
          by_cases ht0 : t = 0
          · subst ht0; exact hga0
          · obtain ⟨_, _, _, hgt⟩ := hgood_k (iv.2.1 + (t - 1)) (by omega) (by omega)
            have hc := (hchain (t - 1) (by omega)).2.2.1
            have heq : t - 1 + 1 = t := by omega
            rw [heq] at hc; rw [hc]; exact hgt
        -- Extract grid & comps for T0
        obtain ⟨G0, hD0, hp0P, hq0P, hr0P, hp00, hq00, hr00, hp0f, hq0f, hr0f⟩ :=
          extract_triangularGrid_of_isLGood (L := Lz) (m := mz) (by omega) (by omega) T0 hcard' (hstep_good 0 (by omega))
        obtain ⟨cs0, hcs0_len, hcs0_deg, hcs0_cov, hcs0_size⟩ :=
          triangularGrid_to_comps (by omega) (by omega) G0 hD0
        have hgrid0_sub : gridPointSet G0 ⊆ P := by
          intro x hx; simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx
          rcases hx with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨k, hk, rfl⟩
          · exact hp0P i hi.1 hi.2
          · exact hq0P j hj.1 hj.2
          · exact hr0P k hk.1 hk.2
        have hcs0_Psize : ∀ C ∈ cs0, L ≤ (P.filter (fun x => C.mem x)).card := by
          intro C hC
          have h1 := hcs0_size C hC
          have h2 : (gridPointSet G0).filter (fun x => C.mem x) ⊆ P.filter (fun x => C.mem x) :=
            Finset.filter_subset_filter _ hgrid0_sub
          have h3 := Finset.card_le_card h2
          omega
        -- By induction on t, every grid point of stepJO^[t] T0 lies on cs0!
        have hall_on_cs0 : ∀ t : ℕ, t ≤ iv.2.2 - iv.2.1 + 1 →
            (∃ C ∈ cs0, C.mem (stepJO^[t] T0).a.1) ∧
            (∃ C ∈ cs0, C.mem (stepJO^[t] T0).b.1) ∧
            (∃ C ∈ cs0, C.mem (stepJO^[t] T0).c.1) := by
          have hind : ∀ t : ℕ, t ≤ iv.2.2 - iv.2.1 + 1 →
              ∃ Gt : TriangularGrid (-2 * Lz) (2 * Lz) (-mz) (-1) 1 mz,
                (∀ i, Gt.p i = (gridP (iterJ 2 (stepJO^[t] T0)) i).1) ∧
                (∀ j, Gt.q j = (gridQ (iterJ 2 (stepJO^[t] T0)) j).1) ∧
                (∀ k, Gt.r k = (gridR (iterJ 2 (stepJO^[t] T0)) k).1) ∧
                Gt.p 0 = (stepJO^[t] T0).a.1 ∧ Gt.q (-2) = (stepJO^[t] T0).b.1 ∧ Gt.r 1 = (stepJO^[t] T0).c.1 ∧
                ∃ cst : List IrredComp, cst.length ≤ 3 ∧
                  (∀ x ∈ gridPointSet Gt, ∃ C ∈ cst, C.mem x) ∧
                  (∀ C ∈ cst, Lz.toNat ≤ ((gridPointSet Gt).filter (fun x => C.mem x)).card) ∧
                  (∀ x : RP2, (∃ C ∈ cst, C.mem x) ↔ (∃ C ∈ cs0, C.mem x)) := by
            intro t ht
            induction t with
            | zero =>
              exact ⟨G0, hp0f, hq0f, hr0f, hp00, hq00, hr00, cs0, hcs0_len, hcs0_cov, hcs0_size, fun _ => Iff.rfl⟩
            | succ t' ih =>
              obtain ⟨Gt', hpt', hqt', hrt', _, _, _, cst', hlen', hcov', hsize', hiff'⟩ := ih (by omega)
              obtain ⟨Gn, hDn, _, _, _, hpn0, hqn0, hrn0, hpnf, hqnf, hrnf⟩ :=
                extract_triangularGrid_of_isLGood (L := Lz) (m := mz) (by omega) (by omega)
                  (stepJO^[t' + 1] T0) hcard' (hstep_good (t' + 1) ht)
              obtain ⟨csn, hlenn, _, hcovn, hsizen⟩ := triangularGrid_to_comps (by omega) (by omega) Gn hDn
              have hstep_next : IsLGood P R (stepJO (stepJO^[t'] T0)).σ := by
                have h := hstep_good (t' + 1) ht
                rwa [Function.iterate_succ_apply'] at h
              have hsame := stepJO_comps_same_union hLz hmz hcard'
                (hstep_good t' (by omega)) hstep_next
                hpt' hqt' hrt'
                (by intro i; rw [hpnf, Function.iterate_succ_apply'])
                (by intro j; rw [hqnf, Function.iterate_succ_apply'])
                (by intro k; rw [hrnf, Function.iterate_succ_apply'])
                hlen' hlenn hcov' hcovn hsize' hsizen
              exact ⟨Gn, hpnf, hqnf, hrnf, hpn0, hqn0, hrn0, csn, hlenn, hcovn, hsizen,
                fun x => (hsame x).symm.trans (hiff' x)⟩
          intro t ht
          obtain ⟨Gt, _, _, _, hpa, hqb, hrc, cst, _, hcovt, _, hifft⟩ := hind t ht
          have hmem_p : Gt.p 0 ∈ gridPointSet Gt := by
            simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
            exact Or.inl (Or.inl ⟨0, ⟨by omega, by omega⟩, rfl⟩)
          have hmem_q : Gt.q (-2) ∈ gridPointSet Gt := by
            simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
            exact Or.inl (Or.inr ⟨-2, ⟨by omega, by omega⟩, rfl⟩)
          have hmem_r : Gt.r 1 ∈ gridPointSet Gt := by
            simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
            exact Or.inr ⟨1, ⟨by omega, by omega⟩, rfl⟩
          exact ⟨(hifft _).mp (hcovt _ (hpa ▸ hmem_p)),
                 (hifft _).mp (hcovt _ (hqb ▸ hmem_q)),
                 (hifft _).mp (hcovt _ (hrc ▸ hmem_r))⟩
        -- Build the cubic PartitionPiece for interval iv!
        let tripleLs : Finset RP2 :=
          (Finset.Icc iv.2.1 iv.2.2).image (fun k => if hk : k < Lp.card then ls ⟨k, hk⟩ else ls ⟨0, by omega⟩)
        let pts0 := tripleLs.biUnion (fun l => (linePoints P l).erase p.1)
        have hpts_eq : pts0 = (Finset.Icc iv.2.1 iv.2.2).biUnion
            (fun k => if hk : k < Lp.card then (linePoints P (ls ⟨k, hk⟩)).erase p.1 else ∅) := by
          ext q; simp only [pts0, tripleLs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
          constructor
          · rintro ⟨l, ⟨k, ⟨hk1, hk2⟩, rfl⟩, hq⟩
            have hk : k < Lp.card := by omega
            simp only [hk, ↓reduceDIte] at hq
            exact ⟨k, ⟨hk1, hk2⟩, by simp only [hk, ↓reduceDIte]; exact hq⟩
          · rintro ⟨k, ⟨hk1, hk2⟩, hq⟩
            have hk : k < Lp.card := by omega
            simp only [hk, ↓reduceDIte] at hq
            exact ⟨ls ⟨k, hk⟩, ⟨k, ⟨hk1, hk2⟩, by simp [hk]⟩, hq⟩
        refine ⟨⟨pts0, fun q hq => by
            rw [hpts_eq] at hq
            obtain ⟨k, _, hqk⟩ := Finset.mem_biUnion.mp hq
            split_ifs at hqk with hk
            · rw [Finset.mem_erase] at hqk ⊢; exact ⟨hqk.1, (Finset.mem_filter.mp hqk.2).1⟩
            · simp at hqk,
          false, ls ⟨0, by omega⟩, fun h => by simp at h, fun h => by simp at h,
          cs0, fun _ => hcs0_len, fun _ => hcs0_deg,
          fun _ => (hall_on_cs0 0 (by omega)).1,
          fun _ q hq => by
            rw [hpts_eq] at hq
            obtain ⟨k, hkI, hqk⟩ := Finset.mem_biUnion.mp hq
            rw [Finset.mem_Icc] at hkI
            have hk : k < Lp.card := by omega
            simp only [hk, ↓reduceDIte, Finset.mem_erase, linePoints, Finset.mem_filter] at hqk
            let t := k - iv.2.1
            have ht : t ≤ iv.2.2 - iv.2.1 := by omega
            have hkt : iv.2.1 + t = k := by omega
            have hch := (hchain t ht).2.2.2.1 ⟨q, hqk.2.1⟩
            have hinc : incident q (ls ⟨iv.2.1 + t, by omega⟩) := by
              convert hqk.2.2 using 2; exact Fin.ext hkt
            rcases hch.mp hinc with h | h | h
            · exact (hqk.1 (congrArg Subtype.val h)).elim
            · have hqeq : q = (stepJO^[t] T0).c.1 := congrArg Subtype.val h
              rw [hqeq]; exact (hall_on_cs0 t (by omega)).2.2
            · have hqeq : q = (stepJO^[t + 1] T0).b.1 := congrArg Subtype.val h
              rw [hqeq]; exact (hall_on_cs0 (t + 1) (by omega)).2.1,
          fun _ => hcs0_Psize,
          tripleLs,
          fun _ l hl => by
            obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp hl
            rw [Finset.mem_Icc] at hkI
            have hk : k < Lp.card := by omega
            simp only [hk, ↓reduceDIte]
            obtain ⟨q0, hq0, hq0eq⟩ := Finset.mem_image.mp (hls_mem ⟨k, hk⟩)
            rw [← hq0eq]; exact incident_join_left (Finset.mem_erase.mp hq0).1.symm,
          fun _ l hl => by
            obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp hl
            rw [Finset.mem_Icc] at hkI
            have hk : k < Lp.card := by omega
            simp only [hk, ↓reduceDIte]
            let t := k - iv.2.1
            have hkt : iv.2.1 + t = k := by omega
            have hc3 := (hchain t (by omega)).2.2.2.2
            have hfin : (⟨k, hk⟩ : Fin Lp.card) = ⟨iv.2.1 + t, by omega⟩ := Fin.ext hkt.symm
            rw [hfin]; exact hc3,
          fun _ => rfl⟩, hpts_eq⟩
    -- Assemble ps by mapping over ivs.attach
    let ps : List (PartitionPiece P p.1 L) :=
      ivs.attach.map (fun ⟨iv, hiv⟩ => Classical.choose (hpiece_of_iv iv hiv))
    have hps_pts : ∀ (x : {iv // iv ∈ ivs}),
        (Classical.choose (hpiece_of_iv x.1 x.2)).pts =
          (Finset.Icc x.1.2.1 x.1.2.2).biUnion
            (fun k => if hk : k < Lp.card then (linePoints P (ls ⟨k, hk⟩)).erase p.1 else ∅) :=
      fun x => Classical.choose_spec (hpiece_of_iv x.1 x.2)
    refine ⟨ps, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨k, hk_eq⟩ := hls_surj (join p.1 q) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      obtain ⟨iv, hiv, hk1, hk2⟩ := hivs.2.2.1 k.1 (Nat.zero_le _) k.2
      refine ⟨Classical.choose (hpiece_of_iv iv hiv),
        List.mem_map.mpr ⟨⟨iv, hiv⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      rw [hps_pts ⟨iv, hiv⟩]
      refine Finset.mem_biUnion.mpr ⟨k.1, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, ?_⟩
      have hk2 : k.1 < Lp.card := k.2
      simp only [hk2, ↓reduceDIte]
      simp only [Finset.mem_erase, linePoints, Finset.mem_filter]
      exact ⟨(Finset.mem_erase.mp hq).1, (Finset.mem_erase.mp hq).2,
        by rw [hk_eq]; exact incident_join_right (Finset.mem_erase.mp hq).1.symm⟩
    · rw [List.pairwise_map]
      have hpw_att : ivs.attach.Pairwise (fun a b => a.1.2.2 < b.1.2.1) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have := (List.pairwise_iff_getElem.mp hivs.2.2.2.1) i j (by simpa using hi) (by simpa using hj) hij
        simpa using this
      refine List.Pairwise.imp_of_mem ?_ hpw_att
      intro a b _ _ hlt
      rw [hps_pts a, hps_pts b, Finset.disjoint_left]
      intro q hqa hqb
      obtain ⟨k1, hk1I, hq1⟩ := Finset.mem_biUnion.mp hqa
      obtain ⟨k2, hk2I, hq2⟩ := Finset.mem_biUnion.mp hqb
      rw [Finset.mem_Icc] at hk1I hk2I
      split_ifs at hq1 with hk1
      · split_ifs at hq2 with hk2
        · rw [Finset.mem_erase] at hq1 hq2
          have hinc1 := (Finset.mem_filter.mp hq1.2).2
          have hinc2 := (Finset.mem_filter.mp hq2.2).2
          have hp1 : incident p.1 (ls ⟨k1, hk1⟩) := by
            obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp (hls_mem ⟨k1, hk1⟩)
            rw [← hreq]; exact incident_join_left (Finset.mem_erase.mp hr).1.symm
          have hp2 : incident p.1 (ls ⟨k2, hk2⟩) := by
            obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp (hls_mem ⟨k2, hk2⟩)
            rw [← hreq]; exact incident_join_left (Finset.mem_erase.mp hr).1.symm
          have hleq : ls ⟨k1, hk1⟩ = ls ⟨k2, hk2⟩ := by
            rw [join_unique hq1.1.symm hp1 hinc1, join_unique hq1.1.symm hp2 hinc2]
          have := congrArg Fin.val (hls_inj hleq); dsimp only at this; omega
        · simp at hq2
      · simp at hq1
    · -- Bound ps.length ≤ 4 + 4 * bad(p)
      have hlen : ps.length = ivs.length := by simp [ps]
      rw [hlen]
      have hbd1 := hivs.2.2.2.2
      have hite0 : (if f 0 = true then 1 else 0) = 0 := by simp [hf0]
      -- Bound #{k < Lp.card | f k = false} ≤ 2 + 2 * bad(p)
      let badCh := (Finset.univ : Finset (Fin (Lp.card - 1))).filter (fun i => ¬ IsLGood P R (σs i))
      have hbad_le : badCh.card ≤ ((realizableSet P).filter (fun σ => ¬ IsLGood P R σ ∧ IsWall P σ p)).card := by
        have himg : badCh.image σs ⊆ (realizableSet P).filter (fun σ => ¬ IsLGood P R σ ∧ IsWall P σ p) := by
          intro σ hσ
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hσ
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreal i⟩, hi.2, hwall i⟩
        rw [← Finset.card_image_of_injective badCh hσ_inj]
        exact Finset.card_le_card himg
      have hf_false_le : ((Finset.Ico 0 Lp.card).filter (fun j => f j = false)).card ≤ 2 + 2 * badCh.card := by
        have hsub : (Finset.Ico 0 Lp.card).filter (fun j => f j = false) ⊆
            ({0, Lp.card - 1} : Finset ℕ) ∪ (badCh.image (fun i => i.1 + 1) ∪ badCh.image (fun i => i.1)) := by
          intro k hk
          rw [Finset.mem_filter, Finset.mem_Ico] at hk
          by_cases hk0 : k = 0
          · exact Finset.mem_union_left _ (by simp [hk0])
          · by_cases hkl : k = Lp.card - 1
            · exact Finset.mem_union_left _ (by simp [hkl])
            · refine Finset.mem_union_right _ ?_
              have hcond : 1 ≤ k ∧ k + 1 < Lp.card := by omega
              have hff := hk.2; dsimp only [f] at hff; simp only [hcond] at hff
              have hnot : ¬ (IsLGood P R (σs ⟨k - 1, by omega⟩) ∧ IsLGood P R (σs ⟨k, by omega⟩)) :=
                of_decide_eq_false hff
              rw [not_and_or] at hnot
              rcases hnot with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, by dsimp only; omega⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le ({0, Lp.card - 1} : Finset ℕ) (badCh.image (fun i => i.1 + 1) ∪ badCh.image (fun i => i.1))
        have h3 := Finset.card_union_le (badCh.image (fun i => i.1 + 1)) (badCh.image (fun i => i.1))
        have h4 : ({0, Lp.card - 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        have h5 : (badCh.image (fun i => i.1 + 1)).card ≤ badCh.card := Finset.card_image_le
        have h6 : (badCh.image (fun i => i.1)).card ≤ badCh.card := Finset.card_image_le
        omega
      dsimp only [ivs] at *; omega
  -- Choose parts for every p and sum the length bound over p ∈ P!
  refine ⟨fun p => Classical.choose (hper_p p),
    fun p => ⟨(Classical.choose_spec (hper_p p)).1, (Classical.choose_spec (hper_p p)).2.1⟩, ?_⟩
  have hsum1 : ∑ p : ↥P, (Classical.choose (hper_p p)).length ≤
      ∑ p : ↥P, (4 + 4 * ((realizableSet P).filter (fun σ => ¬ IsLGood P R σ ∧ IsWall P σ p)).card) :=
    Finset.sum_le_sum fun p _ => (Classical.choose_spec (hper_p p)).2.2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      ← Finset.mul_sum] at hsum1
  -- Swap the double sum over p and σ!
  have hswap : ∑ p : ↥P, ((realizableSet P).filter (fun σ => ¬ IsLGood P R σ ∧ IsWall P σ p)).card =
      ∑ σ ∈ (realizableSet P).filter (fun σ => ¬ IsLGood P R σ), wallCount P σ := by
    simp only [Finset.card_filter, wallCount, wallSet]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hgood : ¬ IsLGood P R σ
    · simp [hgood]
    · simp [hgood]
  have hwall_bd := not_isLGood_wallCount_bound P hnc R
  have hpow : 4 * (40 * (3 ^ (R + 1) - 1) * (ordinaryLines P).card) ≤
      160 * 3 ^ (160 * L + 113) * (ordinaryLines P).card := by
    rw [hR_eq]
    have hle : 3 ^ (160 * L + 112 + 1) - 1 ≤ 3 ^ (160 * L + 113) := Nat.sub_le _ 1
    calc 4 * (40 * (3 ^ (160 * L + 112 + 1) - 1) * (ordinaryLines P).card)
        = 160 * (3 ^ (160 * L + 112 + 1) - 1) * (ordinaryLines P).card := by ring
      _ ≤ 160 * 3 ^ (160 * L + 113) * (ordinaryLines P).card := by gcongr
  calc ∑ p : ↥P, (Classical.choose (hper_p p)).length
      ≤ P.card * 4 + 4 * ∑ σ ∈ (realizableSet P).filter (fun σ => ¬ IsLGood P R σ), wallCount P σ := by
        rw [← hswap]; exact hsum1
    _ ≤ P.card * 4 + 4 * (40 * (3 ^ (R + 1) - 1) * (ordinaryLines P).card) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hwall_bd) _
    _ ≤ 4 * P.card + 160 * 3 ^ (160 * L + 113) * (ordinaryLines P).card := by
        rw [Nat.mul_comm P.card 4]; exact Nat.add_le_add_left hpow _

-- Proposition 5.1 (Cheap Structure Theorem): if m(P) ≤ K * |P|, then P is covered by ≤ C_1(K)
-- irreducible components of degree ≤ 3.
theorem cheap_structure_prop_5_1 (P : Finset RP2) (hnc : ∀ l : RP2, linePoints P l ≠ P)
    (K : ℕ) (hord : (ordinaryLines P).card ≤ K * P.card) (hcard : 1228 ≤ P.card) :
    ∃ cs : List IrredComp,
      cs.length ≤ 3 * (4 + 160 * 3 ^ 4913 * K) ∧
      (∀ x ∈ P, ∃ C ∈ cs, C.mem x) := by
  obtain ⟨parts, hcov, hsum⟩ := partition_lemma_5_2 P hnc 30 (le_refl 30) (by omega)
  have hne : (Finset.univ : Finset ↥P).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_coe]; omega
  obtain ⟨p0, _, hp0_min⟩ := Finset.exists_min_image Finset.univ (fun p : ↥P => (parts p).length) hne
  have hmul_le : P.card * (parts p0).length ≤ ∑ p : ↥P, (parts p).length := by
    calc P.card * (parts p0).length
        = ∑ _p : ↥P, (parts p0).length := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      _ ≤ ∑ p : ↥P, (parts p).length := Finset.sum_le_sum fun p _ => hp0_min p (Finset.mem_univ p)
  have hbound_sum : ∑ p : ↥P, (parts p).length ≤ (4 + 160 * 3 ^ 4913 * K) * P.card := by
    have h1 : 160 * 3 ^ (160 * 30 + 113) * (ordinaryLines P).card ≤
        160 * 3 ^ 4913 * (K * P.card) := by
      have heq : 160 * 30 + 113 = 4913 := by norm_num
      rw [heq]; exact Nat.mul_le_mul_left _ hord
    calc ∑ p : ↥P, (parts p).length
        ≤ 4 * P.card + 160 * 3 ^ (160 * 30 + 113) * (ordinaryLines P).card := hsum
      _ ≤ 4 * P.card + 160 * 3 ^ 4913 * (K * P.card) := by omega
      _ = (4 + 160 * 3 ^ 4913 * K) * P.card := by rw [Nat.add_mul, Nat.mul_assoc (160 * 3 ^ 4913)]
  have hp0_len : (parts p0).length ≤ 4 + 160 * 3 ^ 4913 * K := by
    have hpos : 0 < P.card := by omega
    have hle : (parts p0).length * P.card ≤ (4 + 160 * 3 ^ 4913 * K) * P.card := by
      rw [Nat.mul_comm]; exact hmul_le.trans hbound_sum
    exact Nat.le_of_mul_le_mul_right hle hpos
  let cs : List IrredComp :=
    (parts p0).flatMap (fun piece => if piece.isLine then [IrredComp.line piece.line] else piece.comps)
  refine ⟨cs, ?_, ?_⟩
  · have hlen_flat : cs.length ≤ 3 * (parts p0).length := by
      have hgen : ∀ (l : List (PartitionPiece P p0.1 30)),
          (l.flatMap (fun piece => if piece.isLine then [IrredComp.line piece.line] else piece.comps)).length ≤
            3 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          by_cases hfl : a.isLine = true
          · simp only [hfl, ↓reduceIte, List.length_singleton]; omega
          · have hfl' : a.isLine = false := by cases h : a.isLine <;> simp_all
            simp only [hfl', Bool.false_eq_true, ↓reduceIte]
            have := a.hcomps_len hfl'; omega
      exact hgen (parts p0)
    omega
  · intro x hx
    by_cases hxp : x = p0.1
    · -- Pick any q ∈ P.erase p0.1; the piece containing q also covers p0.1!
      have hne_er : (P.erase p0.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem p0.2]; omega
      obtain ⟨q, hq⟩ := hne_er
      obtain ⟨piece, hpmem, _⟩ := (hcov p0).1 q hq
      rw [hxp]
      by_cases hfl : piece.isLine = true
      · refine ⟨IrredComp.line piece.line, List.mem_flatMap.mpr ⟨piece, hpmem, by simp [hfl]⟩, piece.hline_p hfl⟩
      · have hfl' : piece.isLine = false := by cases h : piece.isLine <;> simp_all
        obtain ⟨C, hC, hCp⟩ := piece.hcomps_p hfl'
        exact ⟨C, List.mem_flatMap.mpr ⟨piece, hpmem, by simp [hfl', hC]⟩, hCp⟩
    · obtain ⟨piece, hpmem, hqx⟩ := (hcov p0).1 x (Finset.mem_erase.mpr ⟨hxp, hx⟩)
      by_cases hfl : piece.isLine = true
      · refine ⟨IrredComp.line piece.line, List.mem_flatMap.mpr ⟨piece, hpmem, by simp [hfl]⟩, piece.hline_pts hfl x hqx⟩
      · have hfl' : piece.isLine = false := by cases h : piece.isLine <;> simp_all
        obtain ⟨C, hC, hCx⟩ := piece.hcomps_pts hfl' x hqx
        exact ⟨C, List.mem_flatMap.mpr ⟨piece, hpmem, by simp [hfl', hC]⟩, hCx⟩

end Conjectures.Goldbach.GreenTao2013
