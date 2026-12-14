import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.CubicComponents

namespace Conjectures.Goldbach.GreenTao2013

structure DistinctGridPoints {L m : ℤ}
    (G : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m) : Prop where
  p_inj : ∀ i1 i2 : ℤ, -2 * L ≤ i1 → i1 ≤ 2 * L → -2 * L ≤ i2 → i2 ≤ 2 * L →
    G.p i1 = G.p i2 → i1 = i2
  q_inj : ∀ j1 j2 : ℤ, -m ≤ j1 → j1 ≤ -1 → -m ≤ j2 → j2 ≤ -1 →
    G.q j1 = G.q j2 → j1 = j2
  r_inj : ∀ k1 k2 : ℤ, 1 ≤ k1 → k1 ≤ m → 1 ≤ k2 → k2 ≤ m →
    G.r k1 = G.r k2 → k1 = k2
  pq_ne : ∀ i j : ℤ, -2 * L ≤ i → i ≤ 2 * L → -m ≤ j → j ≤ -1 → G.p i ≠ G.q j
  pr_ne : ∀ i k : ℤ, -2 * L ≤ i → i ≤ 2 * L → 1 ≤ k → k ≤ m → G.p i ≠ G.r k
  qr_ne : ∀ j k : ℤ, -m ≤ j → j ≤ -1 → 1 ≤ k → k ≤ m → G.q j ≠ G.r k

lemma distinct_triple_lines {L m : ℤ}
    (G : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m)
    (hD : DistinctGridPoints G)
    {i j k i' j' k' : ℤ}
    (hi : -2 * L ≤ i ∧ i ≤ 2 * L) (hj : -m ≤ j ∧ j ≤ -1) (hk : 1 ≤ k ∧ k ≤ m)
    (hi' : -2 * L ≤ i' ∧ i' ≤ 2 * L) (hj' : -m ≤ j' ∧ j' ≤ -1) (hk' : 1 ≤ k' ∧ k' ≤ m)
    (hs : i + j + k = 0) (hs' : i' + j' + k' = 0)
    (heq : join (G.p i) (G.q j) = join (G.p i') (G.q j')) :
    i = i' ∧ j = j' ∧ k = k' := by
  have hc' := G.collinear i' j' k' hi'.1 hi'.2 hj'.1 hj'.2 hk'.1 hk'.2 hs'
  have hp' : incident (G.p i') (join (G.p i) (G.q j)) := by rw [heq]; exact incident_join_left hc'.1
  have hq' : incident (G.q j') (join (G.p i) (G.q j)) := by rw [heq]; exact incident_join_right hc'.1
  have hpi := G.exclusive_p i i' j k hi.1 hi.2 hi'.1 hi'.2 hj.1 hj.2 hk.1 hk.2 hs hp'
  have hqj := G.exclusive_q i j j' k hi.1 hi.2 hj.1 hj.2 hj'.1 hj'.2 hk.1 hk.2 hs hq'
  have hi_eq : i = i' := by
    rcases hpi with h | h | h
    · exact (hD.p_inj i' i hi'.1 hi'.2 hi.1 hi.2 h).symm
    · exact (hD.pq_ne i' j hi'.1 hi'.2 hj.1 hj.2 h).elim
    · exact (hD.pr_ne i' k hi'.1 hi'.2 hk.1 hk.2 h).elim
  have hj_eq : j = j' := by
    rcases hqj with h | h | h
    · exact (hD.pq_ne i j' hi.1 hi.2 hj'.1 hj'.2 h.symm).elim
    · exact (hD.q_inj j' j hj'.1 hj'.2 hj.1 hj.2 h).symm
    · exact (hD.qr_ne j' k hj'.1 hj'.2 hk.1 hk.2 h).elim
  exact ⟨hi_eq, hj_eq, by omega⟩

-- Helper: no triple in Omega can have all 3 points on a single line if we have
-- at most 3 forbidden triples (each line of the cubic can contain at most 1 triple)
lemma no_triple_on_line_in_omega {L m : ℤ} (hL : 10 ≤ L) (hm : 10 * L ≤ m)
    (G : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m)
    (hD : DistinctGridPoints G)
    (l : RP2) (bad : Finset (ℤ × ℤ × ℤ)) (hbad_card : bad.card ≤ 3)
    (hother : ∀ i' j' k' : ℤ, -L ≤ i' → i' ≤ L → -2 * L ≤ j' → j' < -L →
      L < k' → k' ≤ 2 * L → i' + j' + k' = 0 → (i', j', k') ∉ bad →
      incident (G.p i') l ∨ incident (G.q j') l ∨ incident (G.r k') l)
    {i j k : ℤ} (hi : -L ≤ i ∧ i ≤ L) (hj : -2 * L ≤ j ∧ j < -L)
    (hk : L < k ∧ k ≤ 2 * L) (hs : i + j + k = 0) :
    ¬ (incident (G.p i) l ∧ incident (G.q j) l ∧ incident (G.r k) l) := by
  intro ⟨hpl, hql, hrl⟩
  have hc := G.collinear i j k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs
  have hline : join (G.p i) (G.q j) = l := (join_unique hc.1 hpl hql).symm
  -- Find a triple (i', j', k') in Omega with i' ≠ i, j' ≠ j, k' ≠ k and (i', j', k') ∉ bad
  -- Pick j' ∈ {-2L, -2L+1, ..., -2L+4} \ {j} and k' ∈ {2L-4, ..., 2L} \ {k}
  -- Better: consider the 5 pairs for s = 0..4: j_s = -2L + s, k_s = 2L - 2*s?
  -- Wait: if j' = -2L + a (0 ≤ a ≤ 4) and k' = 2L - b (0 ≤ b ≤ 4), then i' = b - a ∈ [-4, 4] ⊆ [-L, L]!
  -- There are 5*5 = 25 pairs (a, b) ∈ {0..4}×{0..4}.
  -- At most 5 have j' = j, at most 5 have k' = k, at most 5 have i' = i, at most 3 are in bad!
  -- 25 - 5 - 5 - 5 - 3 = 7 > 0!
  let cand : Finset (Fin 5 × Fin 5) :=
    Finset.univ.filter (fun ab =>
      let j' : ℤ := -2 * L + (ab.1 : ℤ)
      let k' : ℤ := 2 * L - (ab.2 : ℤ)
      let i' : ℤ := (ab.2 : ℤ) - (ab.1 : ℤ)
      i' ≠ i ∧ j' ≠ j ∧ k' ≠ k ∧ (i', j', k') ∉ bad)
  have hcand_nonempty : cand.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let B1 := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun ab => ((ab.2 : ℤ) - (ab.1 : ℤ)) = i)
    let B2 := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun ab => (-2 * L + (ab.1 : ℤ)) = j)
    let B3 := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun ab => (2 * L - (ab.2 : ℤ)) = k)
    let B4 := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun ab =>
      (((ab.2 : ℤ) - (ab.1 : ℤ), -2 * L + (ab.1 : ℤ), 2 * L - (ab.2 : ℤ)) ∈ bad))
    have hcov : (Finset.univ : Finset (Fin 5 × Fin 5)) ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
      intro ab _
      by_contra hnot
      have hmem : ab ∈ cand := by
        simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [B1, B2, B3, B4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        push Not at hnot
        exact ⟨hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    have hB1 : B1.card ≤ 5 := by
      have hinj : Set.InjOn Prod.fst (B1 : Set (Fin 5 × Fin 5)) := by
        intro x hx y hy hxy
        simp only [B1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        ext
        · exact congrArg Fin.val hxy
        · have : (x.1 : ℤ) = (y.1 : ℤ) := by exact_mod_cast congrArg Fin.val hxy
          omega
      calc B1.card = (B1.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 5 := by simp
    have hB2 : B2.card ≤ 5 := by
      have hinj : Set.InjOn Prod.snd (B2 : Set (Fin 5 × Fin 5)) := by
        intro x hx y hy hxy
        simp only [B2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        ext
        · omega
        · exact congrArg Fin.val hxy
      calc B2.card = (B2.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 5 := by simp
    have hB3 : B3.card ≤ 5 := by
      have hinj : Set.InjOn Prod.fst (B3 : Set (Fin 5 × Fin 5)) := by
        intro x hx y hy hxy
        simp only [B3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        ext
        · exact congrArg Fin.val hxy
        · omega
      calc B3.card = (B3.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 5 := by simp
    have hB4 : B4.card ≤ 3 := by
      let f : Fin 5 × Fin 5 → ℤ × ℤ × ℤ := fun ab =>
        ((ab.2 : ℤ) - (ab.1 : ℤ), -2 * L + (ab.1 : ℤ), 2 * L - (ab.2 : ℤ))
      have hinj : Set.InjOn f (B4 : Set (Fin 5 × Fin 5)) := by
        intro x _ y _ hxy
        have h1 : -2 * L + (x.1 : ℤ) = -2 * L + (y.1 : ℤ) := congrArg (fun t => t.2.1) hxy
        have h2 : 2 * L - (x.2 : ℤ) = 2 * L - (y.2 : ℤ) := congrArg (fun t => t.2.2) hxy
        ext <;> omega
      have hsub : B4.image f ⊆ bad := by
        intro t ht
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp ht
        exact (Finset.mem_filter.mp hab).2
      calc B4.card = (B4.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ bad.card := Finset.card_le_card hsub
        _ ≤ 3 := hbad_card
    have htot : (Finset.univ : Finset (Fin 5 × Fin 5)).card ≤ B1.card + B2.card + B3.card + B4.card := by
      calc (Finset.univ : Finset (Fin 5 × Fin 5)).card
          ≤ (B1 ∪ B2 ∪ B3 ∪ B4).card := Finset.card_le_card hcov
        _ ≤ (B1 ∪ B2 ∪ B3).card + B4.card := Finset.card_union_le _ _
        _ ≤ (B1 ∪ B2).card + B3.card + B4.card := by linarith [Finset.card_union_le (B1 ∪ B2) B3]
        _ ≤ B1.card + B2.card + B3.card + B4.card := by linarith [Finset.card_union_le B1 B2]
    have h25 : (Finset.univ : Finset (Fin 5 × Fin 5)).card = 25 := by decide
    omega
  obtain ⟨⟨a, b⟩, hab⟩ := hcand_nonempty
  simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  let j' : ℤ := -2 * L + (a : ℤ)
  let k' : ℤ := 2 * L - (b : ℤ)
  let i' : ℤ := (b : ℤ) - (a : ℤ)
  have hi'_ne : i' ≠ i := hab.1
  have hj'_ne : j' ≠ j := hab.2.1
  have hk'_ne : k' ≠ k := hab.2.2.1
  have hnbad : (i', j', k') ∉ bad := hab.2.2.2
  have ha5 : (a : ℤ) < 5 := by exact_mod_cast a.isLt
  have hb5 : (b : ℤ) < 5 := by exact_mod_cast b.isLt
  have hor := hother i' j' k' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnbad
  rcases hor with hp' | hq' | hr'
  · have hc2 := G.collinear i' j (-i' - j) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hline2 : join (G.p i') (G.q j) = l := (join_unique hc2.1 hp' hql).symm
    have heq := distinct_triple_lines G hD (k := k) (k' := -i' - j)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hs (by omega) (hline.trans hline2.symm)
    exact hi'_ne heq.1.symm
  · have hc2 := G.collinear i j' (-i - j') (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hline2 : join (G.p i) (G.q j') = l := (join_unique hc2.1 hpl hq').symm
    have heq := distinct_triple_lines G hD (k := k) (k' := -i - j')
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hs (by omega) (hline.trans hline2.symm)
    exact hj'_ne heq.2.1.symm
  · have hc2 := G.collinear i (-i - k') k' (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hline2 : join (G.p i) (G.q (-i - k')) = l := by
      rw [← G.line_eq_join_pr (i := i) (j := -i - k') (k := k') (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact (join_unique hc2.2.1 hpl hr').symm
    have heq := distinct_triple_lines G hD (k := k) (k' := k')
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hs (by omega) (hline.trans hline2.symm)
    exact hk'_ne heq.2.2.symm

noncomputable def gridPointSet {L m : ℤ}
    (G : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m) : Finset RP2 :=
  ((Finset.Icc (-2 * L) (2 * L)).image G.p) ∪
  ((Finset.Icc (-m) (-1)).image G.q) ∪
  ((Finset.Icc 1 m).image G.r)

open scoped Classical in
theorem triangularGrid_cubic_components {L m : ℤ} (hL : 10 ≤ L) (hm : 10 * L ≤ m)
    (G : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m)
    (hD : DistinctGridPoints G) :
    ∃ F : CubicForm, F ≠ 0 ∧
      (∀ x ∈ gridPointSet G, vanishesCubic F x) ∧
      (IsIrredCubic F ∨
       (∃ l : RP2, ∃ Q : QuadForm, IsIrredQuad Q ∧ F = mulLinQuad (linOfLine l) Q ∧
         L.toNat ≤ ((gridPointSet G).filter (fun x => vanishesQuad Q x)).card ∧
         L.toNat ≤ ((gridPointSet G).filter (fun x => incident x l)).card) ∨
       (∃ l1 l2 l3 : RP2,
         (∀ x : RP2, vanishesCubic F x ↔ incident x l1 ∨ incident x l2 ∨ incident x l3) ∧
         L.toNat ≤ ((gridPointSet G).filter (fun x => incident x l1)).card ∧
         L.toNat ≤ ((gridPointSet G).filter (fun x => incident x l2)).card ∧
         L.toNat ≤ ((gridPointSet G).filter (fun x => incident x l3)).card)) := by
  classical
  obtain ⟨F, hFne, hpF, hqF, hrF⟩ := triangularGrid_on_cubic (by omega) (by omega) (by omega)
    (by omega) (by omega) G
  have hFgrid : ∀ x ∈ gridPointSet G, vanishesCubic F x := by
    intro x hx
    simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx
    rcases hx with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨k, hk, rfl⟩
    · exact hpF i hi.1 hi.2
    · exact hqF j hj.1 hj.2
    · exact hrF k hk.1 hk.2
  have hp_mem : ∀ i : ℤ, -2 * L ≤ i → i ≤ 2 * L → G.p i ∈ gridPointSet G := fun i h1 h2 => by
    simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    exact Or.inl (Or.inl ⟨i, ⟨h1, h2⟩, rfl⟩)
  have hq_mem : ∀ j : ℤ, -m ≤ j → j ≤ -1 → G.q j ∈ gridPointSet G := fun j h1 h2 => by
    simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    exact Or.inl (Or.inr ⟨j, ⟨h1, h2⟩, rfl⟩)
  have hr_mem : ∀ k : ℤ, 1 ≤ k → k ≤ m → G.r k ∈ gridPointSet G := fun k h1 h2 => by
    simp only [gridPointSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    exact Or.inr ⟨k, ⟨h1, h2⟩, rfl⟩
  refine ⟨F, hFne, hFgrid, ?_⟩
  rcases cubic_factor_cases F hFne with hIrr | ⟨l, Q, hQ, hFQ⟩ | ⟨l1, l2, l3, hF3⟩
  · exact Or.inl hIrr
  · -- Case 2: irreducible conic Q + line l
    right; left; refine ⟨l, Q, hQ, hFQ, ?_⟩
    -- At most one triple in Omega can have all 3 points on l
    have hvan_or : ∀ x ∈ gridPointSet G, incident x l ∨ vanishesQuad Q x := by
      intro x hx
      have hv := (vanishesCubic_iff F x).mp (hFgrid x hx)
      rw [hFQ, evalCubic_mulLinQuad, mul_eq_zero] at hv
      rcases hv with h1 | h2
      · exact Or.inl ((vanishesLin_linOfLine l x).mp ((vanishesLin_iff _ _).mpr h1))
      · exact Or.inr ((vanishesQuad_iff Q x).mpr h2)
    have htriple_has_l : ∀ i j k : ℤ, -L ≤ i → i ≤ L → -2 * L ≤ j → j < -L →
        L < k → k ≤ 2 * L → i + j + k = 0 →
        incident (G.p i) l ∨ incident (G.q j) l ∨ incident (G.r k) l := by
      intro i j k hi1 hi2 hj1 hj2 hk1 hk2 hs
      by_contra hnot; push Not at hnot
      have hpQ := (hvan_or _ (hp_mem i (by omega) (by omega))).resolve_left hnot.1
      have hqQ := (hvan_or _ (hq_mem j (by omega) (by omega))).resolve_left hnot.2.1
      have hrQ := (hvan_or _ (hr_mem k (by omega) (by omega))).resolve_left hnot.2.2
      have hc := G.collinear i j k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs
      let S3 : Finset RP2 := {G.p i, G.q j, G.r k}
      have hS3 : S3.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hc.1, hc.2.1]),
          Finset.card_insert_of_notMem (by simp [hc.2.2.1]), Finset.card_singleton]
      have hle2 := irredQuad_line_le_two hQ (join (G.p i) (G.q j)) S3
        (fun x hx => by
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact incident_join_left hc.1
          · exact incident_join_right hc.1
          · exact hc.2.2.2)
        (fun x hx => by
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
      omega
    have hno_all_l : ∀ i j k : ℤ, -L ≤ i → i ≤ L → -2 * L ≤ j → j < -L →
        L < k → k ≤ 2 * L → i + j + k = 0 →
        ¬ (incident (G.p i) l ∧ incident (G.q j) l ∧ incident (G.r k) l) := by
      intro i j k hi1 hi2 hj1 hj2 hk1 hk2 hs
      exact no_triple_on_line_in_omega hL hm G hD l ∅ (by simp)
        (fun i' j' k' a b c d e f s _ => htriple_has_l i' j' k' a b c d e f s)
        ⟨hi1, hi2⟩ ⟨hj1, hj2⟩ ⟨hk1, hk2⟩ hs
    by_cases hp0l : incident (G.p 0) l
    · -- p 0 ∈ l => for every k ∈ (L, 2L], q (-k) ∉ l and r k ∉ l, so both on Q; and p i ∈ l for 0 ≤ i < L
      have hqr_not_l : ∀ k : ℤ, L < k → k ≤ 2 * L →
          ¬ incident (G.q (-k)) l ∧ ¬ incident (G.r k) l := by
        intro k hk1 hk2
        have hc := G.collinear 0 (-k) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        constructor
        · intro hql
          have hl : join (G.p 0) (G.q (-k)) = l := (join_unique hc.1 hp0l hql).symm
          have hrl : incident (G.r k) l := by rw [← hl]; exact hc.2.2.2
          exact hno_all_l 0 (-k) k (by omega) (by omega) (by omega) (by omega) hk1 hk2 (by omega) ⟨hp0l, hql, hrl⟩
        · intro hrl
          have hl : join (G.p 0) (G.r k) = l := (join_unique hc.2.1 hp0l hrl).symm
          rw [G.line_eq_join_pr (j := -k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hl
          have hql : incident (G.q (-k)) l := by rw [← hl]; exact incident_join_right hc.1
          exact hno_all_l 0 (-k) k (by omega) (by omega) (by omega) (by omega) hk1 hk2 (by omega) ⟨hp0l, hql, hrl⟩
      constructor
      · -- L ≤ |grid ∩ Q| via r k for L < k ≤ 2L
        let Sr := (Finset.Ioc L (2 * L)).image G.r
        have hSr_sub : Sr ⊆ (gridPointSet G).filter (fun x => vanishesQuad Q x) := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Ioc] at hk
          rw [Finset.mem_filter]
          exact ⟨hr_mem k (by omega) (by omega),
            (hvan_or _ (hr_mem k (by omega) (by omega))).resolve_left (hqr_not_l k hk.1 hk.2).2⟩
        have hSr_card : Sr.card = L.toNat := by
          rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
            rw [Finset.mem_coe, Finset.mem_Ioc] at ha hb
            exact hD.r_inj a b (by omega) (by omega) (by omega) (by omega) hab)]
          rw [Int.card_Ioc]; omega
        calc L.toNat = Sr.card := hSr_card.symm
          _ ≤ _ := Finset.card_le_card hSr_sub
      · -- L ≤ |grid ∩ l| via p i for 0 ≤ i < L
        let Sp := (Finset.Ico 0 L).image G.p
        have hSp_sub : Sp ⊆ (gridPointSet G).filter (fun x => incident x l) := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Ico] at hi
          rw [Finset.mem_filter]
          refine ⟨hp_mem i (by omega) (by omega), ?_⟩
          have hor := htriple_has_l i (-2 * L) (2 * L - i) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          have hqnot : ¬ incident (G.q (-2 * L)) l := by
            have := (hqr_not_l (2 * L) (by omega) (by omega)).1; simpa using this
          have hrnot : ¬ incident (G.r (2 * L - i)) l := (hqr_not_l (2 * L - i) (by omega) (by omega)).2
          rcases hor with h | h | h
          · exact h
          · exact (hqnot h).elim
          · exact (hrnot h).elim
        have hSp_card : Sp.card = L.toNat := by
          rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
            rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
            exact hD.p_inj a b (by omega) (by omega) (by omega) (by omega) hab)]
          rw [Int.card_Ico]; omega
        calc L.toNat = Sp.card := hSp_card.symm
          _ ≤ _ := Finset.card_le_card hSp_sub
    · -- p 0 ∉ l => for each k ∈ (L, 2L], one of q (-k), r k is on l and the other is on Q!
      have hpair : ∀ k : ℤ, L < k → k ≤ 2 * L →
          (incident (G.q (-k)) l ∧ vanishesQuad Q (G.r k)) ∨
          (incident (G.r k) l ∧ vanishesQuad Q (G.q (-k))) := by
        intro k hk1 hk2
        have hor := htriple_has_l 0 (-k) k (by omega) (by omega) (by omega) (by omega) hk1 hk2 (by omega)
        have hc := G.collinear 0 (-k) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        rcases hor with h | hql | hrl
        · exact (hp0l h).elim
        · left; refine ⟨hql, (hvan_or _ (hr_mem k (by omega) (by omega))).resolve_left ?_⟩
          intro hrl
          have hl : join (G.q (-k)) (G.r k) = l := (join_unique hc.2.2.1 hql hrl).symm
          rw [G.line_eq_join_qr (i := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hl
          exact hp0l (hl ▸ incident_join_left hc.1)
        · right; refine ⟨hrl, (hvan_or _ (hq_mem (-k) (by omega) (by omega))).resolve_left ?_⟩
          intro hql
          have hl : join (G.q (-k)) (G.r k) = l := (join_unique hc.2.2.1 hql hrl).symm
          rw [G.line_eq_join_qr (i := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hl
          exact hp0l (hl ▸ incident_join_left hc.1)
      constructor
      · let fQ : ℤ → RP2 := fun k => if incident (G.q (-k)) l then G.r k else G.q (-k)
        let SQ := (Finset.Ioc L (2 * L)).image fQ
        have hSQ_sub : SQ ⊆ (gridPointSet G).filter (fun x => vanishesQuad Q x) := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Ioc] at hk
          rw [Finset.mem_filter]
          dsimp only [fQ]
          split_ifs with hql
          · rcases hpair k hk.1 hk.2 with ⟨_, hrQ⟩ | ⟨hrl, _⟩
            · exact ⟨hr_mem k (by omega) (by omega), hrQ⟩
            · have hc := G.collinear 0 (-k) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              have hl : join (G.q (-k)) (G.r k) = l := (join_unique hc.2.2.1 hql hrl).symm
              rw [G.line_eq_join_qr (i := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hl
              exact (hp0l (hl ▸ incident_join_left hc.1)).elim
          · rcases hpair k hk.1 hk.2 with ⟨hql', _⟩ | ⟨_, hqQ⟩
            · exact (hql hql').elim
            · exact ⟨hq_mem (-k) (by omega) (by omega), hqQ⟩
        have hSQ_card : SQ.card = L.toNat := by
          rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
            rw [Finset.mem_coe, Finset.mem_Ioc] at ha hb
            dsimp only [fQ] at hab
            split_ifs at hab
            · exact hD.r_inj a b (by omega) (by omega) (by omega) (by omega) hab
            · exact (hD.qr_ne (-b) a (by omega) (by omega) (by omega) (by omega) hab.symm).elim
            · exact (hD.qr_ne (-a) b (by omega) (by omega) (by omega) (by omega) hab).elim
            · have := hD.q_inj (-a) (-b) (by omega) (by omega) (by omega) (by omega) hab; omega)]
          rw [Int.card_Ioc]; omega
        calc L.toNat = SQ.card := hSQ_card.symm
          _ ≤ _ := Finset.card_le_card hSQ_sub
      · let fL : ℤ → RP2 := fun k => if incident (G.q (-k)) l then G.q (-k) else G.r k
        let SL := (Finset.Ioc L (2 * L)).image fL
        have hSL_sub : SL ⊆ (gridPointSet G).filter (fun x => incident x l) := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Ioc] at hk
          rw [Finset.mem_filter]
          dsimp only [fL]
          split_ifs with hql
          · exact ⟨hq_mem (-k) (by omega) (by omega), hql⟩
          · rcases hpair k hk.1 hk.2 with ⟨hql', _⟩ | ⟨hrl, _⟩
            · exact (hql hql').elim
            · exact ⟨hr_mem k (by omega) (by omega), hrl⟩
        have hSL_card : SL.card = L.toNat := by
          rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
            rw [Finset.mem_coe, Finset.mem_Ioc] at ha hb
            dsimp only [fL] at hab
            split_ifs at hab
            · have := hD.q_inj (-a) (-b) (by omega) (by omega) (by omega) (by omega) hab; omega
            · exact (hD.qr_ne (-a) b (by omega) (by omega) (by omega) (by omega) hab).elim
            · exact (hD.qr_ne (-b) a (by omega) (by omega) (by omega) (by omega) hab.symm).elim
            · exact hD.r_inj a b (by omega) (by omega) (by omega) (by omega) hab)]
          rw [Int.card_Ioc]; omega
        calc L.toNat = SL.card := hSL_card.symm
          _ ≤ _ := Finset.card_le_card hSL_sub
  · -- Case 3: union of three lines l1, l2, l3
    right; right; refine ⟨l1, l2, l3, hF3, ?_⟩
    -- Helper: at most 3 triples in Omega can be contained in one of l1, l2, l3
    let Om : Finset (ℤ × ℤ × ℤ) :=
      (Finset.Icc (-L) L ×ˢ Finset.Ico (-2 * L) (-L) ×ˢ Finset.Ioc L (2 * L)).filter
        (fun t => t.1 + t.2.1 + t.2.2 = 0)
    let bad3 : Finset (ℤ × ℤ × ℤ) :=
      Om.filter (fun t =>
        join (G.p t.1) (G.q t.2.1) = l1 ∨
        join (G.p t.1) (G.q t.2.1) = l2 ∨
        join (G.p t.1) (G.q t.2.1) = l3)
    have hbad3_card : bad3.card ≤ 3 := by
      have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => join (G.p t.1) (G.q t.2.1)) (bad3 : Set _) := by
        intro a ha b hb hab
        simp only [bad3, Om, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc] at ha hb
        have heq := distinct_triple_lines G hD
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ha.1.2 hb.1.2 hab
        exact Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)
      have hsub : bad3.image (fun t => join (G.p t.1) (G.q t.2.1)) ⊆ {l1, l2, l3} := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        have := (Finset.mem_filter.mp ht).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
      calc bad3.card = (bad3.image (fun t => join (G.p t.1) (G.q t.2.1))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({l1, l2, l3} : Finset RP2).card := Finset.card_le_card hsub
        _ ≤ 3 := by
          calc ({l1, l2, l3} : Finset RP2).card ≤ ({l2, l3} : Finset RP2).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({l3} : Finset RP2).card + 1 + 1 := by linarith [Finset.card_insert_le l2 ({l3} : Finset RP2)]
            _ = 3 := by simp
    -- For any triple in Om \ bad3, every line among l1, l2, l3 contains at least one of p i, q j, r k
    have hhit_all : ∀ a b c : RP2, (∀ x ∈ gridPointSet G, incident x a ∨ incident x b ∨ incident x c) →
        ∀ i j k : ℤ, -L ≤ i → i ≤ L → -2 * L ≤ j → j < -L → L < k → k ≤ 2 * L →
        i + j + k = 0 →
        join (G.p i) (G.q j) ≠ a → join (G.p i) (G.q j) ≠ b → join (G.p i) (G.q j) ≠ c →
        incident (G.p i) a ∨ incident (G.q j) a ∨ incident (G.r k) a := by
      intro a b c hcov i j k hi1 hi2 hj1 hj2 hk1 hk2 hs hna hnb hnc
      by_contra hnot; push Not at hnot
      have hpbc := (hcov _ (hp_mem i (by omega) (by omega))).resolve_left hnot.1
      have hqbc := (hcov _ (hq_mem j (by omega) (by omega))).resolve_left hnot.2.1
      have hrbc := (hcov _ (hr_mem k (by omega) (by omega))).resolve_left hnot.2.2
      have hc := G.collinear i j k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs
      -- Pigeonhole: 3 points on 2 lines {b, c} => 2 on same line => join = b or c
      rcases hpbc with hpb | hpc <;> rcases hqbc with hqb | hqc
      · exact hnb (join_unique hc.1 hpb hqb).symm
      · rcases hrbc with hrb | hrc
        · exact hnb (by rw [← G.line_eq_join_pr (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs]; exact (join_unique hc.2.1 hpb hrb).symm)
        · exact hnc (by rw [← G.line_eq_join_qr (i := i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs]; exact (join_unique hc.2.2.1 hqc hrc).symm)
      · rcases hrbc with hrb | hrc
        · exact hnb (by rw [← G.line_eq_join_qr (i := i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs]; exact (join_unique hc.2.2.1 hqb hrb).symm)
        · exact hnc (by rw [← G.line_eq_join_pr (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs]; exact (join_unique hc.2.1 hpc hrc).symm)
      · exact hnc (join_unique hc.1 hpc hqc).symm
    have hcov3 : ∀ x ∈ gridPointSet G, incident x l1 ∨ incident x l2 ∨ incident x l3 :=
      fun x hx => (hF3 x).mp (hFgrid x hx)
    -- No triple in Om lies on l1, l2, or l3
    have hno3 : ∀ l : RP2, (l = l1 ∨ l = l2 ∨ l = l3) →
        ∀ i j k : ℤ, -L ≤ i → i ≤ L → -2 * L ≤ j → j < -L → L < k → k ≤ 2 * L →
        i + j + k = 0 →
        ¬ (incident (G.p i) l ∧ incident (G.q j) l ∧ incident (G.r k) l) := by
      intro l hl i j k hi1 hi2 hj1 hj2 hk1 hk2 hs
      refine no_triple_on_line_in_omega hL hm G hD l bad3 hbad3_card ?_ ⟨hi1, hi2⟩ ⟨hj1, hj2⟩ ⟨hk1, hk2⟩ hs
      intro i' j' k' a1 a2 b1 b2 c1 c2 s' hnb
      have hOm : (i', j', k') ∈ Om := by
        simp only [Om, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc]
        exact ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩, s'⟩
      have hne123 : join (G.p i') (G.q j') ≠ l1 ∧ join (G.p i') (G.q j') ≠ l2 ∧ join (G.p i') (G.q j') ≠ l3 := by
        simp only [bad3, Finset.mem_filter] at hnb
        push Not at hnb
        exact hnb hOm
      rcases hl with hl | hl | hl
      · subst hl; exact hhit_all l l2 l3 hcov3 i' j' k' a1 a2 b1 b2 c1 c2 s' hne123.1 hne123.2.1 hne123.2.2
      · subst hl; exact hhit_all l l1 l3 (fun x hx => by rcases hcov3 x hx with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
          i' j' k' a1 a2 b1 b2 c1 c2 s' hne123.2.1 hne123.1 hne123.2.2
      · subst hl; exact hhit_all l l1 l2 (fun x hx => by rcases hcov3 x hx with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
          i' j' k' a1 a2 b1 b2 c1 c2 s' hne123.2.2 hne123.1 hne123.2.1
    -- Helper: given a permutation (a, b, c) of (l1, l2, l3) with p 0 ∈ a, q (-2L) ∈ b, r (2L) ∈ c,
    -- each of a, b, c has ≥ L points in gridPointSet G!
    have hperm : ∀ a b c : RP2,
        (∀ x ∈ gridPointSet G, incident x a ∨ incident x b ∨ incident x c) →
        (∀ l, (l = a ∨ l = b ∨ l = c) → ∀ i j k : ℤ, -L ≤ i → i ≤ L → -2 * L ≤ j → j < -L →
          L < k → k ≤ 2 * L → i + j + k = 0 →
          ¬ (incident (G.p i) l ∧ incident (G.q j) l ∧ incident (G.r k) l)) →
        incident (G.p 0) a → incident (G.q (-2 * L)) b → incident (G.r (2 * L)) c →
        L.toNat ≤ ((gridPointSet G).filter (fun x => incident x a)).card ∧
        L.toNat ≤ ((gridPointSet G).filter (fun x => incident x b)).card ∧
        L.toNat ≤ ((gridPointSet G).filter (fun x => incident x c)).card := by
      intro a b c hcov hno hp0a hq2b hr2c
      have h2not : ∀ l, (l = a ∨ l = b ∨ l = c) → ∀ i j k : ℤ, -L ≤ i → i ≤ L → -2 * L ≤ j → j < -L →
          L < k → k ≤ 2 * L → i + j + k = 0 →
          (incident (G.p i) l → ¬ incident (G.q j) l ∧ ¬ incident (G.r k) l) ∧
          (incident (G.q j) l → ¬ incident (G.r k) l) := by
        intro l hl i j k hi1 hi2 hj1 hj2 hk1 hk2 hs
        have hc := G.collinear i j k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs
        refine ⟨fun hpl => ⟨fun hql => ?_, fun hrl => ?_⟩, fun hql hrl => ?_⟩
        · have h1 := (join_unique hc.1 hpl hql).symm
          exact hno l hl i j k hi1 hi2 hj1 hj2 hk1 hk2 hs ⟨hpl, hql, h1 ▸ hc.2.2.2⟩
        · have h1 := (join_unique hc.2.1 hpl hrl).symm
          rw [G.line_eq_join_pr (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs] at h1
          exact hno l hl i j k hi1 hi2 hj1 hj2 hk1 hk2 hs ⟨hpl, h1 ▸ incident_join_right hc.1, hrl⟩
        · have h1 := (join_unique hc.2.2.1 hql hrl).symm
          rw [G.line_eq_join_qr (i := i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs] at h1
          exact hno l hl i j k hi1 hi2 hj1 hj2 hk1 hk2 hs ⟨h1 ▸ incident_join_left hc.1, hql, hrl⟩
      -- Induction on t < L: q (-2L + t) ∈ b and r (2L - t) ∈ c
      have hind : ∀ t : ℕ, (t : ℤ) < L →
          incident (G.q (-2 * L + (t : ℤ))) b ∧ incident (G.r (2 * L - (t : ℤ))) c := by
        intro t
        induction t with
        | zero => intro _; simp only [Nat.cast_zero, add_zero, sub_zero]; exact ⟨hq2b, hr2c⟩
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hq_not_a : ¬ incident (G.q (-2 * L + ((t + 1 : ℕ) : ℤ))) a :=
            ((h2not a (Or.inl rfl) 0 (-2 * L + ((t + 1 : ℕ) : ℤ)) (2 * L - ((t + 1 : ℕ) : ℤ))
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1 hp0a).1
          have hq_not_c : ¬ incident (G.q (-2 * L + ((t + 1 : ℕ) : ℤ))) c := by
            intro hqc
            exact (h2not c (Or.inr (Or.inr rfl)) (-1) (-2 * L + ((t + 1 : ℕ) : ℤ)) (2 * L - (t : ℤ))
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2 hqc hprev.2
          have hqb : incident (G.q (-2 * L + ((t + 1 : ℕ) : ℤ))) b := by
            rcases hcov _ (hq_mem (-2 * L + ((t + 1 : ℕ) : ℤ)) (by omega) (by omega)) with h | h | h
            · exact (hq_not_a h).elim
            · exact h
            · exact (hq_not_c h).elim
          have hr_not_a : ¬ incident (G.r (2 * L - ((t + 1 : ℕ) : ℤ))) a :=
            ((h2not a (Or.inl rfl) 0 (-2 * L + ((t + 1 : ℕ) : ℤ)) (2 * L - ((t + 1 : ℕ) : ℤ))
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1 hp0a).2
          have hr_not_b : ¬ incident (G.r (2 * L - ((t + 1 : ℕ) : ℤ))) b :=
            (h2not b (Or.inr (Or.inl rfl)) 0 (-2 * L + ((t + 1 : ℕ) : ℤ)) (2 * L - ((t + 1 : ℕ) : ℤ))
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2 hqb
          have hrc : incident (G.r (2 * L - ((t + 1 : ℕ) : ℤ))) c := by
            rcases hcov _ (hr_mem (2 * L - ((t + 1 : ℕ) : ℤ)) (by omega) (by omega)) with h | h | h
            · exact (hr_not_a h).elim
            · exact (hr_not_b h).elim
            · exact h
          exact ⟨hqb, hrc⟩
      -- Now count ≥ L points on each of a, b, c
      refine ⟨?_, ?_, ?_⟩
      · let Sa := (Finset.Ico 0 L).image G.p
        have hSa_sub : Sa ⊆ (gridPointSet G).filter (fun x => incident x a) := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Ico] at hi
          rw [Finset.mem_filter]
          refine ⟨hp_mem i (by omega) (by omega), ?_⟩
          have hr_i : incident (G.r (2 * L - i)) c := by
            have := (hind i.toNat (by omega)).2
            convert this using 2; omega
          have hnb : ¬ incident (G.p i) b := fun hpb =>
            ((h2not b (Or.inr (Or.inl rfl)) i (-2 * L) (2 * L - i)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1 hpb).1 hq2b
          have hnc : ¬ incident (G.p i) c := fun hpc =>
            ((h2not c (Or.inr (Or.inr rfl)) i (-2 * L) (2 * L - i)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1 hpc).2 hr_i
          rcases hcov _ (hp_mem i (by omega) (by omega)) with h | h | h
          · exact h
          · exact (hnb h).elim
          · exact (hnc h).elim
        have hSa_card : Sa.card = L.toNat := by
          rw [Finset.card_image_of_injOn (fun x hx y hy hxy => by
            rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
            exact hD.p_inj x y (by omega) (by omega) (by omega) (by omega) hxy)]
          rw [Int.card_Ico]; omega
        calc L.toNat = Sa.card := hSa_card.symm
          _ ≤ _ := Finset.card_le_card hSa_sub
      · let Sb := (Finset.Ico (-2 * L) (-L)).image G.q
        have hSb_sub : Sb ⊆ (gridPointSet G).filter (fun x => incident x b) := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_filter]
          refine ⟨hq_mem j (by omega) (by omega), ?_⟩
          have := (hind (j + 2 * L).toNat (by omega)).1
          convert this using 2; omega
        have hSb_card : Sb.card = L.toNat := by
          rw [Finset.card_image_of_injOn (fun x hx y hy hxy => by
            rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
            exact hD.q_inj x y (by omega) (by omega) (by omega) (by omega) hxy)]
          rw [Int.card_Ico]; omega
        calc L.toNat = Sb.card := hSb_card.symm
          _ ≤ _ := Finset.card_le_card hSb_sub
      · let Sc := (Finset.Ioc L (2 * L)).image G.r
        have hSc_sub : Sc ⊆ (gridPointSet G).filter (fun x => incident x c) := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Ioc] at hk
          rw [Finset.mem_filter]
          refine ⟨hr_mem k (by omega) (by omega), ?_⟩
          have := (hind (2 * L - k).toNat (by omega)).2
          convert this using 2; omega
        have hSc_card : Sc.card = L.toNat := by
          rw [Finset.card_image_of_injOn (fun x hx y hy hxy => by
            rw [Finset.mem_coe, Finset.mem_Ioc] at hx hy
            exact hD.r_inj x y (by omega) (by omega) (by omega) (by omega) hxy)]
          rw [Int.card_Ioc]; omega
        calc L.toNat = Sc.card := hSc_card.symm
          _ ≤ _ := Finset.card_le_card hSc_sub
    -- Finally, classify which lines (p 0, q (-2L), r (2L)) lie on (6 permutations)
    have h0 := hcov3 _ (hp_mem 0 (by omega) (by omega))
    have h1 := hcov3 _ (hq_mem (-2 * L) (by omega) (by omega))
    have h2 := hcov3 _ (hr_mem (2 * L) (by omega) (by omega))
    have hc0 := G.collinear 0 (-2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hdiff : ∀ l, (l = l1 ∨ l = l2 ∨ l = l3) →
        (incident (G.p 0) l → ¬ incident (G.q (-2 * L)) l ∧ ¬ incident (G.r (2 * L)) l) ∧
        (incident (G.q (-2 * L)) l → ¬ incident (G.r (2 * L)) l) := by
      intro l hl
      refine ⟨fun hp => ⟨fun hq => ?_, fun hr => ?_⟩, fun hq hr => ?_⟩
      · have h := (join_unique hc0.1 hp hq).symm
        exact hno3 l hl 0 (-2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨hp, hq, h ▸ hc0.2.2.2⟩
      · have h := (join_unique hc0.2.1 hp hr).symm
        rw [G.line_eq_join_pr (j := -2 * L) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
        exact hno3 l hl 0 (-2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨hp, h ▸ incident_join_right hc0.1, hr⟩
      · have h := (join_unique hc0.2.2.1 hq hr).symm
        rw [G.line_eq_join_qr (i := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
        exact hno3 l hl 0 (-2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨h ▸ incident_join_left hc0.1, hq, hr⟩
    rcases h0 with hp1 | hp2 | hp3
    · rcases h1 with hq1 | hq2 | hq3
      · exact ((hdiff l1 (Or.inl rfl)).1 hp1).1 hq1 |>.elim
      · rcases h2 with hr1 | hr2 | hr3
        · exact ((hdiff l1 (Or.inl rfl)).1 hp1).2 hr1 |>.elim
        · exact ((hdiff l2 (Or.inr (Or.inl rfl))).2 hq2 hr2).elim
        · have ⟨c1, c2, c3⟩ := hperm l1 l2 l3 hcov3 hno3 hp1 hq2 hr3; exact ⟨c1, c2, c3⟩
      · rcases h2 with hr1 | hr2 | hr3
        · exact ((hdiff l1 (Or.inl rfl)).1 hp1).2 hr1 |>.elim
        · have ⟨c1, c3, c2⟩ := hperm l1 l3 l2
            (fun x hx => by rcases hcov3 x hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
            (fun l hl => hno3 l (by rcases hl with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)))
            hp1 hq3 hr2
          exact ⟨c1, c2, c3⟩
        · exact ((hdiff l3 (Or.inr (Or.inr rfl))).2 hq3 hr3).elim
    · rcases h1 with hq1 | hq2 | hq3
      · rcases h2 with hr1 | hr2 | hr3
        · exact ((hdiff l1 (Or.inl rfl)).2 hq1 hr1).elim
        · exact ((hdiff l2 (Or.inr (Or.inl rfl))).1 hp2).2 hr2 |>.elim
        · have ⟨c2, c1, c3⟩ := hperm l2 l1 l3
            (fun x hx => by rcases hcov3 x hx with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
            (fun l hl => hno3 l (by rcases hl with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)))
            hp2 hq1 hr3
          exact ⟨c1, c2, c3⟩
      · exact ((hdiff l2 (Or.inr (Or.inl rfl))).1 hp2).1 hq2 |>.elim
      · rcases h2 with hr1 | hr2 | hr3
        · have ⟨c2, c3, c1⟩ := hperm l2 l3 l1
            (fun x hx => by rcases hcov3 x hx with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
            (fun l hl => hno3 l (by rcases hl with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl))
            hp2 hq3 hr1
          exact ⟨c1, c2, c3⟩
        · exact ((hdiff l2 (Or.inr (Or.inl rfl))).1 hp2).2 hr2 |>.elim
        · exact ((hdiff l3 (Or.inr (Or.inr rfl))).2 hq3 hr3).elim
    · rcases h1 with hq1 | hq2 | hq3
      · rcases h2 with hr1 | hr2 | hr3
        · exact ((hdiff l1 (Or.inl rfl)).2 hq1 hr1).elim
        · have ⟨c3, c1, c2⟩ := hperm l3 l1 l2
            (fun x hx => by rcases hcov3 x hx with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
            (fun l hl => hno3 l (by rcases hl with rfl | rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl)))
            hp3 hq1 hr2
          exact ⟨c1, c2, c3⟩
        · exact ((hdiff l3 (Or.inr (Or.inr rfl))).1 hp3).2 hr3 |>.elim
      · rcases h2 with hr1 | hr2 | hr3
        · have ⟨c3, c2, c1⟩ := hperm l3 l2 l1
            (fun x hx => by rcases hcov3 x hx with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h)
            (fun l hl => hno3 l (by rcases hl with rfl | rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl))
            hp3 hq2 hr1
          exact ⟨c1, c2, c3⟩
        · exact ((hdiff l2 (Or.inr (Or.inl rfl))).2 hq2 hr2).elim
        · exact ((hdiff l3 (Or.inr (Or.inr rfl))).1 hp3).2 hr3 |>.elim
      · exact ((hdiff l3 (Or.inr (Or.inr rfl))).1 hp3).1 hq3 |>.elim

end Conjectures.Goldbach.GreenTao2013
