import Mathlib

private lemma goodman_mul_le (a b m : ℕ) (ha : a ≤ m) (h : a + b ≤ 2 * m + 1) :
    a * b ≤ (m + 1) * m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hb : b ≤ a + 2 * k + 1 := by omega
  nlinarith [Nat.mul_le_mul_left a hb]

private lemma goodman_mul_le' (a b n : ℕ) (h : a + b + 1 ≤ 2 * n) :
    a * b ≤ n * (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge m a with ha | ha
  swap
  · exact goodman_mul_le a b m ha (by omega)
  · rw [mul_comm a b]
    exact goodman_mul_le b a m (by omega) (by omega)

private lemma goodman_choose3 (m : ℕ) : 6 * (m + 2).choose 3 = (m + 2) * (m + 1) * m := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
  simp [Nat.descFactorial, Nat.factorial] at h
  rw [← h]; ring

private lemma goodman_choose_id (n : ℕ) :
    (2 * n).choose 3 = n * n * (n - 1) + 2 * n.choose 3 := by
  rcases n with _ | _ | m
  · simp
  · simp [Nat.choose]
  · have h1 := goodman_choose3 m
    have h2 := goodman_choose3 (2 * m + 2)
    have e : 2 * (m + 1 + 1) = 2 * m + 2 + 2 := by ring
    rw [e]
    have e2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [e2]
    have : 6 * (2 * m + 2 + 2).choose 3 =
        6 * ((m + 1 + 1) * (m + 1 + 1) * (m + 1) + 2 * (m + 1 + 1).choose 3) := by
      have h1' : 6 * (m + 1 + 1).choose 3 = (m + 2) * (m + 1) * m := h1
      rw [h2]; linarith
    omega

theorem Conjectures.TuranHypergraphs.GoodmanMonochromaticTriangles : (by
  classical
  exact ∀ (n : ℕ) (G : Fin (2 * n) → Fin (2 * n) → Prop),
    (∀ x, ¬ G x x) →
    (∀ x y, G x y → G y x) →
    let Mono : Finset (Finset (Fin (2 * n))) :=
      ((Finset.univ : Finset (Fin (2 * n))).powersetCard 3).filter (fun e =>
        (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))
    2 * n.choose 3 ≤ Mono.card) := by
  classical
  intro n G hirr hsymm Mono
  set P : Finset (Fin (2 * n)) → Prop := fun e =>
    (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v) with hP
  set NM : Finset (Finset (Fin (2 * n))) :=
    ((Finset.univ : Finset (Fin (2 * n))).powersetCard 3).filter (fun e => ¬ P e) with hNM
  have hsplit : Mono.card + NM.card = (2 * n).choose 3 := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n))).powersetCard 3) P
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
    exact this
  set A : Fin (2 * n) → Finset (Fin (2 * n)) := fun v => Finset.univ.filter (fun a => G v a)
    with hA
  set B : Fin (2 * n) → Finset (Fin (2 * n)) :=
    fun v => Finset.univ.filter (fun b => b ≠ v ∧ ¬ G v b) with hB
  set T : Finset (Σ _ : Fin (2 * n), Fin (2 * n) × Fin (2 * n)) :=
    (Finset.univ : Finset (Fin (2 * n))).sigma (fun v => A v ×ˢ B v) with hT
  set f : (Σ _ : Fin (2 * n), Fin (2 * n) × Fin (2 * n)) → Finset (Fin (2 * n)) :=
    fun p => {p.1, p.2.1, p.2.2} with hf
  have hTcard : T.card ≤ 2 * n * (n * (n - 1)) := by
    rw [hT, Finset.card_sigma]
    calc ∑ v : Fin (2 * n), (A v ×ˢ B v).card ≤ ∑ _v : Fin (2 * n), n * (n - 1) := by
          apply Finset.sum_le_sum
          intro v _
          rw [Finset.card_product]
          apply goodman_mul_le'
          have hdisj : Disjoint (A v) (B v) := by
            rw [Finset.disjoint_left]
            intro a ha hb
            simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact hb.2 ha
          have hsub : A v ∪ B v ⊆ Finset.univ.erase v := by
            intro a ha
            simp only [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and] at ha
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            rcases ha with ha | ha
            · rintro rfl; exact hirr _ ha
            · exact ha.1
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin] at h1
          have : 0 < 2 * n := Fin.pos v
          omega
      _ = 2 * n * (n * (n - 1)) := by simp
  have hfib : ∀ e ∈ NM, 2 ≤ (T.filter (fun p => f p = e)).card := by
    intro e he
    rw [hNM, Finset.mem_filter, Finset.mem_powersetCard] at he
    obtain ⟨⟨-, hc⟩, hnP⟩ := he
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
    have key : ∀ a b c : Fin (2 * n), ({a, b, c} : Finset (Fin (2 * n))) = {x, y, z} →
        a ≠ c → G a b → ¬ G a c →
        (⟨a, (b, c)⟩ : Σ _ : Fin (2 * n), Fin (2 * n) × Fin (2 * n)) ∈
          T.filter (fun p => f p = {x, y, z}) := by
      intro a b c habc hac h1 h2
      simp only [hT, hf, hA, hB, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
        Finset.mem_product, true_and]
      exact ⟨⟨h1, hac.symm, h2⟩, habc⟩
    have hyx := hxy.symm
    have hzx := hxz.symm
    have hzy := hyz.symm
    have e1 : ({x, z, y} : Finset (Fin (2 * n))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have e2 : ({y, x, z} : Finset (Fin (2 * n))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have e3 : ({y, z, x} : Finset (Fin (2 * n))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have e4 : ({z, x, y} : Finset (Fin (2 * n))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have e5 : ({z, y, x} : Finset (Fin (2 * n))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have two : ∀ p q : (Σ _ : Fin (2 * n), Fin (2 * n) × Fin (2 * n)),
        p ∈ T.filter (fun p => f p = {x, y, z}) → q ∈ T.filter (fun p => f p = {x, y, z}) →
        p.1 ≠ q.1 → 2 ≤ (T.filter (fun p => f p = {x, y, z})).card := by
      intro p q hp hq hpq
      exact Finset.one_lt_card.mpr ⟨p, hp, q, hq, fun h => hpq (by rw [h])⟩
    have sxy : G x y ↔ G y x := ⟨hsymm _ _, hsymm _ _⟩
    have sxz : G x z ↔ G z x := ⟨hsymm _ _, hsymm _ _⟩
    have syz : G y z ↔ G z y := ⟨hsymm _ _, hsymm _ _⟩
    by_cases gxy : G x y <;> by_cases gxz : G x z <;> by_cases gyz : G y z
    · exfalso; apply hnP; left
      have := sxy.mp gxy; have := sxz.mp gxz; have := syz.mp gyz
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | assumption
    · -- xy, xz, ¬yz
      exact two _ _ (key y x z e2 hyz (sxy.mp gxy) gyz)
        (key z x y e4 hzy (sxz.mp gxz) (fun h => gyz (syz.mpr h))) hyz
    · -- xy, ¬xz, yz
      exact two _ _ (key x y z rfl hxz gxy gxz)
        (key z y x e5 hzx (syz.mp gyz) (fun h => gxz (sxz.mpr h))) hxz
    · -- xy, ¬xz, ¬yz
      exact two _ _ (key x y z rfl hxz gxy gxz)
        (key y x z e2 hyz (sxy.mp gxy) gyz) hxy
    · -- ¬xy, xz, yz
      exact two _ _ (key x z y e1 hxy gxz gxy)
        (key y z x e3 hyx gyz (fun h => gxy (sxy.mpr h))) hxy
    · -- ¬xy, xz, ¬yz
      exact two _ _ (key x z y e1 hxy gxz gxy)
        (key z x y e4 hzy (sxz.mp gxz) (fun h => gyz (syz.mpr h))) hxz
    · -- ¬xy, ¬xz, yz
      exact two _ _ (key y z x e3 hyx gyz (fun h => gxy (sxy.mpr h)))
        (key z y x e5 hzx (syz.mp gyz) (fun h => gxz (sxz.mpr h))) hyz
    · exfalso; apply hnP; right
      have := fun h => gxy (sxy.mpr h); have := fun h => gxz (sxz.mpr h)
      have := fun h => gyz (syz.mpr h)
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | assumption
  have hNMle : 2 * NM.card ≤ T.card := by
    calc 2 * NM.card = ∑ _e ∈ NM, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ NM, (T.filter (fun p => f p = e)).card := Finset.sum_le_sum hfib
      _ = (T.filter (fun p => f p ∈ NM)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ T.card := Finset.card_filter_le _ _
  have hid := goodman_choose_id n
  have h3 : NM.card ≤ n * n * (n - 1) := by
    have : 2 * NM.card ≤ 2 * (n * n * (n - 1)) := by
      calc 2 * NM.card ≤ 2 * n * (n * (n - 1)) := hNMle.trans hTcard
        _ = 2 * (n * n * (n - 1)) := by ring
    omega
  omega
