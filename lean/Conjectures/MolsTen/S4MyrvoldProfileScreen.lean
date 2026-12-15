import Mathlib

private lemma fibre_far_trace
    (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (proj : Fin 10 × Fin 10 → Fin 10)
    (hbij : ∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (proj p, L a p)))
    (hblk : ∀ p : Fin 10 × Fin 10,
      (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
    (x : Fin 10) :
    let Blk : Finset (Fin 10 × Fin 10) :=
      Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
    let Far : Finset (Fin 10 × Fin 10) :=
      Finset.univ.filter (fun p => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
    let t := (Blk.filter (fun p => proj p = x)).card
    1 ≤ t ∧ t ≤ 4 ∧ (Far.filter (fun p => proj p = x)).card = 2 * (t - 1) := by
  classical
  dsimp only
  let Fib : Finset (Fin 10 × Fin 10) := Finset.univ.filter (fun p => proj p = x)
  let A : Fin 3 → Finset (Fin 10 × Fin 10) := fun a => Fib.filter (fun p => (L a p).val < 4)
  let B : Finset (Fin 10 × Fin 10) :=
    (Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
      (fun p => proj p = x)
  let F : Finset (Fin 10 × Fin 10) :=
    (Finset.univ.filter (fun p => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)).filter
      (fun p => proj p = x)
  have hFib_card : Fib.card = 10 := by
    let e := Equiv.ofBijective _ (hbij 0)
    have hcard : Fib.card = (Finset.univ : Finset (Fin 10)).card := by
      refine Finset.card_bij (fun p _ => L 0 p) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hL
        have hx1 : proj p₁ = x := (Finset.mem_filter.mp hp₁).2
        have hx2 : proj p₂ = x := (Finset.mem_filter.mp hp₂).2
        exact (hbij 0).1 (Prod.ext (hx1.trans hx2.symm) hL)
      · intro y _
        refine ⟨e.symm (x, y), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst (Equiv.apply_symm_apply e (x, y))⟩
        · exact congrArg Prod.snd (Equiv.apply_symm_apply e (x, y))
    simpa using hcard
  have hA_card : ∀ a : Fin 3, (A a).card = 4 := by
    intro a
    let e := Equiv.ofBijective _ (hbij a)
    have hcard : (A a).card = ((Finset.univ : Finset (Fin 10)).filter (fun y : Fin 10 => y.val < 4)).card := by
      refine Finset.card_bij (fun p _ => L a p) ?_ ?_ ?_
      · intro p hp
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2
      · intro p₁ hp₁ p₂ hp₂ hL
        have hx1 : proj p₁ = x := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hx2 : proj p₂ = x := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        exact (hbij a).1 (Prod.ext (hx1.trans hx2.symm) hL)
      · intro y hy
        have hy4 : y.val < 4 := (Finset.mem_filter.mp hy).2
        have heq := Equiv.apply_symm_apply e (x, y)
        have h1 : proj (e.symm (x, y)) = x := congrArg Prod.fst heq
        have h2 : L a (e.symm (x, y)) = y := congrArg Prod.snd heq
        refine ⟨e.symm (x, y), ?_, h2⟩
        simp only [A, Fib, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1, by rw [h2]; exact hy4⟩
    rw [hcard]
    decide
  have hB_sub : ∀ a : Fin 3, B ⊆ A a := by
    intro a p hp
    simp only [B, A, Fib, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨h0, h1, h2⟩, hpx⟩
    fin_cases a
    · exact ⟨hpx, h0⟩
    · exact ⟨hpx, h1⟩
    · exact ⟨hpx, h2⟩
  have hB_le : B.card ≤ 4 := by
    rw [← hA_card 0]
    exact Finset.card_le_card (hB_sub 0)
  have hdisj_arm : ∀ a e : Fin 3, a ≠ e → Disjoint (A a \ B) (A e \ B) := by
    intro a e hae
    rw [Finset.disjoint_left]
    intro p hpa hpe
    simp only [Finset.mem_sdiff, A, B, Fib, Finset.mem_filter, Finset.mem_univ, true_and] at hpa hpe
    rcases hpa with ⟨⟨hpx, ha4⟩, hnB⟩
    rcases hpe with ⟨⟨_, he4⟩, _⟩
    apply hnB
    have h012 := hblk p
    fin_cases a <;> fin_cases e <;> simp at hae <;> dsimp only at ha4 he4
    · exact ⟨⟨ha4, he4, h012.1 ⟨ha4, he4⟩⟩, hpx⟩
    · exact ⟨⟨ha4, h012.2.1 ⟨ha4, he4⟩, he4⟩, hpx⟩
    · exact ⟨⟨he4, ha4, h012.1 ⟨he4, ha4⟩⟩, hpx⟩
    · exact ⟨⟨h012.2.2 ⟨ha4, he4⟩, ha4, he4⟩, hpx⟩
    · exact ⟨⟨he4, h012.2.1 ⟨he4, ha4⟩, ha4⟩, hpx⟩
    · exact ⟨⟨h012.2.2 ⟨he4, ha4⟩, he4, ha4⟩, hpx⟩
  have hparts : Fib = B ∪ (A 0 \ B) ∪ (A 1 \ B) ∪ (A 2 \ B) ∪ F := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff, Fib, B, A, F, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hpx
      by_cases h0 : (L 0 p).val < 4 <;> by_cases h1 : (L 1 p).val < 4 <;>
        by_cases h2 : (L 2 p).val < 4
      · left; left; left; left; exact ⟨⟨h0, h1, h2⟩, hpx⟩
      · exfalso; exact h2 ((hblk p).1 ⟨h0, h1⟩)
      · exfalso; exact h1 ((hblk p).2.1 ⟨h0, h2⟩)
      · left; left; left; right; exact ⟨⟨hpx, h0⟩, fun h => h1 h.1.2.1⟩
      · exfalso; exact h0 ((hblk p).2.2 ⟨h1, h2⟩)
      · left; left; right; exact ⟨⟨hpx, h1⟩, fun h => h0 h.1.1⟩
      · left; right; exact ⟨⟨hpx, h2⟩, fun h => h0 h.1.1⟩
      · right; exact ⟨⟨by omega, by omega, by omega⟩, hpx⟩
    · rintro (((((⟨_, h⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, h⟩)) <;> exact h
  have hdisj_B_F : Disjoint B F := by
    rw [Finset.disjoint_left]
    intro p hpB hpF
    simp only [B, F, Finset.mem_filter, Finset.mem_univ, true_and] at hpB hpF
    omega
  have hdisj_arm_B : ∀ a : Fin 3, Disjoint (A a \ B) B := fun _ => disjoint_sdiff_self_left
  have hdisj_arm_F : ∀ a : Fin 3, Disjoint (A a \ B) F := by
    intro a
    rw [Finset.disjoint_left]
    intro p hpa hpF
    simp only [Finset.mem_sdiff, A, F, Finset.mem_filter, Finset.mem_univ, true_and] at hpa hpF
    match a with
    | 0 => omega
    | 1 => omega
    | 2 => omega
  have hd0 : Disjoint B (A 0 \ B) := (hdisj_arm_B 0).symm
  have hd1 : Disjoint (B ∪ (A 0 \ B)) (A 1 \ B) :=
    Finset.disjoint_union_left.mpr ⟨(hdisj_arm_B 1).symm, hdisj_arm 0 1 (by decide)⟩
  have hd2 : Disjoint (B ∪ (A 0 \ B) ∪ (A 1 \ B)) (A 2 \ B) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨(hdisj_arm_B 2).symm, hdisj_arm 0 2 (by decide)⟩,
        hdisj_arm 1 2 (by decide)⟩
  have hdF : Disjoint (B ∪ (A 0 \ B) ∪ (A 1 \ B) ∪ (A 2 \ B)) F :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_B_F, hdisj_arm_F 0⟩, hdisj_arm_F 1⟩,
        hdisj_arm_F 2⟩
  have hcard_eq : Fib.card = B.card + (A 0 \ B).card + (A 1 \ B).card + (A 2 \ B).card + F.card := by
    rw [hparts, Finset.card_union_of_disjoint hdF, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd0]
  have harm_card : ∀ a : Fin 3, (A a \ B).card = 4 - B.card := by
    intro a
    have hs := Finset.card_sdiff_add_card_eq_card (hB_sub a)
    rw [hA_card a] at hs
    omega
  rw [hFib_card, harm_card 0, harm_card 1, harm_card 2] at hcard_eq
  dsimp only [B, F] at hB_le hcard_eq
  omega

private lemma seven_profiles_decide :
    ∀ a ∈ Finset.range 11, ∀ b ∈ Finset.range 7, ∀ c ∈ Finset.range 4, ∀ d ∈ Finset.range 3,
    a + b + c + d = 10 → b + 2 * c + 3 * d = 6 →
    (a, b, c, d) ∈ ({(4,6,0,0),(5,4,1,0),(6,2,2,0),(7,0,3,0),(6,3,0,1),(7,1,1,1),(8,0,0,2)} :
      Finset (ℕ × ℕ × ℕ × ℕ)) := by
  decide

private lemma seven_profiles (a b c d : ℕ) (h10 : a + b + c + d = 10)
    (h6 : b + 2 * c + 3 * d = 6) :
    (a, b, c, d) ∈ ({(4,6,0,0),(5,4,1,0),(6,2,2,0),(7,0,3,0),(6,3,0,1),(7,1,1,1),(8,0,0,2)} :
      Finset (ℕ × ℕ × ℕ × ℕ)) :=
  seven_profiles_decide a (Finset.mem_range.mpr (by omega)) b (Finset.mem_range.mpr (by omega))
    c (Finset.mem_range.mpr (by omega)) d (Finset.mem_range.mpr (by omega)) h10 h6

private lemma myrvold_screen_arith :
    ∀ p1 ∈ ({(4,6,0,0),(5,4,1,0),(6,2,2,0),(7,0,3,0),(6,3,0,1),(7,1,1,1),(8,0,0,2)} :
      Finset (ℕ × ℕ × ℕ × ℕ)),
    ∀ p2 ∈ ({(4,6,0,0),(5,4,1,0),(6,2,2,0),(7,0,3,0),(6,3,0,1),(7,1,1,1),(8,0,0,2)} :
      Finset (ℕ × ℕ × ℕ × ℕ)),
    (0 < p1.2.1 → 2 ≤ p2.2.1 + p2.2.2.1 + p2.2.2.2) →
    (0 < p1.2.2.1 → 4 ≤ p2.2.1 + p2.2.2.1 + p2.2.2.2) →
    (0 < p1.2.2.2 → 6 ≤ p2.2.1 + p2.2.2.1 + p2.2.2.2) →
    (0 < p2.2.1 → 2 ≤ p1.2.1 + p1.2.2.1 + p1.2.2.2) →
    (0 < p2.2.2.1 → 4 ≤ p1.2.1 + p1.2.2.1 + p1.2.2.2) →
    (0 < p2.2.2.2 → 6 ≤ p1.2.1 + p1.2.2.1 + p1.2.2.2) →
    p1.1 * (3 * 1 - 2 - (p2.2.1 + p2.2.2.1 + p2.2.2.2)) +
      p1.2.1 * (3 * 2 - 2 - (p2.2.1 + p2.2.2.1 + p2.2.2.2)) +
      p1.2.2.1 * (3 * 3 - 2 - (p2.2.1 + p2.2.2.1 + p2.2.2.2)) +
      p1.2.2.2 * (3 * 4 - 2 - (p2.2.1 + p2.2.2.1 + p2.2.2.2)) ≤ p2.1 →
    p2.1 * (3 * 1 - 2 - (p1.2.1 + p1.2.2.1 + p1.2.2.2)) +
      p2.2.1 * (3 * 2 - 2 - (p1.2.1 + p1.2.2.1 + p1.2.2.2)) +
      p2.2.2.1 * (3 * 3 - 2 - (p1.2.1 + p1.2.2.1 + p1.2.2.2)) +
      p2.2.2.2 * (3 * 4 - 2 - (p1.2.1 + p1.2.2.1 + p1.2.2.2)) ≤ p1.1 →
    (p1, p2) ∈ ({((7,0,3,0),(4,6,0,0)), ((4,6,0,0),(7,0,3,0)),
      ((6,2,2,0),(6,2,2,0)),
      ((6,2,2,0),(5,4,1,0)), ((5,4,1,0),(6,2,2,0)),
      ((6,2,2,0),(4,6,0,0)), ((4,6,0,0),(6,2,2,0)),
      ((6,3,0,1),(4,6,0,0)), ((4,6,0,0),(6,3,0,1)),
      ((5,4,1,0),(5,4,1,0)),
      ((5,4,1,0),(4,6,0,0)), ((4,6,0,0),(5,4,1,0)),
      ((4,6,0,0),(4,6,0,0))} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))) := by
  decide

private lemma profile_quad_equations
    (Blk : Finset (Fin 10 × Fin 10))
    (hBlk16 : Blk.card = 16)
    (proj : Fin 10 × Fin 10 → Fin 10)
    (ht : ∀ x : Fin 10, 1 ≤ (Blk.filter (fun p => proj p = x)).card ∧
      (Blk.filter (fun p => proj p = x)).card ≤ 4) :
    let t : Fin 10 → ℕ := fun x => (Blk.filter (fun p => proj p = x)).card
    let n1 := (Finset.univ.filter (fun x : Fin 10 => t x = 1)).card
    let n2 := (Finset.univ.filter (fun x : Fin 10 => t x = 2)).card
    let n3 := (Finset.univ.filter (fun x : Fin 10 => t x = 3)).card
    let n4 := (Finset.univ.filter (fun x : Fin 10 => t x = 4)).card
    (n1, n2, n3, n4) ∈ ({(4,6,0,0),(5,4,1,0),(6,2,2,0),(7,0,3,0),(6,3,0,1),(7,1,1,1),(8,0,0,2)} :
      Finset (ℕ × ℕ × ℕ × ℕ)) ∧
    ∀ f : ℕ → ℕ, (∑ x : Fin 10, f (t x)) = n1 * f 1 + n2 * f 2 + n3 * f 3 + n4 * f 4 := by
  classical
  dsimp only
  let t : Fin 10 → ℕ := fun x => (Blk.filter (fun p => proj p = x)).card
  let C1 := Finset.univ.filter (fun x : Fin 10 => t x = 1)
  let C2 := Finset.univ.filter (fun x : Fin 10 => t x = 2)
  let C3 := Finset.univ.filter (fun x : Fin 10 => t x = 3)
  let C4 := Finset.univ.filter (fun x : Fin 10 => t x = 4)
  have hsum_f : ∀ f : ℕ → ℕ, (∑ x : Fin 10, f (t x)) =
      C1.card * f 1 + C2.card * f 2 + C3.card * f 3 + C4.card * f 4 := by
    intro f
    have hmap : ∀ x : Fin 10, f (t x) =
        (if t x = 1 then f 1 else 0) + (if t x = 2 then f 2 else 0) +
        (if t x = 3 then f 3 else 0) + (if t x = 4 then f 4 else 0) := by
      intro x
      have hx := ht x
      have htx1 : 1 ≤ t x := hx.1
      have htx4 : t x ≤ 4 := hx.2
      interval_cases h : t x <;> simp
    have hsplit : ∑ x : Fin 10, f (t x) =
        (∑ x : Fin 10, if t x = 1 then f 1 else 0) +
        (∑ x : Fin 10, if t x = 2 then f 2 else 0) +
        (∑ x : Fin 10, if t x = 3 then f 3 else 0) +
        (∑ x : Fin 10, if t x = 4 then f 4 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => hmap x
    have hc : ∀ k : ℕ, (∑ x : Fin 10, if t x = k then f k else 0) =
        (Finset.univ.filter (fun x : Fin 10 => t x = k)).card * f k := by
      intro k
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, smul_eq_mul]
    rw [hsplit, hc 1, hc 2, hc 3, hc 4]
  have h10 : C1.card + C2.card + C3.card + C4.card = 10 := by
    have h := hsum_f (fun _ => 1)
    simp at h
    exact h.symm
  have hsum_t : (∑ x : Fin 10, t x) = 16 := by
    rw [← hBlk16]
    have hpart : Blk = (Finset.univ : Finset (Fin 10)).biUnion
        (fun x => Blk.filter (fun p => proj p = x)) := by
      ext p; simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 10))
        (fun x => Blk.filter (fun p => proj p = x)) := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpx hpy
      exact hxy ((Finset.mem_filter.mp hpx).2.symm.trans (Finset.mem_filter.mp hpy).2)
    conv_rhs => rw [hpart]
    exact (Finset.card_biUnion hdisj).symm
  have h6 : C2.card + 2 * C3.card + 3 * C4.card = 6 := by
    have h := hsum_f (fun k => k)
    rw [hsum_t] at h
    omega
  have hmem : (C1.card, C2.card, C3.card, C4.card) ∈
      ({(4,6,0,0),(5,4,1,0),(6,2,2,0),(7,0,3,0),(6,3,0,1),(7,1,1,1),(8,0,0,2)} :
        Finset (ℕ × ℕ × ℕ × ℕ)) :=
    seven_profiles C1.card C2.card C3.card C4.card h10 h6
  exact ⟨hmem, hsum_f⟩

private lemma side_capacity_and_deficit
    (Blk Far : Finset (Fin 10 × Fin 10))
    (hdisjBF : Disjoint Blk Far)
    (projA projB : Fin 10 × Fin 10 → Fin 10)
    (hpair : ∀ p : Fin 10 × Fin 10, ∀ q : Fin 10 × Fin 10,
      projA p = projA q → projB p = projB q → p = q)
    (htA : ∀ x : Fin 10, 1 ≤ (Blk.filter (fun p => projA p = x)).card ∧
      (Blk.filter (fun p => projA p = x)).card ≤ 4 ∧
      (Far.filter (fun p => projA p = x)).card =
        2 * ((Blk.filter (fun p => projA p = x)).card - 1))
    (htB : ∀ y : Fin 10, 1 ≤ (Blk.filter (fun p => projB p = y)).card ∧
      (Blk.filter (fun p => projB p = y)).card ≤ 4 ∧
      (Far.filter (fun p => projB p = y)).card =
        2 * ((Blk.filter (fun p => projB p = y)).card - 1)) :
    let tA : Fin 10 → ℕ := fun x => (Blk.filter (fun p => projA p = x)).card
    let tB : Fin 10 → ℕ := fun y => (Blk.filter (fun p => projB p = y)).card
    let qB := (Finset.univ.filter (fun y : Fin 10 => 2 ≤ tB y)).card
    let aB := (Finset.univ.filter (fun y : Fin 10 => tB y = 1)).card
    (∀ x : Fin 10, 2 * (tA x - 1) ≤ qB) ∧
    (∑ x : Fin 10, (3 * tA x - 2 - qB)) ≤ aB := by
  classical
  dsimp only
  let tA : Fin 10 → ℕ := fun x => (Blk.filter (fun p => projA p = x)).card
  let tB : Fin 10 → ℕ := fun y => (Blk.filter (fun p => projB p = y)).card
  let qB := (Finset.univ.filter (fun y : Fin 10 => 2 ≤ tB y)).card
  let aB := (Finset.univ.filter (fun y : Fin 10 => tB y = 1)).card
  have hfarB : ∀ p ∈ Far, 2 ≤ tB (projB p) := by
    intro p hp
    have h1 : 1 ≤ (Far.filter (fun q => projB q = projB p)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have htb := htB (projB p)
    dsimp only [tB]
    omega
  have hcap : ∀ x : Fin 10, 2 * (tA x - 1) ≤ qB := by
    intro x
    rw [← (htA x).2.2]
    let Fx := Far.filter (fun p => projA p = x)
    let Q := Finset.univ.filter (fun y : Fin 10 => 2 ≤ tB y)
    have himg : Fx.image projB ⊆ Q := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfarB p (Finset.mem_filter.mp hp).1⟩
    have hinj : Set.InjOn projB Fx := by
      intro p₁ hp₁ p₂ hp₂ hy
      exact hpair p₁ p₂ ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) hy
    calc Fx.card = (Fx.image projB).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q.card := Finset.card_le_card himg
  let S1 := Blk.filter (fun p => tB (projB p) = 1)
  have hS1_card : S1.card = aB := by
    let Y1 := Finset.univ.filter (fun y : Fin 10 => tB y = 1)
    have hpart : S1 = Y1.biUnion (fun y => Blk.filter (fun p => projB p = y)) := by
      ext p
      simp only [S1, Y1, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hp, ht1⟩; exact ⟨projB p, ht1, hp, rfl⟩
      · rintro ⟨y, hy1, hp, rfl⟩; exact ⟨hp, hy1⟩
    have hdisj : Set.PairwiseDisjoint (Y1 : Set (Fin 10))
        (fun y => Blk.filter (fun p => projB p = y)) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hpart, Finset.card_biUnion hdisj]
    have hsum1 : ∀ y ∈ Y1, (Blk.filter (fun p => projB p = y)).card = 1 :=
      fun y hy => (Finset.mem_filter.mp hy).2
    rw [Finset.sum_congr rfl hsum1, Finset.sum_const, smul_eq_mul, mul_one]
  have hS1_sum : S1.card = ∑ x : Fin 10, (S1.filter (fun p => projA p = x)).card := by
    have hpart : S1 = (Finset.univ : Finset (Fin 10)).biUnion
        (fun x => S1.filter (fun p => projA p = x)) := by
      ext p; simp
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 10)) : Set (Fin 10))
        (fun x => S1.filter (fun p => projA p = x)) := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion hdisj
  have hdef_x : ∀ x : Fin 10, 3 * tA x - 2 - qB ≤ (S1.filter (fun p => projA p = x)).card := by
    intro x
    let Bx := Blk.filter (fun p => projA p = x)
    let Fx := Far.filter (fun p => projA p = x)
    let Mx := (Bx ∪ Fx).filter (fun p => 2 ≤ tB (projB p))
    let Sx := S1.filter (fun p => projA p = x)
    have himg : Mx.image projB ⊆ Finset.univ.filter (fun y : Fin 10 => 2 ≤ tB y) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have hinj : Set.InjOn projB Mx := by
      intro p₁ hp₁ p₂ hp₂ hy
      have hx1 : projA p₁ = x := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hp₁).1 with h | h <;>
          exact (Finset.mem_filter.mp h).2
      have hx2 : projA p₂ = x := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hp₂).1 with h | h <;>
          exact (Finset.mem_filter.mp h).2
      exact hpair p₁ p₂ (hx1.trans hx2.symm) hy
    have hMx_le : Mx.card ≤ qB := by
      calc Mx.card = (Mx.image projB).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ qB := Finset.card_le_card himg
    have hsplit : Bx ∪ Fx = Sx ∪ Mx := by
      ext p
      simp only [Bx, Fx, Sx, Mx, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hp, hx⟩ | ⟨hp, hx⟩)
        · have ht1 : 1 ≤ tB (projB p) := (htB (projB p)).1
          by_cases h1 : tB (projB p) = 1
          · left; exact ⟨⟨hp, h1⟩, hx⟩
          · right; exact ⟨Or.inl ⟨hp, hx⟩, by omega⟩
        · have h2 : 2 ≤ tB (projB p) := hfarB p hp
          right; exact ⟨Or.inr ⟨hp, hx⟩, h2⟩
      · rintro (⟨⟨hp, _⟩, hx⟩ | ⟨(⟨hp, hx⟩ | ⟨hp, hx⟩), _⟩)
        · exact Or.inl ⟨hp, hx⟩
        · exact Or.inl ⟨hp, hx⟩
        · exact Or.inr ⟨hp, hx⟩
    have hdisj_BFx : Disjoint Bx Fx :=
      Finset.disjoint_filter_filter hdisjBF
    have hdisj_SM : Disjoint Sx Mx := by
      rw [Finset.disjoint_left]
      intro p hpS hpM
      have h1 : tB (projB p) = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2
      have h2 : 2 ≤ tB (projB p) := (Finset.mem_filter.mp hpM).2
      omega
    have hcard_eq : Bx.card + Fx.card = Sx.card + Mx.card := by
      rw [← Finset.card_union_of_disjoint hdisj_BFx, hsplit,
        Finset.card_union_of_disjoint hdisj_SM]
    have hta := htA x
    have hBx : tA x = Bx.card := rfl
    have hFx_card : Fx.card = 2 * (tA x - 1) := hta.2.2
    have hta1 : 1 ≤ tA x := hta.1
    dsimp only [tA, Sx, qB] at *
    omega
  refine ⟨hcap, ?_⟩
  have hsum_le : ∑ x : Fin 10, (3 * tA x - 2 - qB) ≤ S1.card := by
    rw [hS1_sum]
    exact Finset.sum_le_sum fun x _ => hdef_x x
  rw [hS1_card] at hsum_le
  exact hsum_le

theorem Conjectures.MolsTen.S4MyrvoldProfileScreen : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock4 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
  let Blk : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  let Surv : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) := ({((7,0,3,0),(4,6,0,0)), ((4,6,0,0),(7,0,3,0)),
      ((6,2,2,0),(6,2,2,0)),
      ((6,2,2,0),(5,4,1,0)), ((5,4,1,0),(6,2,2,0)),
      ((6,2,2,0),(4,6,0,0)), ((4,6,0,0),(6,2,2,0)),
      ((6,3,0,1),(4,6,0,0)), ((4,6,0,0),(6,3,0,1)),
      ((5,4,1,0),(5,4,1,0)),
      ((5,4,1,0),(4,6,0,0)), ((4,6,0,0),(5,4,1,0)),
      ((4,6,0,0),(4,6,0,0))} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    (ProfOf (tB L), ProfOf (tC L)) ∈ Surv)) := by
  classical
  dsimp only
  intro L hL hblk h16
  let Blk := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
    (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let Far := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
    4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
  have hdisjBF : Disjoint Blk Far := by
    rw [Finset.disjoint_left]
    intro p hpB hpF
    simp only [Blk, Far, Finset.mem_filter, Finset.mem_univ, true_and] at hpB hpF
    omega
  have htB : ∀ b : Fin 10, 1 ≤ (Blk.filter (fun p => p.1 = b)).card ∧
      (Blk.filter (fun p => p.1 = b)).card ≤ 4 ∧
      (Far.filter (fun p => p.1 = b)).card = 2 * ((Blk.filter (fun p => p.1 = b)).card - 1) :=
    fun b => fibre_far_trace L Prod.fst hL.1 hblk b
  have htC : ∀ c : Fin 10, 1 ≤ (Blk.filter (fun p => p.2 = c)).card ∧
      (Blk.filter (fun p => p.2 = c)).card ≤ 4 ∧
      (Far.filter (fun p => p.2 = c)).card = 2 * ((Blk.filter (fun p => p.2 = c)).card - 1) :=
    fun c => fibre_far_trace L Prod.snd hL.2.1 hblk c
  obtain ⟨hpB_mem, hsumB⟩ := profile_quad_equations Blk h16 Prod.fst (fun b => ⟨(htB b).1, (htB b).2.1⟩)
  obtain ⟨hpC_mem, hsumC⟩ := profile_quad_equations Blk h16 Prod.snd (fun c => ⟨(htC c).1, (htC c).2.1⟩)
  obtain ⟨hcapB, hdefB⟩ := side_capacity_and_deficit Blk Far hdisjBF Prod.fst Prod.snd
    (fun p q h1 h2 => Prod.ext h1 h2) htB htC
  obtain ⟨hcapC, hdefC⟩ := side_capacity_and_deficit Blk Far hdisjBF Prod.snd Prod.fst
    (fun p q h1 h2 => Prod.ext h2 h1) htC htB
  have hqB : (Finset.univ.filter (fun c : Fin 10 =>
      2 ≤ (Blk.filter (fun p => p.2 = c)).card)).card =
      (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 2)).card +
      (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 3)).card +
      (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 4)).card := by
    have hs := hsumC (fun k => if 2 ≤ k then 1 else 0)
    have hqeq : (Finset.univ.filter (fun c : Fin 10 =>
        2 ≤ (Blk.filter (fun p => p.2 = c)).card)).card =
        ∑ c : Fin 10, (if 2 ≤ (Blk.filter (fun p => p.2 = c)).card then 1 else 0) :=
      Finset.card_filter _ _
    rw [hqeq, hs]
    simp
  have hqC : (Finset.univ.filter (fun b : Fin 10 =>
      2 ≤ (Blk.filter (fun p => p.1 = b)).card)).card =
      (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 2)).card +
      (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 3)).card +
      (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 4)).card := by
    have hs := hsumB (fun k => if 2 ≤ k then 1 else 0)
    have hqeq : (Finset.univ.filter (fun b : Fin 10 =>
        2 ≤ (Blk.filter (fun p => p.1 = b)).card)).card =
        ∑ b : Fin 10, (if 2 ≤ (Blk.filter (fun p => p.1 = b)).card then 1 else 0) :=
      Finset.card_filter _ _
    rw [hqeq, hs]
    simp
  have hcap_quadB : ∀ k ∈ ({2, 3, 4} : Finset ℕ),
      0 < (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = k)).card →
      2 * (k - 1) ≤ (Finset.univ.filter (fun c : Fin 10 =>
        2 ≤ (Blk.filter (fun p => p.2 = c)).card)).card := by
    intro k _ hk
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hk
    have hbk := (Finset.mem_filter.mp hb).2
    simpa [hbk] using hcapB b
  have hcap_quadC : ∀ k ∈ ({2, 3, 4} : Finset ℕ),
      0 < (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = k)).card →
      2 * (k - 1) ≤ (Finset.univ.filter (fun b : Fin 10 =>
        2 ≤ (Blk.filter (fun p => p.1 = b)).card)).card := by
    intro k _ hk
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hk
    have hck := (Finset.mem_filter.mp hc).2
    simpa [hck] using hcapC c
  have hdefB' := hdefB
  rw [hsumB (fun k => 3 * k - 2 - (Finset.univ.filter (fun c : Fin 10 =>
      2 ≤ (Blk.filter (fun p => p.2 = c)).card)).card), hqB] at hdefB'
  have hdefC' := hdefC
  rw [hsumC (fun k => 3 * k - 2 - (Finset.univ.filter (fun b : Fin 10 =>
      2 ≤ (Blk.filter (fun p => p.1 = b)).card)).card), hqC] at hdefC'
  have hcapB2 : 0 < (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 2)).card →
      2 ≤ (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 2)).card +
        (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 3)).card +
        (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 4)).card := by
    intro h; rw [← hqB]; exact hcap_quadB 2 (by decide) h
  have hcapB3 : 0 < (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 3)).card →
      4 ≤ (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 2)).card +
        (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 3)).card +
        (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 4)).card := by
    intro h; rw [← hqB]; exact hcap_quadB 3 (by decide) h
  have hcapB4 : 0 < (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 4)).card →
      6 ≤ (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 2)).card +
        (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 3)).card +
        (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 4)).card := by
    intro h; rw [← hqB]; exact hcap_quadB 4 (by decide) h
  have hcapC2 : 0 < (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 2)).card →
      2 ≤ (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 2)).card +
        (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 3)).card +
        (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 4)).card := by
    intro h; rw [← hqC]; exact hcap_quadC 2 (by decide) h
  have hcapC3 : 0 < (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 3)).card →
      4 ≤ (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 2)).card +
        (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 3)).card +
        (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 4)).card := by
    intro h; rw [← hqC]; exact hcap_quadC 3 (by decide) h
  have hcapC4 : 0 < (Finset.univ.filter (fun c : Fin 10 => (Blk.filter (fun p => p.2 = c)).card = 4)).card →
      6 ≤ (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 2)).card +
        (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 3)).card +
        (Finset.univ.filter (fun b : Fin 10 => (Blk.filter (fun p => p.1 = b)).card = 4)).card := by
    intro h; rw [← hqC]; exact hcap_quadC 4 (by decide) h
  exact myrvold_screen_arith _ hpB_mem _ hpC_mem
    hcapB2 hcapB3 hcapB4 hcapC2 hcapC3 hcapC4 hdefB' hdefC'
