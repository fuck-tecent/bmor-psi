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
  exact ⟨seven_profiles C1.card C2.card C3.card C4.card h10 h6, hsum_f⟩

private lemma side_capacity_and_deficit
    (Blk Far : Finset (Fin 10 × Fin 10))
    (hdisjBF : Disjoint Blk Far)
    (projA projB : Fin 10 × Fin 10 → Fin 10)
    (hpair : ∀ p q : Fin 10 × Fin 10, projA p = projA q → projB p = projB q → p = q)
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
      simp only [Bx, Fx, Sx, Mx, S1, Finset.mem_union, Finset.mem_filter]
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
    have hdisj_BFx : Disjoint Bx Fx := Finset.disjoint_filter_filter hdisjBF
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

private lemma myrvold_screen
    (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (hL : (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
      (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p))))
    (hblk : ∀ p : Fin 10 × Fin 10,
      (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
    (h16 : (Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).card = 16) :
    let Blk := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
    let tB : Fin 10 → ℕ := fun b => (Blk.filter (fun p => p.1 = b)).card
    let tC : Fin 10 → ℕ := fun c => (Blk.filter (fun p => p.2 = c)).card
    let ProfOf : (Fin 10 → ℕ) → ℕ × ℕ × ℕ × ℕ := fun t =>
      ((Finset.univ.filter (fun x : Fin 10 => t x = 1)).card,
       (Finset.univ.filter (fun x : Fin 10 => t x = 2)).card,
       (Finset.univ.filter (fun x : Fin 10 => t x = 3)).card,
       (Finset.univ.filter (fun x : Fin 10 => t x = 4)).card)
    (ProfOf tB, ProfOf tC) ∈ ({((7,0,3,0),(4,6,0,0)), ((4,6,0,0),(7,0,3,0)),
      ((6,2,2,0),(6,2,2,0)),
      ((6,2,2,0),(5,4,1,0)), ((5,4,1,0),(6,2,2,0)),
      ((6,2,2,0),(4,6,0,0)), ((4,6,0,0),(6,2,2,0)),
      ((6,3,0,1),(4,6,0,0)), ((4,6,0,0),(6,3,0,1)),
      ((5,4,1,0),(5,4,1,0)),
      ((5,4,1,0),(4,6,0,0)), ((4,6,0,0),(5,4,1,0)),
      ((4,6,0,0),(4,6,0,0))} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))) := by
  classical
  dsimp only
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

private lemma cyclic_no_four_hit
    (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (proj : Fin 10 × Fin 10 → Fin 10)
    (hbij : ∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (proj p, L a p)))
    (hcyc : ∀ p : Fin 10 × Fin 10,
      ((L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) →
      (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 4)
    (x : Fin 10) :
    ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => proj p = x)).card ≠ 4 := by
  classical
  intro hcard4
  let B := (Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
    (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => proj p = x)
  have hsum : ∀ a : Fin 3, (∑ p ∈ B, (L a p).val) = 6 := by
    intro a
    let A4 := (Finset.univ : Finset (Fin 10)).filter (fun y : Fin 10 => y.val < 4)
    have hA4card : A4.card = 4 := by decide
    have himg : B.image (fun p => L a p) ⊆ A4 := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      have h4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      match a with
      | 0 => exact h4.1
      | 1 => exact h4.2.1
      | 2 => exact h4.2.2
    have hinj : Set.InjOn (fun p => L a p) B := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hx1 : proj p₁ = x := (Finset.mem_filter.mp hp₁).2
      have hx2 : proj p₂ = x := (Finset.mem_filter.mp hp₂).2
      exact (hbij a).1 (Prod.ext (hx1.trans hx2.symm) heq)
    have heq_set : B.image (fun p => L a p) = A4 :=
      Finset.eq_of_subset_of_card_le himg
        (by rw [Finset.card_image_of_injOn hinj, hcard4, hA4card])
    calc (∑ p ∈ B, (L a p).val)
        = ∑ y ∈ B.image (fun p => L a p), y.val := (Finset.sum_image hinj).symm
      _ = ∑ y ∈ A4, y.val := by rw [heq_set]
      _ = 6 := by decide
  have hmod : ∀ p ∈ B, (L 2 p).val + 4 * (((L 0 p).val + (L 1 p).val) / 4) =
      (L 0 p).val + (L 1 p).val := by
    intro p hp
    have h4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    rw [hcyc p h4]
    have hdiv := Nat.div_add_mod ((L 0 p).val + (L 1 p).val) 4
    omega
  have hsum_eq : (∑ p ∈ B, (L 2 p).val) + 4 * (∑ p ∈ B, ((L 0 p).val + (L 1 p).val) / 4) =
      (∑ p ∈ B, (L 0 p).val) + (∑ p ∈ B, (L 1 p).val) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => hmod p hp
  rw [hsum 0, hsum 1, hsum 2] at hsum_eq
  omega

private lemma reduced_latin4_table (r11 r12 r13 r21 r22 r23 r31 r32 r33 : Fin 4)
    (h11 : r11 ≠ 1)
    (h12a : r12 ≠ 1) (h12b : r12 ≠ r11) (h12c : r12 ≠ 2)
    (h13a : r13 ≠ 1) (h13b : r13 ≠ r11) (h13c : r13 ≠ r12) (h13d : r13 ≠ 3)
    (h21a : r21 ≠ 2) (h21b : r21 ≠ 1) (h21c : r21 ≠ r11)
    (h31a : r31 ≠ 3) (h31b : r31 ≠ 1) (h31c : r31 ≠ r11) (h31d : r31 ≠ r21)
    (h22a : r22 ≠ 2) (h22b : r22 ≠ r21) (h22c : r22 ≠ r12)
    (h23a : r23 ≠ 2) (h23b : r23 ≠ r21) (h23c : r23 ≠ r22) (h23d : r23 ≠ 3) (h23e : r23 ≠ r13)
    (h32a : r32 ≠ 3) (h32b : r32 ≠ r31) (h32c : r32 ≠ 2) (h32d : r32 ≠ r12) (h32e : r32 ≠ r22)
    (h33a : r33 ≠ 3) (h33b : r33 ≠ r31) (h33c : r33 ≠ r32) (h33d : r33 ≠ r13) (h33e : r33 ≠ r23) :
    (r11, r12, r13, r21, r22, r23, r31, r32, r33) = (0, 3, 2, 3, 0, 1, 2, 1, 0) ∨
    (r11, r12, r13, r21, r22, r23, r31, r32, r33) = (0, 3, 2, 3, 1, 0, 2, 0, 1) ∨
    (r11, r12, r13, r21, r22, r23, r31, r32, r33) = (2, 3, 0, 3, 0, 1, 0, 1, 2) ∨
    (r11, r12, r13, r21, r22, r23, r31, r32, r33) = (3, 0, 2, 0, 3, 1, 2, 1, 0) := by
  fin_cases r11 <;> (try contradiction)
  all_goals fin_cases r12 <;> (try contradiction)
  all_goals fin_cases r13 <;> (try contradiction)
  all_goals fin_cases r21 <;> (try contradiction)
  all_goals fin_cases r31 <;> (try contradiction)
  all_goals fin_cases r22 <;> (try contradiction)
  all_goals fin_cases r23 <;> (try contradiction)
  all_goals fin_cases r32 <;> (try contradiction)
  all_goals fin_cases r33 <;> (try contradiction)
  all_goals simp

private lemma reduced_latin4_dichotomy
    (R : Fin 4 → Fin 4 → Fin 4)
    (hrow : ∀ i, Function.Bijective (R i))
    (hcol : ∀ j, Function.Bijective (fun i => R i j))
    (hr0 : ∀ j, R 0 j = j)
    (hc0 : ∀ i, R i 0 = i) :
    (∀ i j : Fin 4, (R i j).val = (i.val ^^^ j.val) % 4) ∨
    ∃ τ : Equiv.Perm (Fin 4),
      ∀ i j : Fin 4, (τ (R i j)).val = ((τ i).val + (τ j).val) % 4 := by
  have hneq_row : ∀ i j₁ j₂ : Fin 4, j₁ ≠ j₂ → R i j₁ ≠ R i j₂ :=
    fun i _ _ hne heq => hne ((hrow i).1 heq)
  have hneq_col : ∀ i₁ i₂ j : Fin 4, i₁ ≠ i₂ → R i₁ j ≠ R i₂ j :=
    fun _ _ j hne heq => hne ((hcol j).1 heq)
  have htab := reduced_latin4_table
    (R 1 1) (R 1 2) (R 1 3) (R 2 1) (R 2 2) (R 2 3) (R 3 1) (R 3 2) (R 3 3)
    (by simpa [hc0 1] using hneq_row 1 1 0 (by decide))
    (by simpa [hc0 1] using hneq_row 1 2 0 (by decide)) (hneq_row 1 2 1 (by decide))
    (by simpa [hr0 2] using hneq_col 1 0 2 (by decide))
    (by simpa [hc0 1] using hneq_row 1 3 0 (by decide)) (hneq_row 1 3 1 (by decide))
    (hneq_row 1 3 2 (by decide)) (by simpa [hr0 3] using hneq_col 1 0 3 (by decide))
    (by simpa [hc0 2] using hneq_row 2 1 0 (by decide))
    (by simpa [hr0 1] using hneq_col 2 0 1 (by decide)) (hneq_col 2 1 1 (by decide))
    (by simpa [hc0 3] using hneq_row 3 1 0 (by decide))
    (by simpa [hr0 1] using hneq_col 3 0 1 (by decide)) (hneq_col 3 1 1 (by decide))
    (hneq_col 3 2 1 (by decide))
    (by simpa [hc0 2] using hneq_row 2 2 0 (by decide)) (hneq_row 2 2 1 (by decide))
    (hneq_col 2 1 2 (by decide))
    (by simpa [hc0 2] using hneq_row 2 3 0 (by decide)) (hneq_row 2 3 1 (by decide))
    (hneq_row 2 3 2 (by decide)) (by simpa [hr0 3] using hneq_col 2 0 3 (by decide))
    (hneq_col 2 1 3 (by decide))
    (by simpa [hc0 3] using hneq_row 3 2 0 (by decide)) (hneq_row 3 2 1 (by decide))
    (by simpa [hr0 2] using hneq_col 3 0 2 (by decide)) (hneq_col 3 1 2 (by decide))
    (hneq_col 3 2 2 (by decide))
    (by simpa [hc0 3] using hneq_row 3 3 0 (by decide)) (hneq_row 3 3 1 (by decide))
    (hneq_row 3 3 2 (by decide)) (hneq_col 3 1 3 (by decide)) (hneq_col 3 2 3 (by decide))
  simp only [Prod.mk.injEq] at htab
  have fin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases htab with ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ |
      ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ |
      ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ |
      ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  · left; intro i j
    rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases fin4 j with rfl | rfl | rfl | rfl <;>
      simp only [hr0, hc0, h11, h12, h13, h21, h22, h23, h31, h32, h33] <;> decide
  · right; refine ⟨Equiv.swap 1 2, fun i j => ?_⟩
    rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases fin4 j with rfl | rfl | rfl | rfl <;>
      simp only [hr0, hc0, h11, h12, h13, h21, h22, h23, h31, h32, h33] <;> decide
  · right; refine ⟨Equiv.refl _, fun i j => ?_⟩
    rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases fin4 j with rfl | rfl | rfl | rfl <;>
      simp only [hr0, hc0, h11, h12, h13, h21, h22, h23, h31, h32, h33] <;> decide
  · right; refine ⟨Equiv.swap 2 3, fun i j => ?_⟩
    rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases fin4 j with rfl | rfl | rfl | rfl <;>
      simp only [hr0, hc0, h11, h12, h13, h21, h22, h23, h31, h32, h33] <;> decide

private def ext4Fun (π : Equiv.Perm (Fin 4)) (v : Fin 10) : Fin 10 :=
  if h : v.val < 4 then ⟨(π ⟨v.val, h⟩).val, Nat.lt_trans (π ⟨v.val, h⟩).isLt (by decide)⟩ else v

private lemma ext4Fun_lt {π : Equiv.Perm (Fin 4)} {v : Fin 10} :
    (ext4Fun π v).val < 4 ↔ v.val < 4 := by
  by_cases h : v.val < 4
  · simp [ext4Fun, h, (π ⟨v.val, h⟩).isLt]
  · simp [ext4Fun, h]

private lemma ext4Fun_perm (π : Equiv.Perm (Fin 4)) :
    Function.Bijective (ext4Fun π) := by
  refine ⟨?_, ?_⟩
  · intro u v heq
    by_cases hu : u.val < 4 <;> by_cases hv : v.val < 4
    · simp only [ext4Fun, hu, hv, ↓reduceDIte, Fin.ext_iff] at heq
      have hfin : (π ⟨u.val, hu⟩) = (π ⟨v.val, hv⟩) := Fin.ext heq
      have harg := π.injective hfin
      exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) harg)
    · have h1 : (ext4Fun π u).val < 4 := ext4Fun_lt.mpr hu
      have h2 : ¬ (ext4Fun π v).val < 4 := fun h => hv (ext4Fun_lt.mp h)
      rw [heq] at h1
      exact False.elim (h2 h1)
    · have h1 : ¬ (ext4Fun π u).val < 4 := fun h => hu (ext4Fun_lt.mp h)
      have h2 : (ext4Fun π v).val < 4 := ext4Fun_lt.mpr hv
      rw [heq] at h1
      exact False.elim (h1 h2)
    · simpa [ext4Fun, hu, hv] using heq
  · intro w
    by_cases hw : w.val < 4
    · refine ⟨⟨(π.symm ⟨w.val, hw⟩).val, Nat.lt_trans (π.symm ⟨w.val, hw⟩).isLt (by decide)⟩, ?_⟩
      simp [ext4Fun, (π.symm ⟨w.val, hw⟩).isLt]
    · exact ⟨w, by simp [ext4Fun, hw]⟩

theorem Conjectures.MolsTen.S4FifteenRegimeClassification : (by
  classical
  let Label : Type := Fin 10
  let Grid : Type := Label × Label
  let Net : Type := Fin 5 → Grid → Label
  let Joint : (Grid → Label) → (Grid → Label) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
  let Sub4 : Net → Prop := fun P =>
    (Finset.univ.filter (fun x : Grid => (P 0 x).val < 4 ∧ (P 1 x).val < 4 ∧ (P 2 x).val < 4)).card = 16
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
  let ext4 : Equiv.Perm (Fin 4) → Label → Label := fun π v =>
    if h : v.val < 4 then ⟨(π ⟨v.val, h⟩).val, Nat.lt_trans (π ⟨v.val, h⟩).isLt (by decide)⟩ else v
  let IsKleinBlock : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk L → (L 2 p).val = ((L 0 p).val ^^^ (L 1 p).val) % 4
  let IsCyclicBlock : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk L → (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 4
  let Surv : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) := ({((7,0,3,0),(4,6,0,0)), ((4,6,0,0),(7,0,3,0)),
      ((6,2,2,0),(6,2,2,0)),
      ((6,2,2,0),(5,4,1,0)), ((5,4,1,0),(6,2,2,0)),
      ((6,2,2,0),(4,6,0,0)), ((4,6,0,0),(6,2,2,0)),
      ((6,3,0,1),(4,6,0,0)), ((4,6,0,0),(6,3,0,1)),
      ((5,4,1,0),(5,4,1,0)),
      ((5,4,1,0),(4,6,0,0)), ((4,6,0,0),(5,4,1,0)),
      ((4,6,0,0),(4,6,0,0))} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
  let SurvNoVX : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) := ({((7,0,3,0),(4,6,0,0)), ((4,6,0,0),(7,0,3,0)),
      ((6,2,2,0),(6,2,2,0)),
      ((6,2,2,0),(5,4,1,0)), ((5,4,1,0),(6,2,2,0)),
      ((6,2,2,0),(4,6,0,0)), ((4,6,0,0),(6,2,2,0)),
      ((5,4,1,0),(5,4,1,0)),
      ((5,4,1,0),(4,6,0,0)), ((4,6,0,0),(5,4,1,0)),
      ((4,6,0,0),(4,6,0,0))} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
  exact (∀ P : Net, Five P → Sub4 P → ∃ (L : Levels) (πR πD πA : Equiv.Perm (Fin 4)),
    (∀ x : Grid, L 0 (P 3 x, P 4 x) = ext4 πR (P 0 x) ∧
      L 1 (P 3 x, P 4 x) = ext4 πD (P 1 x) ∧
      L 2 (P 3 x, P 4 x) = ext4 πA (P 2 x)) ∧
    IsArray L ∧ HasBlock4 L ∧ (Blk L).card = 16 ∧
    ((IsKleinBlock L ∧ (ProfOf (tB L), ProfOf (tC L)) ∈ Surv) ∨
     (IsCyclicBlock L ∧ (ProfOf (tB L), ProfOf (tC L)) ∈ SurvNoVX)))) := by
  classical
  dsimp only
  intro P hFive hSub4
  let e34 : Fin 10 × Fin 10 ≃ Fin 10 × Fin 10 :=
    Equiv.ofBijective (fun x => (P 3 x, P 4 x)) (hFive 3 4 (by decide))
  let a5 : Fin 3 → Fin 5 := fun a => ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩
  let L₀ : Fin 3 → Fin 10 × Fin 10 → Fin 10 := fun a p => P (a5 a) (e34.symm p)
  have hL₀ : (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L₀ a p))) ∧
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L₀ a p))) ∧
      (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L₀ a p, L₀ e p))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      have hc : (fun p : Fin 10 × Fin 10 => (p.1, L₀ a p)) =
          (fun x => (P 3 x, P (a5 a) x)) ∘ e34.symm := by
        funext p
        exact Prod.ext (congrArg (Prod.fst : Fin 10 × Fin 10 → Fin 10)
          (Equiv.apply_symm_apply e34 p)).symm rfl
      rw [hc]
      refine Function.Bijective.comp (hFive 3 (a5 a) ?_) e34.symm.bijective
      fin_cases a <;> decide
    · intro a
      have hc : (fun p : Fin 10 × Fin 10 => (p.2, L₀ a p)) =
          (fun x => (P 4 x, P (a5 a) x)) ∘ e34.symm := by
        funext p
        exact Prod.ext (congrArg (Prod.snd : Fin 10 × Fin 10 → Fin 10)
          (Equiv.apply_symm_apply e34 p)).symm rfl
      rw [hc]
      refine Function.Bijective.comp (hFive 4 (a5 a) ?_) e34.symm.bijective
      fin_cases a <;> decide
    · intro a e hae
      have hc : (fun p : Fin 10 × Fin 10 => (L₀ a p, L₀ e p)) =
          (fun x => (P (a5 a) x, P (a5 e) x)) ∘ e34.symm := by
        funext p; rfl
      rw [hc]
      exact Function.Bijective.comp
        (hFive (a5 a) (a5 e) (fun h => hae (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h))))
        e34.symm.bijective
  let Blk₀ := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
    (L₀ 0 p).val < 4 ∧ (L₀ 1 p).val < 4 ∧ (L₀ 2 p).val < 4)
  have hBlk₀16 : Blk₀.card = 16 := by
    rw [← hSub4]
    refine Finset.card_bij (fun p _ => e34.symm p) ?_ ?_ ?_
    · intro p hp
      simpa [Blk₀, L₀, a5] using (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      exact e34.symm.injective h
    · intro x hx
      refine ⟨e34 x, ?_, by simp⟩
      have hx4 := (Finset.mem_filter.mp hx).2
      simpa [Blk₀, L₀, a5] using hx4
  have hpair_card : ∀ a e : Fin 3, a ≠ e →
      (Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L₀ a p).val < 4 ∧ (L₀ e p).val < 4)).card = 16 := by
    intro a e hae
    let eae := Equiv.ofBijective _ (hL₀.2.2 a e hae)
    have hcard : (Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L₀ a p).val < 4 ∧ (L₀ e p).val < 4)).card =
        (Finset.univ.filter (fun q : Fin 10 × Fin 10 => q.1.val < 4 ∧ q.2.val < 4)).card := by
      refine Finset.card_bij (fun p _ => eae p) ?_ ?_ ?_
      · intro p hp
        simpa [Finset.mem_filter, eae] using (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ h
        exact eae.injective h
      · intro q hq
        have heq := Equiv.apply_symm_apply eae q
        have hq4 := (Finset.mem_filter.mp hq).2
        refine ⟨eae.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
        · have h1 : L₀ a (eae.symm q) = q.1 := congrArg Prod.fst heq
          exact h1 ▸ hq4.1
        · have h2 : L₀ e (eae.symm q) = q.2 := congrArg Prod.snd heq
          exact h2 ▸ hq4.2
    rw [hcard]
    decide
  have hpair_eq : ∀ a e : Fin 3, a ≠ e →
      Blk₀ = Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L₀ a p).val < 4 ∧ (L₀ e p).val < 4) := by
    intro a e hae
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hBlk₀16, hpair_card a e hae])
    intro p hp
    have h4 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · fin_cases a <;> simp only [Fin.isValue] <;> tauto
    · fin_cases e <;> simp only [Fin.isValue] <;> tauto
  let e01 := Equiv.ofBijective _ (hL₀.2.2 0 1 (by decide))
  let pt4 : Fin 4 → Fin 4 → Fin 10 × Fin 10 := fun i j =>
    e01.symm (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩, ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩)
  have hpt4_mem : ∀ i j : Fin 4, pt4 i j ∈ Blk₀ := by
    intro i j
    rw [hpair_eq 0 1 (by decide)]
    have heq := Equiv.apply_symm_apply e01
      (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩, ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩)
    have h1 : L₀ 0 (pt4 i j) = ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ := congrArg Prod.fst heq
    have h2 : L₀ 1 (pt4 i j) = ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ := congrArg Prod.snd heq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1]; exact i.isLt, by rw [h2]; exact j.isLt⟩
  have hpt4_0 : ∀ i j : Fin 4, (L₀ 0 (pt4 i j)).val = i.val := fun i j => by
    have heq := Equiv.apply_symm_apply e01
      (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩, ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩)
    exact congrArg Fin.val (congrArg Prod.fst heq)
  have hpt4_1 : ∀ i j : Fin 4, (L₀ 1 (pt4 i j)).val = j.val := fun i j => by
    have heq := Equiv.apply_symm_apply e01
      (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩, ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩)
    exact congrArg Fin.val (congrArg Prod.snd heq)
  have hpt4_2 : ∀ i j : Fin 4, (L₀ 2 (pt4 i j)).val < 4 :=
    fun i j => (Finset.mem_filter.mp (hpt4_mem i j)).2.2.2
  let Q : Fin 4 → Fin 4 → Fin 4 := fun i j => ⟨(L₀ 2 (pt4 i j)).val, hpt4_2 i j⟩
  have hQ_row : ∀ i : Fin 4, Function.Bijective (Q i) := by
    intro i
    refine (Finite.injective_iff_bijective).mp ?_
    intro j₁ j₂ hq
    have hL2 : L₀ 2 (pt4 i j₁) = L₀ 2 (pt4 i j₂) := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hq)
    have hL0 : L₀ 0 (pt4 i j₁) = L₀ 0 (pt4 i j₂) := Fin.ext ((hpt4_0 i j₁).trans (hpt4_0 i j₂).symm)
    have hpt : pt4 i j₁ = pt4 i j₂ := (hL₀.2.2 0 2 (by decide)).1 (Prod.ext hL0 hL2)
    exact Fin.ext ((hpt4_1 i j₁).symm.trans ((congrArg (fun p => (L₀ 1 p).val) hpt).trans (hpt4_1 i j₂)))
  have hQ_col : ∀ j : Fin 4, Function.Bijective (fun i => Q i j) := by
    intro j
    refine (Finite.injective_iff_bijective).mp ?_
    intro i₁ i₂ hq
    have hL2 : L₀ 2 (pt4 i₁ j) = L₀ 2 (pt4 i₂ j) := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hq)
    have hL1 : L₀ 1 (pt4 i₁ j) = L₀ 1 (pt4 i₂ j) := Fin.ext ((hpt4_1 i₁ j).trans (hpt4_1 i₂ j).symm)
    have hpt : pt4 i₁ j = pt4 i₂ j := (hL₀.2.2 1 2 (by decide)).1 (Prod.ext hL1 hL2)
    exact Fin.ext ((hpt4_0 i₁ j).symm.trans ((congrArg (fun p => (L₀ 0 p).val) hpt).trans (hpt4_0 i₂ j)))
  let σA : Equiv.Perm (Fin 4) := (Equiv.ofBijective (fun i => Q i 0) (hQ_col 0)).symm
  let σD : Equiv.Perm (Fin 4) := Equiv.ofBijective (fun j => σA (Q 0 j))
    (σA.bijective.comp (hQ_row 0))
  let R : Fin 4 → Fin 4 → Fin 4 := fun i j => σA (Q i (σD.symm j))
  have hR_row : ∀ i, Function.Bijective (R i) :=
    fun i => σA.bijective.comp ((hQ_row i).comp σD.symm.bijective)
  have hR_col : ∀ j, Function.Bijective (fun i => R i j) :=
    fun j => σA.bijective.comp (hQ_col (σD.symm j))
  have hR_r0 : ∀ j, R 0 j = j := fun j => by
    dsimp [R, σD]
    exact Equiv.apply_symm_apply (Equiv.ofBijective (fun j => σA (Q 0 j)) _) j
  have hσD0 : σD 0 = 0 := by
    dsimp [σD, σA]
    exact Equiv.symm_apply_apply (Equiv.ofBijective (fun i => Q i 0) (hQ_col 0)) 0
  have hR_c0 : ∀ i, R i 0 = i := fun i => by
    dsimp [R]
    have hsym0 : σD.symm 0 = 0 := (Equiv.symm_apply_eq σD).mpr hσD0.symm
    rw [hsym0]
    exact Equiv.symm_apply_apply (Equiv.ofBijective (fun k => Q k 0) (hQ_col 0)) i
  have hR_dich := reduced_latin4_dichotomy R hR_row hR_col hR_r0 hR_c0
  have build_regime : ∀ (πR πD πA : Equiv.Perm (Fin 4)),
      let L : Fin 3 → Fin 10 × Fin 10 → Fin 10 := fun a p =>
        match a with
        | 0 => ext4Fun πR (L₀ 0 p)
        | 1 => ext4Fun πD (L₀ 1 p)
        | 2 => ext4Fun πA (L₀ 2 p)
      (∀ x : Fin 10 × Fin 10, L 0 (P 3 x, P 4 x) = ext4Fun πR (P 0 x) ∧
        L 1 (P 3 x, P 4 x) = ext4Fun πD (P 1 x) ∧
        L 2 (P 3 x, P 4 x) = ext4Fun πA (P 2 x)) ∧
      ((∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
       (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
       (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p)))) ∧
      (∀ p : Fin 10 × Fin 10,
        (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
        (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
        (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4)) ∧
      (Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).card = 16 ∧
      (Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) = Blk₀) := by
    intro πR πD πA L
    have hπ : ∀ a : Fin 3, Function.Bijective (fun v : Fin 10 => match a with
        | 0 => ext4Fun πR v
        | 1 => ext4Fun πD v
        | 2 => ext4Fun πA v) := by
      intro a
      match a with
      | 0 => exact ext4Fun_perm πR
      | 1 => exact ext4Fun_perm πD
      | 2 => exact ext4Fun_perm πA
    have hL_eq : ∀ a p, L a p = (match a with
        | 0 => ext4Fun πR (L₀ 0 p)
        | 1 => ext4Fun πD (L₀ 1 p)
        | 2 => ext4Fun πA (L₀ 2 p)) := fun a p => by
      match a with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
    have hBlk_eq : Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) = Blk₀ := by
      ext p
      simp only [Blk₀, L, Finset.mem_filter, Finset.mem_univ, true_and, ext4Fun_lt]
    have hArrL : (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
        (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
        (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p))) := by
      refine ⟨?_, ?_, ?_⟩
      · intro a
        have hcomp : (fun p : Fin 10 × Fin 10 => (p.1, L a p)) =
            (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (hπ a))) ∘
              (fun p => (p.1, L₀ a p)) := by
          ext p
          · rfl
          · match a with | 0 => rfl | 1 => rfl | 2 => rfl
        rw [hcomp]
        exact Function.Bijective.comp (Equiv.bijective _) (hL₀.1 a)
      · intro a
        have hcomp : (fun p : Fin 10 × Fin 10 => (p.2, L a p)) =
            (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (hπ a))) ∘
              (fun p => (p.2, L₀ a p)) := by
          ext p
          · rfl
          · match a with | 0 => rfl | 1 => rfl | 2 => rfl
        rw [hcomp]
        exact Function.Bijective.comp (Equiv.bijective _) (hL₀.2.1 a)
      · intro a e hae
        have hcomp : (fun p : Fin 10 × Fin 10 => (L a p, L e p)) =
            (Equiv.prodCongr (Equiv.ofBijective _ (hπ a)) (Equiv.ofBijective _ (hπ e))) ∘
              (fun p => (L₀ a p, L₀ e p)) := by
          ext p
          · match a with | 0 => rfl | 1 => rfl | 2 => rfl
          · match e with | 0 => rfl | 1 => rfl | 2 => rfl
        rw [hcomp]
        exact Function.Bijective.comp (Equiv.bijective _) (hL₀.2.2 a e hae)
    have hHasBlkL : ∀ p : Fin 10 × Fin 10,
        (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
        (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
        (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4) := by
      intro p
      simp only [L, ext4Fun_lt]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hp : p ∈ Blk₀ := by rw [hpair_eq 0 1 (by decide)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        exact (Finset.mem_filter.mp hp).2.2.2
      · intro h
        have hp : p ∈ Blk₀ := by rw [hpair_eq 0 2 (by decide)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        exact (Finset.mem_filter.mp hp).2.2.1
      · intro h
        have hp : p ∈ Blk₀ := by rw [hpair_eq 1 2 (by decide)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        exact (Finset.mem_filter.mp hp).2.1
    refine ⟨?_, hArrL, hHasBlkL, by rw [hBlk_eq, hBlk₀16], hBlk_eq⟩
    intro x
    have he34x : e34 x = (P 3 x, P 4 x) := rfl
    have hsym : e34.symm (P 3 x, P 4 x) = x := by rw [← he34x, Equiv.symm_apply_apply]
    simp [L, L₀, a5, hsym]
  have hBlk_pt : ∀ p ∈ Blk₀, ∃ i j : Fin 4, p = pt4 i j := by
    intro p hp
    have h4 := (Finset.mem_filter.mp hp).2
    refine ⟨⟨(L₀ 0 p).val, h4.1⟩, ⟨(L₀ 1 p).val, h4.2.1⟩, ?_⟩
    exact (hL₀.2.2 0 1 (by decide)).1 (Prod.ext
      (Fin.ext (hpt4_0 ⟨(L₀ 0 p).val, h4.1⟩ ⟨(L₀ 1 p).val, h4.2.1⟩).symm)
      (Fin.ext (hpt4_1 ⟨(L₀ 0 p).val, h4.1⟩ ⟨(L₀ 1 p).val, h4.2.1⟩).symm))
  rcases hR_dich with hKlein | ⟨τ, hCyc⟩
  · let πR : Equiv.Perm (Fin 4) := Equiv.refl _
    let πD : Equiv.Perm (Fin 4) := σD
    let πA : Equiv.Perm (Fin 4) := σA
    obtain ⟨hmatch, hArrL, hHasBlkL, hBlk16L, hBlk_eqL⟩ := build_regime πR πD πA
    let L : Fin 3 → Fin 10 × Fin 10 → Fin 10 := fun a p =>
      match a with
      | 0 => ext4Fun πR (L₀ 0 p)
      | 1 => ext4Fun πD (L₀ 1 p)
      | 2 => ext4Fun πA (L₀ 2 p)
    have hSurv := myrvold_screen L hArrL hHasBlkL hBlk16L
    refine ⟨L, πR, πD, πA, ?_, hArrL, hHasBlkL, hBlk16L, Or.inl ⟨?_, hSurv⟩⟩
    · intro x
      simpa [L, ext4Fun] using hmatch x
    · intro p hp
      rw [hBlk_eqL] at hp
      obtain ⟨i, j, rfl⟩ := hBlk_pt p hp
      have h0 : (L 0 (pt4 i j)).val = i.val := by
        simp [L, πR, ext4Fun, hpt4_0 i j, i.isLt]
      have h1 : (L 1 (pt4 i j)).val = (σD j).val := by
        simp [L, πD, ext4Fun, hpt4_1 i j, j.isLt]
      have h2 : (L 2 (pt4 i j)).val = (σA (Q i j)).val := by
        simp [L, πA, ext4Fun, hpt4_2 i j, Q]
      have hK := hKlein i (σD j)
      have hRval : R i (σD j) = σA (Q i j) := by
        simp [R, Equiv.symm_apply_apply]
      rw [h0, h1, h2, ← hRval, hK]
  · let πR : Equiv.Perm (Fin 4) := τ
    let πD : Equiv.Perm (Fin 4) := σD.trans τ
    let πA : Equiv.Perm (Fin 4) := σA.trans τ
    obtain ⟨hmatch, hArrL, hHasBlkL, hBlk16L, hBlk_eqL⟩ := build_regime πR πD πA
    let L : Fin 3 → Fin 10 × Fin 10 → Fin 10 := fun a p =>
      match a with
      | 0 => ext4Fun πR (L₀ 0 p)
      | 1 => ext4Fun πD (L₀ 1 p)
      | 2 => ext4Fun πA (L₀ 2 p)
    have hSurv := myrvold_screen L hArrL hHasBlkL hBlk16L
    have hCycL : ∀ p : Fin 10 × Fin 10,
        ((L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) →
        (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 4 := by
      intro p hp
      have hp0 : p ∈ Blk₀ := by rw [← hBlk_eqL]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      obtain ⟨i, j, rfl⟩ := hBlk_pt p hp0
      have h0 : (L 0 (pt4 i j)).val = (τ i).val := by
        simp [L, πR, ext4Fun, hpt4_0 i j, i.isLt]
      have h1 : (L 1 (pt4 i j)).val = (τ (σD j)).val := by
        simp [L, πD, ext4Fun, hpt4_1 i j, j.isLt]
      have h2 : (L 2 (pt4 i j)).val = (τ (σA (Q i j))).val := by
        simp [L, πA, ext4Fun, hpt4_2 i j, Q]
      have hC := hCyc i (σD j)
      have hRval : R i (σD j) = σA (Q i j) := by
        simp [R, Equiv.symm_apply_apply]
      rw [h0, h1, h2, ← hRval, hC]
    have hno4B : ∀ b : Fin 10,
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = b)).card ≠ 4 :=
      fun b => cyclic_no_four_hit L Prod.fst hArrL.1 hCycL b
    have hno4C : ∀ c : Fin 10,
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = c)).card ≠ 4 :=
      fun c => cyclic_no_four_hit L Prod.snd hArrL.2.1 hCycL c
    have hn4B0 : (Finset.univ.filter (fun b : Fin 10 =>
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
            (fun p => p.1 = b)).card = 4)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _
      exact hno4B b
    have hn4C0 : (Finset.univ.filter (fun c : Fin 10 =>
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
            (fun p => p.2 = c)).card = 4)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      exact hno4C c
    have hSurvNoVX : (((Finset.univ.filter (fun x : Fin 10 =>
          ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = x)).card = 1)).card,
        (Finset.univ.filter (fun x : Fin 10 =>
          ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = x)).card = 2)).card,
        (Finset.univ.filter (fun x : Fin 10 =>
          ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = x)).card = 3)).card,
        (Finset.univ.filter (fun x : Fin 10 =>
          ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = x)).card = 4)).card),
       ((Finset.univ.filter (fun x : Fin 10 =>
          ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = x)).card = 1)).card,
        (Finset.univ.filter (fun x : Fin 10 =>
          ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = x)).card = 2)).card,
        (Finset.univ.filter (fun x : Fin 10 =>
          ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = x)).card = 3)).card,
        (Finset.univ.filter (fun x : Fin 10 =>
          ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = x)).card = 4)).card)) ∈
      ({((7,0,3,0),(4,6,0,0)), ((4,6,0,0),(7,0,3,0)),
        ((6,2,2,0),(6,2,2,0)),
        ((6,2,2,0),(5,4,1,0)), ((5,4,1,0),(6,2,2,0)),
        ((6,2,2,0),(4,6,0,0)), ((4,6,0,0),(6,2,2,0)),
        ((5,4,1,0),(5,4,1,0)),
        ((5,4,1,0),(4,6,0,0)), ((4,6,0,0),(5,4,1,0)),
        ((4,6,0,0),(4,6,0,0))} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))) := by
      have hdrop : ∀ p ∈ ({((7,0,3,0),(4,6,0,0)), ((4,6,0,0),(7,0,3,0)),
          ((6,2,2,0),(6,2,2,0)),
          ((6,2,2,0),(5,4,1,0)), ((5,4,1,0),(6,2,2,0)),
          ((6,2,2,0),(4,6,0,0)), ((4,6,0,0),(6,2,2,0)),
          ((6,3,0,1),(4,6,0,0)), ((4,6,0,0),(6,3,0,1)),
          ((5,4,1,0),(5,4,1,0)),
          ((5,4,1,0),(4,6,0,0)), ((4,6,0,0),(5,4,1,0)),
          ((4,6,0,0),(4,6,0,0))} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))),
          p.1.2.2.2 = 0 → p.2.2.2.2 = 0 →
          p ∈ ({((7,0,3,0),(4,6,0,0)), ((4,6,0,0),(7,0,3,0)),
            ((6,2,2,0),(6,2,2,0)),
            ((6,2,2,0),(5,4,1,0)), ((5,4,1,0),(6,2,2,0)),
            ((6,2,2,0),(4,6,0,0)), ((4,6,0,0),(6,2,2,0)),
            ((5,4,1,0),(5,4,1,0)),
            ((5,4,1,0),(4,6,0,0)), ((4,6,0,0),(5,4,1,0)),
            ((4,6,0,0),(4,6,0,0))} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))) := by
        decide
      exact hdrop _ hSurv hn4B0 hn4C0
    refine ⟨L, πR, πD, πA, ?_, hArrL, hHasBlkL, hBlk16L, Or.inr ⟨?_, hSurvNoVX⟩⟩
    · intro x
      simpa [L, ext4Fun] using hmatch x
    · intro p hp
      exact hCycL p (Finset.mem_filter.mp hp).2
