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

theorem Conjectures.MolsTen.S4FarDegreeCapacity : (by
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
  let Far : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let qMult : (Label → ℕ) → ℕ := fun t =>
    (Finset.univ.filter (fun x : Label => 2 ≤ t x)).card
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    (∀ p ∈ Far L, 2 ≤ tB L p.1 ∧ 2 ≤ tC L p.2) ∧
    (∀ b : Label, 2 * (tB L b - 1) ≤ qMult (tC L)) ∧
    (∀ c : Label, 2 * (tC L c - 1) ≤ qMult (tB L)))) := by
  classical
  dsimp only
  intro L hL hblk _
  have htB : ∀ b : Fin 10, 1 ≤ ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = b)).card ∧
      ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = b)).card ≤ 4 ∧
      ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)).filter (fun p => p.1 = b)).card =
      2 * (((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = b)).card - 1) :=
    fun b => fibre_far_trace L Prod.fst hL.1 hblk b
  have htC : ∀ c : Fin 10, 1 ≤ ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = c)).card ∧
      ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = c)).card ≤ 4 ∧
      ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)).filter (fun p => p.2 = c)).card =
      2 * (((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = c)).card - 1) :=
    fun c => fibre_far_trace L Prod.snd hL.2.1 hblk c
  have hfar : ∀ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val),
      2 ≤ ((Finset.univ.filter (fun q : Fin 10 × Fin 10 =>
        (L 0 q).val < 4 ∧ (L 1 q).val < 4 ∧ (L 2 q).val < 4)).filter (fun q => q.1 = p.1)).card ∧
      2 ≤ ((Finset.univ.filter (fun q : Fin 10 × Fin 10 =>
        (L 0 q).val < 4 ∧ (L 1 q).val < 4 ∧ (L 2 q).val < 4)).filter (fun q => q.2 = p.2)).card := by
    intro p hp
    have hb1 : 1 ≤ ((Finset.univ.filter (fun q : Fin 10 × Fin 10 =>
        4 ≤ (L 0 q).val ∧ 4 ≤ (L 1 q).val ∧ 4 ≤ (L 2 q).val)).filter (fun q => q.1 = p.1)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hc1 : 1 ≤ ((Finset.univ.filter (fun q : Fin 10 × Fin 10 =>
        4 ≤ (L 0 q).val ∧ 4 ≤ (L 1 q).val ∧ 4 ≤ (L 2 q).val)).filter (fun q => q.2 = p.2)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have htb := htB p.1
    have htc := htC p.2
    omega
  refine ⟨hfar, ?_, ?_⟩
  · intro b
    rw [← (htB b).2.2]
    let Fb := (Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)).filter (fun p => p.1 = b)
    let Q := Finset.univ.filter (fun x : Fin 10 =>
      2 ≤ ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = x)).card)
    have himg : Fb.image Prod.snd ⊆ Q := by
      intro c hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfar p (Finset.mem_filter.mp hp).1).2⟩
    have hinj : Set.InjOn (Prod.snd : Fin 10 × Fin 10 → Fin 10) Fb := by
      intro p₁ hp₁ p₂ hp₂ h2
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
    calc Fb.card = (Fb.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q.card := Finset.card_le_card himg
  · intro c
    rw [← (htC c).2.2]
    let Fc := (Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)).filter (fun p => p.2 = c)
    let Q := Finset.univ.filter (fun x : Fin 10 =>
      2 ≤ ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = x)).card)
    have himg : Fc.image Prod.fst ⊆ Q := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfar p (Finset.mem_filter.mp hp).1).1⟩
    have hinj : Set.InjOn (Prod.fst : Fin 10 × Fin 10 → Fin 10) Fc := by
      intro p₁ hp₁ p₂ hp₂ h1
      exact Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    calc Fc.card = (Fc.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q.card := Finset.card_le_card himg
