import Mathlib

private lemma generalized_missing_pair
    (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (hL : (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
      (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p))))
    (b : Fin 10) (D : Finset (Fin 3 × Fin 10)) (S K : Finset (Fin 10))
    (hS : ∀ c ∈ S, ∀ d ∈ D, L d.1 (b, c) ≠ d.2)
    (hK : ∀ c ∈ K, ∀ d ∈ D, ∃ y : Fin 10, y ≠ b ∧ L d.1 (y, c) = d.2)
    (hco : ∀ d ∈ D, ∀ e ∈ D, d.1 ≠ e.1 →
      ∃ p : Fin 10 × Fin 10, p.1 ≠ b ∧ L d.1 p = d.2 ∧ L e.1 p = e.2)
    (hcard : 10 < D.card + (S ∪ K).card) : False := by
  classical
  have hex : ∀ d : Fin 3 × Fin 10, ∃ c : Fin 10, L d.1 (b, c) = d.2 := by
    intro d
    obtain ⟨⟨x, c⟩, hx⟩ := (hL.1 d.1).2 (b, d.2)
    have hxb : x = b := congrArg Prod.fst hx
    subst hxb
    exact ⟨c, congrArg Prod.snd hx⟩
  let f : Fin 3 × Fin 10 → Fin 10 := fun d => Classical.choose (hex d)
  have hf_eq : ∀ d, L d.1 (b, f d) = d.2 := fun d => Classical.choose_spec (hex d)
  have hf_not_mem : ∀ d ∈ D, f d ∈ (Finset.univ \ (S ∪ K)) := by
    intro d hd
    rw [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro (hcS | hcK)
    · exact hS (f d) hcS d hd (hf_eq d)
    · obtain ⟨y, hyb, hyL⟩ := hK (f d) hcK d hd
      have hinj := (hL.2.1 d.1).1
      have hpair : ((y, f d).2, L d.1 (y, f d)) = ((b, f d).2, L d.1 (b, f d)) :=
        Prod.ext rfl (hyL.trans (hf_eq d).symm)
      exact hyb (congrArg Prod.fst (hinj hpair))
  have hf_inj : Set.InjOn f D := by
    intro d hd e he hfe
    by_cases hax : d.1 = e.1
    · refine Prod.ext hax ?_
      calc
        d.2 = L d.1 (b, f d) := (hf_eq d).symm
        _ = L e.1 (b, f e) := by rw [hax, hfe]
        _ = e.2 := hf_eq e
    · obtain ⟨p, hpb, hpd, hpe⟩ := hco d hd e he hax
      have hinj := (hL.2.2 d.1 e.1 hax).1
      have hpair : (L d.1 p, L e.1 p) = (L d.1 (b, f d), L e.1 (b, f d)) :=
        Prod.ext (hpd.trans (hf_eq d).symm) (hpe.trans (by rw [hfe, hf_eq e]))
      exact False.elim (hpb (congrArg Prod.fst (hinj hpair)))
  have himg_sub : D.image f ⊆ Finset.univ \ (S ∪ K) := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact hf_not_mem d hd
  have hle1 : D.card ≤ (D.image f).card := (Finset.card_image_of_injOn hf_inj).ge
  have hle2 : (D.image f).card ≤ (Finset.univ \ (S ∪ K)).card := Finset.card_le_card himg_sub
  have hsdiff : (Finset.univ \ (S ∪ K)).card + (S ∪ K).card = 10 := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S ∪ K))
  omega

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

private lemma sx_triple_exclusion
    (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (hL : (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
      (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p))))
    (hblk : ∀ p : Fin 10 × Fin 10,
      (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
    (b : Fin 10) (D : Finset (Fin 3 × Fin 10)) (K : Finset (Fin 10))
    (htB : ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = b)).card = 3)
    (hD : ∀ d ∈ D, d.2.val < 4 ∧ ∀ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4), p.1 = b → L d.1 p ≠ d.2)
    (hK_out : ∀ c ∈ K,
      (b, c) ∉ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) ∧
      (b, c) ∉ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val))
    (hK_cov : ∀ c ∈ K, ∀ d ∈ D, ∃ q ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4), q.2 = c ∧ L d.1 q = d.2)
    (h4 : 4 ≤ D.card + K.card) : False := by
  classical
  let Blk := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
    (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let Far := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
    4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
  let Bb := Blk.filter (fun p => p.1 = b)
  let Fb := Far.filter (fun p => p.1 = b)
  let S := (Bb ∪ Fb).image Prod.snd
  have hFar_b : Fb.card = 4 := by
    have ht := fibre_far_trace L Prod.fst hL.1 hblk b
    dsimp only at ht
    change (Blk.filter (fun p => p.1 = b)).card = 3 at htB
    dsimp only [Bb, Fb, Blk, Far] at *
    omega
  have hdisj_BF : Disjoint Bb Fb := by
    rw [Finset.disjoint_left]
    intro p hpB hpF
    simp only [Bb, Fb, Blk, Far, Finset.mem_filter, Finset.mem_univ, true_and] at hpB hpF
    omega
  have hinj_snd : Set.InjOn (Prod.snd : Fin 10 × Fin 10 → Fin 10) (↑(Bb ∪ Fb)) := by
    intro p₁ hp₁ p₂ hp₂ h2
    have hb1 : p₁.1 = b := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp₁) with h | h <;> exact (Finset.mem_filter.mp h).2
    have hb2 : p₂.1 = b := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp₂) with h | h <;> exact (Finset.mem_filter.mp h).2
    exact Prod.ext (hb1.trans hb2.symm) h2
  have hScard : S.card = 7 := by
    dsimp [S]
    rw [Finset.card_image_of_injOn hinj_snd, Finset.card_union_of_disjoint hdisj_BF, htB, hFar_b]
  have hdisj_SK : Disjoint S K := by
    rw [Finset.disjoint_left]
    intro c hcS hcK
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcS
    have hpb : p.1 = b := by
      rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2
    have hpeq : (b, p.2) = p := Prod.ext hpb.symm rfl
    rcases Finset.mem_union.mp hp with h | h
    · exact (hK_out p.2 hcK).1 (hpeq.symm ▸ (Finset.mem_filter.mp h).1)
    · exact (hK_out p.2 hcK).2 (hpeq.symm ▸ (Finset.mem_filter.mp h).1)
  have hSKcard : (S ∪ K).card = 7 + K.card := by
    rw [Finset.card_union_of_disjoint hdisj_SK, hScard]
  refine generalized_missing_pair L hL b D S K ?_ ?_ ?_ (by omega)
  · intro c hcS d hd
    obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp hcS
    have hpb : p.1 = b := by
      rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2
    have hpeq : (b, c) = p := Prod.ext hpb.symm hpc.symm
    rw [hpeq]
    rcases Finset.mem_union.mp hp with h | h
    · exact (hD d hd).2 p (Finset.mem_filter.mp h).1 hpb
    · have hpFar := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      have hd4 := (hD d hd).1
      intro heq
      have hge4 : 4 ≤ (L d.1 p).val := by
        rcases d with ⟨ad, ud⟩
        dsimp only at heq hpFar ⊢
        match ad with
        | 0 => omega
        | 1 => omega
        | 2 => omega
      omega
  · intro c hcK d hd
    obtain ⟨q, hqBlk, hqc, hqL⟩ := hK_cov c hcK d hd
    have hqb : q.1 ≠ b := by
      intro h
      have hpeq : q = (b, c) := Prod.ext h hqc
      exact (hK_out c hcK).1 (hpeq ▸ hqBlk)
    have hq_eq : q = (q.1, c) := Prod.ext rfl hqc
    exact ⟨q.1, hqb, by rw [← hq_eq]; exact hqL⟩
  · intro d hd e he hde
    obtain ⟨p, hp⟩ := (hL.2.2 d.1 e.1 hde).2 (d.2, e.2)
    have hpd : L d.1 p = d.2 := congrArg Prod.fst hp
    have hpe : L e.1 p = e.2 := congrArg Prod.snd hp
    have hd4 : (L d.1 p).val < 4 := by rw [hpd]; exact (hD d hd).1
    have he4 : (L e.1 p).val < 4 := by rw [hpe]; exact (hD e he).1
    have hpBlk : p ∈ Blk := by
      have h012 := hblk p
      rcases d with ⟨ad, ud⟩; rcases e with ⟨ae, ue⟩
      dsimp only at hde hd4 he4
      have hall : (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4 := by
        fin_cases ad <;> fin_cases ae <;> simp at hde <;> simp only at hd4 he4 <;>
          exact ⟨by tauto, by tauto, by tauto⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
    have hpb : p.1 ≠ b := by
      intro hb
      exact (hD d hd).2 p hpBlk hb hpd
    exact ⟨p, hpb, hpd, hpe⟩

private lemma sx_table_setup
    (val : Fin 16 → Fin 3 → Fin 10)
    (pts : Fin 16 → Fin 10 × Fin 10)
    (hinj : Function.Injective pts)
    (hkv4 : ∀ x : Fin 16, ∀ a : Fin 3, (val x a).val < 4)
    (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (hL : (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
      (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p))))
    (hmatch : ∀ x : Fin 16, ∀ a : Fin 3, L a (pts x) = val x a) :
    (∀ p : Fin 10 × Fin 10,
      (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4)) ∧
    Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) = Finset.univ.image pts ∧
    (∀ b : Fin 10, ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = b)).card =
      (Finset.univ.filter (fun x : Fin 16 => (pts x).1 = b)).card) ∧
    (∀ c : Fin 10, ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = c)).card =
      (Finset.univ.filter (fun x : Fin 16 => (pts x).2 = c)).card) := by
  classical
  let BlkPts : Finset (Fin 10 × Fin 10) := Finset.univ.image pts
  have hBlkPts_card : BlkPts.card = 16 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hBlkPts_sub : ∀ a e : Fin 3, a ≠ e →
      BlkPts ⊆ Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L a p).val < 4 ∧ (L e p).val < 4) := by
    intro a e _ p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmatch]; exact hkv4 x a,
      by rw [hmatch]; exact hkv4 x e⟩
  have hpair_card : ∀ a e : Fin 3, a ≠ e →
      (Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L a p).val < 4 ∧ (L e p).val < 4)).card = 16 := by
    intro a e hae
    let eae := Equiv.ofBijective _ (hL.2.2 a e hae)
    have hcard : (Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L a p).val < 4 ∧ (L e p).val < 4)).card =
        (Finset.univ.filter (fun q : Fin 10 × Fin 10 => q.1.val < 4 ∧ q.2.val < 4)).card := by
      refine Finset.card_bij (fun p _ => eae p) ?_ ?_ ?_
      · intro p hp
        simpa [Finset.mem_filter, eae] using (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ h
        exact eae.injective h
      · intro q hq
        have heq := Equiv.apply_symm_apply eae q
        have hq4 := (Finset.mem_filter.mp hq).2
        have hq1 : L a (eae.symm q) = q.1 := congrArg Prod.fst heq
        have hq2 : L e (eae.symm q) = q.2 := congrArg Prod.snd heq
        exact ⟨eae.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1 ▸ hq4.1, hq2 ▸ hq4.2⟩,
          by simp⟩
    rw [hcard]
    decide
  have hpair_eq : ∀ a e : Fin 3, a ≠ e →
      BlkPts = Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L a p).val < 4 ∧ (L e p).val < 4) := by
    intro a e hae
    exact Finset.eq_of_subset_of_card_le (hBlkPts_sub a e hae)
      (by rw [hBlkPts_card, hpair_card a e hae])
  have hBlk_eq : Finset.univ.filter
      (fun p : Fin 10 × Fin 10 => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) = BlkPts := by
    ext p
    constructor
    · intro hp
      have hp01 : p ∈ Finset.univ.filter
          (fun q : Fin 10 × Fin 10 => (L 0 q).val < 4 ∧ (L 1 q).val < 4) := by
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
      rwa [← hpair_eq 0 1 (by decide)] at hp01
    · intro hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hmatch]; exact hkv4 x 0,
        by rw [hmatch]; exact hkv4 x 1,
        by rw [hmatch]; exact hkv4 x 2⟩
  have hblk : ∀ p : Fin 10 × Fin 10,
      (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4) := by
    intro p
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hp : p ∈ BlkPts := by rw [hpair_eq 0 1 (by decide)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [← hBlk_eq] at hp; exact (Finset.mem_filter.mp hp).2.2.2
    · intro h
      have hp : p ∈ BlkPts := by rw [hpair_eq 0 2 (by decide)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [← hBlk_eq] at hp; exact (Finset.mem_filter.mp hp).2.2.1
    · intro h
      have hp : p ∈ BlkPts := by rw [hpair_eq 1 2 (by decide)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [← hBlk_eq] at hp; exact (Finset.mem_filter.mp hp).2.1
  have hcount : ∀ proj : Fin 10 × Fin 10 → Fin 10, ∀ v : Fin 10,
      (BlkPts.filter (fun p => proj p = v)).card =
      (Finset.univ.filter (fun x : Fin 16 => proj (pts x) = v)).card := by
    intro proj v
    refine Finset.card_bij
      (fun p hp => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hp).1))
      ?_ ?_ ?_
    · intro p hp
      have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp).1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hspec.2]
      exact (Finset.mem_filter.mp hp).2
    · intro p₁ hp₁ p₂ hp₂ hch
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1)).2
      rw [← h1, ← h2, hch]
    · intro x hx
      refine ⟨pts x, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp hx).2⟩, ?_⟩
      apply hinj
      exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))).2
  refine ⟨hblk, hBlk_eq, fun b => ?_, fun c => ?_⟩
  · rw [hBlk_eq]; exact hcount Prod.fst b
  · rw [hBlk_eq]; exact hcount Prod.snd c

theorem Conjectures.MolsTen.S4SxForcedFarTripleExclusion : (by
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
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  let kleinVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let cyclicVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let cycSxTriple : Fin 16 → Point := ![(3,0),(0,1),(1,2),(2,4),(1,5),(2,0),(0,6),(4,1),(0,7),(1,8),(2,9),(5,3),(6,2),(7,3),(8,4),(9,5)]
  let kleinSxTriple : Fin 16 → Point := ![(3,1),(2,0),(1,2),(0,6),(1,7),(0,4),(4,0),(2,8),(0,5),(1,1),(2,3),(5,9),(6,2),(7,3),(8,4),(9,5)]
  exact ((∀ (L : Levels) (b : Label) (D : Finset (Axis × Label)) (K : Finset Label),
    IsArray L → HasBlock4 L → (Blk L).card = 16 →
    ProfOf (tB L) = (7, 0, 3, 0) → ProfOf (tC L) = (4, 6, 0, 0) → tB L b = 3 →
    (∀ d ∈ D, d.2.val < 4 ∧ ∀ p ∈ Blk L, p.1 = b → L d.1 p ≠ d.2) →
    (∀ c ∈ K, (b, c) ∉ Blk L ∧ (b, c) ∉ Far L) →
    (∀ c ∈ K, ∀ d ∈ D, ∃ q ∈ Blk L, q.2 = c ∧ L d.1 q = d.2) →
    4 ≤ D.card + K.card → False) ∧
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (cycSxTriple x) = cyclicVal x a) ∧
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (kleinSxTriple x) = kleinVal x a))) := by
  classical
  dsimp only
  let kleinVal : Fin 16 → Fin 3 → Fin 10 := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let cyclicVal : Fin 16 → Fin 3 → Fin 10 := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let cycSxTriple : Fin 16 → Fin 10 × Fin 10 :=
    ![(3,0),(0,1),(1,2),(2,4),(1,5),(2,0),(0,6),(4,1),(0,7),(1,8),(2,9),(5,3),(6,2),(7,3),(8,4),(9,5)]
  let kleinSxTriple : Fin 16 → Fin 10 × Fin 10 :=
    ![(3,1),(2,0),(1,2),(0,6),(1,7),(0,4),(4,0),(2,8),(0,5),(1,1),(2,3),(5,9),(6,2),(7,3),(8,4),(9,5)]
  refine ⟨?_, ?_, ?_⟩
  · intro L b D K hL hblk _ _ _ htB hD hK_out hK_cov h4
    exact sx_triple_exclusion L hL hblk b D K htB hD hK_out hK_cov h4
  · rintro ⟨L, hL, hmatch⟩
    obtain ⟨hblk, hBlk_eq, htB_eq, htC_eq⟩ :=
      sx_table_setup cyclicVal cycSxTriple (by decide) (by decide) L hL hmatch
    let Far := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
    have hfarC2 : ∀ p ∈ Far, 2 ≤ (Finset.univ.filter (fun x : Fin 16 => (cycSxTriple x).2 = p.2)).card := by
      intro p hp
      have h1 : 1 ≤ (Far.filter (fun q => q.2 = p.2)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have htc := fibre_far_trace L Prod.snd hL.2.1 hblk p.2
      dsimp only [Far] at *
      rw [htC_eq p.2] at htc
      omega
    have hfar_c_sub : ∀ b : Fin 10,
        (Far.filter (fun p => p.1 = b)).image Prod.snd ⊆
          (Finset.univ.filter (fun c : Fin 10 =>
            2 ≤ (Finset.univ.filter (fun x : Fin 16 => (cycSxTriple x).2 = c)).card)) \
          ((Finset.univ.image cycSxTriple).filter (fun p => p.1 = b)).image Prod.snd := by
      intro b c hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      have hpFar : p ∈ Far := (Finset.mem_filter.mp hp).1
      have hpb : p.1 = b := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfarC2 p hpFar⟩, ?_⟩
      intro hmem
      obtain ⟨q, hq, hqc⟩ := Finset.mem_image.mp hmem
      have hqimg := (Finset.mem_filter.mp hq).1
      have hqb := (Finset.mem_filter.mp hq).2
      have hqp : q = p := Prod.ext (hqb.trans hpb.symm) hqc
      rw [hqp, ← hBlk_eq] at hqimg
      have hpBlk := (Finset.mem_filter.mp hqimg).2
      have hpF := (Finset.mem_filter.mp hpFar).2
      omega
    have hfar_13 : (1, 3) ∈ Far := by
      let C2b := (Finset.univ.filter (fun c : Fin 10 =>
        2 ≤ (Finset.univ.filter (fun x : Fin 16 => (cycSxTriple x).2 = c)).card)) \
        ((Finset.univ.image cycSxTriple).filter (fun p => p.1 = 1)).image Prod.snd
      have hC2b_card : C2b.card = 4 := by decide
      have hsub := hfar_c_sub 1
      have hFb_card : (Far.filter (fun p => p.1 = 1)).card = 4 := by
        have htb := fibre_far_trace L Prod.fst hL.1 hblk 1
        dsimp only [Far] at *
        have htb3 : (Finset.univ.filter (fun x : Fin 16 => (cycSxTriple x).1 = 1)).card = 3 := by decide
        rw [htB_eq 1, htb3] at htb
        omega
      have hinj : Set.InjOn (Prod.snd : Fin 10 × Fin 10 → Fin 10) (Far.filter (fun p => p.1 = 1)) := by
        intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      have heq : (Far.filter (fun p => p.1 = 1)).image Prod.snd = C2b :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hFb_card, hC2b_card])
      have h3mem : (3 : Fin 10) ∈ C2b := by decide
      rw [← heq] at h3mem
      obtain ⟨p, hp, hp3⟩ := Finset.mem_image.mp h3mem
      have hpeq : p = (1, 3) := Prod.ext (Finset.mem_filter.mp hp).2 hp3
      exact hpeq ▸ (Finset.mem_filter.mp hp).1
    have hfar_23 : (2, 3) ∈ Far := by
      let C2b := (Finset.univ.filter (fun c : Fin 10 =>
        2 ≤ (Finset.univ.filter (fun x : Fin 16 => (cycSxTriple x).2 = c)).card)) \
        ((Finset.univ.image cycSxTriple).filter (fun p => p.1 = 2)).image Prod.snd
      have hC2b_card : C2b.card = 4 := by decide
      have hsub := hfar_c_sub 2
      have hFb_card : (Far.filter (fun p => p.1 = 2)).card = 4 := by
        have htb := fibre_far_trace L Prod.fst hL.1 hblk 2
        dsimp only [Far] at *
        have htb3 : (Finset.univ.filter (fun x : Fin 16 => (cycSxTriple x).1 = 2)).card = 3 := by decide
        rw [htB_eq 2, htb3] at htb
        omega
      have hinj : Set.InjOn (Prod.snd : Fin 10 × Fin 10 → Fin 10) (Far.filter (fun p => p.1 = 2)) := by
        intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      have heq : (Far.filter (fun p => p.1 = 2)).image Prod.snd = C2b :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hFb_card, hC2b_card])
      have h3mem : (3 : Fin 10) ∈ C2b := by decide
      rw [← heq] at h3mem
      obtain ⟨p, hp, hp3⟩ := Finset.mem_image.mp h3mem
      have hpeq : p = (2, 3) := Prod.ext (Finset.mem_filter.mp hp).2 hp3
      exact hpeq ▸ (Finset.mem_filter.mp hp).1
    have hnot_03 : (0, 3) ∉ Far := by
      have hFc3_card : (Far.filter (fun p => p.2 = 3)).card = 2 := by
        have htc := fibre_far_trace L Prod.snd hL.2.1 hblk 3
        dsimp only [Far] at *
        have htc2 : (Finset.univ.filter (fun x : Fin 16 => (cycSxTriple x).2 = 3)).card = 2 := by decide
        rw [htC_eq 3, htc2] at htc
        omega
      have hsub12 : ({(1, 3), (2, 3)} : Finset (Fin 10 × Fin 10)) ⊆ Far.filter (fun p => p.2 = 3) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp2
        · exact Finset.mem_filter.mpr ⟨hfar_13, rfl⟩
        · rw [Finset.mem_singleton.mp hp2]
          exact Finset.mem_filter.mpr ⟨hfar_23, rfl⟩
      have heq12 : ({(1, 3), (2, 3)} : Finset (Fin 10 × Fin 10)) = Far.filter (fun p => p.2 = 3) :=
        Finset.eq_of_subset_of_card_le hsub12 (by rw [hFc3_card]; decide)
      intro h03
      have hmem : ((0, 3) : Fin 10 × Fin 10) ∈ ({(1, 3), (2, 3)} : Finset (Fin 10 × Fin 10)) := by
        rw [heq12]
        exact Finset.mem_filter.mpr ⟨h03, rfl⟩
      revert hmem
      decide
    let D : Finset (Fin 3 × Fin 10) := {(0, 3), (1, 3), (2, 0)}
    let K : Finset (Fin 10) := {3}
    refine sx_triple_exclusion L hL hblk 0 D K (by rw [htB_eq 0]; decide) ?_ ?_ ?_ (by decide)
    · intro d hd
      have hdec : d.2.val < 4 ∧ ∀ x : Fin 16, (cycSxTriple x).1 = 0 → cyclicVal x d.1 ≠ d.2 := by
        revert d hd
        decide
      refine ⟨hdec.1, fun p hp hpb => ?_⟩
      rw [hBlk_eq] at hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      rw [hmatch x d.1]
      exact hdec.2 x hpb
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      refine ⟨?_, hnot_03⟩
      rw [hBlk_eq]
      decide
    · intro c hc d hd
      rw [Finset.mem_singleton.mp hc]
      have hex : ∃ x : Fin 16, (cycSxTriple x).2 = 3 ∧ cyclicVal x d.1 = d.2 := by
        revert d hd
        decide
      obtain ⟨x, hx3, hxd⟩ := hex
      exact ⟨cycSxTriple x, by rw [hBlk_eq]; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
        hx3, by rw [hmatch x d.1]; exact hxd⟩
  · rintro ⟨L, hL, hmatch⟩
    obtain ⟨hblk, hBlk_eq, htB_eq, htC_eq⟩ :=
      sx_table_setup kleinVal kleinSxTriple (by decide) (by decide) L hL hmatch
    let Far := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
    have hfarC2 : ∀ p ∈ Far, 2 ≤ (Finset.univ.filter (fun x : Fin 16 => (kleinSxTriple x).2 = p.2)).card := by
      intro p hp
      have h1 : 1 ≤ (Far.filter (fun q => q.2 = p.2)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have htc := fibre_far_trace L Prod.snd hL.2.1 hblk p.2
      dsimp only [Far] at *
      rw [htC_eq p.2] at htc
      omega
    let D : Finset (Fin 3 × Fin 10) := {(1, 3)}
    let K : Finset (Fin 10) := {6, 8, 9}
    refine sx_triple_exclusion L hL hblk 1 D K (by rw [htB_eq 1]; decide) ?_ ?_ ?_ (by decide)
    · intro d hd
      have hdec : d.2.val < 4 ∧ ∀ x : Fin 16, (kleinSxTriple x).1 = 1 → kleinVal x d.1 ≠ d.2 := by
        revert d hd
        decide
      refine ⟨hdec.1, fun p hp hpb => ?_⟩
      rw [hBlk_eq] at hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      rw [hmatch x d.1]
      exact hdec.2 x hpb
    · intro c hc
      have hc1 : (Finset.univ.filter (fun x : Fin 16 => (kleinSxTriple x).2 = c)).card = 1 := by
        revert c hc
        decide
      have hnb : (1, c) ∉ Finset.univ.image kleinSxTriple := by
        revert c hc
        decide
      refine ⟨by rw [hBlk_eq]; exact hnb, ?_⟩
      intro hf
      have h2 := hfarC2 (1, c) hf
      dsimp only at h2
      omega
    · intro c hc d hd
      have hex : ∃ x : Fin 16, (kleinSxTriple x).2 = c ∧ kleinVal x d.1 = d.2 := by
        revert c hc d hd
        decide
      obtain ⟨x, hxc, hxd⟩ := hex
      exact ⟨kleinSxTriple x, by rw [hBlk_eq]; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
        hxc, by rw [hmatch x d.1]; exact hxd⟩
