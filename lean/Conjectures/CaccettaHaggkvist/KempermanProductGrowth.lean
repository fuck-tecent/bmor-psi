import Mathlib

theorem Conjectures.CaccettaHaggkvist.KempermanProductGrowth : (by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G],
    let ProdSet : Finset G → Finset G → Finset G := fun A B =>
      Finset.univ.filter (fun g => ∃ a ∈ A, ∃ b ∈ B, a * b = g)
    let PowSet : Finset G → ℕ → Finset G := fun S n =>
      Nat.iterate (fun acc => ProdSet acc S) n {(1 : G)}
    (∀ A B : Finset G, (1 : G) ∈ A → (1 : G) ∈ B →
      (∀ a ∈ A, ∀ b ∈ B, a * b = (1 : G) → a = (1 : G) ∧ b = (1 : G)) →
      A.card + B.card - 1 ≤ (ProdSet A B).card) ∧
    (∀ (A : Finset G) (k : ℕ),
      (∀ m, 1 ≤ m → m ≤ k → (1 : G) ∉ PowSet A m) →
      k * A.card + 1 ≤ (PowSet (insert (1 : G) A) k).card)) := by
  classical
  intro G _ _ ProdSet PowSet
  have hPart1 : ∀ A B : Finset G, (1 : G) ∈ A → (1 : G) ∈ B →
      (∀ a ∈ A, ∀ b ∈ B, a * b = (1 : G) → a = (1 : G) ∧ b = (1 : G)) →
      A.card + B.card - 1 ≤ (ProdSet A B).card := by
    by_contra hNot
    push Not at hNot
    obtain ⟨A₀, B₀, h1A0, h1B0, hU0, hLt0⟩ := hNot
    let Valid : Finset G × Finset G → Prop := fun P =>
      (1 : G) ∈ P.1 ∧ (1 : G) ∈ P.2 ∧
        ∀ a ∈ P.1, ∀ b ∈ P.2, a * b = (1 : G) → a = (1 : G) ∧ b = (1 : G)
    let BadPairs : Finset (Finset G × Finset G) :=
      Finset.univ.filter (fun P => Valid P ∧ (ProdSet P.1 P.2).card < P.1.card + P.2.card - 1)
    have hBadNe : BadPairs.Nonempty :=
      ⟨(A₀, B₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1A0, h1B0, hU0⟩, hLt0⟩⟩
    let score : Finset G × Finset G → ℕ := fun P => P.1.card + P.2.card - (ProdSet P.1 P.2).card
    obtain ⟨Pmax, hPmaxMem, hMax⟩ := Finset.exists_max_image BadPairs score hBadNe
    let MaxPairs : Finset (Finset G × Finset G) := BadPairs.filter (fun P => score P = score Pmax)
    have hMaxNe : MaxPairs.Nonempty :=
      ⟨Pmax, Finset.mem_filter.mpr ⟨hPmaxMem, rfl⟩⟩
    obtain ⟨⟨A, B⟩, hABMaxMem, hMinA⟩ := Finset.exists_min_image MaxPairs (fun P => P.1.card) hMaxNe
    have hABBadMem : (A, B) ∈ BadPairs := (Finset.mem_filter.mp hABMaxMem).1
    have hABScoreEq : score (A, B) = score Pmax := (Finset.mem_filter.mp hABMaxMem).2
    have hABProp := (Finset.mem_filter.mp hABBadMem).2
    have h1A : (1 : G) ∈ A := hABProp.1.1
    have h1B : (1 : G) ∈ B := hABProp.1.2.1
    have hU : ∀ a ∈ A, ∀ b ∈ B, a * b = (1 : G) → a = (1 : G) ∧ b = (1 : G) := hABProp.1.2.2
    have hLt : (ProdSet A B).card < A.card + B.card - 1 := hABProp.2
    have hApos : 0 < A.card := Finset.card_pos.mpr ⟨1, h1A⟩
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨1, h1B⟩
    have h1Prod : (1 : G) ∈ ProdSet A B :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, h1A, 1, h1B, mul_one 1⟩⟩
    have hPpos : 0 < (ProdSet A B).card := Finset.card_pos.mpr ⟨1, h1Prod⟩
    have hScoreGe2 : 2 ≤ score (A, B) := by
      dsimp only [score]
      omega
    have hcEx : ∃ c ∈ A ∩ B, c ≠ (1 : G) := by
      by_contra hNoC
      push Not at hNoC
      have hSub : A ∪ B ⊆ ProdSet A B := by
        intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hxA | hxB
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxA, 1, h1B, mul_one x⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, h1A, x, hxB, one_mul x⟩⟩
      have hInterSub : A ∩ B ⊆ {(1 : G)} := by
        intro x hx
        rw [Finset.mem_singleton]
        exact hNoC x hx
      have hCardU : (A ∪ B).card = A.card + B.card - (A ∩ B).card := by
        have h := Finset.card_inter_add_card_union A B
        omega
      have hCardI : (A ∩ B).card ≤ 1 := by
        simpa using Finset.card_le_card hInterSub
      have hCardP : (A ∪ B).card ≤ (ProdSet A B).card := Finset.card_le_card hSub
      omega
    obtain ⟨c, hcInter, hcNe⟩ := hcEx
    have hcA : c ∈ A := (Finset.mem_inter.mp hcInter).1
    have hcB : c ∈ B := (Finset.mem_inter.mp hcInter).2
    let A1 : Finset G := A.filter (fun x => x * c ∈ A)
    let B1 : Finset G := B ∪ B.image (fun y => c * y)
    let A2 : Finset G := A ∪ A.image (fun x => x * c)
    let B2 : Finset G := B.filter (fun y => c * y ∈ B)
    have hV1 : Valid (A1, B1) := by
      refine ⟨Finset.mem_filter.mpr ⟨h1A, by simpa using hcA⟩, Finset.mem_union_left _ h1B, ?_⟩
      intro a ha b hb hab
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      have hacA : a * c ∈ A := (Finset.mem_filter.mp ha).2
      rcases Finset.mem_union.mp hb with hbB | hbIm
      · exact hU a haA b hbB hab
      · obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hbIm
        have hacy : (a * c) * y = (1 : G) := by rw [mul_assoc]; exact hab
        have hres := hU (a * c) hacA y hyB hacy
        have hbad := hU a haA c hcB hres.1
        exact (hcNe hbad.2).elim
    have hV2 : Valid (A2, B2) := by
      refine ⟨Finset.mem_union_left _ h1A, Finset.mem_filter.mpr ⟨h1B, by simpa using hcB⟩, ?_⟩
      intro a ha b hb hab
      have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
      have hcbB : c * b ∈ B := (Finset.mem_filter.mp hb).2
      rcases Finset.mem_union.mp ha with haA | haIm
      · exact hU a haA b hbB hab
      · obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp haIm
        have hxcb : x * (c * b) = (1 : G) := by rw [← mul_assoc]; exact hab
        have hres := hU x hxA (c * b) hcbB hxcb
        have hbad := hU c hcA b hbB hres.2
        exact (hcNe hbad.1).elim
    have hSubP1 : ProdSet A1 B1 ⊆ ProdSet A B := by
      intro g hg
      obtain ⟨a, ha, b, hb, rfl⟩ := (Finset.mem_filter.mp hg).2
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      have hacA : a * c ∈ A := (Finset.mem_filter.mp ha).2
      rcases Finset.mem_union.mp hb with hbB | hbIm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, haA, b, hbB, rfl⟩⟩
      · obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hbIm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a * c, hacA, y, hyB, mul_assoc _ _ _⟩⟩
    have hSubP2 : ProdSet A2 B2 ⊆ ProdSet A B := by
      intro g hg
      obtain ⟨a, ha, b, hb, rfl⟩ := (Finset.mem_filter.mp hg).2
      have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
      have hcbB : c * b ∈ B := (Finset.mem_filter.mp hb).2
      rcases Finset.mem_union.mp ha with haA | haIm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, haA, b, hbB, rfl⟩⟩
      · obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp haIm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxA, c * b, hcbB, (mul_assoc _ _ _).symm⟩⟩
    have hCardA : A1.card + A2.card = 2 * A.card := by
      have hBij : A1.card = (A ∩ A.image (fun x => x * c)).card := by
        refine Finset.card_bij (fun x _ => x * c) ?_ ?_ ?_
        · intro x hx
          have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
          have hxc : x * c ∈ A := (Finset.mem_filter.mp hx).2
          exact Finset.mem_inter.mpr ⟨hxc, Finset.mem_image.mpr ⟨x, hxA, rfl⟩⟩
        · intro x₁ _ x₂ _ h
          exact mul_right_cancel h
        · intro y hy
          obtain ⟨hyA, hyIm⟩ := Finset.mem_inter.mp hy
          obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hyIm
          exact ⟨x, Finset.mem_filter.mpr ⟨hxA, hyA⟩, rfl⟩
      have hIU := Finset.card_inter_add_card_union A (A.image (fun x => x * c))
      have hImCard : (A.image (fun x => x * c)).card = A.card :=
        Finset.card_image_of_injective A (mul_left_injective c)
      dsimp only [A2]
      omega
    have hCardB : B2.card + B1.card = 2 * B.card := by
      have hBij : B2.card = (B ∩ B.image (fun y => c * y)).card := by
        refine Finset.card_bij (fun y _ => c * y) ?_ ?_ ?_
        · intro y hy
          have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
          have hcy : c * y ∈ B := (Finset.mem_filter.mp hy).2
          exact Finset.mem_inter.mpr ⟨hcy, Finset.mem_image.mpr ⟨y, hyB, rfl⟩⟩
        · intro y₁ _ y₂ _ h
          exact mul_left_cancel h
        · intro z hz
          obtain ⟨hzB, hzIm⟩ := Finset.mem_inter.mp hz
          obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hzIm
          exact ⟨y, Finset.mem_filter.mpr ⟨hyB, hzB⟩, rfl⟩
      have hIU := Finset.card_inter_add_card_union B (B.image (fun y => c * y))
      have hImCard : (B.image (fun y => c * y)).card = B.card :=
        Finset.card_image_of_injective B (mul_right_injective c)
      dsimp only [B1]
      omega
    have hP1le : (ProdSet A1 B1).card ≤ (ProdSet A B).card := Finset.card_le_card hSubP1
    have hP2le : (ProdSet A2 B2).card ≤ (ProdSet A B).card := Finset.card_le_card hSubP2
    have h1In1 : (1 : G) ∈ ProdSet A1 B1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, hV1.1, 1, hV1.2.1, mul_one 1⟩⟩
    have h1In2 : (1 : G) ∈ ProdSet A2 B2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, hV2.1, 1, hV2.2.1, mul_one 1⟩⟩
    have hP1pos : 0 < (ProdSet A1 B1).card := Finset.card_pos.mpr ⟨1, h1In1⟩
    have hP2pos : 0 < (ProdSet A2 B2).card := Finset.card_pos.mpr ⟨1, h1In2⟩
    have hNot2Bad : (A2, B2) ∈ BadPairs → score (A2, B2) ≤ score (A, B) := by
      intro hm
      rw [hABScoreEq]
      exact hMax (A2, B2) hm
    have hBad1 : (A1, B1) ∈ BadPairs := by
      by_contra hNB1
      have hge1 : A1.card + B1.card - 1 ≤ (ProdSet A1 B1).card := by
        by_contra hlt1
        exact hNB1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV1, Nat.lt_of_not_le hlt1⟩)
      have hBad2 : (A2, B2) ∈ BadPairs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV2, ?_⟩
        change (ProdSet A2 B2).card < A2.card + B2.card - 1
        dsimp only [score] at hScoreGe2
        omega
      have hle2 := hNot2Bad hBad2
      change A2.card + B2.card - (ProdSet A2 B2).card ≤ A.card + B.card - (ProdSet A B).card at hle2
      dsimp only [score] at hScoreGe2
      omega
    have hBad2 : (A2, B2) ∈ BadPairs := by
      by_contra hNB2
      have hge2 : A2.card + B2.card - 1 ≤ (ProdSet A2 B2).card := by
        by_contra hlt2
        exact hNB2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV2, Nat.lt_of_not_le hlt2⟩)
      have hle1 : score (A1, B1) ≤ score (A, B) := by
        rw [hABScoreEq]
        exact hMax (A1, B1) hBad1
      change A1.card + B1.card - (ProdSet A1 B1).card ≤ A.card + B.card - (ProdSet A B).card at hle1
      dsimp only [score] at hScoreGe2
      omega
    have hS1 : score (A1, B1) ≤ score (A, B) := by
      rw [hABScoreEq]
      exact hMax (A1, B1) hBad1
    have hS2 : score (A2, B2) ≤ score (A, B) := by
      rw [hABScoreEq]
      exact hMax (A2, B2) hBad2
    have hS1Eq : score (A1, B1) = score (A, B) := by
      dsimp only [score] at hS1 hS2 ⊢
      omega
    have hA1Max : (A1, B1) ∈ MaxPairs :=
      Finset.mem_filter.mpr ⟨hBad1, hS1Eq.trans hABScoreEq⟩
    have hAmin : A.card ≤ A1.card := hMinA (A1, B1) hA1Max
    have hA1Eq : A1 = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A) hAmin
    have hImSub : A.image (fun x => x * c) ⊆ A := by
      intro y hy
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy
      have hx1 : x ∈ A1 := hA1Eq ▸ hxA
      exact (Finset.mem_filter.mp hx1).2
    have hImCard : (A.image (fun x => x * c)).card = A.card :=
      Finset.card_image_of_injective A (mul_left_injective c)
    have hImEq : A.image (fun x => x * c) = A :=
      Finset.eq_of_subset_of_card_le hImSub hImCard.symm.le
    have h1Im : (1 : G) ∈ A.image (fun x => x * c) := by
      rw [hImEq]
      exact h1A
    obtain ⟨x, hxA, hxc⟩ := Finset.mem_image.mp h1Im
    exact hcNe (hU x hxA c hcB hxc).2
  refine ⟨hPart1, ?_⟩
  intro A k hNoId
  have hPowSub : ∀ n g, g ∈ PowSet (insert (1 : G) A) n → ∃ m ≤ n, g ∈ PowSet A m := by
    intro n
    induction n with
    | zero =>
      intro g hg
      exact ⟨0, le_rfl, hg⟩
    | succ n ih =>
      intro g hg
      have hg' : g ∈ ProdSet (PowSet (insert (1 : G) A) n) (insert (1 : G) A) := by
        simpa [PowSet, Function.iterate_succ_apply'] using hg
      dsimp only [ProdSet] at hg'
      rw [Finset.mem_filter] at hg'
      obtain ⟨a, ha, b, hb, hab⟩ := hg'.2
      obtain ⟨m, hm, ham⟩ := ih a ha
      rcases Finset.mem_insert.mp hb with rfl | hbA
      · rw [mul_one] at hab
        exact ⟨m, Nat.le_succ_of_le hm, hab ▸ ham⟩
      · refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
        rw [show PowSet A (m + 1) = ProdSet (PowSet A m) A from Function.iterate_succ_apply' _ m _]
        dsimp only [ProdSet]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ham, b, hbA, hab⟩
  have h1InPow : ∀ n, (1 : G) ∈ PowSet (insert (1 : G) A) n := by
    intro n
    induction n with
    | zero => exact Finset.mem_singleton_self 1
    | succ n ih =>
      rw [show PowSet (insert (1 : G) A) (n + 1) =
        ProdSet (PowSet (insert (1 : G) A) n) (insert (1 : G) A) from
          Function.iterate_succ_apply' _ n _]
      dsimp only [ProdSet]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, 1, ih, 1, Finset.mem_insert_self 1 A, mul_one 1⟩
  induction k with
  | zero => simp [PowSet]
  | succ k ih =>
    have hNoId' : ∀ m, 1 ≤ m → m ≤ k → (1 : G) ∉ PowSet A m :=
      fun m hm1 hmk => hNoId m hm1 (Nat.le_succ_of_le hmk)
    have ihk := ih hNoId'
    have h1NotA : (1 : G) ∉ A := by
      have h1Pow := hNoId 1 le_rfl (Nat.succ_pos k)
      intro h1A
      apply h1Pow
      rw [show PowSet A 1 = ProdSet (PowSet A 0) A from Function.iterate_succ_apply' _ 0 _]
      dsimp only [ProdSet]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, 1, Finset.mem_singleton_self 1, 1, h1A, mul_one 1⟩
    have hInsCard : (insert (1 : G) A).card = A.card + 1 :=
      Finset.card_insert_of_notMem h1NotA
    have hU : ∀ a ∈ PowSet (insert (1 : G) A) k, ∀ b ∈ insert (1 : G) A,
        a * b = (1 : G) → a = (1 : G) ∧ b = (1 : G) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp hb with rfl | hbA
      · rw [mul_one] at hab
        exact ⟨hab, rfl⟩
      · obtain ⟨m, hm, ham⟩ := hPowSub k a ha
        have h1m : (1 : G) ∈ PowSet A (m + 1) := by
          rw [show PowSet A (m + 1) = ProdSet (PowSet A m) A from Function.iterate_succ_apply' _ m _]
          dsimp only [ProdSet]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ham, b, hbA, hab⟩
        exact (hNoId (m + 1) (Nat.succ_pos m) (Nat.succ_le_succ hm) h1m).elim
    have hStep := hPart1 (PowSet (insert (1 : G) A) k) (insert (1 : G) A)
      (h1InPow k) (Finset.mem_insert_self 1 A) hU
    rw [hInsCard] at hStep
    have hPowSucc : PowSet (insert (1 : G) A) (k + 1) =
        ProdSet (PowSet (insert (1 : G) A) k) (insert (1 : G) A) := by
      dsimp only [PowSet]
      exact Function.iterate_succ_apply' _ k _
    rw [hPowSucc, Nat.succ_mul]
    omega