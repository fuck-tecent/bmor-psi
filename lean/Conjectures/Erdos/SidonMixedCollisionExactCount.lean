import Mathlib

theorem Conjectures.Erdos.SidonMixedCollisionExactCount : (by
  classical
  exact
    let sid := fun S : Finset ℕ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
        b - a = d - c → a = c ∧ b = d
    let D := fun S : Finset ℕ =>
      (S ×ˢ S).filter (fun p => p.1 < p.2) |>.image (fun p => p.2 - p.1)
    ∀ A B : Finset ℕ, sid A → sid B → (∀ a ∈ A, ∀ b ∈ B, a < b) →
    let mult := fun t : ℕ => ((A ×ˢ B).filter (fun p => p.2 - p.1 = t)).card
    let E := ∑ t ∈ Finset.range (B.sup id + 1), Nat.choose (mult t) 2
    E = (D A ∩ D B).card) := by
  classical
  intro sid D A B hA hB hAB mult E
  let S : ℕ → Finset (ℕ × ℕ) := fun t => (A ×ˢ B).filter (fun p => p.2 - p.1 = t)
  let P_t : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun t =>
    (S t ×ˢ S t).filter (fun q => q.1.1 < q.2.1)
  let P : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun q => q.1.1 < q.2.1 ∧ q.1.2 - q.1.1 = q.2.2 - q.2.1)
  have hchoose : ∀ t : ℕ, Nat.choose (mult t) 2 = (P_t t).card := by
    intro t
    have hinj : ∀ p₁ ∈ S t, ∀ p₂ ∈ S t, p₁.1 = p₂.1 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only [S, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have h1 : a₁ < b₁ := hAB a₁ hp₁.1.1 b₁ hp₁.1.2
      have h2 : a₂ < b₂ := hAB a₂ hp₂.1.1 b₂ hp₂.1.2
      simp only at heq
      subst heq
      have hb : b₁ = b₂ := by omega
      subst hb
      rfl
    let L := (S t ×ˢ S t).filter (fun q => q.1.1 < q.2.1)
    let R := (S t ×ˢ S t).filter (fun q => q.2.1 < q.1.1)
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro q hqL hqR
      simp only [L, R, Finset.mem_filter] at hqL hqR
      omega
    have hLR : L.card = R.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro q hq
        simp only [L, R, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
      · intro q₁ _ q₂ _ h
        rcases q₁ with ⟨x₁, y₁⟩
        rcases q₂ with ⟨x₂, y₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro q hq
        refine ⟨(q.2, q.1), ?_, ?_⟩
        · simp only [L, R, Finset.mem_filter, Finset.mem_product] at hq ⊢
          exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
        · rcases q with ⟨x, y⟩; rfl
    have hunion : L ∪ R = (S t).offDiag := by
      ext q
      simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hlt⟩)
        · exact ⟨h1, h2, fun heq => by rw [heq] at hlt; omega⟩
        · exact ⟨h1, h2, fun heq => by rw [heq] at hlt; omega⟩
      · rintro ⟨h1, h2, hne⟩
        rcases lt_trichotomy q.1.1 q.2.1 with hlt | heq | hgt
        · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
        · exact absurd (hinj q.1 h1 q.2 h2 heq) hne
        · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
    have hoff : (S t).offDiag.card = (S t).card * ((S t).card - 1) := by
      rw [Finset.offDiag_card]
      cases h : (S t).card with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
        rw [hmul, Nat.add_sub_cancel]
    have h2 : 2 * L.card = (S t).card * ((S t).card - 1) := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, hoff, ← hLR] at hc
      omega
    have hch : 2 * Nat.choose (S t).card 2 = (S t).card * ((S t).card - 1) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (S t).card * ((S t).card - 1) := Nat.even_mul_pred_self (S t).card |>.two_dvd
      omega
    change Nat.choose (S t).card 2 = L.card
    omega
  have hE_eq : E = P.card := by
    dsimp only [E]
    simp_rw [hchoose]
    have hdisj : Set.PairwiseDisjoint (Finset.range (B.sup id + 1) : Set ℕ) P_t := by
      intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      simp only [P_t, S, Finset.mem_filter, Finset.mem_product] at hq1 hq2
      exact hne (hq1.1.1.2.symm.trans hq2.1.1.2)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_range, P_t, P, S, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨t, _, ⟨⟨⟨h1, ht1⟩, ⟨h2, ht2⟩⟩, hlt⟩⟩
      exact ⟨⟨h1, h2⟩, hlt, ht1.trans ht2.symm⟩
    · rintro ⟨⟨h1, h2⟩, hlt, heq⟩
      refine ⟨q.1.2 - q.1.1, ?_, ⟨⟨⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩, hlt⟩⟩
      have hb_le : q.1.2 ≤ B.sup id := Finset.le_sup (f := id) h1.2
      omega
  rw [hE_eq]
  refine Finset.card_bij (fun q _ => q.2.1 - q.1.1) ?_ ?_ ?_
  · intro q hq
    rcases q with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, hlt, hdiff⟩
    have hab1 : a₁ < b₁ := hAB a₁ ha₁ b₁ hb₁
    have hab2 : a₂ < b₂ := hAB a₂ ha₂ b₂ hb₂
    have hblt : b₁ < b₂ := by omega
    have hbeq : b₂ - b₁ = a₂ - a₁ := by omega
    rw [Finset.mem_inter]
    constructor
    · simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      exact ⟨(a₁, a₂), ⟨⟨ha₁, ha₂⟩, hlt⟩, rfl⟩
    · simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      exact ⟨(b₁, b₂), ⟨⟨hb₁, hb₂⟩, hblt⟩, hbeq⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    rcases q₂ with ⟨⟨c₁, d₁⟩, ⟨c₂, d₂⟩⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
    rcases hq₁ with ⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, hlt1, hdiff1⟩
    rcases hq₂ with ⟨⟨⟨hc₁, hd₁⟩, ⟨hc₂, hd₂⟩⟩, hlt2, hdiff2⟩
    simp only at heq
    have ha_eq := hA a₁ ha₁ a₂ ha₂ c₁ hc₁ c₂ hc₂ hlt1 hlt2 heq
    have hab1 : a₁ < b₁ := hAB a₁ ha₁ b₁ hb₁
    have hab2 : a₂ < b₂ := hAB a₂ ha₂ b₂ hb₂
    have hcd1 : c₁ < d₁ := hAB c₁ hc₁ d₁ hd₁
    have hcd2 : c₂ < d₂ := hAB c₂ hc₂ d₂ hd₂
    have hblt1 : b₁ < b₂ := by omega
    have hdlt2 : d₁ < d₂ := by omega
    have hbd_eq : b₂ - b₁ = d₂ - d₁ := by omega
    have hb_eq := hB b₁ hb₁ b₂ hb₂ d₁ hd₁ d₂ hd₂ hblt1 hdlt2 hbd_eq
    rcases ha_eq with ⟨rfl, rfl⟩
    rcases hb_eq with ⟨rfl, rfl⟩
    rfl
  · intro d hd
    rw [Finset.mem_inter] at hd
    rcases hd with ⟨hdA, hdB⟩
    simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hdA hdB
    rcases hdA with ⟨⟨a₁, a₂⟩, ⟨⟨ha₁, ha₂⟩, halt⟩, rfl⟩
    rcases hdB with ⟨⟨b₁, b₂⟩, ⟨⟨hb₁, hb₂⟩, hblt⟩, hbeq⟩
    have hab1 : a₁ < b₁ := hAB a₁ ha₁ b₁ hb₁
    have hab2 : a₂ < b₂ := hAB a₂ ha₂ b₂ hb₂
    refine ⟨((a₁, b₁), (a₂, b₂)), ?_, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, halt, by omega⟩
