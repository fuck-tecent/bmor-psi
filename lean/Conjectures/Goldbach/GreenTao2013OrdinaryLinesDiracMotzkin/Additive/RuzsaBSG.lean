import Mathlib

namespace Conjectures.Goldbach.GreenTao2013.Additive

open scoped Pointwise

section Ruzsa

private lemma image₂_sub_eq_sub {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    Finset.image₂ (· - ·) A B = A - B := by
  ext x; simp [Finset.mem_image₂, Finset.mem_sub]

theorem ruzsa_triangle_inequality {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U V W : Finset G) :
    U.card * (Finset.image₂ (· - ·) V W).card ≤
      (Finset.image₂ (· - ·) U V).card * (Finset.image₂ (· - ·) U W).card := by
  rw [image₂_sub_eq_sub, image₂_sub_eq_sub, image₂_sub_eq_sub]
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub V U W
  have hcomm : ∀ A B : Finset G, (A - B).card = (B - A).card := fun A B => by
    refine Finset.card_bij (fun x _ => -x) ?_ (fun _ _ _ _ h => neg_injective h) ?_
    · intro x hx; obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
      exact Finset.mem_sub.mpr ⟨b, hb, a, ha, by abel⟩
    · intro y hy; obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_sub.mp hy
      exact ⟨a - b, Finset.sub_mem_sub ha hb, by abel⟩
  rw [hcomm V U, hcomm W U, mul_comm] at h; exact h

end Ruzsa

section BSG

theorem bsg_subset_diff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {Γ : Finset (G × G)} {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ)
    (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : δ * (n : ℝ) ^ 2 ≤ Γ.card)
    (hS : (Γ.image (fun x => x.1 + x.2)).card ≤ n) :
    ∃ A' ⊆ A,
      (1 / 4 : ℝ) * δ * n ≤ A'.card ∧
      ((Finset.image₂ (· - ·) A' A').card : ℝ) ≤ 1024 * δ⁻¹ ^ 5 * n := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Nb : G → Finset G := fun b => A.filter (fun a => (a, b) ∈ Γ)
  let Na : G → Finset G := fun a => B.filter (fun b => (a, b) ∈ Γ)
  have hsum_Nb : ∑ b ∈ B, (Nb b).card = Γ.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Nb, Finset.mem_filter] at hp; exact hp.2.2
    · rintro ⟨b1, a1⟩ _ ⟨b2, a2⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro x hx; have hxAB := Finset.mem_product.mp (hΓ hx)
      exact ⟨⟨x.2, x.1⟩, by simp [Nb, hxAB.1, hxAB.2, hx], rfl⟩
  have hcs : δ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ b ∈ B, ((Nb b).card : ℝ) ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := B) (f := fun b => ((Nb b).card : ℝ))
    have hcast : (∑ b ∈ B, ((Nb b).card : ℝ)) = (Γ.card : ℝ) := by exact_mod_cast hsum_Nb
    rw [hcast] at hsq
    have h2 : δ ^ 2 * (n : ℝ) ^ 4 ≤ (Γ.card : ℝ) ^ 2 := by
      have : 0 ≤ δ * (n : ℝ) ^ 2 := by positivity
      nlinarith
    have hBn : (B.card : ℝ) ≤ n := Nat.cast_le.mpr hB
    have hsum_nn : 0 ≤ ∑ b ∈ B, ((Nb b).card : ℝ) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h3 : δ ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) * ∑ b ∈ B, ((Nb b).card : ℝ) ^ 2 :=
      le_trans h2 (le_trans hsq (mul_le_mul_of_nonneg_right hBn hsum_nn))
    nlinarith
  let ε : ℝ := δ ^ 2 / 16
  let bad : Finset (G × G) :=
    (A ×ˢ A).filter (fun p => ((Na p.1 ∩ Na p.2).card : ℝ) < ε * n)
  let Y : G → ℕ := fun b => ((Nb b ×ˢ Nb b) ∩ bad).card
  have hsum_Y : ∑ b ∈ B, Y b = ∑ p ∈ bad, (Na p.1 ∩ Na p.2).card := by
    simp only [Y]; rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_inter, Finset.mem_product, Nb, Na,
        Finset.mem_filter] at hx ⊢
      exact ⟨hx.2.2, ⟨hx.1, hx.2.1.1.2⟩, ⟨hx.1, hx.2.1.2.2⟩⟩
    · rintro ⟨b1, p1⟩ _ ⟨b2, p2⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_inter, Na, Finset.mem_filter] at hy
      have hybad := hy.1
      simp only [bad, Finset.mem_filter, Finset.mem_product] at hybad
      refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_inter, Finset.mem_product, Nb, Finset.mem_filter]
      exact ⟨hy.2.1.1, ⟨⟨hybad.1.1, hy.2.1.2⟩, ⟨hybad.1.2, hy.2.2.2⟩⟩, hy.1⟩
  have hY_ub : (∑ b ∈ B, (Y b : ℝ)) ≤ ε * (n : ℝ) ^ 3 := by
    have hcast : (∑ b ∈ B, (Y b : ℝ)) = ∑ p ∈ bad, ((Na p.1 ∩ Na p.2).card : ℝ) := by
      exact_mod_cast hsum_Y
    rw [hcast]
    have h1 : ∑ p ∈ bad, ((Na p.1 ∩ Na p.2).card : ℝ) ≤ (bad.card : ℝ) * (ε * n) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun p hp => le_of_lt (Finset.mem_filter.mp hp).2)
    have hbad_le : (bad.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hsub : bad.card ≤ (A ×ˢ A).card := Finset.card_le_card (Finset.filter_subset _ (A ×ˢ A))
      rw [Finset.card_product] at hsub
      have hAn : (A.card : ℝ) ≤ n := Nat.cast_le.mpr hA
      have hsub' : (bad.card : ℝ) ≤ (A.card : ℝ) * A.card := by exact_mod_cast hsub
      nlinarith
    have hεn : 0 ≤ ε * n := by positivity
    nlinarith
  have hcomb : (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ) ^ 3 ≤
      ∑ b ∈ B, (((Nb b).card : ℝ) ^ 2 - 8 * (Y b : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have : 8 * (ε * (n : ℝ) ^ 3) = (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ) ^ 3 := by simp only [ε]; ring
    linarith
  have hBne : B.Nonempty := by
    by_contra hBe; rw [Finset.not_nonempty_iff_eq_empty] at hBe
    rw [hBe, Finset.sum_empty] at hcomb
    have : 0 < (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ) ^ 3 := by positivity
    linarith
  have hex_b0 : ∃ b0 ∈ B,
      (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ) ^ 2 ≤ ((Nb b0).card : ℝ) ^ 2 - 8 * (Y b0 : ℝ) := by
    by_contra hno; push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty hBne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hBn : (B.card : ℝ) ≤ n := Nat.cast_le.mpr hB
    have hnn : 0 ≤ (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ) ^ 2 := by positivity
    nlinarith
  obtain ⟨b0, _, hb0_ineq⟩ := hex_b0
  let A0 : Finset G := Nb b0
  have hA0_sub : A0 ⊆ A := Finset.filter_subset _ _
  have hA0_card : (1 / 2 : ℝ) * δ * n ≤ A0.card := by
    have hY0 : 0 ≤ (Y b0 : ℝ) := Nat.cast_nonneg _
    have hsq : ((1 / 2 : ℝ) * δ * n) ^ 2 ≤ (A0.card : ℝ) ^ 2 := by
      have : ((1 / 2 : ℝ) * δ * n) ^ 2 = (1 / 4 : ℝ) * δ ^ 2 * (n : ℝ) ^ 2 := by ring
      nlinarith
    nlinarith [sq_nonneg ((A0.card : ℝ) - (1 / 2 : ℝ) * δ * n)]
  have hY0_le : 8 * (Y b0 : ℝ) ≤ (A0.card : ℝ) ^ 2 := by
    have : 0 ≤ (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ) ^ 2 := by positivity
    linarith
  let badDeg : G → ℕ := fun a => (A0.filter (fun a' => (a, a') ∈ bad)).card
  let A' : Finset G := A0.filter (fun a => 4 * badDeg a ≤ A0.card)
  have hsum_badDeg : ∑ a ∈ A0, badDeg a = Y b0 := by
    simp only [badDeg, Y, A0]; rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_inter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
    · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)
    · intro x hx; simp only [Finset.mem_inter, Finset.mem_product] at hx
      exact ⟨⟨x.1, x.2⟩, by simp [hx.1.1, hx.1.2, hx.2], rfl⟩
  have hA'_card_nat : A0.card ≤ 2 * A'.card := by
    have hA0_pos : 0 < A0.card := by
      have : (0 : ℝ) < A0.card := lt_of_lt_of_le (by positivity) hA0_card
      exact_mod_cast this
    have h1 : (A0 \ A').card * A0.card ≤ ∑ a ∈ A0 \ A', 4 * badDeg a := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun a ha => ?_)
      simp only [Finset.mem_sdiff, A', Finset.mem_filter] at ha
      have : ¬ (4 * badDeg a ≤ A0.card) := fun h => ha.2 ⟨ha.1, h⟩
      omega
    have h2 : ∑ a ∈ A0 \ A', 4 * badDeg a ≤ 4 * Y b0 := by
      rw [← Finset.mul_sum, ← hsum_badDeg]
      exact Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
    have hY0_nat : 8 * Y b0 ≤ A0.card * A0.card := by
      have : ((8 * Y b0 : ℕ) : ℝ) ≤ ((A0.card * A0.card : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h3 : 2 * (A0 \ A').card * A0.card ≤ A0.card * A0.card := by
      calc 2 * (A0 \ A').card * A0.card = 2 * ((A0 \ A').card * A0.card) := by ring
        _ ≤ 2 * (4 * Y b0) := Nat.mul_le_mul_left 2 (le_trans h1 h2)
        _ = 8 * Y b0 := by ring
        _ ≤ A0.card * A0.card := hY0_nat
    have h4 : 2 * (A0 \ A').card ≤ A0.card := Nat.le_of_mul_le_mul_right h3 hA0_pos
    have h5 : (A0 \ A').card + A'.card = A0.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A0)
    omega
  have hA'_card : (1 / 4 : ℝ) * δ * n ≤ A'.card := by
    have : (A0.card : ℝ) ≤ 2 * (A'.card : ℝ) := by exact_mod_cast hA'_card_nat
    linarith
  let S : Finset G := Γ.image (fun x => x.1 + x.2)
  let D : Finset G := Finset.image₂ (· - ·) A' A'
  have hfiber : ∀ d ∈ D,
      ∃ F : Finset ((G × G) × (G × G)),
        F ⊆ (S ×ˢ S) ×ˢ (S ×ˢ S) ∧
        (∀ q ∈ F, q.1.1 - q.1.2 + q.2.1 - q.2.2 = d) ∧
        (1 / 1024 : ℝ) * δ ^ 5 * (n : ℝ) ^ 3 ≤ F.card := by
    intro d hd
    obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Finset.mem_image₂.mp hd
    have ha1_0 : a1 ∈ A0 := (Finset.mem_filter.mp ha1).1
    have ha2_0 : a2 ∈ A0 := (Finset.mem_filter.mp ha2).1
    have hdeg1 : 4 * badDeg a1 ≤ A0.card := (Finset.mem_filter.mp ha1).2
    have hdeg2 : 4 * badDeg a2 ≤ A0.card := (Finset.mem_filter.mp ha2).2
    let G12 : Finset G := A0.filter (fun a3 => (a1, a3) ∉ bad ∧ (a2, a3) ∉ bad)
    have hG12_card : A0.card ≤ 2 * G12.card := by
      have hsub : A0 \ G12 ⊆
          (A0.filter (fun a3 => (a1, a3) ∈ bad)) ∪ (A0.filter (fun a3 => (a2, a3) ∈ bad)) := by
        intro a3 ha3
        simp only [Finset.mem_sdiff, G12, Finset.mem_filter, Finset.mem_union] at ha3 ⊢
        by_cases h1 : (a1, a3) ∈ bad
        · exact Or.inl ⟨ha3.1, h1⟩
        · exact Or.inr ⟨ha3.1, by tauto⟩
      have hle : (A0 \ G12).card ≤ badDeg a1 + badDeg a2 :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hsum : (A0 \ G12).card + G12.card = A0.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A0)
      omega
    let T : Finset (Σ _a3 : G, G × G) :=
      G12.sigma (fun a3 => (Na a1 ∩ Na a3) ×ˢ (Na a3 ∩ Na a2))
    let φ : (Σ _a3 : G, G × G) → (G × G) × (G × G) :=
      fun t => ((a1 + t.2.1, t.1 + t.2.1), (t.1 + t.2.2, a2 + t.2.2))
    refine ⟨T.image φ, ?_, ?_, ?_⟩
    · intro q hq; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
      simp only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_inter, Na,
        Finset.mem_filter] at ht
      exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(a1, t.2.1), ht.2.1.1.2, rfl⟩,
          Finset.mem_image.mpr ⟨(t.1, t.2.1), ht.2.1.2.2, rfl⟩⟩,
         Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(t.1, t.2.2), ht.2.2.1.2, rfl⟩,
          Finset.mem_image.mpr ⟨(a2, t.2.2), ht.2.2.2.2, rfl⟩⟩⟩
    · intro q hq; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq; simp only [φ]; abel
    · have hinj : Set.InjOn φ T := by
        rintro ⟨x1, b11, b12⟩ _ ⟨x2, b21, b22⟩ _ h
        simp only [φ, Prod.mk.injEq] at h
        have hb1 : b11 = b21 := add_left_cancel h.1.1
        have hx : x1 = x2 := by rw [← hb1] at h; exact add_right_cancel h.1.2
        have hb2 : b12 = b22 := add_left_cancel h.2.2
        subst hb1; subst hx; subst hb2; rfl
      rw [Finset.card_image_of_injOn hinj]
      have hTsum : (T.card : ℝ) =
          ∑ a3 ∈ G12, ((Na a1 ∩ Na a3).card : ℝ) * ((Na a3 ∩ Na a2).card : ℝ) := by
        simp only [T, Finset.card_sigma, Finset.card_product]; push_cast; rfl
      rw [hTsum]
      have hterm : ∀ a3 ∈ G12, (ε * n) ^ 2 ≤
          ((Na a1 ∩ Na a3).card : ℝ) * ((Na a3 ∩ Na a2).card : ℝ) := by
        intro a3 ha3; simp only [G12, Finset.mem_filter] at ha3
        have h13 : ε * n ≤ ((Na a1 ∩ Na a3).card : ℝ) := by
          by_contra hlt; push Not at hlt
          exact ha3.2.1 (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hA0_sub ha1_0, hA0_sub ha3.1⟩, hlt⟩)
        have h32 : ε * n ≤ ((Na a3 ∩ Na a2).card : ℝ) := by
          rw [Finset.inter_comm]; by_contra hlt; push Not at hlt
          exact ha3.2.2 (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hA0_sub ha2_0, hA0_sub ha3.1⟩, hlt⟩)
        have : 0 ≤ ε * n := by positivity
        nlinarith
      have hsum_ge : (G12.card : ℝ) * (ε * n) ^ 2 ≤
          ∑ a3 ∈ G12, ((Na a1 ∩ Na a3).card : ℝ) * ((Na a3 ∩ Na a2).card : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
      have hG12_r : (1 / 4 : ℝ) * δ * n ≤ G12.card := by
        have : (A0.card : ℝ) ≤ 2 * (G12.card : ℝ) := by exact_mod_cast hG12_card
        linarith
      have hval : (1 / 4 : ℝ) * δ * n * (ε * n) ^ 2 = (1 / 1024 : ℝ) * δ ^ 5 * (n : ℝ) ^ 3 := by
        simp only [ε]; ring
      nlinarith [mul_le_mul_of_nonneg_right hG12_r (sq_nonneg (ε * n))]
  choose F hFsub hFeq hFcard using hfiber
  let F' : G → Finset ((G × G) × (G × G)) := fun d => if hd : d ∈ D then F d hd else ∅
  have hdisj : Set.PairwiseDisjoint (D : Set G) F' := by
    intro d1 hd1 d2 hd2 hne; simp only [Function.onFun, F']; rw [Finset.disjoint_left]
    intro q hq1 hq2; simp only [Finset.mem_coe] at hd1 hd2
    simp only [hd1, ↓reduceDIte] at hq1; simp only [hd2, ↓reduceDIte] at hq2
    exact hne ((hFeq d1 hd1 q hq1).symm.trans (hFeq d2 hd2 q hq2))
  have hbi_sub : D.biUnion F' ⊆ (S ×ˢ S) ×ˢ (S ×ˢ S) := by
    intro q hq; obtain ⟨d, hd, hqd⟩ := Finset.mem_biUnion.mp hq
    simp only [F', hd, ↓reduceDIte] at hqd; exact hFsub d hd hqd
  have hbi_card : (D.card : ℝ) * ((1 / 1024 : ℝ) * δ ^ 5 * (n : ℝ) ^ 3) ≤ (n : ℝ) ^ 4 := by
    have h1 := Finset.card_le_card hbi_sub
    rw [Finset.card_biUnion hdisj] at h1
    have hS4 : (((S ×ˢ S) ×ˢ (S ×ˢ S)).card : ℝ) ≤ (n : ℝ) ^ 4 := by
      simp only [Finset.card_product]; push_cast
      have hSn : (S.card : ℝ) ≤ n := Nat.cast_le.mpr hS
      have hSnn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      have h2 : (S.card : ℝ) * S.card ≤ (n : ℝ) * n := by nlinarith
      nlinarith
    have hsum_le : (∑ d ∈ D, ((F' d).card : ℝ)) ≤ (n : ℝ) ^ 4 :=
      le_trans (by exact_mod_cast h1) hS4
    have hsum_ge : (D.card : ℝ) * ((1 / 1024 : ℝ) * δ ^ 5 * (n : ℝ) ^ 3) ≤
        ∑ d ∈ D, ((F' d).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun d hd => by simp only [F', hd, ↓reduceDIte]; exact hFcard d hd)
    exact le_trans hsum_ge hsum_le
  have hD_ub : (D.card : ℝ) ≤ 1024 * δ⁻¹ ^ 5 * n := by
    have hpos : (0 : ℝ) < (1 / 1024 : ℝ) * δ ^ 5 * (n : ℝ) ^ 3 := by positivity
    have hne : δ ≠ 0 := ne_of_gt hδ
    have hsimp : (1024 * δ⁻¹ ^ 5 * n) * ((1 / 1024 : ℝ) * δ ^ 5 * (n : ℝ) ^ 3) = (n : ℝ) ^ 4 := by
      field_simp
    exact le_of_mul_le_mul_right (by rw [hsimp]; exact hbi_card) hpos
  exact ⟨A', Finset.Subset.trans (Finset.filter_subset _ _) hA0_sub, hA'_card, hD_ub⟩

theorem balog_szemeredi_gowers {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {Γ : Finset (G × G)} {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ)
    (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : δ * (n : ℝ) ^ 2 ≤ Γ.card)
    (hS : (Γ.image (fun x => x.1 + x.2)).card ≤ n) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (1 / 4 : ℝ) * δ * n ≤ A'.card ∧
      (1 / 4 : ℝ) * δ * n ≤ B'.card ∧
      ((Finset.image₂ (· - ·) A' A').card : ℝ) ≤ 1024 * δ⁻¹ ^ 5 * n ∧
      ((Finset.image₂ (· - ·) B' B').card : ℝ) ≤ 1024 * δ⁻¹ ^ 5 * n := by
  obtain ⟨A', hA'sub, hA'card, hA'diff⟩ := bsg_subset_diff hn hδ hA hB hΓ hΓcard hS
  let Γ' : Finset (G × G) := Γ.image Prod.swap
  have hΓ'sub : Γ' ⊆ B ×ˢ A := by
    intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpAB := Finset.mem_product.mp (hΓ hp)
    exact Finset.mem_product.mpr ⟨hpAB.2, hpAB.1⟩
  have hΓ'card : δ * (n : ℝ) ^ 2 ≤ Γ'.card := by
    rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact hΓcard
  have hS' : (Γ'.image (fun x => x.1 + x.2)).card ≤ n := by
    have heq : Γ'.image (fun x => x.1 + x.2) = Γ.image (fun x => x.1 + x.2) := by
      simp only [Γ', Finset.image_image]
      congr 1; funext x; exact add_comm x.2 x.1
    rw [heq]; exact hS
  obtain ⟨B', hB'sub, hB'card, hB'diff⟩ := bsg_subset_diff hn hδ hB hA hΓ'sub hΓ'card hS'
  exact ⟨A', hA'sub, B', hB'sub, hA'card, hB'card, hA'diff, hB'diff⟩

theorem balog_szemeredi_gowers_cor {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {Γ : Finset (G × G)} {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ)
    (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : δ * (n : ℝ) ^ 2 ≤ Γ.card)
    (hS : (Γ.image (fun x => x.1 + x.2)).card ≤ n) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (1 / 4 : ℝ) * δ ^ 2 * n ≤ A'.card ∧
      (1 / 4 : ℝ) * δ ^ 2 * n ≤ B'.card ∧
      ((Finset.image₂ (· - ·) A' A').card : ℝ) ≤ 1024 * δ⁻¹ ^ 11 * n ∧
      ((Finset.image₂ (· - ·) B' B').card : ℝ) ≤ 1024 * δ⁻¹ ^ 11 * n := by
  have hδ1 : δ ≤ 1 := by
    have hΓle : Γ.card ≤ n * n :=
      le_trans (Finset.card_le_card hΓ) (by rw [Finset.card_product]; exact Nat.mul_le_mul hA hB)
    have hΓle' : (Γ.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (Γ.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr hΓle
      push_cast at this; linarith
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith
  obtain ⟨A', hA'sub, B', hB'sub, hA'card, hB'card, hA'diff, hB'diff⟩ :=
    balog_szemeredi_gowers hn hδ hA hB hΓ hΓcard hS
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hinv1 : (1 : ℝ) ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hpow : δ⁻¹ ^ 5 ≤ δ⁻¹ ^ 11 := pow_le_pow_right₀ hinv1 (by norm_num)
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨A', hA'sub, B', hB'sub, by nlinarith, by nlinarith,
    le_trans hA'diff (by nlinarith), le_trans hB'diff (by nlinarith)⟩

end BSG

end Conjectures.Goldbach.GreenTao2013.Additive
