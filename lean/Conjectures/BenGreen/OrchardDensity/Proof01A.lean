import Conjectures.BenGreen.OrchardDensity.GeomCompat

noncomputable section
namespace MvPolynomial
abbrev coeffLegacy {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) (p : MvPolynomial σ R) : R := p.coeff m
end MvPolynomial
section
namespace Erdos211
open EuclideanGeometry Filter
open scoped Classical in
noncomputable def determinedLines (s : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]
theorem mem_determinedLines {s : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    L ∈ determinedLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLines, Finset.mem_image, Finset.mem_offDiag]
  aesop
theorem isLine_pair {a b : (EuclideanSpace ℝ (Fin 2))} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)
theorem line_pair_eq {a b : (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm
theorem isLine_of_mem_determinedLines {s : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ determinedLines s) : IsLine L := by
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_determinedLines.mp hL
  exact isLine_pair hab
theorem determinedLines_eq {s : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    L ∈ determinedLines s ↔ IsLine L ∧ 2 ≤ ((s : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard := by
  classical
  have hcard : ((s : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard =
      (s.filter fun p => p ∈ L).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hcard]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab, heq⟩ := mem_determinedLines.mp h
    refine ⟨isLine_of_mem_determinedLines h, ?_⟩
    apply Nat.succ_le_iff.mpr
    apply Finset.one_lt_card.mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, heq ▸ left_mem_affineSpan_pair ℝ a b⟩,
      b, Finset.mem_filter.mpr ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ a b⟩, hab⟩
  · rintro ⟨hL, hcard⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hcard)
    exact mem_determinedLines.mpr ⟨a, (Finset.mem_filter.mp ha).1,
      b, (Finset.mem_filter.mp hb).1,
      hab, line_pair_eq hL (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab⟩
end Erdos211
open EuclideanGeometry
namespace Erdos1069
def richLines (s : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {L | IsLine L ∧ k ≤ ((s : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard}
theorem richLines_finite (s : Finset (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 ≤ k) : (richLines s k).Finite := by
  refine (Erdos211.determinedLines s).finite_toSet.subset ?_
  rintro L ⟨hL, hcard⟩
  exact Finset.mem_coe.2 (Erdos211.determinedLines_eq.2 ⟨hL, hk.trans hcard⟩)
abbrev Goal : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (s : Finset (EuclideanSpace ℝ (Fin 2))), s.card = n → 2 ≤ k →
      (k : ℝ) ≤ Real.sqrt n →
        ((richLines s k).ncard : ℝ) ≤ C * (n : ℝ) ^ 2 / (k : ℝ) ^ 3
end Erdos1069
open scoped Finset
namespace Green69
abbrev Goal : Prop :=
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
      δ * (#A : ℝ) ^ 2 ≤ numPairsWithThird A → ∃ S ⊆ A, c * #A ≤ #S ∧ OnCubic S
end Green69
namespace Erdos101
open EuclideanGeometry Filter Asymptotics
noncomputable def numLinesWithFourPointMax (n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor 4 S).ncard)| (S : Set (EuclideanSpace ℝ (Fin 2)))
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}
abbrev Goal : Prop := (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)
end Erdos101
end
section
namespace OMA.R_Green69_green_69_R1
open scoped Finset
open Green69
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 2 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (#A : ℝ) ^ 2 ≤ numPairsWithThird A → ∃ S ⊆ A, c * #A ≤ #S ∧ OnCubic S
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (#A : ℝ) ^ 2 ≤ numPairsWithThird A → ∃ S ⊆ A, c * #A ≤ #S ∧ OnCubic S
theorem main : H1 → H2 → Green69.Goal := by
  intro h1 h2 k
  by_cases hk : k ≤ 2
  · exact h1 k hk
  · exact h2 k (by omega)
end OMA.R_Green69_green_69_R1
end
section
open Green69
open scoped Finset Classical
theorem OMA.CaseTwoSolution : OMA.R_Green69_green_69_R1.H1 := by
  intro k hk δ hδ
  refine ⟨1, by norm_num, ?_⟩
  intro A hline hpairs
  have hnone : numPairsWithThird A = 0 := by
    unfold numPairsWithThird
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hne, z, hzA, hz1, hz2, hzline⟩
    have h1 : p.1 ∈ A := (Finset.mem_product.mp hp).1
    have h2 : p.2 ∈ A := (Finset.mem_product.mp hp).2
    let S : Finset (ℝ × ℝ) := {p.1, p.2, z}
    have hcardS : #S = 3 :=
      (Finset.card_eq_three).2 ⟨p.1, p.2, z, hne, hz1.symm, hz2.symm, rfl⟩
    have hsub : S ⊆ A := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact hzA
    have hcol : Collinear ℝ (S : Set (ℝ × ℝ)) := by
      have hset : Collinear ℝ ({z, p.1, p.2} : Set (ℝ × ℝ)) :=
        collinear_insert_of_mem_affineSpan_pair hzline
      have hsame : (S : Set (ℝ × ℝ)) = ({z, p.1, p.2} : Set (ℝ × ℝ)) := by
        ext a
        simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simpa [hsame] using hset
    have hleS : #S ≤ k := hline S hsub hcol
    omega
  have hsq : (#A : ℝ) ^ 2 = 0 := by
    have hle : δ * (#A : ℝ) ^ 2 ≤ (0 : ℝ) := by
      simpa [hnone] using hpairs
    nlinarith [sq_nonneg (#A : ℝ)]
  have hcard : #A = 0 := by
    have : (#A : ℝ) = 0 := sq_eq_zero_iff.mp hsq
    exact_mod_cast this
  refine ⟨∅, Finset.empty_subset A, ?_, ?_⟩
  · simp [hcard, Finset.card_empty]
  · refine ⟨MvPolynomial.C (1 : ℝ), MvPolynomial.C_ne_zero.mpr one_ne_zero, ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro a ha
      exact (Finset.notMem_empty a ha).elim
end
section
namespace OMA.R_Green69_green_69_R5
open scoped Finset Classical
open Green69
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A : Finset (ℝ × ℝ), Green69.AtMostOnLine k A →
    (Green69.tripleLines A).Finite ∧
    6 * (Green69.tripleLines A).ncard ≤ Green69.numPairsWithThird A ∧
    Green69.numPairsWithThird A ≤ k * (k - 1) * (Green69.tripleLines A).ncard ∧
    ∃ A₁ A₂ A₃ : Finset (ℝ × ℝ), ∃ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      A₁ ⊆ A ∧ A₂ ⊆ A ∧ A₃ ⊆ A ∧
      Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧
      T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) ∧
      2 * (Green69.tripleLines A).ncard ≤ 9 * T.card ∧
      (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) ∧
      (∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) ∧
      (∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) ∧
      (∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂)
def H2 : Prop :=
  ∀ A₁ A₂ A₃ : Finset (ℝ × ℝ), ∀ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
    Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ → T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) →
    (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) →
    (∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) →
    (∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) →
    (∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) →
    let Q₂ := ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)
    let Q₃ := ((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
      p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
      p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧ (p.2.2.1, p.2.2.2, c) ∈ T)
    let Sbb := fun b₁ b₂ => (A₁ ×ˢ A₁).filter (fun a => a.1 ≠ a.2 ∧
      ∃ c ∈ A₃, (a.1, b₁, c) ∈ T ∧ (a.2, b₂, c) ∈ T)
    let W₁ := ∑ b₁ ∈ A₂, ∑ b₂ ∈ A₂, if b₁ ≠ b₂ then (Sbb b₁ b₂).card * ((Sbb b₁ b₂).card - 1) else 0
    let w := fun q => ((A₂ ×ˢ A₂).filter (fun b => b.1 ≠ b.2 ∧ q.1 ∈ Sbb b.1 b.2 ∧ q.2 ∈ Sbb b.1 b.2)).card
    let S₄ := ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)).filter (fun q => q.1 ≠ q.2 ∧ 0 < w q)
    let E := ∑ q ∈ S₄, w q * (w q - 1)
    T.card ^ 2 ≤ A₃.card * (Q₂.card + T.card) ∧
    T.card ^ 3 ≤ A₃.card ^ 2 * (Q₃.card + 3 * A₁.card * T.card) ∧
    Q₂.card ^ 2 ≤ A₂.card ^ 2 * (W₁ + Q₂.card) ∧
    W₁ ^ 2 ≤ S₄.card * (E + W₁) ∧
    ∃ P : MvPolynomial (Fin 12) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 4 ∧
      ∀ p ∈ Q₃, MvPolynomial.eval ![p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2,
        p.2.1.1.1, p.2.1.1.2, p.2.1.2.1, p.2.1.2.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2.1, p.2.2.2.2] P = 0
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ γ c₃ c₄ η : ℝ, 0 < γ → 0 < c₃ → 0 < c₄ → 0 < η →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ A A₁ A₂ A₃ : Finset (ℝ × ℝ),
      ∀ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      N ≤ A.card → Green69.AtMostOnLine k A → A₁ ⊆ A → A₂ ⊆ A → A₃ ⊆ A →
      Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ → T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) →
      γ * (A.card : ℝ) ^ 2 ≤ T.card → (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) →
      (∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) →
      (∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) →
      (∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) →
      let Q₃ := ((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
        p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
        p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
        ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧ (p.2.2.1, p.2.2.2, c) ∈ T)
      let Sbb := fun b₁ b₂ => (A₁ ×ˢ A₁).filter (fun a => a.1 ≠ a.2 ∧
        ∃ c ∈ A₃, (a.1, b₁, c) ∈ T ∧ (a.2, b₂, c) ∈ T)
      let W₁ := ∑ b₁ ∈ A₂, ∑ b₂ ∈ A₂, if b₁ ≠ b₂ then (Sbb b₁ b₂).card * ((Sbb b₁ b₂).card - 1) else 0
      let w := fun q => ((A₂ ×ˢ A₂).filter (fun b => b.1 ≠ b.2 ∧ q.1 ∈ Sbb b.1 b.2 ∧ q.2 ∈ Sbb b.1 b.2)).card
      let S₄ := ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)).filter (fun q => q.1 ≠ q.2 ∧ 0 < w q)
      let E := ∑ q ∈ S₄, w q * (w q - 1)
      c₃ * (A.card : ℝ) ^ 4 ≤ Q₃.card → c₄ * (A.card : ℝ) ^ 4 ≤ W₁ →
      η * (A.card : ℝ) ^ 5 ≤ E →
      (∃ P : MvPolynomial (Fin 12) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 4 ∧
        ∀ p ∈ Q₃, MvPolynomial.eval ![p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2,
          p.2.1.1.1, p.2.1.1.2, p.2.1.2.1, p.2.1.2.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2.1, p.2.2.2.2] P = 0) →
      ∃ S ⊆ A, c * A.card ≤ S.card ∧ Green69.OnCubic S
def H4 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ γ c₃ c₄ : ℝ, 0 < γ → 0 < c₃ → 0 < c₄ →
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ A A₁ A₂ A₃ : Finset (ℝ × ℝ),
      ∀ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      N ≤ A.card → Green69.AtMostOnLine k A → A₁ ⊆ A → A₂ ⊆ A → A₃ ⊆ A →
      Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ → T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) →
      γ * (A.card : ℝ) ^ 2 ≤ T.card → (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) →
      (∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) →
      (∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) →
      (∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) →
      let Q₃ := ((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
        p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
        p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
        ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧ (p.2.2.1, p.2.2.2, c) ∈ T)
      let Sbb := fun b₁ b₂ => (A₁ ×ˢ A₁).filter (fun a => a.1 ≠ a.2 ∧
        ∃ c ∈ A₃, (a.1, b₁, c) ∈ T ∧ (a.2, b₂, c) ∈ T)
      let W₁ := ∑ b₁ ∈ A₂, ∑ b₂ ∈ A₂, if b₁ ≠ b₂ then (Sbb b₁ b₂).card * ((Sbb b₁ b₂).card - 1) else 0
      let w := fun q => ((A₂ ×ˢ A₂).filter (fun b => b.1 ≠ b.2 ∧ q.1 ∈ Sbb b.1 b.2 ∧ q.2 ∈ Sbb b.1 b.2)).card
      let S₄ := ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)).filter (fun q => q.1 ≠ q.2 ∧ 0 < w q)
      let E := ∑ q ∈ S₄, w q * (w q - 1)
      c₃ * (A.card : ℝ) ^ 4 ≤ Q₃.card → c₄ * (A.card : ℝ) ^ 4 ≤ W₁ →
      (E : ℝ) < η * (A.card : ℝ) ^ 5 →
      (W₁ : ℝ) ^ 2 ≤ (S₄.card : ℝ) * (η * (A.card : ℝ) ^ 5 + (W₁ : ℝ)) →
      (∃ P : MvPolynomial (Fin 12) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 4 ∧
        ∀ p ∈ Q₃, MvPolynomial.eval ![p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2,
          p.2.1.1.1, p.2.1.1.2, p.2.1.2.1, p.2.1.2.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2.1, p.2.2.2.2] P = 0) →
      ∃ S ⊆ A, c * A.card ≤ S.card ∧ Green69.OnCubic S
lemma onCubic_empty : Green69.OnCubic (∅ : Finset (ℝ × ℝ)) := by
  refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, ?_, by simp⟩
  exact (MvPolynomial.totalDegree_X 0).le.trans (by decide)
lemma onCubic_singleton (p : ℝ × ℝ) : Green69.OnCubic ({p} : Finset (ℝ × ℝ)) := by
  refine ⟨MvPolynomial.X 0 - MvPolynomial.C p.1, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (MvPolynomial.eval ![p.1 + 1, p.2]) h
    simp at h1
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X 0).le.trans (by decide)
    · simp
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    simp
lemma numPairsWithThird_eq_zero_of_le_two {k : ℕ} (hk : k ≤ 2)
    {A : Finset (ℝ × ℝ)} (hA : Green69.AtMostOnLine k A) :
    Green69.numPairsWithThird A = 0 := by
  unfold Green69.numPairsWithThird
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hxy ⟨hne, z, hzA, hzx, hzy, hzline⟩
  obtain ⟨hxA, hyA⟩ := Finset.mem_product.mp hxy
  let T : Finset (ℝ × ℝ) := {x, y, z}
  have hTA : T ⊆ A := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 3 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzy.symm]
    · simp [hne, hzx.symm]
  have hTcol : Collinear ℝ (T : Set (ℝ × ℝ)) := by
    have hsub : (T : Set (ℝ × ℝ)) ⊆ (line[ℝ, x, y] : Set (ℝ × ℝ)) := by
      intro p hp
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact left_mem_affineSpan_pair ℝ _ _
      · exact right_mem_affineSpan_pair ℝ _ _
      · exact hzline
    have hspan : Collinear ℝ (line[ℝ, x, y] : Set (ℝ × ℝ)) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨x, y -ᵥ x, fun p hp => ?_⟩
      obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
      exact ⟨t, by simp [AffineMap.lineMap_apply]⟩
    exact hspan.subset hsub
  have hle := hA T hTA hTcol
  omega
lemma card_quasigroup_le_mul {A₁ A₂ A₃ : Finset (ℝ × ℝ)}
    {T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (huniqC : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂) :
    T.card ≤ A₁.card * A₂.card := by
  have hinj : Set.InjOn (fun t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (t.1, t.2.1)) (T : Set _) := by
    rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
    have ha : a₁ = a₂ := congrArg Prod.fst heq
    have hb : b₁ = b₂ := congrArg Prod.snd heq
    subst ha; subst hb
    have hc : c₁ = c₂ := huniqC a₁ b₁ c₁ c₂ h₁ h₂
    subst hc; rfl
  have hmaps : Set.MapsTo (fun t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (t.1, t.2.1))
      (T : Set _) ((A₁ ×ˢ A₂ : Finset _) : Set _) := by
    intro t ht
    have hmem := hTsub ht
    simp only [Finset.mem_coe, Finset.mem_product] at hmem ⊢
    exact ⟨hmem.1, hmem.2.1⟩
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa [Finset.card_product] using hle
lemma card_Q2_le_cube (A₁ A₂ A₃ : Finset (ℝ × ℝ))
    {T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (huniqC : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (huniqB : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) :
    (((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card ≤
      A₁.card * (A₂.card * A₁.card) := by
  let Q₂ := ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
    ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)
  let f : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun p => (p.1.1, p.1.2, p.2.1)
  have hinj : Set.InjOn f (Q₂ : Set _) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ hq heq
    have h1 : a₁ = a₁' := congrArg Prod.fst heq
    have h2 : b₁ = b₁' := congrArg (fun x => x.2.1) heq
    have h3 : a₂ = a₂' := congrArg (fun x => x.2.2) heq
    subst h1; subst h2; subst h3
    obtain ⟨_, _, _, c, _, hc1, hc2⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, _, c', _, hc1', hc2'⟩ := Finset.mem_filter.mp hq
    have hcc : c = c' := huniqC a₁ b₁ c c' hc1 hc1'
    subst hcc
    have hbb : b₂ = b₂' := huniqB a₂ b₂ b₂' c hc2 hc2'
    subst hbb; rfl
  have hmaps : Set.MapsTo f (Q₂ : Set _) ((A₁ ×ˢ (A₂ ×ˢ A₁) : Finset _) : Set _) := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    simp only [f, Finset.mem_coe, Finset.mem_product] at hmem ⊢
    exact ⟨hmem.1.1, hmem.1.2, hmem.2.1⟩
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Q₂, Finset.card_product] using hle
lemma energy_thresholds {n t q₂ q₃ w₁ a₁ a₂ a₃ γ : ℝ}
    (hn : 0 < n) (hγ : 0 < γ)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (ha₁le : a₁ ≤ n) (ha₂le : a₂ ≤ n) (ha₃le : a₃ ≤ n)
    (ht0 : 0 ≤ t) (hq₂0 : 0 ≤ q₂) (hq₃0 : 0 ≤ q₃) (hw₁0 : 0 ≤ w₁)
    (ht_lb : γ * n ^ 2 ≤ t) (ht_ub : t ≤ n ^ 2) (hq₂_ub : q₂ ≤ n ^ 3)
    (hQ2 : t ^ 2 ≤ a₃ * (q₂ + t))
    (hQ3 : t ^ 3 ≤ a₃ ^ 2 * (q₃ + 3 * a₁ * t))
    (hW1 : q₂ ^ 2 ≤ a₂ ^ 2 * (w₁ + q₂))
    (hN1 : 2 / γ ^ 2 ≤ n) (hN2 : 6 / γ ^ 3 ≤ n) (hN3 : 8 / γ ^ 4 ≤ n) :
    (γ ^ 3 / 2) * n ^ 4 ≤ q₃ ∧ (γ ^ 4 / 8) * n ^ 4 ≤ w₁ := by
  have hn0 : 0 ≤ n := hn.le
  have hQ2_lb : (γ ^ 2 / 2) * n ^ 3 ≤ q₂ := by
    have h1 : (γ * n ^ 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht_lb 2
    have h2 : a₃ * (q₂ + t) ≤ n * (q₂ + n ^ 2) :=
      mul_le_mul ha₃le (add_le_add_right ht_ub q₂) (add_nonneg hq₂0 ht0) hn0
    have hmul : n * (γ ^ 2 * n ^ 3) ≤ n * (q₂ + n ^ 2) := by
      have heq : n * (γ ^ 2 * n ^ 3) = (γ * n ^ 2) ^ 2 := by ring
      rw [heq]
      exact (h1.trans hQ2).trans h2
    have h3 : γ ^ 2 * n ^ 3 ≤ q₂ + n ^ 2 := le_of_mul_le_mul_left hmul hn
    have hthr : 2 ≤ n * γ ^ 2 := (div_le_iff₀ (by positivity : 0 < γ ^ 2)).mp hN1
    have hsq : n ^ 2 ≤ (γ ^ 2 / 2) * n ^ 3 := by
      have hmul2 : 2 * n ^ 2 ≤ (n * γ ^ 2) * n ^ 2 :=
        mul_le_mul_of_nonneg_right hthr (sq_nonneg n)
      linarith
    linarith
  have hQ3_lb : (γ ^ 3 / 2) * n ^ 4 ≤ q₃ := by
    have h1 : (γ * n ^ 2) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht_lb 3
    have h2 : a₃ ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ ha₃ ha₃le 2
    have h3 : 3 * a₁ * t ≤ 3 * n ^ 3 := by
      have h3a : a₁ * t ≤ n * n ^ 2 := mul_le_mul ha₁le ht_ub ht0 hn0
      linarith
    have h4 : a₃ ^ 2 * (q₃ + 3 * a₁ * t) ≤ n ^ 2 * (q₃ + 3 * n ^ 3) :=
      mul_le_mul h2 (add_le_add_right h3 q₃) (by positivity) (sq_nonneg n)
    have hmul : n ^ 2 * (γ ^ 3 * n ^ 4) ≤ n ^ 2 * (q₃ + 3 * n ^ 3) := by
      have heq : n ^ 2 * (γ ^ 3 * n ^ 4) = (γ * n ^ 2) ^ 3 := by ring
      rw [heq]
      exact (h1.trans hQ3).trans h4
    have h5 : γ ^ 3 * n ^ 4 ≤ q₃ + 3 * n ^ 3 := le_of_mul_le_mul_left hmul (sq_pos_of_pos hn)
    have hthr : 6 ≤ n * γ ^ 3 := (div_le_iff₀ (by positivity : 0 < γ ^ 3)).mp hN2
    have hcub : 3 * n ^ 3 ≤ (γ ^ 3 / 2) * n ^ 4 := by
      have hmul3 : 6 * n ^ 3 ≤ (n * γ ^ 3) * n ^ 3 :=
        mul_le_mul_of_nonneg_right hthr (by positivity)
      linarith
    linarith
  have hW1_lb : (γ ^ 4 / 8) * n ^ 4 ≤ w₁ := by
    have h1 : ((γ ^ 2 / 2) * n ^ 3) ^ 2 ≤ q₂ ^ 2 := pow_le_pow_left₀ (by positivity) hQ2_lb 2
    have h2 : a₂ ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ ha₂ ha₂le 2
    have h3 : a₂ ^ 2 * (w₁ + q₂) ≤ n ^ 2 * (w₁ + n ^ 3) :=
      mul_le_mul h2 (add_le_add_right hq₂_ub w₁) (add_nonneg hw₁0 hq₂0) (sq_nonneg n)
    have hmul : n ^ 2 * ((γ ^ 4 / 4) * n ^ 4) ≤ n ^ 2 * (w₁ + n ^ 3) := by
      have heq : n ^ 2 * ((γ ^ 4 / 4) * n ^ 4) = ((γ ^ 2 / 2) * n ^ 3) ^ 2 := by ring
      rw [heq]
      exact (h1.trans hW1).trans h3
    have h4 : (γ ^ 4 / 4) * n ^ 4 ≤ w₁ + n ^ 3 := le_of_mul_le_mul_left hmul (sq_pos_of_pos hn)
    have hthr : 8 ≤ n * γ ^ 4 := (div_le_iff₀ (by positivity : 0 < γ ^ 4)).mp hN3
    have hcub : n ^ 3 ≤ (γ ^ 4 / 8) * n ^ 4 := by
      have hmul4 : 8 * n ^ 3 ≤ (n * γ ^ 4) * n ^ 3 :=
        mul_le_mul_of_nonneg_right hthr (by positivity)
      linarith
    linarith
  exact ⟨hQ3_lb, hW1_lb⟩
lemma cast_sq_le_mul_add {a b c d : ℕ} (h : a ^ 2 ≤ b * (c + d)) :
    (a : ℝ) ^ 2 ≤ (b : ℝ) * ((c : ℝ) + (d : ℝ)) := by
  have h1 : ((a ^ 2 : ℕ) : ℝ) ≤ ((b * (c + d) : ℕ) : ℝ) := Nat.cast_le.mpr h
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add] using h1
lemma cast_cube_le_sq_mul_add {a b c d e : ℕ} (h : a ^ 3 ≤ b ^ 2 * (c + 3 * d * e)) :
    (a : ℝ) ^ 3 ≤ (b : ℝ) ^ 2 * ((c : ℝ) + 3 * (d : ℝ) * (e : ℝ)) := by
  have h1 : ((a ^ 3 : ℕ) : ℝ) ≤ ((b ^ 2 * (c + 3 * d * e) : ℕ) : ℝ) := Nat.cast_le.mpr h
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h1
lemma cast_sq_le_sq_mul_add {a b c d : ℕ} (h : a ^ 2 ≤ b ^ 2 * (c + d)) :
    (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * ((c : ℝ) + (d : ℝ)) := by
  have h1 : ((a ^ 2 : ℕ) : ℝ) ≤ ((b ^ 2 * (c + d) : ℕ) : ℝ) := Nat.cast_le.mpr h
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add] using h1
lemma dispatch_energy {P : Prop} {n η : ℝ} {W₁ S₄ E : ℕ}
    (hE : W₁ ^ 2 ≤ S₄ * (E + W₁))
    (hHigh : η * n ^ 5 ≤ (E : ℝ) → P)
    (hLow : (E : ℝ) < η * n ^ 5 → (W₁ : ℝ) ^ 2 ≤ (S₄ : ℝ) * (η * n ^ 5 + (W₁ : ℝ)) → P) :
    P := by
  rcases le_or_gt (η * n ^ 5) (E : ℝ) with hHi | hLo
  · exact hHigh hHi
  · refine hLow hLo ?_
    exact (cast_sq_le_mul_add hE).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left hLo.le _) (Nat.cast_nonneg _))
theorem main : H1 → H2 → H3 → H4 → Green69.Goal := by
  intro hTri hEnergy hHigh hLow k δ hδ
  by_cases hk : k ≤ 2
  · refine ⟨1, one_pos, fun A hA hdense => ?_⟩
    have hz : Green69.numPairsWithThird A = 0 := numPairsWithThird_eq_zero_of_le_two hk hA
    rw [hz, Nat.cast_zero] at hdense
    have hA0 : A.card = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have : (0 : ℝ) < δ * (A.card : ℝ) ^ 2 := by positivity
      linarith
    refine ⟨∅, Finset.empty_subset A, by simp [hA0], onCubic_empty⟩
  · have hk3 : 3 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have h2 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      positivity
    let γ : ℝ := 2 * δ / (9 * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)))
    have hγ : 0 < γ := by positivity
    let c₃ : ℝ := γ ^ 3 / 2
    let c₄ : ℝ := γ ^ 4 / 8
    have hc₃ : 0 < c₃ := by positivity
    have hc₄ : 0 < c₄ := by positivity
    obtain ⟨η, hη, cL, hcL, NL, hNL⟩ := hLow k hk3 γ c₃ c₄ hγ hc₃ hc₄
    obtain ⟨cH, hcH, NH, hNH⟩ := hHigh k hk3 γ c₃ c₄ η hγ hc₃ hc₄ hη
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (2 / γ ^ 2)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (6 / γ ^ 3)
    obtain ⟨N₃, hN₃⟩ := exists_nat_ge (8 / γ ^ 4)
    let N : ℕ := max 1 (max (max N₁ (max N₂ N₃)) (max NH NL))
    let c : ℝ := min (min cH cL) (1 / ((N : ℝ) + 1))
    have hc : 0 < c := by positivity
    refine ⟨c, hc, fun A hA hdense => ?_⟩
    by_cases hBig : N ≤ A.card
    · have hnPos : 0 < A.card := le_trans (le_max_left _ _) hBig
      have hnR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hnPos
      have hN1A : (N₁ : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBig)))
      have hN2A : (N₂ : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBig))))
      have hN3A : (N₃ : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBig))))
      have hNHA : NH ≤ A.card :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hBig))
      have hNLA : NL ≤ A.card :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hBig))
      obtain ⟨_, _, hPairsLe, A₁, A₂, A₃, T, hA₁, hA₂, hA₃, hD12, hD13, hD23, hTsub,
        hTratio, hTcol, hU1, hU2, hU3⟩ := hTri k hk3 A hA
      have hPairsLeR : (Green69.numPairsWithThird A : ℝ) ≤
          ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * ((Green69.tripleLines A).ncard : ℝ) := by
        exact_mod_cast hPairsLe
      have hTratioR : 2 * ((Green69.tripleLines A).ncard : ℝ) ≤ 9 * (T.card : ℝ) := by
        exact_mod_cast hTratio
      have hTdense : γ * (A.card : ℝ) ^ 2 ≤ (T.card : ℝ) := by
        have hstep1 : δ * (A.card : ℝ) ^ 2 ≤
            ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * ((Green69.tripleLines A).ncard : ℝ) :=
          hdense.trans hPairsLeR
        have hstep2 : 2 * (δ * (A.card : ℝ) ^ 2) ≤
            9 * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * (T.card : ℝ) := by
          nlinarith
        have hden : 0 < 9 * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by positivity
        dsimp only [γ]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        linarith
      have hA1le : (A₁.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA₁)
      have hA2le : (A₂.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA₂)
      have hA3le : (A₃.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA₃)
      have hTle : (T.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
        have h1 : (T.card : ℝ) ≤ (A₁.card : ℝ) * (A₂.card : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr (card_quasigroup_le_mul hTsub hU1)
          simpa only [Nat.cast_mul] using this
        calc
          (T.card : ℝ) ≤ (A₁.card : ℝ) * (A₂.card : ℝ) := h1
          _ ≤ (A.card : ℝ) * (A.card : ℝ) :=
            mul_le_mul hA1le hA2le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = (A.card : ℝ) ^ 2 := (sq _).symm
      have hQ2le : (((((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
          ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card : ℕ) : ℝ) ≤
          (A.card : ℝ) ^ 3 := by
        have h1 : (((((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
            ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card : ℕ) : ℝ) ≤
            (A₁.card : ℝ) * ((A₂.card : ℝ) * (A₁.card : ℝ)) := by
          have := Nat.cast_le (α := ℝ).mpr (card_Q2_le_cube A₁ A₂ A₃ hU1 hU2)
          simpa only [Nat.cast_mul] using this
        have h12 : (A₂.card : ℝ) * (A₁.card : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) :=
          mul_le_mul hA2le hA1le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc
          _ ≤ (A₁.card : ℝ) * ((A₂.card : ℝ) * (A₁.card : ℝ)) := h1
          _ ≤ (A.card : ℝ) * ((A.card : ℝ) * (A.card : ℝ)) :=
            mul_le_mul hA1le h12 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
          _ = (A.card : ℝ) ^ 3 := by rw [pow_three]
      obtain ⟨hQ2_nat, hQ3_nat, hW1_nat, hE_nat, hPoly⟩ :=
        hEnergy A₁ A₂ A₃ T hD12 hD13 hD23 hTsub hTcol hU1 hU2 hU3
      obtain ⟨hQ3_lb, hW1_lb⟩ := energy_thresholds hnR hγ
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        hA1le hA2le hA3le
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        hTdense hTle hQ2le
        (cast_sq_le_mul_add hQ2_nat)
        (cast_cube_le_sq_mul_add hQ3_nat)
        (cast_sq_le_sq_mul_add hW1_nat)
        (hN₁.trans hN1A) (hN₂.trans hN2A) (hN₃.trans hN3A)
      exact dispatch_energy hE_nat
        (fun hHi => by
          obtain ⟨S, hSA, hScard, hScub⟩ :=
            hNH A A₁ A₂ A₃ T hNHA hA hA₁ hA₂ hA₃ hD12 hD13 hD23 hTsub
              hTdense hTcol hU1 hU2 hU3 hQ3_lb hW1_lb hHi hPoly
          refine ⟨S, hSA, ?_, hScub⟩
          have hc_le : c ≤ cH := (min_le_left _ _).trans (min_le_left _ _)
          exact (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)).trans hScard)
        (fun hLo hExp => by
          obtain ⟨S, hSA, hScard, hScub⟩ :=
            hNL A A₁ A₂ A₃ T hNLA hA hA₁ hA₂ hA₃ hD12 hD13 hD23 hTsub
              hTdense hTcol hU1 hU2 hU3 hQ3_lb hW1_lb hLo hExp hPoly
          refine ⟨S, hSA, ?_, hScub⟩
          have hc_le : c ≤ cL := (min_le_left _ _).trans (min_le_right _ _)
          exact (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)).trans hScard)
    · push Not at hBig
      by_cases hEmpty : A = ∅
      · refine ⟨∅, Finset.empty_subset A, by simp [hEmpty], onCubic_empty⟩
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        refine ⟨{p}, Finset.singleton_subset_iff.mpr hp, ?_, onCubic_singleton p⟩
        have hc_le : c ≤ 1 / ((N : ℝ) + 1) := min_le_right _ _
        have hAlt : (A.card : ℝ) ≤ (N : ℝ) + 1 := by
          have : (A.card : ℝ) < (N : ℝ) := by exact_mod_cast hBig
          linarith
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [Finset.card_singleton, Nat.cast_one]
        calc
          c * (A.card : ℝ) ≤ (1 / ((N : ℝ) + 1)) * (A.card : ℝ) := by gcongr
          _ ≤ (1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) := by gcongr
          _ = 1 := by field_simp
end OMA.R_Green69_green_69_R5
end
section
namespace OMA.P_Green69_green_69_R5_H1
open scoped Classical
abbrev Pt := ℝ × ℝ
noncomputable def S (B : Finset Pt) : Finset (Pt × Pt) :=
  (B ×ˢ B).filter (fun pq => pq.1 ≠ pq.2 ∧ ∃ z ∈ B, z ≠ pq.1 ∧ z ≠ pq.2 ∧ z ∈ line[ℝ, pq.1, pq.2])
lemma pairs_eq (B : Finset Pt) : Green69.numPairsWithThird B = (S B).card := by
  unfold Green69.numPairsWithThird S
  congr 1
noncomputable def LF (A : Finset Pt) : Finset (AffineSubspace ℝ Pt) :=
  (S A).image (fun pq => line[ℝ, pq.1, pq.2])
lemma tl_eq (A : Finset Pt) : Green69.tripleLines A = ↑(LF A) := by
  ext L
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzl, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy, z, hz, hzx, hzy, hzl⟩, rfl⟩)
  · intro h
    obtain ⟨⟨x, y⟩, hS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
    obtain ⟨hxy', hxy, z, hz, hzx, hzy, hzl⟩ := Finset.mem_filter.mp hS
    exact ⟨x, (Finset.mem_product.mp hxy').1, y, (Finset.mem_product.mp hxy').2, z, hz, hxy,
      hzx, hzy, hzl, rfl⟩
lemma col_sub {x y : Pt} {T : Set Pt} (h : T ⊆ (line[ℝ, x, y] : Set Pt)) : Collinear ℝ T := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, y -ᵥ x, fun p hp => ?_⟩
  have hp' : p ∈ line[ℝ, x, y] := h hp
  rw [← vsub_vadd p x, vadd_left_mem_affineSpan_pair] at hp'
  obtain ⟨r, hr⟩ := hp'
  exact ⟨r, by rw [hr, vsub_vadd]⟩
lemma fiber_ge (A : Finset Pt) (L : AffineSubspace ℝ Pt) (hL : L ∈ LF A) :
    6 ≤ ((S A).filter (fun pq => line[ℝ, pq.1, pq.2] = L)).card := by
  unfold LF at hL
  obtain ⟨⟨x, y⟩, hS, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨hxyA, hxy, z, hz, hzx, hzy, hzl⟩ := Finset.mem_filter.mp hS
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxyA
  show 6 ≤ ((S A).filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y])).card
  have hT : ({x, y, z} : Finset Pt).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, fun h => hzx h.symm, fun h => hzy h.symm, rfl⟩
  have hTL : ∀ w ∈ ({x, y, z} : Finset Pt), w ∈ line[ℝ, x, y] := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _
    · exact hzl
  have hTA : ({x, y, z} : Finset Pt) ⊆ A := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hsub : ({x, y, z} : Finset Pt).offDiag ⊆
      (S A).filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y]) := by
    intro ab hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    have hline : line[ℝ, ab.1, ab.2] = line[ℝ, x, y] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (hTL _ ha) (hTL _ hb) hne
    have h3 : ((({x, y, z} : Finset Pt).erase ab.1).erase ab.2).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hb⟩),
        Finset.card_erase_of_mem ha, hT]
      norm_num
    obtain ⟨w, hw⟩ := h3
    obtain ⟨hwb, hw'⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwa, hwT⟩ := Finset.mem_erase.mp hw'
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hTA ha, hTA hb⟩, hne, w, hTA hwT, hwa, hwb, ?_⟩, hline⟩
    rw [hline]
    exact hTL w hwT
  calc 6 = (({x, y, z} : Finset Pt).offDiag).card := by rw [Finset.offDiag_card, hT]
    _ ≤ _ := Finset.card_le_card hsub
lemma fiber_le (A : Finset Pt) (k : ℕ) (hA : Green69.AtMostOnLine k A)
    (L : AffineSubspace ℝ Pt) (hL : L ∈ LF A) :
    ((S A).filter (fun pq => line[ℝ, pq.1, pq.2] = L)).card ≤ k * (k - 1) := by
  unfold LF at hL
  obtain ⟨⟨x, y⟩, hS, rfl⟩ := Finset.mem_image.mp hL
  show ((S A).filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y])).card ≤ k * (k - 1)
  have hM : (A.filter (fun w => w ∈ line[ℝ, x, y])).card ≤ k :=
    hA _ (Finset.filter_subset _ _) (col_sub (fun w hw => (Finset.mem_filter.mp hw).2))
  have hsub : (S A).filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y]) ⊆
      (A.filter (fun w => w ∈ line[ℝ, x, y])).offDiag := by
    intro ab hab
    obtain ⟨hS', hl⟩ := Finset.mem_filter.mp hab
    obtain ⟨hAB, hne, -⟩ := Finset.mem_filter.mp hS'
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hAB
    refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨ha, ?_⟩,
      Finset.mem_filter.mpr ⟨hb, ?_⟩, hne⟩
    · rw [← hl]; exact left_mem_affineSpan_pair _ _ _
    · rw [← hl]; exact right_mem_affineSpan_pair _ _ _
  set m := (A.filter (fun w => w ∈ line[ℝ, x, y])).card
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = m * m - m := Finset.offDiag_card _
    _ = m * (m - 1) := by rw [Nat.mul_sub_one]
    _ ≤ k * (k - 1) := Nat.mul_le_mul hM (Nat.sub_le_sub_right hM 1)
noncomputable def col (A : Finset Pt) (c : {w // w ∈ A} → ZMod 3) (w : Pt) : ZMod 3 :=
  if h : w ∈ A then c ⟨w, h⟩ else 0
def dist3 (a b e : ZMod 3) : Bool := decide (a ≠ b ∧ a ≠ e ∧ b ≠ e)
lemma count3 (A : Finset Pt) (x y z : Pt) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    9 * (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
      dist3 (col A c x) (col A c y) (col A c z))).card = 2 * 3 ^ A.card := by
  let d : ZMod 3 × ZMod 3 × ZMod 3 → ({w // w ∈ A} → ZMod 3) := fun v w =>
    (if w.1 = x then v.1 else 0) + (if w.1 = y then v.2.1 else 0) + (if w.1 = z then v.2.2 else 0)
  have hcx : ∀ c v, col A (c + d v) x = col A c x + v.1 := by
    intro c v; simp [col, hx, d, hxy, hxz]
  have hcy : ∀ c v, col A (c + d v) y = col A c y + v.2.1 := by
    intro c v; simp [col, hy, d, hxy.symm, hyz]
  have hcz : ∀ c v, col A (c + d v) z = col A c z + v.2.2 := by
    intro c v; simp [col, hz, d, hxz.symm, hyz.symm]
  have key : ∀ a b e : ZMod 3, (Finset.univ.filter (fun v : ZMod 3 × ZMod 3 × ZMod 3 =>
      dist3 (a + v.1) (b + v.2.1) (e + v.2.2))).card = 6 := by decide
  have hshift : ∀ v, (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
      dist3 (col A (c + d v) x) (col A (c + d v) y) (col A (c + d v) z))).card =
      (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
      dist3 (col A c x) (col A c y) (col A c z))).card := by
    intro v
    refine Finset.card_bij' (fun c _ => c + d v) (fun c _ => c - d v) ?_ ?_ ?_ ?_
    · intro c hc; simpa using hc
    · intro c hc; simpa using hc
    · intro c _; simp
    · intro c _; simp
  have hswap : ∑ v : ZMod 3 × ZMod 3 × ZMod 3, (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
      dist3 (col A (c + d v) x) (col A (c + d v) y) (col A (c + d v) z))).card =
      ∑ c : {w // w ∈ A} → ZMod 3, (Finset.univ.filter (fun v : ZMod 3 × ZMod 3 × ZMod 3 =>
      dist3 (col A (c + d v) x) (col A (c + d v) y) (col A (c + d v) z))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun v _ => hshift v)] at hswap
  simp only [hcx, hcy, hcz, key, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hswap
  have h27 : Fintype.card (ZMod 3 × ZMod 3 × ZMod 3) = 27 := by
    simp [Fintype.card_prod, ZMod.card]
  have hC : Fintype.card ({w // w ∈ A} → ZMod 3) = 3 ^ A.card := by
    simp [ZMod.card]
  rw [h27, hC] at hswap
  omega
lemma pick_col (f : Pt → ZMod 3) (x y z : Pt) (i : ZMod 3) (h1 : f x ≠ f y) (h2 : f x ≠ f z)
    (h3 : f y ≠ f z) : f (if f x = i then x else if f y = i then y else z) = i := by
  have key : ∀ a b e i : ZMod 3, a ≠ b → a ≠ e → b ≠ e →
      (if a = i then a else if b = i then b else e) = i := by decide
  rw [apply_ite f, apply_ite f]
  exact key _ _ _ i h1 h2 h3
theorem main : OMA.R_Green69_green_69_R5.H1 := by
  intro k _ A hA
  have htl := tl_eq A
  refine ⟨by rw [htl]; exact Finset.finite_toSet _, ?_, ?_, ?_⟩
  · rw [htl, Set.ncard_coe_finset, pairs_eq,
      Finset.card_eq_sum_card_image (fun pq : Pt × Pt => line[ℝ, pq.1, pq.2]) (S A)]
    calc 6 * (LF A).card = ∑ L ∈ LF A, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun L hL => fiber_ge A L hL
  · rw [htl, Set.ncard_coe_finset, pairs_eq,
      Finset.card_eq_sum_card_image (fun pq : Pt × Pt => line[ℝ, pq.1, pq.2]) (S A)]
    calc _ ≤ ∑ L ∈ LF A, k * (k - 1) := Finset.sum_le_sum fun L hL => fiber_le A k hA L hL
      _ = k * (k - 1) * (LF A).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · have hch : ∀ L ∈ LF A, ∃ x, x ∈ A ∧ ∃ y, y ∈ A ∧ ∃ z, z ∈ A ∧ x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
        z ∈ line[ℝ, x, y] ∧ L = line[ℝ, x, y] := by
      intro L hL
      have h : L ∈ Green69.tripleLines A := by rw [htl]; exact Finset.mem_coe.mpr hL
      obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4, h5⟩ := h
      exact ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4, h5⟩
    choose! X hXA Y hYA Z hZA hXY hZX hZY hZl hLe using hch
    have hN : ∀ L ∈ LF A, 9 * (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
        dist3 (col A c (X L)) (col A c (Y L)) (col A c (Z L)))).card = 2 * 3 ^ A.card :=
      fun L hL => count3 A _ _ _ (hXA L hL) (hYA L hL) (hZA L hL) (hXY L hL)
        (fun h => hZX L hL h.symm) (fun h => hZY L hL h.symm)
    let gl : ({w // w ∈ A} → ZMod 3) → Finset (AffineSubspace ℝ Pt) := fun c =>
      (LF A).filter (fun L => dist3 (col A c (X L)) (col A c (Y L)) (col A c (Z L)))
    have hexists : ∃ c, 2 * (LF A).card ≤ 9 * (gl c).card := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ c, 9 * (gl c).card < ∑ _c : ({w // w ∈ A} → ZMod 3), 2 * (LF A).card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hcon c)
      have h2 : ∑ c, 9 * (gl c).card = ∑ L ∈ LF A, 9 * (Finset.univ.filter
          (fun c : {w // w ∈ A} → ZMod 3 =>
            dist3 (col A c (X L)) (col A c (Y L)) (col A c (Z L)))).card := by
        simp only [gl, Finset.card_filter, Finset.mul_sum]
        exact Finset.sum_comm
      rw [h2, Finset.sum_congr rfl hN] at h1
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
      have hC : Fintype.card ({w // w ∈ A} → ZMod 3) = 3 ^ A.card := by
        simp [ZMod.card]
      rw [hC] at h1
      have : (LF A).card * (2 * 3 ^ A.card) = 3 ^ A.card * (2 * (LF A).card) := by ring
      omega
    obtain ⟨c, hc⟩ := hexists
    let pick : ZMod 3 → AffineSubspace ℝ Pt → Pt := fun i L =>
      if col A c (X L) = i then X L else if col A c (Y L) = i then Y L else Z L
    have hgood : ∀ L ∈ gl c, L ∈ LF A ∧ col A c (X L) ≠ col A c (Y L) ∧
        col A c (X L) ≠ col A c (Z L) ∧ col A c (Y L) ≠ col A c (Z L) := by
      intro L hL
      obtain ⟨hL1, hL2⟩ := Finset.mem_filter.mp hL
      simp only [dist3, decide_eq_true_eq] at hL2
      exact ⟨hL1, hL2⟩
    have hpcol : ∀ L ∈ gl c, ∀ i, col A c (pick i L) = i := by
      intro L hL i
      obtain ⟨-, h1, h2, h3⟩ := hgood L hL
      exact pick_col (col A c) _ _ _ i h1 h2 h3
    have hpmem : ∀ L ∈ LF A, ∀ i, pick i L ∈ A ∧ pick i L ∈ line[ℝ, X L, Y L] := by
      intro L hL i
      show (if col A c (X L) = i then X L else if col A c (Y L) = i then Y L else Z L) ∈ A ∧
        (if col A c (X L) = i then X L else if col A c (Y L) = i then Y L else Z L) ∈
          line[ℝ, X L, Y L]
      split_ifs
      · exact ⟨hXA L hL, left_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hYA L hL, right_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hZA L hL, hZl L hL⟩
    have hpL : ∀ L ∈ LF A, ∀ i, pick i L ∈ L := by
      intro L hL i
      have h := (hpmem L hL i).2
      rwa [← hLe L hL] at h
    have hdet : ∀ L ∈ gl c, ∀ i j, i ≠ j → line[ℝ, pick i L, pick j L] = L := by
      intro L hL i j hij
      have hL1 := (hgood L hL).1
      have hne : pick i L ≠ pick j L := fun h => hij (by rw [← hpcol L hL i, ← hpcol L hL j, h])
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (hpmem L hL1 i).2 (hpmem L hL1 j).2 hne).trans
        (hLe L hL1).symm
    refine ⟨A.filter (fun w => col A c w = 0), A.filter (fun w => col A c w = 1),
      A.filter (fun w => col A c w = 2), (gl c).image (fun L => (pick 0 L, pick 1 L, pick 2 L)),
      Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_filter.mpr fun w _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    · exact Finset.disjoint_filter.mpr fun w _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    · exact Finset.disjoint_filter.mpr fun w _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    · intro t ht
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
      have hL1 := (hgood L hL).1
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(hpmem L hL1 0).1, hpcol L hL 0⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(hpmem L hL1 1).1, hpcol L hL 1⟩,
          Finset.mem_filter.mpr ⟨(hpmem L hL1 2).1, hpcol L hL 2⟩⟩⟩
    · rw [htl, Set.ncard_coe_finset, Finset.card_image_of_injOn]
      · exact hc
      · intro L1 h1 L2 h2 heq
        simp only [Prod.mk.injEq] at heq
        calc L1 = line[ℝ, pick 0 L1, pick 1 L1] := (hdet L1 h1 0 1 (by decide)).symm
          _ = line[ℝ, pick 0 L2, pick 1 L2] := by rw [heq.1, heq.2.1]
          _ = L2 := hdet L2 h2 0 1 (by decide)
    · intro t ht
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
      show pick 2 L ∈ line[ℝ, pick 0 L, pick 1 L]
      rw [hdet L hL 0 1 (by decide)]
      exact hpL L (hgood L hL).1 2
    · intro a b c₁ c₂ h1 h2
      obtain ⟨L1, hL1, e1⟩ := Finset.mem_image.mp h1
      obtain ⟨L2, hL2, e2⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at e1 e2
      have : L1 = L2 := by
        calc L1 = line[ℝ, pick 0 L1, pick 1 L1] := (hdet L1 hL1 0 1 (by decide)).symm
          _ = line[ℝ, pick 0 L2, pick 1 L2] := by rw [e1.1, e1.2.1, e2.1, e2.2.1]
          _ = L2 := hdet L2 hL2 0 1 (by decide)
      subst this
      exact e1.2.2.symm.trans e2.2.2
    · intro a b₁ b₂ c₀ h1 h2
      obtain ⟨L1, hL1, e1⟩ := Finset.mem_image.mp h1
      obtain ⟨L2, hL2, e2⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at e1 e2
      have : L1 = L2 := by
        calc L1 = line[ℝ, pick 0 L1, pick 2 L1] := (hdet L1 hL1 0 2 (by decide)).symm
          _ = line[ℝ, pick 0 L2, pick 2 L2] := by rw [e1.1, e1.2.2, e2.1, e2.2.2]
          _ = L2 := hdet L2 hL2 0 2 (by decide)
      subst this
      exact e1.2.1.symm.trans e2.2.1
    · intro a₁ a₂ b c₀ h1 h2
      obtain ⟨L1, hL1, e1⟩ := Finset.mem_image.mp h1
      obtain ⟨L2, hL2, e2⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at e1 e2
      have : L1 = L2 := by
        calc L1 = line[ℝ, pick 1 L1, pick 2 L1] := (hdet L1 hL1 1 2 (by decide)).symm
          _ = line[ℝ, pick 1 L2, pick 2 L2] := by rw [e1.2.1, e1.2.2, e2.2.1, e2.2.2]
          _ = L2 := hdet L2 hL2 1 2 (by decide)
      subst this
      exact e1.1.symm.trans e2.1
end OMA.P_Green69_green_69_R5_H1
theorem OMA.TripartiteSolution : OMA.R_Green69_green_69_R5.H1 :=
  OMA.P_Green69_green_69_R5_H1.main
end
section
namespace OMA.P_Green69_green_69_R5_H2
open scoped Classical
open MvPolynomial
abbrev Pt := ℝ × ℝ
abbrev Tr := Pt × Pt × Pt
lemma cs2 {α β : Type*} [DecidableEq β] (s : Finset α) (K : Finset β) (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ K) :
    s.card ^ 2 ≤ K.card * ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card := by
  have h1 : ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card =
      ∑ k ∈ K, (s.filter (fun x => f x = k)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := K)
      (fun p hp => hf _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hk⟩
      exact ⟨⟨hx, hk⟩, hy, hxy.symm.trans hk⟩
    · rintro ⟨⟨hx, hk⟩, hy, hk'⟩
      exact ⟨⟨⟨hx, hy⟩, hk.trans hk'.symm⟩, hk⟩
  rw [Finset.card_eq_sum_card_fiberwise hf, h1]
  exact sq_sum_le_card_mul_sum_sq
lemma cs3 {α β : Type*} [DecidableEq β] (s : Finset α) (K : Finset β) (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ K) :
    s.card ^ 3 ≤ K.card ^ 2 *
      ((s ×ˢ (s ×ˢ s)).filter (fun p => f p.1 = f p.2.1 ∧ f p.1 = f p.2.2)).card := by
  have h1 : ((s ×ˢ (s ×ˢ s)).filter (fun p => f p.1 = f p.2.1 ∧ f p.1 = f p.2.2)).card =
      ∑ k ∈ K, (s.filter (fun x => f x = k)).card ^ 3 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α × α => f p.1) (t := K)
      (fun p hp => hf _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (s.filter (fun x => f x = k)).card ^ 3 = ((s.filter (fun x => f x = k)) ×ˢ
      ((s.filter (fun x => f x = k)) ×ˢ (s.filter (fun x => f x = k)))).card by
        rw [Finset.card_product, Finset.card_product]; ring]
    congr 1
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy, hz⟩, hxy, hxz⟩, hk⟩
      exact ⟨⟨hx, hk⟩, ⟨hy, hxy.symm.trans hk⟩, hz, hxz.symm.trans hk⟩
    · rintro ⟨⟨hx, hk⟩, ⟨hy, hk'⟩, hz, hk''⟩
      exact ⟨⟨⟨hx, hy, hz⟩, hk.trans hk'.symm, hk.trans hk''.symm⟩, hk⟩
  rw [Finset.card_eq_sum_card_fiberwise hf, h1]
  exact pow_sum_le_card_mul_sum_pow (fun _ _ => Nat.zero_le _) 2
lemma sq_split (s : ℕ) : s ^ 2 = s * (s - 1) + s := by
  cases s with
  | zero => simp
  | succ n => simp; ring
section
variable {A₁ A₂ A₃ : Finset Pt} {T : Finset Tr}
lemma memT (hT : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃)) {a b c : Pt} (h : (a, b, c) ∈ T) :
    a ∈ A₁ ∧ b ∈ A₂ ∧ c ∈ A₃ := by
  have := hT h
  simp only [Finset.mem_product] at this
  exact this
lemma part1 (hT : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (u1 : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (u2 : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂)
    (u3 : ∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) :
    T.card ^ 2 ≤ A₃.card * ((((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p =>
      p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card + T.card) := by
  have hf : ∀ t ∈ T, t.2.2 ∈ A₃ := fun t ht => by
    obtain ⟨a, b, c⟩ := t; exact (memT hT ht).2.2
  refine (cs2 T A₃ (fun t => t.2.2) hf).trans (Nat.mul_le_mul_left _ ?_)
  show ((T ×ˢ T).filter (fun p : Tr × Tr => p.1.2.2 = p.2.2.2)).card ≤ _
  rw [← Finset.card_filter_add_card_filter_not (fun p : Tr × Tr => p.1 = p.2), add_comm]
  apply add_le_add
  · apply Finset.card_le_card_of_injOn (fun p : Tr × Tr => ((p.1.1, p.1.2.1), (p.2.1, p.2.2.1)))
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ hp
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        Set.mem_ofPred_eq] at hp
      obtain ⟨⟨⟨h1, h2⟩, rfl⟩, hne⟩ := hp
      have m1 := memT hT h1
      have m2 := memT hT h2
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
      refine ⟨⟨⟨m1.1, m1.2.1⟩, m2.1, m2.2.1⟩, ?_, ?_, c, m1.2.2, h1, h2⟩
      · rintro rfl
        exact hne ⟨rfl, u2 _ _ _ _ h1 h2, rfl⟩
      · rintro rfl
        exact hne ⟨u3 _ _ _ _ h1 h2, rfl, rfl⟩
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ hp ⟨⟨x, y, z⟩, ⟨x', y', z'⟩⟩ hq heq
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        Set.mem_ofPred_eq] at hp hq heq
      obtain ⟨⟨⟨h1, h2⟩, rfl⟩, -⟩ := hp
      obtain ⟨⟨⟨k1, k2⟩, rfl⟩, -⟩ := hq
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := heq
      obtain rfl := u1 _ _ _ _ h1 k1
      rfl
  · apply Finset.card_le_card_of_injOn Prod.fst
    · rintro ⟨t, t'⟩ hp
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
        Set.mem_ofPred_eq] at hp
      exact hp.1.1.1
    · rintro ⟨t, t'⟩ hp ⟨s, s'⟩ hq heq
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
        Set.mem_ofPred_eq] at hp hq heq
      obtain ⟨-, rfl⟩ := hp
      obtain ⟨-, rfl⟩ := hq
      subst heq
      rfl
lemma part2 (hT : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (u1 : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (u2 : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂)
    (u3 : ∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) :
    T.card ^ 3 ≤ A₃.card ^ 2 * ((((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
      p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
      p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧
        (p.2.2.1, p.2.2.2, c) ∈ T)).card + 3 * A₁.card * T.card) := by
  have hf : ∀ t ∈ T, t.2.2 ∈ A₃ := fun t ht => by
    obtain ⟨a, b, c⟩ := t; exact (memT hT ht).2.2
  refine (cs3 T A₃ (fun t => t.2.2) hf).trans (Nat.mul_le_mul_left _ ?_)
  show ((T ×ˢ (T ×ˢ T)).filter (fun p : Tr × Tr × Tr =>
    p.1.2.2 = p.2.1.2.2 ∧ p.1.2.2 = p.2.2.2.2)).card ≤ _
  set D := (T ×ˢ (T ×ˢ T)).filter (fun p : Tr × Tr × Tr =>
    p.1.2.2 = p.2.1.2.2 ∧ p.1.2.2 = p.2.2.2.2) with hD
  rw [← Finset.card_filter_add_card_filter_not
    (fun p : Tr × Tr × Tr => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)]
  apply add_le_add
  · apply Finset.card_le_card_of_injOn (fun p : Tr × Tr × Tr =>
      ((p.1.1, p.1.2.1), ((p.2.1.1, p.2.1.2.1), (p.2.2.1, p.2.2.2.1))))
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
      simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        Set.mem_ofPred_eq, ne_eq] at hp
      obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, n12, n13, n23⟩ := hp
      have m1 := memT hT h1
      have m2 := memT hT h2
      have m3 := memT hT h3
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
      refine ⟨⟨⟨m1.1, m1.2.1⟩, ⟨m2.1, m2.2.1⟩, m3.1, m3.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_,
        c, m1.2.2, h1, h2, h3⟩
      · rintro rfl; exact n12 ⟨rfl, u2 _ _ _ _ h1 h2, rfl⟩
      · rintro rfl; exact n13 ⟨rfl, u2 _ _ _ _ h1 h3, rfl⟩
      · rintro rfl; exact n23 ⟨rfl, u2 _ _ _ _ h2 h3, rfl⟩
      · rintro rfl; exact n12 ⟨u3 _ _ _ _ h1 h2, rfl, rfl⟩
      · rintro rfl; exact n13 ⟨u3 _ _ _ _ h1 h3, rfl, rfl⟩
      · rintro rfl; exact n23 ⟨u3 _ _ _ _ h2 h3, rfl, rfl⟩
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
        ⟨⟨x, y, z⟩, ⟨x', y', z'⟩, ⟨x'', y'', z''⟩⟩ hq heq
      simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        Set.mem_ofPred_eq] at hp hq heq
      obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, -⟩ := hp
      obtain ⟨⟨⟨k1, k2, k3⟩, rfl, rfl⟩, -⟩ := hq
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := heq
      obtain rfl := u1 _ _ _ _ h1 k1
      rfl
  · have hsub : D.filter (fun p => ¬ (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)) ⊆
        (D.filter (fun p => p.1 = p.2.1) ∪ D.filter (fun p => p.1 = p.2.2)) ∪
          D.filter (fun p => p.2.1 = p.2.2) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpD, hnd⟩ := hp
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases e1 : p.1 = p.2.1
      · exact Or.inl (Or.inl ⟨hpD, e1⟩)
      by_cases e2 : p.1 = p.2.2
      · exact Or.inl (Or.inr ⟨hpD, e2⟩)
      by_cases e3 : p.2.1 = p.2.2
      · exact Or.inr ⟨hpD, e3⟩
      exact absurd ⟨e1, e2, e3⟩ hnd
    have hN1 : (D.filter (fun p => p.1 = p.2.1)).card ≤ A₁.card * T.card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun p : Tr × Tr × Tr => (p.2.2.1, p.1))
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
          Set.mem_ofPred_eq] at hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
        exact ⟨(memT hT hp.1.1.2.2).1, hp.1.1.1⟩
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
          ⟨⟨x, y, z⟩, ⟨x', y', z'⟩, ⟨x'', y'', z''⟩⟩ hq heq
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
          Set.mem_ofPred_eq] at hp hq heq
        obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hp
        obtain ⟨⟨⟨k1, k2, k3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        obtain rfl := u2 _ _ _ _ h3 k3
        rfl
    have hN2 : (D.filter (fun p => p.1 = p.2.2)).card ≤ A₁.card * T.card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun p : Tr × Tr × Tr => (p.2.1.1, p.1))
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
          Set.mem_ofPred_eq] at hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
        exact ⟨(memT hT hp.1.1.2.1).1, hp.1.1.1⟩
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
          ⟨⟨x, y, z⟩, ⟨x', y', z'⟩, ⟨x'', y'', z''⟩⟩ hq heq
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
          Set.mem_ofPred_eq] at hp hq heq
        obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hp
        obtain ⟨⟨⟨k1, k2, k3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        obtain rfl := u2 _ _ _ _ h2 k2
        rfl
    have hN3 : (D.filter (fun p => p.2.1 = p.2.2)).card ≤ A₁.card * T.card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun p : Tr × Tr × Tr => (p.2.1.1, p.1))
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
          Set.mem_ofPred_eq] at hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
        exact ⟨(memT hT hp.1.1.2.1).1, hp.1.1.1⟩
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
          ⟨⟨x, y, z⟩, ⟨x', y', z'⟩, ⟨x'', y'', z''⟩⟩ hq heq
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
          Set.mem_ofPred_eq] at hp hq heq
        obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hp
        obtain ⟨⟨⟨k1, k2, k3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        obtain rfl := u2 _ _ _ _ h2 k2
        rfl
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (D.filter (fun p => p.1 = p.2.1)).card + (D.filter (fun p => p.1 = p.2.2)).card +
          (D.filter (fun p => p.2.1 = p.2.2)).card := by
        gcongr; exact Finset.card_union_le _ _
      _ ≤ A₁.card * T.card + A₁.card * T.card + A₁.card * T.card := by gcongr
      _ = 3 * A₁.card * T.card := by ring
end
noncomputable def Q2 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : Finset ((Pt × Pt) × (Pt × Pt)) :=
  ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
    ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)
noncomputable def Q3 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) :
    Finset ((Pt × Pt) × (Pt × Pt) × (Pt × Pt)) :=
  ((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
      p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
      p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧ (p.2.2.1, p.2.2.2, c) ∈ T)
noncomputable def Sbb (A₁ A₃ : Finset Pt) (T : Finset Tr) (b₁ b₂ : Pt) : Finset (Pt × Pt) :=
  (A₁ ×ˢ A₁).filter (fun a => a.1 ≠ a.2 ∧ ∃ c ∈ A₃, (a.1, b₁, c) ∈ T ∧ (a.2, b₂, c) ∈ T)
noncomputable def W1 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : ℕ :=
  ∑ b₁ ∈ A₂, ∑ b₂ ∈ A₂, if b₁ ≠ b₂ then
    (Sbb A₁ A₃ T b₁ b₂).card * ((Sbb A₁ A₃ T b₁ b₂).card - 1) else 0
noncomputable def wq (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) (q : (Pt × Pt) × (Pt × Pt)) : ℕ :=
  ((A₂ ×ˢ A₂).filter (fun b => b.1 ≠ b.2 ∧ q.1 ∈ Sbb A₁ A₃ T b.1 b.2 ∧
    q.2 ∈ Sbb A₁ A₃ T b.1 b.2)).card
noncomputable def S4 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : Finset ((Pt × Pt) × (Pt × Pt)) :=
  ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)).filter (fun q => q.1 ≠ q.2 ∧ 0 < wq A₁ A₂ A₃ T q)
noncomputable def E4 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : ℕ :=
  ∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q * (wq A₁ A₂ A₃ T q - 1)
lemma W1_eq (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : W1 A₁ A₂ A₃ T =
    ∑ β ∈ A₂ ×ˢ A₂, (if β.1 ≠ β.2 then
      (Sbb A₁ A₃ T β.1 β.2).card * ((Sbb A₁ A₃ T β.1 β.2).card - 1) else 0) := by
  rw [W1, Finset.sum_product]
lemma part3 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) :
    (Q2 A₁ A₂ A₃ T).card ^ 2 ≤ A₂.card ^ 2 * (W1 A₁ A₂ A₃ T + (Q2 A₁ A₂ A₃ T).card) := by
  let g : Pt × Pt → ℕ := fun β => if β.1 ≠ β.2 then (Sbb A₁ A₃ T β.1 β.2).card else 0
  have hQ : (Q2 A₁ A₂ A₃ T).card = ∑ β ∈ A₂ ×ˢ A₂, g β := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (Pt × Pt) × (Pt × Pt) => (p.1.2, p.2.2))
      (t := A₂ ×ˢ A₂) ?_]
    · refine Finset.sum_congr rfl fun β hβ => ?_
      obtain ⟨b₁, b₂⟩ := β
      rw [Finset.mem_product] at hβ
      by_cases he : b₁ = b₂
      · subst he
        have hg : g (b₁, b₁) = 0 := by simp [g]
        rw [hg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp heq
        simp only [Q2, Finset.mem_filter, Prod.mk.injEq] at hp heq
        exact hp.2.2.1 (heq.1.trans heq.2.symm)
      · have hg : g (b₁, b₂) = (Sbb A₁ A₃ T b₁ b₂).card := by simp [g, he]
        rw [hg]
        refine Finset.card_nbij' (fun p => (p.1.1, p.2.1)) (fun a => ((a.1, b₁), (a.2, b₂)))
          ?_ ?_ ?_ ?_
        · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hp
          simp only [Q2, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
            Set.mem_ofPred_eq] at hp
          obtain ⟨⟨⟨⟨ha, -⟩, ha', -⟩, hne, -, c, hc, h1, h2⟩, rfl, rfl⟩ := hp
          simp only [Sbb, Finset.coe_filter, Finset.mem_product,
            Set.mem_ofPred_eq]
          exact ⟨⟨ha, ha'⟩, hne, c, hc, h1, h2⟩
        · rintro ⟨a, a'⟩ hp
          simp only [Sbb, Finset.coe_filter, Finset.mem_product,
            Set.mem_ofPred_eq] at hp
          obtain ⟨⟨ha, ha'⟩, hne, c, hc, h1, h2⟩ := hp
          simp only [Q2, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
            Set.mem_ofPred_eq]
          exact ⟨⟨⟨⟨ha, hβ.1⟩, ha', hβ.2⟩, hne, he, c, hc, h1, h2⟩, by simp⟩
        · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hp
          simp only [Q2, Finset.coe_filter, Finset.mem_filter, Prod.mk.injEq,
            Set.mem_ofPred_eq] at hp
          obtain ⟨-, rfl, rfl⟩ := hp
          rfl
        · rintro ⟨a, a'⟩ _
          rfl
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hp'
      exact Finset.mem_product.mpr ⟨hp'.1.2, hp'.2.2⟩
  have hsq : ∑ β ∈ A₂ ×ˢ A₂, g β ^ 2 = W1 A₁ A₂ A₃ T + ∑ β ∈ A₂ ×ˢ A₂, g β := by
    rw [W1_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases he : β.1 = β.2
    · simp [g, he]
    · simp only [g, ne_eq, he, not_false_eq_true, if_true]
      exact sq_split _
  rw [hQ]
  calc (∑ β ∈ A₂ ×ˢ A₂, g β) ^ 2 ≤ (A₂ ×ˢ A₂).card * ∑ β ∈ A₂ ×ˢ A₂, g β ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = A₂.card ^ 2 * (W1 A₁ A₂ A₃ T + ∑ β ∈ A₂ ×ˢ A₂, g β) := by
        rw [hsq, Finset.card_product, sq]
lemma part4 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) :
    (W1 A₁ A₂ A₃ T) ^ 2 ≤ (S4 A₁ A₂ A₃ T).card * (E4 A₁ A₂ A₃ T + W1 A₁ A₂ A₃ T) := by
  have hS : ∀ b₁ b₂, Sbb A₁ A₃ T b₁ b₂ ⊆ A₁ ×ˢ A₁ := fun _ _ => Finset.filter_subset _ _
  have hW : W1 A₁ A₂ A₃ T = ∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q := by
    have h1 : ∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q = ∑ β ∈ A₂ ×ˢ A₂,
        ((S4 A₁ A₂ A₃ T).filter (fun q => β.1 ≠ β.2 ∧ q.1 ∈ Sbb A₁ A₃ T β.1 β.2 ∧
          q.2 ∈ Sbb A₁ A₃ T β.1 β.2)).card := by
      simp only [wq, Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, W1_eq]
    refine Finset.sum_congr rfl fun β hβ => ?_
    by_cases he : β.1 = β.2
    · simp [he]
    · rw [if_pos he, Nat.mul_sub_one, ← Finset.offDiag_card]
      congr 1
      ext q
      simp only [S4, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨h1, h2, hne⟩
        refine ⟨⟨Finset.mem_product.mpr ⟨hS _ _ h1, hS _ _ h2⟩, hne, ?_⟩, he, h1, h2⟩
        exact Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ, he, h1, h2⟩⟩
      · rintro ⟨⟨-, hne, -⟩, -, h1, h2⟩
        exact ⟨h1, h2, hne⟩
  rw [hW]
  calc (∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q) ^ 2 ≤
      (S4 A₁ A₂ A₃ T).card * ∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = _ := by
        rw [E4, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun q _ => sq_split _
lemma d1 (i j : Fin 12) : (X i - X j : MvPolynomial (Fin 12) ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
lemma d2 (i j k l : Fin 12) :
    (X i * X j - X k * X l : MvPolynomial (Fin 12) ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_X, totalDegree_X])))
    ((totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_X, totalDegree_X]))))
lemma t3 {a b c : MvPolynomial (Fin 12) ℝ} {p q r : ℕ} (ha : a.totalDegree ≤ p)
    (hb : b.totalDegree ≤ q) (hc : c.totalDegree ≤ r) (h : p + q + r ≤ 4) :
    (a * b * c).totalDegree ≤ 4 :=
  ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ha hb)) hc)).trans h
noncomputable def Pc : MvPolynomial (Fin 12) ℝ :=
  (X 1 - X 3) * (X 6 - X 4) * (X 8 * X 11 - X 9 * X 10)
  - (X 1 - X 3) * (X 4 * X 7 - X 5 * X 6) * (X 10 - X 8)
  - (X 2 - X 0) * (X 5 - X 7) * (X 8 * X 11 - X 9 * X 10)
  + (X 2 - X 0) * (X 4 * X 7 - X 5 * X 6) * (X 9 - X 11)
  + (X 0 * X 3 - X 1 * X 2) * (X 5 - X 7) * (X 10 - X 8)
  - (X 0 * X 3 - X 1 * X 2) * (X 6 - X 4) * (X 9 - X 11)
lemma Pc_deg : Pc.totalDegree ≤ 4 := by
  unfold Pc
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_)
  · exact t3 (d1 _ _) (d1 _ _) (d2 _ _ _ _) (by norm_num)
  · exact t3 (d1 _ _) (d2 _ _ _ _) (d1 _ _) (by norm_num)
  · exact t3 (d1 _ _) (d1 _ _) (d2 _ _ _ _) (by norm_num)
  · exact t3 (d1 _ _) (d2 _ _ _ _) (d1 _ _) (by norm_num)
  · exact t3 (d2 _ _ _ _) (d1 _ _) (d1 _ _) (by norm_num)
  · exact t3 (d2 _ _ _ _) (d1 _ _) (d1 _ _) (by norm_num)
lemma coll {a b c : Pt} (h : c ∈ line[ℝ, a, b]) :
    (a.2 - b.2) * c.1 + (b.1 - a.1) * c.2 + (a.1 * b.2 - a.2 * b.1) = 0 := by
  rw [← vsub_vadd c a, vadd_left_mem_affineSpan_pair] at h
  obtain ⟨r, hr⟩ := h
  have h1 : r * (b.1 - a.1) = c.1 - a.1 := by
    have := congrArg Prod.fst hr
    simp only [Prod.smul_fst, vsub_eq_sub, Prod.fst_sub, smul_eq_mul] at this
    exact this
  have h2 : r * (b.2 - a.2) = c.2 - a.2 := by
    have := congrArg Prod.snd hr
    simp only [Prod.smul_snd, vsub_eq_sub, Prod.snd_sub, smul_eq_mul] at this
    exact this
  linear_combination (b.2 - a.2) * h1 + (a.1 - b.1) * h2
lemma part5 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (hline : ∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) :
    ∃ P : MvPolynomial (Fin 12) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 4 ∧
      ∀ p ∈ Q3 A₁ A₂ A₃ T, MvPolynomial.eval ![p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2,
        p.2.1.1.1, p.2.1.1.2, p.2.1.2.1, p.2.1.2.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2.1,
        p.2.2.2.2] P = 0 := by
  refine ⟨Pc, ?_, Pc_deg, ?_⟩
  · intro h
    have := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] : Fin 12 → ℝ)) h
    simp only [Pc, map_sub, map_add, map_mul, MvPolynomial.eval_X, map_zero,
      Matrix.cons_val] at this
    norm_num at this
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ hp
    simp only [Q3, Finset.mem_filter] at hp
    obtain ⟨-, -, -, -, -, -, -, c, -, h1, h2, h3⟩ := hp
    have k1 := coll (hline _ h1)
    have k2 := coll (hline _ h2)
    have k3 := coll (hline _ h3)
    simp only [Pc, map_sub, map_add, map_mul, MvPolynomial.eval_X]
    simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((a2.2 - b2.2) * (b3.1 - a3.1) - (b2.1 - a2.1) * (a3.2 - b3.2)) * k1
      - ((a1.2 - b1.2) * (b3.1 - a3.1) - (b1.1 - a1.1) * (a3.2 - b3.2)) * k2
      + ((a1.2 - b1.2) * (b2.1 - a2.1) - (b1.1 - a1.1) * (a2.2 - b2.2)) * k3
theorem main : OMA.R_Green69_green_69_R5.H2 := by
  intro A₁ A₂ A₃ T _ _ _ hT hline u1 u2 u3
  exact ⟨part1 hT u1 u2 u3, part2 hT u1 u2 u3, part3 A₁ A₂ A₃ T, part4 A₁ A₂ A₃ T,
    part5 A₁ A₂ A₃ T hline⟩
end OMA.P_Green69_green_69_R5_H2
theorem OMA.MomentsSolution : OMA.R_Green69_green_69_R5.H2 :=
  OMA.P_Green69_green_69_R5_H2.main
end
section
namespace OMA.R_Erdos101_erdos_101_R1
open EuclideanGeometry MvPolynomial Filter Asymptotics
open scoped Classical Finset Polynomial
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card ≤ n → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ((linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard : ℝ) ≤ ε * (n : ℝ)^2
lemma four_lines_finite (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩
lemma four_points {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2
lemma line_through {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) {p q : (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne
lemma pencil_bound {S : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {p : (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp
lemma pair_bound {S : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  have hcount : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hs : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = A.card * 4 := by
    simp [Finset.sum_congr rfl (fun L hL => four_points (hA L hL))]
  calc
    12 * A.card = 3 * (A.card * 4) := by omega
    _ = 3 * ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card := by rw [← hcount, hs]
    _ = ∑ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ S, (S.card - 1) := Finset.sum_le_sum fun p hp => pencil_bound hA hp
    _ = S.card * (S.card - 1) := by simp
lemma capture_one (h1 : H1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
        (mark : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))),
        N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        (∀ L ∈ A, mark L ∈ S ∧ mark L ∈ L) →
        δ * (S.card : ℝ)^2 ≤ A.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, η * (S.card : ℝ)^2 ≤ B.card ∧
            ∀ L ∈ B, eval (fun i => mark L i) F = 0 := by
  let τ := δ / 2
  have hτ : 0 < τ := half_pos hδ
  obtain ⟨d, c, hc, N, hinv⟩ := h1 τ hτ
  refine ⟨d, c * τ, mul_pos hc hτ, max N 1, ?_⟩
  intro S A mark hN hS hA hmark hdense
  let n : ℝ := S.card
  have hn : 0 < n := by
    have := (le_max_right N 1).trans hN
    dsimp [n]
    exact_mod_cast (show 0 < S.card by omega)
  let fiber := fun p : (EuclideanSpace ℝ (Fin 2)) => A.filter (fun L => mark L = p)
  let w := fun p : (EuclideanSpace ℝ (Fin 2)) => ((fiber p).card : ℝ)
  let T := S.filter (fun p => τ * n ≤ w p)
  have hTS : T ⊆ S := Finset.filter_subset ..
  have hmaps : Set.MapsTo mark (A : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun L hL => (hmark L hL).1
  have hsum : ∑ p ∈ S, w p = (A.card : ℝ) := by
    dsimp [w, fiber]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hcap (p) (hp : p ∈ S) : w p ≤ n := by
    have hsub : fiber p ⊆ A.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLA, hLp⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hLA, hLp ▸ (hmark L hLA).2⟩
    have hcard := Finset.card_le_card hsub
    have hpencil := pencil_bound hA hp
    dsimp only [w, n]
    exact_mod_cast (show (fiber p).card ≤ S.card by omega)
  have hhot : τ * n ≤ (T.card : ℝ) := by
    have hTsum : (∑ p ∈ T, w p) ≤ T.card * n := by
      calc
        _ ≤ ∑ _p ∈ T, n := Finset.sum_le_sum fun p hp => hcap p (hTS hp)
        _ = _ := by simp
    have hlight : (∑ p ∈ S \ T, w p) ≤ n * (τ * n) := by
      calc
        _ ≤ ∑ _p ∈ S \ T, τ * n := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := Finset.mem_sdiff.mp hp
          exact le_of_not_ge fun h => hp'.2 (Finset.mem_filter.mpr ⟨hp'.1, h⟩)
        _ = ((S \ T).card : ℝ) * (τ * n) := by simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hτ.le hn.le)
          dsimp only [n]
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := S) (t := T))
    have htotal := Finset.sum_sdiff hTS (f := w)
    rw [hsum] at htotal
    change δ * n^2 ≤ (A.card : ℝ) at hdense
    have htwice : δ = τ + τ := by dsimp [τ]; ring
    exact (le_of_mul_le_mul_right (a := n) (by nlinarith only [htotal, hlight, hTsum, hdense, htwice]) hn)
  have hstars (p) (hp : p ∈ T) :
      ∃ C : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), τ * S.card ≤ C.card ∧
        ∀ L ∈ C, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨fiber p, (Finset.mem_filter.mp hp).2, ?_⟩
    intro L hL
    obtain ⟨hLA, heq⟩ := Finset.mem_filter.mp hL
    exact ⟨heq ▸ (hmark L hLA).2, hA L hLA⟩
  obtain ⟨F, hF, hdeg, hmany⟩ :=
    hinv S T ((le_max_left N 1).trans hN) hTS hS hhot hstars
  let G := T.filter (fun p => eval (fun i => p i) F = 0)
  let B := A.filter (fun L => mark L ∈ G)
  have hgoodmass : ∑ p ∈ G, w p = (B.card : ℝ) := by
    dsimp only [B, w, fiber]
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter A G mark
  refine ⟨F, hF, hdeg, B, Finset.filter_subset .., ?_, ?_⟩
  · change c * n ≤ (G.card : ℝ) at hmany
    calc
      (c * τ) * (S.card : ℝ)^2 = (c * n) * (τ * n) := by dsimp [n]; ring
      _ ≤ (G.card : ℝ) * (τ * n) := mul_le_mul_of_nonneg_right hmany (mul_nonneg hτ.le hn.le)
      _ = ∑ _p ∈ G, τ * n := by simp
      _ ≤ ∑ p ∈ G, w p := Finset.sum_le_sum fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      _ = _ := hgoodmass
  · intro L hL
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hL).2).2
lemma capture_many (h1 : H1) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
        (mark : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))),
        N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        (∀ i, ∀ L ∈ A, mark i L ∈ S ∧ mark i L ∈ L) →
        δ * (S.card : ℝ)^2 ≤ A.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, η * (S.card : ℝ)^2 ≤ B.card ∧
            ∀ L ∈ B, ∀ i, eval (fun j => mark i L j) F = 0 := by
  induction k with
  | zero =>
    refine ⟨0, δ, hδ, 0, ?_⟩
    intro S A mark _ _ _ _ hA
    exact ⟨1, one_ne_zero, (by simp), A, Finset.Subset.rfl, hA, fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨d, α, hα, N, hfirst⟩ := ih
    obtain ⟨e, β, hβ, M, hlast⟩ := capture_one h1 α hα
    refine ⟨d + e, β, hβ, max N M, ?_⟩
    intro S A mark hN hS hA hp hdense
    obtain ⟨F, hF, hFd, B, hBA, hB, hroots⟩ :=
      hfirst S A (fun i => mark i.castSucc) ((le_max_left N M).trans hN)
        hS hA (fun i => hp i.castSucc) hdense
    obtain ⟨G, hG, hGe, C, hCB, hC, hlastroot⟩ :=
      hlast S B (mark (Fin.last k)) ((le_max_right N M).trans hN) hS
        (fun L hL => hA L (hBA hL)) (fun L hL => hp _ L (hBA hL)) hB
    refine ⟨F * G, mul_ne_zero hF hG, (totalDegree_mul F G).trans (Nat.add_le_add hFd hGe),
      C, hCB.trans hBA, hC, ?_⟩
    intro L hL i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hlastroot L hL]
    · simp [hroots L (hCB hL) j]
lemma enumerate_four {S : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ mark : Fin 4 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)),
      (∀ i, ∀ L ∈ A, mark i L ∈ S ∧ mark i L ∈ L) ∧
      ∀ L ∈ A, ∀ p ∈ S, p ∈ L → ∃ i, mark i L = p := by
  let U (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := S.filter (fun p => p ∈ L)
  let mark (i : Fin 4) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : (EuclideanSpace ℝ (Fin 2)) :=
    if hL : L ∈ A then
      ((Finset.equivFinOfCardEq (s := U L) (four_points (hA L hL))).symm i).val
    else 0
  refine ⟨mark, ?_, ?_⟩
  · intro i L hL
    simp only [mark, dif_pos hL]
    exact Finset.mem_filter.mp (Subtype.property _)
  · intro L hL p hp hpL
    let e : U L ≃ Fin 4 := Finset.equivFinOfCardEq (four_points (hA L hL))
    let a : U L := ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩
    refine ⟨e a, ?_⟩
    simpa only [mark, dif_pos hL] using congrArg Subtype.val (e.symm_apply_apply a)
lemma mem_after_restriction {S T : Finset (EuclideanSpace ℝ (Fin 2))} (hTS : T ⊆ S) {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) (hkeep : ∀ p ∈ S, p ∈ L → p ∈ T) :
    L ∈ linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨⟨a, ha, b, hb, hab, he⟩, hcard⟩ := hL
  have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
  refine ⟨⟨a, hkeep a ha haL, b, hkeep b hb hbL, hab, he⟩, ?_⟩
  have hinter : (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ T = (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ S :=
    Set.ext fun p => ⟨fun h => ⟨h.1, hTS h.2⟩, fun h => ⟨h.1, hkeep p h.2 h.1⟩⟩
  rw [hinter]
  exact hcard
lemma delete_points_bound {S T : Finset (EuclideanSpace ℝ (Fin 2))} (hTS : T ⊆ S) :
    3 * (linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤
      3 * (linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))).ncard + (S \ T).card * (S.card - 1) := by
  let A := (four_lines_finite S).toFinset
  let B := (four_lines_finite T).toFinset
  let through := fun p : (EuclideanSpace ℝ (Fin 2)) => A.filter (fun L => p ∈ L)
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun _ hL => (four_lines_finite S).mem_toFinset.mp hL
  have cover : A ⊆ B ∪ (S \ T).biUnion through := by
    intro L hL
    by_cases hkeep : ∀ p ∈ S, p ∈ L → p ∈ T
    · exact Finset.mem_union_left _ ((four_lines_finite T).mem_toFinset.mpr
        (mem_after_restriction hTS (hA L hL) hkeep))
    · push Not at hkeep
      obtain ⟨p, hp, hpL, hdel⟩ := hkeep
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_sdiff.mpr ⟨hp, hdel⟩, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩)
  have hsum : 3 * (∑ p ∈ S \ T, (through p).card) ≤ (S \ T).card * (S.card - 1) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ S \ T, (S.card - 1) :=
        Finset.sum_le_sum fun p hp => pencil_bound hA (Finset.mem_sdiff.mp hp).1
      _ = _ := by simp
  have hcount := (Finset.card_le_card cover).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_biUnion_le ..) B.card))
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S),
    Set.ncard_eq_toFinset_card _ (four_lines_finite T)]
  change 3 * A.card ≤ 3 * B.card + (S \ T).card * (S.card - 1)
  omega
lemma max_pair_bound (n : ℕ) : 12 * Erdos101.numLinesWithFourPointMax n ≤ n * (n - 1) := by
  rw [mul_comm 12, ← Nat.le_div_iff_mul_le (by decide : 0 < 12)]
  apply csSup_le'
  rintro b ⟨S, hcard, hfin, _, rfl⟩
  let T := hfin.toFinset
  have he : (T : Set (EuclideanSpace ℝ (Fin 2))) = S := hfin.coe_toFinset
  have hTcard : T.card = n := by simpa [T, ← Set.ncard_eq_toFinset_card] using hcard
  let lineFin := four_lines_finite T
  have h := pair_bound (S := T) (A := lineFin.toFinset)
    (fun _ hL => lineFin.mem_toFinset.mp hL)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 12), mul_comm]
  rw [← he, Set.ncard_eq_toFinset_card _ lineFin, ← hTcard]
  exact h
lemma degree_substitution {σ : Type*} (F : MvPolynomial σ ℝ) (u : σ → Polynomial ℝ)
    (hu : ∀ i, (u i).natDegree ≤ 1) :
    ((eval₂Hom Polynomial.C u) F).natDegree ≤ F.totalDegree := by
  let φ := eval₂Hom Polynomial.C u
  have he : φ F = ∑ v ∈ F.support, φ (monomial v (F.coeff v)) := by
    simpa only [map_sum] using congrArg φ F.as_sum
  change (φ F).natDegree ≤ _
  rw [he]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro v hv
  change ((eval₂Hom Polynomial.C u) (monomial v (F.coeff v))).natDegree ≤ _
  rw [eval₂Hom_monomial]
  calc
    _ ≤ (Polynomial.C (F.coeff v)).natDegree +
        (v.prod (fun i e => (u i)^e)).natDegree := Polynomial.natDegree_mul_le
    _ = (v.prod (fun i e => (u i)^e)).natDegree := by simp
    _ ≤ ∑ i ∈ v.support, ((u i)^(v i)).natDegree := Polynomial.natDegree_prod_le ..
    _ ≤ ∑ i ∈ v.support, v i := Finset.sum_le_sum fun i _ =>
      (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (v i) (hu i))
    _ ≤ F.totalDegree := le_totalDegree hv
lemma eval_substitution {σ : Type*} (F : MvPolynomial σ ℝ) (u : σ → Polynomial ℝ) (t : ℝ) :
    (((eval₂Hom Polynomial.C u) F).eval t) = eval (fun i => (u i).eval t) F := by
  exact (polynomial_eval_eval₂ Polynomial.C u F).trans (by
    have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext; simp
    rw [he, eval₂_id])
lemma eq_zero_of_many_roots {U : Finset (EuclideanSpace ℝ (Fin 2))} {i : Fin 2} {g : Polynomial ℝ}
    (hproj : Set.InjOn (fun p : (EuclideanSpace ℝ (Fin 2)) => p i) (U : Set (EuclideanSpace ℝ (Fin 2))))
    (hroot : ∀ p ∈ U, g.eval (p i) = 0) (hsize : g.natDegree < U.card) : g = 0 := by
  by_contra hn
  have hsub : (U.image (fun p => p i)).val ⊆ g.roots := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact (Polynomial.mem_roots hn).mpr (hroot p hp)
  have h := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injOn hproj] at h
  omega
lemma charts {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (∃ b : ℝ, ∀ p : (EuclideanSpace ℝ (Fin 2)), p ∈ L ↔ p 1 = b) ∨
    (∃ m b : ℝ, ∀ p : (EuclideanSpace ℝ (Fin 2)), p ∈ L ↔ p 0 = m * p 1 + b) := by
  obtain ⟨⟨a, _, b, _, hne, rfl⟩, _⟩ := hL
  have param (p : (EuclideanSpace ℝ (Fin 2))) : p ∈ line[ℝ, a, b] ↔
      ∃ t : ℝ, ∀ i, p i = a i + t * (b i - a i) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, fun i => ?_⟩
      simp [AffineMap.lineMap_apply_module]
      ring
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      ext i
      simp [AffineMap.lineMap_apply_module]
      rw [ht i]
      ring
  by_cases hy : b 1 = a 1
  · have hx : b 0 - a 0 ≠ 0 := by
      intro he
      apply hne
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp he).symm
      · exact hy.symm
    left
    refine ⟨a 1, fun p => (param p).trans ?_⟩
    constructor
    · rintro ⟨t, ht⟩
      simpa [hy] using ht 1
    · intro hp
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      intro i
      fin_cases i
      · dsimp; field_simp; ring
      · simpa [hy] using hp
  · have hd : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr hy
    let m := (b 0 - a 0) / (b 1 - a 1)
    have hm : m * (b 1 - a 1) = b 0 - a 0 := div_mul_cancel₀ _ hd
    right
    refine ⟨m, a 0 - m * a 1, fun p => (param p).trans ?_⟩
    constructor
    · rintro ⟨t, ht⟩
      rw [ht 0, ht 1]
      linear_combination -t * hm
    · intro hp
      let t := (p 1 - a 1) / (b 1 - a 1)
      have ht : t * (b 1 - a 1) = p 1 - a 1 := div_mul_cancel₀ _ hd
      refine ⟨t, ?_⟩
      intro i
      fin_cases i
      · dsimp
        linear_combination hp + m * ht - t * hm
      · dsimp
        linarith
lemma coordinates_eq {a b : (EuclideanSpace ℝ (Fin 2))} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
lemma unique_eval (Q : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    ((uniqueAlgEquiv ℝ (Fin 1)) Q).eval t = eval (fun _ => t) Q := by
  simpa only [uniqueAlgEquiv_apply, coe_eval₂Hom, Polynomial.eval_X] using
    eval_substitution Q (fun _ => Polynomial.X) t
lemma line_code {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) (hd : F.totalDegree < 4)
    (hS : ∀ p ∈ S, eval (fun i => p i) F = 0) :
    let P := (finSuccEquiv ℝ 1) F
    let g := (uniqueAlgEquiv ℝ (Fin 1)) P.leadingCoeff
    ∃ z ∈ P.roots.toFinset.disjSum g.roots.toFinset, ∀ p : (EuclideanSpace ℝ (Fin 2)), p ∈ L ↔ match z with
      | .inl q => p 0 = eval (fun _ => p 1) q
      | .inr b => p 1 = b := by
  let P := (finSuccEquiv ℝ 1) F
  let g := (uniqueAlgEquiv ℝ (Fin 1)) P.leadingCoeff
  change ∃ z ∈ P.roots.toFinset.disjSum g.roots.toFinset, ∀ p : (EuclideanSpace ℝ (Fin 2)), p ∈ L ↔ match z with
      | .inl q => p 0 = eval (fun _ => p 1) q
      | .inr b => p 1 = b
  have hP : P ≠ 0 := fun h => hF ((finSuccEquiv ℝ 1).injective
    (h.trans (map_zero (finSuccEquiv ℝ 1)).symm))
  have hg : g ≠ 0 := fun h => (Polynomial.leadingCoeff_ne_zero.mpr hP)
    ((uniqueAlgEquiv ℝ (Fin 1)).injective (h.trans (map_zero (uniqueAlgEquiv ℝ (Fin 1))).symm))
  let U := S.filter (fun p => p ∈ L)
  have hU : U.card = 4 := four_points hL
  obtain ⟨b, hlevel⟩ | ⟨m, b, hgraph⟩ := charts hL
  · let e := eval (fun _ : Fin 1 => b)
    have hx (x : ℝ) : (P.map e).eval x = eval (Fin.cases x (fun _ : Fin 1 => b)) F := by
      calc
        _ = e (P.eval (C x)) := by
          simpa only [e, eval_C] using Polynomial.eval_map_apply (p := P) e (C x)
        _ = _ := by
          simpa only [e, P, eval_C] using
            eval_polynomial_eval_finSuccEquiv (x := fun _ : Fin 1 => b) F (C x)
    have hconst (p : (EuclideanSpace ℝ (Fin 2))) (hp : p ∈ U) : p 1 = b := (hlevel p).mp (Finset.mem_filter.mp hp).2
    have hsmall : (P.map e).natDegree < U.card := by
      rw [hU]
      exact Polynomial.natDegree_map_le.trans_lt
        ((natDegree_finSuccEquiv F ▸ degreeOf_le_totalDegree F 0).trans_lt hd)
    have hzero : P.map e = 0 := by
      apply eq_zero_of_many_roots (U := U) (i := 0) _ _ hsmall
      · intro a ha c hc heq
        exact coordinates_eq heq ((hconst _ ha).trans (hconst _ hc).symm)
      · intro p hp
        rw [hx]
        have heq : (fun i => Fin.cases (p 0) (fun _ : Fin 1 => b) i) = fun i => p i := by
          funext i
          fin_cases i
          · rfl
          · exact (hconst p hp).symm
        rw [heq]
        exact hS p (Finset.mem_filter.mp hp).1
    have hg0 : g.eval b = 0 := by
      rw [show g.eval b = e P.leadingCoeff from unique_eval _ _]
      have hh := congrArg (fun W : Polynomial ℝ => W.coeff P.natDegree) hzero
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.leadingCoeff] using hh
    refine ⟨.inr b, ?_, hlevel⟩
    simpa using (Polynomial.mem_roots hg).mpr hg0
  · let q : MvPolynomial (Fin 1) ℝ := C m * X 0 + C b
    let u : Fin 2 → Polynomial ℝ :=
      Fin.cases (Polynomial.C m * Polynomial.X + Polynomial.C b) (fun _ => Polynomial.X)
    let W := (eval₂Hom Polynomial.C u) F
    have hu (i : Fin 2) : (u i).natDegree ≤ 1 := by
      fin_cases i
      · change (Polynomial.C m * Polynomial.X + Polynomial.C b).natDegree ≤ 1
        exact Polynomial.natDegree_add_le_of_degree_le
          (by simpa using (Polynomial.natDegree_mul_le (p := Polynomial.C m) (q := Polynomial.X)))
          (by simp)
      · change (Polynomial.X : Polynomial ℝ).natDegree ≤ 1
        simp
    have hxy (p : (EuclideanSpace ℝ (Fin 2))) (hp : p ∈ U) : p 0 = m * p 1 + b :=
      (hgraph p).mp (Finset.mem_filter.mp hp).2
    have hW : W = 0 := by
      apply eq_zero_of_many_roots (U := U) (i := 1)
      · intro a ha c hc he
        apply coordinates_eq _ he
        exact (hxy _ ha).trans ((congrArg (fun y => m*y+b) he).trans (hxy _ hc).symm)
      · intro p hp
        rw [show W.eval (p 1) = _ from eval_substitution F u (p 1)]
        have he : (fun i => (u i).eval (p 1)) = fun i => p i := by
          funext i
          fin_cases i
          · simpa [u] using (hxy p hp).symm
          · exact Polynomial.eval_X
        rw [he]
        exact hS p (Finset.mem_filter.mp hp).1
      · rw [hU]
        exact (degree_substitution F u hu).trans_lt hd
    have hroot : P.eval q = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [map_zero, eval_polynomial_eval_finSuccEquiv]
      have he : (fun i => Fin.cases (eval y q) y i) = fun i => (u i).eval (y 0) := by
        funext i
        fin_cases i
        · simp [q, u]
        · exact (Polynomial.eval_X (x := y 0)).symm
      rw [he, ← eval_substitution F u (y 0)]
      change W.eval (y 0) = 0
      rw [hW, Polynomial.eval_zero]
    refine ⟨.inl q, ?_, ?_⟩
    · simpa using (Polynomial.mem_roots hP).mpr hroot
    · intro p
      simpa [q] using hgraph p
theorem four_lines_on_cubic (S : Finset (EuclideanSpace ℝ (Fin 2))) (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0)
    (hd : F.totalDegree ≤ 3) (hS : ∀ p ∈ S, eval (fun i => p i) F = 0) :
    (linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤ F.totalDegree := by
  let P := (finSuccEquiv ℝ 1) F
  let g := (uniqueAlgEquiv ℝ (Fin 1)) P.leadingCoeff
  let codes := P.roots.toFinset.disjSum g.roots.toFinset
  let A := (four_lines_finite S).toFinset
  have hP : P ≠ 0 := fun h => hF ((finSuccEquiv ℝ 1).injective
    (h.trans (map_zero (finSuccEquiv ℝ 1)).symm))
  let carrier (z : MvPolynomial (Fin 1) ℝ ⊕ ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | match z with
    | .inl q => p 0 = eval (fun _ => p 1) q
    | .inr b => p 1 = b}
  have h (L : A) : ∃ z ∈ codes, ∀ p : (EuclideanSpace ℝ (Fin 2)), p ∈ L.val ↔ p ∈ carrier z :=
    line_code ((four_lines_finite S).mem_toFinset.mp L.property) F hF (by omega) hS
  choose z hz hdesc using h
  let enc (L : A) : codes := ⟨z L, hz L⟩
  have hinj : Function.Injective enc := by
    intro L M he
    have hcode : z L = z M := congrArg Subtype.val he
    exact Subtype.ext (SetLike.ext fun p =>
      (hdesc L p).trans (hcode ▸ (hdesc M p).symm))
  have hcount : A.card ≤ codes.card := by simpa using Fintype.card_le_of_injective enc hinj
  have hdeg : g.natDegree ≤ P.leadingCoeff.totalDegree := by
    exact degree_substitution P.leadingCoeff (fun _ => Polynomial.X) (by simp)
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl := totalDegree_coeff_finSuccEquiv_add_le F P.natDegree hlead
  change P.leadingCoeff.totalDegree + P.natDegree ≤ F.totalDegree at hl
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
  calc
    A.card ≤ codes.card := hcount
    _ = P.roots.toFinset.card + g.roots.toFinset.card := Finset.card_disjSum ..
    _ ≤ P.natDegree + g.natDegree := Nat.add_le_add
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' g))
    _ ≤ F.totalDegree := by omega
theorem four_lines_near_cubic (S : Finset (EuclideanSpace ℝ (Fin 2))) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F ≠ 0) (hd : F.totalDegree ≤ 3) :
    3 * (linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤
      3 * F.totalDegree +
        (S.filter (fun p => eval (fun i => p i) F ≠ 0)).card * (S.card - 1) := by
  let T := S.filter (fun p => eval (fun i => p i) F = 0)
  have ht := four_lines_on_cubic T F hF hd (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hdel := delete_points_bound (show T ⊆ S from Finset.filter_subset ..)
  have he : S \ T = S.filter (fun p => eval (fun i => p i) F ≠ 0) := by
    ext p
    by_cases hp : p ∈ S <;> simp [hp, T]
  rw [he] at hdel
  omega
theorem littleO_near_cubics (S : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (F : ℕ → MvPolynomial (Fin 2) ℝ)
    (hcard : ∀ n, (S n).card ≤ n) (hnonzero : ∀ n, F n ≠ 0)
    (hdeg : ∀ n, (F n).totalDegree ≤ 3)
    (hexceptions : (fun n => (((S n).filter (fun p => eval (fun i => p i) (F n) ≠ 0)).card : ℝ))
      =o[atTop] (fun n => (n : ℝ))) :
    (fun n => ((linesWithPointsFor 4 (↑(S n) : Set (EuclideanSpace ℝ (Fin 2)))).ncard : ℝ))
      =o[atTop] (fun n => (n : ℝ)^2) := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (9 / ε)
  filter_upwards [eventually_ge_atTop (max K 1), hexceptions.bound hε] with n hn hsmall
  let k := ((S n).filter (fun p => eval (fun i => p i) (F n) ≠ 0)).card
  let q := (linesWithPointsFor 4 (↑(S n) : Set (EuclideanSpace ℝ (Fin 2)))).ncard
  change ‖(k : ℝ)‖ ≤ ε * ‖(n : ℝ)‖ at hsmall
  change ‖(q : ℝ)‖ ≤ ε * ‖(n : ℝ)^2‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hsmall
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hnear : 3 * q ≤ 9 + k * n := by
    have h := four_lines_near_cubic (S n) (F n) (hnonzero n) (hdeg n)
    change 3 * q ≤ 3 * (F n).totalDegree + k * ((S n).card - 1) at h
    exact h.trans (Nat.add_le_add (by have := hdeg n; omega)
      (Nat.mul_le_mul_left k ((Nat.sub_le ..).trans (hcard n))))
  have hr : 3 * (q : ℝ) ≤ 9 + (k : ℝ) * n := by exact_mod_cast hnear
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnK : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
  have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn1)]
  have hconst : (9 : ℝ) ≤ ε * (n : ℝ)^2 :=
    (by linarith [(div_lt_iff₀ hε).mp hK] : (9 : ℝ) ≤ ε * K).trans
      (mul_le_mul_of_nonneg_left (hnK.trans hsq) hε.le)
  have hkn := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  nlinarith only [hr, hconst, hkn]
lemma all_degrees_bound (h2 : H2) (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card ≤ n → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
        ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
          (∀ p ∈ S, eval (fun i => p i) F = 0) →
          ((linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard : ℝ) ≤ ε * (n : ℝ)^2 := by
  obtain ⟨N, hhigh⟩ := h2 d ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (3 / ε)
  refine ⟨max N (max K 1), ?_⟩
  intro n hn S hSn hS F hF hd hzero
  by_cases hsmall : F.totalDegree ≤ 3
  · have hk : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show K ≤ n by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn1)]
    calc
      _ ≤ (3 : ℝ) := by exact_mod_cast (four_lines_on_cubic S F hF hsmall hzero).trans hsmall
      _ ≤ ε * K := by linarith [(div_lt_iff₀ hε).mp hK]
      _ ≤ ε * (n : ℝ)^2 := mul_le_mul_of_nonneg_left (hk.trans hsq) hε.le
  · exact hhigh n (le_trans (le_max_left ..) hn) S hSn hS F hF (by omega) hd hzero
lemma configuration_bound (h1 : H1) (h2 : H2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      ((linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard : ℝ) ≤ ε * (S.card : ℝ)^2 := by
  obtain ⟨d, η, hη, N, hcap⟩ := capture_many h1 4 ε hε
  obtain ⟨M, halg⟩ := all_degrees_bound h2 d (η / 2) (half_pos hη)
  refine ⟨max (max N M) 1, ?_⟩
  intro S hn hS
  have hN := (le_max_left N M).trans ((le_max_left _ 1).trans hn)
  have hM := (le_max_right N M).trans ((le_max_left _ 1).trans hn)
  have hpos : 0 < (S.card : ℝ) := by
    have hh := (le_max_right (max N M) 1).trans hn
    exact_mod_cast (show 0 < S.card by omega)
  let hfin := four_lines_finite S
  let A := hfin.toFinset
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hL => hfin.mem_toFinset.mp hL
  rw [Set.ncard_eq_toFinset_card _ hfin]
  by_contra! hlarge
  obtain ⟨mark, hpoints, hcover⟩ := enumerate_four hA
  obtain ⟨F, hF, hdeg, B, hBA, hB, hzero⟩ := hcap S A mark hN hS hA hpoints hlarge.le
  let T := S.filter (fun p => eval (fun j => p j) F = 0)
  have hTS : T ⊆ S := Finset.filter_subset ..
  have hsub : B ⊆ (four_lines_finite T).toFinset := by
    intro L hL
    apply (four_lines_finite T).mem_toFinset.mpr
    apply mem_after_restriction hTS (hA L (hBA hL))
    intro p hp hpL
    obtain ⟨i, hi⟩ := hcover L (hBA hL) p hp hpL
    exact Finset.mem_filter.mpr ⟨hp, hi ▸ hzero L hL i⟩
  have hub := halg S.card hM T (Finset.card_le_card hTS) (hS.subset hTS) F hF hdeg
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)] at hub
  have hcard : (B.card : ℝ) ≤ ((four_lines_finite T).toFinset.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have himpossible := hB.trans (hcard.trans hub)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hη) (sq_pos_of_pos hpos))) himpossible
theorem main : H1 → H2 → Erdos101.Goal := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hbound⟩ := configuration_bound h1 h2 ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ)^2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T := hfin.toFinset
    have he : (T : Set (EuclideanSpace ℝ (Fin 2))) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    apply Nat.le_floor
    have h := hbound T (hTcard ▸ hn) (he ▸ hS)
    simpa only [he, hTcard] using h
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))
end OMA.R_Erdos101_erdos_101_R1
end
section
namespace OMA.R_Erdos101_erdos_101_R3
open EuclideanGeometry Filter Asymptotics
open scoped Classical
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card →
    NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
    S.card ^ 2 ≤ s * (linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard →
    ∃ T B : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ B ⊆ T ∧ S.card ≤ 4 * s * T.card ∧
      B.card ^ 2 ≤ 4096 * s ^ 3 * T.card ∧
      T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))).ncard ∧
      ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ T.card →
    NonCollinearFor 5 (T : Set (EuclideanSpace ℝ (Fin 2))) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    s * (linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))).ncard < T.card ^ 2
theorem main : H1 → H2 → Erdos101.Goal := by
  intro extract sparse
  apply IsLittleO.of_bound
  intro ε ep
  obtain ⟨s,inv⟩ := exists_nat_gt (1 / ε)
  have pos : (0 : ℝ) < s := (one_div_pos.mpr ep).trans inv
  have sp := Nat.cast_pos.mp pos
  have prod : 1 ≤ ε * s := by simpa [mul_comm] using ((div_lt_iff₀ ep).mp inv).le
  obtain ⟨N,take⟩ := extract s sp
  obtain ⟨M,gap⟩ := sparse (4*s) (4096*s^3) (by positivity)
  filter_upwards [eventually_ge_atTop (max N (4*s*M))] with n large
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ)^2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨U,uc,finite,cap,rfl⟩
    let S := finite.toFinset
    have eq : (S : Set (EuclideanSpace ℝ (Fin 2))) = U := finite.coe_toFinset
    have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
    have small : s * (linesWithPointsFor 4 U).ncard < n^2 := by
      by_contra! dense
      obtain ⟨T,B,ts,bt,size,cheap,count,generated⟩ := take S
        (sc ▸ (le_max_left ..).trans large) (eq ▸ cap) (by simpa only [eq,sc] using dense)
      rw [sc] at size
      have mt := Nat.le_of_mul_le_mul_left (((le_max_right ..).trans large).trans size)
        (show 0 < 4*s by positivity)
      have tcap := NonCollinearFor.subset (Finset.coe_subset.mpr ts) (show NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) from eq ▸ cap)
      exact (gap T B mt tcap bt cheap generated).not_ge count
    apply Nat.le_floor
    have rr : (s : ℝ) * (linesWithPointsFor 4 U).ncard ≤ (n : ℝ)^2 := by exact_mod_cast small.le
    apply le_of_mul_le_mul_left (a := (s : ℝ)) _ pos
    calc (s : ℝ) * (linesWithPointsFor 4 U).ncard ≤ (n : ℝ)^2 := rr
         _ = 1 * (n : ℝ)^2 := (one_mul _).symm
         _ ≤ (ε * s) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right prod (sq_nonneg _)
         _ = s * (ε * (n : ℝ)^2) := by ring
  exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))
end OMA.R_Erdos101_erdos_101_R3
end
section
namespace OMA.R_Erdos101_erdos_101_R1_H1_R1
open EuclideanGeometry MvPolynomial
open scoped Classical
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S U : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card → U ⊆ S → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
    ∀ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), δ*(S.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧ 3 ≤ (U.filter (fun p => p ∈ L)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c*S.card ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card
def H2 : Prop :=
  ∀ d : ℕ, ∀ τ : ℝ, 0 < τ → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      (∀ p ∈ T, eval (fun i => p i) F ≠ 0) → τ*S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), τ*S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
        c*S.card ≤ (T.filter (fun p => eval (fun i => p i) G = 0)).card
lemma product_gain (S : Finset (EuclideanSpace ℝ (Fin 2))) (F G : MvPolynomial (Fin 2) ℝ) :
    (S.filter (fun p => eval (fun i => p i) F = 0)).card +
      ((S.filter (fun p => eval (fun i => p i) F ≠ 0)).filter (fun p => eval (fun i => p i) G = 0)).card =
      (S.filter (fun p => eval (fun i => p i) (F*G) = 0)).card := by
  let C := S.filter (fun p => eval (fun i => p i) F = 0)
  let D := (S.filter (fun p => eval (fun i => p i) F ≠ 0)).filter (fun p => eval (fun i => p i) G = 0)
  have hd : Disjoint C D := Finset.disjoint_left.mpr (fun _ hx hy =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_filter.mp hx).2)
  have he : C ∪ D = S.filter (fun p => eval (fun i => p i) (F*G) = 0) := by
    ext p
    simp only [C,D,Finset.mem_union,Finset.mem_filter,map_mul,mul_eq_zero]
    tauto
  exact (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card he)
theorem two_points_on_curve (hunmarked : H1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D N : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ D ∧
          ((A.filter (fun L => 3 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F ≠ 0)).card)).card : ℝ)
            < δ*(S.card : ℝ)^2 := by
  classical
  obtain ⟨d,c,hc,N,hN⟩ := hunmarked δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  refine ⟨k*d,max 1 N,?_⟩
  intro S hn hcap A hA
  let n : ℝ := S.card
  have hn₀ : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < S.card by omega)
  let outside (F : MvPolynomial (Fin 2) ℝ) := S.filter (fun p => eval (fun i => p i) F ≠ 0)
  let mass (F : MvPolynomial (Fin 2) ℝ) : ℝ := (S.filter (fun p => eval (fun i => p i) F = 0)).card
  let bad (F : MvPolynomial (Fin 2) ℝ) :=
    A.filter (fun L => 3 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F ≠ 0)).card)
  have iterate (j : ℕ) : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ j*d ∧
      (((bad F).card : ℝ) < δ*n^2 ∨ (j : ℝ)*(c*n) ≤ mass F) := by
    induction j with
    | zero => exact ⟨1,one_ne_zero,by simp,Or.inr (by simp [mass])⟩
    | succ j ih =>
      obtain ⟨F,hF,hdeg,hstep⟩ := ih
      by_cases doneF : ((bad F).card : ℝ) < δ*n^2
      · exact ⟨F,hF,hdeg.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),Or.inl doneF⟩
      have hlines (L) (hL : L ∈ bad F) : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
          3 ≤ ((outside F).filter (fun p => p ∈ L)).card := by
        obtain ⟨hLA,hs⟩ := Finset.mem_filter.mp hL
        exact ⟨hA L hLA,by simpa [outside,Finset.filter_filter,and_comm] using hs⟩
      obtain ⟨G,hG,hdG,hgain⟩ := hN S (outside F) ((le_max_right ..).trans hn)
        (Finset.filter_subset ..) hcap (bad F) (le_of_not_gt doneF) hlines
      have he : mass F + (((outside F).filter (fun p => eval (fun i => p i) G = 0)).card : ℝ) =
          mass (F*G) := by dsimp [mass,outside]; exact_mod_cast product_gain S F G
      have hprev := hstep.resolve_left doneF
      refine ⟨F*G,mul_ne_zero hF hG,(totalDegree_mul F G).trans ?_,Or.inr ?_⟩
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hdeg hdG
      · change c*n ≤ _ at hgain
        push_cast
        linarith only [he,hprev,hgain]
  obtain ⟨F,hF,hdeg,hstep⟩ := iterate k
  refine ⟨F,hF,hdeg,hstep.resolve_right ?_⟩
  have hmax : mass F ≤ n := by dsimp [mass,n]; exact_mod_cast Finset.card_filter_le ..
  have hkc : 1 < (k:ℝ)*c := (div_lt_iff₀ hc).mp hk
  have hkn := mul_lt_mul_of_pos_right hkc hn₀
  intro hbad
  exact (not_le_of_gt (by simpa only [one_mul,mul_assoc] using hkn : n < (k:ℝ)*(c*n))) (hbad.trans hmax)
lemma marked_incidence_bound {S U : Finset (EuclideanSpace ℝ (Fin 2))} (hUS : U ⊆ S)
    {B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (∑ p ∈ U, (B.filter (fun L => p ∈ L)).card) ≤ 4*B.card := by
  have he : ∑ L ∈ B, (U.filter (fun p => p ∈ L)).card =
      ∑ p ∈ U, (B.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  rw [← he]
  calc
    _ ≤ ∑ _L ∈ B, 4 := Finset.sum_le_sum (fun L hL =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hUS)).trans_eq
        (OMA.R_Erdos101_erdos_101_R1.four_points (hB L hL)))
    _ = _ := by simp [mul_comm]
lemma discard_exceptional_points (τ : ℝ) (hτ : 0 < τ) (S T : Finset (EuclideanSpace ℝ (Fin 2))) (hTS : T ⊆ S)
    (hn : 0 < S.card) (hT : τ*S.card ≤ T.card) (F : MvPolynomial (Fin 2) ℝ)
    (hon : ((T.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) < (τ/4)*S.card)
    (B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hfew : (B.card : ℝ) < (τ^2/32)*(S.card : ℝ)^2) :
    ∃ W ⊆ T, (τ/2)*S.card ≤ W.card ∧ ∀ p ∈ W, eval (fun i => p i) F ≠ 0 ∧
      ((B.filter (fun L => p ∈ L)).card : ℝ) < (τ/2)*S.card := by
  classical
  let n : ℝ := S.card
  have hn₀ : 0 < n := by dsimp [n]; exact_mod_cast hn
  let onCurve := T.filter (fun p => eval (fun i => p i) F = 0)
  let many := T.filter (fun p => (τ/2)*n ≤ ((B.filter (fun L => p ∈ L)).card : ℝ))
  let W := T \ (onCurve ∪ many)
  have hbadprod : (many.card : ℝ)*((τ/2)*n) ≤ 4*(B.card : ℝ) := by
    calc
      _ = ∑ _p ∈ many, (τ/2)*n := by simp
      _ ≤ ∑ p ∈ many, ((B.filter (fun L => p ∈ L)).card : ℝ) :=
        Finset.sum_le_sum (fun _ hp => (Finset.mem_filter.mp hp).2)
      _ ≤ _ := by exact_mod_cast marked_incidence_bound ((Finset.filter_subset _ T).trans hTS) hB
  have hbad : (many.card : ℝ) < (τ/4)*n := by
    by_contra! hlarge
    have hl := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (τ/2)*n by positivity)
    change (B.card : ℝ) < (τ^2/32)*n^2 at hfew
    nlinarith only [hl,hbadprod,hfew]
  have hsub : T ⊆ (onCurve ∪ many) ∪ W := by
    intro p hp
    by_cases hm : p ∈ onCurve ∪ many
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,hm⟩)
  have hcard : T.card ≤ onCurve.card + many.card + W.card := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _))
  refine ⟨W,Finset.sdiff_subset,?_,?_⟩
  · have hsize : (T.card : ℝ) ≤ onCurve.card + many.card + W.card := by exact_mod_cast hcard
    change (onCurve.card : ℝ) < (τ/4)*n at hon
    change τ*n ≤ T.card at hT
    change (τ/2)*n ≤ W.card
    linarith
  · intro p hp
    obtain ⟨hpT,hout⟩ := Finset.mem_sdiff.mp hp
    constructor
    · exact fun h => hout (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT,h⟩))
    · exact lt_of_not_ge (fun h => hout (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpT,h⟩)))
lemma two_on_of_at_most_two_off {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) (F : MvPolynomial (Fin 2) ℝ)
    (hoff : ¬ 3 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F ≠ 0)).card) :
    2 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := S.filter (fun p => p ∈ L))
    (fun p => eval (fun i => p i) F = 0)
  rw [OMA.R_Erdos101_erdos_101_R1.four_points hL] at h
  simp only [Finset.filter_filter] at h
  have h' : (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card +
      (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F ≠ 0)).card = 4 := h
  omega
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H1 := by
  intro hunmarked hsecant τ hτ
  let δ := τ^2/32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨D,N,hN⟩ := two_points_on_curve hunmarked δ hδ
  obtain ⟨e,c,hc,M,hM⟩ := hsecant D (τ/2) (half_pos hτ)
  refine ⟨max D e,min (τ/4) c,lt_min (by positivity) hc,max 1 (max N M),?_⟩
  intro S T hn hTS hcap hT hstars
  let A := (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset
  have hA (L) : L ∈ A ↔ L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset
  obtain ⟨F,hF,hD,hfew⟩ := hN S (by omega) hcap A (fun L hL => (hA L).mp hL)
  by_cases hcapture : (τ/4)*S.card ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card
  · exact ⟨F,hF,hD.trans (le_max_left ..),
      (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)).trans hcapture⟩
  let B := A.filter (fun L => 3 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F ≠ 0)).card)
  have hB (L) (hL : L ∈ B) := (hA L).mp (Finset.mem_filter.mp hL).1
  obtain ⟨W,hWT,hW,hpW⟩ := discard_exceptional_points τ hτ S T hTS (by omega) hT F
    (lt_of_not_ge hcapture) B hB hfew
  obtain ⟨G,hG,he,hcaptured⟩ := hM S W (by omega) (hWT.trans hTS) hcap F hF hD
    (fun p hp => (hpW p hp).1) hW (by
      intro p hp
      obtain ⟨C,hCnum,hC⟩ := hstars p (hWT hp)
      refine ⟨C \ B,?_,?_⟩
      · have hsub : C ⊆ (C \ B) ∪ (B.filter (fun L => p ∈ L)) := by
          intro L hL
          by_cases hb : L ∈ B
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,(hC L hL).1⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL,hb⟩)
        have hreal : (C.card : ℝ) ≤ (C \ B).card + (B.filter (fun L => p ∈ L)).card := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
        linarith only [hreal,(hpW p hp).2,hCnum]
      · intro L hL
        obtain ⟨hcL,hbL⟩ := Finset.mem_sdiff.mp hL
        obtain ⟨hpL,hfour⟩ := hC L hcL
        exact ⟨hpL,hfour,two_on_of_at_most_two_off hfour F
          (fun h => hbL (Finset.mem_filter.mpr ⟨(hA L).mpr hfour,h⟩))⟩)
  refine ⟨G,hG,he.trans (le_max_right ..),?_⟩
  exact ((mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)).trans hcaptured).trans
    (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hWT))
lemma lines_meeting_points {S V : Finset (EuclideanSpace ℝ (Fin 2))} (hVS : V ⊆ S) {A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hV : ∀ L ∈ A, ∃ p ∈ V, p ∈ L) : A.card ≤ V.card*S.card := by
  classical
  let pencil (p : (EuclideanSpace ℝ (Fin 2))) := A.filter (fun L => p ∈ L)
  have hsub : A ⊆ V.biUnion pencil := by
    intro L hL
    obtain ⟨p,hp,he⟩ := hV L hL
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hL,he⟩⟩
  calc
    _ ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ V, S.card := Finset.sum_le_sum (fun p hp => by
      have h := OMA.R_Erdos101_erdos_101_R1.pencil_bound hA (hVS hp)
      change 3*(pencil p).card ≤ _ at h
      omega)
    _ = _ := by simp
theorem cases_of_marked_capture (capture : OMA.R_Erdos101_erdos_101_R1.H1) : H1 ∧ H2 := by
  classical
  constructor
  · intro δ hδ
    obtain ⟨d,c,hc,N,hN⟩ := OMA.R_Erdos101_erdos_101_R1.capture_one capture δ hδ
    refine ⟨d,c,hc,max 1 N,?_⟩
    intro S U hn hUS hcap A hdense hlines
    have hex (L) (hL : L ∈ A) : ∃ p ∈ U, p ∈ L := by
      have hs := (hlines L hL).2
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (U.filter (fun p => p ∈ L)).card by omega)
      exact ⟨p,Finset.mem_filter.mp hp⟩
    let mark (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := if h : L ∈ A then (hex L h).choose else 0
    have hmark L (hL : L ∈ A) : mark L ∈ U ∧ mark L ∈ L := by
      simpa [mark,hL] using (hex L hL).choose_spec
    obtain ⟨F,hF,hdeg,B,hBA,hnum,hzero⟩ := hN S A mark ((le_max_right ..).trans hn) hcap
      (fun L hL => (hlines L hL).1)
      (fun L hL => ⟨hUS (hmark L hL).1,(hmark L hL).2⟩) hdense
    let V := U.filter (fun p => eval (fun i => p i) F = 0)
    have hv : B.card ≤ V.card*S.card := lines_meeting_points ((Finset.filter_subset ..).trans hUS)
      (fun L hL => (hlines L (hBA hL)).1)
      (fun L hL => ⟨mark L,Finset.mem_filter.mpr ⟨(hmark L (hBA hL)).1,hzero L hL⟩,(hmark L (hBA hL)).2⟩)
    have hR : (B.card : ℝ) ≤ (V.card : ℝ)*S.card := by exact_mod_cast hv
    have hpos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    refine ⟨F,hF,hdeg,le_of_mul_le_mul_right (a := (S.card:ℝ)) ?_ hpos⟩
    nlinarith only [hnum,hR]
  · intro _ τ hτ
    obtain ⟨e,c,hc,N,hN⟩ := capture τ hτ
    refine ⟨e,c,hc,N,?_⟩
    intro S T hn hTS hcap _ _ _ _ hT hstars
    apply hN S T hn hTS hcap hT
    intro p hp
    obtain ⟨A,hnum,hA⟩ := hstars p hp
    exact ⟨A,hnum,fun L hL => ⟨(hA L hL).1,(hA L hL).2.1⟩⟩
end OMA.R_Erdos101_erdos_101_R1_H1_R1
end
section
namespace Erdos101OrderedGrid
open scoped Classical
abbrev Pos := ℕ × ℕ
def grid (n : ℕ) : Finset Pos := Finset.range n ×ˢ Finset.range n
def block (k : ℕ) (p : Pos) : Pos := (p.1/k,p.2/k)
def fiber (G : Finset Pos) (k : ℕ) (c : Pos) := G.filter (fun p => block k p = c)
def occupied (G : Finset Pos) (k : ℕ) := G.image (block k)
def good (G : Finset Pos) (k r : ℕ) := (occupied G k).filter (fun c => r ≤ (fiber G k c).card)
lemma fiber_card_le (G : Finset Pos) {k : ℕ} (hk : 0 < k) (c : Pos) :
    (fiber G k c).card ≤ k^2 := by
  let rem : Pos → Pos := fun p => (p.1 % k,p.2 % k)
  have hinj : Set.InjOn rem (fiber G k c : Finset Pos) := by
    intro p hp q hq he
    have h := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change p.1/k = q.1/k at hx
    change p.2/k = q.2/k at hy
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change p.1 % k = q.1 % k at h₁
    change p.2 % k = q.2 % k at h₂
    apply Prod.ext
    · rw [← Nat.mod_add_div p.1 k,h₁,hx,Nat.mod_add_div]
    · rw [← Nat.mod_add_div p.2 k,h₂,hy,Nat.mod_add_div]
  have hsub : (fiber G k c).image rem ⊆ grid k := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk),
      Finset.mem_range.mpr (Nat.mod_lt _ hk)⟩
  rw [← Finset.card_image_of_injOn hinj]
  simpa [grid,pow_two] using Finset.card_le_card hsub
lemma occupied_subset {G : Finset Pos} {n : ℕ} (h : G ⊆ grid n) (k : ℕ) :
    occupied G k ⊆ grid (n/k+1) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (h hx)
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp ha).le)),
     Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hb).le))⟩
lemma graph_count {G : Finset Pos} {k r : ℕ} (hk : 0 < k) :
    G.card ≤ (occupied G k).card*r + (good G k r).card*k^2 := by
  have hfib (c : Pos) :
      (fiber G k c).card ≤ r + (if r ≤ (fiber G k c).card then k^2 else 0) := by
    split_ifs
    · exact (fiber_card_le G hk c).trans (by omega)
    · omega
  calc
    G.card = ∑ c ∈ occupied G k, (fiber G k c).card := Finset.card_eq_sum_card_image ..
    _ ≤ ∑ c ∈ occupied G k, (r + (if r ≤ (fiber G k c).card then k^2 else 0)) :=
      Finset.sum_le_sum (fun c _ => hfib c)
    _ = (occupied G k).card*r + (good G k r).card*k^2 := by
      simp [Finset.sum_add_distrib,← Finset.sum_filter,good]
lemma good_per_graph {G : Finset Pos} {n t k r b : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (large : 4*t*r*b ≤ k) (occ : (occupied G k).card ≤ b*(n/k+1)) (hrich : n ≤ t*G.card) :
    n ≤ 2*t*k^2*(good G k r).card := by
  have hd : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hn)
  have hm : 2*(t*((occupied G k).card*r)) ≤ n := calc
    _ ≤ 2*(t*((b*(n/k+1))*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ occ))
    _ = (2*t*r*b)*(n/k+1) := by ring
    _ ≤ (2*t*r*b)*(n/k+n/k) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hd _)
    _ = (4*t*r*b)*(n/k) := by ring
    _ ≤ k*(n/k) := Nat.mul_le_mul_right _ large
    _ = (n/k)*k := Nat.mul_comm ..
    _ ≤ n := Nat.div_mul_le_self n k
  have bound := Nat.mul_le_mul_left t (graph_count (G := G) (r := r) hk)
  nlinarith only [hrich,bound,hm]

end Erdos101OrderedGrid
end
end
