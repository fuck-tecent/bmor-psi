import Mathlib

theorem Conjectures.Erdos.Ms15GlFqCardinalityAdelicCosetIndexAndZarhinMass : ((∀ (m p : ℕ),
  1 ≤ m → Nat.Prime p →
  Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) =
    (Finset.univ : Finset (Fin m)).prod (fun i => p ^ m - p ^ (i : ℕ))) ∧
(∀ (I : Finset ℕ) (stabK orbitCard : ℕ → ℕ) (M_aut C_s : ℕ),
  I.Nonempty → I.card ≤ C_s → 1 ≤ M_aut →
  (∀ u ∈ I, 1 ≤ stabK u ∧ 1 ≤ orbitCard u ∧ orbitCard u ≤ M_aut) →
  0 < I.sum (fun u => (1 : ℝ) / (stabK u : ℝ)) ∧
  I.sum (fun u => (1 : ℝ) / (stabK u : ℝ)) ≤ (C_s : ℝ) ∧
  1 ≤ I.sum orbitCard ∧
  I.sum orbitCard ≤ M_aut * C_s) ∧
(∀ (α : Type) (varDim baseDeg orthBlocks numBlocks compactIdx : α → ℕ)
   (zarhinMass : α → ℝ) (blockMass : α → ℕ → ℝ) (U : ℕ → ℕ → ℕ → ℕ),
  (∀ h N D : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ D → 1 ≤ U h N D) →
  (∀ s d N : ℕ, 1 ≤ s → 1 ≤ d → Nat.Prime N → 96 * s < N →
    let gl2s : ℕ := (Finset.univ : Finset (Fin (2 * s))).prod (fun i => N ^ (2 * s) - N ^ (i : ℕ))
    let gl16sN : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => N ^ (16 * s) - N ^ (i : ℕ))
    let gl16s3 : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => 3 ^ (16 * s) - 3 ^ (i : ℕ))
    let DN : ℕ := d * (N - 1) * gl2s
    let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
    ∀ X : α, varDim X = s → baseDeg X ≤ d →
      orthBlocks X ≤ s ∧ 0 < zarhinMass X ∧ zarhinMass X ≤ (Cs : ℝ) ∧
      zarhinMass X =
        (compactIdx X : ℝ) * (Finset.range (numBlocks X)).prod (fun j => blockMass X j) ∧
      1 ≤ compactIdx X ∧ compactIdx X ≤ gl16s3 * Cs) →
  ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ N : ℕ, Nat.Prime N ∧ 96 * s < N ∧
      let gl2s : ℕ := (Finset.univ : Finset (Fin (2 * s))).prod (fun i => N ^ (2 * s) - N ^ (i : ℕ))
      let gl16sN : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => N ^ (16 * s) - N ^ (i : ℕ))
      let gl16s3 : ℕ := (Finset.univ : Finset (Fin (16 * s))).prod (fun i => 3 ^ (16 * s) - 3 ^ (i : ℕ))
      let DN : ℕ := d * (N - 1) * gl2s
      let Cs : ℕ := 2 ^ s * gl16sN * U (8 * s) N DN
      1 ≤ Cs ∧
      ∀ X : α, varDim X = s → baseDeg X ≤ d →
        orthBlocks X ≤ s ∧
        0 < zarhinMass X ∧
        zarhinMass X ≤ (Cs : ℝ) ∧
        zarhinMass X =
          (compactIdx X : ℝ) * (Finset.range (numBlocks X)).prod (fun j => blockMass X j) ∧
        1 ≤ compactIdx X ∧
        compactIdx X ≤ gl16s3 * Cs)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro m p _ hp
    have : Fact p.Prime := ⟨hp⟩
    simpa only [ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod p) m
  · intro I K O M C hI hc _ h
    have hk (u) (hu : u ∈ I) : (1:ℝ) ≤ K u := by exact_mod_cast (h u hu).1
    refine ⟨Finset.sum_pos (fun i hi => one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (hk i hi))) hI, ?_, ?_, ?_⟩
    · calc
        _ ≤ ∑ _i ∈ I, (1:ℝ) := Finset.sum_le_sum fun i hi =>
          (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hk i hi))).mpr (by simpa using hk i hi)
        _ = (I.card : ℝ) := by simp
        _ ≤ _ := by exact_mod_cast hc
    · change 0 < I.sum O
      apply Finset.sum_pos _ hI
      exact fun i hi => (h i hi).2.1
    · calc
        _ ≤ ∑ _i ∈ I, M := Finset.sum_le_sum fun i hi => (h i hi).2.2
        _ = M * I.card := by simp [mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left M hc
  · intro α dim deg blocks num idx mass bm U hu h s d hs hd
    obtain ⟨N, hn, hp⟩ := Nat.exists_infinite_primes (96*s+1)
    refine ⟨N, hp, hn, ?_⟩
    intro g₂ g₁₆ g₃ D C
    have pos (m : ℕ) : 0 < ∏ i : Fin m, (N^m - N^i.val) :=
      Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt i.isLt)
    have h₂ : 0 < g₂ := pos _
    have h₁₆ : 0 < g₁₆ := pos _
    have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hd (Nat.sub_pos_of_lt hp.one_lt)) h₂
    have hU := hu (8*s) N D (by omega) hp (by omega) hD
    exact ⟨Nat.mul_pos (Nat.mul_pos (by positivity) h₁₆) hU, h s d N hs hd hp hn⟩
