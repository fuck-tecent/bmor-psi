import Mathlib

open Finset

private theorem rough_length (m : ℕ) (hm : 2 ≤ m) (z : ℝ) (hz : 2 ≤ z)
    (hsize : (m : ℝ) < z^3) (hrough : ∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p : ℝ)) :
    m.Prime ∨ m.primeFactorsList.length = 2 := by
  have hprod : ∀ l : List ℕ, (∀ p ∈ l, z ≤ (p : ℝ)) → z^l.length ≤ (l.prod : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro h
      simp only [List.length_cons, pow_succ, List.prod_cons, Nat.cast_mul]
      rw [mul_comm (z^l.length) z]
      exact mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
        (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  have hlen := hprod m.primeFactorsList fun p hp =>
    hrough p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hlen
  have hlt : m.primeFactorsList.length < 3 := by
    by_contra! hh
    exact (not_le_of_gt hsize) ((pow_le_pow_right₀ (by linarith : 1 ≤ z) hh).trans hlen)
  have hmprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  have hall := @Nat.prime_of_mem_primeFactorsList m
  cases he : m.primeFactorsList with
  | nil => simp [he] at hmprod; omega
  | cons p l =>
    cases l with
    | nil =>
      have hp : p.Prime := hall (by simp [he])
      simp [he] at hmprod
      exact Or.inl (hmprod ▸ hp)
    | cons q l =>
      right
      simp only [he, List.length_cons] at hlt ⊢
      omega

theorem Conjectures.Goldbach.ExploreSieveUpperLowerGapToBilinearDeficit : (letI := Classical.propDecidable;
∀ (N : ℕ) (z L U U₂ : ℝ),
  16 ≤ N → 2 ∣ N → 2 ≤ z → (N : ℝ) < z ^ 3 →
  let A_rough : Finset ℕ := (Finset.Ico 2 N).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 ≤ N - p ∧
    ∀ r : ℕ, Nat.Prime r → r ∣ (N - p) → z ≤ (r : ℝ));
  L ≤ (A_rough.card : ℝ) → (A_rough.card : ℝ) ≤ U →
  ((A_rough.filter (fun p : ℕ => (N - p).primeFactorsList.length = 2)).card : ℝ) ≤ U₂ →
  let r2 : ℝ := (((Finset.Ico 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ);
  let pi_z : ℝ := (((Finset.Icc 2 (Nat.floor z)).filter Nat.Prime).card : ℝ);
  L - U₂ ≤ r2 ∧ r2 ≤ U + pi_z) := by

  classical
  intro N z L U U₂ hN he hz hs A hL hU h₂ r₂ πz
  let G := (Ico 2 N).filter (fun p => p.Prime ∧ (N-p).Prime)
  let B := @Finset.filter ℕ (fun p => (N-p).primeFactorsList.length = 2)
    (fun _ => Classical.propDecidable _) A
  have hsub : A ⊆ G ∪ B := by
    intro p hp
    have hold := hp
    dsimp only [A] at hp
    simp only [mem_filter] at hp
    rcases hp with ⟨hpI,hpP,hmp,hr⟩
    have hm : ((N-p : ℕ) : ℝ) < z^3 :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans_lt hs
    rcases rough_length (N-p) hmp z hz hm hr with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hpI,hpP,h⟩)
    · apply mem_union_right
      simpa only [B, mem_filter] using And.intro hold h
  have hG₁ : A.card ≤ G.card + B.card := (card_le_card hsub).trans (card_union_le _ _)
  let D := G.filter (fun p => ¬ z ≤ ((N-p : ℕ) : ℝ))
  have hD : D.card ≤ ((Icc 2 ⌊z⌋₊).filter Nat.Prime).card := by
    have hinj : Set.InjOn (fun p : ℕ => N-p) D := by
      intro p hp q hq eq
      have hpN := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      have hqN := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
      change N-p = N-q at eq
      omega
    rw [← card_image_of_injOn hinj]
    apply card_le_card
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hpG,hzP⟩ := mem_filter.mp hp
    have hP := (mem_filter.mp hpG).2.2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hP.two_le, Nat.le_floor (le_of_lt (lt_of_not_ge hzP))⟩,hP⟩
  have hsub₂ : G ⊆ A ∪ D := by
    intro p hp
    have ⟨hpI,hpP,hmP⟩ := mem_filter.mp hp
    by_cases h : z ≤ ((N-p : ℕ) : ℝ)
    · apply mem_union_left
      dsimp only [A]
      simp only [mem_filter]
      refine ⟨hpI,hpP,hmP.two_le,?_⟩
      intro r hr hd
      have heq := (Nat.dvd_prime hmP).mp hd
      rcases heq with h₁ | h₂
      · exact False.elim (hr.ne_one h₁)
      · simpa [h₂] using h
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
  have hG₂ : G.card ≤ A.card + D.card := (card_le_card hsub₂).trans (card_union_le _ _)
  have h1 : (A.card : ℝ) ≤ (G.card : ℝ) + B.card := by exact_mod_cast hG₁
  have h2 : (G.card : ℝ) ≤ (A.card : ℝ) + D.card := by exact_mod_cast hG₂
  have hpz : (D.card : ℝ) ≤ (((Icc 2 ⌊z⌋₊).filter Nat.Prime).card : ℝ) := by exact_mod_cast hD
  have hπ : (((Icc 2 ⌊z⌋₊).filter Nat.Prime).card : ℝ) = πz := by
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
    ext p
    simp only [mem_filter]
  have h3 := hpz.trans_eq hπ
  change (B.card : ℝ) ≤ U₂ at h₂
  have hg : (G.card : ℝ) = r₂ := by
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
    ext p
    simp only [G, mem_filter]
  rw [← hg]
  exact ⟨by linarith, by linarith⟩
