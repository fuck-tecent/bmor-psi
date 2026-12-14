import Mathlib

/-!
# Reduction of Hardy-Littlewood Conjecture N (Part 2) from Heath-Brown's Asymptotic (Part 1)

Proves directly that the asymptotic count
  #{ (a, b) in [1, N]^2 : (a^3 + 2*b^3).Prime } = (sigma_0 + o(1)) * N^2 / (3 * log N)
with sigma_0 > 0 implies that there are infinitely many primes of the form
  p = c_1^3 + c_2^3 + c_3^3
with c_1, c_2, c_3 >= 1 (by setting c_1 = a, c_2 = c_3 = b).
-/

namespace HeathBrown2001

/-- Counting function of prime pairs (a, b) in [1, N]^2 with a^3 + 2*b^3 prime. -/
noncomputable def primePairCount (N : ℕ) : ℝ :=
  letI := Classical.propDecidable
  ∑ a ∈ Finset.Icc 1 N,
    (((Finset.Icc 1 N).filter (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)).card : ℝ)

/-- Every prime of the form a^3 + 2*b^3 with a, b >= 1 is a sum of three positive cubes. -/
lemma prime_three_cubes_of_binary {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ c₁ c₂ c₃ : ℕ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
      a ^ 3 + 2 * (b ^ 3) = c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3 :=
  ⟨a, b, b, ha, hb, hb, by ring⟩

/-- If a^3 + 2*b^3 < P₀ for natural numbers a, b, then a ≤ P₀ and b ≤ P₀. -/
lemma bounds_of_cubic_lt {a b P₀ : ℕ} (h : a ^ 3 + 2 * b ^ 3 < P₀) :
    a ≤ P₀ ∧ b ≤ P₀ := by
  have ha : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have hb : b ≤ b ^ 3 := Nat.le_self_pow (by norm_num) b
  omega

/-- If no pair (a, b) in [1, N]^2 gives a prime >= P₀, then primePairCount N <= P₀^2. -/
lemma primePairCount_le_sq_of_all_lt {N P₀ : ℕ}
    (hall : ∀ a ∈ Finset.Icc 1 N, ∀ b ∈ Finset.Icc 1 N,
      (a ^ 3 + 2 * (b ^ 3)).Prime → a ^ 3 + 2 * (b ^ 3) < P₀) :
    primePairCount N ≤ (P₀ : ℝ) ^ 2 := by
  unfold primePairCount
  let _ := Classical.propDecidable
  have h1 : ∀ a ∈ Finset.Icc 1 N,
      ((@Finset.filter ℕ (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)
          (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) ≤
        if a ≤ P₀ then (P₀ : ℝ) else 0 := by
    intro a ha
    split_ifs with haP
    · have hsub : @Finset.filter ℕ (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)
          (fun _ => Classical.propDecidable _) (Finset.Icc 1 N) ⊆ Finset.Icc 1 P₀ := by
        intro b hb
        rw [Finset.mem_filter] at hb
        have hlt := hall a ha b hb.1 hb.2
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb.1).1, (bounds_of_cubic_lt hlt).2⟩
      have hcard : (@Finset.filter ℕ (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)
          (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card ≤ P₀ := by
        calc _ ≤ (Finset.Icc 1 P₀).card := Finset.card_le_card hsub
          _ = P₀ := by simp
      exact_mod_cast hcard
    · have hempty : @Finset.filter ℕ (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)
          (fun _ => Classical.propDecidable _) (Finset.Icc 1 N) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb hp
        have hlt := hall a ha b hb hp
        exact haP (bounds_of_cubic_lt hlt).1
      rw [hempty]
      simp
  have hsum1 :
      (∑ a ∈ Finset.Icc 1 N,
          ((@Finset.filter ℕ (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)
              (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ)) ≤
        ∑ a ∈ Finset.Icc 1 N, (if a ≤ P₀ then (P₀ : ℝ) else 0) :=
    Finset.sum_le_sum h1
  have hsum2 :
      (∑ a ∈ Finset.Icc 1 N, (if a ≤ P₀ then (P₀ : ℝ) else 0)) ≤ (P₀ : ℝ) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (Finset.Icc 1 N).filter (fun a => a ≤ P₀) ⊆ Finset.Icc 1 P₀ := by
      intro a ha
      rw [Finset.mem_filter] at ha
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha.1).1, ha.2⟩
    have hcard : ((Finset.Icc 1 N).filter (fun a => a ≤ P₀)).card ≤ P₀ := by
      calc _ ≤ (Finset.Icc 1 P₀).card := Finset.card_le_card hsub
        _ = P₀ := by simp
    have hcardR : (((Finset.Icc 1 N).filter (fun a => a ≤ P₀)).card : ℝ) ≤ (P₀ : ℝ) := by
      exact_mod_cast hcard
    have hmul : (((Finset.Icc 1 N).filter (fun a => a ≤ P₀)).card : ℝ) * (P₀ : ℝ) ≤
        (P₀ : ℝ) * (P₀ : ℝ) := mul_le_mul_of_nonneg_right hcardR (Nat.cast_nonneg P₀)
    linarith [sq (P₀ : ℝ)]
  exact le_trans hsum1 hsum2

/-- Part 1 implies Part 2: Heath-Brown's asymptotic yields infinitely many primes
    of the form c₁^3 + c₂^3 + c₃^3 with c₁, c₂, c₃ >= 1. -/
theorem part2_of_part1
    (h1 : ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, 3 ≤ N₀ ∧
          ∀ N : ℕ, N₀ ≤ N →
            |primePairCount N - σ₀ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
              ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) :
    ∀ P₀ : ℕ,
      ∃ (p c₁ c₂ c₃ : ℕ),
        P₀ ≤ p ∧ p.Prime ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
        p = c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3 := by
  rcases h1 with ⟨σ₀, hσ₀, hasymp⟩
  intro P₀
  obtain ⟨N₀, hN₀3, hbound⟩ := hasymp (σ₀ / 6) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (6 * (P₀ : ℝ) ^ 2 / σ₀)
  let N : ℕ := max N₀ (M + 1)
  have hN_ge_N₀ : N₀ ≤ N := le_max_left _ _
  have hN_ge_3 : 3 ≤ N := le_trans hN₀3 hN_ge_N₀
  have hN_gt : 6 * (P₀ : ℝ) ^ 2 / σ₀ < (N : ℝ) := by
    have hle : M < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_right _ _)
    have hleR : (M : ℝ) < (N : ℝ) := by exact_mod_cast hle
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_3
    linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_3
    linarith
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
    have := Real.log_le_sub_one_of_pos hN_pos
    linarith
  have hb := hbound N hN_ge_N₀
  have hlow : σ₀ * (N : ℝ) ^ 2 / (6 * Real.log (N : ℝ)) ≤ primePairCount N := by
    have hleft := (abs_le.mp hb).1
    have hident : σ₀ * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) -
        σ₀ / 6 * (N : ℝ) ^ 2 / Real.log (N : ℝ) =
        σ₀ * (N : ℝ) ^ 2 / (6 * Real.log (N : ℝ)) := by
      field_simp [hlog_pos.ne']
      ring
    linarith
  have hstrict : (P₀ : ℝ) ^ 2 < primePairCount N := by
    have h1 : σ₀ * (N : ℝ) / 6 ≤ σ₀ * (N : ℝ) ^ 2 / (6 * Real.log (N : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by positivity)]
      have hposSN : 0 < σ₀ * (N : ℝ) := mul_pos hσ₀ hN_pos
      nlinarith [hposSN, hlog_le]
    have h2 : (P₀ : ℝ) ^ 2 < σ₀ * (N : ℝ) / 6 := by
      rw [div_lt_iff₀ hσ₀] at hN_gt
      linarith
    linarith
  by_contra hnone
  push Not at hnone
  have hall : ∀ a ∈ Finset.Icc 1 N, ∀ b ∈ Finset.Icc 1 N,
      (a ^ 3 + 2 * (b ^ 3)).Prime → a ^ 3 + 2 * (b ^ 3) < P₀ := by
    intro a ha b hb hp
    by_contra hge
    push Not at hge
    have hmemA := Finset.mem_Icc.mp ha
    have hmemB := Finset.mem_Icc.mp hb
    exact hnone (a ^ 3 + 2 * b ^ 3) a b b hge hp hmemA.1 hmemB.1 hmemB.1 (by ring)
  have hle := primePairCount_le_sq_of_all_lt hall
  linarith

end HeathBrown2001
