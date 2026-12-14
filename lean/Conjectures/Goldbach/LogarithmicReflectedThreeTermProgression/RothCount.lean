import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CutDefs

/-! Adapted from the project GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Varnavides. For length three the density input is the Roth theorem in Mathlib. -/

namespace ShortGT
noncomputable section
open Finset BigOperators

private theorem dense_three {k : ℕ} (hk : k = 3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 n → δ * (n : ℝ) ≤ A.card →
        ∃ x d : ℕ, 0 < d ∧ ∀ j : ℕ, j < k → x + j * d ∈ A := by
  subst k
  refine ⟨max 1 (cornersTheoremBound (δ/2/3)), le_max_left _ _, ?_⟩
  intro n hn A hA hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left 1 _).trans hn
  have hs : A ⊆ Finset.range (n+1) := fun a ha =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hA ha)).2)
  have hd' : δ/2 * (↑(n+1:ℕ) : ℝ) ≤ A.card := by
    push_cast
    nlinarith
  have hr := roth_3ap_theorem_nat (δ/2) (by positivity)
    ((le_max_right _ _).trans (hn.trans (Nat.le_succ n))) A hs hd'
  unfold ThreeAPFree at hr
  push Not at hr
  obtain ⟨a,ha,b,hb,c,hc,he,hne⟩ := hr
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨a,b-a, by omega, ?_⟩
    intro j hj
    interval_cases j
    · simpa using ha
    · rw [show a + 1 * (b-a) = b by omega]; exact hb
    · rw [show a + 2 * (b-a) = c by omega]; exact hc
  · refine ⟨c,b-c, by omega, ?_⟩
    intro j hj
    interval_cases j
    · simpa using hc
    · rw [show c + 1 * (b-c) = b by omega]; exact hb
    · rw [show c + 2 * (b-c) = a by omega]; exact ha

/-! Varnavides averaging / weighted Szemeredi theorem on `ZMod N` for prime `N`. -/

/-- The set of indices `i ∈ [1, M]` where the progression `a + i * d` lands in `A`. -/
private def blk1_hitIndices {N : ℕ} (M : ℕ) (A : Finset (ZMod N)) (a d : ZMod N) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun i => a + (i : ZMod N) * d ∈ A)

/-- For any fixed step `d : ZMod N`, summing the hit count of `a + i * d` over all
`a : ZMod N` equals `M * A.card` exactly. -/
private theorem blk1_sum_card_hitIndices {N : ℕ} [NeZero N] (M : ℕ)
    (A : Finset (ZMod N)) (d : ZMod N) :
    ∑ a : ZMod N, (blk1_hitIndices M A a d).card = M * A.card := by
  have h1 : ∀ a : ZMod N,
      (blk1_hitIndices M A a d).card =
        ∑ i ∈ Finset.Icc 1 M, if a + (i : ZMod N) * d ∈ A then 1 else 0 := by
    intro a
    rw [blk1_hitIndices, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.Icc 1 M,
      (∑ a : ZMod N, if a + (i : ZMod N) * d ∈ A then (1 : ℕ) else 0) = A.card := by
    intro i _
    let e : ZMod N ≃ ZMod N := Equiv.addRight ((i : ZMod N) * d)
    have hbij : (∑ a : ZMod N, if a + (i : ZMod N) * d ∈ A then (1 : ℕ) else 0) =
        ∑ b : ZMod N, if b ∈ A then (1 : ℕ) else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hbij, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]

/-- The set of starting points `a` for which `blk1_hitIndices M A a d` has density at least `η`. -/
private def blk1_goodStarts {N : ℕ} [NeZero N] (M : ℕ) (η : ℝ) (A : Finset (ZMod N))
    (d : ZMod N) : Finset (ZMod N) :=
  Finset.univ.filter (fun a => η * (M : ℝ) ≤ ((blk1_hitIndices M A a d).card : ℝ))

/-- Markov-type averaging bound: if `A` has density at least `2 * η`, then for every step `d`,
at least an `η`-fraction of starting points `a` have at least `η * M` hits in `[1, M]`. -/
private theorem blk1_card_goodStarts_ge {N : ℕ} [NeZero N] (M : ℕ) (hM : 1 ≤ M)
    {η : ℝ} (hη : 0 < η) (A : Finset (ZMod N))
    (hA : (2 * η) * (N : ℝ) ≤ (A.card : ℝ)) (d : ZMod N) :
    η * (N : ℝ) ≤ ((blk1_goodStarts M η A d).card : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hsum_nat : ∑ a : ZMod N, (blk1_hitIndices M A a d).card = M * A.card :=
    blk1_sum_card_hitIndices M A d
  have hsum_real : ∑ a : ZMod N, ((blk1_hitIndices M A a d).card : ℝ) = (M : ℝ) * (A.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hlow : (2 * η) * (M : ℝ) * (N : ℝ) ≤
      ∑ a : ZMod N, ((blk1_hitIndices M A a d).card : ℝ) := by
    rw [hsum_real]
    nlinarith
  let G := blk1_goodStarts M η A d
  have hsplit : ∑ a : ZMod N, ((blk1_hitIndices M A a d).card : ℝ) =
      (∑ a ∈ G, ((blk1_hitIndices M A a d).card : ℝ)) +
        (∑ a ∈ Finset.univ.filter (fun a => a ∉ G), ((blk1_hitIndices M A a d).card : ℝ)) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod N))
      (fun a => a ∈ G) (fun a => ((blk1_hitIndices M A a d).card : ℝ))
    have hfilt : Finset.univ.filter (fun a => a ∈ G) = G := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt] at h
    exact h.symm
  have hgood_ub : ∑ a ∈ G, ((blk1_hitIndices M A a d).card : ℝ) ≤ (G.card : ℝ) * (M : ℝ) := by
    have hle : ∀ a ∈ G, ((blk1_hitIndices M A a d).card : ℝ) ≤ (M : ℝ) := by
      intro a _
      have hc : (blk1_hitIndices M A a d).card ≤ (Finset.Icc 1 M).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hcard : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [hcard] at hc
      exact_mod_cast hc
    calc ∑ a ∈ G, ((blk1_hitIndices M A a d).card : ℝ)
        ≤ ∑ _a ∈ G, (M : ℝ) := Finset.sum_le_sum hle
      _ = (G.card : ℝ) * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbad_ub : ∑ a ∈ Finset.univ.filter (fun a => a ∉ G),
      ((blk1_hitIndices M A a d).card : ℝ) ≤ (N : ℝ) * (η * (M : ℝ)) := by
    have hle : ∀ a ∈ Finset.univ.filter (fun a => a ∉ G),
        ((blk1_hitIndices M A a d).card : ℝ) ≤ η * (M : ℝ) := by
      intro a ha
      have hnot : a ∉ G := (Finset.mem_filter.mp ha).2
      have hlt : ¬ (η * (M : ℝ) ≤ ((blk1_hitIndices M A a d).card : ℝ)) := fun hge =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hge⟩)
      exact le_of_lt (lt_of_not_ge hlt)
    have hcard_le : ((Finset.univ.filter (fun a => a ∉ G)).card : ℝ) ≤ (N : ℝ) := by
      have hc : (Finset.univ.filter (fun a => a ∉ G)).card ≤ (Finset.univ : Finset (ZMod N)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hN : (Finset.univ : Finset (ZMod N)).card = N := by
        rw [Finset.card_univ, ZMod.card N]
      rw [hN] at hc
      exact_mod_cast hc
    calc ∑ a ∈ Finset.univ.filter (fun a => a ∉ G), ((blk1_hitIndices M A a d).card : ℝ)
        ≤ ∑ _a ∈ Finset.univ.filter (fun a => a ∉ G), (η * (M : ℝ)) := Finset.sum_le_sum hle
      _ = ((Finset.univ.filter (fun a => a ∉ G)).card : ℝ) * (η * (M : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (η * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hcomb : (2 * η) * (M : ℝ) * (N : ℝ) ≤ (G.card : ℝ) * (M : ℝ) + (N : ℝ) * (η * (M : ℝ)) := by
    linarith [hlow, hsplit, hgood_ub, hbad_ub]
  have hmul : η * (N : ℝ) * (M : ℝ) ≤ (G.card : ℝ) * (M : ℝ) := by linarith
  exact le_of_mul_le_mul_right hmul hMpos

/-- Embedding pairing `a` with a fixed step `d`. -/
private def blk1_pairWith {N : ℕ} (d : ZMod N) : ZMod N ↪ ZMod N × ZMod N :=
  ⟨fun a => (a, d), fun _ _ h => (Prod.mk.inj h).1⟩

/-- Non-degenerate `k`-term arithmetic progressions in `A ⊆ ZMod N` (with step `d ≠ 0`). -/
private def blk1_nondegAPs {N : ℕ} [NeZero N] (k : ℕ) (A : Finset (ZMod N)) :
    Finset (ZMod N × ZMod N) :=
  Finset.univ.filter (fun p => p.2 ≠ 0 ∧ ∀ j ∈ Finset.range k, p.1 + (j : ZMod N) * p.2 ∈ A)

/-- Unweighted Varnavides counting lemma on `ZMod N` for prime `N`:
every subset `A ⊆ ZMod N` of density at least `α > 0` contains at least `c * N^2`
non-degenerate `k`-term arithmetic progressions. -/
private theorem blk1_varnavides_zmod (k : ℕ) (hk : k = 3) (α : ℝ) (hα : 0 < α) :
    ∃ (c : ℝ) (N₁ : ℕ), 0 < c ∧ ∀ (N : ℕ) [NeZero N], N.Prime → N₁ ≤ N →
      ∀ A : Finset (ZMod N), α * (N : ℝ) ≤ (A.card : ℝ) →
        c * (N : ℝ) ^ 2 ≤ ((blk1_nondegAPs k A).card : ℝ) := by
  have hη : 0 < α / 2 := half_pos hα
  obtain ⟨M, hM, hdense⟩ := dense_three hk hη
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  refine ⟨(α / 4) / (M : ℝ) ^ 2, M + 1, by positivity, ?_⟩
  intro N _ hNprime hNM A hA
  have : Fact N.Prime := ⟨hNprime⟩
  have hMN : M < N := Nat.lt_of_succ_le hNM
  have hN2 : 2 ≤ N := hNprime.two_le
  -- Good pairs `(a, d)` with `d ≠ 0` and `|blk1_hitIndices M A a d| ≥ (α / 2) * M`
  let goodPairs : Finset (ZMod N × ZMod N) :=
    Finset.univ.filter (fun p => p.2 ≠ 0 ∧ p.1 ∈ blk1_goodStarts M (α / 2) A p.2)
  -- Lower bound on `goodPairs.card`
  have hgood_card : (α / 4) * (N : ℝ) ^ 2 ≤ (goodPairs.card : ℝ) := by
    have hsum : (goodPairs.card : ℝ) =
        ∑ d ∈ (Finset.univ : Finset (ZMod N)).erase 0,
          ((blk1_goodStarts M (α / 2) A d).card : ℝ) := by
      have hnat : goodPairs.card =
          ∑ d ∈ (Finset.univ : Finset (ZMod N)).erase 0, (blk1_goodStarts M (α / 2) A d).card := by
        have hbi : goodPairs =
            ((Finset.univ : Finset (ZMod N)).erase 0).biUnion
              (fun d => (blk1_goodStarts M (α / 2) A d).map (blk1_pairWith d)) := by
          ext ⟨a, d⟩
          simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
            Finset.mem_biUnion, Finset.mem_erase, Finset.mem_map, blk1_pairWith]
          constructor
          · rintro ⟨hd, ha⟩
            exact ⟨d, hd, a, ha, rfl⟩
          · rintro ⟨d₁, hd₁, a₁, ha₁, hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨hd₁, ha₁⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun d _ => ?_)
          exact Finset.card_map _
        · intro d₁ _ d₂ _ hne
          change Disjoint ((blk1_goodStarts M (α / 2) A d₁).map (blk1_pairWith d₁))
            ((blk1_goodStarts M (α / 2) A d₂).map (blk1_pairWith d₂))
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_map.mp hp1 with ⟨a₁, _, rfl⟩
          rcases Finset.mem_map.mp hp2 with ⟨a₂, _, hEq⟩
          exact hne (Prod.mk.inj hEq).2.symm
      exact_mod_cast hnat
    rw [hsum]
    have hterm : ∀ d ∈ (Finset.univ : Finset (ZMod N)).erase 0,
        (α / 2) * (N : ℝ) ≤ ((blk1_goodStarts M (α / 2) A d).card : ℝ) := by
      intro d _
      have hA' : (2 * (α / 2)) * (N : ℝ) ≤ (A.card : ℝ) := by linarith
      exact blk1_card_goodStarts_ge M hM hη A hA' d
    have hsum_ge : (((Finset.univ : Finset (ZMod N)).erase 0).card : ℝ) * ((α / 2) * (N : ℝ)) ≤
        ∑ d ∈ (Finset.univ : Finset (ZMod N)).erase 0,
          ((blk1_goodStarts M (α / 2) A d).card : ℝ) := by
      calc (((Finset.univ : Finset (ZMod N)).erase 0).card : ℝ) * ((α / 2) * (N : ℝ))
          = ∑ _d ∈ (Finset.univ : Finset (ZMod N)).erase 0, ((α / 2) * (N : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ (Finset.univ : Finset (ZMod N)).erase 0,
              ((blk1_goodStarts M (α / 2) A d).card : ℝ) :=
            Finset.sum_le_sum hterm
    have herase_card : (((Finset.univ : Finset (ZMod N)).erase 0).card : ℝ) = (N : ℝ) - 1 := by
      have h1 : ((Finset.univ : Finset (ZMod N)).erase 0).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card N]
      rw [h1, Nat.cast_sub (Nat.le_trans (by decide : 1 ≤ 2) hN2), Nat.cast_one]
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hhalf : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith
    have hαN_nn : 0 ≤ (α / 2) * (N : ℝ) := by positivity
    have hge : (α / 4) * (N : ℝ) ^ 2 ≤
        (((Finset.univ : Finset (ZMod N)).erase 0).card : ℝ) * ((α / 2) * (N : ℝ)) := by
      rw [herase_card]
      calc (α / 4) * (N : ℝ) ^ 2
          = ((N : ℝ) / 2) * ((α / 2) * (N : ℝ)) := by ring
        _ ≤ ((N : ℝ) - 1) * ((α / 2) * (N : ℝ)) := mul_le_mul_of_nonneg_right hhalf hαN_nn
    exact le_trans hge hsum_ge
  -- For every good pair `(a, d)`, `denseAP` produces `(i₀, r) ∈ [1, M]²` giving a nondeg k-AP
  have hex : ∀ p ∈ goodPairs,
      ∃ i₀ ∈ Finset.Icc 1 M, ∃ r ∈ Finset.Icc 1 M,
        (p.1 + (i₀ : ZMod N) * p.2, (r : ZMod N) * p.2) ∈ blk1_nondegAPs k A := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hd0 : p.2 ≠ 0 := hp'.2.1
    have haGood : (α / 2) * (M : ℝ) ≤ ((blk1_hitIndices M A p.1 p.2).card : ℝ) := by
      have hmem := hp'.2.2
      rw [blk1_goodStarts, Finset.mem_filter] at hmem
      exact hmem.2
    have hsub : blk1_hitIndices M A p.1 p.2 ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
    obtain ⟨i₀, r, hrpos, hap⟩ := hdense M le_rfl (blk1_hitIndices M A p.1 p.2) hsub haGood
    have hi0_mem : i₀ ∈ blk1_hitIndices M A p.1 p.2 := by
      have h0 : 0 < k := by omega
      have hmem0 := hap 0 h0
      simpa only [zero_mul, add_zero] using hmem0
    have hi0_Icc : i₀ ∈ Finset.Icc 1 M := hsub hi0_mem
    have hi1_mem : i₀ + r ∈ blk1_hitIndices M A p.1 p.2 := by
      have h1 : 1 < k := by omega
      have hmem1 := hap 1 h1
      simpa only [one_mul] using hmem1
    have hi1_Icc : i₀ + r ∈ Finset.Icc 1 M := hsub hi1_mem
    have hr_Icc : r ∈ Finset.Icc 1 M := by
      rw [Finset.mem_Icc] at hi1_Icc ⊢
      exact ⟨hrpos, le_trans (Nat.le_add_left r i₀) hi1_Icc.2⟩
    have hr_lt_N : r < N := lt_of_le_of_lt (Finset.mem_Icc.mp hr_Icc).2 hMN
    have hr_ne0 : (r : ZMod N) ≠ 0 := by
      intro hzero
      have hdvd : N ∣ r := (ZMod.natCast_eq_zero_iff r N).mp hzero
      have hle : N ≤ r := Nat.le_of_dvd hrpos hdvd
      omega
    refine ⟨i₀, hi0_Icc, r, hr_Icc, ?_⟩
    rw [blk1_nondegAPs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mul_ne_zero hr_ne0 hd0, ?_⟩
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    have hmem := (Finset.mem_filter.mp (hap j hjlt)).2
    have hcast : p.1 + (i₀ : ZMod N) * p.2 + (j : ZMod N) * ((r : ZMod N) * p.2) =
        p.1 + ((i₀ + j * r : ℕ) : ZMod N) * p.2 := by
      push_cast
      ring
    rw [hcast]
    exact hmem
  -- Choose a witness `(i₀, r)` for each `p ∈ goodPairs`
  let witness : ZMod N × ZMod N → ℕ × ℕ := fun p =>
    if h : p ∈ goodPairs then
      (Classical.choose (hex p h), Classical.choose (Classical.choose_spec (hex p h)).2)
    else (1, 1)
  let phi : ZMod N × ZMod N → ZMod N × ZMod N := fun p =>
    (p.1 + ((witness p).1 : ZMod N) * p.2, ((witness p).2 : ZMod N) * p.2)
  have hphi_mem : ∀ p ∈ goodPairs, phi p ∈ blk1_nondegAPs k A := by
    intro p hp
    have hspec1 := Classical.choose_spec (hex p hp)
    have hspec2 := Classical.choose_spec hspec1.2
    simp only [phi, witness, hp, ↓reduceDIte]
    exact hspec2.2
  have hwitness_mem : ∀ p ∈ goodPairs,
      (witness p).1 ∈ Finset.Icc 1 M ∧ (witness p).2 ∈ Finset.Icc 1 M := by
    intro p hp
    have hspec1 := Classical.choose_spec (hex p hp)
    have hspec2 := Classical.choose_spec hspec1.2
    simp only [witness, hp, ↓reduceDIte]
    exact ⟨hspec1.1, hspec2.1⟩
  -- Every fiber of `phi` over `q ∈ blk1_nondegAPs k A` has size at most `M^2`
  have hfiber : ∀ q ∈ blk1_nondegAPs k A,
      (goodPairs.filter (fun p => phi p = q)).card ≤ M * M := by
    intro q _
    let recover : ℕ × ℕ → ZMod N × ZMod N := fun ir =>
      (q.1 - (ir.1 : ZMod N) * ((ir.2 : ZMod N)⁻¹ * q.2), (ir.2 : ZMod N)⁻¹ * q.2)
    have hsub : goodPairs.filter (fun p => phi p = q) ⊆
        (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).image recover := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpGood : p ∈ goodPairs := hp'.1
      have hphiEq : phi p = q := hp'.2
      have hw := hwitness_mem p hpGood
      have hr_pos : 0 < (witness p).2 := (Finset.mem_Icc.mp hw.2).1
      have hr_lt : (witness p).2 < N := lt_of_le_of_lt (Finset.mem_Icc.mp hw.2).2 hMN
      have hr_ne0 : ((witness p).2 : ZMod N) ≠ 0 := by
        intro hzero
        have hdvd : N ∣ (witness p).2 := (ZMod.natCast_eq_zero_iff (witness p).2 N).mp hzero
        have hle : N ≤ (witness p).2 := Nat.le_of_dvd hr_pos hdvd
        omega
      rw [Finset.mem_image]
      refine ⟨witness p, Finset.mem_product.mpr hw, ?_⟩
      have h1 : p.1 + ((witness p).1 : ZMod N) * p.2 = q.1 := (Prod.mk.inj hphiEq).1
      have h2 : ((witness p).2 : ZMod N) * p.2 = q.2 := (Prod.mk.inj hphiEq).2
      have hd_eq : ((witness p).2 : ZMod N)⁻¹ * q.2 = p.2 := by
        rw [← h2, ← mul_assoc, inv_mul_cancel₀ hr_ne0, one_mul]
      have ha_eq : q.1 - ((witness p).1 : ZMod N) * (((witness p).2 : ZMod N)⁻¹ * q.2) = p.1 := by
        rw [hd_eq, ← h1]
        ring
      exact Prod.ext ha_eq hd_eq
    calc (goodPairs.filter (fun p => phi p = q)).card
        ≤ ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).image recover).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).card := Finset.card_image_le
      _ = M * M := by rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  -- Sum fiber sizes to relate `goodPairs.card` and `(blk1_nondegAPs k A).card`
  have hcard_le : goodPairs.card ≤ (blk1_nondegAPs k A).card * (M * M) := by
    have hpart : goodPairs.card =
        ∑ q ∈ blk1_nondegAPs k A, (goodPairs.filter (fun p => phi p = q)).card :=
      Finset.card_eq_sum_card_fiberwise hphi_mem
    rw [hpart]
    calc ∑ q ∈ blk1_nondegAPs k A, (goodPairs.filter (fun p => phi p = q)).card
        ≤ ∑ _q ∈ blk1_nondegAPs k A, (M * M) := Finset.sum_le_sum hfiber
      _ = (blk1_nondegAPs k A).card * (M * M) := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_leR : (goodPairs.card : ℝ) ≤ ((blk1_nondegAPs k A).card : ℝ) * (M : ℝ) ^ 2 := by
    have hcast : (goodPairs.card : ℝ) ≤ ((blk1_nondegAPs k A).card : ℝ) * ((M : ℝ) * (M : ℝ)) := by
      exact_mod_cast hcard_le
    linarith [sq (M : ℝ)]
  have hM2pos : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hMpos
  have hcomb : (α / 4) * (N : ℝ) ^ 2 ≤ ((blk1_nondegAPs k A).card : ℝ) * (M : ℝ) ^ 2 :=
    le_trans hgood_card hcard_leR
  rw [div_mul_eq_mul_div, div_le_iff₀ hM2pos]
  exact hcomb

/-- Varnavides form of Szemeredi's theorem on `ZMod N` for `[0,1]`-valued weights. -/
theorem varnavides (k : ℕ) (hk : k = 3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (c : ℝ) (N₁ : ℕ), 0 < c ∧ ∀ (N : ℕ) [NeZero N], N.Prime → N₁ ≤ N →
      ∀ g : ZMod N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → δ ≤ avg N g → c ≤ apCount k N g := by
  obtain ⟨c₀, N₁, hc₀, hvarn⟩ := blk1_varnavides_zmod k hk (δ / 2) (half_pos hδ)
  have hδ2pos : 0 < δ / 2 := half_pos hδ
  refine ⟨c₀ * (δ / 2) ^ k, N₁, by positivity, ?_⟩
  intro N _ hNprime hN1 g hg hmean
  simp only [avg, apCount] at hmean ⊢
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNprime.pos
  -- Level set `A = {x | g x ≥ δ / 2}` has density at least `δ / 2`
  let A : Finset (ZMod N) := Finset.univ.filter (fun x => δ / 2 ≤ g x)
  have hA_card : (δ / 2) * (N : ℝ) ≤ (A.card : ℝ) := by
    have hsum_ge : δ * (N : ℝ) ≤ ∑ x : ZMod N, g x := (le_div_iff₀ hNpos).mp hmean
    have hsplit : ∑ x : ZMod N, g x =
        (∑ x ∈ A, g x) + (∑ x ∈ Finset.univ.filter (fun x => x ∉ A), g x) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod N))
        (fun x => x ∈ A) g
      have hfilt : Finset.univ.filter (fun x => x ∈ A) = A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt] at h
      exact h.symm
    have hA_ub : ∑ x ∈ A, g x ≤ (A.card : ℝ) := by
      calc ∑ x ∈ A, g x ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun x _ => (hg x).2)
        _ = (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hAc_ub : ∑ x ∈ Finset.univ.filter (fun x => x ∉ A), g x ≤ (N : ℝ) * (δ / 2) := by
      have hle : ∀ x ∈ Finset.univ.filter (fun x => x ∉ A), g x ≤ δ / 2 := by
        intro x hx
        have hnot : x ∉ A := (Finset.mem_filter.mp hx).2
        have hlt : ¬ (δ / 2 ≤ g x) := fun hge =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hge⟩)
        exact le_of_lt (lt_of_not_ge hlt)
      have hcard_le : ((Finset.univ.filter (fun x => x ∉ A)).card : ℝ) ≤ (N : ℝ) := by
        have hc : (Finset.univ.filter (fun x => x ∉ A)).card ≤ (Finset.univ : Finset (ZMod N)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have hN : (Finset.univ : Finset (ZMod N)).card = N := by
          rw [Finset.card_univ, ZMod.card N]
        rw [hN] at hc
        exact_mod_cast hc
      calc ∑ x ∈ Finset.univ.filter (fun x => x ∉ A), g x
          ≤ ∑ _x ∈ Finset.univ.filter (fun x => x ∉ A), (δ / 2) := Finset.sum_le_sum hle
        _ = ((Finset.univ.filter (fun x => x ∉ A)).card : ℝ) * (δ / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (δ / 2) := mul_le_mul_of_nonneg_right hcard_le (le_of_lt hδ2pos)
    linarith
  have hAP_count : c₀ * (N : ℝ) ^ 2 ≤ ((blk1_nondegAPs k A).card : ℝ) :=
    hvarn N hNprime hN1 A hA_card
  -- Lower bound the double sum by restricting to `blk1_nondegAPs k A`
  have hprod_nonneg : ∀ p : ZMod N × ZMod N,
      0 ≤ ∏ j ∈ Finset.range k, g (p.1 + (j : ZMod N) * p.2) := by
    intro p
    exact Finset.prod_nonneg (fun j _ => (hg _).1)
  have hprod_ge : ∀ p ∈ blk1_nondegAPs k A,
      (δ / 2) ^ k ≤ ∏ j ∈ Finset.range k, g (p.1 + (j : ZMod N) * p.2) := by
    intro p hp
    have hmem : ∀ j ∈ Finset.range k, δ / 2 ≤ g (p.1 + (j : ZMod N) * p.2) := by
      intro j hj
      rw [blk1_nondegAPs, Finset.mem_filter] at hp
      have hA_mem := hp.2.2 j hj
      exact (Finset.mem_filter.mp hA_mem).2
    calc (δ / 2) ^ k
        = ∏ _j ∈ Finset.range k, (δ / 2) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range k, g (p.1 + (j : ZMod N) * p.2) :=
          Finset.prod_le_prod₀ (fun _ _ => le_of_lt hδ2pos) hmem
  have hdouble :
      (∑ x : ZMod N, ∑ d : ZMod N, ∏ j ∈ Finset.range k, g (x + (j : ZMod N) * d)) =
        ∑ p : ZMod N × ZMod N, ∏ j ∈ Finset.range k, g (p.1 + (j : ZMod N) * p.2) := by
    rw [Fintype.sum_prod_type]
  rw [hdouble, le_div_iff₀ (sq_pos_of_pos hNpos)]
  calc c₀ * (δ / 2) ^ k * (N : ℝ) ^ 2
      = (c₀ * (N : ℝ) ^ 2) * (δ / 2) ^ k := by ring
    _ ≤ ((blk1_nondegAPs k A).card : ℝ) * (δ / 2) ^ k :=
        mul_le_mul_of_nonneg_right hAP_count (by positivity)
    _ = ∑ _p ∈ blk1_nondegAPs k A, (δ / 2) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ blk1_nondegAPs k A, ∏ j ∈ Finset.range k, g (p.1 + (j : ZMod N) * p.2) :=
        Finset.sum_le_sum hprod_ge
    _ ≤ ∑ p : ZMod N × ZMod N, ∏ j ∈ Finset.range k, g (p.1 + (j : ZMod N) * p.2) :=
        Finset.sum_le_univ_sum_of_nonneg hprod_nonneg

end
end ShortGT
