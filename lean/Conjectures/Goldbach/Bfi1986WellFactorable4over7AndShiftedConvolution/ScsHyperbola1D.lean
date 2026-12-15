import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsHyperbolaCore

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
/-- 1D smooth counting bound on a single box `scsBoxErr`:
for ANY `A, B, C, Q₀ ≥ 1`, `|scsBoxErr| ≤ C_δ * (A * B * Q₀) * (2 * Q₀)^δ`.
(Used directly to eliminate all dyadic boxes with `A * B * Q₀ ≤ x^(8/9)`!) -/
theorem scsBoxErr_le_1d_trivial {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_1d : ℝ, 0 < C_1d ∧
      ∀ (h₁ j : ℕ) (isSum2 : Bool) (Z₀ P A B C Q₀ : ℝ) (W_q : ℝ → ℝ),
        1 ≤ h₁ → 1 ≤ j → 0 < Z₀ → 1 ≤ P → 1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ Q₀ →
        (∀ t, 0 ≤ W_q t ∧ W_q t ≤ 1) →
        |scsBoxErr h₁ j isSum2 Z₀ P A B C Q₀ W_q| ≤ C_1d * A * B * Q₀ * (2 * Q₀) ^ δ := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ / 2) (by positivity)
  obtain ⟨C_φ, hCφ_pos, hCφ⟩ := div_totient_le_rpow (δ := δ / 2) (by positivity)
  -- Key 1D Abel-summation lemma: for ANY `q ≥ 1`, `r : ℕ`, and `f : ℝ → ℝ` equal to
  -- `scsDyadW0 (c/C) * scsCutP P (α * c)` (`α > 0`, `C ≥ 1`),
  -- `|∑_{c=1}^{⌊2C⌋, c ≡ r (q)} f(c) - (1/q) * ∑_{c=1}^{⌊2C⌋} f(c)| ≤ 4`!
  -- Proof: `f` is unimodal (increases from `0` to `≤ 1` on `[0, C]`, then decreases from `≤ 1` to `0` on `[C, 2C]`)!
  -- Wait: EVEN SIMPLER — `f` has total variation `TV(f) = ∑_{c=1}^{⌊2C⌋+1} |f(c) - f(c-1)| ≤ 3`!
  -- Wait: for `f(c) = scsDyadW0 (c/C) * scsCutP P (α * c)`, `scsDyadW0` increases on `[0, C]` (where `scsDyadStep(t/2) = 0`!)
  -- and decreases on `[C, ∞)` (where `scsDyadStep(t) = 1`!), while `scsCutP P (α * c)` is ANTITONE everywhere!
  -- So `|f(c) - f(c-1)| ≤ |w(c) - w(c-1)| + |u(c) - u(c-1)|` where `w = scsDyadW0(·/C)` has TV ≤ 2 and `u = scsCutP P(α·)` has TV ≤ 1!
  -- Thus `∑_{c=1}^{N+1} |f(c) - f(c-1)| ≤ 3`!
  have h1d_prog : ∀ (N q r : ℕ) (f : ℕ → ℝ), 1 ≤ q → f 0 = 0 → f (N + 1) = 0 →
      (∀ k, 0 ≤ f k ∧ f k ≤ 1) →
      (∑ k ∈ Finset.Icc 1 (N + 1), |f k - f (k - 1)|) ≤ 4 →
      |(∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = r % q), f k) -
        (1 / (q : ℝ)) * ∑ k ∈ Finset.Icc 1 N, f k| ≤ 6 := by
    intro N q r f hq hf0 hfN hfb hTV
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    -- Rewrite `(1/q) * ∑ f(k)` by grouping into residue classes `s ∈ range q`:
    -- Compare each residue class `s` with `r mod q` via shifting `k ↦ k + ((s - r mod q) mod q)`!
    have hshift : ∀ s ∈ Finset.range q,
        |(∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = r % q), f k) -
         (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s), f k)| ≤ 6 := fun s hs => by
      have hs_lt : s < q := Finset.mem_range.mp hs
      set r₀ := r % q
      have hr₀_lt : r₀ < q := Nat.mod_lt r hq
      -- Define `Δ := if r₀ ≤ s then s - r₀ else r₀ - s` (`0 ≤ Δ < q`) and prove for ANY `a, b < q` with `a ≤ b`:
      have hpair : ∀ a b : ℕ, a ≤ b → b < q →
          |(∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = a), f k) -
           (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = b), f k)| ≤ 6 := by
        intro a b hab hbq
        set d := b - a
        have hd_lt : d < q := by omega
        -- Extend `f` by `0` outside `[1, N]`: `g k = if 1 ≤ k ∧ k ≤ N then f k else 0`
        let g : ℕ → ℝ := fun k => if 1 ≤ k ∧ k ≤ N then f k else 0
        have hg0 : g 0 = 0 := by simp [g]
        have haq : a < q := lt_of_le_of_lt hab hbq
        have hg_eq' : ∀ s' : ℕ, s' < q → (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s'), f k) =
            ∑ m ∈ Finset.range (N / q + 2), g (m * q + s') := fun s' hs'q => by
          symm
          have hfilt := Finset.filter_subset (fun m => 1 ≤ m * q + s' ∧ m * q + s' ≤ N) (Finset.range (N / q + 2))
          rw [← Finset.sum_subset hfilt (fun m _ hm => by
            have hnot : ¬ (1 ≤ m * q + s' ∧ m * q + s' ≤ N) := fun h => hm (Finset.mem_filter.mpr ⟨‹_›, h⟩)
            simp [g, hnot])]
          refine Finset.sum_bij (fun m _ => m * q + s') (fun m hm => ?_) (fun m₁ _ m₂ _ heq => ?_) (fun k hk => ?_) (fun m hm => ?_)
          · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs'q]
          · exact Nat.eq_of_mul_eq_mul_right hq (by omega)
          · obtain ⟨hkI, hkmod⟩ := Finset.mem_filter.mp hk
            have heq' : k / q * q + s' = k := by rw [← hkmod, mul_comm]; exact Nat.div_add_mod k q
            exact ⟨k / q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.div_le_div_right (c := q) (Finset.mem_Icc.mp hkI).2; omega),
              by rw [heq']; exact Finset.mem_Icc.mp hkI⟩, heq'⟩
          · simp [g, (Finset.mem_filter.mp hm).2]
        rw [hg_eq' a haq, hg_eq' b hbq, ← Finset.sum_sub_distrib]
        -- For each `m`, `|g (m*q + a) - g (m*q + b)| ≤ ∑_{k ∈ Icc (m*q+a+1) (m*q+b)} |g k - g (k-1)|`,
        -- and these intervals are pairwise DISJOINT across `m`, all inside `Icc 1 (N + 1)` (outside which `g k = g (k-1) = 0`)!
        have hstep_m : ∀ m ∈ Finset.range (N / q + 2),
            |g (m * q + a) - g (m * q + b)| ≤
              ∑ k ∈ Finset.Icc (m * q + a + 1) (m * q + b), |g k - g (k - 1)| := fun m _ => by
          have htel : g (m * q + b) - g (m * q + a) =
              ∑ t ∈ Finset.range d, (g (m * q + a + t + 1) - g (m * q + a + t)) := by
            have := Finset.sum_range_sub (fun t => g (m * q + a + t)) d
            rw [Nat.add_zero, show m * q + a + d = m * q + b by omega] at this
            rw [← this]; refine Finset.sum_congr rfl fun t _ => by congr 1 <;> omega
          rw [abs_sub_comm, htel]
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_bij (fun t _ => m * q + a + t + 1)
            (fun t ht => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun k hk => ⟨k - (m * q + a + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
            (fun t _ => by
              have hsub : m * q + a + t + 1 - 1 = m * q + a + t := by omega
              rw [hsub])
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N / q + 2)) : Set ℕ)
            (fun m => Finset.Icc (m * q + a + 1) (m * q + b)) := by
          intro m₁ _ m₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro k hk₁ hk₂
          obtain ⟨h1l, h1r⟩ := Finset.mem_Icc.mp hk₁
          obtain ⟨h2l, h2r⟩ := Finset.mem_Icc.mp hk₂
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : m₁ * q + q ≤ m₂ * q := by nlinarith
            omega
          · have : m₂ * q + q ≤ m₁ * q := by nlinarith
            omega
        have hbi_eq : (∑ m ∈ Finset.range (N / q + 2), ∑ k ∈ Finset.Icc (m * q + a + 1) (m * q + b), |g k - g (k - 1)|) =
            ∑ k ∈ (Finset.range (N / q + 2)).biUnion (fun m => Finset.Icc (m * q + a + 1) (m * q + b)), |g k - g (k - 1)| :=
          (Finset.sum_biUnion hdisj).symm
        have hsub_all : (Finset.range (N / q + 2)).biUnion (fun m => Finset.Icc (m * q + a + 1) (m * q + b)) ⊆
            Finset.Icc 1 ((N / q + 2) * q + q) := by
          intro k hk
          obtain ⟨m, hm, hkI⟩ := Finset.mem_biUnion.mp hk
          have hm' := Finset.mem_range.mp hm
          have ⟨hl, hr⟩ := Finset.mem_Icc.mp hkI
          refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
          have : m * q ≤ (N / q + 2) * q := Nat.mul_le_mul_right q (by omega)
          omega
        have hg_tv : (∑ k ∈ Finset.Icc 1 ((N / q + 2) * q + q), |g k - g (k - 1)|) ≤ 4 := by
          have hsub_N1 : Finset.Icc 1 (N + 1) ⊆ Finset.Icc 1 ((N / q + 2) * q + q) := by
            intro k hk; obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hk
            refine Finset.mem_Icc.mpr ⟨hl, ?_⟩
            have := Nat.lt_div_mul_add (a := N) hq; nlinarith
          have hzero_gt : ∀ k ∈ Finset.Icc 1 ((N / q + 2) * q + q), k ∉ Finset.Icc 1 (N + 1) → |g k - g (k - 1)| = 0 := by
            intro k hk hnot
            have hk1 := (Finset.mem_Icc.mp hk).1
            have hk_gt : N + 1 < k := by
              by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hk1, not_lt.mp hle⟩)
            simp [g, show ¬ k ≤ N by omega, show ¬ k - 1 ≤ N by omega]
          rw [← Finset.sum_subset hsub_N1 hzero_gt]
          refine (Finset.sum_congr rfl fun k hk => ?_).trans_le hTV
          obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
          have hg1 : g k = f k := by
            by_cases hle : k ≤ N
            · simp [g, hk1, hle]
            · have heq : k = N + 1 := by omega
              rw [heq, hfN]; simp [g, show ¬ N + 1 ≤ N by omega]
          have hg2 : g (k - 1) = f (k - 1) := by
            by_cases h1 : 1 ≤ k - 1
            · simp [g, h1, show k - 1 ≤ N by omega]
            · have heq : k - 1 = 0 := by omega
              rw [heq, hf0]; simp [g]
          rw [hg1, hg2]
        calc |∑ m ∈ Finset.range (N / q + 2), (g (m * q + a) - g (m * q + b))|
            ≤ ∑ m ∈ Finset.range (N / q + 2), |g (m * q + a) - g (m * q + b)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.range (N / q + 2), ∑ k ∈ Finset.Icc (m * q + a + 1) (m * q + b), |g k - g (k - 1)| :=
              Finset.sum_le_sum hstep_m
          _ = ∑ k ∈ (Finset.range (N / q + 2)).biUnion (fun m => Finset.Icc (m * q + a + 1) (m * q + b)), |g k - g (k - 1)| := hbi_eq
          _ ≤ ∑ k ∈ Finset.Icc 1 ((N / q + 2) * q + q), |g k - g (k - 1)| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ => abs_nonneg _
          _ ≤ 4 := hg_tv
          _ ≤ 6 := by norm_num
      rcases le_total r₀ s with hle | hle
      · exact hpair r₀ s hle hs_lt
      · rw [abs_sub_comm]; exact hpair s r₀ hle hr₀_lt
    -- Average `hshift` over `s ∈ Finset.range q`!
    have hsum_all : (∑ k ∈ Finset.Icc 1 N, f k) =
        ∑ s ∈ Finset.range q, ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s), f k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => k % q) (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hq))]
    have havg : (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = r % q), f k) - (1 / (q : ℝ)) * ∑ k ∈ Finset.Icc 1 N, f k =
        (1 / (q : ℝ)) * ∑ s ∈ Finset.range q,
          ((∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = r % q), f k) -
           (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s), f k)) := by
      rw [hsum_all, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hq_pos.ne']
    rw [havg, abs_mul, abs_of_pos (by positivity)]
    calc (1 / (q : ℝ)) * |∑ s ∈ Finset.range q, _|
        ≤ (1 / (q : ℝ)) * ∑ s ∈ Finset.range q, (6 : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hshift)) (by positivity)
      _ = 6 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hq_pos.ne']
  -- TV ≤ 4 for `f(c) = scsDyadW0 (c / C) * scsCutP P (α * c)` (`α > 0`, `C ≥ 1`)!
  have hTV_prod : ∀ (C α P : ℝ), 1 ≤ C → 0 < α → 0 < P →
      let f : ℕ → ℝ := fun c => scsDyadW0 ((c : ℝ) / C) * scsCutP P (α * (c : ℝ))
      f 0 = 0 ∧ f (⌊2 * C⌋₊ + 1) = 0 ∧ (∀ c, 0 ≤ f c ∧ f c ≤ 1) ∧
      (∑ c ∈ Finset.Icc 1 (⌊2 * C⌋₊ + 1), |f c - f (c - 1)|) ≤ 4 := by
    intro C α P hC hα hP f
    have hCpos : 0 < C := by linarith
    refine ⟨by simp only [f, Nat.cast_zero, zero_div, scsDyadW0_zero_of_le_half (by norm_num : (0 : ℝ) ≤ 1 / 2), zero_mul],
      ?_, fun c => ⟨mul_nonneg (scsDyadW0_nonneg _) (scsCutP_nonneg _ _),
        mul_le_one₀ (scsDyadW0_le_one _) (scsCutP_nonneg _ _) (scsCutP_le_one _ _)⟩, ?_⟩
    · have hgt : 2 ≤ ((⌊2 * C⌋₊ + 1 : ℕ) : ℝ) / C := by
        rw [le_div_iff₀ hCpos]; push_cast; linarith [Nat.lt_floor_add_one (2 * C)]
      dsimp only [f]; rw [scsDyadW0_zero_of_two_le hgt, zero_mul]
    · -- Split `|w(c) u(c) - w(c-1) u(c-1)| ≤ |w(c) - w(c-1)| + |u(c) - u(c-1)|`
      -- where `w(c) = scsDyadStep(c/C) - scsDyadStep(c/(2C))` and `u(c) = scsCutP P (α * c)`!
      -- Each of `scsDyadStep(c/C)`, `scsDyadStep(c/(2C))`, `1 - scsCutP P (α * c)` is MONOTONE in `[0, 1]`!
      -- So `∑ |g(c) - g(c-1)| = g(N+1) - g(0) ≤ 1` for each of the 3 monotone functions ⇒ total ≤ 3 ≤ 4!!
      have hmono_tv : ∀ (N : ℕ) (g : ℕ → ℝ), (∀ k, g k ≤ g (k + 1)) → (∀ k, 0 ≤ g k ∧ g k ≤ 1) →
          (∑ k ∈ Finset.Icc 1 N, |g k - g (k - 1)|) ≤ 1 := fun N g hmon hbd => by
        have h1 : ∀ k ∈ Finset.Icc 1 N, |g k - g (k - 1)| = g k - g (k - 1) := fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [abs_of_nonneg (sub_nonneg.mpr (by convert hmon (k - 1) using 2; omega))]
        rw [Finset.sum_congr rfl h1]
        have htel : (∑ k ∈ Finset.Icc 1 N, (g k - g (k - 1))) = g N - g 0 := by
          have hbij : (∑ k ∈ Finset.Icc 1 N, (g k - g (k - 1))) = ∑ t ∈ Finset.range N, (g (t + 1) - g t) :=
            Finset.sum_bij (fun k _ => k - 1) (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              (fun k₁ hk₁ k₂ hk₂ h => by have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
              (fun t ht => ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
              (fun k hk => by
                have hk1 := (Finset.mem_Icc.mp hk).1
                have h1 : k - 1 + 1 = k := by omega
                rw [h1])
          rw [hbij, Finset.sum_range_sub g N]
        rw [htel]; linarith [(hbd N).2, (hbd 0).1]
      let g1 : ℕ → ℝ := fun c => scsDyadStep ((c : ℝ) / C)
      let g2 : ℕ → ℝ := fun c => scsDyadStep ((c : ℝ) / (2 * C))
      let g3 : ℕ → ℝ := fun c => 1 - scsCutP P (α * (c : ℝ))
      have hg1_tv := hmono_tv (⌊2 * C⌋₊ + 1) g1 (fun k => Real.smoothTransition.monotone (by
        have : (k : ℝ) / C ≤ ((k + 1 : ℕ) : ℝ) / C := div_le_div_of_nonneg_right (by push_cast; linarith) hCpos.le
        linarith)) (fun k => ⟨scsDyadStep_nonneg _, scsDyadStep_le_one _⟩)
      have hg2_tv := hmono_tv (⌊2 * C⌋₊ + 1) g2 (fun k => Real.smoothTransition.monotone (by
        have : (k : ℝ) / (2 * C) ≤ ((k + 1 : ℕ) : ℝ) / (2 * C) := div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
        linarith)) (fun k => ⟨scsDyadStep_nonneg _, scsDyadStep_le_one _⟩)
      have hg3_tv := hmono_tv (⌊2 * C⌋₊ + 1) g3 (fun k => by
        dsimp only [g3, scsCutP]; simp only [sub_sub_cancel]
        exact Real.smoothTransition.monotone (by push_cast; nlinarith))
        (fun k => ⟨by dsimp only [g3]; linarith [scsCutP_le_one P (α * k)], by dsimp only [g3]; linarith [scsCutP_nonneg P (α * k)]⟩)
      have hpw : ∀ c ∈ Finset.Icc 1 (⌊2 * C⌋₊ + 1),
          |f c - f (c - 1)| ≤ |g1 c - g1 (c - 1)| + |g2 c - g2 (c - 1)| + |g3 c - g3 (c - 1)| := fun c _ => by
        set w1 := scsDyadW0 ((c : ℝ) / C); set w0 := scsDyadW0 (((c - 1 : ℕ) : ℝ) / C)
        set u1 := scsCutP P (α * (c : ℝ)); set u0 := scsCutP P (α * ((c - 1 : ℕ) : ℝ))
        have hrew : f c - f (c - 1) = (w1 - w0) * u1 + w0 * (u1 - u0) := by dsimp only [f, w1, w0, u1, u0]; ring
        have hw_eq : w1 - w0 = (g1 c - g1 (c - 1)) - (g2 c - g2 (c - 1)) := by
          dsimp only [w1, w0, g1, g2, scsDyadW0]; rw [div_div, mul_comm C 2, div_div, mul_comm C 2]; ring
        have hu_eq : u1 - u0 = -(g3 c - g3 (c - 1)) := by dsimp only [u1, u0, g3]; ring
        rw [hrew]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (scsCutP_nonneg _ _), abs_of_nonneg (scsDyadW0_nonneg _), hu_eq, abs_neg]
        have h1 : |w1 - w0| * u1 ≤ |w1 - w0| := mul_le_of_le_one_right (abs_nonneg _) (scsCutP_le_one _ _)
        have h2 : w0 * |g3 c - g3 (c - 1)| ≤ |g3 c - g3 (c - 1)| := mul_le_of_le_one_left (abs_nonneg _) (scsDyadW0_le_one _)
        have h3 : |w1 - w0| ≤ |g1 c - g1 (c - 1)| + |g2 c - g2 (c - 1)| := by rw [hw_eq]; exact abs_sub _ _
        linarith
      calc (∑ c ∈ Finset.Icc 1 (⌊2 * C⌋₊ + 1), |f c - f (c - 1)|)
          ≤ ∑ c ∈ Finset.Icc 1 (⌊2 * C⌋₊ + 1), (|g1 c - g1 (c - 1)| + |g2 c - g2 (c - 1)| + |g3 c - g3 (c - 1)|) :=
            Finset.sum_le_sum hpw
        _ = (∑ c ∈ Finset.Icc 1 (⌊2 * C⌋₊ + 1), |g1 c - g1 (c - 1)|) +
            (∑ c ∈ Finset.Icc 1 (⌊2 * C⌋₊ + 1), |g2 c - g2 (c - 1)|) +
            (∑ c ∈ Finset.Icc 1 (⌊2 * C⌋₊ + 1), |g3 c - g3 (c - 1)|) := by simp only [Finset.sum_add_distrib]
        _ ≤ 1 + 1 + 1 := by linarith
        _ ≤ 4 := by norm_num
  -- Now apply `h1d_prog` to EVERY `(q', a, b)` in `scsBoxErr`!
  refine ⟨1000 * (C_d * C_φ + 1), by positivity, fun h₁ j isSum2 Z₀ P A B C Q₀ W_q hh₁ hj hZ₀ hP hA hB hC hQ₀ hWq => ?_⟩
  unfold scsBoxErr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_q : ∀ q' ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j),
      |W_q ((q' : ℝ) / Q₀) * ∑ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
        scsDyadW0 ((a : ℝ) / A) * ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
          scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
            scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
            ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
             (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))| ≤
      50 * (C_d * C_φ + 1) * A * B * (2 * Q₀) ^ δ := fun q' hq' => by
    obtain ⟨hq'I, _, hcop_qj⟩ := Finset.mem_filter.mp hq'
    have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq'I).1
    have hq'_le : (q' : ℝ) ≤ 2 * Q₀ :=
      (show (q' : ℝ) ≤ (⌊2 * Q₀⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hq'I).2).trans (Nat.floor_le (by positivity))
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have hphi_pos : (0 : ℝ) < ((Nat.totient q' : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq'1
    rw [abs_mul, abs_of_nonneg (hWq _).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hWq _).2).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    -- Bound each `(a, b)` inner `c`-sum by `6 + 6 * d(q') * (q' / φ(q'))`!
    have hper_ab : ∀ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
        ∀ b ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          |∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
            scsDyadW0 ((c : ℝ) / C) *
              scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
              ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
               (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))| ≤
          6 + 6 * ((q'.divisors.card : ℕ) : ℝ) * ((q' : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) := by
      intro a ha b hb
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hcop_aq : a.Coprime q' := (Finset.mem_filter.mp ha).2
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      let Zq : ℝ := if isSum2 then (q' : ℝ) * Z₀ else Z₀
      have hZq_pos : 0 < Zq := by dsimp only [Zq]; split_ifs <;> positivity
      let α : ℝ := ((a * b : ℕ) : ℝ) / Zq
      have hα_pos : 0 < α := by dsimp only [α]; positivity
      let f : ℕ → ℝ := fun c => scsDyadW0 ((c : ℝ) / C) * scsCutP P (α * (c : ℝ))
      obtain ⟨hf0, hfN, hfb, hTV⟩ := hTV_prod C α P hC hα_pos (by linarith)
      have hf_eq : ∀ c : ℕ, scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) = f c := fun c => by
        dsimp only [f, α]; congr 2; push_cast; ring
      have hrew_sum : (∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
          scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
            ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
             (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
          (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁), f c) -
          (1 / ((Nat.totient q' : ℕ) : ℝ)) * ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q'), f c := by
        have h1 : ∀ c : ℕ, scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
            ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
             (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) =
            (if q' ∣ j * (a * b * c) + h₁ then f c else 0) -
            (1 / ((Nat.totient q' : ℕ) : ℝ)) * (if (b * c).Coprime q' then f c else 0) := fun c => by
          rw [hf_eq c]; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_filter, ← Finset.sum_filter]
      rw [hrew_sum]
      by_cases hcop_bq : b.Coprime q'
      · -- Both `a, b, j` are coprime to `q'`, so `q' ∣ j*a*b*c + h₁` is a SINGLE residue class `c % q' = r % q'`!
        have hcop_jab : (j * (a * b)).Coprime q' := hcop_qj.symm.mul_left (hcop_aq.mul_left hcop_bq)
        let r : ℕ := (ZMod.val ((j * (a * b) : ZMod q')⁻¹ * (-(h₁ : ZMod q'))))
        haveI : NeZero q' := ⟨by omega⟩
        have hAP_iff : ∀ c : ℕ, q' ∣ j * (a * b * c) + h₁ ↔ c % q' = r % q' := fun c => by
          have h1 : q' ∣ j * (a * b * c) + h₁ ↔ ((j * (a * b * c) + h₁ : ℕ) : ZMod q') = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).symm
          rw [h1]
          have hu : IsUnit ((j * (a * b) : ℕ) : ZMod q') := (ZMod.isUnit_iff_coprime _ _).mpr hcop_jab
          have h2 : ((j * (a * b * c) + h₁ : ℕ) : ZMod q') = 0 ↔ (c : ZMod q') = (r : ZMod q') := by
            have hcast : ((j * (a * b * c) + h₁ : ℕ) : ZMod q') =
                ((j * (a * b) : ℕ) : ZMod q') * (c : ZMod q') + (h₁ : ZMod q') := by push_cast; ring
            rw [hcast]
            have hr_cast : (r : ZMod q') = ((j * (a * b) : ℕ) : ZMod q')⁻¹ * (-(h₁ : ZMod q')) := by
              dsimp only [r]; rw [ZMod.natCast_zmod_val]; push_cast; rfl
            rw [hr_cast]
            constructor
            · intro h0
              have hneg : ((j * (a * b) : ℕ) : ZMod q') * (c : ZMod q') = -(h₁ : ZMod q') := eq_neg_of_add_eq_zero_left h0
              have hinv := congrArg (fun z : ZMod q' => ((j * (a * b) : ℕ) : ZMod q')⁻¹ * z) hneg
              rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul] at hinv
            · intro hc
              rw [hc, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, neg_add_cancel]
          rw [h2, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
        have hAP_bd : |(∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁), f c) -
            (1 / (q' : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c| ≤ 6 := by
          have hfilt : (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁) =
              (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => c % q' = r % q') := by
            ext c; simp only [Finset.mem_filter, hAP_iff]
          rw [hfilt]; exact h1d_prog ⌊2 * C⌋₊ q' r f hq'1 hf0 hfN hfb hTV
        -- Main term: Möbius inversion on `c.Coprime q'`!
        have hmob_cop : ∀ c : ℕ, (if c.Coprime q' then (1 : ℝ) else 0) =
            ∑ d ∈ q'.divisors, if d ∣ c then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := fun c => by
          have h1 : (∑ d ∈ (Nat.gcd c q').divisors, (ArithmeticFunction.moebius d : ℤ)) =
              if Nat.gcd c q' = 1 then 1 else 0 := by
            have h := congr_arg (fun F : ArithmeticFunction ℤ => F (Nat.gcd c q')) ArithmeticFunction.moebius_mul_coe_zeta
            rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h; rw [← h]
            have hda : (∑ x ∈ (Nat.gcd c q').divisorsAntidiagonal,
                ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
                ∑ x ∈ (Nat.gcd c q').divisorsAntidiagonal, ArithmeticFunction.moebius x.1 :=
              Finset.sum_congr rfl fun x hx => by
                have hx2 : x.2 ≠ 0 := fun h0 => by have := (Nat.mem_divisorsAntidiagonal.mp hx).1; rw [h0, mul_zero] at this; have := Nat.gcd_pos_of_pos_right c hq'1; omega
                simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
            rw [hda, Nat.sum_divisorsAntidiagonal (f := fun d _ => ArithmeticFunction.moebius d)]
          have h1R : (∑ d ∈ (Nat.gcd c q').divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = if c.Coprime q' then 1 else 0 := by
            have : ((∑ d ∈ (Nat.gcd c q').divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) =
                ((if Nat.gcd c q' = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h1
            push_cast at this
            by_cases hc : c.Coprime q'
            · rw [ite_eq_left hc]; rw [ite_eq_left (Nat.coprime_iff_gcd_eq_one.mp hc)] at this; exact this
            · rw [ite_eq_right hc]; rw [ite_eq_right (mt Nat.coprime_iff_gcd_eq_one.mpr hc)] at this; exact this
          rw [← h1R, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext d; simp only [Nat.mem_divisors, Finset.mem_filter]
          exact ⟨fun ⟨hd, _⟩ => ⟨⟨hd.trans (Nat.gcd_dvd_right c q'), by omega⟩, hd.trans (Nat.gcd_dvd_left c q')⟩,
            fun ⟨⟨hdq, _⟩, hdc⟩ => ⟨Nat.dvd_gcd hdc hdq, (Nat.gcd_pos_of_pos_right c hq'1).ne'⟩⟩
        have hMT_eq : (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q'), f c) =
            ∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => c % d = 0 % d), f c := by
          have hbc : ∀ c : ℕ, (b * c).Coprime q' ↔ c.Coprime q' := fun c =>
            ⟨fun h => h.coprime_dvd_left (dvd_mul_left c b), fun h => hcop_bq.mul_left h⟩
          have hmob : ∀ c : ℕ, (if (b * c).Coprime q' then (1 : ℝ) else 0) =
              ∑ d ∈ q'.divisors, if c % d = 0 % d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := fun c => by
            simp only [hbc c]
            rw [hmob_cop c]
            refine Finset.sum_congr rfl fun d _ => ?_
            simp only [Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]
          calc _ = ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, (if (b * c).Coprime q' then (1 : ℝ) else 0) * f c := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
            _ = ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, ∑ d ∈ q'.divisors,
                  (if c % d = 0 % d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) * f c :=
                Finset.sum_congr rfl fun c _ => by rw [hmob c, Finset.sum_mul]
            _ = _ := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        have htot_mob : (∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 / (d : ℝ))) =
            ((Nat.totient q' : ℕ) : ℝ) / (q' : ℝ) := by
          have h1 : (q' : ℝ) * (∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 / (d : ℝ))) =
              ((Nat.totient q' : ℕ) : ℝ) := by
            have hsum_phi : (∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((q' / d : ℕ) : ℝ)) =
                ((Nat.totient q' : ℕ) : ℝ) := by
              have hmob_cnt : (∑ c ∈ Finset.Icc 1 q', if c.Coprime q' then (1 : ℝ) else 0) =
                  ∑ c ∈ Finset.Icc 1 q', ∑ d ∈ q'.divisors, if d ∣ c then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 :=
                Finset.sum_congr rfl fun c _ => hmob_cop c
              rw [Finset.sum_comm] at hmob_cnt
              have hL : (∑ c ∈ Finset.Icc 1 q', if c.Coprime q' then (1 : ℝ) else 0) = ((Nat.totient q' : ℕ) : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 1; unfold Nat.totient
                refine Finset.card_bij (fun c _ => c % q') (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ heq => ?_) (fun r hr => ?_)
                · obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hc
                  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c hq'1), ?_⟩
                  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
                  exact hcop.gcd_eq_one
                · obtain ⟨hc₁I, _⟩ := Finset.mem_filter.mp hc₁; obtain ⟨hc₂I, _⟩ := Finset.mem_filter.mp hc₂
                  have h1 := Finset.mem_Icc.mp hc₁I; have h2 := Finset.mem_Icc.mp hc₂I
                  by_cases hq1 : c₁ = q' <;> by_cases hq2 : c₂ = q'
                  · omega
                  · subst hq1; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
                  · subst hq2; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
                  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; exact heq
                · obtain ⟨hrI, hrcop⟩ := Finset.mem_filter.mp hr
                  have hrlt := Finset.mem_range.mp hrI
                  by_cases hr0 : r = 0
                  · subst hr0; exact ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq'1, le_rfl⟩,
                      by simpa using hrcop.symm⟩, Nat.mod_self q'⟩
                  · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrcop.symm⟩,
                      Nat.mod_eq_of_lt hrlt⟩
              have hR : (∑ d ∈ q'.divisors, ∑ c ∈ Finset.Icc 1 q', if d ∣ c then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) =
                  ∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((q' / d : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl fun d hd => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                congr 2
                have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
                have hd_dvd : d ∣ q' := Nat.dvd_of_mem_divisors hd
                have hbij : ((Finset.Icc 1 q').filter (fun c => d ∣ c)).card = (Finset.Icc 1 (q' / d)).card := by
                  refine Finset.card_bij (fun c _ => c / d) (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ heq => ?_) (fun k hk => ?_)
                  · obtain ⟨hcI, hdc⟩ := Finset.mem_filter.mp hc
                    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hcI).1 hdc) hd1,
                      Nat.div_le_div_right (Finset.mem_Icc.mp hcI).2⟩
                  · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hc₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hc₂).2, heq]
                  · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
                    exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hk1,
                      by calc d * k ≤ d * (q' / d) := Nat.mul_le_mul_left d hk2
                        _ = q' := Nat.mul_div_cancel' hd_dvd⟩, dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hd1⟩
                rw [hbij, Nat.card_Icc]; exact Nat.add_sub_cancel (q' / d) 1
              linarith
            rw [← hsum_phi, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_dvd : d ∣ q' := Nat.dvd_of_mem_divisors hd
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
            have hcast : ((q' / d : ℕ) : ℝ) = (q' : ℝ) / (d : ℝ) := by
              rw [eq_div_iff hd_pos.ne']; exact_mod_cast Nat.div_mul_cancel hd_dvd
            rw [hcast]; ring
          rw [eq_div_iff hq'_pos.ne', mul_comm]; exact h1
        have hMT_bd : |(1 / ((Nat.totient q' : ℕ) : ℝ)) *
              (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q'), f c) -
            (1 / (q' : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c| ≤
            6 * ((q'.divisors.card : ℕ) : ℝ) * ((q' : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) := by
          rw [hMT_eq]
          have hrew_mt : (1 / ((Nat.totient q' : ℕ) : ℝ)) *
                (∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                  ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => c % d = 0 % d), f c) -
              (1 / (q' : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c =
              (1 / ((Nat.totient q' : ℕ) : ℝ)) * ∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                ((∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => c % d = 0 % d), f c) -
                 (1 / (d : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c) := by
            have htot' : (1 / ((Nat.totient q' : ℕ) : ℝ)) *
                (∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((1 / (d : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c)) =
                (1 / (q' : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c := by
              have hpull : (∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((1 / (d : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c)) =
                  (∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 / (d : ℝ))) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by ring
              rw [hpull, htot_mob]; field_simp [hphi_pos.ne', hq'_pos.ne']
            rw [← htot', ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun d _ => by ring
          rw [hrew_mt, abs_mul, abs_of_pos (by positivity)]
          let g_mob : ℕ → ℝ := fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ((∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => c % d = 0 % d), f c) -
             (1 / (d : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c)
          change (1 / ((Nat.totient q' : ℕ) : ℝ)) * |∑ d ∈ q'.divisors, g_mob d| ≤ _
          have hsum_d : (∑ d ∈ q'.divisors, |g_mob d|) ≤ ∑ _d ∈ q'.divisors, (6 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            dsimp only [g_mob]; rw [abs_mul]
            have hmob1 : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
              by_cases hsf : Squarefree d
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
                rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors d) with h | h <;> rw [h] <;> norm_num
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
            exact (mul_le_mul hmob1 (h1d_prog ⌊2 * C⌋₊ d 0 f (Nat.pos_of_mem_divisors hd) hf0 hfN hfb hTV)
              (abs_nonneg _) (by norm_num)).trans_eq (one_mul 6)
          have hq'ge1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
          calc (1 / ((Nat.totient q' : ℕ) : ℝ)) * |∑ d ∈ q'.divisors, g_mob d|
              ≤ (1 / ((Nat.totient q' : ℕ) : ℝ)) * ∑ _d ∈ q'.divisors, (6 : ℝ) :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs g_mob q'.divisors).trans hsum_d)
                  (one_div_nonneg.mpr hphi_pos.le)
            _ = (1 / ((Nat.totient q' : ℕ) : ℝ)) * (((q'.divisors.card : ℕ) : ℝ) * 6) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((q' : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) * (((q'.divisors.card : ℕ) : ℝ) * 6) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq'ge1 hphi_pos.le)
                  (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
            _ = 6 * ((q'.divisors.card : ℕ) : ℝ) * ((q' : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) := by ring
        have htri := abs_sub_le (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁), f c)
          ((1 / (q' : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c)
          ((1 / ((Nat.totient q' : ℕ) : ℝ)) * ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q'), f c)
        rw [abs_sub_comm ((1 / (q' : ℝ)) * _)] at htri
        linarith
      · -- `¬ b.Coprime q'`: BOTH filters are EMPTY!
        have hemp1 : (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
          apply hcop_bq; rw [Nat.coprime_iff_gcd_eq_one]
          have hd1 : Nat.gcd b q' ∣ h₁ := (Nat.dvd_add_right
            (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b q') a) c) j)).mp
            ((Nat.gcd_dvd_right b q').trans (Finset.mem_filter.mp hc).2)
          have hd2 : Nat.gcd b q' ∣ Nat.gcd q' h₁ := Nat.dvd_gcd (Nat.gcd_dvd_right b q') hd1
          rw [(Finset.mem_filter.mp hq').2.1.gcd_eq_one] at hd2; exact Nat.dvd_one.mp hd2
        have hemp2 : (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q') = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
          exact hcop_bq ((Finset.mem_filter.mp hc).2.coprime_dvd_left (dvd_mul_right b c))
        rw [hemp1, hemp2, Finset.sum_empty, mul_zero, sub_zero, abs_zero]
        exact add_nonneg (by norm_num)
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (div_nonneg hq'_pos.le hphi_pos.le))
    have hq'_fac : 6 + 6 * ((q'.divisors.card : ℕ) : ℝ) * ((q' : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) ≤
        12 * (C_d * C_φ + 1) * (2 * Q₀) ^ δ := by
      have hd_b := (hCd q' hq'1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq'_le (by positivity)) hCd_pos.le)
      have hφ_b := (hCφ q' hq'1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq'_le (by positivity)) hCφ_pos.le)
      have hprod_b : ((q'.divisors.card : ℕ) : ℝ) * ((q' : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) ≤
          C_d * C_φ * (2 * Q₀) ^ δ := by
        calc _ ≤ (C_d * (2 * Q₀) ^ (δ / 2)) * (C_φ * (2 * Q₀) ^ (δ / 2)) :=
              mul_le_mul hd_b hφ_b (by positivity) (by positivity)
          _ = C_d * C_φ * ((2 * Q₀) ^ (δ / 2) * (2 * Q₀) ^ (δ / 2)) := by ring
          _ = C_d * C_φ * (2 * Q₀) ^ δ := by rw [← Real.rpow_add (by positivity)]; congr 2; ring
      have hge1 : (1 : ℝ) ≤ (2 * Q₀) ^ δ := Real.one_le_rpow (by linarith) hδ.le
      have h6c : 0 ≤ C_d * C_φ * (2 * Q₀) ^ δ := by positivity
      linarith
    calc (∑ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'), |scsDyadW0 ((a : ℝ) / A) * _|)
        ≤ ∑ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
            ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              (6 + 6 * ((q'.divisors.card : ℕ) : ℝ) * ((q' : ℝ) / ((Nat.totient q' : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [abs_mul, abs_of_nonneg (scsDyadW0_nonneg _)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (scsDyadW0_le_one _)).trans ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
          have hpull : (∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
              scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
                scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
                ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
              scsDyadW0 ((b : ℝ) / B) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
                scsDyadW0 ((c : ℝ) / C) *
                  scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
                  ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                   (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          rw [hpull, abs_mul, abs_of_nonneg (scsDyadW0_nonneg _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (scsDyadW0_le_one _)).trans (hper_ab a ha b hb)
      _ ≤ (2 * A) * (2 * B) * (12 * (C_d * C_φ + 1) * (2 * Q₀) ^ δ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcA : (((Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q')).card : ℝ) ≤ 2 * A := by
            have h1 : ((Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q')).card ≤ ⌊2 * A⌋₊ :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by rw [Nat.card_Icc]; omega)
            exact (by exact_mod_cast h1 : _ ≤ (⌊2 * A⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
          have hcB : ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ≤ 2 * B := by
            rw [Nat.card_Icc]
            exact (show ((⌊2 * B⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ (⌊2 * B⌋₊ : ℝ) by exact_mod_cast (by omega : ⌊2 * B⌋₊ + 1 - 1 ≤ ⌊2 * B⌋₊)).trans
              (Nat.floor_le (by positivity))
          calc _ ≤ (2 * A) * ((2 * B) * (12 * (C_d * C_φ + 1) * (2 * Q₀) ^ δ)) :=
                mul_le_mul hcA (mul_le_mul hcB hq'_fac (by positivity) (by positivity)) (by positivity) (by positivity)
            _ = _ := by ring
      _ ≤ 50 * (C_d * C_φ + 1) * A * B * (2 * Q₀) ^ δ := by
          have : 0 ≤ (C_d * C_φ + 1) * A * B * (2 * Q₀) ^ δ := by positivity
          linarith
  have hcQ : (((Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j)).card : ℝ) ≤ 2 * Q₀ := by
    have h1 : ((Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j)).card ≤ ⌊2 * Q₀⌋₊ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by rw [Nat.card_Icc]; omega)
    exact (by exact_mod_cast h1 : _ ≤ (⌊2 * Q₀⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  calc (∑ q' ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j), |W_q ((q' : ℝ) / Q₀) * _|)
      ≤ ∑ _q' ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j),
          (50 * (C_d * C_φ + 1) * A * B * (2 * Q₀) ^ δ) := Finset.sum_le_sum hper_q
    _ = (((Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j)).card : ℝ) *
          (50 * (C_d * C_φ + 1) * A * B * (2 * Q₀) ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q₀) * (50 * (C_d * C_φ + 1) * A * B * (2 * Q₀) ^ δ) :=
          mul_le_mul_of_nonneg_right hcQ (by positivity)
    _ ≤ 1000 * (C_d * C_φ + 1) * A * B * Q₀ * (2 * Q₀) ^ δ := by
          have : 0 ≤ (C_d * C_φ + 1) * A * B * Q₀ * (2 * Q₀) ^ δ := by positivity
          linarith

/-! ### 6. Master Hyperbola Reduction Theorem to Smooth Sorted Boxes `scsBoxErr` -/


end Bfi47Scs
