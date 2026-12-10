import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Bad.Base

/-! Bad-state removal, part L5: counting the bad cells for test (G1#) and (G2).

Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2 (Minor/Bad/L5.lean) for
Karalis-Cleveland Zenodo v4 (Section 17.1 eq. (17.1)): test (G1#) uses l ≤ Y^(49/100)
and distInt > Y^(-51/100), giving measure bound Y^(-1/50). -/

namespace KcThm16.BadB

open scoped BigOperators

variable {ι ζ T K δ : ℝ} {Λ : ℕ → ℝ}

/-! Region L5 -/

-- Naturals in an open real interval (a, b): at most b - a + 1 of them.
open Classical in
theorem L5h_card_Ioo (s : Finset ℕ) (a b : ℝ) (hab : a ≤ b) :
    ((s.filter (fun i : ℕ => a < (i : ℝ) ∧ (i : ℝ) < b)).card : ℝ) ≤ b - a + 1 := by
  set t := s.filter (fun i : ℕ => a < (i : ℝ) ∧ (i : ℝ) < b) with ht
  have hsub : t.image (fun i : ℕ => (i : ℤ)) ⊆ Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1) := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    rw [ht, Finset.mem_filter] at hi
    obtain ⟨_, h1, h2⟩ := hi
    have k1 : ⌊a⌋ < (i : ℤ) := Int.floor_lt.2 (by exact_mod_cast h1)
    have k2 : (i : ℤ) < ⌈b⌉ := Int.lt_ceil.2 (by exact_mod_cast h2)
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hcard : t.card ≤ (⌈b⌉ - 1 - ⌊a⌋).toNat := by
    have h1 : t.card = (t.image (fun i : ℕ => (i : ℤ))).card :=
      (Finset.card_image_of_injective _ Nat.cast_injective).symm
    have h2 := Finset.card_le_card hsub
    rw [Int.card_Icc] at h2
    have h3 : ⌈b⌉ - 1 + 1 - (⌊a⌋ + 1) = ⌈b⌉ - 1 - ⌊a⌋ := by ring
    rw [h3] at h2
    omega
  have hc1 := Int.ceil_lt_add_one b
  have hc2 := Int.sub_one_lt_floor a
  rcases le_or_gt 0 (⌈b⌉ - 1 - ⌊a⌋) with hm | hm
  · have e : (((⌈b⌉ - 1 - ⌊a⌋).toNat : ℕ) : ℝ) = ((⌈b⌉ - 1 - ⌊a⌋ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]
    calc (t.card : ℝ) ≤ (((⌈b⌉ - 1 - ⌊a⌋).toNat : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ((⌈b⌉ - 1 - ⌊a⌋ : ℤ) : ℝ) := e
      _ ≤ b - a + 1 := by push_cast; linarith
  · have e : (⌈b⌉ - 1 - ⌊a⌋).toNat = 0 := Int.toNat_eq_zero.2 hm.le
    rw [e] at hcard
    have e2 : t.card = 0 := Nat.le_zero.mp hcard
    rw [e2]
    push_cast
    linarith

-- An open interval (c - w, c + w) meets at most 2 G w + 2 of the closed cells [i/G, (i+1)/G].
open Classical in
theorem L5h_cells_interval (G : ℕ) (hG : 1 ≤ G) (c w : ℝ) (hw : 0 ≤ w) :
    (((Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        c - w < r ∧ r < c + w)).card : ℝ) ≤ 2 * G * w + 2 := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hsub : (Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧
        r ≤ ((i : ℝ) + 1) / G ∧ c - w < r ∧ r < c + w) ⊆
      (Finset.range G).filter (fun i : ℕ => (G : ℝ) * (c - w) - 1 < (i : ℝ) ∧
        (i : ℝ) < (G : ℝ) * (c + w)) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hiG, r, hr1, hr2, hr3, hr4⟩ := hi
    refine ⟨hiG, ?_, ?_⟩
    · have e1 : r * G ≤ (i : ℝ) + 1 := (le_div_iff₀ hGpos).1 hr2
      have e2 : (G : ℝ) * (c - w) < G * r := mul_lt_mul_of_pos_left hr3 hGpos
      linarith
    · have e1 : (i : ℝ) ≤ r * G := (div_le_iff₀ hGpos).1 hr1
      have e2 : (G : ℝ) * r < G * (c + w) := mul_lt_mul_of_pos_left hr4 hGpos
      linarith
  have hGw : 0 ≤ (G : ℝ) * w := mul_nonneg hGpos.le hw
  have h1 := L5h_card_Ioo (Finset.range G) ((G : ℝ) * (c - w) - 1) ((G : ℝ) * (c + w))
    (by nlinarith)
  calc _ ≤ (((Finset.range G).filter (fun i : ℕ => (G : ℝ) * (c - w) - 1 < (i : ℝ) ∧
        (i : ℝ) < (G : ℝ) * (c + w))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := h1
    _ = 2 * G * w + 2 := by ring

-- Core cell count: at most 6 G δ + 4 |N| + 2 cells contain r with dist(N r, Z) < δ.
open Classical in
theorem L5h_cell_core (N : ℤ) (hN : N ≠ 0) (δ : ℝ) (hδ : 0 < δ) (G : ℕ) (hG : 1 ≤ G) :
    (((Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| < δ)).card : ℝ) ≤
      6 * G * δ + 4 * |(N : ℝ)| + 2 := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hn1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|N| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h2
  have hnpos : (0 : ℝ) < |(N : ℝ)| := by linarith
  set n : ℝ := |(N : ℝ)| with hn
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · calc _ ≤ ((Finset.range G).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = G := by simp
      _ ≤ 6 * G * δ + 4 * n + 2 := by nlinarith
  set w : ℝ := δ / n with hwdef
  have hw : 0 ≤ w := div_nonneg hδ.le hnpos.le
  set A : ℤ → Finset ℕ := fun k => (Finset.range G).filter (fun i : ℕ => ∃ r : ℝ,
      (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
      (k : ℝ) / N - w < r ∧ r < (k : ℝ) / N + w) with hA
  have hsub : (Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧
      r ≤ ((i : ℝ) + 1) / G ∧ |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| < δ) ⊆
      (Finset.Icc (-|N|) |N|).biUnion A := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiG, r, hr1, hr2, hd⟩ := hi
    have hiG' : i < G := Finset.mem_range.1 hiG
    have hr0 : 0 ≤ r := le_trans (div_nonneg (Nat.cast_nonneg _) hGpos.le) hr1
    have hr1' : r ≤ 1 := by
      refine le_trans hr2 ?_
      rw [div_le_one hGpos]
      have : i + 1 ≤ G := hiG'
      exact_mod_cast this
    set k : ℤ := round ((N : ℝ) * r) with hk
    have hd' : |(N : ℝ) * r - k| < δ := hd
    rw [Finset.mem_biUnion]
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_Icc, ← abs_le]
      have e1 : |(N : ℝ) * r| ≤ n := by
        rw [abs_mul, abs_of_nonneg hr0]
        nlinarith
      have e2 : |(k : ℝ)| ≤ |(N : ℝ) * r| + |(N : ℝ) * r - k| := by
        have := abs_sub_abs_le_abs_sub ((k : ℝ)) ((N : ℝ) * r)
        rw [abs_sub_comm ((k : ℝ)) ((N : ℝ) * r)] at this
        linarith
      have e3 : ((|k| : ℤ) : ℝ) < ((|N| + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have e4 : |k| < |N| + 1 := by exact_mod_cast e3
      omega
    · rw [hA, Finset.mem_filter]
      refine ⟨hiG, r, hr1, hr2, ?_⟩
      have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      have e1 : (N : ℝ) * r - k = (N : ℝ) * (r - (k : ℝ) / N) := by
        field_simp
      have e2 : |r - (k : ℝ) / N| < w := by
        rw [e1, abs_mul] at hd'
        rw [hwdef, lt_div_iff₀ hnpos]
        linarith
      rw [abs_lt] at e2
      constructor <;> linarith
  have hAk : ∀ k ∈ Finset.Icc (-|N|) |N|, ((A k).card : ℝ) ≤ 2 * G * w + 2 := by
    intro k _
    exact L5h_cells_interval G hG _ w hw
  have hcI : ((Finset.Icc (-|N|) |N|).card : ℝ) = 2 * n + 1 := by
    rw [Int.card_Icc]
    have e : |N| + 1 - -|N| = 2 * |N| + 1 := by ring
    rw [e]
    have hnn : (0 : ℤ) ≤ 2 * |N| + 1 := by positivity
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    push_cast
    ring
  have hq : (G : ℝ) * w ≤ G * δ := by
    apply mul_le_mul_of_nonneg_left _ hGpos.le
    exact div_le_self hδ.le hn1
  have hnq : n * ((G : ℝ) * w) = G * δ := by
    rw [hwdef]
    field_simp
  calc _ ≤ (((Finset.Icc (-|N|) |N|).biUnion A).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.Icc (-|N|) |N|, ((A k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc (-|N|) |N|, (2 * G * w + 2) := Finset.sum_le_sum hAk
    _ = (2 * n + 1) * (2 * G * w + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcI]
    _ = 4 * (n * ((G : ℝ) * w)) + 2 * ((G : ℝ) * w) + 4 * n + 2 := by ring
    _ ≤ 6 * G * δ + 4 * n + 2 := by rw [hnq]; linarith

-- Cells of width 1/G meeting the set of r in [0,1) with distance(N r, Z) at most δ.
open Classical in
theorem L5a_cells_near_int (N : ℤ) (hN : N ≠ 0) (δ : ℝ) (hδ : 0 ≤ δ) (G : ℕ) (hG : 1 ≤ G) :
    (((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| ≤ δ)).card : ℝ) ≤
      10 * (G : ℝ) * δ + 6 * (|N| : ℝ) + 9 := by
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hεpos : (0 : ℝ) < 1 / (6 * (G : ℝ)) := by positivity
  have hδ'pos : (0 : ℝ) < 3 * δ / 2 + 1 / (6 * (G : ℝ)) := by linarith
  have hsub : (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| ≤ δ) ⊆
      (Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| < 3 * δ / 2 + 1 / (6 * (G : ℝ))) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hi, r, h1, h2, -, -, h5⟩ := hi
    refine ⟨hi, r, h1, h2, ?_⟩
    linarith
  have hcore := L5h_cell_core N hN (3 * δ / 2 + 1 / (6 * (G : ℝ))) hδ'pos G hG
  have hcard : (((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| ≤ δ)).card : ℝ) ≤
      (((Finset.range G).filter (fun i : ℕ => ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| < 3 * δ / 2 + 1 / (6 * (G : ℝ)))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmul : 6 * (G : ℝ) * (3 * δ / 2 + 1 / (6 * (G : ℝ))) = 9 * (G : ℝ) * δ + 1 := by
    field_simp
    ring
  have hGδ : 0 ≤ (G : ℝ) * δ := mul_nonneg hGpos.le hδ
  have habs : |(N : ℝ)| = (|N| : ℝ) := rfl
  have habs0 : 0 ≤ |(N : ℝ)| := abs_nonneg _
  rw [← habs]
  linarith

-- Three-spaced sets: 7 times the sum of 2^j is at most 2^m when all elements are at most m - 3.
theorem L5h_spaced_sum {H k : ℕ} {Jp : Finset ℕ} (hJp : MH H k Λ Jp T K) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ a ∈ S, a < m) : 6 * ∑ j ∈ S, Λ j ≤ Λ m := by
  have h0 : ∀ j, 0 ≤ Λ j := fun j => by linarith [hJp.lo j, hJp.T40]
  have hrange : ∀ m : ℕ, 6 * ∑ j ∈ Finset.range m, Λ j ≤ Λ m := by
    intro m
    induction m with
    | zero => simp [h0 0]
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hJp.2.2.2.1 n]
  have hsub : S ⊆ Finset.range m := fun a ha => Finset.mem_range.2 (hS a ha)
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => h0 j)
  linarith [hrange m]
-- A product of factors each bounded by an exponential.
theorem L5h_isProd_le {Λ : ℕ → ℝ} (U : Finset ℕ) (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j ∈ U, (f j : ℝ) ≤ Real.exp (2 * Λ j))
    (hn : n = ∏ j ∈ U, f j) :
    (n : ℝ) ≤ Real.exp (∑ j ∈ U, 2 * Λ j) := by
  rw [hn, Nat.cast_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) hf

-- A finite set of positive integers bounded by X has at most X elements.
theorem L5h_card_le_of_le {S : Finset ℕ} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ X) : (S.card : ℝ) ≤ X := by
  have hsub : S ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨(h n hn).1, Nat.le_floor (h n hn).2⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 : (S.card : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
  exact h2.trans (Nat.floor_le hX)

-- Sum of reciprocals of products of one factor from each class.
theorem L5h_sum_inv_prod_le (H : ℕ) (U : Finset ℕ) (Q : ℕ → ℕ → Prop) (R : ℕ → Prop)
    {instR : DecidablePred R} {instQ : ∀ j, DecidablePred (Q j)}
    (hR : ∀ n, R n → ∃ f : ℕ → ℕ, (∀ j ∈ U, Q j (f j)) ∧ n = ∏ j ∈ U, f j) :
    ∑ n ∈ (Finset.Icc 1 H).filter R, (1 : ℝ) / (n : ℝ) ≤
      ∏ j ∈ U, ∑ p ∈ (Finset.Icc 1 H).filter (Q j), (1 : ℝ) / (p : ℝ) := by
  set P : ℕ → Finset ℕ := fun j => (Finset.Icc 1 H).filter (Q j) with hP
  rw [Finset.prod_sum U P (fun j p => (1 : ℝ) / (p : ℝ))]
  set g : ((j : ℕ) → j ∈ U → ℕ) → ℕ := fun F => ∏ x ∈ U.attach, F x.1 x.2 with hg
  have hsub : (Finset.Icc 1 H).filter R ⊆ (U.pi P).image g := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnH⟩, hRn⟩ := hn
    obtain ⟨f, hf, rfl⟩ := hR _ hRn
    rw [Finset.mem_image]
    refine ⟨fun j _ => f j, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro j hj
      have hdvd : f j ∣ ∏ i ∈ U, f i := Finset.dvd_prod_of_mem f hj
      have hpos : 0 < f j := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hle : f j ≤ ∏ i ∈ U, f i := Nat.le_of_dvd (by omega) hdvd
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpos, by omega⟩, hf j hj⟩
    · simp only [hg]
      exact Finset.prod_attach U f
  calc ∑ n ∈ (Finset.Icc 1 H).filter R, (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ (U.pi P).image g, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ F ∈ U.pi P, (1 : ℝ) / (g F : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = ∑ F ∈ U.pi P, ∏ x ∈ U.attach, (1 : ℝ) / (F x.1 x.2 : ℝ) := by
          apply Finset.sum_congr rfl
          intro F _
          simp only [hg, Nat.cast_prod, one_div, Finset.prod_inv_distrib]

-- Divisors of c = prod_j prod_{p in S j} p that are products of one factor per class.
theorem L5h_card_divisors_active (Q : ℕ → ℕ → Prop) (Jp : Finset ℕ) (S : ℕ → Finset ℕ)
    (m : ℕ) (hQp : ∀ j p, Q j p → p.Prime)
    (hdisj : ∀ j₁ j₂ p, Q j₁ p → Q j₂ p → j₁ = j₂)
    (hS : ∀ j ∈ Jp, ∀ p ∈ S j, Q j p) (hScard : ∀ j ∈ Jp, (S j).card ≤ m) (c : ℕ)
    (hc : c = ∏ j ∈ Jp, ∏ p ∈ S j, p) (T : Finset ℕ)
    (hT : ∀ b ∈ T, b ∣ c ∧ ∃ f : ℕ → ℕ, (∀ j ∈ Jp, Q j (f j)) ∧ b = ∏ j ∈ Jp, f j) :
    T.card ≤ m ^ Jp.card := by
  have hsub : T ⊆ (Jp.pi S).image (fun F => ∏ x ∈ Jp.attach, F x.1 x.2) := by
    intro b hb
    obtain ⟨hbc, f, hf, rfl⟩ := hT b hb
    rw [Finset.mem_image]
    refine ⟨fun j _ => f j, ?_, Finset.prod_attach Jp f⟩
    rw [Finset.mem_pi]
    intro j hj
    have hp : (f j).Prime := hQp j (f j) (hf j hj)
    have hdvd : f j ∣ c := (Finset.dvd_prod_of_mem f hj).trans hbc
    rw [hc] at hdvd
    obtain ⟨j', hj', hdvd'⟩ := prime_dvd_finset_prod hp hdvd
    obtain ⟨p, hpS, hdvd''⟩ := prime_dvd_finset_prod hp hdvd'
    have hpQ := hS j' hj' p hpS
    have hpp : p.Prime := hQp j' p hpQ
    have heq : f j = p := (Nat.prime_dvd_prime_iff_eq hp hpp).1 hdvd''
    have hfj := hf j hj
    rw [heq] at hfj
    have hjj : j = j' := hdisj j j' p hfj hpQ
    rw [heq, hjj]
    exact hpS
  calc T.card ≤ ((Jp.pi S).image (fun F => ∏ x ∈ Jp.attach, F x.1 x.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Jp.pi S).card := Finset.card_image_le
    _ = ∏ j ∈ Jp, (S j).card := Finset.card_pi Jp S
    _ ≤ ∏ _j ∈ Jp, m := Finset.prod_le_prod hScard
    _ = m ^ Jp.card := Finset.prod_const m

-- Markov over cells.
theorem L5h_markov {ι κ : Type*} [DecidableEq ι] (Bad : Finset ι) (T : Finset κ) (w : κ → ℝ)
    (hw : ∀ t ∈ T, 0 ≤ w t) (Cnt : κ → Finset ι) (θ : ℝ)
    (h : ∀ i ∈ Bad, θ ≤ ∑ t ∈ T, if i ∈ Cnt t then w t else 0) :
    θ * (Bad.card : ℝ) ≤ ∑ t ∈ T, w t * ((Cnt t).card : ℝ) := by
  calc θ * (Bad.card : ℝ) = ∑ _i ∈ Bad, θ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ Bad, ∑ t ∈ T, (if i ∈ Cnt t then w t else 0) := Finset.sum_le_sum h
    _ = ∑ t ∈ T, ∑ i ∈ Bad, (if i ∈ Cnt t then w t else 0) := Finset.sum_comm
    _ ≤ ∑ t ∈ T, w t * ((Cnt t).card : ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hw t ht)
      exact_mod_cast Finset.card_le_card (fun i hi => (Finset.mem_filter.1 hi).2)

-- At most (J+1)^k active divisors of c.
open Classical in
theorem L5h_Bset_card {H k J D Y : ℕ} {Jp : Finset ℕ} (hH : 4 ≤ H)
    (hΛ2 : ∀ j₁ j₂ : ℕ, j₁ < j₂ → 2 * Λ j₁ ≤ Λ j₂) (hJp_card : Jp.card = k) (c : ℕ) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    isProdCard (J + 1) c →
    ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) ≤
      ((J : ℝ) + 1) ^ k := by
  intro L inInt P_j isActiveProd isProdCard A_Y hc
  obtain ⟨S, hS, hcS⟩ := hc
  have h := L5h_card_divisors_active inInt Jp S (J + 1)
    (fun j p hp => hp.1)
    (fun j₁ j₂ p h1 h2 => by
      by_contra hne
      exact inInt_disjoint hΛ2 hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩)
    (fun j hj p hp => (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 (hS j hj)).1 hp)).2)
    (fun j hj => le_of_eq (Finset.mem_powersetCard.1 (hS j hj)).2)
    c hcS (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D))
    (fun b hb => by
      have hb' := Finset.mem_filter.1 hb
      exact ⟨Nat.dvd_of_mem_divisors hb'.1, (Finset.mem_filter.1 hb'.2.1).2⟩)
  rw [hJp_card] at h
  exact_mod_cast h

open Classical in
theorem L5b_dioph_cells {H k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := (Finset.Ioc N₁ N₂).filter
      (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
          (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MH H k Λ Jp T K →
    (Y : ℝ) ≤ Real.exp K →
    ∀ c ∈ C_set,
      (((Finset.range G).filter (fun i : ℕ =>
        ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
          ¬ (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
              (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)))).card : ℝ) ≤
        (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 50)) +
          21 * ((J : ℝ) + 1) ^ k * (D : ℝ) * Real.exp (2 * K) := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
  intro hJp hY c hc
  have hJcard : Jp.card = k := hJp.card
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hYpos : (0 : ℝ) < (Y : ℝ) := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
    linarith
  have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg _
  have hBcard : ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) ≤
      ((J : ℝ) + 1) ^ k :=
    L5h_Bset_card (J := J) (D := D) (Y := Y) hH hJp.sp2 hJcard c (Finset.mem_filter.1 hc).2
  have hδ0 : (0 : ℝ) ≤ (Y : ℝ) ^ (-(51 : ℝ) / 100) := Real.rpow_nonneg hYpos.le _
  have hnY : ((⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊ : ℕ) : ℝ) ≤ (Y : ℝ) ^ ((49 : ℝ) / 100) :=
    Nat.floor_le (Real.rpow_nonneg hYpos.le _)
  have hlogY : Real.log (Y : ℝ) ≤ K := (Real.log_le_iff_le_exp hYpos).2 hY
  have hlY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1)
  have hL12 : (0 : ℝ) ≤ K := le_trans hlY0 hlogY
  set n : ℕ := ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊ with hn
  have hn2 : (n : ℝ) ^ 2 ≤ Real.exp (2 * K) := by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hY5 : (Y : ℝ) ^ ((49 : ℝ) / 100) = Real.exp (Real.log (Y : ℝ) * (49 / 100)) :=
      Real.rpow_def_of_pos hYpos _
    calc (n : ℝ) ^ 2 ≤ ((Y : ℝ) ^ ((49 : ℝ) / 100)) ^ 2 := pow_le_pow_left₀ h0 hnY 2
      _ = Real.exp (Real.log (Y : ℝ) * (49 / 100) + Real.log (Y : ℝ) * (49 / 100)) := by
          rw [hY5, sq, ← Real.exp_add]
      _ ≤ Real.exp (2 * K) := Real.exp_le_exp.2 (by linarith)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; norm_num
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hδn : (Y : ℝ) ^ (-(51 : ℝ) / 100) * (n : ℝ) ≤ (Y : ℝ) ^ (-(1 : ℝ) / 50) := by
    calc (Y : ℝ) ^ (-(51 : ℝ) / 100) * (n : ℝ)
        ≤ (Y : ℝ) ^ (-(51 : ℝ) / 100) * (Y : ℝ) ^ ((49 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left hnY hδ0
      _ = (Y : ℝ) ^ (-(51 : ℝ) / 100 + (49 : ℝ) / 100) := by rw [Real.rpow_add hYpos]
      _ = (Y : ℝ) ^ (-(1 : ℝ) / 50) := by norm_num
  let Cl : ℕ → ℕ → Finset ℕ := fun b l => (Finset.range G).filter (fun i : ℕ =>
    ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
      |(((l : ℤ) * ((c / b : ℕ) : ℤ) : ℤ) : ℝ) * r -
        (round ((((l : ℤ) * ((c / b : ℕ) : ℤ) : ℤ) : ℝ) * r) : ℝ)| ≤
          (Y : ℝ) ^ (-(51 : ℝ) / 100))
  have hsub : (Finset.range G).filter (fun i : ℕ =>
        ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
          ¬ (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 n,
              (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r))) ⊆
      (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).biUnion
        (fun b => (Finset.Icc 1 n).biUnion (fun l => Cl b l)) := by
    intro i hi
    obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hnot⟩ := Finset.mem_filter.1 hi
    push Not at hnot
    obtain ⟨b, hb, l, hl, hle⟩ := hnot
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_biUnion.2 ⟨l, hl, ?_⟩⟩
    refine Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', ?_⟩
    have e : (((l : ℤ) * ((c / b : ℕ) : ℤ) : ℤ) : ℝ) * r = (l : ℝ) * ((c / b : ℕ) : ℝ) * r := by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [e]
    exact hle
  have hcl : ∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
      ∀ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ) ≤
        10 * (G : ℝ) * (Y : ℝ) ^ (-(51 : ℝ) / 100) + 12 * (D : ℝ) * (n : ℝ) + 9 := by
    intro b hb l hl
    have hb' := Finset.mem_filter.1 hb
    have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
    have hln : l ≤ n := (Finset.mem_Icc.1 hl).2
    have hcb : c / b < 2 * D := hb'.2.2.2
    have hcbD : D ≤ c / b := hb'.2.2.1
    have hN0 : ((l : ℤ) * ((c / b : ℕ) : ℤ)) ≠ 0 := by
      have h1 : (0 : ℤ) < (l : ℤ) := by exact_mod_cast hl1
      have h2 : (0 : ℤ) < ((c / b : ℕ) : ℤ) := by
        have : 0 < c / b := lt_of_lt_of_le hD1 hcbD
        exact_mod_cast this
      positivity
    have h5 : ((Cl b l).card : ℝ) ≤ 10 * (G : ℝ) * (Y : ℝ) ^ (-(51 : ℝ) / 100) +
        6 * |((((l : ℤ) * ((c / b : ℕ) : ℤ)) : ℤ) : ℝ)| + 9 :=
      L5a_cells_near_int ((l : ℤ) * ((c / b : ℕ) : ℤ)) hN0 _ hδ0 G hG1
    have habs : |((((l : ℤ) * ((c / b : ℕ) : ℤ)) : ℤ) : ℝ)| ≤ 2 * (D : ℝ) * (n : ℝ) := by
      have e : ((((l : ℤ) * ((c / b : ℕ) : ℤ)) : ℤ) : ℝ) = (l : ℝ) * ((c / b : ℕ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      have h1 : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln
      have h2 : ((c / b : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
        have : c / b ≤ 2 * D := hcb.le
        exact_mod_cast this
      have h3 : (0 : ℝ) ≤ ((c / b : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
      rw [e, abs_of_nonneg (mul_nonneg h4 h3)]
      nlinarith
    linarith
  have hsum_b : ∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
      ∑ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ) ≤
        10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
          21 * (D : ℝ) * Real.exp (2 * K) := by
    intro b hb
    have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc ∑ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ)
        ≤ ∑ _l ∈ Finset.Icc 1 n,
            (10 * (G : ℝ) * (Y : ℝ) ^ (-(51 : ℝ) / 100) + 12 * (D : ℝ) * (n : ℝ) + 9) :=
          Finset.sum_le_sum (hcl b hb)
      _ = (n : ℝ) * (10 * (G : ℝ) * (Y : ℝ) ^ (-(51 : ℝ) / 100) + 12 * (D : ℝ) * (n : ℝ) + 9) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = 10 * (G : ℝ) * ((Y : ℝ) ^ (-(51 : ℝ) / 100) * (n : ℝ)) + 12 * (D : ℝ) * (n : ℝ) ^ 2 +
            9 * (n : ℝ) := by ring
      _ ≤ 10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
            21 * (D : ℝ) * Real.exp (2 * K) := by
          have e1 := mul_le_mul_of_nonneg_left hδn hG0
          have e2 := mul_le_mul_of_nonneg_left hn2 (by linarith : (0 : ℝ) ≤ (D : ℝ))
          have hE : 0 ≤ Real.exp (2 * K) := (Real.exp_pos _).le
          have e3 : Real.exp (2 * K) ≤ (D : ℝ) * Real.exp (2 * K) := by
            nlinarith
          nlinarith
  have hpos : 0 ≤ 10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
      21 * (D : ℝ) * Real.exp (2 * K) := by positivity
  calc _ ≤ (((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).biUnion
        (fun b => (Finset.Icc 1 n).biUnion (fun l => Cl b l))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          (((Finset.Icc 1 n).biUnion (fun l => Cl b l)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          ∑ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ) := by
        apply Finset.sum_le_sum
        intro b _
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          (10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
            21 * (D : ℝ) * Real.exp (2 * K)) := Finset.sum_le_sum hsum_b
    _ = ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) *
          (10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
            21 * (D : ℝ) * Real.exp (2 * K)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((J : ℝ) + 1) ^ k * (10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
            21 * (D : ℝ) * Real.exp (2 * K)) :=
        mul_le_mul_of_nonneg_right hBcard hpos
    _ = _ := by ring

-- Combinatorial core of the collision count: Markov over cells plus the cell count.
open Classical in
theorem L5h_coll_core (G : ℕ) (hG : 1 ≤ G) (Dsub Zs Ts : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ t ∈ Ts, 0 ≤ w t) (hwsum : ∑ t ∈ Ts, w t ≤ 1)
    (δ θ M : ℝ) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hT1 : ∀ t ∈ Ts, 1 ≤ t)
    (hN : ∀ d₁ ∈ Dsub, ∀ d₂ ∈ Dsub, ∀ Z₁ ∈ Zs, ∀ Z₂ ∈ Zs, ∀ t ∈ Ts,
      |(((d₁ * Z₁ : ℕ) : ℝ) - ((d₂ * Z₂ : ℕ) : ℝ)) * (t : ℝ)| ≤ M)
    (bad : ℝ → ℕ → Prop) {instB : ∀ r, DecidablePred (bad r)}
    (hbadT : ∀ r t, bad r t → ∃ d₁ ∈ Dsub, ∃ d₂ ∈ Dsub, ∃ Z₁ ∈ Zs, ∃ Z₂ ∈ Zs,
      d₁ * Z₁ ≠ d₂ * Z₂ ∧
      |((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (t : ℝ) * r) -
        (round ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (t : ℝ) * r) : ℝ)| < δ)
    (Bad : Finset ℕ)
    (hbad : ∀ i ∈ Bad, i < G ∧ ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧
      0 ≤ r ∧ r < 1 ∧ θ < ∑ t ∈ Ts.filter (bad r), w t) :
    θ * (Bad.card : ℝ) ≤
      (Dsub.card : ℝ) ^ 2 * (Zs.card : ℝ) ^ 2 * (10 * (G : ℝ) * δ + 6 * M + 9) := by
  set Qb : ℝ := 10 * (G : ℝ) * δ + 6 * M + 9 with hQb_def
  have hQb : 0 ≤ Qb := by positivity
  set Q4 := ((Dsub ×ˢ Dsub) ×ˢ (Zs ×ˢ Zs)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 * q.2.1 ≠ q.1.2 * q.2.2) with hQ4
  let Nq : (ℕ × ℕ) × (ℕ × ℕ) → ℕ → ℤ := fun q t =>
    (((q.1.1 * q.2.1 : ℕ) : ℤ) - ((q.1.2 * q.2.2 : ℕ) : ℤ)) * (t : ℤ)
  let Cells : ℤ → Finset ℕ := fun N => (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        |(N : ℝ) * r - (round ((N : ℝ) * r) : ℝ)| ≤ δ)
  let Cnt : ℕ → Finset ℕ := fun t => Q4.biUnion (fun q => Cells (Nq q t))
  have hmark : θ * (Bad.card : ℝ) ≤ ∑ t ∈ Ts, w t * ((Cnt t).card : ℝ) := by
    apply L5h_markov Bad Ts w hw Cnt θ
    intro i hi
    obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hlt⟩ := hbad i hi
    refine le_trans hlt.le ?_
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      obtain ⟨d₁, hd₁, d₂, hd₂, Z₁, hZ₁, Z₂, hZ₂, hne, hdist⟩ := hbadT r t ht.2
      refine Finset.mem_biUnion.2 ⟨((d₁, d₂), (Z₁, Z₂)), ?_, ?_⟩
      · rw [hQ4, Finset.mem_filter]
        exact ⟨Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hd₁, hd₂⟩,
          Finset.mem_product.2 ⟨hZ₁, hZ₂⟩⟩, hne⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hiG, r, hr1, hr2, hr0, hr1', ?_⟩
        have e : ((Nq ((d₁, d₂), (Z₁, Z₂)) t : ℤ) : ℝ) * r =
            ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (t : ℝ) * r) := by
          simp only [Nq]
          push_cast
          ring
        rw [e]
        exact hdist.le
    · intro t ht _
      exact hw t (Finset.mem_filter.1 ht).1
  have hcnt : ∀ t ∈ Ts, ((Cnt t).card : ℝ) ≤ (Q4.card : ℝ) * Qb := by
    intro t ht
    calc ((Cnt t).card : ℝ) ≤ ∑ q ∈ Q4, ((Cells (Nq q t)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q4, Qb := by
          apply Finset.sum_le_sum
          intro q hq
          rw [hQ4, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
            Finset.mem_product] at hq
          obtain ⟨⟨⟨hd₁, hd₂⟩, hZ₁, hZ₂⟩, hne⟩ := hq
          have ht1 := hT1 t ht
          have hN0 : Nq q t ≠ 0 := by
            simp only [Nq]
            apply mul_ne_zero
            · intro h
              apply hne
              have h' := sub_eq_zero.1 h
              exact_mod_cast h'
            · have : t ≠ 0 := by omega
              exact_mod_cast this
          have h5 : ((Cells (Nq q t)).card : ℝ) ≤
              10 * (G : ℝ) * δ + 6 * |((Nq q t : ℤ) : ℝ)| + 9 :=
            L5a_cells_near_int (Nq q t) hN0 δ hδ G hG
          have hNM : |((Nq q t : ℤ) : ℝ)| ≤ M := by
            have := hN q.1.1 hd₁ q.1.2 hd₂ q.2.1 hZ₁ q.2.2 hZ₂ t ht
            simp only [Nq]
            push_cast at this ⊢
            exact this
          linarith
      _ = (Q4.card : ℝ) * Qb := by rw [Finset.sum_const, nsmul_eq_mul]
  have hQ4card : (Q4.card : ℝ) ≤ (Dsub.card : ℝ) ^ 2 * (Zs.card : ℝ) ^ 2 := by
    have h1 : Q4.card ≤ ((Dsub ×ˢ Dsub) ×ˢ (Zs ×ˢ Zs)).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Finset.card_product, Finset.card_product] at h1
    have h2 : (Q4.card : ℝ) ≤ ((Dsub.card * Dsub.card * (Zs.card * Zs.card) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    nlinarith
  calc θ * (Bad.card : ℝ) ≤ ∑ t ∈ Ts, w t * ((Cnt t).card : ℝ) := hmark
    _ ≤ ∑ t ∈ Ts, w t * ((Q4.card : ℝ) * Qb) :=
        Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hcnt t ht) (hw t ht))
    _ = (∑ t ∈ Ts, w t) * ((Q4.card : ℝ) * Qb) := by rw [Finset.sum_mul]
    _ ≤ 1 * ((Q4.card : ℝ) * Qb) :=
        mul_le_mul_of_nonneg_right hwsum (mul_nonneg (Nat.cast_nonneg _) hQb)
    _ ≤ (Dsub.card : ℝ) ^ 2 * (Zs.card : ℝ) ^ 2 * Qb := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hQ4card hQb

open Classical in
theorem L5c_collision_cells {H k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := (Finset.Ioc N₁ N₂).filter
      (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
          (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MH H k Λ Jp T K →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    ∀ c ∈ C_set, ∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
      let i_star := I.max' hI
      let lam_star := Λ i_star
      let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
      let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
      let V_out := ∏ j ∈ Jp \ I, V_j j
      let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
        (fun b => c / b)
      let badT := fun (r : ℝ) (Tf : ℕ) =>
        ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
          d₁ * Z₁ ≠ d₂ * Z₂ ∧
          distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
            100 * Real.exp (-lam_star)
      (((Finset.range G).filter (fun i : ℕ =>
        ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
          Real.exp (-lam_star / 4) <
            ∑ Tf ∈ T_set.filter (badT r), (1 : ℝ) / ((Tf : ℝ) * V_out))).card : ℝ) ≤
        (G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
          21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K) := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
  intro hJp hVj c hc I hIJ hI i_star lam_star Z_set T_set V_out D_sub badT
  have hJcard : Jp.card = k := hJp.card
  have hIsub : I ⊆ Jp := Finset.mem_powerset.1 hIJ
  have hi_mem : i_star ∈ I := Finset.max'_mem I hI
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by linarith
  have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := by
    have := hJp.le_K (hIsub hi_mem); have := hJp.lo i_star; have := hJp.T40; linarith
  have hlam1 : T ≤ lam_star := hJp.lo i_star
  have hlamK : 2 * lam_star ≤ K := hJp.le_K (hIsub hi_mem)
  have hlam0 : 0 ≤ lam_star := by linarith [hJp.T40]
  set E1 : ℝ := ∑ j ∈ I.erase i_star, 2 * Λ j with hE1
  set E2 : ℝ := ∑ j ∈ Jp \ I, 2 * Λ j with hE2
  have hΛ0 : ∀ j, 0 ≤ Λ j := fun j => by linarith [hJp.lo j, hJp.T40]
  have hE1nn : 0 ≤ E1 := Finset.sum_nonneg (fun j _ => by linarith [hΛ0 j])
  have hE2nn : 0 ≤ E2 := Finset.sum_nonneg (fun j _ => by linarith [hΛ0 j])
  have hE1lam : 3 * E1 ≤ lam_star := by
    have h6 := L5h_spaced_sum hJp (I.erase i_star) i_star (fun a ha => by
      have haI := Finset.mem_of_mem_erase ha
      have hne := Finset.ne_of_mem_erase ha
      exact lt_of_le_of_ne (Finset.le_max' I a haI) hne)
    have e : E1 = 2 * ∑ j ∈ I.erase i_star, Λ j := by rw [hE1, Finset.mul_sum]
    rw [e]; linarith
  have hE2K : E2 ≤ K := by
    have hsub : Jp \ I ⊆ Jp := Finset.sdiff_subset
    have h1 : ∑ j ∈ Jp \ I, 2 * Λ j ≤ ∑ j ∈ Jp, 2 * Λ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by linarith [hΛ0 j])
    exact h1.trans hJp.sum
  have hZb : ∀ Z ∈ Z_set, 1 ≤ Z ∧ (Z : ℝ) ≤ Real.exp E1 := by
    intro Z hZ
    obtain ⟨hZI, f, hf, hZeq⟩ := Finset.mem_filter.1 hZ
    exact ⟨(Finset.mem_Icc.1 hZI).1,
      L5h_isProd_le (I.erase i_star) Z f (fun j hj => (hf j hj).2.2.2) hZeq⟩
  have hTb : ∀ T ∈ T_set, 1 ≤ T ∧ (T : ℝ) ≤ Real.exp E2 := by
    intro T hT
    obtain ⟨hTI, f, hf, hTeq⟩ := Finset.mem_filter.1 hT
    exact ⟨(Finset.mem_Icc.1 hTI).1,
      L5h_isProd_le (Jp \ I) T f (fun j hj => (hf j hj).2.2.2) hTeq⟩
  have hZcard : (Z_set.card : ℝ) ≤ Real.exp E1 := L5h_card_le_of_le (Real.exp_pos _).le hZb
  have hDsub : ∀ d ∈ D_sub, d < 2 * D := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_filter.1 hb).2.2.2
  have hDcard : (D_sub.card : ℝ) ≤ ((J : ℝ) + 1) ^ k := by
    have h1 : D_sub.card ≤
        (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card :=
      Finset.card_image_le
    have h2 : ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) ≤
        ((J : ℝ) + 1) ^ k :=
      L5h_Bset_card (J := J) (D := D) (Y := Y) hH hJp.sp2 hJcard c (Finset.mem_filter.1 hc).2
    calc (D_sub.card : ℝ) ≤
        ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := h2
  have hVout : 0 < V_out := by
    apply Finset.prod_pos
    intro j hj
    have := hVj j (Finset.mem_sdiff.1 hj).1
    linarith
  have hwsum : ∑ Tf ∈ T_set, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ 1 := by
    have h1 : ∑ Tf ∈ T_set, (1 : ℝ) / (Tf : ℝ) ≤ V_out :=
      L5h_sum_inv_prod_le H (Jp \ I) inInt (isProdOn (Jp \ I)) (fun n hn => hn)
    have e : ∑ Tf ∈ T_set, (1 : ℝ) / ((Tf : ℝ) * V_out) =
        (∑ Tf ∈ T_set, (1 : ℝ) / (Tf : ℝ)) / V_out := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro Tf _
      rw [div_div]
    rw [e, div_le_one hVout]
    exact h1
  have hNb : ∀ d₁ ∈ D_sub, ∀ d₂ ∈ D_sub, ∀ Z₁ ∈ Z_set, ∀ Z₂ ∈ Z_set, ∀ t ∈ T_set,
      |(((d₁ * Z₁ : ℕ) : ℝ) - ((d₂ * Z₂ : ℕ) : ℝ)) * (t : ℝ)| ≤
        2 * (D : ℝ) * Real.exp E1 * Real.exp E2 := by
    intro d₁ hd₁ d₂ hd₂ Z₁ hZ₁ Z₂ hZ₂ t ht
    have hd₁' : (d₁ : ℝ) ≤ 2 * (D : ℝ) := by
      have := (hDsub d₁ hd₁).le
      exact_mod_cast this
    have hd₂' : (d₂ : ℝ) ≤ 2 * (D : ℝ) := by
      have := (hDsub d₂ hd₂).le
      exact_mod_cast this
    have hZ₁' := (hZb Z₁ hZ₁).2
    have hZ₂' := (hZb Z₂ hZ₂).2
    have ht' := (hTb t ht).2
    have hx₁ : ((d₁ * Z₁ : ℕ) : ℝ) ≤ 2 * (D : ℝ) * Real.exp E1 := by
      push_cast
      exact mul_le_mul hd₁' hZ₁' (Nat.cast_nonneg _) (by positivity)
    have hx₂ : ((d₂ * Z₂ : ℕ) : ℝ) ≤ 2 * (D : ℝ) * Real.exp E1 := by
      push_cast
      exact mul_le_mul hd₂' hZ₂' (Nat.cast_nonneg _) (by positivity)
    have h0₁ : (0 : ℝ) ≤ ((d₁ * Z₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0₂ : (0 : ℝ) ≤ ((d₂ * Z₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    have habs : |((d₁ * Z₁ : ℕ) : ℝ) - ((d₂ * Z₂ : ℕ) : ℝ)| ≤ 2 * (D : ℝ) * Real.exp E1 :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul habs ht' (Nat.cast_nonneg _) (by positivity)
  have key : ∀ Bad : Finset ℕ, (∀ i ∈ Bad, i < G ∧ ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧
      r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        Real.exp (-lam_star / 4) <
          ∑ Tf ∈ T_set.filter (badT r), (1 : ℝ) / ((Tf : ℝ) * V_out)) →
      (Bad.card : ℝ) ≤
        (G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
          21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K) := by
    intro Bad hbad
    have hcore := L5h_coll_core G hG1 D_sub Z_set T_set
      (fun Tf => (1 : ℝ) / ((Tf : ℝ) * V_out)) (fun t _ => by positivity) hwsum
      (100 * Real.exp (-lam_star)) (Real.exp (-lam_star / 4))
      (2 * (D : ℝ) * Real.exp E1 * Real.exp E2) (by positivity) (by positivity)
      (fun t ht => (hTb t ht).1) hNb badT (fun r t h => h) Bad hbad
    set a : ℝ := ((J : ℝ) + 1) ^ k with ha
    have ha1 : 1 ≤ a := one_le_pow₀ (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
    have hDc0 : (0 : ℝ) ≤ D_sub.card := Nat.cast_nonneg _
    have hZc0 : (0 : ℝ) ≤ Z_set.card := Nat.cast_nonneg _
    have hDc2 : (D_sub.card : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hDc0 hDcard 2
    have hZc2 : (Z_set.card : ℝ) ^ 2 ≤ Real.exp E1 ^ 2 := pow_le_pow_left₀ hZc0 hZcard 2
    set Qb : ℝ := 10 * (G : ℝ) * (100 * Real.exp (-lam_star)) +
      6 * (2 * (D : ℝ) * Real.exp E1 * Real.exp E2) + 9 with hQb
    have hQb0 : 0 ≤ Qb := by positivity
    have h1 : Real.exp (-lam_star / 4) * (Bad.card : ℝ) ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb := by
      calc Real.exp (-lam_star / 4) * (Bad.card : ℝ)
          ≤ (D_sub.card : ℝ) ^ 2 * (Z_set.card : ℝ) ^ 2 * Qb := hcore
        _ ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb := by
          apply mul_le_mul_of_nonneg_right _ hQb0
          exact mul_le_mul hDc2 hZc2 (by positivity) (by positivity)
    have h2 : (Bad.card : ℝ) ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) := by
      have e : Real.exp (-lam_star / 4) * Real.exp (lam_star / 4) = 1 := by
        rw [← Real.exp_add]
        rw [show -lam_star / 4 + lam_star / 4 = 0 by ring, Real.exp_zero]
      calc (Bad.card : ℝ) = Real.exp (-lam_star / 4) * (Bad.card : ℝ) * Real.exp (lam_star / 4) := by
            rw [mul_comm (Real.exp (-lam_star / 4)), mul_assoc, e, mul_one]
        _ ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hx1 : Real.exp E1 ^ 2 * Real.exp (-lam_star) * Real.exp (lam_star / 4) ≤
        Real.exp (-(1 / 12) * T) := by
      have e : Real.exp E1 ^ 2 * Real.exp (-lam_star) * Real.exp (lam_star / 4) =
          Real.exp (E1 + E1 + -lam_star + lam_star / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [e]
      apply Real.exp_le_exp.2
      linarith
    have hx2 : Real.exp E1 ^ 2 * (Real.exp E1 * Real.exp E2) * Real.exp (lam_star / 4) ≤
        Real.exp (3 * K) := by
      have e : Real.exp E1 ^ 2 * (Real.exp E1 * Real.exp E2) * Real.exp (lam_star / 4) =
          Real.exp (E1 + E1 + (E1 + E2) + lam_star / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [e]
      apply Real.exp_le_exp.2
      linarith
    have hx3 : Real.exp E1 ^ 2 * Real.exp (lam_star / 4) ≤ Real.exp (3 * K) := by
      have e : Real.exp E1 ^ 2 * Real.exp (lam_star / 4) =
          Real.exp (E1 + E1 + lam_star / 4) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      rw [e]
      apply Real.exp_le_exp.2
      linarith
    have hfin : Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) ≤
        1000 * (G : ℝ) * Real.exp (-(1 / 12) * T) +
          21 * (D : ℝ) * Real.exp (3 * K) := by
      have e : Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) =
          1000 * (G : ℝ) * (Real.exp E1 ^ 2 * Real.exp (-lam_star) * Real.exp (lam_star / 4)) +
          12 * (D : ℝ) * (Real.exp E1 ^ 2 * (Real.exp E1 * Real.exp E2) *
            Real.exp (lam_star / 4)) +
          9 * (Real.exp E1 ^ 2 * Real.exp (lam_star / 4)) := by
        rw [hQb]
        ring
      rw [e]
      have e3 : 0 ≤ Real.exp (3 * K) := (Real.exp_pos _).le
      have f1 := mul_le_mul_of_nonneg_left hx1 hG0
      have f2 := mul_le_mul_of_nonneg_left hx2 hD0
      have f3 : Real.exp (3 * K) ≤ (D : ℝ) * Real.exp (3 * K) :=
        le_mul_of_one_le_left e3 hD1r
      linarith
    have ha2 : (0 : ℝ) ≤ a ^ 2 := by positivity
    calc (Bad.card : ℝ) ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) := h2
      _ = a ^ 2 * (Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4)) := by ring
      _ ≤ a ^ 2 * (1000 * (G : ℝ) * Real.exp (-(1 / 12) * T) +
          21 * (D : ℝ) * Real.exp (3 * K)) :=
          mul_le_mul_of_nonneg_left hfin ha2
      _ = _ := by
          rw [ha, ← pow_mul, mul_comm k 2]
          ring
  apply key
  intro i hi
  obtain ⟨hiG, hrest⟩ := Finset.mem_filter.1 hi
  exact ⟨Finset.mem_range.1 hiG, hrest⟩

open Classical in
theorem L5_bad_cells {H k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := (Finset.Ioc N₁ N₂).filter
      (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
          (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MH H k Λ Jp T K →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    K ≤ L →
    (Y : ℝ) ≤ Real.exp K →
    ∀ c ∈ C_set, (NBc c : ℝ) ≤ NBmaxB k J Y D G T K := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
  intro hJp hVj hLL hY c hc
  have hJcard : Jp.card = k := hJp.card
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hL12 : (0 : ℝ) ≤ K :=
    le_trans (Finset.sum_nonneg (fun j _ => by linarith [hJp.lo j, hJp.T40])) hJp.sum
  set DS := (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
            (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r))) with hDS
  have hb : (DS.card : ℝ) ≤ (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 50)) +
      21 * ((J : ℝ) + 1) ^ k * (D : ℝ) * Real.exp (2 * K) :=
    L5b_dioph_cells (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂)
      (N₁ := N₁) (N₂ := N₂) (Jp := Jp) hH hk hY1 hD1 hG1 hJp hY c hc
  set CS : Finset ℕ → Finset ℕ := fun I => (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ (∀ hI : I.Nonempty,
          let i_star := I.max' hI
          let lam_star := Λ i_star
          let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
          let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
          let V_out := ∏ j ∈ Jp \ I, V_j j
          let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
            (fun b => c / b)
          let badT := fun (Tf : ℕ) =>
            ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
              d₁ * Z₁ ≠ d₂ * Z₂ ∧
              distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                100 * Real.exp (-lam_star)
          ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤
            Real.exp (-lam_star / 4))) with hCS
  have hcI : ∀ I ∈ Jp.powerset, ((CS I).card : ℝ) ≤
      (G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
        21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K) := by
    intro I hIJ
    by_cases hI : I.Nonempty
    · have h5 := L5c_collision_cells (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ) (M := M) (N₀ := N₀)
        (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y) (Jp := Jp)
        hH hk hY1 hD1 hG1 hJp hVj c hc I hIJ hI
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) h5
      intro i hi
      obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hnot⟩ := Finset.mem_filter.1 hi
      obtain ⟨hI', hlt⟩ := not_forall.1 hnot
      exact Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', not_le.1 hlt⟩
    · have hempty : CS I = ∅ := by
        apply Finset.filter_false_of_mem
        intro i _ hex
        obtain ⟨r, _, _, _, _, hnot⟩ := hex
        exact hnot (fun hI' => absurd hI' hI)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsub : (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r) ⊆ DS ∪ Jp.powerset.biUnion CS := by
    intro i hi
    obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hng⟩ := Finset.mem_filter.1 hi
    rcases not_and_or.1 hng with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', h1⟩)
    · obtain ⟨I, hI2⟩ := not_forall.1 h2
      obtain ⟨hIJ, hI3⟩ := not_imp.1 hI2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨I, hIJ, Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', hI3⟩⟩)
  have hNB : (NBc c : ℝ) ≤ (DS.card : ℝ) + ∑ I ∈ Jp.powerset, ((CS I).card : ℝ) := by
    have h1 : NBc c ≤ (DS ∪ Jp.powerset.biUnion CS).card := Finset.card_le_card hsub
    have h2 := Finset.card_union_le DS (Jp.powerset.biUnion CS)
    have h3 : (Jp.powerset.biUnion CS).card ≤ ∑ I ∈ Jp.powerset, (CS I).card :=
      Finset.card_biUnion_le
    have h4 : NBc c ≤ DS.card + ∑ I ∈ Jp.powerset, (CS I).card := by omega
    exact_mod_cast h4
  have hsumC : ∑ I ∈ Jp.powerset, ((CS I).card : ℝ) ≤ (2 : ℝ) ^ k *
      ((G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
        21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K)) := by
    calc ∑ I ∈ Jp.powerset, ((CS I).card : ℝ) ≤ ∑ _I ∈ Jp.powerset,
          ((G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
            21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K)) :=
          Finset.sum_le_sum hcI
      _ = _ := by
          rw [Finset.sum_const, Finset.card_powerset, hJcard, nsmul_eq_mul]
          push_cast
          ring
  show (NBc c : ℝ) ≤ (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) *
        Real.exp (-(1 / 12) * T)) +
    100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) *
      Real.exp (10 * K)
  have ha1 : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ k :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpow : ((J : ℝ) + 1) ^ (2 * k) = ((J : ℝ) + 1) ^ k * ((J : ℝ) + 1) ^ k := by
    rw [← pow_add, two_mul]
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have he2 : Real.exp (2 * K) ≤ Real.exp (10 * K) :=
    Real.exp_le_exp.2 (by linarith)
  have he3 : Real.exp (3 * K) ≤ Real.exp (10 * K) :=
    Real.exp_le_exp.2 (by linarith)
  have he10 : 0 ≤ Real.exp (10 * K) := (Real.exp_pos _).le
  set a : ℝ := ((J : ℝ) + 1) ^ k with ha
  set e10 : ℝ := Real.exp (10 * K) with he10d
  have f1 : a * (D : ℝ) * Real.exp (2 * K) ≤ (2 : ℝ) ^ k * (a * a) * (D : ℝ) * e10 := by
    have g1 : a ≤ (2 : ℝ) ^ k * (a * a) := by
      have : a ≤ a * a := le_mul_of_one_le_left (by linarith) ha1
      have : a * a ≤ (2 : ℝ) ^ k * (a * a) := le_mul_of_one_le_left (by positivity) h2k
      linarith
    have g2 : a * (D : ℝ) ≤ (2 : ℝ) ^ k * (a * a) * (D : ℝ) := mul_le_mul_of_nonneg_right g1 hD0
    exact mul_le_mul g2 he2 (Real.exp_pos _).le (by positivity)
  have f2 : (2 : ℝ) ^ k * (a * a) * (D : ℝ) * Real.exp (3 * K) ≤
      (2 : ℝ) ^ k * (a * a) * (D : ℝ) * e10 :=
    mul_le_mul_of_nonneg_left he3 (by positivity)
  have f3 : 0 ≤ (2 : ℝ) ^ k * (a * a) * (D : ℝ) * e10 := by positivity
  rw [hpow] at hsumC ⊢
  linarith

end KcThm16.BadB
