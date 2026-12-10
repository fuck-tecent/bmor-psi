import Mathlib
import Conjectures.Goldbach.Solymosi2009SumProductFourThirds

theorem Conjectures.Goldbach.Elekes1997SumProductFiveFourths : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ A : Finset ℝ, 1 ≤ A.card →
    c * ((A.card : ℝ) ^ ((5 : ℝ) / 4)) ≤
      max
        (((A.product A).image (fun x : ℝ × ℝ => x.1 + x.2)).card : ℝ)
        (((A.product A).image (fun x : ℝ × ℝ => x.1 * x.2)).card : ℝ)) := by
  classical
  -- Solymosi's 4/3 bound for positive sets is already verified; 5/4 follows from it.
  obtain ⟨c₀, hc₀, hS⟩ := Conjectures.Goldbach.Solymosi2009SumProductFourThirds
  refine ⟨min (1 / 8) (c₀ / 16), lt_min (by norm_num) (by positivity), ?_⟩
  intro A hA
  have h4 : (4 : ℝ) ^ ((5 : ℝ) / 4) ≤ 8 := by
    calc (4 : ℝ) ^ ((5 : ℝ) / 4) ≤ (4 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 8 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  -- the logarithm is absorbed by the spare power 1/12
  have key : ∀ m : ℝ, 2 ≤ m → ∀ M : ℝ,
      c₀ * m ^ ((4 : ℝ) / 3) / (Real.log m) ^ ((1 : ℝ) / 3) ≤ M →
      c₀ / 2 * m ^ ((5 : ℝ) / 4) ≤ M := by
    intro m hm2 M hM
    refine le_trans ?_ hM
    have hmpos : 0 < m := by linarith
    have hlogpos : 0 < Real.log m := Real.log_pos (by linarith)
    have hlog : Real.log m ≤ m ^ ((1 : ℝ) / 4) / (1 / 4) :=
      Real.log_le_rpow_div hmpos.le (by norm_num)
    have hlog' : Real.log m ≤ 4 * m ^ ((1 : ℝ) / 4) := by
      have h : m ^ ((1 : ℝ) / 4) / (1 / 4) = 4 * m ^ ((1 : ℝ) / 4) := by ring
      linarith
    have h43 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h48 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (8 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hpos12 : 0 < m ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hmpos _
    have h3 : (Real.log m) ^ ((1 : ℝ) / 3) ≤ 2 * m ^ ((1 : ℝ) / 12) := by
      calc (Real.log m) ^ ((1 : ℝ) / 3) ≤ (4 * m ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow hlogpos.le hlog' (by norm_num)
        _ = 4 ^ ((1 : ℝ) / 3) * (m ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 3) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hmpos.le _)
        _ = 4 ^ ((1 : ℝ) / 3) * m ^ ((1 : ℝ) / 12) := by
            rw [← Real.rpow_mul hmpos.le]
            norm_num
        _ ≤ 2 * m ^ ((1 : ℝ) / 12) := mul_le_mul_of_nonneg_right h43 hpos12.le
    have hsplit : m ^ ((4 : ℝ) / 3) = m ^ ((5 : ℝ) / 4) * m ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_add hmpos]
      norm_num
    have hpos3 : 0 < (Real.log m) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlogpos _
    have h54 : 0 < m ^ ((5 : ℝ) / 4) := Real.rpow_pos_of_pos hmpos _
    rw [le_div_iff₀ hpos3, hsplit]
    have hmul := mul_le_mul_of_nonneg_left h3 (mul_pos hc₀ h54).le
    nlinarith [hmul]
  have harith : ∀ n p : ℝ, 0 ≤ n → 0 ≤ p → n ≤ 4 * p →
      min (1 / 8) (c₀ / 16) * n ^ ((5 : ℝ) / 4) ≤ c₀ / 2 * p ^ ((5 : ℝ) / 4) := by
    intro n p hn hp hnp
    have h1 : n ^ ((5 : ℝ) / 4) ≤ (4 * p) ^ ((5 : ℝ) / 4) :=
      Real.rpow_le_rpow hn hnp (by norm_num)
    have h2 : (4 * p) ^ ((5 : ℝ) / 4) = 4 ^ ((5 : ℝ) / 4) * p ^ ((5 : ℝ) / 4) :=
      Real.mul_rpow (by norm_num) hp
    have hp54 : 0 ≤ p ^ ((5 : ℝ) / 4) := Real.rpow_nonneg hp _
    have hn54 : 0 ≤ n ^ ((5 : ℝ) / 4) := Real.rpow_nonneg hn _
    have hc : min (1 / 8) (c₀ / 16) ≤ c₀ / 16 := min_le_right _ _
    have h3 : n ^ ((5 : ℝ) / 4) ≤ 8 * p ^ ((5 : ℝ) / 4) := by
      rw [h2] at h1
      have := mul_le_mul_of_nonneg_right h4 hp54
      linarith
    calc min (1 / 8) (c₀ / 16) * n ^ ((5 : ℝ) / 4)
        ≤ c₀ / 16 * n ^ ((5 : ℝ) / 4) := mul_le_mul_of_nonneg_right hc hn54
      _ ≤ c₀ / 16 * (8 * p ^ ((5 : ℝ) / 4)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = c₀ / 2 * p ^ ((5 : ℝ) / 4) := by ring
  have hsmall : ∀ n : ℝ, 0 ≤ n → n ≤ 4 →
      min (1 / 8) (c₀ / 16) * n ^ ((5 : ℝ) / 4) ≤ 1 := by
    intro n hn hn4
    have h1 : n ^ ((5 : ℝ) / 4) ≤ (4 : ℝ) ^ ((5 : ℝ) / 4) :=
      Real.rpow_le_rpow hn hn4 (by norm_num)
    have hn54 : 0 ≤ n ^ ((5 : ℝ) / 4) := Real.rpow_nonneg hn _
    have hc : min (1 / 8) (c₀ / 16) ≤ 1 / 8 := min_le_left _ _
    have := mul_le_mul_of_nonneg_right hc hn54
    linarith
  -- monotonicity of the two image cardinalities
  have hmono : ∀ B : Finset ℝ, B ⊆ A →
      max (((B.product B).image (fun x : ℝ × ℝ => x.1 + x.2)).card : ℝ)
          (((B.product B).image (fun x : ℝ × ℝ => x.1 * x.2)).card : ℝ) ≤
      max (((A.product A).image (fun x : ℝ × ℝ => x.1 + x.2)).card : ℝ)
          (((A.product A).image (fun x : ℝ × ℝ => x.1 * x.2)).card : ℝ) := by
    intro B hB
    have hprod : B.product B ⊆ A.product A := Finset.product_subset_product hB hB
    refine max_le_max ?_ ?_
    · exact_mod_cast Finset.card_le_card (Finset.image_subset_image hprod)
    · exact_mod_cast Finset.card_le_card (Finset.image_subset_image hprod)
  -- reflecting a set of negative numbers
  have hneg : ∀ B : Finset ℝ, B ⊆ A →
      max ((((B.image (fun x => -x)).product (B.image (fun x => -x))).image
              (fun x : ℝ × ℝ => x.1 + x.2)).card : ℝ)
          ((((B.image (fun x => -x)).product (B.image (fun x => -x))).image
              (fun x : ℝ × ℝ => x.1 * x.2)).card : ℝ) ≤
      max (((A.product A).image (fun x : ℝ × ℝ => x.1 + x.2)).card : ℝ)
          (((A.product A).image (fun x : ℝ × ℝ => x.1 * x.2)).card : ℝ) := by
    intro B hB
    refine max_le_max ?_ ?_
    · have hsub : ((B.image (fun x => -x)).product (B.image (fun x => -x))).image
            (fun x : ℝ × ℝ => x.1 + x.2) ⊆
          ((A.product A).image (fun x : ℝ × ℝ => x.1 + x.2)).image (fun x => -x) := by
        intro z hz
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_image.mpr ⟨a + b, ?_, by ring⟩
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨hB ha, hB hb⟩, rfl⟩
      have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      exact_mod_cast hle
    · have hsub : ((B.image (fun x => -x)).product (B.image (fun x => -x))).image
            (fun x : ℝ × ℝ => x.1 * x.2) ⊆
          (A.product A).image (fun x : ℝ × ℝ => x.1 * x.2) := by
        intro z hz
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨hB ha, hB hb⟩, by ring⟩
      exact_mod_cast Finset.card_le_card hsub
  -- every set has a nonempty sum set
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hone : (1 : ℝ) ≤
      max (((A.product A).image (fun x : ℝ × ℝ => x.1 + x.2)).card : ℝ)
          (((A.product A).image (fun x : ℝ × ℝ => x.1 * x.2)).card : ℝ) := by
    refine le_max_of_le_left ?_
    have hpos : 0 < ((A.product A).image (fun x : ℝ × ℝ => x.1 + x.2)).card :=
      Finset.card_pos.mpr ((hne.product hne).image _)
    exact_mod_cast hpos
  -- split by sign
  have hPsub : A.filter (fun x => 0 < x) ⊆ A := Finset.filter_subset _ _
  have hNsub : A.filter (fun x => x < 0) ⊆ A := Finset.filter_subset _ _
  have hsplit : A.card ≤
      (A.filter (fun x => 0 < x)).card + (A.filter (fun x => x < 0)).card + 1 := by
    have hsub : A ⊆ (A.filter (fun x => 0 < x)) ∪ (A.filter (fun x => x < 0)) ∪ {0} := by
      intro x hx
      rcases lt_trichotomy x 0 with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((A.filter (fun x => 0 < x)) ∪ (A.filter (fun x => x < 0))) ({0} : Finset ℝ)
    have h3 := Finset.card_union_le (A.filter (fun x => 0 < x)) (A.filter (fun x => x < 0))
    have h4' : ({0} : Finset ℝ).card = 1 := Finset.card_singleton 0
    omega
  have hcn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  rcases le_total (A.filter (fun x => x < 0)).card (A.filter (fun x => 0 < x)).card with hqp | hpq
  · by_cases h2 : 2 ≤ (A.filter (fun x => 0 < x)).card
    · have hpos : ∀ x ∈ A.filter (fun x => 0 < x), (0 : ℝ) < x :=
        fun x hx => (Finset.mem_filter.mp hx).2
      have h2' : (2 : ℝ) ≤ ((A.filter (fun x => 0 < x)).card : ℝ) := by exact_mod_cast h2
      have hB := key _ h2' _ (hS _ h2 hpos)
      have hnp : (A.card : ℝ) ≤ 4 * ((A.filter (fun x => 0 < x)).card : ℝ) := by
        have h : A.card ≤ 4 * (A.filter (fun x => 0 < x)).card := by omega
        exact_mod_cast h
      exact le_trans (harith _ _ hcn (by positivity) hnp) (le_trans hB (hmono _ hPsub))
    · have hn4 : (A.card : ℝ) ≤ 4 := by
        have h : A.card ≤ 4 := by omega
        exact_mod_cast h
      exact le_trans (hsmall _ hcn hn4) hone
  · by_cases h2 : 2 ≤ (A.filter (fun x => x < 0)).card
    · have hcard : ((A.filter (fun x => x < 0)).image (fun x => -x)).card =
          (A.filter (fun x => x < 0)).card :=
        Finset.card_image_of_injective _ neg_injective
      have hpos : ∀ x ∈ (A.filter (fun x => x < 0)).image (fun x => -x), (0 : ℝ) < x := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have := (Finset.mem_filter.mp ha).2
        linarith
      have h2c : 2 ≤ ((A.filter (fun x => x < 0)).image (fun x => -x)).card := by omega
      have h2' : (2 : ℝ) ≤ (((A.filter (fun x => x < 0)).image (fun x => -x)).card : ℝ) := by
        exact_mod_cast h2c
      have hB := key _ h2' _ (hS _ h2c hpos)
      have hnp : (A.card : ℝ) ≤
          4 * (((A.filter (fun x => x < 0)).image (fun x => -x)).card : ℝ) := by
        have h : A.card ≤ 4 * ((A.filter (fun x => x < 0)).image (fun x => -x)).card := by omega
        exact_mod_cast h
      exact le_trans (harith _ _ hcn (by positivity) hnp) (le_trans hB (hneg _ hNsub))
    · have hn4 : (A.card : ℝ) ≤ 4 := by
        have h : A.card ≤ 4 := by omega
        exact_mod_cast h
      exact le_trans (hsmall _ hcn hn4) hone
