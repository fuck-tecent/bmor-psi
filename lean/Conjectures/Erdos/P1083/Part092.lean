import Mathlib
import Conjectures.Erdos.P1083.Part091

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackD.Profiles.RankCore
noncomputable section
namespace DistinctDistances.TrackD.RankCore
open scoped BigOperators
variable {d : ℕ}
theorem testDeg_pos {B : ℝ} (hB : 0 < B) (s b : ℝ) : 0 < testDeg B s b :=
  mul_pos hB (Real.exp_pos _)
theorem testDeg_mono {B s a b : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (hab : a ≤ b) :
    testDeg B s a ≤ testDeg B s b := by
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hs)) hB
theorem testDeg_shift (B s a b : ℝ) :
    testDeg B s b = testDeg B s a * Real.exp ((b - a) * s) := by
  unfold testDeg
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring
theorem sigma_nonneg {B : ℝ} (hB : 0 ≤ B) (s : ℝ) (t : Fin d → ℝ) (b : ℝ) :
    0 ≤ sigma B s t b := by
  apply Finset.prod_nonneg
  intro i hi
  exact le_min (mul_nonneg hB (Real.exp_nonneg _)) (mul_nonneg hB (Real.exp_nonneg _))
theorem sigma_lipschitz {B s a b : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (hab : a ≤ b)
    (t : Fin d → ℝ) :
    sigma B s t b ≤ sigma B s t a * Real.exp ((d : ℝ) * (b - a) * s) := by
  have hr : 1 ≤ Real.exp ((b - a) * s) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hab) hs)
  have hprod : sigma B s t b ≤
      ∏ i : Fin d, min (testDeg B s a) (cutScale B s t i) * Real.exp ((b - a) * s) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact le_min (mul_nonneg hB (Real.exp_nonneg _)) (mul_nonneg hB (Real.exp_nonneg _))
    · intro i hi
      rw [min_mul_of_nonneg _ _ (Real.exp_nonneg _), testDeg_shift B s a b]
      exact min_le_min le_rfl (le_mul_of_one_le_right (mul_nonneg hB (Real.exp_nonneg _)) hr)
  simpa only [Finset.prod_mul_distrib, sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul, mul_assoc] using hprod
theorem card_after (j : ℕ) (hj : j ≤ d) :
    (Finset.univ.filter (fun i : Fin d => j ≤ i.val)).card = d - j := by
  by_cases hlt : j < d
  · have heq : Finset.univ.filter (fun i : Fin d => j ≤ i.val) =
        Finset.Ici (⟨j, hlt⟩ : Fin d) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
    rw [heq, Fin.card_Ici]
  · have hzero : Finset.univ.filter (fun i : Fin d => j ≤ i.val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp
      omega
    rw [hzero, Finset.card_empty]
    omega
theorem sigma_growth_on_plateau {B s a b : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s)
    (t : Fin d → ℝ) (j : ℕ) (hj : j ≤ d)
    (ha : OnPlateau t j 0 a) (hb : OnPlateau t j 0 b) :
    sigma B s t b = sigma B s t a * Real.exp (((d - j : ℕ) : ℝ) * (b - a) * s) := by
  have hfactor : ∀ i : Fin d,
      min (testDeg B s b) (cutScale B s t i) =
        min (testDeg B s a) (cutScale B s t i) *
          (if j ≤ i.val then Real.exp ((b - a) * s) else 1) := by
    intro i
    unfold cutScale
    by_cases hi : j ≤ i.val
    · have hait : a ≤ t i := by simpa using (ha i).2 hi
      have hbit : b ≤ t i := by simpa using (hb i).2 hi
      rw [ite_eq_left hi, min_eq_left (testDeg_mono hB hs hbit),
        min_eq_left (testDeg_mono hB hs hait)]
      exact testDeg_shift B s a b
    · have hita : t i ≤ a := by simpa using (ha i).1 (by omega)
      have hitb : t i ≤ b := by simpa using (hb i).1 (by omega)
      rw [ite_eq_right hi, min_eq_right (testDeg_mono hB hs hitb),
        min_eq_right (testDeg_mono hB hs hita), mul_one]
  unfold sigma
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one, card_after j hj,
    ← Real.exp_nat_mul, mul_assoc]
theorem eliminate_degree {R R' a T U c C : ℝ} (h : ℕ)
    (hc : 0 < c) (hC : 0 < C) (hT : 0 < T) (hU : 0 < U)
    (hlower : c * a * T ^ h ≤ R) (hupper : R' ≤ C * a * U ^ h) :
    R' * ((c / C) * (T / U) ^ h) ≤ R := by
  calc
    R' * ((c / C) * (T / U) ^ h) ≤
        (C * a * U ^ h) * ((c / C) * (T / U) ^ h) :=
      mul_le_mul_of_nonneg_right hupper (by positivity)
    _ = c * a * T ^ h := by
      rw [div_pow]
      field_simp
    _ ≤ R := hlower
theorem sigma_cluster_growth {B s a c b κ : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hac : a ≤ c) (_hcb : c ≤ b) (hgap : c - a ≤ κ)
    (t : Fin d → ℝ) (j : ℕ) (hj : j ≤ d)
    (hc : OnPlateau t j 0 c) (hb : OnPlateau t j 0 b) :
    sigma B s t b ≤ sigma B s t a *
      Real.exp ((((d - j : ℕ) : ℝ) * (b - a) + (d : ℝ) * κ) * s) := by
  have hl : 0 ≤ ((d - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hexp : (d : ℝ) * (c - a) * s + ((d - j : ℕ) : ℝ) * (b - c) * s ≤
      (((d - j : ℕ) : ℝ) * (b - a) + (d : ℝ) * κ) * s := by
    have hdc : (d : ℝ) * (c - a) ≤ (d : ℝ) * κ :=
      mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)
    have hlc : 0 ≤ ((d - j : ℕ) : ℝ) * (c - a) := mul_nonneg hl (sub_nonneg.mpr hac)
    have : (d : ℝ) * (c - a) + ((d - j : ℕ) : ℝ) * (b - c) ≤
        ((d - j : ℕ) : ℝ) * (b - a) + (d : ℝ) * κ := by nlinarith
    nlinarith
  rw [sigma_growth_on_plateau hB hs t j hj hc hb]
  calc
    sigma B s t c * Real.exp (((d - j : ℕ) : ℝ) * (b - c) * s) ≤
        (sigma B s t a * Real.exp ((d : ℝ) * (c - a) * s)) *
          Real.exp (((d - j : ℕ) : ℝ) * (b - c) * s) :=
      mul_le_mul_of_nonneg_right (sigma_lipschitz hB hs hac t) (Real.exp_nonneg _)
    _ = sigma B s t a * Real.exp ((d : ℝ) * (c - a) * s +
        ((d - j : ℕ) : ℝ) * (b - c) * s) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (sigma_nonneg hB _ _ _)
theorem propagate_step {B s a c b κ L μ R R' : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hac : a ≤ c) (hcb : c ≤ b) (hgap : c - a ≤ κ)
    (t : Fin d → ℝ) (j h : ℕ) (hj : j ≤ d) (hdim : d - j ≤ h)
    (hc : OnPlateau t j 0 c) (hb : OnPlateau t j 0 b)
    (hstart : sigma B s t a * Real.exp (-L * s) ≤ R')
    (hcompare : R' * Real.exp (((h : ℝ) * (b - a) - μ) * s) ≤ R) :
    sigma B s t b * Real.exp (-(L + μ + (d : ℝ) * κ) * s) ≤ R := by
  have hR' : 0 ≤ R' := (mul_nonneg (sigma_nonneg hB _ _ _) (Real.exp_nonneg _)).trans hstart
  have hab : a ≤ b := hac.trans hcb
  have hdim' : ((d - j : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hdim
  calc
    sigma B s t b * Real.exp (-(L + μ + (d : ℝ) * κ) * s) ≤
        (sigma B s t a * Real.exp ((((d - j : ℕ) : ℝ) * (b - a) + (d : ℝ) * κ) * s)) *
          Real.exp (-(L + μ + (d : ℝ) * κ) * s) :=
      mul_le_mul_of_nonneg_right
        (sigma_cluster_growth hB hs hac hcb hgap t j hj hc hb) (Real.exp_nonneg _)
    _ = (sigma B s t a * Real.exp (-L * s)) *
        Real.exp ((((d - j : ℕ) : ℝ) * (b - a) - μ) * s) := by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ R' * Real.exp ((((d - j : ℕ) : ℝ) * (b - a) - μ) * s) :=
      mul_le_mul_of_nonneg_right hstart (Real.exp_nonneg _)
    _ ≤ R' * Real.exp (((h : ℝ) * (b - a) - μ) * s) := by
      apply mul_le_mul_of_nonneg_left _ hR'
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hdim' (sub_nonneg.mpr hab)) μ) hs
    _ ≤ R := hcompare
theorem absorb_constant {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, C ≤ Real.exp (ε * s) := by
  refine ⟨Real.log C / ε, ?_⟩
  intro s hs
  rw [← Real.exp_log hC]
  apply Real.exp_le_exp.mpr
  have := (div_le_iff₀ hε).mp hs
  linarith
end DistinctDistances.TrackD.RankCore
end

-- DistinctDistances.TrackD.Profiles.PartitionGrid
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
theorem partition_degree_absorption (B s a b ξ K : ℝ)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (hgap : a + ξ / 4 ≤ b) (hlarge : Real.log K ≤ ξ / 4 * s) :
    K * testDeg B s a ≤ testDeg B s b := by
  rw [RankCore.testDeg_shift B s a b]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hfactor : K ≤ Real.exp ((b - a) * s) := by
    rw [← Real.exp_log hKpos]
    apply Real.exp_le_exp.mpr
    exact hlarge.trans (mul_le_mul_of_nonneg_right (by linarith) hs)
  have hT : 0 ≤ testDeg B s a := mul_nonneg hB (Real.exp_nonneg _)
  simpa only [mul_comm K] using mul_le_mul_of_nonneg_left hfactor hT
theorem partition_grid_interior (hG : 0 < G) (grid : Fin G → ℝ)
    (ξ : ℝ) (hξ : 0 < ξ)
    (hmesh : ∀ k : Fin G, ∀ hk : k.val + 1 < G,
      grid ⟨k.val + 1, hk⟩ - grid k ≤ ξ / 4)
    (t : Fin d → ℝ) (htimes : ∀ i, ∃ k, t i = grid k)
    (j : ℕ) (hj : j < d) (b : ℝ) (hb : OnPlateau t j ξ b) :
    b + ξ / 4 ≤ grid ⟨0, hG⟩ ∨
      ∃ k : Fin G, b + ξ / 4 ≤ grid k ∧ grid k < b + ξ / 2 ∧
        ∀ i : Fin d, (i.val < j → t i ≤ grid k) ∧
          (j ≤ i.val → grid k < t i) := by
  classical
  by_cases hfirst : b + ξ / 4 ≤ grid ⟨0, hG⟩
  · exact Or.inl hfirst
  right
  let eligible := Finset.univ.filter (fun k : Fin G => b + ξ / 4 ≤ grid k)
  have hne : eligible.Nonempty := by
    obtain ⟨k, hk⟩ := htimes ⟨j, hj⟩
    have hnext := (hb ⟨j, hj⟩).2 le_rfl
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hk] at hnext
    linarith
  let k := eligible.min' hne
  have hk : k ∈ eligible := Finset.min'_mem eligible hne
  have hlower : b + ξ / 4 ≤ grid k := (Finset.mem_filter.mp hk).2
  have hkpos : 0 < k.val := by
    by_contra hn
    have hkzero : k = ⟨0, hG⟩ := Fin.ext (by change k.val = 0; omega)
    exact hfirst (by simpa only [hkzero] using hlower)
  let prev : Fin G := ⟨k.val - 1, by omega⟩
  have hprev : prev ∉ eligible := by
    intro hp
    have hle : k ≤ prev := Finset.min'_le eligible prev hp
    change k.val ≤ k.val - 1 at hle
    omega
  have hprevlt : grid prev < b + ξ / 4 := by
    apply lt_of_not_ge
    intro h
    exact hprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hpnext : prev.val + 1 < G := by dsimp [prev]; omega
  have hpkeq : (⟨prev.val + 1, hpnext⟩ : Fin G) = k := by
    apply Fin.ext
    dsimp [prev]
    omega
  have hgap := hmesh prev hpnext
  rw [hpkeq] at hgap
  have hupper : grid k < b + ξ / 2 := by linarith
  refine ⟨k, hlower, hupper, ?_⟩
  intro i
  constructor
  · intro hi
    have h := (hb i).1 hi
    linarith
  · intro hi
    have h := (hb i).2 hi
    linarith
theorem partition_no_capture_of_grid (π : CutPath d) (S : Finset (Pt d))
    (hG : 0 < G) (grid : Fin G → ℝ) (hgrid : Monotone grid)
    (ξ K B s ε : ℝ) (hξ : 0 < ξ) (hK : 1 ≤ K) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hlarge : Real.log K ≤ ξ / 4 * s)
    (hmesh : ∀ k : Fin G, ∀ hk : k.val + 1 < G,
      grid ⟨k.val + 1, hk⟩ - grid k ≤ ξ / 4)
    (htimes : ∀ i, ∃ k, π.time i = grid k)
    (hboundary : ∀ b : ℝ, b + ξ / 4 ≤ grid ⟨0, hG⟩ →
      ∀ g : Poly d, (g.totalDegree : ℝ) ≤ K * testDeg B s b →
        ((π.captured 0 S g).card : ℝ) ≤ ε * S.card)
    (hregular : ∀ k : Fin G, ∀ j < d,
      (∀ i : Fin d, (i.val < j → π.time i ≤ grid k) ∧
        (j ≤ i.val → grid k < π.time i)) →
      ∀ g : Poly d, (g.totalDegree : ℝ) ≤ testDeg B s (grid k) →
        ((π.captured j S g).card : ℝ) ≤ ε * S.card) :
    ∀ j < d, ∀ b : ℝ, OnPlateau π.time j ξ b →
      ∀ g : Poly d, (g.totalDegree : ℝ) ≤ K * testDeg B s b →
        ((π.captured j S g).card : ℝ) ≤ ε * S.card := by
  intro j hj b hb g hg
  rcases partition_grid_interior hG grid ξ hξ hmesh π.time htimes j hj b hb with
    hfirst | ⟨k, hlower, hupper, hplateau⟩
  · have hjzero : j = 0 := by
      by_contra hn
      have hjpos : 0 < j := by omega
      let i : Fin d := ⟨0, by omega⟩
      obtain ⟨k, hk⟩ := htimes i
      have hmin : grid ⟨0, hG⟩ ≤ π.time i := by
        rw [hk]
        exact hgrid (show (⟨0, hG⟩ : Fin G) ≤ k by change 0 ≤ k.val; omega)
      have hbefore := (hb i).1 (by dsimp [i]; omega)
      linarith
    subst j
    exact hboundary b hfirst g hg
  · exact hregular k j hj hplateau g (hg.trans (partition_degree_absorption B s b
      (grid k) ξ K hB hs hK hlower hlarge))
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionGridParameters
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem partition_fixed_grid (θ ξ : ℝ) (hθ : 0 < θ) (hξ : 0 < ξ) :
    ∃ G : ℕ, ∃ hG : 0 < G, ∃ grid : Fin G → ℝ,
      StrictMono grid ∧ grid ⟨0, hG⟩ = -1 ∧
      1 + θ / 2 ≤ grid ⟨G - 1, by omega⟩ ∧
      grid ⟨G - 1, by omega⟩ ≤ 1 + θ ∧
      ∀ k : Fin G, ∀ hk : k.val + 1 < G,
        grid ⟨k.val + 1, hk⟩ - grid k ≤ min (θ / 8) (ξ / 4) := by
  let h : ℝ := min (θ / 8) (ξ / 4)
  have hh : 0 < h := by dsimp [h]; positivity
  let q : ℝ := (2 + θ / 2) / h
  have hq : 0 < q := by dsimp [q]; positivity
  let n : ℕ := ⌈q⌉₊
  let grid : Fin (n + 1) → ℝ := fun k => -1 + (k.val : ℝ) * h
  have hlower : 2 + θ / 2 ≤ (n : ℝ) * h := by
    have hc : q ≤ (n : ℝ) := Nat.le_ceil q
    exact (div_le_iff₀ hh).mp hc
  have hupper : (n : ℝ) * h < 2 + θ / 2 + h := by
    have hc : (n : ℝ) < q + 1 := Nat.ceil_lt_add_one hq.le
    have hc' := mul_lt_mul_of_pos_right hc hh
    have heq : (q + 1) * h = 2 + θ / 2 + h := by
      dsimp [q]
      field_simp
    rwa [heq] at hc'
  refine ⟨n + 1, by omega, grid, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k hik
    have hikR : (i.val : ℝ) < (k.val : ℝ) := by exact_mod_cast hik
    dsimp [grid]
    have hmul := mul_lt_mul_of_pos_right hikR hh
    linarith
  · simp [grid]
  · change 1 + θ / 2 ≤ -1 + ((n + 1 - 1 : ℕ) : ℝ) * h
    simp only [Nat.add_sub_cancel] at *
    linarith
  · change -1 + ((n + 1 - 1 : ℕ) : ℝ) * h ≤ 1 + θ
    simp only [Nat.add_sub_cancel] at *
    have hhθ : h ≤ θ / 8 := min_le_left _ _
    linarith
  · intro k hk
    change (-1 + ((k.val + 1 : ℕ) : ℝ) * h) - (-1 + (k.val : ℝ) * h) ≤ h
    push_cast
    linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionForest
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem partition_forest_join {α β γ : Type*} (parents : Finset γ)
    (parentPts : γ → Finset α) (children : γ → Finset β) (pts : β → Finset α)
    (hparents : (parents : Set γ).PairwiseDisjoint parentPts)
    (hsubset : ∀ i ∈ parents, ∀ X ∈ children i, pts X ⊆ parentPts i)
    (hne : ∀ i ∈ parents, ∀ X ∈ children i, (pts X).Nonempty)
    (hchildren : ∀ i ∈ parents, (children i : Set β).PairwiseDisjoint pts) :
    (parents.biUnion children : Set β).PairwiseDisjoint pts ∧
      (∑ X ∈ parents.biUnion children, ((pts X).card : ℝ)) =
        ∑ i ∈ parents, ∑ X ∈ children i, ((pts X).card : ℝ) := by
  classical
  have hsets : (parents : Set γ).PairwiseDisjoint children := by
    intro i hi k hk hik
    apply Finset.disjoint_left.mpr
    intro X hXi hXk
    obtain ⟨x, hx⟩ := hne i hi X hXi
    exact Finset.disjoint_left.mp (hparents hi hk hik)
      (hsubset i hi X hXi hx) (hsubset k hk X hXk hx)
  refine ⟨?_, Finset.sum_biUnion hsets⟩
  intro X hX Y hY hXY
  obtain ⟨i, hi, hXi⟩ := Finset.mem_biUnion.mp hX
  obtain ⟨k, hk, hYk⟩ := Finset.mem_biUnion.mp hY
  by_cases hik : i = k
  · subst k
    exact hchildren i hi hXi hYk hXY
  · apply Finset.disjoint_left.mpr
    intro x hxX hxY
    exact Finset.disjoint_left.mp (hparents hi hk hik)
      (hsubset i hi X hXi hxX) (hsubset k hk Y hYk hxY)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionTreeData
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
def PartitionGridTests (grid : Fin G → ℝ) (L : Fin G → ℕ) (r : Fin G)
    (u : ℝ) (X : Piece d) : Prop :=
  ∀ k : Fin G, r ≤ k → ∀ ℓ < d,
    (∀ i : Fin d, (i.val < ℓ → X.path.time i ≤ grid k) ∧
      (ℓ ≤ i.val → grid k < X.path.time i)) →
    ∀ g : Poly d, g.totalDegree ≤ L k →
      ((X.path.captured ℓ X.pts g).card : ℝ) ≤ Real.exp (-7 * u / 18) * X.pts.card
structure PartitionGridForest (grid : Fin G → ℝ) (L : Fin G → ℕ)
    (s u : ℝ) (a : Fin (G * d) → ℝ) (r : Fin G)
    (π : CutPath d) (j : ℕ) (S : Finset (Pt d)) where
  pieces : Finset (Piece d)
  leaf : ∀ X ∈ pieces, PartitionGridLeaf grid L r π j S s X ∧
    (S.card : ℝ) * Real.exp (-partitionEventTail a (r.val * d + j)) ≤ X.pts.card ∧
    PartitionGridTests grid L r u X
  disjoint : (pieces : Set (Piece d)).PairwiseDisjoint Piece.pts
  discard : (S.card : ℝ) - ∑ X ∈ pieces, (X.pts.card : ℝ) ≤
    S.card * partitionEventTail (fun i => Real.exp (-a i / 2)) (r.val * d + j)
theorem partition_empty_forest (grid : Fin G → ℝ) (L : Fin G → ℕ)
    (s u : ℝ) (a : Fin (G * d) → ℝ) (r : Fin G) (π : CutPath d) (j : ℕ) :
    Nonempty (PartitionGridForest grid L s u a r π j ∅) := by
  classical
  exact ⟨⟨∅, by simp, by simp, by simp⟩⟩
theorem partition_terminal_forest (grid : Fin G → ℝ) (hgrid : Monotone grid)
    (L : Fin G → ℕ) (s u : ℝ) (a : Fin (G * d) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (r : Fin G) (π : CutPath d) (j : ℕ) (S : Finset (Pt d))
    (X : Piece d) (hX : PartitionGridLeaf grid L r π j S s X)
    (hpts : X.pts = S) (htimes : ∀ i, X.path.time i ≤ grid r) :
    Nonempty (PartitionGridForest grid L s u a r π j S) := by
  classical
  refine ⟨⟨{X}, ?_, by simp, ?_⟩⟩
  · intro Y hY
    have hYX : Y = X := Finset.mem_singleton.mp hY
    subst Y
    refine ⟨hX, ?_, ?_⟩
    · rw [hpts]
      have hexp : Real.exp (-partitionEventTail a (r.val * d + j)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (partition_event_tail_nonneg a ha _))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg S.card)
    · intro k hrk ℓ hℓ hp g hg
      have hnext := (hp ⟨ℓ, hℓ⟩).2 le_rfl
      have hupper := (htimes ⟨ℓ, hℓ⟩).trans (hgrid hrk)
      linarith
  · simp only [Finset.sum_singleton, hpts, sub_self]
    exact mul_nonneg (Nat.cast_nonneg S.card)
      (partition_event_tail_nonneg _ (fun i => Real.exp_nonneg _) _)
theorem partition_join_grid_forests (grid : Fin G → ℝ) (L : Fin G → ℕ)
    (s u : ℝ) (a : Fin (G * d) → ℝ) (r : Fin G)
    (π : CutPath d) (j : ℕ) (S : Finset (Pt d))
    (parents : Finset (Finset (Pt d))) (children : Finset (Pt d) → Finset (Piece d))
    (hparents : (parents : Set (Finset (Pt d))).PairwiseDisjoint id)
    (hparentSubset : ∀ T ∈ parents, T ⊆ S)
    (hchildSubset : ∀ T ∈ parents, ∀ X ∈ children T, X.pts ⊆ T)
    (hchildDisjoint : ∀ T ∈ parents, (children T : Set (Piece d)).PairwiseDisjoint Piece.pts)
    (hgood : ∀ T ∈ parents, ∀ X ∈ children T,
      PartitionGridLeaf grid L r π j S s X ∧
        (S.card : ℝ) * Real.exp (-partitionEventTail a (r.val * d + j)) ≤ X.pts.card ∧
        PartitionGridTests grid L r u X)
    (loss drop : ℝ) (hloss : 0 ≤ loss)
    (hchildren : ∀ T ∈ parents,
      (T.card : ℝ) - ∑ X ∈ children T, (X.pts.card : ℝ) ≤ T.card * loss)
    (hmissing : (S.card : ℝ) - (∑ T ∈ parents, (T.card : ℝ)) ≤ S.card * drop)
    (hbudget : loss + drop ≤ partitionEventTail (fun i => Real.exp (-a i / 2)) (r.val * d + j)) :
    Nonempty (PartitionGridForest grid L s u a r π j S) := by
  classical
  have hjoin := partition_forest_join parents id children Piece.pts hparents hchildSubset
    (fun T hT X hX => (hgood T hT X hX).1.nonempty) hchildDisjoint
  refine ⟨⟨parents.biUnion children, ?_, hjoin.1, ?_⟩⟩
  · intro X hX
    obtain ⟨T, hT, hXT⟩ := Finset.mem_biUnion.mp hX
    exact hgood T hT X hXT
  · rw [hjoin.2]
    have htotal : (∑ T ∈ parents, (T.card : ℝ)) ≤ S.card := by
      have hcards : (∑ T ∈ parents, (T.card : ℝ)) = ((parents.biUnion id).card : ℝ) := by
        norm_cast
        exact (Finset.card_biUnion hparents).symm
      rw [hcards]
      exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr hparentSubset)
    have hsum := Finset.sum_le_sum (fun T hT => hchildren T hT)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    have hcost := mul_le_mul_of_nonneg_right htotal hloss
    have hbudget' := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg S.card)
    nlinarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionTreeBase
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
theorem partition_complete_prefix_forest (grid : Fin G → ℝ) (hgrid : Monotone grid)
    (L : Fin G → ℕ) (s u : ℝ) (a : Fin (G * d) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (r : Fin G) (π : CutPath d) (S : Finset (Pt d)) (hne : S.Nonempty)
    (hmono : Monotone π.time)
    (hvan : ∀ x ∈ S, ∀ i, MvPolynomial.eval (toC x) (π.cut i) = 0)
    (hproper : ∀ x ∈ S, π.ProperAt (toC x))
    (hfinal : ∀ i, π.time i ≤ grid r) :
    Nonempty (PartitionGridForest grid L s u a r π d S) := by
  let X : Piece d := ⟨S, s, π⟩
  have hX : PartitionGridLeaf grid L r π d S s X := by
    refine ⟨Finset.Subset.refl _, hne, rfl, ?_, ?_, hmono, hvan, hproper⟩
    · intro i hi; exact ⟨rfl, rfl⟩
    · intro i hi; omega
  exact partition_terminal_forest grid hgrid L s u a ha r π d S X hX rfl hfinal
theorem partition_finish_node_forest (grid : Fin G → ℝ) (hgrid : Monotone grid)
    (L : Fin G → ℕ) (s u : ℝ) (a : Fin (G * d) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (r : Fin G) (S S₀ : Finset (Pt d)) (hne : S.Nonempty) (hsubset : S ⊆ S₀)
    (E : Set (Poly d)) (hdegree : ∀ f ∈ E, f.totalDegree ≤ L r)
    (hisolate : MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' (S₀ : Set (Pt d)))
    (π : CutPath d) (j : ℕ) (hj : j ≤ d)
    (hvan : ∀ x ∈ S, ∀ i : Fin d, i.val < j → MvPolynomial.eval (toC x) (π.cut i) = 0)
    (hproper : ∀ x ∈ S, ∀ i : Fin d, i.val < j →
      ∀ Z ∈ π.localCarriers i.val (toC x), π.cut i ∉ Z.ideal)
    (hmono : ∀ i k : Fin d, i.val < j → k.val < j → i ≤ k → π.time i ≤ π.time k)
    (hfinal : ∀ i : Fin d, i.val < j → π.time i ≤ grid r) :
    Nonempty (PartitionGridForest grid L s u a r π j S) := by
  obtain ⟨π', hprefix, hnew, hmono', hvan', hproper'⟩ :=
    partition_finish_prefix S S₀ hsubset E (L r) hdegree hisolate π j hj
      (grid r) hvan hproper hmono hfinal
  let X : Piece d := ⟨S, s, π'⟩
  have hX : PartitionGridLeaf grid L r π j S s X := by
    refine ⟨Finset.Subset.refl _, hne, rfl, hprefix, ?_, hmono', hvan', hproper'⟩
    intro i hi
    exact ⟨r, le_rfl, (hnew i hi).1, (hnew i hi).2⟩
  have htimes : ∀ i, π'.time i ≤ grid r := by
    intro i
    by_cases hi : i.val < j
    · rw [(hprefix i hi).2]
      exact hfinal i hi
    · rw [(hnew i (by omega)).2]
  exact partition_terminal_forest grid hgrid L s u a ha r π j S X hX rfl htimes
theorem partition_greedy_residual {α : Type*} (S : Finset α) (bs : Finset (Finset α))
    (hsubset : ∀ T ∈ bs, T ⊆ S) (hdisj : (bs : Set (Finset α)).PairwiseDisjoint id) :
    (S \ bs.biUnion id) ⊆ S ∧
      (∀ T ∈ bs, Disjoint T (S \ bs.biUnion id)) ∧
      (∑ T ∈ bs, (T.card : ℝ)) + ((S \ bs.biUnion id).card : ℝ) = S.card ∧
      ((S \ bs.biUnion id).Nonempty → (S \ bs.biUnion id) ∉ bs) := by
  classical
  have hTR : ∀ T ∈ bs, Disjoint T (S \ bs.biUnion id) := by
    intro T hT
    apply Finset.disjoint_left.mpr
    intro x hxT hxR
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_biUnion.mpr ⟨T, hT, hxT⟩)
  refine ⟨Finset.sdiff_subset, hTR, ?_, ?_⟩
  · have hUsub : bs.biUnion id ⊆ S := Finset.biUnion_subset.mpr hsubset
    have hN : (∑ T ∈ bs, T.card) + (S \ bs.biUnion id).card = S.card := by
      have hBi : (∑ T ∈ bs, T.card) = (bs.biUnion id).card := (Finset.card_biUnion hdisj).symm
      rw [hBi, Finset.card_sdiff_of_subset hUsub]
      have hle := Finset.card_le_card hUsub
      omega
    exact_mod_cast hN
  · intro hne hR
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp (hTR _ hR) hx hx
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionTreeStep
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
structure PartitionPreparedForest (grid : Fin G → ℝ) (L : Fin G → ℕ)
    (s u : ℝ) (a : Fin (G * d) → ℝ) (r : Fin G) (π : CutPath d) (j : ℕ)
    (S T : Finset (Pt d)) (loss : ℝ) (pl : Finset (Piece d)) : Prop where
  subset : ∀ X ∈ pl, X.pts ⊆ T
  disjoint : (pl : Set (Piece d)).PairwiseDisjoint Piece.pts
  leaf : ∀ X ∈ pl, PartitionGridLeaf grid L r π j S s X ∧
    (S.card : ℝ) * Real.exp (-partitionEventTail a (r.val * d + j)) ≤ X.pts.card ∧
    PartitionGridTests grid L r u X
  discard : (T.card : ℝ) - ∑ X ∈ pl, (X.pts.card : ℝ) ≤ T.card * loss
theorem partition_grid_forest_step (grid : Fin G → ℝ) (hgrid : StrictMono grid)
    (L : Fin G → ℕ) (s u : ℝ) (hu : 0 < u) (a : Fin (G * d) → ℝ)
    (ha : ∀ i, u ≤ a i)
    (htail : ∀ i, (∑ k ∈ Finset.univ.filter (fun k : Fin (G * d) => i < k), a k) ≤ a i / 9)
    (r : Fin G) (π : CutPath d) (j : ℕ) (hj : j < d) (hnext : r.val + 1 < G)
    (S S₀ : Finset (Pt d)) (hne : S.Nonempty) (hsubset : S ⊆ S₀)
    (hvan : ∀ x ∈ S, ∀ i : Fin d, i.val < j → MvPolynomial.eval (toC x) (π.cut i) = 0)
    (hproper : ∀ x ∈ S, ∀ i : Fin d, i.val < j →
      ∀ Z ∈ π.localCarriers i.val (toC x), π.cut i ∉ Z.ideal)
    (hmono : ∀ i k : Fin d, i.val < j → k.val < j → i ≤ k → π.time i ≤ π.time k)
    (hfinal : ∀ i : Fin d, i.val < j → π.time i ≤ grid r)
    (hrec : ∀ (r' : Fin G) (π' : CutPath d) (j' : ℕ) (T : Finset (Pt d)),
      r.val * d + j < r'.val * d + j' → j' ≤ d → T ⊆ S₀ →
      (∀ x ∈ T, ∀ i : Fin d, i.val < j' → MvPolynomial.eval (toC x) (π'.cut i) = 0) →
      (∀ x ∈ T, ∀ i : Fin d, i.val < j' →
        ∀ Z ∈ π'.localCarriers i.val (toC x), π'.cut i ∉ Z.ideal) →
      (∀ i k : Fin d, i.val < j' → k.val < j' → i ≤ k → π'.time i ≤ π'.time k) →
      (∀ i : Fin d, i.val < j' → π'.time i ≤ grid r') →
      Nonempty (PartitionGridForest grid L s u a r' π' j' T)) :
    Nonempty (PartitionGridForest grid L s u a r π j S) := by
  classical
  letI : DecidableEq (Pt d) := fun x y => Classical.propDecidable (x = y)
  have ha0 : ∀ i, 0 ≤ a i := fun i => hu.le.trans (ha i)
  let qn : ℕ := r.val * d + j
  have hq : qn < G * d := by
    have hmul := Nat.mul_le_mul_right d (Nat.succ_le_of_lt r.isLt)
    dsimp [qn]
    nlinarith
  let q : Fin (G * d) := ⟨qn, hq⟩
  let m : ℝ := S.card
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast Finset.card_pos.mpr hne
  let w : Fin (G * d) → ℝ := fun i => Real.exp (-a i / 2)
  let loss : ℝ := partitionEventTail w (qn + 1)
  have hloss : 0 ≤ loss := partition_event_tail_nonneg w (fun i => Real.exp_nonneg _) _
  obtain ⟨bs, hbs, hdisj, hsat, hcount⟩ :=
    partition_greedy_captures π j (L r) S (m * Real.exp (-a q)) (by positivity)
  let R : Finset (Pt d) := S \ bs.biUnion id
  have hcover := partition_greedy_residual S bs (fun T hT => (hbs T hT).1) hdisj
  have hRsub : R ⊆ S := by simpa [R] using hcover.1
  have hRdisj : ∀ T ∈ bs, Disjoint T R := by simpa [R] using hcover.2.1
  have hcoverCard : (∑ T ∈ bs, (T.card : ℝ)) + (R.card : ℝ) = m := by
    simpa [R, m] using hcover.2.2.1
  have hRnot : R.Nonempty → R ∉ bs := by simpa [R] using hcover.2.2.2
  have hextracted : ∀ T ∈ bs, ∃ pl : Finset (Piece d),
      PartitionPreparedForest grid L s u a r π j S T loss pl := by
    intro T hT
    obtain ⟨hTS, hmass, g, hg, hcap⟩ := hbs T hT
    obtain ⟨π', hkeep, hcut, htime, hvan', hproper', hmono', hfinal'⟩ :=
      partition_extend_prefix π j hj S T g (grid r) hcap hvan hproper hmono hfinal
    obtain ⟨f⟩ := hrec r π' (j + 1) T (by omega) (by omega) (hTS.trans hsubset)
      hvan' hproper' hmono' hfinal'
    refine ⟨f.pieces, ?_⟩
    refine ⟨(fun X hX => (f.leaf X hX).1.subset), f.disjoint, ?_, ?_⟩
    · intro X hX
      obtain ⟨hgeo, hsize, htests⟩ := f.leaf X hX
      have hroot : PartitionGridLeaf grid L r π j S s X := by
        apply hgeo.compose grid L r r π π' j (j + 1) S T s X hTS (by omega) le_rfl hkeep
        intro i hi hi'
        have hieq : i = (⟨j, hj⟩ : Fin d) := Fin.ext (by change i.val = j; omega)
        rw [hieq]
        exact ⟨r, le_rfl, hcut ▸ hg, htime⟩
      have hsize' : (T.card : ℝ) * Real.exp (-partitionEventTail a (qn + 1)) ≤ X.pts.card := by
        simpa [qn, Nat.add_assoc] using hsize
      have hrootSize : m * Real.exp (-partitionEventTail a qn) ≤ X.pts.card :=
        (partition_event_child_mass a qn hq m (T.card : ℝ) hmass).trans hsize'
      exact ⟨hroot, hrootSize, htests⟩
    · simpa [loss, w, qn, Nat.add_assoc] using f.discard
  let rn : Fin G := ⟨r.val + 1, hnext⟩
  have hrrn : r < rn := by change r.val < r.val + 1; omega
  have hqn : qn + 1 ≤ rn.val * d + j := by
    have hd : 0 < d := by omega
    dsimp [qn, rn]
    simp only [Nat.add_mul, one_mul]
    omega
  have htailq : partitionEventTail a (qn + 1) ≤ a q / 9 := by
    have h := htail q
    have hfilter : Finset.univ.filter (fun k : Fin (G * d) => q < k) =
        Finset.univ.filter (fun k : Fin (G * d) => qn + 1 ≤ k.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      change (qn < k.val) ↔ qn + 1 ≤ k.val
      omega
    rw [hfilter] at h
    exact h
  by_cases hlarge : m * Real.exp (-a q / 2) ≤ (R.card : ℝ)
  · have hRne : R.Nonempty := by
      apply Finset.card_pos.mp
      have hpos : (0 : ℝ) < R.card := lt_of_lt_of_le (by positivity) hlarge
      exact_mod_cast hpos
    obtain ⟨fR⟩ := hrec rn π j R (by omega) (by omega) (hRsub.trans hsubset)
      (fun x hx i hi => hvan x (hRsub hx) i hi)
      (fun x hx i hi Z hZ => hproper x (hRsub hx) i hi Z hZ)
      hmono (fun i hi => (hfinal i hi).trans (hgrid.monotone hrrn.le))
    have hresidual : PartitionPreparedForest grid L s u a r π j S R loss fR.pieces := by
      refine ⟨(fun X hX => (fR.leaf X hX).1.subset), fR.disjoint, ?_, ?_⟩
      · intro X hX
        obtain ⟨hgeo, hsize, htests⟩ := fR.leaf X hX
        have hroot : PartitionGridLeaf grid L r π j S s X := by
          apply hgeo.compose grid L r rn π π j j S R s X hRsub le_rfl hrrn.le
            (fun i hi => ⟨rfl, rfl⟩)
          intro i hi hi'
          omega
        have hsizeHalf : m * Real.exp (-a q / 2 - partitionEventTail a (qn + 1)) ≤ X.pts.card :=
          partition_event_residual_mass a ha0 qn (rn.val * d + j) hq hqn m (R.card : ℝ)
            (X.pts.card : ℝ) (by positivity) hlarge hsize
        have hrootSize : m * Real.exp (-partitionEventTail a qn) ≤ X.pts.card := by
          rw [partition_event_tail_succ a qn hq]
          apply le_trans _ hsizeHalf
          apply mul_le_mul_of_nonneg_left _ hm.le
          apply Real.exp_le_exp.mpr
          have hapos := ha0 q
          change -(a q + partitionEventTail a (qn + 1)) ≤
            -a q / 2 - partitionEventTail a (qn + 1)
          linarith
        have hrootTests : PartitionGridTests grid L r u X := by
          intro k hrk ℓ hℓ hp g hg
          by_cases hkr : k = r
          · subst k
            exact hgeo.residual_capture_bound grid L hgrid r rn hrrn π j R s X hfinal
              m (a q) (partitionEventTail a (qn + 1)) u (ha q) htailq hsizeHalf
              (fun g hg => by
                convert (hsat g hg).le using 1
                congr 2
                ext x
                simp [CutPath.captured, R]) ℓ hℓ hp g hg
          · have hrnk : rn ≤ k := by
              change r.val + 1 ≤ k.val
              have hval : r.val ≠ k.val := by intro heq; exact hkr (Fin.ext heq.symm)
              change r.val ≤ k.val at hrk
              omega
            exact htests k hrnk ℓ hℓ hp g hg
        exact ⟨hroot, hrootSize, hrootTests⟩
      · have htailLoss : partitionEventTail w (rn.val * d + j) ≤ loss :=
          partition_event_tail_antitone w (fun i => Real.exp_nonneg _) (qn + 1) _ hqn
        exact fR.discard.trans (mul_le_mul_of_nonneg_left htailLoss (Nat.cast_nonneg R.card))
    let parents := insert R bs
    have hparents : (parents : Set (Finset (Pt d))).PairwiseDisjoint id := by
      dsimp [parents]
      rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hdisj, fun T hT hne => (hRdisj T hT).symm⟩
    have hparentSub : ∀ T ∈ parents, T ⊆ S := by
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact hRsub
      · exact (hbs T hT).1
    have hprepared : ∀ T ∈ parents, ∃ pl,
        PartitionPreparedForest grid L s u a r π j S T loss pl := by
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact ⟨fR.pieces, hresidual⟩
      · exact hextracted T hT
    have hforall : ∀ T, ∃ pl : Finset (Piece d), T ∈ parents →
        PartitionPreparedForest grid L s u a r π j S T loss pl := by
      intro T
      by_cases hT : T ∈ parents
      · obtain ⟨pl, hpl⟩ := hprepared T hT
        exact ⟨pl, fun _ => hpl⟩
      · exact ⟨∅, fun h => (hT h).elim⟩
    choose children hchildren using hforall
    have hmissing : m - (∑ T ∈ parents, (T.card : ℝ)) ≤ m * 0 := by
      dsimp [parents]
      rw [Finset.sum_insert (hRnot hRne)]
      linarith [hcoverCard]
    have hbudget : loss + 0 ≤ partitionEventTail w qn := by
      rw [partition_event_tail_succ w qn hq]
      dsimp [loss]
      have hpos := Real.exp_nonneg (-a q / 2)
      change partitionEventTail w (qn + 1) + 0 ≤
        Real.exp (-a q / 2) + partitionEventTail w (qn + 1)
      linarith
    exact partition_join_grid_forests grid L s u a r π j S parents children hparents hparentSub
      (fun T hT => (hchildren T hT).subset) (fun T hT => (hchildren T hT).disjoint)
      (fun T hT => (hchildren T hT).leaf) loss 0 hloss
      (fun T hT => (hchildren T hT).discard) hmissing hbudget
  · have hprepared : ∀ T, ∃ pl : Finset (Piece d), T ∈ bs →
        PartitionPreparedForest grid L s u a r π j S T loss pl := by
      intro T
      by_cases hT : T ∈ bs
      · obtain ⟨pl, hpl⟩ := hextracted T hT
        exact ⟨pl, fun _ => hpl⟩
      · exact ⟨∅, fun h => (hT h).elim⟩
    choose children hchildren using hprepared
    have hmissing : m - (∑ T ∈ bs, (T.card : ℝ)) ≤ m * Real.exp (-a q / 2) := by
      have hRsmall := (lt_of_not_ge hlarge).le
      linarith [hcoverCard]
    have hbudget : loss + Real.exp (-a q / 2) ≤ partitionEventTail w qn := by
      rw [partition_event_tail_succ w qn hq]
      change partitionEventTail w (qn + 1) + Real.exp (-a q / 2) ≤
        Real.exp (-a q / 2) + partitionEventTail w (qn + 1)
      linarith
    exact partition_join_grid_forests grid L s u a r π j S bs children hdisj
      (fun T hT => (hbs T hT).1)
      (fun T hT => (hchildren T hT).subset) (fun T hT => (hchildren T hT).disjoint)
      (fun T hT => (hchildren T hT).leaf) loss (Real.exp (-a q / 2)) hloss
      (fun T hT => (hchildren T hT).discard) hmissing hbudget
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionTreeConstruction
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
theorem partition_grid_forest_exists (grid : Fin G → ℝ) (hgrid : StrictMono grid)
    (L : Fin G → ℕ) (s u : ℝ) (hu : 0 < u) (a : Fin (G * d) → ℝ)
    (ha : ∀ i, u ≤ a i)
    (htail : ∀ i, (∑ k ∈ Finset.univ.filter (fun k : Fin (G * d) => i < k), a k) ≤ a i / 9)
    (r : Fin G) (S S₀ : Finset (Pt d)) (hsubset : S ⊆ S₀)
    (E : Set (Poly d))
    (hdegree : ∀ f ∈ E, f.totalDegree ≤ L ⟨G - 1, by have := r.isLt; omega⟩)
    (hisolate : MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' (S₀ : Set (Pt d)))
    (π : CutPath d) (j : ℕ) (hj : j ≤ d)
    (hvan : ∀ x ∈ S, ∀ i : Fin d, i.val < j → MvPolynomial.eval (toC x) (π.cut i) = 0)
    (hproper : ∀ x ∈ S, ∀ i : Fin d, i.val < j →
      ∀ Z ∈ π.localCarriers i.val (toC x), π.cut i ∉ Z.ideal)
    (hmono : ∀ i k : Fin d, i.val < j → k.val < j → i ≤ k → π.time i ≤ π.time k)
    (hfinal : ∀ i : Fin d, i.val < j → π.time i ≤ grid r) :
    Nonempty (PartitionGridForest grid L s u a r π j S) := by
  classical
  have ha0 : ∀ i, 0 ≤ a i := fun i => hu.le.trans (ha i)
  have hbound (r' : Fin G) (j' : ℕ) (hj' : j' ≤ d) : r'.val * d + j' ≤ G * d := by
    calc
      r'.val * d + j' ≤ r'.val * d + d := Nat.add_le_add_left hj' _
      _ = (r'.val + 1) * d := by ring
      _ ≤ G * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt r'.isLt)
  have main : ∀ n : ℕ, ∀ (r' : Fin G) (π' : CutPath d) (j' : ℕ) (T : Finset (Pt d)),
      G * d - (r'.val * d + j') = n → j' ≤ d → T ⊆ S₀ →
      (∀ x ∈ T, ∀ i : Fin d, i.val < j' → MvPolynomial.eval (toC x) (π'.cut i) = 0) →
      (∀ x ∈ T, ∀ i : Fin d, i.val < j' →
        ∀ Z ∈ π'.localCarriers i.val (toC x), π'.cut i ∉ Z.ideal) →
      (∀ i k : Fin d, i.val < j' → k.val < j' → i ≤ k → π'.time i ≤ π'.time k) →
      (∀ i : Fin d, i.val < j' → π'.time i ≤ grid r') →
      Nonempty (PartitionGridForest grid L s u a r' π' j' T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro r' π' j' T hmeasure hj' hsub hvan' hproper' hmono' hfinal'
        by_cases hne : T.Nonempty
        · by_cases hjdone : j' = d
          · subst j'
            exact partition_complete_prefix_forest grid hgrid.monotone L s u a ha0 r' π' T hne
              (fun i k hik => hmono' i k i.isLt k.isLt hik)
              (fun x hx i => hvan' x hx i i.isLt)
              (fun x hx i Z hZ => hproper' x hx i i.isLt Z hZ)
              (fun i => hfinal' i i.isLt)
          · have hjlt : j' < d := by omega
            by_cases hnext : r'.val + 1 < G
            · apply partition_grid_forest_step grid hgrid L s u hu a ha htail r' π' j'
                hjlt hnext T S₀ hne hsub hvan' hproper' hmono' hfinal'
              intro r'' π'' j'' U hprogress hj'' hsub'' hvan'' hproper'' hmono'' hfinal''
              have hless : G * d - (r''.val * d + j'') < n := by
                have hb := hbound r'' j'' hj''
                have hb' := hbound r' j' hj'
                omega
              exact ih _ hless r'' π'' j'' U rfl hj'' hsub'' hvan'' hproper'' hmono'' hfinal''
            · have hlast : r' = (⟨G - 1, by have := r'.isLt; omega⟩ : Fin G) := by
                apply Fin.ext
                change r'.val = G - 1
                have := r'.isLt
                omega
              have hdegree' : ∀ f ∈ E, f.totalDegree ≤ L r' := by
                intro f hf
                rw [hlast]
                exact hdegree f hf
              exact partition_finish_node_forest grid hgrid.monotone L s u a ha0 r' T S₀ hne
                hsub E hdegree' hisolate π' j' hj' hvan' hproper' hmono' hfinal'
        · have hTempty := Finset.not_nonempty_iff_eq_empty.mp hne
          subst T
          exact partition_empty_forest grid L s u a r' π' j'
  exact main _ r π j S rfl hj hsubset hvan hproper hmono hfinal
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionInitialBoundary
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_constant_capture_empty (π : CutPath d) (S : Finset (Pt d))
    (g : Poly d) (hdegree : (g.totalDegree : ℝ) < 1) : π.captured 0 S g = ∅ := by
  classical
  have hdegreeNat : g.totalDegree < 1 := by exact_mod_cast hdegree
  have hzeroDegree : g.totalDegree = 0 := by omega
  have hconstant : g = MvPolynomial.C (g.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzeroDegree
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxS, hxg, hproper⟩ := Finset.mem_filter.mp hx
  have hcoeff : g.coeff 0 = 0 := by
    rw [hconstant] at hxg
    simpa only [MvPolynomial.eval_C] using hxg
  have hgzero : g = 0 := by rw [hconstant, hcoeff]; simp
  let Z : AffineVariety d := AffineVariety.whole
  have hZideal : Z.ideal = ⊥ := Ideal.radical_bot_of_isReduced
  have hsys : π.system 0 = ⊥ := by simp [CutPath.system]
  have hZ : Z ∈ π.localCarriers 0 (toC x) := by
    constructor
    · change Z.ideal ∈ (π.system 0).minimalPrimes
      rw [hsys, hZideal, Ideal.minimalPrimes_eq_subsingleton_self]
      simp
    · change toC x ∈ MvPolynomial.zeroLocus ℂ Z.ideal
      rw [hZideal]
      intro f hf
      have hfzero := Ideal.mem_bot.mp hf
      simp [hfzero]
  exact hproper Z hZ (hgzero.symm ▸ Z.ideal.zero_mem)
theorem partition_degree_absorption_strict (B s a b ξ K : ℝ)
    (hB : 0 < B) (hs : 0 ≤ s) (hK : 0 < K)
    (hgap : a + ξ / 4 ≤ b) (hlarge : Real.log K < ξ / 4 * s) :
    K * testDeg B s a < testDeg B s b := by
  rw [RankCore.testDeg_shift B s a b]
  have hfactor : K < Real.exp ((b - a) * s) := by
    rw [← Real.exp_log hK]
    apply Real.exp_lt_exp.mpr
    exact hlarge.trans_le (mul_le_mul_of_nonneg_right (by linarith) hs)
  simpa only [mul_comm K] using mul_lt_mul_of_pos_left hfactor (RankCore.testDeg_pos hB s a)
theorem partition_outer_low_capture (π : CutPath d) (S : Finset (Pt d))
    (B ξ K : ℝ) (hB : 1 < B) (hK : 1 ≤ K)
    (hlarge : Real.log K < ξ / 4 * Real.log B)
    (b : ℝ) (hb : b + ξ / 4 ≤ -1) (g : Poly d)
    (hg : (g.totalDegree : ℝ) ≤ K * testDeg B (Real.log B) b) :
    π.captured 0 S g = ∅ := by
  have hBpos : 0 < B := by linarith
  have hbase : testDeg B (Real.log B) (-1) = 1 := by
    simp only [testDeg, neg_one_mul, Real.exp_neg, Real.exp_log hBpos]
    exact mul_inv_cancel₀ hBpos.ne'
  apply partition_constant_capture_empty π S g
  have hstrict := partition_degree_absorption_strict B (Real.log B) b (-1) ξ K
    hBpos (Real.log_pos hB).le (by linarith) hb hlarge
  rw [hbase] at hstrict
  exact hg.trans_lt hstrict
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionPieceGood
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
theorem partition_piece_good_of_grid (P S : Finset (Pt d)) (hSP : S ⊆ P)
    (θ ξ K s u : ℝ) (hθ : 0 < θ) (hξ : 0 < ξ) (hK : 1 ≤ K) (hs : 0 ≤ s)
    (hdyadic : ∃ a : ℕ, s = Real.log (cfgB P) / 2 ^ a)
    (hG : 0 < G) (grid : Fin G → ℝ) (hgrid : StrictMono grid)
    (hfirst : grid ⟨0, hG⟩ = -1)
    (hlast : grid ⟨G - 1, by omega⟩ ≤ 1 + θ)
    (hmesh : ∀ k : Fin G, ∀ hk : k.val + 1 < G,
      grid ⟨k.val + 1, hk⟩ - grid k ≤ ξ / 4)
    (hlarge : Real.log K ≤ ξ / 4 * s)
    (L : Fin G → ℕ) (hL : ∀ k, L k = ⌊testDeg (cfgB P) s (grid k)⌋₊)
    (π : CutPath d) (X : Piece d)
    (hX : PartitionGridLeaf grid L ⟨0, hG⟩ π 0 S s X)
    (hsize : cfgN P * Real.exp (-θ * s) ≤ X.pts.card)
    (himbalance : ∃ i, 1 / 2 - θ ≤ |X.path.time i|)
    (htests : PartitionGridTests grid L ⟨0, hG⟩ u X)
    (hsmall : Real.exp (-7 * u / 18) ≤ θ)
    (hboundary : ∀ b : ℝ, b + ξ / 4 ≤ grid ⟨0, hG⟩ →
      ∀ g : Poly d, (g.totalDegree : ℝ) ≤ K * testDeg (cfgB P) s b →
        ((X.path.captured 0 X.pts g).card : ℝ) ≤ θ * X.pts.card) :
    PieceGood P θ ξ K X := by
  classical
  have hB : 0 ≤ cfgB P := by unfold cfgB; positivity
  have htime : ∀ i, ∃ k : Fin G, X.path.time i = grid k := by
    intro i
    obtain ⟨k, hk, hdeg, ht⟩ := hX.newcuts i (Nat.zero_le _)
    exact ⟨k, ht⟩
  have hzero (k : Fin G) : (⟨0, hG⟩ : Fin G) ≤ k := by change 0 ≤ k.val; omega
  refine ⟨hX.subset.trans hSP, ?_, ?_, hX.mono, ?_, himbalance,
    hX.vanish, hX.proper, ?_, ?_⟩
  · rw [hX.width]
    exact hdyadic
  · rw [hX.width]
    exact hsize
  · intro i
    obtain ⟨k, ht⟩ := htime i
    rw [ht]
    constructor
    · rw [← hfirst]
      exact hgrid.monotone (hzero k)
    · apply le_trans _ hlast
      apply hgrid.monotone
      change k.val ≤ G - 1
      have := k.isLt
      omega
  · intro i
    obtain ⟨k, hk, hdeg, ht⟩ := hX.newcuts i (Nat.zero_le _)
    rw [hX.width, ht]
    have hdegR : ((X.path.cut i).totalDegree : ℝ) ≤ L k := by exact_mod_cast hdeg
    have hfloor : (L k : ℝ) ≤ testDeg (cfgB P) s (grid k) := by
      rw [hL k]
      exact Nat.floor_le (mul_nonneg hB (Real.exp_nonneg _))
    exact hdegR.trans (hfloor.trans (RankCore.testDeg_mono hB hs (by linarith)))
  · intro j hj b hb hT g hg
    rw [hX.width] at hT hg
    apply partition_no_capture_of_grid X.path X.pts hG grid hgrid.monotone ξ K (cfgB P) s θ
      hξ hK hB hs hlarge hmesh htime hboundary ?_ j hj b hb g hg
    intro k ℓ hℓ hp f hf
    have hfNat : f.totalDegree ≤ L k := by
      rw [hL k]
      exact (Nat.le_floor_iff (mul_nonneg hB (Real.exp_nonneg _))).mpr hf
    exact (htests k (hzero k) ℓ hℓ hp f hfNat).trans
      (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg X.pts.card))
theorem partition_leaf_size_of_losses (N m n s loss θ : ℝ) (hN : 0 ≤ N)
    (hbatch : N * Real.exp (-Real.sqrt s) ≤ m)
    (hleaf : m * Real.exp (-loss) ≤ n)
    (hbudget : Real.sqrt s + loss ≤ θ * s) :
    N * Real.exp (-θ * s) ≤ n := by
  calc
    N * Real.exp (-θ * s) ≤ N * Real.exp (-Real.sqrt s - loss) := by
      apply mul_le_mul_of_nonneg_left _ hN
      exact Real.exp_le_exp.mpr (by linarith)
    _ = (N * Real.exp (-Real.sqrt s)) * Real.exp (-loss) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ m * Real.exp (-loss) := mul_le_mul_of_nonneg_right hbatch (Real.exp_nonneg _)
    _ ≤ n := hleaf
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionImbalance
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
theorem partition_initial_capture_eq (π : CutPath d) (S : Finset (Pt d))
    (g : Poly d) (hg : g ≠ 0) :
    π.captured 0 S g = S.filter (fun x => MvPolynomial.eval (toC x) g = 0) := by
  classical
  have hsys : π.system 0 = ⊥ := by simp [CutPath.system]
  ext x
  simp only [CutPath.captured, Finset.mem_filter]
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, ?_⟩
    intro Z hZ
    have hmin : Z.ideal ∈ (π.system 0).minimalPrimes := hZ.1
    rw [hsys, Ideal.minimalPrimes_eq_subsingleton_self] at hmin
    have hZzero : Z.ideal = ⊥ := by simpa using hmin
    rw [hZzero]
    exact fun hmem => hg (Ideal.mem_bot.mp hmem)
theorem partition_first_type_imbalance (hd : 0 < d) (grid : Fin G → ℝ) (L : Fin G → ℕ)
    (r k : Fin G) (hrk : r ≤ k) (s u θ : ℝ) (hu : 0 < u)
    (π : CutPath d) (S : Finset (Pt d)) (X : Piece d)
    (hX : PartitionGridLeaf grid L r π 0 S s X)
    (htests : PartitionGridTests grid L r u X)
    (g : Poly d) (hg : g ≠ 0) (hdegree : g.totalDegree ≤ L k)
    (hvan : ∀ x ∈ S, MvPolynomial.eval (toC x) g = 0)
    (htime : grid k ≤ -1 / 2 + θ) :
    ∃ i : Fin d, 1 / 2 - θ ≤ |X.path.time i| := by
  classical
  have hearly : ∃ i : Fin d, X.path.time i ≤ grid k := by
    by_contra hn
    have hfuture : ∀ i : Fin d, grid k < X.path.time i := by
      intro i
      apply lt_of_not_ge
      intro hi
      exact hn ⟨i, hi⟩
    have hplateau : ∀ i : Fin d, (i.val < 0 → X.path.time i ≤ grid k) ∧
        (0 ≤ i.val → grid k < X.path.time i) := by
      intro i
      exact ⟨fun hi => (by omega), fun _ => hfuture i⟩
    have hcount := htests k hrk 0 hd hplateau g hdegree
    have hcaptured : X.path.captured 0 X.pts g = X.pts := by
      rw [partition_initial_capture_eq X.path X.pts g hg]
      apply Finset.filter_eq_self.mpr
      intro x hx
      exact hvan x (hX.subset hx)
    rw [hcaptured] at hcount
    have hε : Real.exp (-7 * u / 18) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hmass : (0 : ℝ) < X.pts.card := by exact_mod_cast Finset.card_pos.mpr hX.nonempty
    have hstrict := mul_lt_mul_of_pos_right hε hmass
    linarith
  obtain ⟨i, hi⟩ := hearly
  refine ⟨i, ?_⟩
  have habs := neg_le_abs (X.path.time i)
  linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionWindowPackages
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_completed_path_core (S : Finset (Pt d)) (π : CutPath d) (L : ℕ)
    (hvan : ∀ x ∈ S, ∀ i, MvPolynomial.eval (toC x) (π.cut i) = 0)
    (hproper : ∀ x ∈ S, π.ProperAt (toC x))
    (hdegree : ∀ i, (π.cut i).totalDegree ≤ L) : CoreIsolated S L := by
  classical
  let F : Set (Poly d) := Set.range π.cut
  have hFdeg : ∀ f ∈ F, f.totalDegree ≤ L := by
    rintro f ⟨i, rfl⟩
    exact hdegree i
  have hSys : π.system d = Ideal.span F := by
    unfold CutPath.system F
    congr 1
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Fin.is_lt i, rfl⟩
  refine ⟨F, hFdeg, ?_⟩
  intro x hx
  have hSpanLe : Ideal.span F ≤ pointIdeal (toC x) := by
    rw [← hSys]
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨i, hi, rfl⟩ := hf
    have hvan' := hvan x hx i
    have hmem : π.cut i ∈ pointIdeal (toC x) := by
      rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      have hyx : y = toC x := Set.mem_singleton_iff.mp hy
      subst hyx
      exact hvan'
    exact hmem
  letI : (pointIdeal (toC x)).IsPrime :=
    (pointIdeal_isMaximal (toC x)).isPrime
  obtain ⟨Q, hQmin, hQle⟩ := Ideal.exists_minimalPrimes_le hSpanLe
  have hQprime : Q.IsPrime := hQmin.isPrime
  let Z : AffineVariety d := ⟨Q, hQprime.isRadical⟩
  have hZcarrier : π.IsCarrier d Z := by
    show Q ∈ (π.system d).minimalPrimes
    rw [hSys]
    exact hQmin
  have hxZ : toC x ∈ Z := by
    show toC x ∈ MvPolynomial.zeroLocus ℂ Q
    intro f hf
    have hfP : f ∈ pointIdeal (toC x) := hQle hf
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_iff] at hfP
    exact hfP (toC x) (Set.mem_singleton (toC x))
  have hZlocal : Z ∈ π.localCarriers d (toC x) := ⟨hZcarrier, hxZ⟩
  have hvan_pre : ∀ i : Fin d, i.val < d →
      MvPolynomial.eval (toC x) (π.cut i) = 0 := fun i _ => hvan x hx i
  have hproper_pre : ∀ i : Fin d, i.val < d →
      ∀ Y ∈ π.localCarriers i.val (toC x), π.cut i ∉ Y.ideal := by
    intro i _ Y hY
    exact hproper x hx i Y hY
  have hdim := (partition_prefix_pure π d le_rfl (toC x) hvan_pre hproper_pre
    Z hZlocal).2
  have hirr : Z.IsIrreducible := hQprime
  have hdim0 : Z.dimension = 0 := by
    have : Z.dimension = d - d := hdim
    omega
  obtain ⟨z, hzpts, _⟩ := TrackA.zeroDim_irreducible_data Z hirr hdim0
  have hzx : toC x = z := by
    have hmem : toC x ∈ ({z} : Set (Point d)) := by
      rw [← hzpts]
      exact hxZ
    exact Set.mem_singleton_iff.mp hmem
  subst hzx
  have hZero : MvPolynomial.zeroLocus ℂ Q = {toC x} := hzpts
  have hRad : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ Q)
      = Q.radical :=
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) Q
  have hQeq : Q = pointIdeal (toC x) := by
    have h1 : MvPolynomial.vanishingIdeal ℂ ({toC x} : Set (Point d))
        = Q.radical := by
      rw [← hZero]
      exact hRad
    have h2 : Q.radical = Q := hQprime.isRadical.radical
    rw [pointIdeal]
    rw [h1, h2]
  rw [hQeq] at hQmin
  exact hQmin
theorem partition_interpolated_batch_union (bs : Finset (Finset (Pt d))) (L : ℕ)
    (hL : 1 ≤ L) (hcore : ∀ T ∈ bs, CoreIsolated T L) :
    ∃ E : Set (Poly d),
      (∀ f ∈ E, f.totalDegree ≤ bs.card * (d * (L - 1) + 1)) ∧
      MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' ((bs.biUnion id) : Set (Pt d)) := by
  classical
  have hPer : ∀ T : Finset (Pt d), T ∈ bs →
      ∃ Eq : Finset (Poly d),
        (∀ f ∈ Eq, f.totalDegree ≤ d * (L - 1) + 1) ∧
        MvPolynomial.zeroLocus ℂ (Ideal.span (Eq : Set (Poly d)))
          = ((T.image toC : Finset (Point d)) : Set (Point d)) := by
    intro T hT
    obtain ⟨F, hFdeg, hFiso⟩ := hcore T hT
    have hIso : TrackA.IsolatedPoints F (T.image toC) := by
      intro y hy
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy
      exact hFiso x hxT
    obtain ⟨Eq, hEqdeg, hEqzero⟩ :=
      TrackA.poly_interpolation_isolation d L hL F hFdeg (T.image toC) hIso
    exact ⟨Eq, hEqdeg, hEqzero⟩
  choose eqs heqs using hPer
  let Eidx : ↥bs → Set (Poly d) :=
    fun i => ((eqs i.val i.property : Finset (Poly d)) : Set (Poly d))
  let Lidx : ↥bs → ℕ := fun _ => d * (L - 1) + 1
  have hDeg : ∀ i, ∀ f ∈ Eidx i, f.totalDegree ≤ Lidx i := by
    intro i f hf
    have h := (heqs i.val i.property).1 f
    simpa [Eidx, Lidx] using h (Finset.mem_coe.mp hf)
  obtain ⟨Funion, hFdeg, hFzero⟩ :=
    partition_union_isolation Eidx Lidx hDeg
  have hSum : ∑ _i : ↥bs, Lidx _i = bs.card * (d * (L - 1) + 1) := by
    simp only [Lidx, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_coe]
  refine ⟨Funion, ?_, ?_⟩
  · intro f hf
    have h := hFdeg f hf
    rwa [hSum] at h
  · rw [hFzero]
    have hEach : ∀ i : ↥bs, MvPolynomial.zeroLocus ℂ (Ideal.span (Eidx i))
        = toC '' (↑(i.val) : Set (Pt d)) := by
      intro i
      have h := (heqs i.val i.property).2
      rw [Finset.coe_image] at h
      simpa [Eidx] using h
    calc ⋃ i, MvPolynomial.zeroLocus ℂ (Ideal.span (Eidx i))
        = ⋃ i : ↥bs, toC '' (↑(i.val) : Set (Pt d)) := by
          apply Set.iUnion_congr
          intro i
          exact hEach i
      _ = toC '' ⋃ i : ↥bs, (↑(i.val) : Set (Pt d)) := by
          rw [Set.image_iUnion]
      _ = toC '' ((bs.biUnion id) : Set (Pt d)) := by
          congr 1
          ext x
          simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨⟨T, hT⟩, hx⟩
            exact ⟨T, hT, hx⟩
          · rintro ⟨T, hT, hx⟩
            exact ⟨⟨T, hT⟩, hx⟩
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionRemainder
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_remainder_leaf_mass (N m n s loss : ℝ) (hN : 0 < N)
    (hbatch : N * Real.exp (-s ^ ((1 : ℝ) / 3)) ≤ m)
    (hleaf : m * Real.exp (-loss) ≤ n)
    (hbudget : s ^ ((1 : ℝ) / 3) + loss < Real.sqrt s) :
    N * Real.exp (-Real.sqrt s) < n := by
  calc
    _ < N * Real.exp (-s ^ ((1 : ℝ) / 3) - loss) := by
      apply mul_lt_mul_of_pos_left _ hN
      exact Real.exp_lt_exp.mpr (by linarith)
    _ = (N * Real.exp (-s ^ ((1 : ℝ) / 3))) * Real.exp (-loss) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ m * Real.exp (-loss) := mul_le_mul_of_nonneg_right hbatch (Real.exp_nonneg _)
    _ ≤ n := hleaf
theorem partition_remainder_imbalance (R : Finset (Pt d)) (X : Piece d)
    (B θ threshold : ℝ) (hB : 0 ≤ B) (hs : 0 ≤ X.width) (hXR : X.pts ⊆ R)
    (hvan : ∀ x ∈ X.pts, ∀ i, MvPolynomial.eval (toC x) (X.path.cut i) = 0)
    (hproper : ∀ x ∈ X.pts, X.path.ProperAt (toC x))
    (hdegree : ∀ i, ((X.path.cut i).totalDegree : ℝ) ≤
      testDeg B X.width (X.path.time i + θ))
    (hmass : threshold ≤ (X.pts.card : ℝ))
    (hsaturated : ∀ T : Finset (Pt d), T ⊆ R →
      CoreIsolated T ⌊testDeg B X.width (1 / 2)⌋₊ → (T.card : ℝ) < threshold) :
    ∃ i : Fin d, 1 / 2 - θ ≤ |X.path.time i| := by
  classical
  by_contra hn
  have hsmall : ∀ i : Fin d, |X.path.time i| < 1 / 2 - θ := by
    intro i
    exact lt_of_not_ge (fun hi => hn ⟨i, hi⟩)
  have hdeg : ∀ i, (X.path.cut i).totalDegree ≤ ⌊testDeg B X.width (1 / 2)⌋₊ := by
    intro i
    apply (Nat.le_floor_iff (mul_nonneg hB (Real.exp_nonneg _))).mpr
    have htime : X.path.time i + θ ≤ 1 / 2 := by
      have ha := le_abs_self (X.path.time i)
      have hi := hsmall i
      linarith
    exact (hdegree i).trans (RankCore.testDeg_mono hB hs htime)
  have hcore := partition_completed_path_core X.pts X.path
    ⌊testDeg B X.width (1 / 2)⌋₊ hvan hproper hdeg
  have hbad := hsaturated X.pts hXR hcore
  linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionGrowth
noncomputable section
namespace DistinctDistances.TrackD
open Filter
open scoped BigOperators Classical Topology
noncomputable section
theorem partition_scaled_rpow_eventually (p q C ε : ℝ) (hpq : p < q) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, C * s ^ p < ε * s ^ q := by
  have ht : Tendsto (fun s : ℝ => C * s ^ (p - q)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < q - p by linarith)).const_mul C
  have hsmall := ht.eventually (eventually_lt_nhds hε)
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ)] with s hsmall hs
  rw [Real.rpow_sub hs, ← mul_div_assoc] at hsmall
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos hs q)).mp hsmall
theorem partition_growth_budgets_eventually (C θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧
      Real.sqrt s + C * s ^ ((1 : ℝ) / 10) ≤ θ * s ∧
      s ^ ((1 : ℝ) / 3) + C * s ^ ((1 : ℝ) / 10) < Real.sqrt s := by
  have hθhalf : 0 < θ / 2 := by positivity
  have h1 := partition_scaled_rpow_eventually ((1 : ℝ) / 2) 1 1 (θ / 2)
    (by norm_num) hθhalf
  have h2 := partition_scaled_rpow_eventually ((1 : ℝ) / 10) 1 C (θ / 2)
    (by norm_num) hθhalf
  have h3 := partition_scaled_rpow_eventually ((1 : ℝ) / 3) ((1 : ℝ) / 2) 1 (1 / 2)
    (by norm_num) (by norm_num)
  have h4 := partition_scaled_rpow_eventually ((1 : ℝ) / 10) ((1 : ℝ) / 2) C (1 / 2)
    (by norm_num) (by norm_num)
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (1 : ℝ)] with s h1 h2 h3 h4 hs
  simp only [one_mul, Real.rpow_one, ← Real.sqrt_eq_rpow] at h1 h2 h3 h4
  exact ⟨hs, by linarith, by linarith⟩
theorem partition_capture_error_eventually (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ s : ℝ in atTop, Real.exp (-7 * s ^ ((1 : ℝ) / 10) / 18) ≤ θ := by
  have ht := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have hb := ht.eventually (eventually_ge_atTop (-18 / 7 * Real.log θ))
  filter_upwards [hb] with s hs
  rw [← Real.exp_log hθ]
  apply Real.exp_le_exp.mpr
  linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionBoundary
noncomputable section
namespace DistinctDistances.TrackD
open Filter
open scoped BigOperators Classical Topology
noncomputable section
theorem partition_grid_after_half {G : ℕ} (hG : 0 < G) (grid : Fin G → ℝ)
    (η : ℝ) (hη : 0 < η) (hηsmall : η ≤ 1 / 2)
    (hfirst : grid ⟨0, hG⟩ = -1) (hlast : 1 ≤ grid ⟨G - 1, by omega⟩)
    (hmesh : ∀ k : Fin G, ∀ hk : k.val + 1 < G,
      grid ⟨k.val + 1, hk⟩ - grid k ≤ η) :
    ∃ k : Fin G, -1 / 2 ≤ grid k ∧ grid k < -1 / 2 + η := by
  let last : Fin G := ⟨G - 1, by omega⟩
  let t : Fin 1 → ℝ := fun _ => grid last
  let b : ℝ := -1 / 2 - η
  have hp : OnPlateau t 0 (4 * η) b := by
    intro i
    constructor
    · intro hi; omega
    · intro hi
      dsimp [t, b]
      linarith
  have hm : ∀ k : Fin G, ∀ hk : k.val + 1 < G,
      grid ⟨k.val + 1, hk⟩ - grid k ≤ 4 * η / 4 := by
    intro k hk
    have h := hmesh k hk
    linarith
  rcases partition_grid_interior hG grid (4 * η) (by positivity) hm t
      (fun i => ⟨last, rfl⟩) 0 (by norm_num) b hp with hlow | ⟨k, hl, hu, hplateau⟩
  · rw [hfirst] at hlow
    dsimp [b] at hlow
    linarith
  · refine ⟨k, ?_, ?_⟩ <;> dsimp [b] at hl hu <;> linarith
theorem partition_boundary_mass_ratio (N n c v w θ : ℝ) (hn : 0 ≤ n)
    (hsize : N * Real.exp (-w) ≤ n) (hcapture : c ≤ N * Real.exp (-v))
    (hratio : Real.exp (w - v) ≤ θ) : c ≤ θ * n := by
  have h := mul_le_mul_of_nonneg_right hsize (Real.exp_nonneg (w - v))
  have heq : N * Real.exp (-w) * Real.exp (w - v) = N * Real.exp (-v) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq] at h
  calc
    c ≤ n * Real.exp (w - v) := hcapture.trans h
    _ ≤ n * θ := mul_le_mul_of_nonneg_left hratio hn
    _ = θ * n := mul_comm _ _
theorem partition_inherited_boundary_eventually (C θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ s : ℝ in atTop,
      Real.exp (-Real.sqrt (2 * s) + Real.sqrt s + C * s ^ ((1 : ℝ) / 10)) ≤ θ := by
  have htwo : 1 < Real.sqrt 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnonneg := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  let c : ℝ := (Real.sqrt 2 - 1) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hslow := partition_scaled_rpow_eventually ((1 : ℝ) / 10) ((1 : ℝ) / 2) C c
    (by norm_num) hc
  have hlim := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlarge := hlim.eventually (eventually_ge_atTop (-Real.log θ / c))
  filter_upwards [hslow, hlarge] with s hslow hlarge
  rw [← Real.sqrt_eq_rpow] at hslow hlarge
  have hlog := (div_le_iff₀ hc).mp hlarge
  rw [← Real.exp_log hθ]
  apply Real.exp_le_exp.mpr
  calc
    _ = -Real.sqrt 2 * Real.sqrt s + Real.sqrt s + C * s ^ ((1 : ℝ) / 10) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ ≤ -Real.sqrt 2 * Real.sqrt s + Real.sqrt s + c * Real.sqrt s := by linarith
    _ = -c * Real.sqrt s := by dsimp [c]; ring
    _ ≤ Real.log θ := by linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionWidthControls
noncomputable section
namespace DistinctDistances.TrackD
open Filter
open scoped BigOperators Classical Topology
noncomputable section
structure PartitionWidthControls (d G : ℕ) (θ ξ K s : ℝ)
    (a : Fin (G * d) → ℝ) : Prop where
  width : 1 ≤ s
  positive : 0 < s ^ ((1 : ℝ) / 10)
  weights : ∀ i, s ^ ((1 : ℝ) / 10) ≤ a i
  tail : ∀ i, (∑ k ∈ Finset.univ.filter (fun k : Fin (G * d) => i < k), a k) ≤ a i / 9
  total : (∑ i, a i) ≤ (10 : ℝ) ^ (G * d) * s ^ ((1 : ℝ) / 10)
  size : Real.sqrt s + partitionEventTail a 0 ≤ θ * s
  remainder : s ^ ((1 : ℝ) / 3) + partitionEventTail a 0 < Real.sqrt s
  capture : Real.exp (-7 * s ^ ((1 : ℝ) / 10) / 18) ≤ θ
  boundary : Real.exp (-Real.sqrt (2 * s) + Real.sqrt s + partitionEventTail a 0) ≤ θ
  multiplier : Real.log K < ξ / 4 * s
theorem partition_width_controls (d G : ℕ) (θ ξ K : ℝ) (hθ : 0 < θ) (hξ : 0 < ξ) :
    ∃ s₁ : ℝ, 1 ≤ s₁ ∧ ∀ s ≥ s₁, ∃ a : Fin (G * d) → ℝ,
      PartitionWidthControls d G θ ξ K s a := by
  let C : ℝ := (10 : ℝ) ^ (G * d)
  have hgrowth := partition_growth_budgets_eventually C θ hθ
  have hbound := partition_inherited_boundary_eventually C θ hθ
  have hcap := partition_capture_error_eventually θ hθ
  have hmult := partition_scaled_rpow_eventually 0 1 (Real.log K) (ξ / 4)
    (by norm_num) (by positivity)
  have hall : ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧
      Real.sqrt s + C * s ^ ((1 : ℝ) / 10) ≤ θ * s ∧
      s ^ ((1 : ℝ) / 3) + C * s ^ ((1 : ℝ) / 10) < Real.sqrt s ∧
      Real.exp (-7 * s ^ ((1 : ℝ) / 10) / 18) ≤ θ ∧
      Real.exp (-Real.sqrt (2 * s) + Real.sqrt s + C * s ^ ((1 : ℝ) / 10)) ≤ θ ∧
      Real.log K < ξ / 4 * s := by
    filter_upwards [hgrowth, hbound, hcap, hmult] with s hg hb hc hm
    simp only [Real.rpow_zero, mul_one, Real.rpow_one] at hm
    exact ⟨hg.1, hg.2.1, hg.2.2, hc, hb, hm⟩
  obtain ⟨S, hS⟩ := eventually_atTop.mp hall
  refine ⟨max S 1, le_max_right _ _, ?_⟩
  intro s hs
  obtain ⟨hsone, hsize, hrem, hcap, hboundary, hmult⟩ := hS s ((le_max_left _ _).trans hs)
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hsone
  have hupos : 0 < s ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hspos _
  obtain ⟨a, ha, htail, htotal⟩ := partition_threshold_hierarchy (G * d) (s ^ ((1 : ℝ) / 10)) hupos
  have htail0 : partitionEventTail a 0 ≤ C * s ^ ((1 : ℝ) / 10) := by
    simpa [partitionEventTail, C, mul_comm] using htotal
  refine ⟨a, ⟨hsone, hupos, ha, htail, ?_, ?_, ?_, hcap, ?_, hmult⟩⟩
  · simpa [C, mul_comm] using htotal
  · linarith
  · linarith
  · exact (Real.exp_le_exp.mpr (by linarith :
        -Real.sqrt (2 * s) + Real.sqrt s + partitionEventTail a 0 ≤
          -Real.sqrt (2 * s) + Real.sqrt s + C * s ^ ((1 : ℝ) / 10))).trans hboundary
theorem partition_event_error_bound {K : ℕ} (a : Fin K → ℝ) (u : ℝ)
    (ha : ∀ i, u ≤ a i) :
    partitionEventTail (fun i => Real.exp (-a i / 2)) 0 ≤ (K : ℝ) * Real.exp (-u / 2) := by
  simp only [partitionEventTail, Nat.zero_le, Finset.filter_true]
  calc
    (∑ i : Fin K, Real.exp (-a i / 2)) ≤ ∑ i : Fin K, Real.exp (-u / 2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Real.exp_le_exp.mpr (by have h := ha i; linarith)
    _ = (K : ℝ) * Real.exp (-u / 2) := by simp
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionCarryover
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_interpolation_degree_le (d L : ℕ) (hL : 1 ≤ L) :
    d * (L - 1) + 1 ≤ (d + 1) * L := by
  have hsub : L - 1 + 1 = L := Nat.sub_add_cancel hL
  have hprod : d * (L - 1) + d = d * L := by
    simpa only [Nat.mul_add, mul_one] using congrArg (fun n => d * n) hsub
  simp only [Nat.add_mul, one_mul]
  omega
theorem partition_degree_carryover (B s θ C batches L D : ℝ)
    (hB : 0 ≤ B) (hC : 0 < C) (hL : 0 ≤ L)
    (hbatch : batches ≤ Real.exp (Real.sqrt s))
    (hdegree : L ≤ testDeg B s (1 / 2)) (hD : D ≤ batches * C * L)
    (hgap : Real.sqrt s + Real.log C ≤ θ * s / 2) :
    D ≤ testDeg B (s / 2) (1 + θ) := by
  calc
    D ≤ batches * C * L := hD
    _ ≤ Real.exp (Real.sqrt s) * C * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbatch hC.le) hL
    _ ≤ Real.exp (Real.sqrt s) * C * testDeg B s (1 / 2) :=
      mul_le_mul_of_nonneg_left hdegree (mul_nonneg (Real.exp_nonneg _) hC.le)
    _ = B * Real.exp (s / 2 + Real.sqrt s + Real.log C) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hC]
      unfold testDeg
      rw [show (1 / 2 : ℝ) * s = s / 2 by ring]
      ring
    _ ≤ testDeg B (s / 2) (1 + θ) := by
      unfold testDeg
      apply mul_le_mul_of_nonneg_left _ hB
      apply Real.exp_le_exp.mpr
      nlinarith
theorem partition_core_energy (N B δ L t θ : ℝ)
    (hN : 0 ≤ N) (hB : 0 < B) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hdegree : L ≤ B * Real.exp (3 * t)) (hsmall : δ * Real.exp (6 * t) ≤ θ) :
    δ * N / B ^ 2 * L ^ 2 ≤ θ * N := by
  have hden : 0 ≤ δ * N / B ^ 2 := by positivity
  calc
    _ ≤ δ * N / B ^ 2 * (B * Real.exp (3 * t)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hden
      exact pow_le_pow_left₀ hL hdegree 2
    _ = δ * N * Real.exp (6 * t) := by
      have hpow : Real.exp (3 * t) ^ 2 = Real.exp (6 * t) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [mul_pow, hpow]
      field_simp
    _ ≤ θ * N := by nlinarith
theorem partition_window_batch_count (N n s : ℝ) (b : ℕ) (hN : 0 < N)
    (hmass : N * Real.exp (-Real.sqrt s) * b ≤ n) (hn : n ≤ N) :
    (b : ℝ) ≤ Real.exp (Real.sqrt s) := by
  have h := mul_le_mul_of_nonneg_right (hmass.trans hn) (Real.exp_nonneg (Real.sqrt s))
  have hcancel : N * Real.exp (-Real.sqrt s) * b * Real.exp (Real.sqrt s) = N * b := by
    rw [Real.exp_neg]
    field_simp
  rw [hcancel] at h
  exact (mul_le_mul_iff_right₀ hN).mp (by simpa only [mul_comm N] using h)
theorem partition_next_entry_degree (P U : Finset (Pt d)) (b L : ℕ) (s θ : ℝ)
    (hUP : U ⊆ P) (hN : 0 < cfgN P) (hL : 1 ≤ L)
    (hmass : cfgN P * Real.exp (-Real.sqrt s) * b ≤ U.card)
    (hdegree : (L : ℝ) ≤ testDeg (cfgB P) s (1 / 2))
    (hgap : Real.sqrt s + Real.log (d + 1 : ℝ) ≤ θ * s / 2) :
    (b * (d * (L - 1) + 1) : ℕ) ≤ testDeg (cfgB P) (s / 2) (1 + θ) := by
  have hn : (U.card : ℝ) ≤ cfgN P := by
    unfold cfgN
    exact_mod_cast Finset.card_le_card hUP
  have hcount := partition_window_batch_count (cfgN P) (U.card : ℝ) s b hN hmass hn
  have hinterp : ((d * (L - 1) + 1 : ℕ) : ℝ) ≤ (d + 1 : ℝ) * L := by
    exact_mod_cast partition_interpolation_degree_le d L hL
  apply partition_degree_carryover (cfgB P) s θ (d + 1) b L
    ((b * (d * (L - 1) + 1) : ℕ) : ℝ)
    (by unfold cfgB; positivity) (by positivity) (Nat.cast_nonneg L) hcount hdegree
    (by
      push_cast
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, mul_assoc] using
        mul_le_mul_of_nonneg_left hinterp (Nat.cast_nonneg b)) hgap
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionUniformWindows
noncomputable section
namespace DistinctDistances.TrackD
open Filter
open scoped BigOperators Classical Topology
noncomputable section
theorem partition_uniform_window_parameters (d : ℕ) (θ ξ K : ℝ)
    (hθ : 0 < θ) (hξ : 0 < ξ) :
    ∃ G : ℕ, ∃ hG : 0 < G, ∃ grid : Fin G → ℝ, ∃ s₁ : ℝ,
      1 ≤ s₁ ∧ StrictMono grid ∧ grid ⟨0, hG⟩ = -1 ∧
      1 + θ / 2 ≤ grid ⟨G - 1, by omega⟩ ∧
      grid ⟨G - 1, by omega⟩ ≤ 1 + θ ∧
      (∀ k : Fin G, ∀ hk : k.val + 1 < G,
        grid ⟨k.val + 1, hk⟩ - grid k ≤ min (θ / 8) (ξ / 4)) ∧
      ∀ s ≥ s₁, ∃ a : Fin (G * d) → ℝ,
        PartitionWidthControls d G θ ξ K s a ∧
        Real.sqrt s + Real.log (d + 1 : ℝ) ≤ θ * s / 4 ∧
        Real.log K ≤ ξ / 4 * (s / 2) := by
  obtain ⟨G, hG, grid, hmono, hfirst, hlast, hupper, hmesh⟩ :=
    partition_fixed_grid θ ξ hθ hξ
  obtain ⟨S, hSone, hcontrols⟩ := partition_width_controls d G θ ξ K hθ hξ
  have hroot := partition_scaled_rpow_eventually ((1 : ℝ) / 2) 1 1 (θ / 8)
    (by norm_num) (by positivity)
  have hconstant := partition_scaled_rpow_eventually 0 1 (Real.log (d + 1 : ℝ)) (θ / 8)
    (by norm_num) (by positivity)
  have hmult := partition_scaled_rpow_eventually 0 1 (Real.log K) (ξ / 8)
    (by norm_num) (by positivity)
  have hevent : ∀ᶠ s : ℝ in atTop,
      Real.sqrt s + Real.log (d + 1 : ℝ) ≤ θ * s / 4 ∧
        Real.log K ≤ ξ / 4 * (s / 2) := by
    filter_upwards [hroot, hconstant, hmult] with s hr hc hm
    simp only [one_mul, Real.rpow_one, Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow] at hr hc hm
    constructor <;> nlinarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  refine ⟨G, hG, grid, max S T, hSone.trans (le_max_left _ _),
    hmono, hfirst, hlast, hupper, hmesh, ?_⟩
  intro s hs
  obtain ⟨a, ha⟩ := hcontrols s ((le_max_left _ _).trans hs)
  exact ⟨a, ha, hT s ((le_max_right _ _).trans hs)⟩
theorem partition_final_core_degree (B s t θ L : ℝ) (hB : 0 ≤ B)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hstop : s ≤ 2 * t) (hθ : θ ≤ 1 / 2)
    (hdegree : L ≤ testDeg B s (1 + θ / 2)) :
    L ≤ B * Real.exp (3 * t) := by
  apply hdegree.trans
  unfold testDeg
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_right
    (show 1 + θ / 2 ≤ (3 : ℝ) / 2 by linarith) hs
  nlinarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionWindowSplit
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
structure PartitionGreedyWindow (U : Finset (Pt d)) (Dlow Dhigh : ℕ) (m : ℝ) where
  first : Finset (Finset (Pt d))
  second : Finset (Finset (Pt d))
  middle : Finset (Pt d)
  next : Finset (Pt d)
  remainder : Finset (Pt d)
  middle_eq : middle = U \ first.biUnion id
  next_eq : next = second.biUnion id
  remainder_eq : remainder = middle \ second.biUnion id
  first_good : ∀ T ∈ first, T ⊆ U ∧ m ≤ (T.card : ℝ) ∧
    ∃ g : Poly d, g ≠ 0 ∧ g.totalDegree ≤ Dlow ∧
      ∀ x ∈ T, MvPolynomial.eval (toC x) g = 0
  second_good : ∀ T ∈ second, T ⊆ middle ∧ m ≤ (T.card : ℝ) ∧ CoreIsolated T Dhigh
  first_disjoint : (first : Set (Finset (Pt d))).PairwiseDisjoint id
  second_disjoint : (second : Set (Finset (Pt d))).PairwiseDisjoint id
  next_subset : next ⊆ middle
  remainder_subset : remainder ⊆ middle
  middle_subset : middle ⊆ U
  first_middle_disjoint : ∀ T ∈ first, Disjoint T middle
  next_remainder_disjoint : Disjoint next remainder
  first_count : m * first.card ≤ U.card
  second_count : m * second.card ≤ U.card
  low_saturated : ∀ g : Poly d, g ≠ 0 → g.totalDegree ≤ Dlow →
    ((next.filter (fun x => MvPolynomial.eval (toC x) g = 0)).card : ℝ) < m
  high_saturated : ∀ T : Finset (Pt d), T ⊆ remainder → CoreIsolated T Dhigh → (T.card : ℝ) < m
  mass : (∑ T ∈ first, (T.card : ℝ)) + next.card + remainder.card = U.card
theorem partition_two_greedy_operations (U : Finset (Pt d)) (Dlow Dhigh : ℕ)
    (m : ℝ) (hm : 0 < m) : Nonempty (PartitionGreedyWindow U Dlow Dhigh m) := by
  classical
  letI : DecidableEq (Pt d) := fun x y => Classical.propDecidable (x = y)
  let firstOK : Finset (Pt d) → Prop := fun T =>
    m ≤ (T.card : ℝ) ∧ ∃ g : Poly d, g ≠ 0 ∧ g.totalDegree ≤ Dlow ∧
      ∀ x ∈ T, MvPolynomial.eval (toC x) g = 0
  obtain ⟨first, hfirst, hfirstDisj, hfirstSat, hfirstCount⟩ :=
    partition_greedy_batches U firstOK m hm (fun T hT => hT.1)
  let middle := U \ first.biUnion id
  let secondOK : Finset (Pt d) → Prop := fun T => m ≤ (T.card : ℝ) ∧ CoreIsolated T Dhigh
  obtain ⟨second, hsecond, hsecondDisj, hsecondSat, hsecondCount⟩ :=
    partition_greedy_batches middle secondOK m hm (fun T hT => hT.1)
  let next := second.biUnion id
  let remainder := middle \ second.biUnion id
  have hmiddleSub : middle ⊆ U := Finset.sdiff_subset
  have hnextSub : next ⊆ middle := Finset.biUnion_subset.mpr (fun T hT => (hsecond T hT).1)
  have hremSub : remainder ⊆ middle := Finset.sdiff_subset
  have hcover1 := partition_greedy_residual U first (fun T hT => (hfirst T hT).1) hfirstDisj
  have hcover2 := partition_greedy_residual middle second (fun T hT => (hsecond T hT).1) hsecondDisj
  refine ⟨⟨first, second, middle, next, remainder, ?_, ?_, ?_,
    (fun T hT => ⟨(hfirst T hT).1, (hfirst T hT).2⟩),
    (fun T hT => ⟨(hsecond T hT).1, (hsecond T hT).2⟩), hfirstDisj, hsecondDisj,
    hnextSub, hremSub, hmiddleSub, ?_, ?_, hfirstCount, ?_, ?_, ?_, ?_⟩⟩
  · ext x; simp [middle]
  · ext x; simp [next]
  · ext x; simp [remainder]
  · intro T hT
    exact hcover1.2.1 T hT
  · apply Finset.disjoint_left.mpr
    intro x hxN hxR
    exact (Finset.mem_sdiff.mp hxR).2 hxN
  · exact hsecondCount.trans (by exact_mod_cast Finset.card_le_card hmiddleSub)
  · intro g hg hdegree
    have hmidSat : ((middle.filter (fun x => MvPolynomial.eval (toC x) g = 0)).card : ℝ) < m := by
      by_contra hn
      let T := middle.filter (fun x => MvPolynomial.eval (toC x) g = 0)
      apply hfirstSat T
      · intro x hx
        exact (Finset.mem_filter.mp hx).1
      · refine ⟨le_of_not_gt hn, g, hg, hdegree, ?_⟩
        intro x hx
        exact (Finset.mem_filter.mp hx).2
    have hzeros : next.filter (fun x => MvPolynomial.eval (toC x) g = 0) ⊆
        middle.filter (fun x => MvPolynomial.eval (toC x) g = 0) := by
      intro x hx
      obtain ⟨hxN, hxg⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hnextSub hxN, hxg⟩
    exact (show ((next.filter (fun x => MvPolynomial.eval (toC x) g = 0)).card : ℝ) ≤
      (middle.filter (fun x => MvPolynomial.eval (toC x) g = 0)).card by
        exact_mod_cast Finset.card_le_card hzeros).trans_lt hmidSat
  · intro T hT hcore
    by_contra hn
    exact hsecondSat T hT ⟨le_of_not_gt hn, hcore⟩
  · have hsum1 : (∑ T ∈ first, (T.card : ℝ)) + (middle.card : ℝ) = U.card := hcover1.2.2.1
    have hsum2 : (∑ T ∈ second, (T.card : ℝ)) + (remainder.card : ℝ) = middle.card := hcover2.2.2.1
    have hnextCard : (next.card : ℝ) = ∑ T ∈ second, (T.card : ℝ) := by
      norm_cast
      exact Finset.card_biUnion hsecondDisj
    rw [hnextCard]
    linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionBatchJoin
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
structure PartitionBatchPieces (P : Finset (Pt d)) (θ ξ K s ε : ℝ) (T : Finset (Pt d)) where
  pieces : Finset (Piece d)
  good : ∀ X ∈ pieces, PieceGood P θ ξ K X ∧ X.width = s ∧ X.pts ⊆ T
  nonempty : ∀ X ∈ pieces, X.pts.Nonempty
  disjoint : (pieces : Set (Piece d)).PairwiseDisjoint Piece.pts
  discard : (T.card : ℝ) - ∑ X ∈ pieces, (X.pts.card : ℝ) ≤ ε * T.card
theorem partition_join_piece_batches (P U V : Finset (Pt d)) (θ ξ K s ε small : ℝ)
    (hε : 0 ≤ ε) (parents : Finset (Finset (Pt d)))
    (hparentSubset : ∀ T ∈ parents, T ⊆ U)
    (hparents : (parents : Set (Finset (Pt d))).PairwiseDisjoint id)
    (hVdisj : ∀ T ∈ parents, Disjoint T V)
    (hmissing : (U.card : ℝ) - V.card - (∑ T ∈ parents, (T.card : ℝ)) ≤ small)
    (hregularize : ∀ T ∈ parents, Nonempty (PartitionBatchPieces P θ ξ K s ε T)) :
    ∃ pl : Finset (Piece d),
      (∀ X ∈ pl, PieceGood P θ ξ K X ∧ X.width = s ∧ X.pts ⊆ U) ∧
      (pl : Set (Piece d)).PairwiseDisjoint Piece.pts ∧
      (∀ X ∈ pl, Disjoint X.pts V) ∧
      (U.card : ℝ) - V.card - (∑ X ∈ pl, (X.pts.card : ℝ)) ≤ ε * U.card + small := by
  classical
  let batches : ∀ T : parents, PartitionBatchPieces P θ ξ K s ε T.val :=
    fun T => Classical.choice (hregularize T.val T.property)
  let children : Finset (Pt d) → Finset (Piece d) := fun T =>
    if hT : T ∈ parents then (batches ⟨T, hT⟩).pieces else ∅
  have hc (T : Finset (Pt d)) (hT : T ∈ parents) :
      children T = (batches ⟨T, hT⟩).pieces := by simp [children, hT]
  have hsub : ∀ T ∈ parents, ∀ X ∈ children T, X.pts ⊆ T := by
    intro T hT X hX
    rw [hc T hT] at hX
    exact ((batches ⟨T, hT⟩).good X hX).2.2
  have hne : ∀ T ∈ parents, ∀ X ∈ children T, X.pts.Nonempty := by
    intro T hT X hX
    rw [hc T hT] at hX
    exact (batches ⟨T, hT⟩).nonempty X hX
  have hdisj : ∀ T ∈ parents, (children T : Set (Piece d)).PairwiseDisjoint Piece.pts := by
    intro T hT
    rw [hc T hT]
    exact (batches ⟨T, hT⟩).disjoint
  have hj := partition_forest_join parents id children Piece.pts hparents hsub hne hdisj
  refine ⟨parents.biUnion children, ?_, hj.1, ?_, ?_⟩
  · intro X hX
    obtain ⟨T, hT, hXT⟩ := Finset.mem_biUnion.mp hX
    have hgood := (batches ⟨T, hT⟩).good X (by rwa [← hc T hT])
    exact ⟨hgood.1, hgood.2.1, hgood.2.2.trans (hparentSubset T hT)⟩
  · intro X hX
    obtain ⟨T, hT, hXT⟩ := Finset.mem_biUnion.mp hX
    apply Finset.disjoint_left.mpr
    intro x hxX hxV
    exact Finset.disjoint_left.mp (hVdisj T hT) (hsub T hT X hXT hxX) hxV
  · rw [hj.2]
    have htotal : (∑ T ∈ parents, (T.card : ℝ)) ≤ U.card := by
      have heq : (∑ T ∈ parents, (T.card : ℝ)) = ((parents.biUnion id).card : ℝ) := by
        norm_cast
        exact (Finset.card_biUnion hparents).symm
      rw [heq]
      exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr hparentSubset)
    have hcost : ∀ T ∈ parents,
        (T.card : ℝ) - ∑ X ∈ children T, (X.pts.card : ℝ) ≤ ε * T.card := by
      intro T hT
      rw [hc T hT]
      exact (batches ⟨T, hT⟩).discard
    have hsum := Finset.sum_le_sum hcost
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have htotalCost := mul_le_mul_of_nonneg_left htotal hε
    linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionWindowEmit
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_emit_window (P U : Finset (Pt d)) (Dlow Dhigh : ℕ)
    (m θ ξ K s ε small : ℝ) (hε : 0 ≤ ε) (hsmall : 0 < small)
    (W : PartitionGreedyWindow U Dlow Dhigh m)
    (hfirst : ∀ T ∈ W.first, Nonempty (PartitionBatchPieces P θ ξ K s ε T))
    (hrem : small ≤ (W.remainder.card : ℝ) →
      Nonempty (PartitionBatchPieces P θ ξ K s ε W.remainder)) :
    ∃ pl : Finset (Piece d),
      (∀ X ∈ pl, PieceGood P θ ξ K X ∧ X.width = s ∧ X.pts ⊆ U) ∧
      (pl : Set (Piece d)).PairwiseDisjoint Piece.pts ∧
      (∀ X ∈ pl, Disjoint X.pts W.next) ∧
      (U.card : ℝ) - W.next.card - (∑ X ∈ pl, (X.pts.card : ℝ)) ≤ ε * U.card + small := by
  classical
  have hfirstNext : ∀ T ∈ W.first, Disjoint T W.next := by
    intro T hT
    apply Finset.disjoint_left.mpr
    intro x hxT hxN
    exact Finset.disjoint_left.mp (W.first_middle_disjoint T hT) hxT (W.next_subset hxN)
  by_cases hlarge : small ≤ (W.remainder.card : ℝ)
  · have hRne : W.remainder.Nonempty := by
      apply Finset.card_pos.mp
      exact_mod_cast lt_of_lt_of_le hsmall hlarge
    have hRnot : W.remainder ∉ W.first := by
      intro hR
      obtain ⟨x, hx⟩ := hRne
      exact Finset.disjoint_left.mp (W.first_middle_disjoint _ hR) hx (W.remainder_subset hx)
    have hfirstR : ∀ T ∈ W.first, Disjoint T W.remainder := by
      intro T hT
      apply Finset.disjoint_left.mpr
      intro x hxT hxR
      exact Finset.disjoint_left.mp (W.first_middle_disjoint T hT) hxT (W.remainder_subset hxR)
    let parents := insert W.remainder W.first
    have hpdisj : (parents : Set (Finset (Pt d))).PairwiseDisjoint id := by
      dsimp [parents]
      rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨W.first_disjoint, fun T hT hne => (hfirstR T hT).symm⟩
    have hpsub : ∀ T ∈ parents, T ⊆ U := by
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact W.remainder_subset.trans W.middle_subset
      · exact (W.first_good T hT).1
    have hpnext : ∀ T ∈ parents, Disjoint T W.next := by
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact W.next_remainder_disjoint.symm
      · exact hfirstNext T hT
    have hmissing : (U.card : ℝ) - W.next.card - (∑ T ∈ parents, (T.card : ℝ)) ≤ small := by
      dsimp [parents]
      rw [Finset.sum_insert hRnot]
      have hmass := W.mass
      linarith
    apply partition_join_piece_batches P U W.next θ ξ K s ε small hε parents
      hpsub hpdisj hpnext hmissing
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact hrem hlarge
    · exact hfirst T hT
  · have hmissing : (U.card : ℝ) - W.next.card - (∑ T ∈ W.first, (T.card : ℝ)) ≤ small := by
      have hRsmall := (lt_of_not_ge hlarge).le
      have hmass := W.mass
      linarith
    exact partition_join_piece_batches P U W.next θ ξ K s ε small hε W.first
      (fun T hT => (W.first_good T hT).1) W.first_disjoint hfirstNext hmissing hfirst
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionSingleWindow
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_single_window (P U : Finset (Pt d)) (Dlow Dhigh : ℕ)
    (hDhigh : 1 ≤ Dhigh) (m θ ξ K s ε small : ℝ) (hm : 0 < m)
    (hε : 0 ≤ ε) (hsmall : 0 < small)
    (hfirst : ∀ T : Finset (Pt d), T ⊆ U → m ≤ (T.card : ℝ) →
      ∀ g : Poly d, g ≠ 0 → g.totalDegree ≤ Dlow →
      (∀ x ∈ T, MvPolynomial.eval (toC x) g = 0) →
      Nonempty (PartitionBatchPieces P θ ξ K s ε T))
    (hrem : ∀ R : Finset (Pt d), R ⊆ U → small ≤ (R.card : ℝ) →
      (∀ T : Finset (Pt d), T ⊆ R → CoreIsolated T Dhigh → (T.card : ℝ) < m) →
      Nonempty (PartitionBatchPieces P θ ξ K s ε R)) :
    ∃ (V : Finset (Pt d)) (E : Set (Poly d)) (b : ℕ) (pl : Finset (Piece d)),
      V ⊆ U ∧ m * b ≤ U.card ∧
      (∀ f ∈ E, f.totalDegree ≤ b * (d * (Dhigh - 1) + 1)) ∧
      MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' (V : Set (Pt d)) ∧
      (∀ g : Poly d, g ≠ 0 → g.totalDegree ≤ Dlow →
        ((V.filter (fun x => MvPolynomial.eval (toC x) g = 0)).card : ℝ) < m) ∧
      (∀ X ∈ pl, PieceGood P θ ξ K X ∧ X.width = s ∧ X.pts ⊆ U) ∧
      (pl : Set (Piece d)).PairwiseDisjoint Piece.pts ∧
      (∀ X ∈ pl, Disjoint X.pts V) ∧
      (U.card : ℝ) - V.card - (∑ X ∈ pl, (X.pts.card : ℝ)) ≤ ε * U.card + small := by
  classical
  obtain ⟨W⟩ := partition_two_greedy_operations U Dlow Dhigh m hm
  have hfirstW : ∀ T ∈ W.first, Nonempty (PartitionBatchPieces P θ ξ K s ε T) := by
    intro T hT
    obtain ⟨hTU, hmass, g, hg, hdegree, hzero⟩ := W.first_good T hT
    exact hfirst T hTU hmass g hg hdegree hzero
  have hremW : small ≤ (W.remainder.card : ℝ) →
      Nonempty (PartitionBatchPieces P θ ξ K s ε W.remainder) := by
    intro hsize
    exact hrem W.remainder (W.remainder_subset.trans W.middle_subset) hsize W.high_saturated
  obtain ⟨pl, hgood, hdisj, hnextDisj, hmass⟩ :=
    partition_emit_window P U Dlow Dhigh m θ ξ K s ε small hε hsmall W hfirstW hremW
  obtain ⟨E, hE, hzero⟩ := partition_interpolated_batch_union W.second Dhigh hDhigh
    (fun T hT => (W.second_good T hT).2.2)
  have hzeroNext : MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' (W.next : Set (Pt d)) := by
    rw [W.next_eq]
    exact hzero
  exact ⟨W.next, E, W.second.card, pl, W.next_subset.trans W.middle_subset, W.second_count,
    hE, hzeroNext, W.low_saturated, hgood, hdisj, hnextDisj, hmass⟩
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionBatchFromTree
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
theorem partition_batch_from_tree (P U T : Finset (Pt d)) (hUP : U ⊆ P) (hTU : T ⊆ U)
    (θ ξ K s u ε v : ℝ) (hθ : 0 < θ) (hξ : 0 < ξ) (hK : 1 ≤ K) (hs : 0 ≤ s)
    (hu : 0 < u) (hdyadic : ∃ a : ℕ, s = Real.log (cfgB P) / 2 ^ a)
    (hG : 0 < G) (grid : Fin G → ℝ) (hgrid : StrictMono grid)
    (hfirst : grid ⟨0, hG⟩ = -1) (hlast : grid ⟨G - 1, by omega⟩ ≤ 1 + θ)
    (hmesh : ∀ k : Fin G, ∀ hk : k.val + 1 < G,
      grid ⟨k.val + 1, hk⟩ - grid k ≤ ξ / 4)
    (hlarge : Real.log K ≤ ξ / 4 * s)
    (L : Fin G → ℕ) (hL : ∀ k, L k = ⌊testDeg (cfgB P) s (grid k)⌋₊)
    (a : Fin (G * d) → ℝ) (ha : ∀ i, u ≤ a i)
    (htail : ∀ i, (∑ k ∈ Finset.univ.filter (fun k : Fin (G * d) => i < k), a k) ≤ a i / 9)
    (E : Set (Poly d)) (hdegree : ∀ f ∈ E, f.totalDegree ≤ L ⟨G - 1, by omega⟩)
    (hisolate : MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' (U : Set (Pt d)))
    (hbatch : cfgN P * Real.exp (-Real.sqrt s) ≤ T.card)
    (hsizeBudget : Real.sqrt s + partitionEventTail a 0 ≤ θ * s)
    (hsmall : Real.exp (-7 * u / 18) ≤ θ)
    (herror : partitionEventTail (fun i => Real.exp (-a i / 2)) 0 ≤ ε)
    (hratio : Real.exp (Real.sqrt s + partitionEventTail a 0 - v) ≤ θ)
    (π : CutPath d)
    (hboundary : ∀ b : ℝ, b + ξ / 4 ≤ grid ⟨0, hG⟩ → ∀ g : Poly d,
      (g.totalDegree : ℝ) ≤ K * testDeg (cfgB P) s b →
        ((π.captured 0 U g).card : ℝ) ≤ cfgN P * Real.exp (-v))
    (himbalance : ∀ X : Piece d,
      PartitionGridLeaf grid L ⟨0, hG⟩ π 0 T s X →
      (T.card : ℝ) * Real.exp (-partitionEventTail a 0) ≤ X.pts.card →
      PartitionGridTests grid L ⟨0, hG⟩ u X →
      ∃ i, 1 / 2 - θ ≤ |X.path.time i|) :
    Nonempty (PartitionBatchPieces P θ ξ K s ε T) := by
  classical
  obtain ⟨f⟩ := partition_grid_forest_exists grid hgrid L s u hu a ha htail ⟨0, hG⟩ T U hTU
    E hdegree hisolate π 0 (Nat.zero_le _)
    (fun x hx i hi => by omega)
    (fun x hx i hi => by omega)
    (fun i k hi => by omega)
    (fun i hi => by omega)
  refine ⟨⟨f.pieces, ?_, ?_, f.disjoint, ?_⟩⟩
  · intro X hX
    obtain ⟨hgeo, hmass, htests⟩ := f.leaf X hX
    have hmass' : (T.card : ℝ) * Real.exp (-partitionEventTail a 0) ≤ X.pts.card := by
      simpa using hmass
    have hN : 0 ≤ cfgN P := by unfold cfgN; positivity
    have hsize : cfgN P * Real.exp (-θ * s) ≤ X.pts.card :=
      partition_leaf_size_of_losses (cfgN P) (T.card : ℝ) (X.pts.card : ℝ)
        s (partitionEventTail a 0) θ hN hbatch hmass' hsizeBudget
    have hminimum : cfgN P * Real.exp (-(Real.sqrt s + partitionEventTail a 0)) ≤ X.pts.card := by
      have h := mul_le_mul_of_nonneg_right hbatch (Real.exp_nonneg (-partitionEventTail a 0))
      have heq : cfgN P * Real.exp (-Real.sqrt s) * Real.exp (-partitionEventTail a 0) =
          cfgN P * Real.exp (-(Real.sqrt s + partitionEventTail a 0)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [heq] at h
      exact h.trans hmass'
    have hlow : ∀ b : ℝ, b + ξ / 4 ≤ grid ⟨0, hG⟩ → ∀ g : Poly d,
        (g.totalDegree : ℝ) ≤ K * testDeg (cfgB P) s b →
          ((X.path.captured 0 X.pts g).card : ℝ) ≤ θ * X.pts.card := by
      intro b hb g hg
      have hcap : ((X.path.captured 0 X.pts g).card : ℝ) ≤ cfgN P * Real.exp (-v) := by
        rw [partition_prefix_captured_eq X.path π 0 (fun i hi => by omega)]
        have hsub := partition_capture_subset π 0 U X.pts (hgeo.subset.trans hTU) g
        exact (show ((π.captured 0 X.pts g).card : ℝ) ≤ (π.captured 0 U g).card by
          exact_mod_cast Finset.card_le_card hsub).trans (hboundary b hb g hg)
      simpa only [mul_comm θ] using partition_boundary_mass_ratio (cfgN P) (X.pts.card : ℝ)
        ((X.path.captured 0 X.pts g).card : ℝ) v (Real.sqrt s + partitionEventTail a 0) θ
        (by positivity) hminimum hcap hratio
    have hgood := partition_piece_good_of_grid P T (hTU.trans hUP) θ ξ K s u hθ hξ hK hs
      hdyadic hG grid hgrid hfirst hlast hmesh hlarge L hL π X hgeo hsize
      (himbalance X hgeo hmass' htests) htests hsmall hlow
    exact ⟨hgood, hgeo.width, hgeo.subset⟩
  · intro X hX
    exact (f.leaf X hX).1.nonempty
  · have hdiscard : (T.card : ℝ) - ∑ X ∈ f.pieces, (X.pts.card : ℝ) ≤
        T.card * partitionEventTail (fun i => Real.exp (-a i / 2)) 0 := by
      simpa using f.discard
    apply hdiscard.trans
    calc
      _ ≤ (T.card : ℝ) * ε := mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg T.card)
      _ = ε * T.card := mul_comm _ _
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionCertifiedWindow
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
structure PartitionWindowSetup (P U : Finset (Pt d)) (θ ξ K s ε : ℝ) where
  subset : U ⊆ P
  theta_pos : 0 < θ
  theta_small : θ ≤ 1 / 2
  xi_pos : 0 < ξ
  multiplier : 1 ≤ K
  mass_pos : 0 < cfgN P
  dyadic : ∃ a : ℕ, s = Real.log (cfgB P) / 2 ^ a
  gridSize : ℕ
  gridSize_pos : 0 < gridSize
  grid : Fin gridSize → ℝ
  grid_mono : StrictMono grid
  grid_first : grid ⟨0, gridSize_pos⟩ = -1
  grid_last_lower : 1 ≤ grid ⟨gridSize - 1, by omega⟩
  grid_last_upper : grid ⟨gridSize - 1, by omega⟩ ≤ 1 + θ
  grid_mesh : ∀ k : Fin gridSize, ∀ hk : k.val + 1 < gridSize,
    grid ⟨k.val + 1, hk⟩ - grid k ≤ min (θ / 8) (ξ / 4)
  weights : Fin (gridSize * d) → ℝ
  controls : PartitionWidthControls d gridSize θ ξ K s weights
  error : partitionEventTail (fun i => Real.exp (-weights i / 2)) 0 ≤ ε
  equations : Set (Poly d)
  degree : ∀ f ∈ equations,
    f.totalDegree ≤ ⌊testDeg (cfgB P) s (grid ⟨gridSize - 1, by omega⟩)⌋₊
  isolate : MvPolynomial.zeroLocus ℂ (Ideal.span equations) = toC '' (U : Set (Pt d))
  initial : CutPath d
  boundaryExponent : ℝ
  boundary_ratio : Real.exp (Real.sqrt s + partitionEventTail weights 0 - boundaryExponent) ≤ θ
  boundary : ∀ b : ℝ, b + ξ / 4 ≤ grid ⟨0, gridSize_pos⟩ → ∀ g : Poly d,
    (g.totalDegree : ℝ) ≤ K * testDeg (cfgB P) s b →
      ((initial.captured 0 U g).card : ℝ) ≤ cfgN P * Real.exp (-boundaryExponent)
theorem partition_window_callbacks (P U : Finset (Pt d)) (θ ξ K s ε : ℝ)
    (hd : 0 < d) (W : PartitionWindowSetup P U θ ξ K s ε) :
    (∀ T : Finset (Pt d), T ⊆ U → cfgN P * Real.exp (-Real.sqrt s) ≤ (T.card : ℝ) →
      ∀ g : Poly d, g ≠ 0 → g.totalDegree ≤ ⌊testDeg (cfgB P) s (-1 / 2)⌋₊ →
      (∀ x ∈ T, MvPolynomial.eval (toC x) g = 0) →
      Nonempty (PartitionBatchPieces P θ ξ K s ε T)) ∧
    (∀ R : Finset (Pt d), R ⊆ U → cfgN P * Real.exp (-s ^ ((1 : ℝ) / 3)) ≤ (R.card : ℝ) →
      (∀ T : Finset (Pt d), T ⊆ R → CoreIsolated T ⌊testDeg (cfgB P) s (1 / 2)⌋₊ →
        (T.card : ℝ) < cfgN P * Real.exp (-Real.sqrt s)) →
      Nonempty (PartitionBatchPieces P θ ξ K s ε R)) := by
  classical
  let L : Fin W.gridSize → ℕ := fun k => ⌊testDeg (cfgB P) s (W.grid k)⌋₊
  let u : ℝ := s ^ ((1 : ℝ) / 10)
  have hs : 0 ≤ s := (show (0 : ℝ) ≤ 1 by norm_num).trans W.controls.width
  have hB : 0 ≤ cfgB P := by unfold cfgB; positivity
  have hmesh : ∀ k : Fin W.gridSize, ∀ hk : k.val + 1 < W.gridSize,
      W.grid ⟨k.val + 1, hk⟩ - W.grid k ≤ ξ / 4 := by
    intro k hk
    exact (W.grid_mesh k hk).trans (min_le_right _ _)
  have hmeshTheta : ∀ k : Fin W.gridSize, ∀ hk : k.val + 1 < W.gridSize,
      W.grid ⟨k.val + 1, hk⟩ - W.grid k ≤ θ := by
    intro k hk
    have h := (W.grid_mesh k hk).trans (min_le_left _ _)
    linarith [W.theta_pos]
  have hbuild : ∀ T : Finset (Pt d), T ⊆ U →
      cfgN P * Real.exp (-Real.sqrt s) ≤ (T.card : ℝ) →
      (∀ X : Piece d,
        PartitionGridLeaf W.grid L ⟨0, W.gridSize_pos⟩ W.initial 0 T s X →
        (T.card : ℝ) * Real.exp (-partitionEventTail W.weights 0) ≤ X.pts.card →
        PartitionGridTests W.grid L ⟨0, W.gridSize_pos⟩ u X →
        ∃ i, 1 / 2 - θ ≤ |X.path.time i|) →
      Nonempty (PartitionBatchPieces P θ ξ K s ε T) := by
    intro T hTU hmass himbalance
    exact partition_batch_from_tree P U T W.subset hTU θ ξ K s u ε W.boundaryExponent
      W.theta_pos W.xi_pos W.multiplier hs W.controls.positive W.dyadic
      W.gridSize_pos W.grid W.grid_mono W.grid_first W.grid_last_upper hmesh
      W.controls.multiplier.le L (fun k => rfl) W.weights W.controls.weights W.controls.tail
      W.equations W.degree W.isolate hmass W.controls.size W.controls.capture
      W.error W.boundary_ratio W.initial W.boundary himbalance
  constructor
  · intro T hTU hmass g hg hdegree hvan
    apply hbuild T hTU hmass
    intro X hX hleaf htests
    obtain ⟨k, hk, hktime⟩ := partition_grid_after_half W.gridSize_pos W.grid θ W.theta_pos
      W.theta_small W.grid_first W.grid_last_lower hmeshTheta
    have hdeg : g.totalDegree ≤ L k := hdegree.trans
      (Nat.floor_le_floor (RankCore.testDeg_mono hB hs hk))
    exact partition_first_type_imbalance hd W.grid L ⟨0, W.gridSize_pos⟩ k
      (show (⟨0, W.gridSize_pos⟩ : Fin W.gridSize) ≤ k by change 0 ≤ k.val; omega)
      s u θ W.controls.positive W.initial T X hX htests g hg hdeg hvan hktime.le
  · intro R hRU hmass hsaturated
    have hloss : 0 ≤ partitionEventTail W.weights 0 :=
      partition_event_tail_nonneg W.weights
        (fun i => W.controls.positive.le.trans (W.controls.weights i)) 0
    have hbatch : cfgN P * Real.exp (-Real.sqrt s) ≤ (R.card : ℝ) := by
      apply le_trans _ hmass
      apply mul_le_mul_of_nonneg_left _ W.mass_pos.le
      apply Real.exp_le_exp.mpr
      linarith [W.controls.remainder]
    apply hbuild R hRU hbatch
    intro X hX hleaf htests
    have hlarge : cfgN P * Real.exp (-Real.sqrt s) ≤ (X.pts.card : ℝ) :=
      (partition_remainder_leaf_mass (cfgN P) (R.card : ℝ) (X.pts.card : ℝ) s
        (partitionEventTail W.weights 0) W.mass_pos hmass hleaf W.controls.remainder).le
    have hdegree : ∀ i, ((X.path.cut i).totalDegree : ℝ) ≤
        testDeg (cfgB P) X.width (X.path.time i + θ) := by
      intro i
      obtain ⟨k, hk, hdeg, ht⟩ := hX.newcuts i (Nat.zero_le _)
      have hdegR : ((X.path.cut i).totalDegree : ℝ) ≤ L k := by exact_mod_cast hdeg
      have hfloor : (L k : ℝ) ≤ testDeg (cfgB P) s (W.grid k) :=
        Nat.floor_le (mul_nonneg hB (Real.exp_nonneg _))
      rw [hX.width, ht]
      exact hdegR.trans (hfloor.trans (RankCore.testDeg_mono hB hs (by linarith [W.theta_pos])))
    apply partition_remainder_imbalance R X (cfgB P) θ
      (cfgN P * Real.exp (-Real.sqrt s)) hB (by rwa [hX.width]) hX.subset
      hX.vanish hX.proper hdegree hlarge
    simpa only [hX.width] using hsaturated
theorem partition_certified_window (P U : Finset (Pt d)) (θ ξ K s ε : ℝ)
    (hd : 0 < d) (W : PartitionWindowSetup P U θ ξ K s ε)
    (hdegree : 1 ≤ ⌊testDeg (cfgB P) s (1 / 2)⌋₊) :
    ∃ (V : Finset (Pt d)) (E : Set (Poly d)) (b : ℕ) (pl : Finset (Piece d)),
      V ⊆ U ∧ cfgN P * Real.exp (-Real.sqrt s) * b ≤ U.card ∧
      (∀ f ∈ E, f.totalDegree ≤ b * (d * (⌊testDeg (cfgB P) s (1 / 2)⌋₊ - 1) + 1)) ∧
      MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' (V : Set (Pt d)) ∧
      (∀ g : Poly d, g ≠ 0 → g.totalDegree ≤ ⌊testDeg (cfgB P) s (-1 / 2)⌋₊ →
        ((V.filter (fun x => MvPolynomial.eval (toC x) g = 0)).card : ℝ) <
          cfgN P * Real.exp (-Real.sqrt s)) ∧
      (∀ X ∈ pl, PieceGood P θ ξ K X ∧ X.width = s ∧ X.pts ⊆ U) ∧
      (pl : Set (Piece d)).PairwiseDisjoint Piece.pts ∧
      (∀ X ∈ pl, Disjoint X.pts V) ∧
      (U.card : ℝ) - V.card - (∑ X ∈ pl, (X.pts.card : ℝ)) ≤
        ε * U.card + cfgN P * Real.exp (-s ^ ((1 : ℝ) / 3)) := by
  obtain ⟨hfirst, hrem⟩ := partition_window_callbacks P U θ ξ K s ε hd W
  have hε : 0 ≤ ε := (partition_event_tail_nonneg
    (fun i => Real.exp (-W.weights i / 2)) (fun i => Real.exp_nonneg _) 0).trans W.error
  exact partition_single_window P U ⌊testDeg (cfgB P) s (-1 / 2)⌋₊
    ⌊testDeg (cfgB P) s (1 / 2)⌋₊ hdegree (cfgN P * Real.exp (-Real.sqrt s)) θ ξ K s ε
    (cfgN P * Real.exp (-s ^ ((1 : ℝ) / 3))) (mul_pos W.mass_pos (Real.exp_pos _))
    hε (mul_pos W.mass_pos (Real.exp_pos _)) hfirst hrem
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionNextBoundary
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_next_low_boundary (P V : Finset (Pt d)) (π : CutPath d)
    (ξ K s : ℝ) (hK : 1 ≤ K) (hs : 0 ≤ s)
    (hlarge : Real.log K ≤ ξ / 4 * (s / 2))
    (hlow : ∀ g : Poly d, g ≠ 0 → g.totalDegree ≤ ⌊testDeg (cfgB P) s (-1 / 2)⌋₊ →
      ((V.filter (fun x => MvPolynomial.eval (toC x) g = 0)).card : ℝ) <
        cfgN P * Real.exp (-Real.sqrt s)) :
    ∀ b : ℝ, b + ξ / 4 ≤ -1 → ∀ g : Poly d,
      (g.totalDegree : ℝ) ≤ K * testDeg (cfgB P) (s / 2) b →
        ((π.captured 0 V g).card : ℝ) ≤ cfgN P * Real.exp (-Real.sqrt s) := by
  intro b hb g hg
  by_cases hzero : g = 0
  · subst g
    rw [partition_constant_capture_empty π V 0 (by simp)]
    simp only [Finset.card_empty, Nat.cast_zero]
    unfold cfgN
    positivity
  · rw [partition_initial_capture_eq π V g hzero]
    apply (hlow g hzero _).le
    have hB : 0 ≤ cfgB P := by unfold cfgB; positivity
    have hdegree : (g.totalDegree : ℝ) ≤ testDeg (cfgB P) (s / 2) (-1) :=
      hg.trans (partition_degree_absorption (cfgB P) (s / 2) b (-1) ξ K
        hB (by positivity) hK hb hlarge)
    have heq : testDeg (cfgB P) (s / 2) (-1) = testDeg (cfgB P) s (-1 / 2) := by
      unfold testDeg
      congr 2
      ring
    rw [heq] at hdegree
    exact (Nat.le_floor_iff (mul_nonneg hB (Real.exp_nonneg _))).mpr hdegree
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionWindowAdvance
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
structure PartitionWindowEntry (P U : Finset (Pt d)) (θ ξ K s : ℝ) (π : CutPath d) where
  subset : U ⊆ P
  equations : Set (Poly d)
  degree : ∀ f ∈ equations, (f.totalDegree : ℝ) ≤ testDeg (cfgB P) s (1 + θ / 2)
  isolate : MvPolynomial.zeroLocus ℂ (Ideal.span equations) = toC '' (U : Set (Pt d))
  boundary : ∀ b : ℝ, b + ξ / 4 ≤ -1 → ∀ g : Poly d,
    (g.totalDegree : ℝ) ≤ K * testDeg (cfgB P) s b →
      ((π.captured 0 U g).card : ℝ) ≤ cfgN P * Real.exp (-Real.sqrt (2 * s))
theorem partition_window_advance (P U : Finset (Pt d)) (θ ξ K s ε : ℝ)
    (π : CutPath d) (entry : PartitionWindowEntry P U θ ξ K s π)
    (hd : 0 < d) (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 2) (hξ : 0 < ξ) (hK : 1 ≤ K)
    (hN : 0 < cfgN P) (hdyadic : ∃ a : ℕ, s = Real.log (cfgB P) / 2 ^ a)
    (hG : 0 < G) (grid : Fin G → ℝ) (hgrid : StrictMono grid)
    (hfirst : grid ⟨0, hG⟩ = -1)
    (hlast : 1 + θ / 2 ≤ grid ⟨G - 1, by omega⟩)
    (hupper : grid ⟨G - 1, by omega⟩ ≤ 1 + θ)
    (hmesh : ∀ k : Fin G, ∀ hk : k.val + 1 < G,
      grid ⟨k.val + 1, hk⟩ - grid k ≤ min (θ / 8) (ξ / 4))
    (a : Fin (G * d) → ℝ) (controls : PartitionWidthControls d G θ ξ K s a)
    (herror : partitionEventTail (fun i => Real.exp (-a i / 2)) 0 ≤ ε)
    (hL : 1 ≤ ⌊testDeg (cfgB P) s (1 / 2)⌋₊)
    (hgap : Real.sqrt s + Real.log (d + 1 : ℝ) ≤ θ * s / 4)
    (hmult : Real.log K ≤ ξ / 4 * (s / 2)) :
    ∃ (V : Finset (Pt d)) (pl : Finset (Piece d)),
      Nonempty (PartitionWindowEntry P V θ ξ K (s / 2) π) ∧ V ⊆ U ∧
      (∀ X ∈ pl, PieceGood P θ ξ K X ∧ X.width = s ∧ X.pts ⊆ U) ∧
      (pl : Set (Piece d)).PairwiseDisjoint Piece.pts ∧
      (∀ X ∈ pl, Disjoint X.pts V) ∧
      (U.card : ℝ) - V.card - (∑ X ∈ pl, (X.pts.card : ℝ)) ≤
        ε * U.card + cfgN P * Real.exp (-s ^ ((1 : ℝ) / 3)) := by
  classical
  have hs : 0 ≤ s := (show (0 : ℝ) ≤ 1 by norm_num).trans controls.width
  have hB : 0 ≤ cfgB P := by unfold cfgB; positivity
  let setup : PartitionWindowSetup P U θ ξ K s ε := {
    subset := entry.subset
    theta_pos := hθ
    theta_small := hθsmall
    xi_pos := hξ
    multiplier := hK
    mass_pos := hN
    dyadic := hdyadic
    gridSize := G
    gridSize_pos := hG
    grid := grid
    grid_mono := hgrid
    grid_first := hfirst
    grid_last_lower := by linarith
    grid_last_upper := hupper
    grid_mesh := hmesh
    weights := a
    controls := controls
    error := herror
    equations := entry.equations
    degree := by
      intro f hf
      exact (Nat.le_floor_iff (mul_nonneg hB (Real.exp_nonneg _))).mpr
        ((entry.degree f hf).trans (RankCore.testDeg_mono hB hs hlast))
    isolate := entry.isolate
    initial := π
    boundaryExponent := Real.sqrt (2 * s)
    boundary_ratio := by
      convert controls.boundary using 1
      congr 1
      ring
    boundary := by
      intro b hb g hg
      rw [hfirst] at hb
      exact entry.boundary b hb g hg }
  obtain ⟨V, E, b, pl, hVU, hmass, hdegree, hisolate, hlow, hgood, hdisj, hnext, hdiscard⟩ :=
    partition_certified_window P U θ ξ K s ε hd setup hL
  refine ⟨V, pl, ⟨⟨hVU.trans entry.subset, E, ?_, hisolate, ?_⟩⟩,
    hVU, hgood, hdisj, hnext, hdiscard⟩
  · intro f hf
    have hdeg : (f.totalDegree : ℝ) ≤ ((b *
        (d * (⌊testDeg (cfgB P) s (1 / 2)⌋₊ - 1) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hdegree f hf
    apply hdeg.trans
    exact partition_next_entry_degree P U b ⌊testDeg (cfgB P) s (1 / 2)⌋₊ s (θ / 2)
      entry.subset hN hL hmass (Nat.floor_le (mul_nonneg hB (Real.exp_nonneg _)))
      (by nlinarith)
  · have hboundary := partition_next_low_boundary P V π ξ K s hK hs hmult hlow
    have heq : (2 : ℝ) * (s / 2) = s := by ring
    simpa only [heq] using hboundary
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionInitialEntry
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_cfgA_eq_sq (P : Finset (Pt d)) : cfgA P = cfgB P ^ 2 := by
  unfold cfgA cfgB
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg P.card)]
  congr 1
  ring
theorem partition_initial_entry (P : Finset (Pt d)) (π : CutPath d) (θ ξ K : ℝ)
    (hθ : 0 < θ) (hK : 1 ≤ K) (hB : 1 < cfgB P)
    (hM : cfgM P ≤ (1 / 3) * cfgA P)
    (hmult : Real.log K < ξ / 4 * Real.log (cfgB P)) :
    Nonempty (PartitionWindowEntry P P θ ξ K (Real.log (cfgB P)) π) := by
  classical
  obtain ⟨E, hdegree, hisolate⟩ := TrackA.poly_separators_isolation P
  have hBpos : 0 < cfgB P := by linarith
  have hlog : 0 ≤ Real.log (cfgB P) := (Real.log_pos hB).le
  refine ⟨⟨Finset.Subset.refl _, (E : Set (Poly d)), ?_, ?_, ?_⟩⟩
  · intro f hf
    have hMone : 1 ≤ cfgM P := by
      unfold cfgM
      have h : (0 : ℝ) ≤ (distinctDistances P : ℝ) := Nat.cast_nonneg _
      linarith
    have hdegreeR : (f.totalDegree : ℝ) ≤ 2 * cfgM P + 1 := by
      have h := hdegree f hf
      have h' : (f.totalDegree : ℝ) ≤
          2 * (1 + ((OAI.ErdosDistinctDistances.distances P).card : ℝ)) + 1 := by
        exact_mod_cast h
      simpa [cfgM, distinctDistances, distanceSet, OAI.ErdosDistinctDistances.distances,
        (add_comm)] using h'
    have hdegreeA : (f.totalDegree : ℝ) ≤ cfgA P := by nlinarith
    have hscale : cfgA P = testDeg (cfgB P) (Real.log (cfgB P)) 1 := by
      rw [partition_cfgA_eq_sq]
      unfold testDeg
      rw [one_mul, Real.exp_log hBpos]
      ring
    rw [hscale] at hdegreeA
    exact hdegreeA.trans (RankCore.testDeg_mono hBpos.le hlog (by linarith))
  · exact hisolate
  · intro b hb g hg
    rw [partition_outer_low_capture π P (cfgB P) ξ K hB hK hmult b hb g hg]
    simp only [Finset.card_empty, Nat.cast_zero]
    unfold cfgN
    positivity
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionChain
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem partition_chain_join {α β : Type*} (n : ℕ) (remaining : ℕ → Finset α)
    (pieces : ℕ → Finset β) (pts : β → Finset α)
    (hnested : ∀ i < n, remaining (i + 1) ⊆ remaining i)
    (hsubset : ∀ i < n, ∀ X ∈ pieces i, pts X ⊆ remaining i)
    (hdisjoint : ∀ i < n, (pieces i : Set β).PairwiseDisjoint pts)
    (hnext : ∀ i < n, ∀ X ∈ pieces i, Disjoint (pts X) (remaining (i + 1)))
    (hne : ∀ i < n, ∀ X ∈ pieces i, (pts X).Nonempty) :
    (Finset.range n |>.biUnion pieces : Set β).PairwiseDisjoint pts ∧
      (∑ X ∈ (Finset.range n).biUnion pieces, ((pts X).card : ℝ)) =
        ∑ i ∈ Finset.range n, ∑ X ∈ pieces i, ((pts X).card : ℝ) ∧
      ∀ X ∈ (Finset.range n).biUnion pieces, Disjoint (pts X) (remaining n) := by
  classical
  have hchain : ∀ k ≤ n, ∀ i ≤ k, remaining k ⊆ remaining i := by
    intro k
    induction k with
    | zero =>
        intro hk i hi
        have : i = 0 := by omega
        subst i
        exact Finset.Subset.refl _
    | succ k ih =>
        intro hk i hi
        by_cases hieq : i = k + 1
        · subst i; exact Finset.Subset.refl _
        · exact (hnested k (by omega)).trans (ih (by omega) i (by omega))
  let emitted : ℕ → Finset α := fun i => (pieces i).biUnion pts
  have hbefore : ∀ i < n, ∀ j < n, i < j → Disjoint (emitted i) (emitted j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨X, hX, hxX⟩ := Finset.mem_biUnion.mp hxi
    obtain ⟨Y, hY, hxY⟩ := Finset.mem_biUnion.mp hxj
    have hxLater := hchain j (by omega) (i + 1) (by omega) (hsubset j hj Y hY hxY)
    exact Finset.disjoint_left.mp (hnext i hi X hX) hxX hxLater
  have hparents : (Finset.range n : Set ℕ).PairwiseDisjoint emitted := by
    intro i hi j hj hneij
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne hneij with hij | hji
    · exact hbefore i hi' j hj' hij
    · exact (hbefore j hj' i hi' hji).symm
  have hjoin := partition_forest_join (Finset.range n) emitted pieces pts hparents
    (fun i hi X hX x hx => Finset.mem_biUnion.mpr ⟨X, hX, hx⟩)
    (fun i hi => hne i (Finset.mem_range.mp hi))
    (fun i hi => hdisjoint i (Finset.mem_range.mp hi))
  refine ⟨hjoin.1, hjoin.2, ?_⟩
  intro X hX
  obtain ⟨i, hi, hXi⟩ := Finset.mem_biUnion.mp hX
  have hi' := Finset.mem_range.mp hi
  apply Finset.disjoint_left.mpr
  intro x hxX hxFinal
  have hxNext := hchain n le_rfl (i + 1) (by omega) hxFinal
  exact Finset.disjoint_left.mp (hnext i hi' X hXi) hxX hxNext
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionIterationPackages
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem partition_iterate_window_steps {α β : Type*} (n : ℕ) (initial : Finset α)
    (state : ℕ → Finset α → Prop) (pts : β → Finset α)
    (good : ℕ → β → Prop) (error : ℕ → ℝ)
    (hstart : state 0 initial)
    (hstep : ∀ i < n, ∀ U : Finset α, state i U →
      ∃ (V : Finset α) (pl : Finset β), state (i + 1) V ∧ V ⊆ U ∧
        (∀ X ∈ pl, good i X ∧ pts X ⊆ U) ∧
        (pl : Set β).PairwiseDisjoint pts ∧ (∀ X ∈ pl, Disjoint (pts X) V) ∧
        (U.card : ℝ) - V.card - (∑ X ∈ pl, ((pts X).card : ℝ)) ≤ error i) :
    ∃ (remaining : ℕ → Finset α) (pieces : ℕ → Finset β),
      remaining 0 = initial ∧ state n (remaining n) ∧
      (∀ i < n, state i (remaining i)) ∧
      ∀ i < n, remaining (i + 1) ⊆ remaining i ∧
        (∀ X ∈ pieces i, good i X ∧ pts X ⊆ remaining i) ∧
        (pieces i : Set β).PairwiseDisjoint pts ∧
        (∀ X ∈ pieces i, Disjoint (pts X) (remaining (i + 1))) ∧
        ((remaining i).card : ℝ) - (remaining (i + 1)).card -
          (∑ X ∈ pieces i, ((pts X).card : ℝ)) ≤ error i := by
  classical
  revert initial hstart hstep
  induction n with
  | zero =>
    intro initial hstart _hstep
    exact ⟨fun _ => initial, fun _ => ∅, rfl, hstart,
      fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro initial hstart hstep
    have hstep_n : ∀ i < n, ∀ U : Finset α, state i U →
        ∃ (V : Finset α) (pl : Finset β), state (i + 1) V ∧ V ⊆ U ∧
          (∀ X ∈ pl, good i X ∧ pts X ⊆ U) ∧
          (pl : Set β).PairwiseDisjoint pts ∧ (∀ X ∈ pl, Disjoint (pts X) V) ∧
          (U.card : ℝ) - V.card - (∑ X ∈ pl, ((pts X).card : ℝ)) ≤ error i :=
      fun i hi U hU => hstep i (by omega) U hU
    obtain ⟨remaining, pieces, h0, hn, hstate, hprop⟩ :=
      ih initial hstart hstep_n
    obtain ⟨V, pl, hVstate, hVsub, hgood, hdisj, hdisjV, herr⟩ :=
      hstep n (Nat.lt_succ_self n) (remaining n) hn
    let remaining' : ℕ → Finset α := fun j => if j = n + 1 then V else remaining j
    let pieces' : ℕ → Finset β := fun j => if j = n then pl else pieces j
    have hrem_succ : remaining' (n + 1) = V := by simp [remaining']
    have hrem_n : remaining' n = remaining n := by
      simp only [remaining']
      rw [if_neg (by omega : ¬ n = n + 1)]
    have hpc_n : pieces' n = pl := by simp [pieces']
    refine ⟨remaining', pieces', ?_, ?_, ?_, ?_⟩
    · show remaining' 0 = initial
      have : (0 : ℕ) ≠ n + 1 := by omega
      simp only [remaining', if_neg this]
      exact h0
    · show state (n + 1) (remaining' (n + 1))
      rw [hrem_succ]
      exact hVstate
    · intro i hi
      by_cases hieq : i = n
      · rw [hieq, hrem_n]
        exact hn
      · have hlt : i < n := by omega
        have : remaining' i = remaining i := by
          simp only [remaining']
          rw [if_neg (by omega : ¬ i = n + 1)]
        rw [this]
        exact hstate i hlt
    · intro i hi
      by_cases hieq : i = n
      · rw [hieq]
        have hr1 : remaining' (n + 1) = V := hrem_succ
        have hr0 : remaining' n = remaining n := hrem_n
        have hp0 : pieces' n = pl := hpc_n
        rw [hr1, hr0, hp0]
        refine ⟨hVsub, ?_, hdisj, ?_, herr⟩
        · intro X hX
          obtain ⟨hg, hpts⟩ := hgood X hX
          exact ⟨hg, hpts⟩
        · intro X hX
          have hXdisj := hdisjV X hX
          simpa [hr1] using hXdisj
      · have hlt : i < n := by omega
        obtain ⟨hsub0, hgood0, hdisj0, hdisjV0, herr0⟩ := hprop i hlt
        have hr1 : remaining' (i + 1) = remaining (i + 1) := by
          simp only [remaining']
          rw [if_neg (by omega : ¬ i + 1 = n + 1)]
        have hr0 : remaining' i = remaining i := by
          simp only [remaining']
          rw [if_neg (by omega : ¬ i = n + 1)]
        have hp0 : pieces' i = pieces i := by
          simp only [pieces']
          rw [if_neg hieq]
        rw [hr1, hr0, hp0]
        exact ⟨hsub0, hgood0, hdisj0, hdisjV0, herr0⟩
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionChainAssembly
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_chain_partition (P : Finset (Pt d)) (n L : ℕ)
    (remaining : ℕ → Finset (Pt d)) (pieces : ℕ → Finset (Piece d))
    (error : ℕ → ℝ) (δ θ ξ K s₀ : ℝ) (hN : 0 < cfgN P)
    (hstart : remaining 0 = P)
    (hnested : ∀ i < n, remaining (i + 1) ⊆ remaining i)
    (hgood : ∀ i < n, ∀ X ∈ pieces i,
      PieceGood P θ ξ K X ∧ s₀ ≤ X.width ∧ X.pts ⊆ remaining i)
    (hdisjoint : ∀ i < n, (pieces i : Set (Piece d)).PairwiseDisjoint Piece.pts)
    (hnext : ∀ i < n, ∀ X ∈ pieces i, Disjoint X.pts (remaining (i + 1)))
    (hcore : CoreIsolated (remaining n) L)
    (hdegree : δ * cfgN P / cfgA P * (L : ℝ) ^ 2 ≤ θ * cfgN P)
    (hstep : ∀ i < n,
      ((remaining i).card : ℝ) - (remaining (i + 1)).card -
        (∑ X ∈ pieces i, (X.pts.card : ℝ)) ≤ cfgN P * error i)
    (herror : (∑ i ∈ Finset.range n, error i) ≤ θ) :
    ∃ Q : Partition d, Q.Good P δ θ ξ K s₀ := by
  classical
  have hnonempty : ∀ i < n, ∀ X ∈ pieces i, X.pts.Nonempty := by
    intro i hi X hX
    have hmass := (hgood i hi X hX).1.size
    have hpos : (0 : ℝ) < X.pts.card :=
      lt_of_lt_of_le (mul_pos hN (Real.exp_pos _)) hmass
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨hdisj, hsum, hcoreDisj⟩ := partition_chain_join n remaining pieces Piece.pts
    hnested (fun i hi X hX => (hgood i hi X hX).2.2) hdisjoint hnext hnonempty
  let allPieces : Finset (Piece d) := (Finset.range n).biUnion pieces
  refine ⟨⟨remaining n, L, allPieces⟩, ?_, hcore, hdegree, ?_, hdisj, ?_, ?_⟩
  · have hsub : ∀ i ≤ n, remaining i ⊆ P := by
      intro i
      induction i with
      | zero => intro hi; rw [hstart]
      | succ i ih =>
          intro hi
          exact (hnested i (by omega)).trans (ih (by omega))
    exact hsub n le_rfl
  · intro X hX
    obtain ⟨i, hi, hXi⟩ := Finset.mem_biUnion.mp hX
    have h := hgood i (Finset.mem_range.mp hi) X hXi
    exact ⟨h.1, h.2.1⟩
  · intro X hX
    exact (hcoreDisj X hX).symm
  · change cfgN P - (remaining n).card - (∑ X ∈ allPieces, (X.pts.card : ℝ)) ≤ _
    dsimp only [allPieces]
    rw [hsum]
    have hmass := partition_window_mass_ledger n
      (fun i => ((remaining i).card : ℝ))
      (fun i => ∑ X ∈ pieces i, (X.pts.card : ℝ))
      (fun i => cfgN P * error i) hstep
    rw [hstart, ← Finset.mul_sum] at hmass
    exact hmass.trans (by simpa only [mul_comm θ] using
      mul_le_mul_of_nonneg_left herror hN.le)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionSampleWidth
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem partition_sample_width (d : ℕ) (hd : 0 < d) (t : ℝ) (ht : 0 < t) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ P : Finset (Pt d), N₀ ≤ P.card →
      0 < cfgN P ∧ 1 < cfgB P ∧ 4 * t ≤ Real.log (cfgB P) := by
  let N₀ : ℕ := max 2 ⌈Real.exp ((d : ℝ) * (4 * t))⌉₊
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro P hP
  have hcard : 2 ≤ P.card := (le_max_left _ _).trans hP
  have hN : 0 < cfgN P := by unfold cfgN; exact_mod_cast (by omega : 0 < P.card)
  have hNP : (0 : ℝ) < P.card := hN
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlarge : Real.exp ((d : ℝ) * (4 * t)) ≤ (P.card : ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast ((le_max_right _ _).trans hP : ⌈Real.exp ((d : ℝ) * (4 * t))⌉₊ ≤ P.card)
  have hlog : (d : ℝ) * (4 * t) ≤ Real.log (P.card : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hlarge
    simpa only [Real.log_exp] using h
  have hwidth : 4 * t ≤ Real.log (cfgB P) := by
    unfold cfgB
    rw [Real.log_rpow hNP]
    have hdivide : 4 * t ≤ Real.log (P.card : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdR).mpr (by nlinarith)
    simpa only [one_div_mul_eq_div] using hdivide
  have hBpos : 0 < cfgB P := by unfold cfgB; exact Real.rpow_pos_of_pos hNP _
  have hB : 1 < cfgB P := (Real.log_pos_iff hBpos.le).mp (by linarith)
  exact ⟨hN, hB, hwidth⟩
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.Clusters
noncomputable section
namespace DistinctDistances.TrackD.RankCore
noncomputable section
def timeAt {d : ℕ} (t : Fin d → ℝ) (hd : 0 < d) (i : ℕ) : ℝ :=
  t ⟨min i (d-1), by omega⟩
theorem timeAt_eq {d : ℕ} (t : Fin d → ℝ) (hd : 0 < d) (i : Fin d) :
    timeAt t hd i.val = t i := by
  have hi : i.val ≤ d - 1 := by omega
  simp only [timeAt, min_eq_left hi]
theorem timeAt_mono {d : ℕ} (t : Fin d → ℝ) (hd : 0 < d) (ht : Monotone t) :
    Monotone (timeAt t hd) := by
  intro i j hij
  apply ht
  exact Fin.le_iff_val_le_val.mpr (min_le_min_right _ hij)
theorem adjacent_gap_bound (u : ℕ → ℝ) (r m : ℕ) (hrm : r ≤ m) (δ : ℝ)
    (hgap : ∀ i, r ≤ i → i < m → u (i+1) - u i ≤ δ) :
    u m - u r ≤ ((m-r : ℕ) : ℝ) * δ := by
  induction m, hrm using Nat.le_induction with
  | base => simp
  | succ m hrm ih =>
    have hprev := ih (fun i hri him => hgap i hri (by omega))
    have hstep := hgap m hrm (by omega)
    have hnat : m + 1 - r = (m-r) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one]
    linarith
theorem preceding_cluster {d : ℕ} (hd : 0 < d) (t : Fin d → ℝ) (ht : Monotone t)
    (ξ : ℝ) (hξ : 0 < ξ) (j : ℕ) (hj0 : 1 ≤ j) (hj : j ≤ d)
    (b : ℝ) (hb : OnPlateau t j ξ b) :
    ∃ (r : ℕ) (a c : ℝ), r < j ∧ OnPlateau t r ξ a ∧ OnPlateau t j 0 c ∧
      a ≤ c ∧ c ≤ b ∧ c-a ≤ 2*(d : ℝ)*ξ := by
  let u := timeAt t hd
  have hu : Monotone u := timeAt_mono t hd ht
  let C := (Finset.range j).filter (fun r =>
    ∀ i, r ≤ i → i < j-1 → u (i+1) - u i ≤ 2*ξ)
  have hCne : C.Nonempty := by
    refine ⟨j-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    intro i hri hij
    omega
  let r := C.min' hCne
  have hrmem : r ∈ C := Finset.min'_mem C hCne
  obtain ⟨hrj, hrinside⟩ := Finset.mem_filter.mp hrmem
  have hrlt : r < j := Finset.mem_range.mp hrj
  have hbefore : 0 < r → 2*ξ < u r - u (r-1) := by
    intro hrpos
    by_contra h
    have hgap : u r - u (r-1) ≤ 2*ξ := le_of_not_gt h
    have hmem : r-1 ∈ C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro i hri hij
      by_cases hi : i = r-1
      · subst i
        have heq : r-1+1 = r := by omega
        simpa only [heq] using hgap
      · exact hrinside i (by omega) hij
    have hle : r ≤ r-1 := Finset.min'_le C (r-1) hmem
    omega
  let a := u r - ξ
  let c := u (j-1) + ξ
  have hlast : c ≤ b := by
    let i : Fin d := ⟨j-1, by omega⟩
    have h := (hb i).1 (by dsimp [i]; omega)
    have heq := timeAt_eq t hd i
    simpa only [c, u, i, heq] using h
  have hac : a ≤ c := by
    have hm := hu (show r ≤ j-1 by omega)
    dsimp only [a, c]
    linarith
  have ha : OnPlateau t r ξ a := by
    intro i
    have heq := timeAt_eq t hd i
    constructor
    · intro hir
      have hrpos : 0 < r := by omega
      have hm : t i ≤ u (r-1) := by
        rw [← heq]
        exact hu (by omega)
      have hwide := hbefore hrpos
      dsimp only [a]
      linarith
    · intro hri
      have hm : u r ≤ t i := by
        rw [← heq]
        exact hu hri
      dsimp only [a]
      linarith
  have hc : OnPlateau t j 0 c := by
    intro i
    have heq := timeAt_eq t hd i
    constructor
    · intro hij
      have hm : t i ≤ u (j-1) := by
        rw [← heq]
        exact hu (by omega)
      dsimp only [c]
      linarith
    · intro hji
      have hh := (hb i).2 hji
      linarith
  have hbound := adjacent_gap_bound u r (j-1) (by omega) (2*ξ) hrinside
  have hnat : (j-1-r)+1 = j-r := by omega
  have hcast : ((j-1-r : ℕ) : ℝ) + 1 = ((j-r : ℕ) : ℝ) := by exact_mod_cast hnat
  have hcount : ((j-r : ℕ) : ℝ) ≤ d := by exact_mod_cast (show j-r ≤ d by omega)
  have hwidth : c-a ≤ 2*(d : ℝ)*ξ := by
    dsimp only [a, c]
    nlinarith [mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ 2*ξ)]
  exact ⟨r, a, c, hrlt, ha, hc, hac, hlast, hwidth⟩
end
end DistinctDistances.TrackD.RankCore
end

-- DistinctDistances.TrackD.Profiles.PairSelectionDefs
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def coveredPairs (P : Finset (Pt d)) (Cf : Pt d → ProjectiveFamily.Family d) :
    Finset (Pt d × Pt d) :=
  (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧ (DirIn (Cf pq.1) pq.1 pq.2 ∨ DirIn (Cf pq.2) pq.2 pq.1))
structure TerminalAssignment (Q : Partition d) (θ : ℝ) (τ : Pt d → Option (AffineVariety d)) :
    Prop where
  carrier : ∀ X ∈ Q.pieces, ∀ q ∈ X.pts, ∀ Y, τ q = some Y →
    X.path.IsCarrier (d - 1) Y ∧ toC q ∈ Y
  realLines : ∀ q Y, τ q = some Y → IsLine Y → IsRealFlat Y
  unassigned : ∀ X ∈ Q.pieces, ((X.pts.filter (fun q => τ q = none)).card : ℝ) ≤ θ * X.pts.card
def SelectedIncidence (P : Finset (Pt d)) (Cf : Pt d → ProjectiveFamily.Family d)
    (τ : Pt d → Option (AffineVariety d)) (ρ : ℝ) (p q : Pt d) : Prop :=
  p ≠ q ∧ DirIn (Cf p) p q ∧ (∀ Y, τ q = some Y → ¬ ProjectsInto (Cf p) p Y) ∧
    (occ P (affineSpan ℝ {p, q}) : ℝ) ≤ cfgB P ^ ρ
def WindowVariant (P : Finset (Pt d)) (δ ρ : ℝ) (plx ply : Finset (Piece d)) : Prop :=
  (∃ X Y : Piece d, plx = {X} ∧ ply = {Y} ∧ X.width = Y.width ∧
      X.width < Real.log (cfgB P)) ∨
  (∃ X Y : Piece d, plx = {X} ∧ ply = {Y} ∧
      (X.width ≤ ρ * Y.width ∨ Y.width ≤ ρ * X.width) ∧
      X.width ≤ ρ * Real.log (cfgB P) ∧ Y.width ≤ ρ * Real.log (cfgB P)) ∨
  (plx = ply ∧ (∀ X ∈ plx, X.width = Real.log (cfgB P)) ∧
      cfgN P * Real.sqrt δ ≤ (poolPts plx).card)
end
end TrackD
end DistinctDistances
end
