import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicDirichletSeries

/-!
# Cubic L-Function L(s, chi_3), Positivity L(1, chi_3) > 0, and Singular Series sigma_0 > 0

Proves the analytic core of Module 3 using elementary real analysis and lattice geometry:
1. Period-6 cancellation of chi_3 on every 6x6 cell in Z[omega].
2. 2D lattice finite sum bound |A(N)| <= C * (N + 1)^(3/4) and B(N) <= 36 * (N + 1).
3. Summation by parts defining Lchi3Real sigma for all sigma >= 1, agreement with
   sum aReal(n) / n^sigma for sigma > 1, and uniform Lipschitz bound on [1, 10].
4. Elementary positivity proof Lchi3Real 1 > 0 via
   Z6Real(sigma) * Lchi3Real(sigma)^2 = sum cReal(n) / n^sigma >= 1 vs O(sigma - 1).
5. Convergent singular series constant sigma0 > 0 for Heath-Brown (2001).
-/

namespace HeathBrown2001

open Finset

/-! ### 1. Finite Sums A(N), B(N) and 6x6 Lattice Cell Cancellation -/

/-- Finite sum A(N) = sum_{n=1}^N aReal n. -/
noncomputable def partialSumA (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, aReal n

/-- Finite sum B(N) = sum_{n=1}^N bNat n. -/
def partialSumB (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, bNat n

lemma partialSumA_zero : partialSumA 0 = 0 := by
  unfold partialSumA; simp

lemma partialSumA_succ (N : ℕ) : partialSumA (N + 1) = partialSumA N + aReal (N + 1) := by
  unfold partialSumA
  have h : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]
  ring

lemma partialSumB_zero : partialSumB 0 = 0 := by
  unfold partialSumB; simp

lemma partialSumB_succ (N : ℕ) : partialSumB (N + 1) = partialSumB N + bNat (N + 1) := by
  unfold partialSumB
  have h : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]
  ring

/-- Norm box bound: if norm z <= N, then |z.a| <= 2 * sqrt N + 1 and |z.b| <= 2 * sqrt N + 1. -/
private lemma coord_bound_of_norm_le {z : EisInt} {N : ℕ} (h : EisInt.norm z ≤ (N : ℤ)) :
    |z.a| ≤ 2 * (Nat.sqrt N : ℤ) + 1 ∧ |z.b| ≤ 2 * (Nat.sqrt N : ℤ) + 1 := by
  unfold EisInt.norm at h
  have hsq : (N : ℤ) < ((Nat.sqrt N : ℤ) + 1) ^ 2 := by
    have h1 : N < (Nat.sqrt N + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt N
      simpa [sq] using this
    exact_mod_cast h1
  have ha2 : 3 * z.a ^ 2 ≤ 4 * (N : ℤ) := by nlinarith [sq_nonneg (z.a - 2 * z.b)]
  have hb2 : 3 * z.b ^ 2 ≤ 4 * (N : ℤ) := by nlinarith [sq_nonneg (2 * z.a - z.b)]
  have hbound : 4 * (N : ℤ) < 3 * (2 * (Nat.sqrt N : ℤ) + 2) ^ 2 := by
    have hnn : (0 : ℤ) ≤ (Nat.sqrt N : ℤ) := Int.natCast_nonneg _
    nlinarith
  constructor
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith

/-- Trivial upper bound B(N) <= 36 * (N + 1). -/
lemma partialSumB_le (N : ℕ) : (partialSumB N : ℝ) ≤ 36 * ((N : ℝ) + 1) := by
  set M : ℤ := 2 * (Nat.sqrt N : ℤ) + 1
  set box : Finset EisInt :=
    (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : EisInt))
  have hsub : (Finset.Icc 1 N).biUnion primaryNormSet ⊆ box := by
    intro z hz
    rcases mem_biUnion.mp hz with ⟨n, hn, hzn⟩
    have hnle : n ≤ N := (mem_Icc.mp hn).2
    have hnorm : EisInt.norm z ≤ (N : ℤ) := by
      rw [(mem_primaryNormSet_iff.mp hzn).2]; exact_mod_cast hnle
    have ⟨ha, hb⟩ := coord_bound_of_norm_le hnorm
    refine mem_image.mpr ⟨(z.a, z.b), mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha),
      mem_Icc.mpr (abs_le.mp hb)⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) primaryNormSet := by
    intro m _ n _ hne
    change Disjoint (primaryNormSet m) (primaryNormSet n)
    rw [Finset.disjoint_left]
    intro z hzm hzn
    have hm := (mem_primaryNormSet_iff.mp hzm).2
    have hn := (mem_primaryNormSet_iff.mp hzn).2
    exact hne (by omega)
  have hcard_le : partialSumB N ≤ box.card := by
    calc partialSumB N
        = ∑ n ∈ Finset.Icc 1 N, bNat n := rfl
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (primaryNormSet n).card := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          unfold bNat; split_ifs <;> omega
      _ = ((Finset.Icc 1 N).biUnion primaryNormSet).card := (Finset.card_biUnion hdisj).symm
      _ ≤ box.card := Finset.card_le_card hsub
  have hbox_card : box.card ≤ (4 * Nat.sqrt N + 3) ^ 2 := by
    have h1 : box.card ≤ (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).card := Finset.card_image_le
    rw [Finset.card_product, Int.card_Icc] at h1
    have h2 : (M + 1 - (-M)).toNat = 4 * Nat.sqrt N + 3 := by dsimp [M]; omega
    rw [h2, ← sq] at h1
    exact h1
  have hsq_le : (4 * Nat.sqrt N + 3) ^ 2 ≤ 36 * (N + 1) := by
    have hs : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    nlinarith [sq_nonneg (Nat.sqrt N)]
  have hnat : partialSumB N ≤ 36 * (N + 1) := (hcard_le.trans hbox_card).trans hsq_le
  exact_mod_cast hnat

/-- Periodicity of chi3 mod 6 in both coordinates. -/
private lemma chi3_add_six (a b u v : ℤ) :
    EisInt.chi3 ⟨6 * u + a, 6 * v + b⟩ = EisInt.chi3 ⟨a, b⟩ := by
  unfold EisInt.chi3 EisInt.IsPrimary EisInt.chi3Mod2
  have ha3 : (6 * u + a) % 3 = a % 3 := by omega
  have hb3 : (6 * v + b) % 3 = b % 3 := by omega
  have ha2 : (6 * u + a) % 2 = a % 2 := by omega
  have hb2 : (6 * v + b) % 2 = b % 2 := by omega
  simp only [ha3, hb3, ha2, hb2]
  rfl

/-- A 6x6 cell Q(u, v) = [6u, 6u+5] x [6v, 6v+5] in EisInt. -/
private def cell6 (u v : ℤ) : Finset EisInt :=
  (Finset.Icc (6 * u) (6 * u + 5) ×ˢ Finset.Icc (6 * v) (6 * v + 5)).image
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : EisInt))

private lemma mem_cell6_iff {u v : ℤ} {z : EisInt} :
    z ∈ cell6 u v ↔ (6 * u ≤ z.a ∧ z.a ≤ 6 * u + 5) ∧ (6 * v ≤ z.b ∧ z.b ≤ 6 * v + 5) := by
  unfold cell6
  simp only [mem_image, mem_product, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, h, rfl⟩; exact h
  · intro h; exact ⟨z.a, z.b, h, rfl⟩

/-- Exact cancellation of chi3 on every 6x6 cell. -/
private lemma sum_chi3_cell6 (u v : ℤ) : ∑ z ∈ cell6 u v, EisInt.chi3 z = 0 := by
  have hbi : cell6 u v = (Finset.Icc (0 : ℤ) 5 ×ˢ Finset.Icc (0 : ℤ) 5).image
      (fun p : ℤ × ℤ => (⟨6 * u + p.1, 6 * v + p.2⟩ : EisInt)) := by
    ext z
    rw [mem_cell6_iff, mem_image]
    constructor
    · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
      refine ⟨(z.a - 6 * u, z.b - 6 * v), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      apply EisInt.ext <;> dsimp <;> omega
    · rintro ⟨⟨r, s⟩, hrs, rfl⟩
      rcases mem_product.mp hrs with ⟨hr, hs⟩
      rcases mem_Icc.mp hr with ⟨hr1, hr2⟩
      rcases mem_Icc.mp hs with ⟨hs1, hs2⟩
      dsimp
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (⟨6 * u + p.1, 6 * v + p.2⟩ : EisInt))
      ((Finset.Icc (0 : ℤ) 5 ×ˢ Finset.Icc (0 : ℤ) 5 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
    have ha := congrArg EisInt.a heq
    have hb := congrArg EisInt.b heq
    dsimp at ha hb
    exact Prod.ext (by omega) (by omega)
  rw [hbi, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  have hcongr : ∀ p ∈ (Finset.Icc (0 : ℤ) 5 ×ˢ Finset.Icc (0 : ℤ) 5),
      EisInt.chi3 ⟨6 * u + p.1, 6 * v + p.2⟩ = EisInt.chi3 ⟨p.1, p.2⟩ :=
    fun p _ => chi3_add_six p.1 p.2 u v
  rw [Finset.sum_congr rfl hcongr, Finset.sum_product]
  have hIcc : Finset.Icc (0 : ℤ) 5 = {0, 1, 2, 3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, or_self, not_false_eq_true, Int.reduceEq]
  unfold EisInt.chi3 EisInt.IsPrimary EisInt.chi3Mod2
  simp only [Int.reduceMod, Int.reduceEq, and_true, and_false, ↓reduceIte, add_zero, zero_add]
  linear_combination EisInt.zeta3_sq_add_zeta3_add_one

/-- Express partialSumA N as the real part of sum_{z in disc(N)} chi3 z. -/
private lemma partialSumA_eq_sum_disc (N : ℕ) :
    (partialSumA N : ℂ) =
      ∑ z ∈ ((Finset.Icc (-((2 * (Nat.sqrt N : ℤ) + 1) : ℤ)) (2 * (Nat.sqrt N : ℤ) + 1) ×ˢ
              Finset.Icc (-((2 * (Nat.sqrt N : ℤ) + 1) : ℤ)) (2 * (Nat.sqrt N : ℤ) + 1)).image
              (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : EisInt))).filter (fun z => EisInt.norm z ≤ (N : ℤ)),
        EisInt.chi3 z := by
  unfold partialSumA
  rw [Complex.ofReal_sum]
  have hcast : (∑ n ∈ Finset.Icc 1 N, (aReal n : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ z ∈ primaryNormSet n, EisInt.chi3 z := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [aReal_cast_eq]; rfl
  rw [hcast]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) primaryNormSet := by
    intro m _ n _ hne
    change Disjoint (primaryNormSet m) (primaryNormSet n)
    rw [Finset.disjoint_left]
    intro z hzm hzn
    have hm := (mem_primaryNormSet_iff.mp hzm).2
    have hn := (mem_primaryNormSet_iff.mp hzn).2
    exact hne (by omega)
  rw [← Finset.sum_biUnion hdisj]
  set disc := ((Finset.Icc (-((2 * (Nat.sqrt N : ℤ) + 1) : ℤ)) (2 * (Nat.sqrt N : ℤ) + 1) ×ˢ
      Finset.Icc (-((2 * (Nat.sqrt N : ℤ) + 1) : ℤ)) (2 * (Nat.sqrt N : ℤ) + 1)).image
      (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : EisInt))).filter (fun z => EisInt.norm z ≤ (N : ℤ))
  refine Finset.sum_subset ?_ ?_
  · intro z hz
    rcases mem_biUnion.mp hz with ⟨n, hn, hzn⟩
    have ⟨hp, hnorm⟩ := mem_primaryNormSet_iff.mp hzn
    have hnle : n ≤ N := (mem_Icc.mp hn).2
    have hle : EisInt.norm z ≤ (N : ℤ) := by rw [hnorm]; exact_mod_cast hnle
    have ⟨ha, hb⟩ := coord_bound_of_norm_le hle
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(z.a, z.b),
      mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha), mem_Icc.mpr (abs_le.mp hb)⟩, rfl⟩, hle⟩
  · intro z hz hnot
    by_cases hp : EisInt.IsPrimary z
    · exfalso
      have hle : EisInt.norm z ≤ (N : ℤ) := (mem_filter.mp hz).2
      have hnn := EisInt.norm_nonneg z
      have hne0 : EisInt.norm z ≠ 0 := by
        intro h0
        have hz0 : z = 0 := (EisInt.norm_eq_zero_iff z).mp h0
        subst hz0; have : (0 : ℤ) % 3 = 1 := hp.1; omega
      have hpos : 1 ≤ (EisInt.norm z).toNat := by omega
      have hlen : (EisInt.norm z).toNat ≤ N := by omega
      exact hnot (mem_biUnion.mpr ⟨(EisInt.norm z).toNat, mem_Icc.mpr ⟨hpos, hlen⟩,
        mem_primaryNormSet_iff.mpr ⟨hp, by omega⟩⟩)
    · unfold EisInt.chi3; simp [hp]

/-- 2D lattice finite sum bound: |A(N)| <= 25000 * (N + 1)^(3/4). -/
theorem abs_partialSumA_le (N : ℕ) :
    |partialSumA N| ≤ 25000 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  have hnorm_eq : |partialSumA N| = ‖(partialSumA N : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, partialSumA_eq_sum_disc]
  set U : ℤ := (Nat.sqrt N : ℤ) + 2
  set grid : Finset (ℤ × ℤ) := Finset.Icc (-U) U ×ˢ Finset.Icc (-U) U
  set disc := ((Finset.Icc (-((2 * (Nat.sqrt N : ℤ) + 1) : ℤ)) (2 * (Nat.sqrt N : ℤ) + 1) ×ˢ
      Finset.Icc (-((2 * (Nat.sqrt N : ℤ) + 1) : ℤ)) (2 * (Nat.sqrt N : ℤ) + 1)).image
      (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : EisInt))).filter (fun z => EisInt.norm z ≤ (N : ℤ))
  -- Partition disc across 6x6 cells in grid
  have hcover : disc = grid.biUnion (fun p => (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ))) := by
    ext z
    rw [mem_biUnion]
    constructor
    · intro hz
      have hle : EisInt.norm z ≤ (N : ℤ) := (mem_filter.mp hz).2
      have ⟨ha, hb⟩ := coord_bound_of_norm_le hle
      set u : ℤ := z.a / 6
      set v : ℤ := z.b / 6
      have hu_mem : u ∈ Finset.Icc (-U) U := by
        rw [mem_Icc]; rcases abs_le.mp ha with ⟨ha1, ha2⟩; dsimp [u, U]; omega
      have hv_mem : v ∈ Finset.Icc (-U) U := by
        rw [mem_Icc]; rcases abs_le.mp hb with ⟨hb1, hb2⟩; dsimp [v, U]; omega
      refine ⟨(u, v), mem_product.mpr ⟨hu_mem, hv_mem⟩, mem_filter.mpr ⟨?_, hle⟩⟩
      rw [mem_cell6_iff]; dsimp [u, v]; omega
    · rintro ⟨⟨u, v⟩, _, hz⟩
      have hle : EisInt.norm z ≤ (N : ℤ) := (mem_filter.mp hz).2
      have ⟨ha, hb⟩ := coord_bound_of_norm_le hle
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(z.a, z.b),
        mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha), mem_Icc.mpr (abs_le.mp hb)⟩, rfl⟩, hle⟩
  have hdisj : Set.PairwiseDisjoint (grid : Set (ℤ × ℤ))
      (fun p => (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ))) := by
    rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z h1 h2
    have hm1 := mem_cell6_iff.mp (mem_filter.mp h1).1
    have hm2 := mem_cell6_iff.mp (mem_filter.mp h2).1
    apply hne
    exact Prod.ext (by omega) (by omega)
  rw [hcover, Finset.sum_biUnion hdisj]
  -- Filter grid to boundary cells: those that have both a point with norm <= N and a point with norm > N
  set bdy := grid.filter (fun p =>
    (∃ z ∈ cell6 p.1 p.2, EisInt.norm z ≤ (N : ℤ)) ∧
    (∃ z ∈ cell6 p.1 p.2, (N : ℤ) < EisInt.norm z))
  have hsum_bdy : (∑ p ∈ grid, ∑ z ∈ (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)), EisInt.chi3 z) =
      ∑ p ∈ bdy, ∑ z ∈ (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)), EisInt.chi3 z := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hnot => ?_)
    simp only [bdy, mem_filter, hp, true_and, not_and_or, not_exists] at hnot
    rcases hnot with hnone | hall
    · have hempty : (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z hz; exact (hnone z).resolve_left (not_not.mpr hz)
      rw [hempty, Finset.sum_empty]
    · have hfull : (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)) = cell6 p.1 p.2 := by
        rw [Finset.filter_eq_self]
        intro z hz
        have hgt := (hall z).resolve_left (not_not.mpr hz)
        omega
      rw [hfull, sum_chi3_cell6]
  rw [hsum_bdy]
  -- Each boundary cell contributes <= 36 in norm
  have hcell_norm : ∀ p ∈ bdy,
      ‖∑ z ∈ (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)), EisInt.chi3 z‖ ≤ 36 := by
    intro p _
    calc ‖∑ z ∈ (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)), EisInt.chi3 z‖
        ≤ ∑ z ∈ (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)), ‖EisInt.chi3 z‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _z ∈ (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun z _ => ?_)
          unfold EisInt.chi3 EisInt.chi3Mod2
          split_ifs
          · have h1 : ‖EisInt.zeta3‖ = 1 := EisInt.norm_zeta3
            have ha := Int.emod_two_eq_zero_or_one z.a
            have hb := Int.emod_two_eq_zero_or_one z.b
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, h1]
          · simp
      _ = (((cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ))).card : ℝ) := by simp
      _ ≤ ((cell6 p.1 p.2).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 36 := by
          have hc : (cell6 p.1 p.2).card ≤ 36 := by
            unfold cell6
            calc ((Finset.Icc (6 * p.1) (6 * p.1 + 5) ×ˢ Finset.Icc (6 * p.2) (6 * p.2 + 5)).image _).card
                ≤ (Finset.Icc (6 * p.1) (6 * p.1 + 5) ×ˢ Finset.Icc (6 * p.2) (6 * p.2 + 5)).card :=
                  Finset.card_image_le
              _ = 36 := by
                  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
                  have h1 : (6 * p.1 + 5 + 1 - 6 * p.1).toNat = 6 := by omega
                  have h2 : (6 * p.2 + 5 + 1 - 6 * p.2).toNat = 6 := by omega
                  rw [h1, h2]
          exact_mod_cast hc
  -- Bound bdy.card using 4*N(6u, 6v) = 108*u^2 + (12*v - 6*u)^2 within M of 4*N
  set M : ℕ := 240 * (Nat.sqrt N + 3)
  have hbdy_band : ∀ p ∈ bdy,
      4 * (N : ℤ) - (M : ℤ) ≤ 108 * p.1 ^ 2 + (12 * p.2 - 6 * p.1) ^ 2 ∧
      108 * p.1 ^ 2 + (12 * p.2 - 6 * p.1) ^ 2 ≤ 4 * (N : ℤ) + (M : ℤ) := by
    rintro ⟨u, v⟩ hp
    rcases (mem_filter.mp hp).2 with ⟨⟨z1, hz1_cell, hz1_le⟩, ⟨z2, hz2_cell, hz2_gt⟩⟩
    have ⟨h1a, h1b⟩ := coord_bound_of_norm_le hz1_le
    have ⟨⟨h1a1, h1a2⟩, ⟨h1b1, h1b2⟩⟩ := mem_cell6_iff.mp hz1_cell
    have ⟨⟨h2a1, h2a2⟩, ⟨h2b1, h2b2⟩⟩ := mem_cell6_iff.mp hz2_cell
    have hdiff1 : |4 * EisInt.norm ⟨6 * u, 6 * v⟩ - 4 * EisInt.norm z1| ≤ (M : ℤ) := by
      unfold EisInt.norm
      rcases abs_le.mp h1a with ⟨h1al, h1ar⟩
      rcases abs_le.mp h1b with ⟨h1bl, h1br⟩
      have hnn : (0 : ℤ) ≤ (Nat.sqrt N : ℤ) := Int.natCast_nonneg _
      have hM : (M : ℤ) = 240 * ((Nat.sqrt N : ℤ) + 3) := by omega
      rw [hM, abs_le]
      constructor <;> nlinarith
    have hdiff2 : |4 * EisInt.norm ⟨6 * u, 6 * v⟩ - 4 * EisInt.norm z2| ≤ (M : ℤ) := by
      unfold EisInt.norm
      rcases abs_le.mp h1a with ⟨h1al, h1ar⟩
      rcases abs_le.mp h1b with ⟨h1bl, h1br⟩
      have hnn : (0 : ℤ) ≤ (Nat.sqrt N : ℤ) := Int.natCast_nonneg _
      have hM : (M : ℤ) = 240 * ((Nat.sqrt N : ℤ) + 3) := by omega
      rw [hM, abs_le]
      constructor <;> nlinarith
    have hid : 4 * EisInt.norm ⟨6 * u, 6 * v⟩ = 108 * u ^ 2 + (12 * v - 6 * u) ^ 2 := by
      unfold EisInt.norm; ring
    rw [hid] at hdiff1 hdiff2
    rcases abs_le.mp hdiff1 with ⟨d1l, d1r⟩
    rcases abs_le.mp hdiff2 with ⟨d2l, d2r⟩
    constructor <;> linarith
  -- For each u in Icc (-U) U, bound the number of v with (u, v) in bdy
  have hfiber_card : ∀ u ∈ Finset.Icc (-U) U,
      ((Finset.Icc (-U) U).filter (fun v => (u, v) ∈ bdy)).card ≤ 2 * (Nat.sqrt (2 * M) + 1) := by
    intro u _
    set S := (Finset.Icc (-U) U).filter (fun v => (u, v) ∈ bdy)
    set Spos := S.filter (fun v => 0 ≤ 12 * v - 6 * u)
    set Sneg := S.filter (fun v => 12 * v - 6 * u < 0)
    have hS_eq : S = Spos ∪ Sneg := by
      ext v
      simp only [Spos, Sneg, mem_union, mem_filter]
      constructor
      · intro hv
        by_cases h : 0 ≤ 12 * v - 6 * u
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr ⟨hv, by omega⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hpos_le : Spos.card ≤ Nat.sqrt (2 * M) + 1 := by
      by_cases he : Spos = ∅
      · rw [he, card_empty]; omega
      · have hne : Spos.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
        set vmin := Spos.min' hne
        set vmax := Spos.max' hne
        have hmin_mem := Spos.min'_mem hne
        have hmax_mem := Spos.max'_mem hne
        have hmin_bdy := (mem_filter.mp (mem_filter.mp hmin_mem).1).2
        have hmax_bdy := (mem_filter.mp (mem_filter.mp hmax_mem).1).2
        have hmin_nn : 0 ≤ 12 * vmin - 6 * u := (mem_filter.mp hmin_mem).2
        have hle_mm : vmin ≤ vmax := Spos.min'_le vmax hmax_mem
        have hb1 := hbdy_band (u, vmin) hmin_bdy
        have hb2 := hbdy_band (u, vmax) hmax_bdy
        dsimp at hb1 hb2
        have hsq_diff : (vmax - vmin) ^ 2 ≤ 2 * (M : ℤ) := by
          have h1 : (12 * vmax - 6 * u) ^ 2 - (12 * vmin - 6 * u) ^ 2 ≤ 2 * (M : ℤ) := by linarith
          nlinarith
        have hsub_le : (vmax - vmin).toNat ≤ Nat.sqrt (2 * M) := by
          rw [Nat.le_sqrt]
          have hnn : 0 ≤ vmax - vmin := by omega
          have hc : ((vmax - vmin).toNat : ℤ) * ((vmax - vmin).toNat : ℤ) ≤ (2 * M : ℕ) := by
            rw [Int.toNat_of_nonneg hnn]; push_cast; nlinarith
          exact_mod_cast hc
        have hsub_Icc : Spos ⊆ Finset.Icc vmin vmax := by
          intro v hv; exact mem_Icc.mpr ⟨Spos.min'_le v hv, Spos.le_max' v hv⟩
        calc Spos.card ≤ (Finset.Icc vmin vmax).card := Finset.card_le_card hsub_Icc
          _ = (vmax + 1 - vmin).toNat := Int.card_Icc vmin vmax
          _ ≤ Nat.sqrt (2 * M) + 1 := by omega
    have hneg_le : Sneg.card ≤ Nat.sqrt (2 * M) + 1 := by
      by_cases he : Sneg = ∅
      · rw [he, card_empty]; omega
      · have hne : Sneg.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
        set vmin := Sneg.min' hne
        set vmax := Sneg.max' hne
        have hmin_mem := Sneg.min'_mem hne
        have hmax_mem := Sneg.max'_mem hne
        have hmin_bdy := (mem_filter.mp (mem_filter.mp hmin_mem).1).2
        have hmax_bdy := (mem_filter.mp (mem_filter.mp hmax_mem).1).2
        have hmax_neg : 12 * vmax - 6 * u < 0 := (mem_filter.mp hmax_mem).2
        have hle_mm : vmin ≤ vmax := Sneg.min'_le vmax hmax_mem
        have hb1 := hbdy_band (u, vmin) hmin_bdy
        have hb2 := hbdy_band (u, vmax) hmax_bdy
        dsimp at hb1 hb2
        have hsq_diff : (vmax - vmin) ^ 2 ≤ 2 * (M : ℤ) := by
          have h1 : (6 * u - 12 * vmin) ^ 2 - (6 * u - 12 * vmax) ^ 2 ≤ 2 * (M : ℤ) := by linarith
          nlinarith
        have hsub_le : (vmax - vmin).toNat ≤ Nat.sqrt (2 * M) := by
          rw [Nat.le_sqrt]
          have hnn : 0 ≤ vmax - vmin := by omega
          have hc : ((vmax - vmin).toNat : ℤ) * ((vmax - vmin).toNat : ℤ) ≤ (2 * M : ℕ) := by
            rw [Int.toNat_of_nonneg hnn]; push_cast; nlinarith
          exact_mod_cast hc
        have hsub_Icc : Sneg ⊆ Finset.Icc vmin vmax := by
          intro v hv; exact mem_Icc.mpr ⟨Sneg.min'_le v hv, Sneg.le_max' v hv⟩
        calc Sneg.card ≤ (Finset.Icc vmin vmax).card := Finset.card_le_card hsub_Icc
          _ = (vmax + 1 - vmin).toNat := Int.card_Icc vmin vmax
          _ ≤ Nat.sqrt (2 * M) + 1 := by omega
    calc S.card = (Spos ∪ Sneg).card := by rw [hS_eq]
      _ ≤ Spos.card + Sneg.card := Finset.card_union_le _ _
      _ ≤ 2 * (Nat.sqrt (2 * M) + 1) := by omega
  have hbdy_card : bdy.card ≤ (2 * Nat.sqrt N + 5) * (2 * (Nat.sqrt (2 * M) + 1)) := by
    have hcount : bdy.card = ∑ u ∈ Finset.Icc (-U) U,
        ((Finset.Icc (-U) U).filter (fun v => (u, v) ∈ bdy)).card := by
      have h1 : bdy.card = ∑ p ∈ grid, if p ∈ bdy then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
        simp; rfl
      rw [h1, Finset.sum_product]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_boole]; simp
    rw [hcount]
    calc ∑ u ∈ Finset.Icc (-U) U, ((Finset.Icc (-U) U).filter (fun v => (u, v) ∈ bdy)).card
        ≤ ∑ _u ∈ Finset.Icc (-U) U, (2 * (Nat.sqrt (2 * M) + 1)) :=
          Finset.sum_le_sum hfiber_card
      _ = (Finset.Icc (-U) U).card * (2 * (Nat.sqrt (2 * M) + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * Nat.sqrt N + 5) * (2 * (Nat.sqrt (2 * M) + 1)) := by
          rw [Int.card_Icc]; dsimp [U]; congr 1; omega
  -- Convert integer card bound into real (N + 1)^(3/4) bound
  have hreal_bound : (36 : ℝ) * (bdy.card : ℝ) ≤ 25000 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
      have h1 : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) + 1 := by
        have : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le N
        nlinarith
      calc (Nat.sqrt N : ℝ) = (((Nat.sqrt N : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        _ ≤ ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
    have h1_le_half : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow hN1_ge1 (by norm_num)
    have h1_le_qtr : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow hN1_ge1 (by norm_num)
    have h2M_le : (2 * M : ℝ) ≤ 1920 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
      have : (2 * M : ℝ) = 480 * ((Nat.sqrt N : ℝ) + 3) := by dsimp [M]; push_cast; ring
      linarith
    have hsqrt2M_le : (Nat.sqrt (2 * M) : ℝ) ≤ 44 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
      have h1 : ((Nat.sqrt (2 * M) : ℝ)) ^ 2 ≤ 1920 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
        have : (Nat.sqrt (2 * M) : ℝ) * (Nat.sqrt (2 * M) : ℝ) ≤ (2 * M : ℝ) := by
          exact_mod_cast Nat.sqrt_le (2 * M)
        nlinarith
      have h2 : ((Nat.sqrt (2 * M) : ℝ)) ^ 2 ≤ (44 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 2 := by
        have hq : (((N : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 2 = ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN1_pos.le]; norm_num
        calc ((Nat.sqrt (2 * M) : ℝ)) ^ 2 ≤ 1920 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) := h1
          _ ≤ 1936 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
              nlinarith [Real.rpow_nonneg hN1_pos.le ((1 : ℝ) / 2)]
          _ = (44 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 2 := by rw [mul_pow, hq]; norm_num
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (2 * M)),
        Real.rpow_nonneg hN1_pos.le ((1 : ℝ) / 4)]
    have hprod_rpow : ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) * ((N : ℝ) + 1) ^ ((1 : ℝ) / 4) =
        ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hN1_pos]; norm_num
    have hcard_r : (bdy.card : ℝ) ≤ (2 * (Nat.sqrt N : ℝ) + 5) * (2 * ((Nat.sqrt (2 * M) : ℝ) + 1)) := by
      exact_mod_cast hbdy_card
    have hf1 : 2 * (Nat.sqrt N : ℝ) + 5 ≤ 7 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) := by linarith
    have hf2 : 2 * ((Nat.sqrt (2 * M) : ℝ) + 1) ≤ 90 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 4) := by linarith
    have hmul : (bdy.card : ℝ) ≤ (7 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 2)) * (90 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 4)) := by
      calc (bdy.card : ℝ) ≤ (2 * (Nat.sqrt N : ℝ) + 5) * (2 * ((Nat.sqrt (2 * M) : ℝ) + 1)) := hcard_r
        _ ≤ (7 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 2)) * (90 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul hf1 hf2 (by positivity) (by positivity)
    calc (36 : ℝ) * (bdy.card : ℝ)
        ≤ 36 * ((7 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 2)) * (90 * ((N : ℝ) + 1) ^ ((1 : ℝ) / 4))) := by linarith
      _ = 22680 * (((N : ℝ) + 1) ^ ((1 : ℝ) / 2) * ((N : ℝ) + 1) ^ ((1 : ℝ) / 4)) := by ring
      _ = 22680 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) := by rw [hprod_rpow]
      _ ≤ 25000 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
          nlinarith [Real.rpow_nonneg hN1_pos.le ((3 : ℝ) / 4)]
  calc ‖∑ p ∈ bdy, ∑ z ∈ (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)), EisInt.chi3 z‖
      ≤ ∑ p ∈ bdy, ‖∑ z ∈ (cell6 p.1 p.2).filter (fun z => EisInt.norm z ≤ (N : ℤ)), EisInt.chi3 z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _p ∈ bdy, (36 : ℝ) := Finset.sum_le_sum hcell_norm
    _ = (36 : ℝ) * (bdy.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 25000 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4) := hreal_bound

/-! ### 2. Analytic Continuation of L(sigma, chi_3) to [1, infty) via Summation by Parts -/

/-- Elementary MVT bound: 0 <= (n+1)^(-s) - (n+2)^(-s) <= s / (n+1)^(s+1) for s > 0. -/
private lemma rpow_diff_bound {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 ≤ ((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) ∧
    ((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) ≤ s / ((n : ℝ) + 1) ^ (s + 1) := by
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hab : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
  have hderiv : ∀ x ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2),
      HasDerivAt (fun t : ℝ => t ^ (-s)) ((-s) * x ^ (-s - 1)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    simpa using Real.hasDerivAt_rpow_const (Or.inl hxpos.ne') (p := -s)
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-s)) (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-s))
    (fun x => (-s) * x ^ (-s - 1)) hab hcont (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hdiff : ((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) = s * c ^ (-s - 1) := by
    have h1 : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
    rw [h1, div_one] at hslope
    linarith
  rw [hdiff]
  have hc_pos : 0 < c := lt_trans ha hc.1
  constructor
  · exact mul_nonneg hs.le (Real.rpow_nonneg hc_pos.le _)
  · rw [div_eq_mul_inv, ← Real.rpow_neg ha.le, show -(s + 1) = -s - 1 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have h1 : ((n : ℝ) + 1) ^ (s + 1) ≤ c ^ (s + 1) :=
      Real.rpow_le_rpow ha.le hc.1.le (by linarith)
    rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg hc_pos.le, Real.rpow_neg ha.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha _) h1

/-- L(sigma, chi_3) defined for all real sigma >= 1 via summation by parts. -/
noncomputable def Lchi3Real (σ : ℝ) : ℝ :=
  ∑' n : ℕ, partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ) - ((n : ℝ) + 2) ^ (-σ))

/-- Summability of the Abel-summed series for Lchi3Real sigma for all sigma >= 1. -/
lemma summable_Lchi3Real {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable (fun n : ℕ => partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ) - ((n : ℝ) + 2) ^ (-σ))) := by
  have hbase : Summable (fun n : ℕ => (50000 * σ) * (1 / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4))) := by
    have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ ((5 : ℝ) / 4)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4)) :=
      (summable_nat_add_iff 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2.mul_left (50000 * σ)
  refine Summable.of_norm_bounded hbase (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hdiff := rpow_diff_bound (by linarith : 0 < σ) n
  have hA := abs_partialSumA_le (n + 1)
  have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2le : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
  have hA2 : |partialSumA (n + 1)| ≤ 50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
    calc |partialSumA (n + 1)|
        ≤ 25000 * (((n + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 4) := hA
      _ ≤ 25000 * (2 * ((n : ℝ) + 1)) ^ ((3 : ℝ) / 4) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2le (by norm_num)) (by norm_num)
      _ = 25000 * (2 : ℝ) ^ ((3 : ℝ) / 4) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
          rw [Real.mul_rpow (by norm_num) hpos.le]; ring
      _ ≤ 50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
          have h2q : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
            calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          nlinarith [Real.rpow_nonneg hpos.le ((3 : ℝ) / 4)]
  have hpow_le : ((n : ℝ) + 1) ^ (2 : ℝ) ≤ ((n : ℝ) + 1) ^ (σ + 1) :=
    Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
  have hdiff2 : |((n : ℝ) + 1) ^ (-σ) - ((n : ℝ) + 2) ^ (-σ)| ≤ σ / ((n : ℝ) + 1) ^ (2 : ℝ) := by
    rw [abs_of_nonneg hdiff.1]
    exact hdiff.2.trans (div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hpos 2) hpow_le)
  calc |partialSumA (n + 1)| * |((n : ℝ) + 1) ^ (-σ) - ((n : ℝ) + 2) ^ (-σ)|
      ≤ (50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4)) * (σ / ((n : ℝ) + 1) ^ (2 : ℝ)) :=
        mul_le_mul hA2 hdiff2 (abs_nonneg _) (by positivity)
    _ = (50000 * σ) * (((n : ℝ) + 1) ^ ((3 : ℝ) / 4) / ((n : ℝ) + 1) ^ (2 : ℝ)) := by ring
    _ = (50000 * σ) * (1 / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4)) := by
        congr 1
        rw [div_eq_div_iff (Real.rpow_pos_of_pos hpos 2).ne' (Real.rpow_pos_of_pos hpos _).ne',
            one_mul, ← Real.rpow_add hpos]
        norm_num

/-- Finite Abel summation identity for any sequence f : N -> R. -/
private lemma abel_summation_range (f : ℕ → ℝ) (g : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, f (n + 1) * g (n + 1)) =
      (∑ k ∈ Finset.Icc 1 N, f k) * g (N + 1) +
      ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), f k) * (g (n + 1) - g (n + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring

/-- Summability of zeta_{Q(omega)}^{(6)}(sigma) = sum bNat(n) / n^sigma for sigma > 1,
    with explicit upper bound <= 144 / (sigma - 1) on (1, 2]. -/
lemma summable_Z6Real {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (bNat (n + 1) : ℝ) / ((n : ℝ) + 1) ^ σ) := by
  have h1 : Summable (fun n : ℕ => (36 * σ) * (1 / ((n : ℝ) + 1) ^ σ)) := by
    have hs : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ σ) :=
      Real.summable_one_div_nat_rpow.mpr hσ
    have hs1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ σ) :=
      (summable_nat_add_iff 1).mpr hs
    simpa [Nat.cast_add, Nat.cast_one] using hs1.mul_left (36 * σ)
  refine summable_of_sum_range_le (c := 72 + ∑' n : ℕ, (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ))
    (fun n => by positivity) (fun N => ?_)
  have habel := abel_summation_range (fun k => (bNat k : ℝ)) (fun k => ((k : ℝ)) ^ (-σ)) N
  have hlhs : (∑ n ∈ Finset.range N, (bNat (n + 1) : ℝ) / ((n : ℝ) + 1) ^ σ) =
      ∑ n ∈ Finset.range N, (bNat (n + 1) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast; rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  rw [hlhs, habel]
  have hB : ∀ k : ℕ, (∑ j ∈ Finset.Icc 1 k, (bNat j : ℝ)) ≤ 36 * ((k : ℝ) + 1) := by
    intro k; exact_mod_cast partialSumB_le k
  have hterm1 : (∑ k ∈ Finset.Icc 1 N, (bNat k : ℝ)) * (((N + 1 : ℕ) : ℝ) ^ (-σ)) ≤ 72 := by
    have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hpow : ((N : ℝ) + 1) ^ (-σ) ≤ ((N : ℝ) + 1) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    calc (∑ k ∈ Finset.Icc 1 N, (bNat k : ℝ)) * (((N + 1 : ℕ) : ℝ) ^ (-σ))
        ≤ (36 * ((N : ℝ) + 1)) * (((N : ℝ) + 1) ^ (-1 : ℝ)) := by
          push_cast
          exact mul_le_mul (hB N) hpow (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = 36 := by
          rw [Real.rpow_neg_one, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ 72 := by norm_num
  have hterm2 : (∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) *
        ((((n + 1 : ℕ) : ℝ) ^ (-σ)) - (((n + 2 : ℕ) : ℝ) ^ (-σ)))) ≤
      ∑' n : ℕ, (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) := by
    have hle_each : ∀ n : ℕ,
        (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) *
          ((((n + 1 : ℕ) : ℝ) ^ (-σ)) - (((n + 2 : ℕ) : ℝ) ^ (-σ))) ≤
        (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) := by
      intro n
      have hd := rpow_diff_bound (by linarith : 0 < σ) n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hB2 : (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) ≤ 72 * ((n : ℝ) + 1) := by
        have := hB (n + 1); push_cast at this; linarith
      calc (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) *
            ((((n + 1 : ℕ) : ℝ) ^ (-σ)) - (((n + 2 : ℕ) : ℝ) ^ (-σ)))
          ≤ (72 * ((n : ℝ) + 1)) * (σ / ((n : ℝ) + 1) ^ (σ + 1)) := by
            push_cast
            exact mul_le_mul hB2 hd.2 hd.1 (by positivity)
        _ = (72 * σ) * (((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (σ + 1)) := by ring
        _ = (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) := by
            congr 1
            rw [Real.rpow_add hpos, Real.rpow_one, mul_comm (((n : ℝ) + 1) ^ σ),
                div_mul_cancel_left₀ hpos.ne', one_div]
    have hsum72 : Summable (fun n : ℕ => (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ)) := by
      have := h1.mul_left 2
      refine this.congr (fun n => by ring)
    calc (∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) *
            ((((n + 1 : ℕ) : ℝ) ^ (-σ)) - (((n + 2 : ℕ) : ℝ) ^ (-σ))))
        ≤ ∑ n ∈ Finset.range N, (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) :=
          Finset.sum_le_sum (fun n _ => hle_each n)
      _ ≤ ∑' n : ℕ, (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) :=
          hsum72.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
  linarith

noncomputable def Z6Real (σ : ℝ) : ℝ :=
  ∑' n : ℕ, (bNat (n + 1) : ℝ) / ((n : ℝ) + 1) ^ σ

/-- Upper bound Z6Real sigma <= 400 / (sigma - 1) for sigma in (1, 2]. -/
lemma Z6Real_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    Z6Real σ ≤ 400 / (σ - 1) := by
  have hzeta_le : (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) ≤ 1 + 1 / (σ - 1) := by
    have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ σ) := by
      have hs : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ σ) := Real.summable_one_div_nat_rpow.mpr hσ1
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
    refine hsum.tsum_le_of_sum_range_le (fun N => ?_)
    induction N with
    | zero => simp; positivity
    | succ N _ =>
      -- Compare sum_{n=1}^N 1/(n+1)^s <= integral_1^{N+1} t^(-s) dt <= 1/(s-1)
      have hterm : ∀ k : ℕ, 1 / ((k : ℝ) + 2) ^ σ ≤
          (((k : ℝ) + 1) ^ (1 - σ) - ((k : ℝ) + 2) ^ (1 - σ)) / (σ - 1) := by
        intro k
        have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hab : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
        have hderiv : ∀ x ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
            HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * x ^ (-σ)) x := by
          intro x hx
          have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
          have h := Real.hasDerivAt_rpow_const (Or.inl hxpos.ne') (p := 1 - σ)
          simpa [show (1 - σ) - 1 = -σ by ring] using h
        have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - σ)) (Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
          fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - σ))
          (fun x => (1 - σ) * x ^ (-σ)) hab hcont (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
        have hdiff : ((k : ℝ) + 1) ^ (1 - σ) - ((k : ℝ) + 2) ^ (1 - σ) = (σ - 1) * c ^ (-σ) := by
          have h1 : ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 := by ring
          rw [h1, div_one] at hslope; linarith
        rw [hdiff, mul_div_cancel_left₀ _ (by linarith), Real.rpow_neg (lt_trans ha hc.1).le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (lt_trans ha hc.1) σ)
          (Real.rpow_le_rpow (lt_trans ha hc.1).le hc.2.le (by linarith))
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
      have htele : ∀ K : ℕ, (∑ k ∈ Finset.range K, (((k : ℝ) + 1) ^ (1 - σ) - ((k : ℝ) + 2) ^ (1 - σ)) / (σ - 1)) =
          (1 - ((K : ℝ) + 1) ^ (1 - σ)) / (σ - 1) := by
        intro K
        rw [← Finset.sum_div]
        congr 1
        induction K with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]; push_cast; ring_nf
      have hsub : (∑ k ∈ Finset.range N, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ σ) ≤
          (1 - ((N : ℝ) + 1) ^ (1 - σ)) / (σ - 1) := by
        rw [← htele N]
        refine Finset.sum_le_sum (fun k _ => ?_)
        convert hterm k using 2
        push_cast; ring_nf
      have hnn : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - σ) := Real.rpow_nonneg (by positivity) _
      have hdiv_le : (1 - ((N : ℝ) + 1) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
  have hsum_Z := summable_Z6Real hσ1
  have h72 : Summable (fun n : ℕ => (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ)) := by
    have hs : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ σ) := Real.summable_one_div_nat_rpow.mpr hσ1
    have hs1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ σ) := (summable_nat_add_iff 1).mpr hs
    simpa [Nat.cast_add, Nat.cast_one] using hs1.mul_left (72 * σ)
  have hZ_le : Z6Real σ ≤ 72 + ∑' n : ℕ, (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) := by
    refine hsum_Z.tsum_le_of_sum_range_le (fun N => ?_)
    have habel := abel_summation_range (fun k => (bNat k : ℝ)) (fun k => ((k : ℝ)) ^ (-σ)) N
    have hlhs : (∑ n ∈ Finset.range N, (bNat (n + 1) : ℝ) / ((n : ℝ) + 1) ^ σ) =
        ∑ n ∈ Finset.range N, (bNat (n + 1) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast; rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
    rw [hlhs, habel]
    have hB : ∀ k : ℕ, (∑ j ∈ Finset.Icc 1 k, (bNat j : ℝ)) ≤ 36 * ((k : ℝ) + 1) := by
      intro k; exact_mod_cast partialSumB_le k
    have hterm1 : (∑ k ∈ Finset.Icc 1 N, (bNat k : ℝ)) * (((N + 1 : ℕ) : ℝ) ^ (-σ)) ≤ 72 := by
      have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hpow : ((N : ℝ) + 1) ^ (-σ) ≤ ((N : ℝ) + 1) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      calc (∑ k ∈ Finset.Icc 1 N, (bNat k : ℝ)) * (((N + 1 : ℕ) : ℝ) ^ (-σ))
          ≤ (36 * ((N : ℝ) + 1)) * (((N : ℝ) + 1) ^ (-1 : ℝ)) := by
            push_cast
            exact mul_le_mul (hB N) hpow (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = 36 := by
            rw [Real.rpow_neg_one, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        _ ≤ 72 := by norm_num
    have hterm2 : (∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) *
          ((((n + 1 : ℕ) : ℝ) ^ (-σ)) - (((n + 2 : ℕ) : ℝ) ^ (-σ)))) ≤
        ∑' n : ℕ, (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) := by
      have hle_each : ∀ n : ℕ,
          (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) *
            ((((n + 1 : ℕ) : ℝ) ^ (-σ)) - (((n + 2 : ℕ) : ℝ) ^ (-σ))) ≤
          (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) := by
        intro n
        have hd := rpow_diff_bound (by linarith : 0 < σ) n
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hB2 : (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) ≤ 72 * ((n : ℝ) + 1) := by
          have := hB (n + 1); push_cast at this; linarith
        calc (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) *
              ((((n + 1 : ℕ) : ℝ) ^ (-σ)) - (((n + 2 : ℕ) : ℝ) ^ (-σ)))
            ≤ (72 * ((n : ℝ) + 1)) * (σ / ((n : ℝ) + 1) ^ (σ + 1)) := by
              push_cast
              exact mul_le_mul hB2 hd.2 hd.1 (by positivity)
          _ = (72 * σ) * (((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (σ + 1)) := by ring
          _ = (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) := by
              congr 1
              rw [Real.rpow_add hpos, Real.rpow_one, mul_comm (((n : ℝ) + 1) ^ σ),
                  div_mul_cancel_left₀ hpos.ne', one_div]
      calc (∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), (bNat k : ℝ)) *
              ((((n + 1 : ℕ) : ℝ) ^ (-σ)) - (((n + 2 : ℕ) : ℝ) ^ (-σ))))
          ≤ ∑ n ∈ Finset.range N, (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) :=
            Finset.sum_le_sum (fun n _ => hle_each n)
        _ ≤ ∑' n : ℕ, (72 * σ) * (1 / ((n : ℝ) + 1) ^ σ) :=
            h72.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
    linarith
  rw [tsum_mul_left] at hZ_le
  have h1 : 72 + 72 * σ * (1 + 1 / (σ - 1)) ≤ 400 / (σ - 1) := by
    have hpos : 0 < σ - 1 := by linarith
    rw [le_div_iff₀ hpos]
    have h2 : (72 + 72 * σ * (1 + 1 / (σ - 1))) * (σ - 1) =
        72 * (σ - 1) + 72 * σ * (σ - 1) + 72 * σ := by field_simp [hpos.ne']; ring
    rw [h2]
    nlinarith
  have hmul : 72 * σ * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ ≤ 72 * σ * (1 + 1 / (σ - 1)) :=
    mul_le_mul_of_nonneg_left hzeta_le (by positivity)
  linarith

/-- For sigma > 1, aReal(n) / n^sigma is summable and its sum equals Lchi3Real sigma. -/
lemma summable_aReal_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => aReal (n + 1) / ((n : ℝ) + 1) ^ σ) := by
  refine Summable.of_norm_bounded (summable_Z6Real hσ) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by positivity) σ)]
  exact div_le_div_of_nonneg_right (abs_aReal_le_bNat (n + 1)) (by positivity)

lemma Lchi3Real_eq_tsum {σ : ℝ} (hσ : 1 < σ) :
    Lchi3Real σ = ∑' n : ℕ, aReal (n + 1) / ((n : ℝ) + 1) ^ σ := by
  have h1 := (summable_aReal_div_rpow hσ).hasSum.tendsto_sum_nat
  have h2 := (summable_Lchi3Real hσ.le).hasSum.tendsto_sum_nat
  -- Boundary term partialSumA N * (N + 1)^(-sigma) -> 0
  have hbd : Filter.Tendsto (fun N : ℕ => partialSumA N * ((N : ℝ) + 1) ^ (-σ)) Filter.atTop (nhds 0) := by
    have hbound : ∀ N : ℕ, ‖partialSumA N * ((N : ℝ) + 1) ^ (-σ)‖ ≤
        25000 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4 - σ) := by
      intro N
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      calc |partialSumA N| * ((N : ℝ) + 1) ^ (-σ)
          ≤ (25000 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4)) * ((N : ℝ) + 1) ^ (-σ) :=
            mul_le_mul_of_nonneg_right (abs_partialSumA_le N) (Real.rpow_nonneg (by positivity) _)
        _ = 25000 * (((N : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((N : ℝ) + 1) ^ (-σ)) := by ring
        _ = 25000 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4 - σ) := by
            rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
    have ht0 : Filter.Tendsto (fun N : ℕ => 25000 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 4 - σ))
        Filter.atTop (nhds 0) := by
      have hneg : (3 : ℝ) / 4 - σ < 0 := by linarith
      have ht : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ ((3 : ℝ) / 4 - σ)) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(3 / 4 - σ))).comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        |> fun h => by simpa [Function.comp_def, neg_neg] using h
      simpa using ht.const_mul 25000
    exact squeeze_zero_norm hbound ht0
  have hsum_eq : (fun N : ℕ => ∑ n ∈ Finset.range N, aReal (n + 1) / ((n : ℝ) + 1) ^ σ) =
      fun N : ℕ => partialSumA N * ((N : ℝ) + 1) ^ (-σ) +
        ∑ n ∈ Finset.range N, partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ) - ((n : ℝ) + 2) ^ (-σ)) := by
    funext N
    have habel := abel_summation_range aReal (fun k => ((k : ℝ)) ^ (-σ)) N
    have hlhs : (∑ n ∈ Finset.range N, aReal (n + 1) / ((n : ℝ) + 1) ^ σ) =
        ∑ n ∈ Finset.range N, aReal (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast; rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
    rw [hlhs, habel]
    unfold partialSumA
    push_cast; rfl
  rw [hsum_eq] at h1
  have h1' : Filter.Tendsto (fun N : ℕ => partialSumA N * ((N : ℝ) + 1) ^ (-σ) +
        ∑ n ∈ Finset.range N, partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ) - ((n : ℝ) + 2) ^ (-σ)))
      Filter.atTop (nhds (0 + Lchi3Real σ)) := hbd.add h2
  rw [zero_add] at h1'
  exact tendsto_nhds_unique h1' h1

/-- Uniform Lipschitz bound for Lchi3Real on [1, 10]. -/
lemma Lchi3Real_lipschitz_on_Icc :
    ∃ M : ℝ, 0 < M ∧ ∀ σ₁ ∈ Set.Icc (1 : ℝ) 10, ∀ σ₂ ∈ Set.Icc (1 : ℝ) 10,
      |Lchi3Real σ₁ - Lchi3Real σ₂| ≤ M * |σ₁ - σ₂| := by
  -- For each n, |(n+1)^(-s1) - (n+2)^(-s1) - ((n+1)^(-s2) - (n+2)^(-s2))| <= |s1-s2| * (1 + 10 log(n+2)) / (n+1)^2
  have hlog_bound : ∀ n : ℕ, 1 + 10 * Real.log ((n : ℝ) + 2) ≤ 200 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlog_le : Real.log ((n : ℝ) + 2) ≤ 8 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 8) := by
      have h1 : Real.log (((n : ℝ) + 2) ^ ((1 : ℝ) / 8)) ≤ ((n : ℝ) + 2) ^ ((1 : ℝ) / 8) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) _)).trans (by linarith)
      rw [Real.log_rpow (by positivity)] at h1
      linarith
    have h2le : ((n : ℝ) + 2) ^ ((1 : ℝ) / 8) ≤ 2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) := by
      have hle : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
      calc ((n : ℝ) + 2) ^ ((1 : ℝ) / 8)
          ≤ (2 * ((n : ℝ) + 1)) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 8) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) :=
            Real.mul_rpow (by norm_num) hpos.le
        _ ≤ 2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) := by
            have h2e : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
              calc (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            nlinarith [Real.rpow_nonneg hpos.le ((1 : ℝ) / 8)]
    have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) :=
      Real.one_le_rpow hge1 (by norm_num)
    linarith
  have hsum_maj : Summable (fun n : ℕ => (10000000 : ℝ) * (1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8))) := by
    have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ ((9 : ℝ) / 8)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ ((9 : ℝ) / 8)) :=
      (summable_nat_add_iff 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2.mul_left 10000000
  set M : ℝ := 1 + ∑' n : ℕ, (10000000 : ℝ) * (1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8))
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑' n : ℕ, (10000000 : ℝ) * (1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8)) :=
      tsum_nonneg (fun n => by positivity)
    linarith
  refine ⟨M, hM_pos, fun σ₁ h1 σ₂ h2 => ?_⟩
  unfold Lchi3Real
  rw [← (summable_Lchi3Real h1.1).tsum_sub (summable_Lchi3Real h2.1)]
  have hstep : ∀ n : ℕ,
      ‖partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₁) - ((n : ℝ) + 2) ^ (-σ₁)) -
       partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₂) - ((n : ℝ) + 2) ^ (-σ₂))‖ ≤
      |σ₁ - σ₂| * ((10000000 : ℝ) * (1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8))) := by
    intro n
    have hfac : partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₁) - ((n : ℝ) + 2) ^ (-σ₁)) -
        partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₂) - ((n : ℝ) + 2) ^ (-σ₂)) =
        partialSumA (n + 1) * ((((n : ℝ) + 1) ^ (-σ₁) - ((n : ℝ) + 1) ^ (-σ₂)) -
          (((n : ℝ) + 2) ^ (-σ₁) - ((n : ℝ) + 2) ^ (-σ₂))) := by ring
    rw [hfac, Real.norm_eq_abs, abs_mul]
    -- Apply MVT in x on [n+1, n+2] to f(x) = x^(-s1) - x^(-s2)
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hab : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
    have hf_deriv : ∀ x ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2),
        HasDerivAt (fun t : ℝ => t ^ (-σ₁) - t ^ (-σ₂))
          ((-σ₁) * x ^ (-σ₁ - 1) - (-σ₂) * x ^ (-σ₂ - 1)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      exact (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne') (p := -σ₁)).sub
        (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne') (p := -σ₂))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-σ₁) - t ^ (-σ₂))
      (fun x => (-σ₁) * x ^ (-σ₁ - 1) - (-σ₂) * x ^ (-σ₂ - 1)) hab
      (fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hf_deriv x ⟨hx.1.le, hx.2.le⟩)
    have hc_pos : 0 < c := lt_trans ha hc.1
    have hc_ge1 : 1 ≤ c := by linarith [hc.1, Nat.cast_nonneg (α := ℝ) n]
    have hdiff_eq : (((n : ℝ) + 1) ^ (-σ₁) - ((n : ℝ) + 1) ^ (-σ₂)) -
        (((n : ℝ) + 2) ^ (-σ₁) - ((n : ℝ) + 2) ^ (-σ₂)) =
        σ₁ * c ^ (-σ₁ - 1) - σ₂ * c ^ (-σ₂ - 1) := by
      have h1' : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
      rw [h1', div_one] at hslope; linarith
    rw [hdiff_eq]
    -- Apply MVT in s to h(s) = s * c^(-s - 1) between min(s1, s2) and max(s1, s2)
    have hh_bound : |σ₁ * c ^ (-σ₁ - 1) - σ₂ * c ^ (-σ₂ - 1)| ≤
        |σ₁ - σ₂| * ((1 + 10 * Real.log ((n : ℝ) + 2)) / ((n : ℝ) + 1) ^ (2 : ℝ)) := by
      by_cases heq : σ₁ = σ₂
      · subst heq; simp
      · have hh_deriv : ∀ s : ℝ,
            HasDerivAt (fun s : ℝ => s * c ^ (-s - 1))
              ((1 - s * Real.log c) * c ^ (-s - 1)) s := by
          intro s
          have hd1 : HasDerivAt (fun s : ℝ => -s - 1) (-1) s := by
            simpa using (hasDerivAt_id s).neg.sub_const 1
          have hd2 := hd1.const_rpow hc_pos
          have hd3 := (hasDerivAt_id s).mul hd2
          convert hd3 using 1
          · funext t; simp
          · simp; ring
        have hstep_lt : ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 10 →
            |b * c ^ (-b - 1) - a * c ^ (-a - 1)| ≤
              (b - a) * ((1 + 10 * Real.log ((n : ℝ) + 2)) / ((n : ℝ) + 1) ^ (2 : ℝ)) := by
          intro a b ha1 hab' hb10
          obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s * c ^ (-s - 1))
            (fun s => (1 - s * Real.log c) * c ^ (-s - 1)) hab'
            (fun s _ => (hh_deriv s).continuousAt.continuousWithinAt)
            (fun s _ => hh_deriv s)
          have hsub : b * c ^ (-b - 1) - a * c ^ (-a - 1) =
              (b - a) * ((1 - ξ * Real.log c) * c ^ (-ξ - 1)) := by
            have hne : b - a ≠ 0 := by linarith
            exact ((eq_div_iff hne).mp hs).symm.trans (mul_comm _ _)
          rw [hsub, abs_mul, abs_of_pos (by linarith)]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc_pos.le _)]
          have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg hc_ge1
          have hlog_le : Real.log c ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log hc_pos hc.2.le
          have hlog2_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hf1 : |1 - ξ * Real.log c| ≤ 1 + 10 * Real.log ((n : ℝ) + 2) := by
            rw [abs_le]; constructor <;> nlinarith [hξ.1, hξ.2]
          have hf2 : c ^ (-ξ - 1) ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℝ) := by
            calc c ^ (-ξ - 1) ≤ c ^ (-2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hc_ge1 (by linarith [hξ.1])
              _ = 1 / c ^ (2 : ℝ) := by rw [Real.rpow_neg hc_pos.le, one_div]
              _ ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℝ) :=
                  one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha 2)
                    (Real.rpow_le_rpow ha.le hc.1.le (by norm_num))
          calc |1 - ξ * Real.log c| * c ^ (-ξ - 1)
              ≤ (1 + 10 * Real.log ((n : ℝ) + 2)) * (1 / ((n : ℝ) + 1) ^ (2 : ℝ)) :=
                mul_le_mul hf1 hf2 (Real.rpow_nonneg hc_pos.le _) (by linarith)
            _ = (1 + 10 * Real.log ((n : ℝ) + 2)) / ((n : ℝ) + 1) ^ (2 : ℝ) := by ring
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [abs_sub_comm (σ₁ * _), abs_sub_comm σ₁ σ₂, abs_of_pos (sub_pos.mpr hlt)]
          exact hstep_lt σ₁ σ₂ h1.1 hlt h2.2
        · rw [abs_of_pos (sub_pos.mpr hgt)]
          exact hstep_lt σ₂ σ₁ h2.1 hgt h1.2
    have hA2 : |partialSumA (n + 1)| ≤ 50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
      have hA := abs_partialSumA_le (n + 1)
      have h2le : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
      calc |partialSumA (n + 1)|
          ≤ 25000 * (((n + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 4) := hA
        _ ≤ 25000 * (2 * ((n : ℝ) + 1)) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2le (by norm_num)) (by norm_num)
        _ = 25000 * (2 : ℝ) ^ ((3 : ℝ) / 4) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
            rw [Real.mul_rpow (by norm_num) ha.le]; ring
        _ ≤ 50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
            have h2q : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
              calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            nlinarith [Real.rpow_nonneg ha.le ((3 : ℝ) / 4)]
    calc |partialSumA (n + 1)| * |σ₁ * c ^ (-σ₁ - 1) - σ₂ * c ^ (-σ₂ - 1)|
        ≤ (50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4)) *
            (|σ₁ - σ₂| * ((1 + 10 * Real.log ((n : ℝ) + 2)) / ((n : ℝ) + 1) ^ (2 : ℝ))) :=
          mul_le_mul hA2 hh_bound (abs_nonneg _) (by positivity)
      _ ≤ (50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4)) *
            (|σ₁ - σ₂| * ((200 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 8)) / ((n : ℝ) + 1) ^ (2 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hlog_bound n) (by positivity)) (abs_nonneg _)) (by positivity)
      _ = |σ₁ - σ₂| * ((10000000 : ℝ) * ((((n : ℝ) + 1) ^ ((3 : ℝ) / 4) *
            ((n : ℝ) + 1) ^ ((1 : ℝ) / 8)) / ((n : ℝ) + 1) ^ (2 : ℝ))) := by ring
      _ = |σ₁ - σ₂| * ((10000000 : ℝ) * (1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8))) := by
          congr 2
          rw [← Real.rpow_add ha, div_eq_div_iff (Real.rpow_pos_of_pos ha 2).ne'
              (Real.rpow_pos_of_pos ha _).ne', one_mul, ← Real.rpow_add ha]
          norm_num
  have hsum_abs : Summable (fun n : ℕ =>
      ‖partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₁) - ((n : ℝ) + 2) ^ (-σ₁)) -
       partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₂) - ((n : ℝ) + 2) ^ (-σ₂))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hstep (hsum_maj.mul_left |σ₁ - σ₂|)
  calc |∑' n : ℕ, (partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₁) - ((n : ℝ) + 2) ^ (-σ₁)) -
          partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₂) - ((n : ℝ) + 2) ^ (-σ₂)))|
      ≤ ∑' n : ℕ, ‖partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₁) - ((n : ℝ) + 2) ^ (-σ₁)) -
          partialSumA (n + 1) * (((n : ℝ) + 1) ^ (-σ₂) - ((n : ℝ) + 2) ^ (-σ₂))‖ := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
    _ ≤ ∑' n : ℕ, |σ₁ - σ₂| * ((10000000 : ℝ) * (1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8))) :=
        hsum_abs.tsum_le_tsum hstep (hsum_maj.mul_left |σ₁ - σ₂|)
    _ = |σ₁ - σ₂| * ∑' n : ℕ, (10000000 : ℝ) * (1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8)) := tsum_mul_left
    _ ≤ M * |σ₁ - σ₂| := by dsimp [M]; nlinarith [abs_nonneg (σ₁ - σ₂)]

/-! ### 3. Dirichlet Series Product & Positivity L(1, chi_3) > 0 -/

/-- General Dirichlet-series multiplication identity:
    (sum f(m)/m^s) * (sum g(k)/k^s) = sum (dirConv f g)(n)/n^s for absolutely convergent series. -/
private lemma dirichlet_tsum_mul {f g : ℕ → ℝ} {σ : ℝ}
    (hf : Summable (fun m : ℕ => ‖f (m + 1) / ((m : ℝ) + 1) ^ σ‖))
    (hg : Summable (fun k : ℕ => ‖g (k + 1) / ((k : ℝ) + 1) ^ σ‖)) :
    (∑' m : ℕ, f (m + 1) / ((m : ℝ) + 1) ^ σ) * (∑' k : ℕ, g (k + 1) / ((k : ℝ) + 1) ^ σ) =
      ∑' n : ℕ, dirConv f g (n + 1) / ((n : ℝ) + 1) ^ σ ∧
    Summable (fun n : ℕ => ‖dirConv f g (n + 1) / ((n : ℝ) + 1) ^ σ‖) := by
  have hprod : Summable (fun p : ℕ × ℕ =>
      (f (p.1 + 1) / ((p.1 : ℝ) + 1) ^ σ) * (g (p.2 + 1) / ((p.2 : ℝ) + 1) ^ σ)) :=
    Summable.of_norm (by
      simpa only [norm_mul] using hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  have hprod_norm : Summable (fun p : ℕ × ℕ =>
      ‖(f (p.1 + 1) / ((p.1 : ℝ) + 1) ^ σ) * (g (p.2 + 1) / ((p.2 : ℝ) + 1) ^ σ)‖) := by
    simpa only [norm_mul] using hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hmul : (∑' m : ℕ, f (m + 1) / ((m : ℝ) + 1) ^ σ) * (∑' k : ℕ, g (k + 1) / ((k : ℝ) + 1) ^ σ) =
      ∑' p : ℕ × ℕ, (f (p.1 + 1) / ((p.1 : ℝ) + 1) ^ σ) * (g (p.2 + 1) / ((p.2 : ℝ) + 1) ^ σ) :=
    tsum_mul_tsum_of_summable_norm hf hg
  -- Group pairs (m, k) by fiber phi(m, k) = (m + 1) * (k + 1) - 1
  let φ : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
  have hfiber : ∀ n : ℕ,
      (∑' p : {p : ℕ × ℕ // φ p = n},
        (f (p.1.1 + 1) / ((p.1.1 : ℝ) + 1) ^ σ) * (g (p.1.2 + 1) / ((p.1.2 : ℝ) + 1) ^ σ)) =
      dirConv f g (n + 1) / ((n : ℝ) + 1) ^ σ := by
    intro n
    let S : Finset (ℕ × ℕ) := (n + 1).divisors.image (fun d => (d - 1, (n + 1) / d - 1))
    have hS_eq : ∀ p : ℕ × ℕ, p ∈ S ↔ φ p = n := by
      rintro ⟨m, k⟩
      simp only [S, mem_image, Nat.mem_divisors, ne_eq, Nat.succ_ne_zero, not_false_eq_true, and_true, φ]
      constructor
      · rintro ⟨d, hd, heq⟩
        rcases Prod.mk.inj heq with ⟨hm, hk⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
        have hq_pos : 0 < (n + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd) hd_pos
        rw [← hm, ← hk, Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd]
        omega
      · intro h
        have h1 : (m + 1) * (k + 1) = n + 1 := by
          have : 1 ≤ (m + 1) * (k + 1) := by nlinarith
          omega
        refine ⟨m + 1, ⟨k + 1, h1.symm⟩, Prod.ext (by omega) ?_⟩
        have hdiv : (n + 1) / (m + 1) = k + 1 := by rw [← h1, Nat.mul_div_cancel_left _ (Nat.succ_pos m)]
        rw [hdiv]; omega
    have htsum_eq : (∑' p : {p : ℕ × ℕ // φ p = n},
          (f (p.1.1 + 1) / ((p.1.1 : ℝ) + 1) ^ σ) * (g (p.1.2 + 1) / ((p.1.2 : ℝ) + 1) ^ σ)) =
        ∑ p ∈ S, (f (p.1 + 1) / ((p.1 : ℝ) + 1) ^ σ) * (g (p.2 + 1) / ((p.2 : ℝ) + 1) ^ σ) := by
      rw [← Finset.tsum_subtype' S]
      exact (Equiv.tsum_eq (Equiv.subtypeEquivRight hS_eq) _).symm
    rw [htsum_eq]
    have hinj : Set.InjOn (fun d => (d - 1, (n + 1) / d - 1)) ((n + 1).divisors : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      have h1pos : 0 < d1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_coe.mp hd1)) (Nat.succ_pos n)
      have h2pos : 0 < d2 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_coe.mp hd2)) (Nat.succ_pos n)
      have h1 := (Prod.mk.inj heq).1
      omega
    dsimp only [S]
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    unfold dirConv
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hddvd := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hddvd (Nat.succ_pos n)
    have hq_pos : 0 < (n + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hddvd) hd_pos
    have hd_r : (((d - 1 : ℕ) : ℝ) + 1) = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd_pos
    have hq_r : ((((n + 1) / d - 1 : ℕ) : ℝ) + 1) = (((n + 1) / d : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hq_pos
    dsimp only
    rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, hd_r, hq_r]
    have hmul_r : ((d : ℝ) * (((n + 1) / d : ℕ) : ℝ)) = (n : ℝ) + 1 := by
      have : d * ((n + 1) / d) = n + 1 := Nat.mul_div_cancel' hddvd
      exact_mod_cast this
    rw [div_mul_div_comm, ← Real.mul_rpow (by positivity) (by positivity), hmul_r]
  let F : ℕ × ℕ → ℝ := fun p =>
    (f (p.1 + 1) / ((p.1 : ℝ) + 1) ^ σ) * (g (p.2 + 1) / ((p.2 : ℝ) + 1) ^ σ)
  have hprodF : Summable F := hprod
  have hprod_normF : Summable (fun p => ‖F p‖) := hprod_norm
  have hprod_sig : Summable (F ∘ Equiv.sigmaFiberEquiv φ) :=
    (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hprodF
  have hprod_norm_sig : Summable ((fun p => ‖F p‖) ∘ Equiv.sigmaFiberEquiv φ) :=
    (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hprod_normF
  constructor
  · calc (∑' m : ℕ, f (m + 1) / ((m : ℝ) + 1) ^ σ) * (∑' k : ℕ, g (k + 1) / ((k : ℝ) + 1) ^ σ)
        = ∑' p : ℕ × ℕ, F p := hmul
      _ = ∑' q : Σ n : ℕ, {p : ℕ × ℕ // φ p = n}, (F ∘ Equiv.sigmaFiberEquiv φ) q :=
          ((Equiv.sigmaFiberEquiv φ).tsum_eq F).symm
      _ = ∑' n : ℕ, ∑' p : {p : ℕ × ℕ // φ p = n}, F p.1 :=
          hprod_sig.tsum_sigma' (fun n => hprodF.subtype _)
      _ = ∑' n : ℕ, dirConv f g (n + 1) / ((n : ℝ) + 1) ^ σ := tsum_congr hfiber
  · have hfn : Summable (fun n : ℕ => ∑' p : {p : ℕ × ℕ // φ p = n}, ‖F p.1‖) :=
      (hprod_norm_sig.hasSum.sigma (fun n => (hprod_normF.subtype _).hasSum)).summable
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hfn
    rw [← hfiber n]
    exact norm_tsum_le_tsum_norm (hprod_normF.subtype _)

/-- For every sigma > 1, Z6Real sigma * (Lchi3Real sigma)^2 >= 1. -/
lemma Z6Real_mul_Lchi3Real_sq_ge_one {σ : ℝ} (hσ : 1 < σ) :
    1 ≤ Z6Real σ * (Lchi3Real σ) ^ 2 := by
  have ha_norm : Summable (fun n : ℕ => ‖aReal (n + 1) / ((n : ℝ) + 1) ^ σ‖) :=
    (summable_aReal_div_rpow hσ).norm
  have hb_norm : Summable (fun n : ℕ => ‖(bNat (n + 1) : ℝ) / ((n : ℝ) + 1) ^ σ‖) :=
    (summable_Z6Real hσ).norm
  obtain ⟨haa_eq, haa_norm⟩ :=
    dirichlet_tsum_mul (f := aReal) (g := aReal) ha_norm ha_norm
  obtain ⟨hbaa_eq, hbaa_norm⟩ :=
    dirichlet_tsum_mul (f := fun k => (bNat k : ℝ)) (g := dirConv aReal aReal) hb_norm haa_norm
  have hprod : Z6Real σ * (Lchi3Real σ) ^ 2 =
      ∑' n : ℕ, dirConv (fun k => (bNat k : ℝ)) (dirConv aReal aReal) (n + 1) / ((n : ℝ) + 1) ^ σ := by
    rw [sq, Lchi3Real_eq_tsum hσ, haa_eq]
    exact hbaa_eq
  rw [hprod]
  have hsum_c : Summable (fun n : ℕ =>
      dirConv (fun k => (bNat k : ℝ)) (dirConv aReal aReal) (n + 1) / ((n : ℝ) + 1) ^ σ) :=
    Summable.of_norm hbaa_norm
  have h0 : dirConv (fun k => (bNat k : ℝ)) (dirConv aReal aReal) (0 + 1) / (((0 : ℕ) : ℝ) + 1) ^ σ = 1 := by
    change cReal 1 / (((0 : ℕ) : ℝ) + 1) ^ σ = 1
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one, cReal_one]
  calc (1 : ℝ)
      = dirConv (fun k => (bNat k : ℝ)) (dirConv aReal aReal) (0 + 1) / (((0 : ℕ) : ℝ) + 1) ^ σ := h0.symm
    _ = ∑ n ∈ ({0} : Finset ℕ),
          dirConv (fun k => (bNat k : ℝ)) (dirConv aReal aReal) (n + 1) / ((n : ℝ) + 1) ^ σ := by
        rw [Finset.sum_singleton]
    _ ≤ ∑' n : ℕ,
          dirConv (fun k => (bNat k : ℝ)) (dirConv aReal aReal) (n + 1) / ((n : ℝ) + 1) ^ σ :=
        hsum_c.sum_le_tsum {0} (fun n _ => div_nonneg (cReal_nonneg (n + 1)) (by positivity))

/-- Lchi3Real 1 != 0. -/
lemma Lchi3Real_one_ne_zero : Lchi3Real 1 ≠ 0 := by
  intro h0
  obtain ⟨M, hM_pos, hLip⟩ := Lchi3Real_lipschitz_on_Icc
  set ε : ℝ := min 1 (1 / (800 * M ^ 2 + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ 1 / (800 * M ^ 2 + 1) := min_le_right _ _
  set σ : ℝ := 1 + ε
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hZ := Z6Real_le hσ1 hσ2
  have hL : |Lchi3Real σ| ≤ M * ε := by
    have h := hLip σ ⟨hσ1.le, by linarith⟩ 1 ⟨le_rfl, by norm_num⟩
    rw [h0, sub_zero, show σ - 1 = ε by dsimp [σ]; ring, abs_of_pos hε_pos] at h
    exact h
  have hsq : (Lchi3Real σ) ^ 2 ≤ (M * ε) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hL 2
  have hge1 := Z6Real_mul_Lchi3Real_sq_ge_one hσ1
  have hZ_nn : 0 ≤ Z6Real σ := tsum_nonneg (fun n => by positivity)
  have hupp : Z6Real σ * (Lchi3Real σ) ^ 2 ≤ 400 * M ^ 2 * ε := by
    calc Z6Real σ * (Lchi3Real σ) ^ 2
        ≤ (400 / (σ - 1)) * (M * ε) ^ 2 :=
          mul_le_mul hZ hsq (sq_nonneg _) (by positivity)
      _ = 400 * M ^ 2 * ε := by
          rw [show σ - 1 = ε by dsimp [σ]; ring]
          field_simp [hε_pos.ne']
  have hlt1 : 400 * M ^ 2 * ε < 1 := by
    calc 400 * M ^ 2 * ε ≤ 400 * M ^ 2 * (1 / (800 * M ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hε_le2 (by positivity)
      _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]
          nlinarith
  linarith

/-- Lchi3Real 10 > 0 by direct tail domination. -/
private lemma Lchi3Real_ten_pos : 0 < Lchi3Real 10 := by
  rw [Lchi3Real_eq_tsum (by norm_num : (1 : ℝ) < 10)]
  have hsum := summable_aReal_div_rpow (by norm_num : (1 : ℝ) < 10)
  rw [hsum.tsum_eq_zero_add]
  have h0 : aReal (0 + 1) / (((0 : ℕ) : ℝ) + 1) ^ (10 : ℝ) = 1 := by simp [aReal_one]
  rw [h0]
  have htail_le : |∑' n : ℕ, aReal (n + 2) / ((n : ℝ) + 2) ^ (10 : ℝ)| ≤ (1 : ℝ) / 2 := by
    have hsum_tail : Summable (fun n : ℕ => ‖aReal (n + 2) / ((n : ℝ) + 2) ^ (10 : ℝ)‖) := by
      have h1 := ((summable_nat_add_iff 1).mpr hsum.norm)
      refine h1.congr (fun n => ?_); push_cast; ring_nf
    have hmaj : Summable (fun n : ℕ => (72 : ℝ) / ((n : ℝ) + 2) ^ (9 : ℝ)) := by
      have hs : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ (9 : ℝ)) :=
        Real.summable_one_div_nat_rpow.mpr (by norm_num)
      have hs2 := (summable_nat_add_iff 2).mpr hs
      refine (hs2.mul_left 72).congr (fun n => ?_); push_cast; ring
    have hle_each : ∀ n : ℕ,
        ‖aReal (n + 2) / ((n : ℝ) + 2) ^ (10 : ℝ)‖ ≤ 72 / ((n : ℝ) + 2) ^ (9 : ℝ) := by
      intro n
      have hB := partialSumB_le (n + 2)
      have hb_le : (bNat (n + 2) : ℝ) ≤ 72 * ((n : ℝ) + 2) := by
        have h1 : bNat (n + 2) ≤ partialSumB (n + 2) := by
          unfold partialSumB
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have h1r : (bNat (n + 2) : ℝ) ≤ (partialSumB (n + 2) : ℝ) := by exact_mod_cast h1
        have h2 : (36 : ℝ) * (((n + 2 : ℕ) : ℝ) + 1) ≤ 72 * ((n : ℝ) + 2) := by push_cast; linarith
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by positivity) 10)]
      calc |aReal (n + 2)| / ((n : ℝ) + 2) ^ (10 : ℝ)
          ≤ (bNat (n + 2) : ℝ) / ((n : ℝ) + 2) ^ (10 : ℝ) :=
            div_le_div_of_nonneg_right (abs_aReal_le_bNat (n + 2)) (by positivity)
        _ ≤ (72 * ((n : ℝ) + 2)) / ((n : ℝ) + 2) ^ (10 : ℝ) :=
            div_le_div_of_nonneg_right hb_le (by positivity)
        _ = 72 / ((n : ℝ) + 2) ^ (9 : ℝ) := by
            have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            rw [show (10 : ℝ) = 9 + 1 by norm_num, Real.rpow_add hpos, Real.rpow_one,
                mul_comm (72 : ℝ), mul_comm (((n : ℝ) + 2) ^ (9 : ℝ)),
                mul_div_mul_left _ _ hpos.ne']
    -- Bound sum_{n >= 0} 72 / (n+2)^9 <= 72 * (1/2^9 + 1/(8 * 2^8)) = 72 * 9 / 4096 < 1/2
    have hsum_le : (∑' n : ℕ, (72 : ℝ) / ((n : ℝ) + 2) ^ (9 : ℝ)) ≤ (1 : ℝ) / 2 := by
      refine hmaj.tsum_le_of_sum_range_le (fun N => ?_)
      have hterm : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ (9 : ℝ) ≤
          (((k : ℝ) + 1) ^ (-8 : ℝ) - ((k : ℝ) + 2) ^ (-8 : ℝ)) / 8 := by
        intro k
        have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hab : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
        have hderiv : ∀ x ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
            HasDerivAt (fun t : ℝ => t ^ (-8 : ℝ)) ((-8 : ℝ) * x ^ (-9 : ℝ)) x := by
          intro x hx
          have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
          simpa [show (-8 : ℝ) - 1 = -9 by norm_num] using
            Real.hasDerivAt_rpow_const (Or.inl hxpos.ne') (p := (-8 : ℝ))
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-8 : ℝ))
          (fun x => (-8 : ℝ) * x ^ (-9 : ℝ)) hab
          (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
          (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
        have hdiff : ((k : ℝ) + 1) ^ (-8 : ℝ) - ((k : ℝ) + 2) ^ (-8 : ℝ) = 8 * c ^ (-9 : ℝ) := by
          have h1 : ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 := by ring
          rw [h1, div_one] at hslope; linarith
        rw [hdiff, mul_div_cancel_left₀ _ (by norm_num), Real.rpow_neg (lt_trans ha hc.1).le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (lt_trans ha hc.1) 9)
          (Real.rpow_le_rpow (lt_trans ha hc.1).le hc.2.le (by norm_num))
      -- Split k = 0 from k >= 1
      cases N with
      | zero => simp
      | succ N =>
        rw [Finset.sum_range_succ']
        have h0' : (72 : ℝ) / (((0 : ℕ) : ℝ) + 2) ^ (9 : ℝ) = 72 / 512 := by norm_num
        rw [h0']
        have hrest : (∑ k ∈ Finset.range N, (72 : ℝ) / (((k + 1 : ℕ) : ℝ) + 2) ^ (9 : ℝ)) ≤
            72 * ((((0 : ℝ) + 2) ^ (-8 : ℝ)) / 8) := by
          have htele : (∑ k ∈ Finset.range N, ((((k : ℝ) + 2) ^ (-8 : ℝ) - ((k : ℝ) + 3) ^ (-8 : ℝ)) / 8)) =
              (((2 : ℝ) ^ (-8 : ℝ)) - ((N : ℝ) + 2) ^ (-8 : ℝ)) / 8 := by
            rw [← Finset.sum_div]; congr 1
            induction N with
            | zero => simp
            | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring_nf
          have hle_sum : (∑ k ∈ Finset.range N, (72 : ℝ) / (((k + 1 : ℕ) : ℝ) + 2) ^ (9 : ℝ)) ≤
              72 * (∑ k ∈ Finset.range N, ((((k : ℝ) + 2) ^ (-8 : ℝ) - ((k : ℝ) + 3) ^ (-8 : ℝ)) / 8)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum (fun k _ => ?_)
            have hk := hterm (k + 1)
            push_cast at hk ⊢
            have h1 : (k : ℝ) + 1 + 2 = (k : ℝ) + 3 := by ring
            have h2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
            rw [h1, h2] at hk
            rw [h1]
            rw [← mul_one_div (72 : ℝ)]
            exact mul_le_mul_of_nonneg_left hk (by norm_num)
          rw [htele] at hle_sum
          have hnn : (0 : ℝ) ≤ ((N : ℝ) + 2) ^ (-8 : ℝ) := Real.rpow_nonneg (by positivity) _
          have hle2 : (((2 : ℝ) ^ (-8 : ℝ)) - ((N : ℝ) + 2) ^ (-8 : ℝ)) / 8 ≤ ((2 : ℝ) ^ (-8 : ℝ)) / 8 :=
            div_le_div_of_nonneg_right (by linarith) (by norm_num)
          simpa using hle_sum.trans (mul_le_mul_of_nonneg_left hle2 (by norm_num))
        have hnum : (72 : ℝ) * ((((0 : ℝ) + 2) ^ (-8 : ℝ)) / 8) = 9 / 256 := by
          rw [zero_add, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        linarith
    calc |∑' n : ℕ, aReal (n + 2) / ((n : ℝ) + 2) ^ (10 : ℝ)|
        ≤ ∑' n : ℕ, ‖aReal (n + 2) / ((n : ℝ) + 2) ^ (10 : ℝ)‖ := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_tail
      _ ≤ ∑' n : ℕ, (72 : ℝ) / ((n : ℝ) + 2) ^ (9 : ℝ) :=
          hsum_tail.tsum_le_tsum hle_each hmaj
      _ ≤ (1 : ℝ) / 2 := hsum_le
  have hshift : (∑' n : ℕ, aReal (n + 1 + 1) / ((↑(n + 1) : ℝ) + 1) ^ (10 : ℝ)) =
      ∑' n : ℕ, aReal (n + 2) / ((n : ℝ) + 2) ^ (10 : ℝ) := by
    refine tsum_congr (fun n => ?_); push_cast; ring_nf
  rw [hshift]
  linarith [(abs_le.mp htail_le).1]

/-- Main positivity theorem: L(1, chi_3) > 0. -/
theorem Lchi3Real_one_pos : 0 < Lchi3Real 1 := by
  by_contra hle
  push Not at hle
  have hlt : Lchi3Real 1 < 0 := lt_of_le_of_ne hle Lchi3Real_one_ne_zero
  obtain ⟨M, hM_pos, hLip⟩ := Lchi3Real_lipschitz_on_Icc
  have hcont : ContinuousOn Lchi3Real (Set.Icc 1 10) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / M, div_pos hε hM_pos, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |Lchi3Real y - Lchi3Real x| ≤ M * |y - x| := hLip y hy x hx
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hmem : (0 : ℝ) ∈ Set.Icc (Lchi3Real 1) (Lchi3Real 10) := ⟨hlt.le, Lchi3Real_ten_pos.le⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 10) hcont hmem
  by_cases hc1 : c = 1
  · subst hc1; exact Lchi3Real_one_ne_zero hc0
  · have hc_gt : 1 < c := lt_of_le_of_ne hc.1 (Ne.symm hc1)
    have hge1 := Z6Real_mul_Lchi3Real_sq_ge_one hc_gt
    rw [hc0] at hge1
    norm_num at hge1

/-! ### 4. Singular Series Constant sigma0 > 0 -/

/-- Local Euler factor 1 - (rho(p) - 1) / p for Heath-Brown (2001). -/
noncomputable def localFactor (p : ℕ) : ℝ :=
  1 - ((cubicRootCount p : ℝ) - 1) / (p : ℝ)

lemma localFactor_two : localFactor 2 = 1 := by
  unfold localFactor; rw [cubicRootCount_two]; norm_num

lemma localFactor_three : localFactor 3 = 1 := by
  unfold localFactor; rw [cubicRootCount_three]; norm_num

/-- Bounds on cubicRootCount p for primes p >= 5: cubicRootCount p <= 3. -/
lemma cubicRootCount_le_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    cubicRootCount p ≤ 3 := by
  have h := cubicRootCount_eq_one_add_chi3NormCoeff hp hp5
  have hre := congrArg Complex.re h
  simp only [Complex.natCast_re, Complex.add_re, Complex.one_re] at hre
  have habs : |aReal p| ≤ 2 := by
    have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hndvd : ¬ (3 ∣ p) := by
        intro hd
        rcases (Nat.dvd_prime hp).mp hd with h1 | h3
        · omega
        · omega
      omega
    rcases hmod3 with h1 | h2
    · obtain ⟨hb, _⟩ := aReal_and_bNat_of_mod_three_eq_one hp h1
      have hle := abs_aReal_le_bNat p
      have hb1 : bNat p = 2 := by simpa using hb 1
      rw [hb1] at hle; norm_cast at hle
    · have hab := (aReal_and_bNat_of_mod_three_eq_two hp h2 (by omega) 1).1 rfl
      have ha0 : aReal p = 0 := by simpa [pow_one] using hab.1
      rw [ha0]; norm_num
  have hle3 : (cubicRootCount p : ℝ) ≤ 3 := by
    change (cubicRootCount p : ℝ) = 1 + aReal p at hre
    linarith [(abs_le.mp habs).2]
  exact_mod_cast hle3

/-- Absolutely convergent Euler-product correction factor E_corr(p) = 1 + O(1/p^2). -/
noncomputable def eulerCorrection (p : ℕ) : ℝ :=
  if p.Prime ∧ 5 ≤ p then
    if p % 3 = 2 then
      (1 - 1 / (p : ℝ) ^ 2)⁻¹
    else
      localFactor p / (localFactor p + 1 / (p : ℝ) ^ 2)
  else
    1

lemma eulerCorrection_pos (p : ℕ) : 0 < eulerCorrection p := by
  unfold eulerCorrection
  split_ifs with h1 h2
  · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2
    have hpos : 0 < 1 - 1 / (p : ℝ) ^ 2 := by
      have : 1 / (p : ℝ) ^ 2 ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    exact inv_pos.mpr hpos
  · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2
    have hle3 : (cubicRootCount p : ℝ) ≤ 3 := by exact_mod_cast cubicRootCount_le_three h1.1 h1.2
    have hloc : (3 : ℝ) / 5 ≤ localFactor p := by
      unfold localFactor
      have : ((cubicRootCount p : ℝ) - 1) / (p : ℝ) ≤ 2 / 5 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    exact div_pos (by linarith) (by positivity)
  · norm_num

lemma summable_log_eulerCorrection :
    Summable (fun p : ℕ => Real.log (eulerCorrection p)) := by
  have hbase : Summable (fun p : ℕ => (4 : ℝ) / (p : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
  refine Summable.of_norm_bounded hbase (fun p => ?_)
  rw [Real.norm_eq_abs]
  unfold eulerCorrection
  split_ifs with h1 h2
  · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2
    have hp2 : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have h1sub : 0 < 1 - 1 / (p : ℝ) ^ 2 := by
      have : 1 / (p : ℝ) ^ 2 ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    rw [Real.log_inv, abs_neg]
    have hlog_neg : Real.log (1 - 1 / (p : ℝ) ^ 2) ≤ 0 :=
      Real.log_nonpos h1sub.le (by linarith [one_div_nonneg.mpr (sq_nonneg (p : ℝ))])
    rw [abs_of_nonpos hlog_neg]
    -- -log(1 - x) = log(1 / (1 - x)) <= 1/(1 - x) - 1 = x / (1 - x) <= 4x for x <= 1/25
    have hstep : -Real.log (1 - 1 / (p : ℝ) ^ 2) ≤ (1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ) ^ 2) := by
      rw [← Real.log_inv]
      calc Real.log (1 - 1 / (p : ℝ) ^ 2)⁻¹ ≤ (1 - 1 / (p : ℝ) ^ 2)⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (inv_pos.mpr h1sub)
        _ = (1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ) ^ 2) := by
            have hp_ne : (p : ℝ) ≠ 0 := by linarith
            have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by linarith
            field_simp [h1sub.ne', hp_ne, hp2_ne]; ring
    have hge_half : (1 : ℝ) / 2 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
      have : 1 / (p : ℝ) ^ 2 ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    calc -Real.log (1 - 1 / (p : ℝ) ^ 2)
        ≤ (1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ) ^ 2) := hstep
      _ ≤ (1 / (p : ℝ) ^ 2) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hge_half
      _ = 2 / (p : ℝ) ^ 2 := by ring
      _ ≤ 4 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2
    have hle3 : (cubicRootCount p : ℝ) ≤ 3 := by exact_mod_cast cubicRootCount_le_three h1.1 h1.2
    have hloc : (3 : ℝ) / 5 ≤ localFactor p := by
      unfold localFactor
      have : ((cubicRootCount p : ℝ) - 1) / (p : ℝ) ≤ 2 / 5 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hrat_pos : 0 < localFactor p / (localFactor p + 1 / (p : ℝ) ^ 2) :=
      div_pos (by linarith) (by positivity)
    have hrat_le1 : localFactor p / (localFactor p + 1 / (p : ℝ) ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [one_div_nonneg.mpr (sq_nonneg (p : ℝ))])
    rw [abs_of_nonpos (Real.log_nonpos hrat_pos.le hrat_le1), ← Real.log_inv]
    calc Real.log (localFactor p / (localFactor p + 1 / (p : ℝ) ^ 2))⁻¹
        ≤ (localFactor p / (localFactor p + 1 / (p : ℝ) ^ 2))⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hrat_pos)
      _ = (1 / (p : ℝ) ^ 2) / localFactor p := by
          rw [inv_div]; field_simp [(by linarith : localFactor p ≠ 0)]; ring
      _ ≤ (1 / (p : ℝ) ^ 2) / (3 / 5) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hloc
      _ = (5 / 3) / (p : ℝ) ^ 2 := by ring
      _ ≤ 4 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  · simp; positivity

/-- The Heath-Brown (2001) singular series constant sigma_0 = L(1, chi_3)^(-1) * prod_p E_corr(p). -/
noncomputable def sigma0 : ℝ :=
  (Lchi3Real 1)⁻¹ * Real.exp (∑' p : ℕ, Real.log (eulerCorrection p))

/-- Main theorem of Module 3: the singular series constant sigma_0 is strictly positive. -/
theorem sigma0_pos : 0 < sigma0 :=
  mul_pos (inv_pos.mpr Lchi3Real_one_pos) (Real.exp_pos _)

end HeathBrown2001
