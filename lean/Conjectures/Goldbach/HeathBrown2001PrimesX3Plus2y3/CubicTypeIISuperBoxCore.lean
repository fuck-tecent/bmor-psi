import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIILift
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeTypeIISW

/-!
# Type II Super-Box Core Helpers (Discrepancy Transfer, Collar Geometry, and Pair Multiplicity)

Provides the modular building blocks for `CubicTypeIISuperBox.typeII_aSide_replace_conv_by_zStarModel`:

1. `mul_coords_sub_le_of_mem_t2ShortBox3`: coordinate Lipschitz bound `|(β*γ).a - (β*γ_s).a| <= 5*B*h_s`
   and `|(β*γ).b - (β*γ_s).b| <= 5*B*h_s` for `vec3InfNorm (revVec β) <= B` and `γ` in super-box `s`.
2. `card_collar_pairs_le`: number of pairs `(x, y) ∈ [1, N]^2` within `2 * δ` of the boundary is
   at most `4 * N * (2 * δ + 2)`.
3. `card_noncoprime_rough_pairs_le`: number of pairs `(x, y) ∈ [1, N]^2` with `¬ Nat.Coprime x y`
   and no prime factor `< z` dividing `x^3 + 2*y^3` is at most `N^2 / (z - 1)`.
4. `card_lifted_pairs_ofPair_le`: for EVERY `(x, y) ∈ [1, N]^2` (even non-coprime or non-squarefree),
   at most `2^⌊1/(2*τ)⌋₊ * 3^r` pairs `(β, γ)` satisfy `β * γ = ofPair x y`, `β.norm.natAbs ∈ M_sub`,
   and `inFundDomain γ`.
5. `shell_superbox_discrepancy_le`: transfers `short_box_conv_sub_zStarModel_discrepancy` to any
   primitive dyadic shell `V_shell ∩ Q_s` (handling both the `G0 < vec3InfNorm <= G` subtraction
   and the non-primitive excision `¬ isPrimitive3 γ`).
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Super-Box Coordinate Perturbation & Collar Cardinality -/

/-- If `vec3InfNorm (revVec β) ≤ B` and `b ∈ t2ShortBox3 G h idx V`, then for `γ = vec3ToCubic b`
    and corner `γ_s = vec3ToCubic (t2ShortBoxCorner G h idx)`, the first two coordinates of
    `β * γ` and `β * γ_s` differ by at most `5 * B * h`. -/
lemma mul_coords_sub_le_of_mem_t2ShortBox3 {B G h : ℕ} {idx : (ℕ × ℕ) × ℕ} {V : Finset Vec3Z}
    {β : CubicInt} (hβ : vec3InfNorm (revVec β) ≤ B)
    {b : Vec3Z} (hb : b ∈ t2ShortBox3 G h idx V) :
    let γ := vec3ToCubic b
    let γ_s := vec3ToCubic (t2ShortBoxCorner G h idx)
    |(β * γ).a - (β * γ_s).a| ≤ 5 * (B : ℤ) * (h : ℤ) ∧
    |(β * γ).b - (β * γ_s).b| ≤ 5 * (B : ℤ) * (h : ℤ) := by
  intro γ γ_s
  have hbox := (Finset.mem_filter.mp hb).2
  have hβa : |β.a| ≤ (B : ℤ) := by
    unfold vec3InfNorm revVec at hβ
    have : β.a.natAbs ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
    have h1 : |β.a| = (β.a.natAbs : ℤ) := Int.abs_eq_natAbs β.a
    rw [h1]; exact_mod_cast this
  have hβb : |β.b| ≤ (B : ℤ) := by
    unfold vec3InfNorm revVec at hβ
    have : β.b.natAbs ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have h1 : |β.b| = (β.b.natAbs : ℤ) := Int.abs_eq_natAbs β.b
    rw [h1]; exact_mod_cast this
  have hβc : |β.c| ≤ (B : ℤ) := by
    unfold vec3InfNorm revVec at hβ
    have : β.c.natAbs ≤ B := le_trans (le_max_left _ _) hβ
    have h1 : |β.c| = (β.c.natAbs : ℤ) := Int.abs_eq_natAbs β.c
    rw [h1]; exact_mod_cast this
  have hda : |γ.a - γ_s.a| ≤ (h : ℤ) := by
    dsimp only [γ, γ_s, vec3ToCubic, t2ShortBoxCorner]
    rw [abs_le]; constructor <;> push_cast at hbox ⊢ <;> linarith
  have hdb : |γ.b - γ_s.b| ≤ (h : ℤ) := by
    dsimp only [γ, γ_s, vec3ToCubic, t2ShortBoxCorner]
    rw [abs_le]; constructor <;> push_cast at hbox ⊢ <;> linarith
  have hdc : |γ.c - γ_s.c| ≤ (h : ℤ) := by
    dsimp only [γ, γ_s, vec3ToCubic, t2ShortBoxCorner]
    rw [abs_le]; constructor <;> push_cast at hbox ⊢ <;> linarith
  have hBnn : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
  have hhnn : (0 : ℤ) ≤ (h : ℤ) := Int.natCast_nonneg h
  have hmul_le : ∀ x y : ℤ, |x| ≤ (B : ℤ) → |y| ≤ (h : ℤ) → |x * y| ≤ (B : ℤ) * (h : ℤ) := fun x y hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg y) hBnn
  constructor
  · have heq : (β * γ).a - (β * γ_s).a =
        β.a * (γ.a - γ_s.a) + 2 * (β.b * (γ.c - γ_s.c)) + 2 * (β.c * (γ.b - γ_s.b)) := by
      simp only [CubicInt.mul_a]
      ring
    rw [heq]
    have ht1 := abs_add_le (β.a * (γ.a - γ_s.a) + 2 * (β.b * (γ.c - γ_s.c))) (2 * (β.c * (γ.b - γ_s.b)))
    have ht2 := abs_add_le (β.a * (γ.a - γ_s.a)) (2 * (β.b * (γ.c - γ_s.c)))
    have h1 := hmul_le _ _ hβa hda
    have h2 : |2 * (β.b * (γ.c - γ_s.c))| ≤ 2 * ((B : ℤ) * (h : ℤ)) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]; linarith [hmul_le _ _ hβb hdc]
    have h3 : |2 * (β.c * (γ.b - γ_s.b))| ≤ 2 * ((B : ℤ) * (h : ℤ)) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]; linarith [hmul_le _ _ hβc hdb]
    linarith
  · have heq : (β * γ).b - (β * γ_s).b =
        β.a * (γ.b - γ_s.b) + β.b * (γ.a - γ_s.a) + 2 * (β.c * (γ.c - γ_s.c)) := by
      simp only [CubicInt.mul_b]
      ring
    rw [heq]
    have ht1 := abs_add_le (β.a * (γ.b - γ_s.b) + β.b * (γ.a - γ_s.a)) (2 * (β.c * (γ.c - γ_s.c)))
    have ht2 := abs_add_le (β.a * (γ.b - γ_s.b)) (β.b * (γ.a - γ_s.a))
    have h1 := hmul_le _ _ hβa hdb
    have h2 := hmul_le _ _ hβb hda
    have h3 : |2 * (β.c * (γ.c - γ_s.c))| ≤ 2 * ((B : ℤ) * (h : ℤ)) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]; linarith [hmul_le _ _ hβc hdc]
    have hbh_nn : (0 : ℤ) ≤ (B : ℤ) * (h : ℤ) := mul_nonneg hBnn hhnn
    linarith

/-- Number of pairs `(x, y) ∈ [1, N]^2` lying in the boundary collar of width `W` around `[1, N]^2`. -/
lemma card_collar_pairs_le (N W : ℕ) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ =>
        p.1 ≤ 1 + W ∨ N ≤ p.1 + W ∨ p.2 ≤ 1 + W ∨ N ≤ p.2 + W)).card : ℝ) ≤
      4 * (N : ℝ) * ((W : ℝ) + 2) := by
  set Box := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  set S1 := Finset.Icc 1 (min N (1 + W)) ×ˢ Finset.Icc 1 N
  set S2 := Finset.Icc (N - W) N ×ˢ Finset.Icc 1 N
  set S3 := Finset.Icc 1 N ×ˢ Finset.Icc 1 (min N (1 + W))
  set S4 := Finset.Icc 1 N ×ˢ Finset.Icc (N - W) N
  have hsub : Box.filter (fun p : ℕ × ℕ => p.1 ≤ 1 + W ∨ N ≤ p.1 + W ∨ p.2 ≤ 1 + W ∨ N ≤ p.2 + W) ⊆
      (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    intro ⟨x, y⟩ hp
    have ⟨hxy, hcond⟩ := Finset.mem_filter.mp hp
    have ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hxI := Finset.mem_Icc.mp hx
    have hyI := Finset.mem_Icc.mp hy
    rcases hcond with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hxI.1, le_min hxI.2 h1⟩, hy⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩, hy⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hyI.1, le_min hyI.2 h3⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, hyI.2⟩⟩))
  have hc1 : S1.card ≤ (W + 2) * N := by
    dsimp only [S1]; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hc2 : S2.card ≤ (W + 2) * N := by
    dsimp only [S2]; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hc3 : S3.card ≤ N * (W + 2) := by
    dsimp only [S3]; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hc4 : S4.card ≤ N * (W + 2) := by
    dsimp only [S4]; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hnat : (Box.filter (fun p : ℕ × ℕ => p.1 ≤ 1 + W ∨ N ≤ p.1 + W ∨ p.2 ≤ 1 + W ∨ N ≤ p.2 + W)).card ≤
      4 * N * (W + 2) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S1 ∪ S2) (S3 ∪ S4)
    have h3 := Finset.card_union_le S1 S2
    have h4 := Finset.card_union_le S3 S4
    nlinarith
  have hcast : ((4 * N * (W + 2) : ℕ) : ℝ) = 4 * (N : ℝ) * ((W : ℝ) + 2) := by push_cast; ring
  rw [← hcast]; exact_mod_cast hnat

/-! ## Section 2: Non-Coprime Rough Pairs and Universal Pair Multiplicity -/

/-- Number of non-coprime pairs `(x, y) ∈ [1, N]^2` such that `x^3 + 2*y^3` has no prime
    divisor `< L + 1` is at most `N^2 / L`. -/
lemma card_noncoprime_rough_pairs_le {N L : ℕ} (hL : 1 ≤ L) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ =>
        ¬ Nat.Coprime p.1 p.2 ∧ ∀ q : ℕ, q.Prime → q ≤ L → ¬ q ∣ p.1 ^ 3 + 2 * p.2 ^ 3)).card : ℝ) ≤
      (N : ℝ) ^ 2 / (L : ℝ) := by
  set S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ =>
    ¬ Nat.Coprime p.1 p.2 ∧ ∀ q : ℕ, q.Prime → q ≤ L → ¬ q ∣ p.1 ^ 3 + 2 * p.2 ^ 3)
  set Cover := ((Finset.Icc (L + 1) N).filter Nat.Prime).biUnion (fun q =>
    ((Finset.Icc 1 N).filter (fun x => q ∣ x)) ×ˢ ((Finset.Icc 1 N).filter (fun y => q ∣ y)))
  have hsub : S ⊆ Cover := by
    intro ⟨x, y⟩ hp
    have ⟨hxy, hncop, hrough⟩ := Finset.mem_filter.mp hp
    have ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hxI := Finset.mem_Icc.mp hx
    have hyI := Finset.mem_Icc.mp hy
    have hg_ne1 : Nat.gcd x y ≠ 1 := hncop
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg_ne1
    have hqx : q ∣ x := dvd_trans hqg (Nat.gcd_dvd_left x y)
    have hqy : q ∣ y := dvd_trans hqg (Nat.gcd_dvd_right x y)
    have hq_le_N : q ≤ N := le_trans (Nat.le_of_dvd (by omega) hqx) hxI.2
    have hq_gt_L : L < q := by
      by_contra hle; push Not at hle
      have hqd : q ∣ x ^ 3 + 2 * y ^ 3 :=
        dvd_add (dvd_pow hqx (by norm_num)) (dvd_mul_of_dvd_right (dvd_pow hqy (by norm_num)) 2)
      exact hrough q hq hle hqd
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_le_N⟩, hq⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hqx⟩, Finset.mem_filter.mpr ⟨hy, hqy⟩⟩⟩
  have hper : ∀ q ∈ (Finset.Icc (L + 1) N).filter Nat.Prime,
      ((((Finset.Icc 1 N).filter (fun x => q ∣ x)) ×ˢ ((Finset.Icc 1 N).filter (fun y => q ∣ y))).card : ℝ) ≤
        (N : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
    intro q hq
    have hq_pos : 0 < q := (Finset.mem_filter.mp hq).2.pos
    have hcard_mul : ((Finset.Icc 1 N).filter (fun x => q ∣ x)).card ≤ N / q := by
      have hinj : ((Finset.Icc 1 N).filter (fun x => q ∣ x)) ⊆
          (Finset.Icc 1 (N / q)).image (fun k => q * k) := by
        intro x hx
        have ⟨hxI, k, hk⟩ := Finset.mem_filter.mp hx
        subst hk
        have hx1 := (Finset.mem_Icc.mp hxI).1
        have hxN := (Finset.mem_Icc.mp hxI).2
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hx1
          omega
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, (Nat.le_div_iff_mul_le hq_pos).mpr (by linarith)⟩, rfl⟩
      exact le_trans (Finset.card_le_card hinj) (le_trans Finset.card_image_le (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
    have hdiv_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
    rw [Finset.card_product, Nat.cast_mul]
    have h1 : (((Finset.Icc 1 N).filter (fun x => q ∣ x)).card : ℝ) ≤ (N : ℝ) / (q : ℝ) :=
      le_trans (by exact_mod_cast hcard_mul) hdiv_le
    calc (((Finset.Icc 1 N).filter (fun x => q ∣ x)).card : ℝ) *
          (((Finset.Icc 1 N).filter (fun y => q ∣ y)).card : ℝ)
        ≤ ((N : ℝ) / (q : ℝ)) * ((N : ℝ) / (q : ℝ)) := mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ 2 / (q : ℝ) ^ 2 := by ring
  have h1 : (S.card : ℝ) ≤ ∑ q ∈ (Finset.Icc (L + 1) N).filter Nat.Prime, (N : ℝ) ^ 2 / (q : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le) (Finset.sum_le_sum hper)
  have h2 : ∑ q ∈ (Finset.Icc (L + 1) N).filter Nat.Prime, (N : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤
      ∑ q ∈ Finset.Icc (L + 1) N, (N : ℝ) ^ 2 / (q : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hpull : ∑ q ∈ Finset.Icc (L + 1) N, (N : ℝ) ^ 2 / (q : ℝ) ^ 2 =
      (N : ℝ) ^ 2 * ∑ q ∈ Finset.Icc (L + 1) N, (1 : ℝ) / (q : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hinv := sum_inv_sq_Icc_le_lift L N hL
  have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg (N : ℝ))
  linarith [show (N : ℝ) ^ 2 * (1 / (L : ℝ)) = (N : ℝ) ^ 2 / (L : ℝ) by ring]

/-- **Universal Pair Multiplicity Bound**:
    for EVERY `(x, y) ∈ [1, N]^2` (even non-coprime or non-squarefree), and any finite sets
    `U_c : Finset CubicInt` (`β.norm.natAbs ∈ primeProdSet r U_lo P_hi`) and `V_c : Finset CubicInt`
    (`inFundDomain γ`), the number of `(β, γ) ∈ U_c × V_c` with `β * γ = ofPair x y` is at most
    `2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r`. -/
lemma card_lifted_pairs_ofPair_le {N r U_lo P_hi : ℕ} {τ : ℝ} (hN : 1 ≤ N) (hτ0 : 0 < τ)
    (hU : ((3 * N ^ 3 : ℕ) : ℝ) ^ (2 * τ) ≤ (U_lo : ℝ))
    {U_c V_c : Finset CubicInt}
    (hU_mem : ∀ β ∈ U_c, β.norm.natAbs ∈ primeProdSet r U_lo P_hi)
    (hV_dom : ∀ γ ∈ V_c, inFundDomain γ)
    {x y : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N) (hy1 : 1 ≤ y) (hyN : y ≤ N) :
    ((U_c ×ˢ V_c).filter (fun p => p.1 * p.2 = ofPair x y)).card ≤ 2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r := by
  set n : ℕ := x ^ 3 + 2 * y ^ 3
  have hn1 : 1 ≤ n := by
    have : 1 ≤ x ^ 3 := one_le_pow₀ hx1; omega
  have hn_le : n ≤ 3 * N ^ 3 := by
    have h1 : x ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hxN 3
    have h2 : y ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hyN 3
    omega
  have hofPair_norm : (ofPair x y).norm.natAbs = n := by
    rw [norm_ofPair]
    have hnn : (0 : ℤ) ≤ (x : ℤ) ^ 3 + 2 * (y : ℤ) ^ 3 := by positivity
    have hcast : ((n : ℕ) : ℤ) = (x : ℤ) ^ 3 + 2 * (y : ℤ) ^ 3 := by dsimp only [n]; push_cast; rfl
    rw [← hcast, Int.natAbs_natCast]
  set S_pairs := (U_c ×ˢ V_c).filter (fun p => p.1 * p.2 = ofPair x y)
  set M_n := (primeProdSet r U_lo P_hi).filter (fun m => m ∣ n)
  set Target := M_n.biUnion (fun m => (fundDomainFinset (m : ℝ)).filter (fun β' => β'.norm.natAbs = m))
  have hmaps : ∀ p ∈ S_pairs, canonRep p.1 ∈ Target := by
    rintro ⟨β, γ⟩ hp
    have ⟨hp_prod, hmul⟩ := Finset.mem_filter.mp hp
    have ⟨hβU, hγV⟩ := Finset.mem_product.mp hp_prod
    have hmM := hU_mem β hβU
    have hm_dvd : β.norm.natAbs ∣ n := by
      refine ⟨γ.norm.natAbs, ?_⟩
      rw [← hofPair_norm, ← hmul, CubicInt.norm_mul, Int.natAbs_mul]
    have hβ_ne : β ≠ 0 := fun h0 => by
      have hm1 := (mem_primeProdSet_iff.mp hmM).1
      rw [h0, CubicInt.norm_zero, Int.natAbs_zero] at hm1; omega
    have hc_dom := canonRep_inFundDomain hβ_ne
    have hc_norm : (canonRep β).norm.natAbs = β.norm.natAbs := canonRep_norm_natAbs β
    refine Finset.mem_biUnion.mpr ⟨β.norm.natAbs, Finset.mem_filter.mpr ⟨hmM, hm_dvd⟩,
      Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hc_dom, ?_⟩, hc_norm⟩⟩
    rw [← norm_natAbs_cast_eq_of_inFundDomain hc_dom, hc_norm]
  have hinj : Set.InjOn (fun p : CubicInt × CubicInt => canonRep p.1) (S_pairs : Set (CubicInt × CubicInt)) := by
    rintro ⟨β₁, γ₁⟩ h1 ⟨β₂, γ₂⟩ h2 heq
    have ⟨hp1, hmul1⟩ := Finset.mem_filter.mp h1
    have ⟨hp2, hmul2⟩ := Finset.mem_filter.mp h2
    have ⟨hβ1U, hγ1V⟩ := Finset.mem_product.mp hp1
    have ⟨hβ2U, hγ2V⟩ := Finset.mem_product.mp hp2
    have hβ1_ne : β₁ ≠ 0 := fun h0 => by
      have hm1 := (mem_primeProdSet_iff.mp (hU_mem β₁ hβ1U)).1
      rw [h0, CubicInt.norm_zero, Int.natAbs_zero] at hm1; omega
    have hβ2_ne : β₂ ≠ 0 := fun h0 => by
      have hm1 := (mem_primeProdSet_iff.mp (hU_mem β₂ hβ2U)).1
      rw [h0, CubicInt.norm_zero, Int.natAbs_zero] at hm1; omega
    have hassoc_β : Associated β₁ β₂ := by
      dsimp only at heq
      exact (canonRep_associated hβ1_ne).symm.trans (heq ▸ canonRep_associated hβ2_ne)
    rcases hassoc_β with ⟨u, hu⟩
    have hγ_assoc : Associated γ₁ γ₂ := by
      refine ⟨u⁻¹, ?_⟩
      have h1 : β₁ * (γ₁ * ((u⁻¹ : CubicIntˣ) : CubicInt)) = β₁ * γ₂ := by
        calc β₁ * (γ₁ * ((u⁻¹ : CubicIntˣ) : CubicInt))
            = (β₁ * γ₁) * ((u⁻¹ : CubicIntˣ) : CubicInt) := by ring
          _ = (β₂ * γ₂) * ((u⁻¹ : CubicIntˣ) : CubicInt) := by rw [hmul1, hmul2]
          _ = ((β₁ * (u : CubicInt)) * ((u⁻¹ : CubicIntˣ) : CubicInt)) * γ₂ := by rw [← hu]; ring
          _ = β₁ * (((u : CubicInt) * ((u⁻¹ : CubicIntˣ) : CubicInt)) * γ₂) := by ring
          _ = β₁ * (1 * γ₂) := by rw [show (u : CubicInt) * ((u⁻¹ : CubicIntˣ) : CubicInt) = 1 from by exact_mod_cast u.mul_inv]
          _ = β₁ * γ₂ := by ring
      exact mul_left_cancel₀ hβ1_ne h1
    have hγ_eq : γ₁ = γ₂ := by
      have hcr := canonRep_eq_of_associated hγ_assoc
      rwa [canonRep_eq_self_of_inFundDomain (hV_dom γ₁ hγ1V), canonRep_eq_self_of_inFundDomain (hV_dom γ₂ hγ2V)] at hcr
    subst hγ_eq
    have hβ_eq : β₁ = β₂ := mul_right_cancel₀ (ne_zero_of_inFundDomain (hV_dom γ₁ hγ1V)) (hmul1.trans hmul2.symm)
    exact Prod.ext hβ_eq rfl
  have hMn_card : M_n.card ≤ 2 ^ ⌊1 / (2 * τ)⌋₊ :=
    card_primeProdSet_divisors_le (X := ((3 * N ^ 3 : ℕ) : ℝ))
      (by exact_mod_cast (show 1 ≤ 3 * N ^ 3 by have := one_le_pow₀ hN (n := 3); omega))
      hτ0 hU hn1 (by exact_mod_cast hn_le)
  calc S_pairs.card ≤ Target.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ ∑ m ∈ M_n, ((fundDomainFinset (m : ℝ)).filter (fun β' => β'.norm.natAbs = m)).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ M_n, 3 ^ r := Finset.sum_le_sum fun m hm => by
        have ⟨hm1, _, hmsq, hmr, _⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1
        exact card_fundDomain_norm_eq_le_three_pow r hm1 hmsq hmr
    _ = M_n.card * 3 ^ r := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r := Nat.mul_le_mul_right _ hMn_card

/-! ## Section 3: Short-Box Discrepancy Transfer to Primitive Dyadic Shells & Super-Boxes -/

/-- Transfers `short_box_conv_sub_zStarModel_discrepancy` from `fundDomainIoc D D` to the
    intersection of a primitive dyadic shell `(G0, G]` (or `[G0, G]`) with a super-box `Q_s`,
    for BOTH the plain short-box sum (`M = 1`) and every congruence class `d ∈ [2, Q0]`. -/
lemma shell_superbox_discrepancy_le
    {D G0 G h h_s M : ℕ} {D_r E_box E_np : ℝ} {A0 : Finset CubicInt}
    (hG0_le : G0 ≤ G) (hM1 : 1 ≤ M)
    (r1 r2 r3 : ℕ) (hr1 : r1 < M) (hr2 : r2 < M) (hr3 : r3 < M)
    (idx_s idx : (ℕ × ℕ) × ℕ) (include_lo : Bool)
    (V_shell : Finset Vec3Z)
    (hV_def : V_shell = ((fundDomainIoc D_r D_r).filter (fun γ =>
        isPrimitive3 (cubicToVec3 γ) ∧
        (if include_lo then G0 ≤ vec3InfNorm (cubicToVec3 γ) else G0 < vec3InfNorm (cubicToVec3 γ)) ∧
        vec3InfNorm (cubicToVec3 γ) ≤ G)).image cubicToVec3)
    (h_box_bd : ∀ (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ),
        |∑ γ ∈ (fundDomainIoc D_r D_r).filter (fun γ =>
            inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧ vec3InfNorm (cubicToVec3 γ) ≤ G ∧
            cubicCongr M γ ⟨(r1 : ℤ), (r2 : ℤ), (r3 : ℤ)⟩),
          (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)| ≤ E_box)
    (h_np_bd : ∑ γ ∈ (fundDomainIoc D_r D_r).filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)),
        |convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ| ≤ E_np) :
    let V_s := t2ShortBox3 G h_s idx_s V_shell
    let f : Vec3Z → ℂ := fun b =>
      ((convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D_r (vec3ToCubic b) : ℝ) : ℂ)
    ‖∑ b ∈ (t2ShortBox3 G h idx V_s).filter (fun b =>
        (M : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧ (M : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧ (M : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤
      2 * E_box + E_np := by
  intro V_s f
  set rc : CubicInt := ⟨(r1 : ℤ), (r2 : ℤ), (r3 : ℤ)⟩
  -- Combined axis-aligned box `B_comb = Q_s ∩ Q_idx`:
  set x₁ : ℤ := max (-(G : ℤ) + (idx_s.1.1 : ℤ) * (h_s : ℤ)) (-(G : ℤ) + (idx.1.1 : ℤ) * (h : ℤ))
  set x₂ : ℤ := min (-(G : ℤ) + ((idx_s.1.1 + 1 : ℕ) : ℤ) * (h_s : ℤ)) (-(G : ℤ) + ((idx.1.1 + 1 : ℕ) : ℤ) * (h : ℤ))
  set y₁ : ℤ := max (-(G : ℤ) + (idx_s.1.2 : ℤ) * (h_s : ℤ)) (-(G : ℤ) + (idx.1.2 : ℤ) * (h : ℤ))
  set y₂ : ℤ := min (-(G : ℤ) + ((idx_s.1.2 + 1 : ℕ) : ℤ) * (h_s : ℤ)) (-(G : ℤ) + ((idx.1.2 + 1 : ℕ) : ℤ) * (h : ℤ))
  set z₁ : ℤ := max (-(G : ℤ) + (idx_s.2 : ℤ) * (h_s : ℤ)) (-(G : ℤ) + (idx.2 : ℤ) * (h : ℤ))
  set z₂ : ℤ := min (-(G : ℤ) + ((idx_s.2 + 1 : ℕ) : ℤ) * (h_s : ℤ)) (-(G : ℤ) + ((idx.2 + 1 : ℕ) : ℤ) * (h : ℤ))
  -- Lower exclusion radius `R_lo`: `G0 - 1` if `include_lo` (with `G0 = 0` handled by empty box), or `G0` if `¬ include_lo`.
  set T_vec := (t2ShortBox3 G h idx V_s).filter (fun b =>
    (M : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧ (M : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧ (M : ℤ) ∣ (b.2.2 - (r3 : ℤ)))
  set S_prim := (fundDomainIoc D_r D_r).filter (fun γ =>
    inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧
    (if include_lo then G0 ≤ vec3InfNorm (cubicToVec3 γ) else G0 < vec3InfNorm (cubicToVec3 γ)) ∧
    vec3InfNorm (cubicToVec3 γ) ≤ G ∧
    cubicCongr M γ rc ∧
    isPrimitive3 (cubicToVec3 γ))
  have hT_eq : T_vec = S_prim.image cubicToVec3 := by
    ext b
    simp only [T_vec, V_s, hV_def, t2ShortBox3, Finset.mem_filter, Finset.mem_image, S_prim]
    constructor
    · rintro ⟨⟨⟨⟨γ, ⟨hγ_ioc, hprim, hlo, hhi⟩, rfl⟩, hqs⟩, hqidx⟩, hcong⟩
      refine ⟨γ, ⟨hγ_ioc, ?_, hlo, hhi, hcong, hprim⟩, rfl⟩
      exact ⟨max_le hqs.1 hqidx.1, lt_min hqs.2.1 hqidx.2.1,
        max_le hqs.2.2.1 hqidx.2.2.1, lt_min hqs.2.2.2.1 hqidx.2.2.2.1,
        max_le hqs.2.2.2.2.1 hqidx.2.2.2.2.1, lt_min hqs.2.2.2.2.2 hqidx.2.2.2.2.2⟩
    · rintro ⟨γ, ⟨hγ_ioc, hbox, hlo, hhi, hcong, hprim⟩, rfl⟩
      refine ⟨⟨⟨⟨γ, ⟨hγ_ioc, hprim, hlo, hhi⟩, rfl⟩, ?_⟩, ?_⟩, hcong⟩
      · exact ⟨le_trans (le_max_left _ _) hbox.1, lt_of_lt_of_le hbox.2.1 (min_le_left _ _),
          le_trans (le_max_left _ _) hbox.2.2.1, lt_of_lt_of_le hbox.2.2.2.1 (min_le_left _ _),
          le_trans (le_max_left _ _) hbox.2.2.2.2.1, lt_of_lt_of_le hbox.2.2.2.2.2 (min_le_left _ _)⟩
      · exact ⟨le_trans (le_max_right _ _) hbox.1, lt_of_lt_of_le hbox.2.1 (min_le_right _ _),
          le_trans (le_max_right _ _) hbox.2.2.1, lt_of_lt_of_le hbox.2.2.2.1 (min_le_right _ _),
          le_trans (le_max_right _ _) hbox.2.2.2.2.1, lt_of_lt_of_le hbox.2.2.2.2.2 (min_le_right _ _)⟩
  have hsum_real : ‖∑ b ∈ T_vec, f b‖ =
      |∑ γ ∈ S_prim, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)| := by
    rw [hT_eq, Finset.sum_image (fun _ _ _ _ h => cubicToVec3_injective h)]
    have hpull : ∑ γ ∈ S_prim, f (cubicToVec3 γ) =
        ((∑ γ ∈ S_prim, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      dsimp only [f]
      have : vec3ToCubic (cubicToVec3 γ) = γ := by cases γ; rfl
      rw [this]
    rw [hpull, Complex.norm_real, Real.norm_eq_abs]
  rw [hsum_real]
  -- Drop `isPrimitive3` at cost `≤ E_np`:
  set S_all := (fundDomainIoc D_r D_r).filter (fun γ =>
    inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧
    (if include_lo then G0 ≤ vec3InfNorm (cubicToVec3 γ) else G0 < vec3InfNorm (cubicToVec3 γ)) ∧
    vec3InfNorm (cubicToVec3 γ) ≤ G ∧
    cubicCongr M γ rc)
  have hS_split : ∑ γ ∈ S_all, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ) =
      (∑ γ ∈ S_prim, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)) +
      (∑ γ ∈ S_all.filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)),
        (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S_all (fun γ => isPrimitive3 (cubicToVec3 γ))
      (fun γ => convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)).symm
    have heq : S_all.filter (fun γ => isPrimitive3 (cubicToVec3 γ)) = S_prim := by
      ext γ; simp only [S_all, S_prim, Finset.mem_filter]; tauto
    rwa [heq] at h1
  have hnp_diff : |∑ γ ∈ S_all.filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)),
        (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)| ≤ E_np := by
    have hsub : S_all.filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)) ⊆
        (fundDomainIoc D_r D_r).filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)) := fun γ hγ => by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _) h_np_bd)
  -- Express `S_all` as the difference of TWO `inIntBox` sets (outer `B_comb` minus inner `B_comb ∩ [-R_lo, R_lo]^3`)!
  set S_hi := (fundDomainIoc D_r D_r).filter (fun γ =>
    inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧ vec3InfNorm (cubicToVec3 γ) ≤ G ∧ cubicCongr M γ rc)
  have hSall_bd : |∑ γ ∈ S_all, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)| ≤ 2 * E_box := by
    by_cases htrivial : include_lo = true ∧ G0 = 0
    · have heq : S_all = S_hi := by
        ext γ; simp only [S_all, S_hi, Finset.mem_filter, htrivial.1, htrivial.2, ↓reduceIte, Nat.zero_le, true_and]
      rw [heq]
      have hE_nn : 0 ≤ E_box := le_trans (abs_nonneg _) (h_box_bd x₁ x₂ y₁ y₂ z₁ z₂)
      linarith [h_box_bd x₁ x₂ y₁ y₂ z₁ z₂]
    · set R_lo : ℕ := if include_lo then G0 - 1 else G0
      have hlo_iff : ∀ γ : CubicInt,
          (if include_lo then G0 ≤ vec3InfNorm (cubicToVec3 γ) else G0 < vec3InfNorm (cubicToVec3 γ)) ↔
          ¬ vec3InfNorm (cubicToVec3 γ) ≤ R_lo := by
        intro γ; cases include_lo
        · simp [R_lo]
        · have hG0_pos : 1 ≤ G0 := by
            by_contra h0; exact htrivial ⟨rfl, by omega⟩
          simp only [↓reduceIte, R_lo]; omega
      set S_lo := (fundDomainIoc D_r D_r).filter (fun γ =>
        inIntBox (max x₁ (-(R_lo : ℤ))) (min x₂ ((R_lo : ℤ) + 1))
          (max y₁ (-(R_lo : ℤ))) (min y₂ ((R_lo : ℤ) + 1))
          (max z₁ (-(R_lo : ℤ))) (min z₂ ((R_lo : ℤ) + 1)) γ ∧
        vec3InfNorm (cubicToVec3 γ) ≤ G ∧ cubicCongr M γ rc)
      have hsplit_hi : ∑ γ ∈ S_hi, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ) =
          (∑ γ ∈ S_lo, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)) +
          (∑ γ ∈ S_all, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)) := by
        have h1 := (Finset.sum_filter_add_sum_filter_not S_hi (fun γ => vec3InfNorm (cubicToVec3 γ) ≤ R_lo)
          (fun γ => convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)).symm
        have heq_lo : S_hi.filter (fun γ => vec3InfNorm (cubicToVec3 γ) ≤ R_lo) = S_lo := by
          refine Finset.ext fun γ => ?_
          dsimp only [S_hi, S_lo]
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          simp only [inIntBox, vec3InfNorm, cubicToVec3]
          constructor
          · rintro ⟨⟨h1, hbox, hleG, hcong⟩, hleR⟩
            have haR : γ.a.natAbs ≤ R_lo := le_trans (le_max_left _ _) hleR
            have hbR : γ.b.natAbs ≤ R_lo := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hleR
            have hcR : γ.c.natAbs ≤ R_lo := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hleR
            refine ⟨h1, ⟨max_le hbox.1 (by omega), lt_min hbox.2.1 (by omega),
              max_le hbox.2.2.1 (by omega), lt_min hbox.2.2.2.1 (by omega),
              max_le hbox.2.2.2.2.1 (by omega), lt_min hbox.2.2.2.2.2 (by omega)⟩, hleG, hcong⟩
          · rintro ⟨h1, hbox, hleG, hcong⟩
            have hbox' : x₁ ≤ γ.a ∧ γ.a < x₂ ∧ y₁ ≤ γ.b ∧ γ.b < y₂ ∧ z₁ ≤ γ.c ∧ γ.c < z₂ :=
              ⟨le_trans (le_max_left _ _) hbox.1, lt_of_lt_of_le hbox.2.1 (min_le_left _ _),
                le_trans (le_max_left _ _) hbox.2.2.1, lt_of_lt_of_le hbox.2.2.2.1 (min_le_left _ _),
                le_trans (le_max_left _ _) hbox.2.2.2.2.1, lt_of_lt_of_le hbox.2.2.2.2.2 (min_le_left _ _)⟩
            have ha1 : -(R_lo : ℤ) ≤ γ.a := le_trans (le_max_right _ _) hbox.1
            have ha2 : γ.a < (R_lo : ℤ) + 1 := lt_of_lt_of_le hbox.2.1 (min_le_right _ _)
            have hb1 : -(R_lo : ℤ) ≤ γ.b := le_trans (le_max_right _ _) hbox.2.2.1
            have hb2 : γ.b < (R_lo : ℤ) + 1 := lt_of_lt_of_le hbox.2.2.2.1 (min_le_right _ _)
            have hc1 : -(R_lo : ℤ) ≤ γ.c := le_trans (le_max_right _ _) hbox.2.2.2.2.1
            have hc2 : γ.c < (R_lo : ℤ) + 1 := lt_of_lt_of_le hbox.2.2.2.2.2 (min_le_right _ _)
            exact ⟨⟨h1, hbox', hleG, hcong⟩, max_le (by omega) (max_le (by omega) (by omega))⟩
        have heq_all : S_hi.filter (fun γ => ¬ vec3InfNorm (cubicToVec3 γ) ≤ R_lo) = S_all := by
          ext γ; simp only [S_hi, S_all, Finset.mem_filter, hlo_iff]; tauto
        rwa [heq_lo, heq_all] at h1
      have hsub_eq : ∑ γ ∈ S_all, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ) =
          (∑ γ ∈ S_hi, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)) -
          (∑ γ ∈ S_lo, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)) := by linarith
      rw [hsub_eq]
      have ht := abs_sub (∑ γ ∈ S_hi, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ))
        (∑ γ ∈ S_lo, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ))
      linarith [h_box_bd x₁ x₂ y₁ y₂ z₁ z₂,
        h_box_bd (max x₁ (-(R_lo : ℤ))) (min x₂ ((R_lo : ℤ) + 1))
          (max y₁ (-(R_lo : ℤ))) (min y₂ ((R_lo : ℤ) + 1))
          (max z₁ (-(R_lo : ℤ))) (min z₂ ((R_lo : ℤ) + 1))]
  have hprim_eq : ∑ γ ∈ S_prim, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ) =
      (∑ γ ∈ S_all, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)) -
      (∑ γ ∈ S_all.filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)),
        (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)) := by linarith
  rw [hprim_eq]
  have ht := abs_sub (∑ γ ∈ S_all, (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ))
    (∑ γ ∈ S_all.filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)),
      (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ))
  linarith

end

end HeathBrown2001
