import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIISimulApprox
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalLatticeAndIncidence

/-!
Core infrastructure for the Minor-Arc Bilinear Type II Box Theorem:
1. `bilinear_sum_parseval_le`: discrete Parseval `L²` bound on `I_M × I_N`.
2. `lineConcentratedPairs_eq_empty_of_lt_one`: emptiness of `B₂` when `3 * X / (N^2 * K) < 1`.
3. `eventually_poly_le_pow10_rpow`: elementary asymptotic dominance `C * k^B ≤ (10^k)^c`.
4. `slice_bad_K_exists`: Cauchy-Schwarz + dyadic `(delta, K)` pigeonhole + lattice dichotomy.
5. `b1_lt_half_rhs`: simultaneous-approximation (`B₁`) contradiction bound against `RHS / 2`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section Helpers

lemma four_mul_pow10_lt_two_pow_four {k : ℕ} (hk : 3 ≤ k) : 4 * 10 ^ k < 2 ^ (4 * k) := by
  have hpow : ∀ m : ℕ, 3 ≤ m → 10 ^ m * 4 < 16 ^ m := by
    intro m hm
    induction hm with
    | refl => norm_num
    | @step m _ ih =>
      calc 10 ^ (m + 1) * 4 = (10 ^ m * 4) * 10 := by rw [pow_succ]; ring
        _ < 16 ^ m * 10 := Nat.mul_lt_mul_of_pos_right ih (by norm_num)
        _ ≤ 16 ^ m * 16 := Nat.mul_le_mul_left _ (by norm_num)
        _ = 16 ^ (m + 1) := (pow_succ 16 m).symm
  have hmk := hpow k hk
  rw [show (2 : ℕ) ^ (4 * k) = 16 ^ k by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]]
  omega

lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (g : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ T.biUnion g, f b ≤ ∑ a ∈ T, ∑ b ∈ g a, f b := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := g a) (s₂ := T.biUnion g) (f := f)
    have hinter : 0 ≤ ∑ b ∈ g a ∩ T.biUnion g, f b := Finset.sum_nonneg fun b _ => hf b
    linarith only [hun, hinter, ih]

/-- Discrete Parseval `L²` energy bound for a bilinear exponential sum on `I_M × I_N`
with `m * n < X` and `‖α m‖ ≤ 1`, `‖β n‖ ≤ 1`. -/
theorem bilinear_sum_parseval_le {X D_div : ℕ} (hX : 1 ≤ X)
    (I_M I_N : Finset ℕ) (α β : ℕ → ℂ)
    (hI_M : ∀ m ∈ I_M, 1 ≤ m) (hI_N : ∀ n ∈ I_N, 1 ≤ n)
    (hprod : ∀ m ∈ I_M, ∀ n ∈ I_N, m * n < X)
    (hα : ∀ m ∈ I_M, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1)
    (hdiv : ∀ r : ℕ, 1 ≤ r → r < X → r.divisors.card ≤ D_div) :
    ∑ a ∈ Finset.range X,
        ‖∑ m ∈ I_M, ∑ n ∈ I_N, α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ)))‖ ^ 2 ≤
      (D_div : ℝ) * (X : ℝ) * ((I_M.card : ℝ) * (I_N.card : ℝ)) := by
  classical
  let c : ℕ → ℂ := fun r =>
    ∑ p ∈ (I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r), α p.1 * β p.2
  have hrew : ∀ a ∈ Finset.range X,
      ‖∑ m ∈ I_M, ∑ n ∈ I_N, α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ)))‖ ^ 2 =
      ‖∑ r ∈ Finset.range X, c r * e (-(((a * r : ℕ) : ℝ) / (X : ℝ)))‖ ^ 2 := by
    intro a _
    congr 2
    rw [← Finset.sum_product']
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := I_M ×ˢ I_N) (t := Finset.range X) (g := fun p : ℕ × ℕ => p.1 * p.2)
      (fun p hp => Finset.mem_range.mpr
        (hprod p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2))
      (f := fun p : ℕ × ℕ => α p.1 * β p.2 * e (-(((a * (p.1 * p.2) : ℕ) : ℝ) / (X : ℝ))))).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [c]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hrew, discrete_parseval (by omega : 0 < X) c]
  have hl2 := bilinear_conv_l2_le (X := X) (D_div := D_div) I_M I_N α β hI_M hI_N hα hβ hdiv
  calc (X : ℝ) * ∑ r ∈ Finset.range X, ‖c r‖ ^ 2
      ≤ (X : ℝ) * ((D_div : ℝ) * ((I_M.card : ℝ) * (I_N.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg X)
    _ = (D_div : ℝ) * (X : ℝ) * ((I_M.card : ℝ) * (I_N.card : ℝ)) := by ring

/-- When `3 * X / (N^2 * K) < 1`, `lineConcentratedPairs X N delta K E'` is empty because
every nonzero integer vector `(v₁, v₂, v₃, v₄)` has `max |vᵢ| ≥ 1`. -/
lemma lineConcentratedPairs_eq_empty_of_lt_one {X : ℕ} {N delta K : ℝ} {E' : Finset ℕ}
    (hX : 1 ≤ X) (hN : 1 ≤ N) (hd : N / (X : ℝ) ≤ delta) (hK : 1 ≤ K)
    (h3 : 3 ≤ delta * N ^ 2 * K) (hlt : 3 * (X : ℝ) / (N ^ 2 * K) < 1) :
    lineConcentratedPairs X N delta K E' = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hpf := Finset.mem_filter.mp hp
  obtain ⟨v0, Mset, hv0, hM, hcard⟩ := hpf.2
  have hX_R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  obtain ⟨v1, v2, v3, v4, hnz, hv1, hv2, hv3, hv4, _⟩ :=
    line_low_height_plane (X := (X : ℝ)) (N := N) (delta := delta) (K := K)
      (a1 := (p.1 : ℤ)) (a2 := (p.2 : ℤ)) (Xint := (X : ℤ))
      (by simp) hX_R hN hd hK h3 v0 hv0 Mset (fun m hm => by simpa using hM m hm) hcard
  have hz : ∀ v : ℤ, |(v : ℝ)| < 1 → v = 0 := by
    intro v hv
    have h1 : |v| < 1 := by exact_mod_cast hv
    exact Int.abs_lt_one_iff.mp h1
  rcases hnz with h | h | h | h
  · exact h (hz v1 (hv1.trans_lt hlt))
  · exact h (hz v2 (hv2.trans_lt hlt))
  · exact h (hz v3 (hv3.trans_lt hlt))
  · exact h (hz v4 (hv4.trans_lt hlt))

/-- Elementary asymptotic dominance: `C * k^B ≤ (10^k)^c` for any `c > 0`, `B : ℕ`, `C : ℝ`. -/
lemma eventually_poly_le_pow10_rpow (C : ℝ) (B : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → C * (k : ℝ) ^ B ≤ ((10 ^ k : ℕ) : ℝ) ^ c := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  set δ : ℝ := c * Real.log 10 / ((B + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  set M : ℝ := max 1 |C|
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨Nat.ceil (M / δ ^ (B + 1)) + 1, fun k hk => ?_⟩
  have hk_ge : M / δ ^ (B + 1) ≤ (k : ℝ) := by
    have hkR : ((Nat.ceil (M / δ ^ (B + 1)) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast at hkR
    linarith [Nat.le_ceil (M / δ ^ (B + 1))]
  have hpow_exp : ((10 ^ k : ℕ) : ℝ) ^ c = (Real.exp (δ * (k : ℝ))) ^ (B + 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) k, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), ← Real.exp_nat_mul]
    congr 1; dsimp [δ]
    have hB1 : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hB1]
  rw [hpow_exp]
  have hexp_ge : δ * (k : ℝ) ≤ Real.exp (δ * (k : ℝ)) := by
    linarith [Real.add_one_le_exp (δ * (k : ℝ))]
  have h1 : (δ * (k : ℝ)) ^ (B + 1) ≤ (Real.exp (δ * (k : ℝ))) ^ (B + 1) :=
    pow_le_pow_left₀ (by positivity) hexp_ge (B + 1)
  have h2 : M ≤ δ ^ (B + 1) * (k : ℝ) := by
    have := (div_le_iff₀ (pow_pos hδ (B + 1))).mp hk_ge
    linarith
  calc C * (k : ℝ) ^ B ≤ M * (k : ℝ) ^ B :=
        mul_le_mul_of_nonneg_right (le_trans (le_abs_self C) (le_max_right 1 |C|)) (by positivity)
    _ ≤ (δ ^ (B + 1) * (k : ℝ)) * (k : ℝ) ^ B := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (δ * (k : ℝ)) ^ (B + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ (Real.exp (δ * (k : ℝ))) ^ (B + 1) := h1

end Helpers

section SliceReduction

/-- Helper: map solutions `(n₁, n₂) ∈ I_N × I_N` of `distInt((a₂*n₂ - a₁*n₁)/X) ≤ delta`
into `lineConcentratedPairs ∪ simulApproxPairs`. -/
private lemma bad_pair_mem_dichotomy {X N_max : ℕ} {delta K : ℝ}
    (hX1 : 1 ≤ X) (hNmax : 4 ≤ N_max)
    (hNX_le : (3 * (N_max : ℝ)) / (X : ℝ) ≤ delta) (hdelta_le : delta ≤ 3 * (N_max : ℝ))
    (hK_ge_800 : 800 ≤ K) (hNK_gt : 200 < (3 * (N_max : ℝ)) * K)
    (E' I_N : Finset ℕ) (hE'_sub : E' ⊆ Finset.range X)
    (hI_N : ∀ n ∈ I_N, 1 ≤ n ∧ n ≤ N_max)
    {p : ℕ × ℕ} (ha1E : p.1 ∈ E') (ha2E : p.2 ∈ E')
    (hsol_card : 2 * delta * K * (3 * (N_max : ℝ)) ^ 2 ≤
      (((I_N ×ˢ I_N).filter (fun q =>
        distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ delta)).card : ℝ)) :
    p ∈ lineConcentratedPairs X (3 * (N_max : ℝ)) delta K E' ∪
      simulApproxPairs X (3 * (N_max : ℝ)) K E' := by
  classical
  set N : ℝ := 3 * (N_max : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by
    have h4 : (4 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hNmax
    dsimp [N]; linarith
  have ha1X : p.1 < X := Finset.mem_range.mp (hE'_sub ha1E)
  have ha2X : p.2 < X := Finset.mem_range.mp (hE'_sub ha2E)
  set Sol : Finset (ℕ × ℕ) := (I_N ×ˢ I_N).filter (fun q =>
    distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ delta)
  let toU : ℕ × ℕ → IVec3 := fun q =>
    ((q.1 : ℤ), -(q.2 : ℤ), -round ((((q.1 : ℝ) * (p.1 : ℝ) - (q.2 : ℝ) * (p.2 : ℝ)) / (X : ℝ))))
  have htoU_inj : Set.InjOn toU (Sol : Set (ℕ × ℕ)) := by
    intro q₁ _ q₂ _ heq
    dsimp [toU] at heq
    have h1 : (q₁.1 : ℤ) = (q₂.1 : ℤ) := congrArg Prod.fst heq
    have h2 : -(q₁.2 : ℤ) = -(q₂.2 : ℤ) := congrArg (fun x => x.2.1) heq
    exact Prod.ext (by omega) (by omega)
  set S_lat : Finset IVec3 := Sol.image toU
  have hS_lat_card : (S_lat.card : ℝ) = (Sol.card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injOn htoU_inj
  have hS_lat_spec : ∀ u ∈ S_lat, norm3 (toVec3 u) ≤ N ∧
      |(u.1 : ℝ) * (p.1 : ℝ) + (u.2.1 : ℝ) * (p.2 : ℝ) + (u.2.2 : ℝ) * (X : ℝ)| ≤ delta * (X : ℝ) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_prod, hq_dist⟩
    rcases Finset.mem_product.mp hq_prod with ⟨hn1, hn2⟩
    have hn1_le : (q.1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (hI_N q.1 hn1).2
    have hn2_le : (q.2 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (hI_N q.2 hn2).2
    set θ : ℝ := ((q.1 : ℝ) * (p.1 : ℝ) - (q.2 : ℝ) * (p.2 : ℝ)) / (X : ℝ)
    have hdist_θ : distInt θ ≤ delta := by
      have hneg : θ = -(((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) := by
        dsimp [θ]; ring
      rw [hneg, distInt_neg]; exact hq_dist
    have hlin : |((q.1 : ℝ) * (p.1 : ℝ) + (-(q.2 : ℝ)) * (p.2 : ℝ) +
          (-(round θ : ℝ)) * (X : ℝ))| ≤ delta * (X : ℝ) := by
      have hrew : (q.1 : ℝ) * (p.1 : ℝ) + (-(q.2 : ℝ)) * (p.2 : ℝ) + (-(round θ : ℝ)) * (X : ℝ) =
          (X : ℝ) * (θ - (round θ : ℝ)) := by dsimp [θ]; field_simp [hXpos.ne']; ring
      rw [hrew, abs_mul, abs_of_pos hXpos]
      exact (mul_le_mul_of_nonneg_left hdist_θ hXpos.le).trans_eq (mul_comm _ _)
    refine ⟨?_, by simpa [toU] using hlin⟩
    have hθ_abs : |θ| ≤ (N_max : ℝ) := by
      dsimp [θ]; rw [abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos]
      have ha1R : (p.1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast ha1X.le
      have ha2R : (p.2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast ha2X.le
      have h1 : (q.1 : ℝ) * (p.1 : ℝ) ≤ (N_max : ℝ) * (X : ℝ) :=
        mul_le_mul hn1_le ha1R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h2 : (q.2 : ℝ) * (p.2 : ℝ) ≤ (N_max : ℝ) * (X : ℝ) :=
        mul_le_mul hn2_le ha2R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [abs_le]; constructor <;> nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) q.1,
        Nat.cast_nonneg (α := ℝ) q.2, Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    have hround_abs : |(round θ : ℝ)| ≤ (N_max : ℝ) + 1 := by
      have h1 := abs_sub_round θ
      have h2 := abs_add_le ((round θ : ℝ) - θ) θ
      rw [sub_add_cancel, abs_sub_comm] at h2
      linarith
    have hsq : normSq3 (toVec3 (toU q)) ≤ N ^ 2 := by
      dsimp [normSq3, toVec3, toU, N]
      push_cast
      have h1 : (q.1 : ℝ) ^ 2 ≤ (N_max : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn1_le 2
      have h2 : (-(q.2 : ℝ)) ^ 2 ≤ (N_max : ℝ) ^ 2 := by rw [neg_sq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn2_le 2
      have h3 : (-(round θ : ℝ)) ^ 2 ≤ ((N_max : ℝ) + 1) ^ 2 := by
        rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hround_abs 2
      have hN4 : (4 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hNmax
      nlinarith only [h1, h2, h3, hN4]
    unfold norm3
    calc Real.sqrt (normSq3 (toVec3 (toU q))) ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt hsq
      _ = N := Real.sqrt_sq hNpos.le
  exact pair_solutions_dichotomy hX1 hN1 hNX_le hdelta_le hK_ge_800 hNK_gt
    ha1E ha2E ha1X ha2X S_lat hS_lat_spec (by rw [hS_lat_card]; exact hsol_card)

/-- Helper: Cauchy-Schwarz + dyadic `delta` pigeonhole producing `delta ∈ [12/L, 12]`
with `((#E' * S₀)^2) / (4 * k) ≤ L * (12 / delta) * ∑ p ∈ E' × E', #(Sol p delta)`. -/
private lemma slice_dyadic_delta_exists {k M₁ M₂ N_max : ℕ} (hk : 3 ≤ k) (hM : M₁ ≤ M₂)
    (hNmax : 4 ≤ N_max)
    (hprod_box : ((M₂ - M₁ + 1 : ℕ) : ℝ) * (N_max : ℝ) ≤ 4 * ((10 ^ k : ℕ) : ℝ))
    (E' I_N : Finset ℕ) (α β : ℕ → ℂ)
    (hα : ∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1)
    {S₀ : ℝ} (hS₀_pos : 0 < S₀)
    (hS_lo : ∀ a ∈ E', S₀ ≤ ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
        α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖) :
    let X : ℕ := 10 ^ k
    let L : ℕ := M₂ - M₁ + 1
    ∃ delta : ℝ,
      12 / (L : ℝ) ≤ delta ∧ delta ≤ 12 ∧
      ((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ)) ≤
        (L : ℝ) * (12 / delta) *
          ∑ p ∈ E' ×ˢ E',
            (((I_N ×ˢ I_N).filter (fun q =>
              distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ delta)).card : ℝ) := by
  classical
  intro X L
  have hX1 : 1 ≤ X := Nat.one_le_pow k 10 (by norm_num)
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  let Sfn : ℕ → ℂ := fun a =>
    ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N, α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ)))
  let c : ℕ → ℂ := fun a => if Sfn a = 0 then 0 else starRingEnd ℂ (Sfn a) / (‖Sfn a‖ : ℂ)
  have hc_norm : ∀ a ∈ E', ‖c a‖ = 1 := by
    intro a ha
    have hpos : 0 < ‖Sfn a‖ := lt_of_lt_of_le hS₀_pos (hS_lo a ha)
    have hnz : Sfn a ≠ 0 := norm_pos_iff.mp hpos
    dsimp [c]; simp only [hnz, ↓reduceIte, norm_div, RCLike.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
  have hcs_lhs : ((E'.card : ℝ) * S₀) ^ 2 ≤ ‖∑ a ∈ E', c a * Sfn a‖ ^ 2 := by
    have hsum_eq : ∑ a ∈ E', c a * Sfn a = ((∑ a ∈ E', ‖Sfn a‖ : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun a ha => ?_
      have hpos : 0 < ‖Sfn a‖ := lt_of_lt_of_le hS₀_pos (hS_lo a ha)
      have hnz : Sfn a ≠ 0 := norm_pos_iff.mp hpos
      dsimp [c]; simp only [hnz, ↓reduceIte]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
      have hneC : (‖Sfn a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp [hneC]
    rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    have hge : (E'.card : ℝ) * S₀ ≤ ∑ a ∈ E', ‖Sfn a‖ := by
      calc (E'.card : ℝ) * S₀ = ∑ _a ∈ E', S₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ E', ‖Sfn a‖ := Finset.sum_le_sum hS_lo
    exact pow_le_pow_left₀ (by positivity) hge 2
  have hbcs := bilinear_cauchy_schwarz_box (X := X) hM E' I_N c α β hα hβ
  have hcs_clean :
      ((E'.card : ℝ) * S₀) ^ 2 ≤
        (L : ℝ) * ∑ p ∈ E' ×ˢ E',
          ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            dirichletKernelBound L (((p.2 : ℝ) * (n₂ : ℝ) - (p.1 : ℝ) * (n₁ : ℝ)) / (X : ℝ)) := by
    refine hcs_lhs.trans (hbcs.trans_eq ?_)
    congr 1
    symm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun a₂ ha₂ => ?_
    rw [hc_norm a₁ ha₁, hc_norm a₂ ha₂, one_mul, one_mul]
  set Jd : ℕ := Nat.log 2 L + 1
  have hJd_pos : 1 ≤ Jd := by dsimp [Jd]; omega
  have hL_lt_2 : L < 2 ^ (4 * k) := by
    have h1 : L ≤ 4 * X := by
      have hN1 : (1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (show 1 ≤ N_max by omega)
      have hLR : (L : ℝ) ≤ 4 * (X : ℝ) := by nlinarith only [hprod_box, hN1, hLpos]
      exact_mod_cast hLR
    exact lt_of_le_of_lt h1 (four_mul_pow10_lt_two_pow_four hk)
  have hJd_le_4k : Jd ≤ 4 * k := by
    have hlog : Nat.log 2 L < 4 * k := Nat.log_lt_of_lt_pow (by omega) hL_lt_2
    dsimp [Jd]; omega
  let δfn : ℕ → ℝ := fun j => (2 : ℝ) ^ j * (12 / (L : ℝ))
  let Sol : ℕ × ℕ → ℝ → Finset (ℕ × ℕ) := fun p d =>
    (I_N ×ˢ I_N).filter (fun q =>
      distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ d)
  have hkern_pt : ∀ θ : ℝ,
      dirichletKernelBound L θ ≤
        ∑ j ∈ Finset.range Jd, if distInt θ ≤ δfn j then 12 / δfn j else 0 := by
    intro θ
    have hterm_nn : ∀ j, 0 ≤ (if distInt θ ≤ δfn j then 12 / δfn j else 0) := fun j => by
      split_ifs
      · dsimp [δfn]; positivity
      · exact le_rfl
    by_cases h0 : distInt θ ≤ δfn 0
    · have hval : 12 / δfn 0 = (L : ℝ) := by dsimp [δfn]; field_simp [hLpos.ne']
      have hdk : dirichletKernelBound L θ ≤ (L : ℝ) := by
        unfold dirichletKernelBound
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      calc dirichletKernelBound L θ ≤ (L : ℝ) := hdk
        _ = if distInt θ ≤ δfn 0 then 12 / δfn 0 else 0 := by simp only [h0, ↓reduceIte, hval]
        _ ≤ ∑ j ∈ Finset.range Jd, if distInt θ ≤ δfn j then 12 / δfn j else 0 :=
            Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_range.mpr hJd_pos)
    · push Not at h0
      have hd_pos : 0 < distInt θ := lt_trans (by dsimp [δfn]; positivity) h0
      have htop : distInt θ ≤ δfn (Jd - 1) := by
        have h1 : (L : ℝ) < 2 * (2 : ℝ) ^ (Jd - 1) := by
          have hlt : L < 2 ^ Jd := Nat.lt_pow_succ_log_self (by norm_num) L
          have hpow : (2 : ℕ) ^ Jd = 2 * 2 ^ (Jd - 1) := by
            conv_lhs => rw [show Jd = (Jd - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow] at hlt; exact_mod_cast hlt
        have h6 : (6 : ℝ) ≤ δfn (Jd - 1) := by
          dsimp [δfn]; rw [mul_div_assoc', le_div_iff₀ hLpos]; linarith
        linarith [distInt_le_half θ]
      have hex : ∃ j, j < Jd ∧ distInt θ ≤ δfn j := ⟨Jd - 1, by omega, htop⟩
      let j₀ := Nat.find hex
      have hj₀_spec : j₀ < Jd ∧ distInt θ ≤ δfn j₀ := Nat.find_spec hex
      have hj₀_pos : 1 ≤ j₀ := by
        by_contra h1
        have hz : j₀ = 0 := by omega
        rw [hz] at hj₀_spec
        linarith [hj₀_spec.2, h0]
      have hj₀_prev : δfn (j₀ - 1) < distInt θ := by
        have hnot := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
        push Not at hnot; exact hnot (by omega)
      have hdk : dirichletKernelBound L θ ≤ 12 / δfn j₀ := by
        unfold dirichletKernelBound
        simp only [hd_pos.ne', ↓reduceIte]
        refine (min_le_right _ _).trans ?_
        have h2prev : δfn j₀ = 2 * δfn (j₀ - 1) := by
          dsimp [δfn]; conv_lhs => rw [show j₀ = (j₀ - 1) + 1 by omega, pow_succ]
          ring
        rw [h2prev]
        have hprev_pos : 0 < δfn (j₀ - 1) := by dsimp [δfn]; positivity
        calc 1 / (2 * distInt θ) ≤ 1 / (2 * δfn (j₀ - 1)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
          _ ≤ 12 / (2 * δfn (j₀ - 1)) :=
              div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc dirichletKernelBound L θ ≤ 12 / δfn j₀ := hdk
        _ = if distInt θ ≤ δfn j₀ then 12 / δfn j₀ else 0 := by simp only [hj₀_spec.2, ↓reduceIte]
        _ ≤ ∑ j ∈ Finset.range Jd, if distInt θ ≤ δfn j then 12 / δfn j else 0 :=
            Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_range.mpr hj₀_spec.1)
  have hsum_j :
      ((E'.card : ℝ) * S₀) ^ 2 ≤
        ∑ j ∈ Finset.range Jd, (L : ℝ) * (12 / δfn j) * ∑ p ∈ E' ×ˢ E', ((Sol p (δfn j)).card : ℝ) := by
    refine hcs_clean.trans ?_
    have hinner : ∀ p ∈ E' ×ˢ E',
        ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          dirichletKernelBound L (((p.2 : ℝ) * (n₂ : ℝ) - (p.1 : ℝ) * (n₁ : ℝ)) / (X : ℝ)) ≤
        ∑ j ∈ Finset.range Jd, (12 / δfn j) * ((Sol p (δfn j)).card : ℝ) := by
      intro p _
      rw [← Finset.sum_product']
      calc ∑ q ∈ I_N ×ˢ I_N,
            dirichletKernelBound L (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ))
          ≤ ∑ q ∈ I_N ×ˢ I_N, ∑ j ∈ Finset.range Jd,
              if distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ δfn j
              then 12 / δfn j else 0 := Finset.sum_le_sum fun q _ => hkern_pt _
        _ = ∑ j ∈ Finset.range Jd, ∑ q ∈ I_N ×ˢ I_N,
              if distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ δfn j
              then 12 / δfn j else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.range Jd, (12 / δfn j) * ((Sol p (δfn j)).card : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc (L : ℝ) * ∑ p ∈ E' ×ˢ E', ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          dirichletKernelBound L (((p.2 : ℝ) * (n₂ : ℝ) - (p.1 : ℝ) * (n₁ : ℝ)) / (X : ℝ))
        ≤ (L : ℝ) * ∑ p ∈ E' ×ˢ E', ∑ j ∈ Finset.range Jd, (12 / δfn j) * ((Sol p (δfn j)).card : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hLpos.le
      _ = ∑ j ∈ Finset.range Jd, (L : ℝ) * (12 / δfn j) * ∑ p ∈ E' ×ˢ E', ((Sol p (δfn j)).card : ℝ) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, mul_assoc]
  have hex_j : ∃ j₀ ∈ Finset.range Jd,
      ((E'.card : ℝ) * S₀) ^ 2 / (Jd : ℝ) ≤
        (L : ℝ) * (12 / δfn j₀) * ∑ p ∈ E' ×ˢ E', ((Sol p (δfn j₀)).card : ℝ) := by
    by_contra hnone; push Not at hnone
    have hlt : ∑ j ∈ Finset.range Jd, (L : ℝ) * (12 / δfn j) * ∑ p ∈ E' ×ˢ E', ((Sol p (δfn j)).card : ℝ) <
        ∑ _j ∈ Finset.range Jd, ((E'.card : ℝ) * S₀) ^ 2 / (Jd : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hnone
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast (show Jd ≠ 0 by omega) : (Jd : ℝ) ≠ 0)] at hlt
    linarith
  rcases hex_j with ⟨j₀, hj₀, hδ_sum⟩
  set delta : ℝ := δfn j₀
  have hdelta_lo : 12 / (L : ℝ) ≤ delta := by
    dsimp [delta, δfn]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ := one_le_pow₀ (by norm_num)
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 12) hLpos]
  have hdelta_hi : delta ≤ 12 := by
    dsimp [delta, δfn]
    have hj_le : j₀ ≤ Nat.log 2 L := by have := Finset.mem_range.mp hj₀; dsimp [Jd] at this; omega
    have h2j : (2 : ℝ) ^ j₀ ≤ (L : ℝ) := by
      have : 2 ^ j₀ ≤ L := le_trans (Nat.pow_le_pow_right (by norm_num) hj_le) (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast this
    rw [mul_div_assoc', div_le_iff₀ hLpos]; linarith
  have hJd_R : (Jd : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hJd_le_4k
  have hJd_posR : (0 : ℝ) < (Jd : ℝ) := by exact_mod_cast hJd_pos
  have hdiv : ((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ)) ≤ ((E'.card : ℝ) * S₀) ^ 2 / (Jd : ℝ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hJd_posR hJd_R
  exact ⟨delta, hdelta_lo, hdelta_hi, hdiv.trans hδ_sum⟩

/-- **Cauchy-Schwarz + dyadic `(delta, K)` pigeonhole + lattice dichotomy on a slice `E'`**:
If every `a ∈ E'` has `S₀ ≤ ‖S a‖`, then there exist `delta ∈ [12 / L_out, 12]` and `K ≥ K₀`
such that `#(B₂) + #(B₁) ≥ (#E' * S₀)^2 / (4000 * k^2 * L_out * N^2 * K)`. -/
lemma slice_bad_K_exists {k M₁ M₂ N_max : ℕ} (hk : 3 ≤ k) (hM : M₁ ≤ M₂)
    (hNmax : 4 ≤ N_max)
    (hprod_box : ((M₂ - M₁ + 1 : ℕ) : ℝ) * (N_max : ℝ) ≤ 4 * ((10 ^ k : ℕ) : ℝ))
    (E' I_N : Finset ℕ) (hE'_sub : E' ⊆ Finset.range (10 ^ k)) (_hE'_ne : E'.Nonempty)
    (hI_N : ∀ n ∈ I_N, 1 ≤ n ∧ n ≤ N_max)
    (α β : ℕ → ℂ) (hα : ∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1)
    {S₀ : ℝ} (hS₀_pos : 0 < S₀)
    (hS_lo : ∀ a ∈ E', S₀ ≤ ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
        α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖)
    (hK₀_ge : 800 ≤ S₀ ^ 2 / (4000 * (k : ℝ) * ((M₂ - M₁ + 1 : ℕ) : ℝ) * (3 * (N_max : ℝ)) ^ 2))
    (h3_ge : 3 ≤ (12 / ((M₂ - M₁ + 1 : ℕ) : ℝ)) * (3 * (N_max : ℝ)) ^ 2 *
        (S₀ ^ 2 / (4000 * (k : ℝ) * ((M₂ - M₁ + 1 : ℕ) : ℝ) * (3 * (N_max : ℝ)) ^ 2))) :
    let X : ℕ := 10 ^ k
    let L : ℕ := M₂ - M₁ + 1
    let N : ℝ := 3 * (N_max : ℝ)
    let K₀ : ℝ := S₀ ^ 2 / (4000 * (k : ℝ) * (L : ℝ) * N ^ 2)
    ∃ (delta K : ℝ),
      12 / (L : ℝ) ≤ delta ∧ delta ≤ 12 ∧
      N / (X : ℝ) ≤ delta ∧ delta ≤ N ∧
      K₀ ≤ K ∧ 800 ≤ K ∧ 200 < N * K ∧ 3 ≤ delta * N ^ 2 * K ∧
      ((E'.card : ℝ) * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K) ≤
        ((lineConcentratedPairs X N delta K E').card : ℝ) +
        ((simulApproxPairs X N K E').card : ℝ) := by
  classical
  intro X L N K₀
  have hX1 : 1 ≤ X := Nat.one_le_pow k 10 (by norm_num)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hN_ge12 : 12 ≤ N := by
    have h4 : (4 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hNmax
    dsimp [N]; linarith
  have hK₀_pos : 0 < K₀ := by linarith
  have hNX_le : N / (X : ℝ) ≤ 12 / (L : ℝ) := by
    rw [div_le_div_iff₀ hXpos hLpos]; dsimp [N]; linarith
  have hL_lt_2 : L < 2 ^ (4 * k) := by
    have h1 : L ≤ 4 * X := by
      have hN1 : (1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (show 1 ≤ N_max by omega)
      have hLR : (L : ℝ) ≤ 4 * (X : ℝ) := by nlinarith only [hprod_box, hN1, hLpos]
      exact_mod_cast hLR
    exact lt_of_le_of_lt h1 (four_mul_pow10_lt_two_pow_four hk)
  obtain ⟨delta, hdelta_lo, hdelta_hi, hδ_sum⟩ :=
    slice_dyadic_delta_exists hk hM hNmax hprod_box E' I_N α β hα hβ hS₀_pos hS_lo
  have hdelta_pos : 0 < delta := lt_of_lt_of_le (by positivity) hdelta_lo
  let Sol : ℕ × ℕ → ℝ → Finset (ℕ × ℕ) := fun p d =>
    (I_N ×ˢ I_N).filter (fun q =>
      distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ d)
  set Bad := (E' ×ˢ E').filter (fun p => 2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))
  have hgood_le :
      (L : ℝ) * (12 / delta) * ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
          ((Sol p delta).card : ℝ) ≤
        (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) := by
    have h1 : ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
          ((Sol p delta).card : ℝ) ≤
        ((E'.card : ℝ) ^ 2) * (2 * delta * K₀ * N ^ 2) := by
      calc ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
            ((Sol p delta).card : ℝ)
          ≤ ∑ _p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
              (2 * delta * K₀ * N ^ 2) :=
            Finset.sum_le_sum fun p hp => (not_le.mp (Finset.mem_filter.mp hp).2).le
        _ = ((((E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ)))).card : ℝ)) *
              (2 * delta * K₀ * N ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((E' ×ˢ E').card : ℝ) * (2 * delta * K₀ * N ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ = (E'.card : ℝ) ^ 2 * (2 * delta * K₀ * N ^ 2) := by
            rw [Finset.card_product, Nat.cast_mul, ← sq]
    have hk_posR : (0 : ℝ) < (k : ℝ) := by positivity
    calc (L : ℝ) * (12 / delta) *
          ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
            ((Sol p delta).card : ℝ)
        ≤ (L : ℝ) * (12 / delta) * ((E'.card : ℝ) ^ 2 * (2 * delta * K₀ * N ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 24 * (L : ℝ) * N ^ 2 * K₀ * (E'.card : ℝ) ^ 2 := by field_simp [hdelta_pos.ne']; ring
      _ = (24 / 4000 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (k : ℝ)) := by
          dsimp [K₀]; field_simp [hk_posR.ne', hLpos.ne', (pow_ne_zero 2 hNpos.ne')]
      _ ≤ (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) := by
          have hrew : (24 / 4000 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (k : ℝ)) =
              (96 / 4000 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) := by ring
          rw [hrew]
          have hnn : 0 ≤ ((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ)) := by positivity
          linarith
  have hbad_sum :
      (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) ≤
        (L : ℝ) * (12 / delta) * ∑ p ∈ Bad, ((Sol p delta).card : ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (E' ×ˢ E')
      (fun p => 2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ)) (f := fun p => ((Sol p delta).card : ℝ))
    have hmul : (L : ℝ) * (12 / delta) * ∑ p ∈ Bad, ((Sol p delta).card : ℝ) +
        (L : ℝ) * (12 / delta) *
          ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
            ((Sol p delta).card : ℝ) =
        (L : ℝ) * (12 / delta) * ∑ p ∈ E' ×ˢ E', ((Sol p delta).card : ℝ) := by
      rw [← mul_add, hsplit]
    linarith only [hδ_sum, hgood_le, hmul]
  let BadSlice : ℕ → Finset (ℕ × ℕ) := fun r =>
    Bad.filter (fun p =>
      2 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2 ≤ ((Sol p delta).card : ℝ) ∧
      ((Sol p delta).card : ℝ) < 4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2)
  have hbad_cover : Bad ⊆ (Finset.range (4 * k)).biUnion BadSlice := by
    intro p hp
    have hlo : 2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ) := (Finset.mem_filter.mp hp).2
    have hsol_le : ((Sol p delta).card : ℝ) ≤ (N_max : ℝ) ^ 2 := by
      have hsub : Sol p delta ⊆ I_N ×ˢ I_N := Finset.filter_subset _ _
      have hI_card : I_N.card ≤ N_max := by
        have hsub2 : I_N ⊆ Finset.Icc 1 N_max := fun n hn => Finset.mem_Icc.mpr (hI_N n hn)
        calc I_N.card ≤ (Finset.Icc 1 N_max).card := Finset.card_le_card hsub2
          _ = N_max := by rw [Nat.card_Icc]; omega
      have hnat : (Sol p delta).card ≤ N_max * N_max := by
        calc (Sol p delta).card ≤ (I_N ×ˢ I_N).card := Finset.card_le_card hsub
          _ = I_N.card * I_N.card := Finset.card_product _ _
          _ ≤ N_max * N_max := Nat.mul_le_mul hI_card hI_card
      rw [sq]; exact_mod_cast hnat
    set ratio : ℝ := ((Sol p delta).card : ℝ) / (2 * delta * K₀ * N ^ 2)
    have hrat_ge1 : 1 ≤ ratio := (one_le_div (by positivity)).mpr hlo
    have hrat_lt : ratio < (L : ℝ) := by
      dsimp [ratio]; rw [div_lt_iff₀ (by positivity)]
      have h1 : (N_max : ℝ) ^ 2 ≤ N ^ 2 := by dsimp [N]; nlinarith
      have h2 : 12 / (L : ℝ) * (L : ℝ) = 12 := div_mul_cancel₀ 12 hLpos.ne'
      have h3 : 24 * K₀ * N ^ 2 ≤ 2 * delta * K₀ * N ^ 2 * (L : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hdelta_lo hLpos.le
        rw [h2] at hmul
        have hnn : 0 ≤ 2 * K₀ * N ^ 2 := by positivity
        nlinarith only [hmul, hnn]
      nlinarith only [hsol_le, h1, h3, hK₀_ge, hNpos]
    set m_rat : ℕ := Nat.floor ratio
    have hm_ge1 : 1 ≤ m_rat := Nat.le_floor hrat_ge1
    set r : ℕ := Nat.log 2 m_rat
    have hr_lt : r < 4 * k := by
      have hm_lt : m_rat < 2 ^ (4 * k) := by
        have h1 : (m_rat : ℝ) ≤ ratio := Nat.floor_le (by positivity)
        have h2 : (m_rat : ℝ) < (L : ℝ) := lt_of_le_of_lt h1 hrat_lt
        have h3 : m_rat < L := by exact_mod_cast h2
        exact lt_trans h3 hL_lt_2
      exact Nat.log_lt_of_lt_pow (by omega) hm_lt
    have h2r_le : (2 : ℝ) ^ r ≤ ratio := by
      have h1 : 2 ^ r ≤ m_rat := Nat.pow_log_le_self 2 (by omega)
      have h2 : (2 : ℝ) ^ r ≤ (m_rat : ℝ) := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le (by positivity))
    have hrat_lt_2r1 : ratio < 2 * (2 : ℝ) ^ r := by
      have h1 : m_rat + 1 ≤ 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) m_rat
      have h2 : (m_rat : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ r := by
        have hR : ((m_rat + 1 : ℕ) : ℝ) ≤ ((2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hR; rw [pow_succ] at hR; linarith
      exact lt_of_lt_of_le (Nat.lt_floor_add_one ratio) h2
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩⟩
    · have := (le_div_iff₀ (by positivity : 0 < 2 * delta * K₀ * N ^ 2)).mp h2r_le
      linarith
    · have := (div_lt_iff₀ (by positivity : 0 < 2 * delta * K₀ * N ^ 2)).mp hrat_lt_2r1
      linarith
  have hsum_r :
      (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) ≤
        ∑ r ∈ Finset.range (4 * k),
          (L : ℝ) * (12 / delta) * ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by
    refine hbad_sum.trans ?_
    have h1 : ∑ p ∈ Bad, ((Sol p delta).card : ℝ) ≤
        ∑ r ∈ Finset.range (4 * k), ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hbad_cover (fun _ _ _ => Nat.cast_nonneg _)).trans
        (sum_biUnion_le_sum_sum _ BadSlice _ (fun _ => Nat.cast_nonneg _))
    calc (L : ℝ) * (12 / delta) * ∑ p ∈ Bad, ((Sol p delta).card : ℝ)
        ≤ (L : ℝ) * (12 / delta) * ∑ r ∈ Finset.range (4 * k), ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∑ r ∈ Finset.range (4 * k), (L : ℝ) * (12 / delta) * ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ r ∈ Finset.range (4 * k),
            (L : ℝ) * (12 / delta) * ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hbr : ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ) ≤
              ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by
            calc ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ)
                ≤ ∑ _p ∈ BadSlice r, (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) :=
                  Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.2.le
              _ = ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          calc (L : ℝ) * (12 / delta) * ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ)
              ≤ (L : ℝ) * (12 / delta) * (((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2)) :=
                mul_le_mul_of_nonneg_left hbr (by positivity)
            _ = (L : ℝ) * (12 / delta) * ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by ring
  have hex_r : ∃ r₀ ∈ Finset.range (4 * k),
      (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) / ((4 * k : ℕ) : ℝ) ≤
        (L : ℝ) * (12 / delta) * ((BadSlice r₀).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r₀ * K₀) * N ^ 2) := by
    by_contra hnone; push Not at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hnone
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast (show 4 * k ≠ 0 by omega) : ((4 * k : ℕ) : ℝ) ≠ 0)] at hlt
    exact absurd hlt (not_lt.mpr hsum_r)
  rcases hex_r with ⟨r₀, _, hr₀_bd⟩
  set K : ℝ := (2 : ℝ) ^ r₀ * K₀
  have hK_ge_K₀ : K₀ ≤ K := by
    dsimp [K]; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r₀ := one_le_pow₀ (by norm_num)
    nlinarith only [h1, hK₀_pos]
  have hK_ge_800 : 800 ≤ K := le_trans hK₀_ge hK_ge_K₀
  have hNK_gt : 200 < N * K := by nlinarith only [hN_ge12, hK_ge_800]
  have h3_K : 3 ≤ delta * N ^ 2 * K := by
    have h1 : (12 / (L : ℝ)) * N ^ 2 * K₀ ≤ delta * N ^ 2 * K :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdelta_lo (sq_nonneg N)) hK_ge_K₀ hK₀_pos.le (by positivity)
    exact le_trans h3_ge h1
  have hsub_dich : BadSlice r₀ ⊆ lineConcentratedPairs X N delta K E' ∪ simulApproxPairs X N K E' := by
    intro p hp
    have hp_bad := (Finset.mem_filter.mp hp).1
    have hp_prod := (Finset.mem_filter.mp hp_bad).1
    rcases Finset.mem_product.mp hp_prod with ⟨ha1E, ha2E⟩
    have hsol_card : 2 * delta * K * N ^ 2 ≤ ((Sol p delta).card : ℝ) := (Finset.mem_filter.mp hp).2.1
    exact bad_pair_mem_dichotomy hX1 hNmax (hNX_le.trans hdelta_lo) (hdelta_hi.trans hN_ge12)
      hK_ge_800 hNK_gt E' I_N hE'_sub hI_N ha1E ha2E hsol_card
  have hcard_union : ((BadSlice r₀).card : ℝ) ≤
      ((lineConcentratedPairs X N delta K E').card : ℝ) +
      ((simulApproxPairs X N K E').card : ℝ) := by
    have hnat : (BadSlice r₀).card ≤
        (lineConcentratedPairs X N delta K E').card + (simulApproxPairs X N K E').card :=
      (Finset.card_le_card hsub_dich).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hbad_lb : ((E'.card : ℝ) * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K) ≤
      ((BadSlice r₀).card : ℝ) := by
    have hr₀_clean :
        (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) / ((4 * k : ℕ) : ℝ) ≤
          48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by
      have heq : (L : ℝ) * (12 / delta) * ((BadSlice r₀).card : ℝ) * (4 * delta * K * N ^ 2) =
          48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by
        have h12 : (12 / delta) * delta = 12 := div_mul_cancel₀ 12 hdelta_pos.ne'
        calc (L : ℝ) * (12 / delta) * ((BadSlice r₀).card : ℝ) * (4 * delta * K * N ^ 2)
            = 4 * ((12 / delta) * delta) * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by ring
          _ = 48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by rw [h12]; ring
      rw [← heq]
      exact hr₀_bd
    have hk_posR : (0 : ℝ) < (k : ℝ) := by positivity
    have hstep : ((E'.card : ℝ) * S₀) ^ 2 / (32 * (k : ℝ) ^ 2) ≤
        48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by
      have hrew : (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) / ((4 * k : ℕ) : ℝ) =
          ((E'.card : ℝ) * S₀) ^ 2 / (32 * (k : ℝ) ^ 2) := by
        push_cast; field_simp [hk_posR.ne']; ring
      exact hrew ▸ hr₀_clean
    have h48 : 32 * (48 : ℝ) ≤ 4000 := by norm_num
    rw [div_le_iff₀ (by positivity)]
    have hstep2 := (div_le_iff₀ (by positivity : 0 < 32 * (k : ℝ) ^ 2)).mp hstep
    have hnn : 0 ≤ (k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by positivity
    have hrew1 : 48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) * (32 * (k : ℝ) ^ 2) =
        (32 * 48) * ((k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ)) := by ring
    have hrew2 : ((BadSlice r₀).card : ℝ) * (4000 * (k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K) =
        4000 * ((k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ)) := by ring
    rw [hrew1] at hstep2; rw [hrew2]
    nlinarith only [hstep2, h48, hnn]
  exact ⟨delta, K, hdelta_lo, hdelta_hi, hNX_le.trans hdelta_lo, hdelta_hi.trans hN_ge12,
    hK_ge_K₀, hK_ge_800, hNK_gt, h3_K, hbad_lb.trans hcard_union⟩

end SliceReduction

section B1Bound

/-- Bound `B₁` (`simulApproxPairs`) by `< RHS / 2` using `simulApproxPairs_eq_empty_of_disjoint_majorArcs`
and `card_simulApproxPairs_le`. -/
lemma b1_lt_half_rhs {a₀ A k : ℕ} (ha₀ : a₀ < 10) (hk : 2 ≤ k)
    {C_div : ℝ} (hC_div : 1 ≤ C_div)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ((1 : ℝ) / 1000))
    {L N K S₀ F : ℝ} (hL : 0 < L) (hN : 0 < N) (hK : 0 < K) (hS₀ : 0 < S₀) (hF : 0 < F)
    (hLN : L * N ≤ 12 * ((10 ^ k : ℕ) : ℝ))
    (hK_ge : S₀ ^ 2 / (4000 * (k : ℝ) * L * N ^ 2) ≤ K)
    (hS₀_ge : ((10 ^ k : ℕ) : ℝ) ^ ((57 : ℝ) / 80 - 1 / 100000) ≤ S₀)
    (E' : Finset ℕ) (hE' : E' ⊆ nonTenFreqs k)
    (hE'F : ∀ a ∈ E', F ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)))
    (hdisj : Disjoint E' (majorArcFreqs k (200 * k ^ (100 * A + 1000))))
    (hviol : ((10 ^ k : ℕ) : ℝ) / (320 * (k : ℝ) ^ (A + 2)) < (E'.card : ℝ) * F * S₀)
    (hk_t1 : 4 * (10 : ℝ) ^ 33 * C_div < (k : ℝ) ^ 18)
    (hk_t2 : 2 * (10 : ℝ) ^ 45 * (k : ℝ) ^ (A + 15) < ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 30))
    (hk_QX : (10 : ℝ) ^ 10 * (k : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42 : ℝ) / 100)) :
    ((simulApproxPairs (10 ^ k) N K E').card : ℝ) <
      (((E'.card : ℝ) * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * L * N ^ 2 * K)) / 2 := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set Q_maj : ℕ := 200 * k ^ (100 * A + 1000)
  set Q_max : ℝ := 100 * X / (N * K)
  set RHS : ℝ := ((E'.card : ℝ) * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * L * N ^ 2 * K)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hE'card_pos : 0 < (E'.card : ℝ) := by
    by_contra h0; push Not at h0
    have hEq : (E'.card : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [hEq, zero_mul, zero_mul] at hviol
    have : 0 < X / (320 * (k : ℝ) ^ (A + 2)) := by positivity
    linarith
  have hRHS_pos : 0 < RHS := by dsimp [RHS]; positivity
  by_cases hQ_le : Q_max ≤ (Q_maj : ℝ)
  · have hemp := simulApproxPairs_eq_empty_of_disjoint_majorArcs (k := k) (Q_maj := Q_maj)
      hN hK hQ_le E' hE' hdisj
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith
  · push Not at hQ_le
    have hQmaj_ge1 : (1 : ℝ) ≤ (Q_maj : ℝ) := by
      dsimp [Q_maj]
      have hk1 : 1 ≤ k := by omega
      have : 1 ≤ 200 * k ^ (100 * A + 1000) := Nat.mul_pos (by norm_num) (Nat.pow_pos hk1)
      exact_mod_cast this
    have hQ1 : 1 ≤ Q_max := le_trans hQmaj_ge1 hQ_le.le
    have hQpos : 0 < Q_max := by linarith
    have hQ_ub : Q_max ≤ 4800000 * (k : ℝ) * X ^ 2 / S₀ ^ 2 := by
      have hNK_lo : S₀ ^ 2 / (48000 * (k : ℝ) * X) ≤ N * K := by
        have h1 : S₀ ^ 2 / (4000 * (k : ℝ) * L * N) ≤ N * K := by
          have := mul_le_mul_of_nonneg_left hK_ge hN.le
          refine le_trans ?_ this
          have : N * (S₀ ^ 2 / (4000 * (k : ℝ) * L * N ^ 2)) = S₀ ^ 2 / (4000 * (k : ℝ) * L * N) := by
            field_simp [hN.ne', hL.ne', hk_pos.ne']
          linarith
        have h2 : S₀ ^ 2 / (48000 * (k : ℝ) * X) ≤ S₀ ^ 2 / (4000 * (k : ℝ) * L * N) := by
          refine div_le_div_of_nonneg_left (sq_nonneg S₀) (by positivity) ?_
          nlinarith only [hLN, hk_pos]
        exact le_trans h2 h1
      dsimp [Q_max]
      calc 100 * X / (N * K) ≤ 100 * X / (S₀ ^ 2 / (48000 * (k : ℝ) * X)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hNK_lo
        _ = 4800000 * (k : ℝ) * X ^ 2 / S₀ ^ 2 := by field_simp [hS₀.ne', hk_pos.ne', hXpos.ne']; ring
    have hQX : 2000 * Q_max ≤ X := by
      have hSsq : X ^ ((142 : ℝ) / 100) ≤ S₀ ^ 2 := by
        calc X ^ ((142 : ℝ) / 100) ≤ X ^ (2 * ((57 : ℝ) / 80 - 1 / 100000)) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = (X ^ ((57 : ℝ) / 80 - 1 / 100000)) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
          _ ≤ S₀ ^ 2 := pow_le_pow_left₀ (by positivity) hS₀_ge 2
      have h1 : 2000 * Q_max ≤ 9600000000 * (k : ℝ) * X ^ 2 / X ^ ((142 : ℝ) / 100) := by
        calc 2000 * Q_max ≤ 2000 * (4800000 * (k : ℝ) * X ^ 2 / S₀ ^ 2) :=
              mul_le_mul_of_nonneg_left hQ_ub (by norm_num)
          _ = 9600000000 * (k : ℝ) * X ^ 2 / S₀ ^ 2 := by ring
          _ ≤ 9600000000 * (k : ℝ) * X ^ 2 / X ^ ((142 : ℝ) / 100) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hSsq
      refine h1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hpow : X * X ^ ((142 : ℝ) / 100) = X ^ 2 * X ^ ((42 : ℝ) / 100) := by
        calc X * X ^ ((142 : ℝ) / 100) = X ^ (1 : ℝ) * X ^ ((142 : ℝ) / 100) := by rw [Real.rpow_one]
          _ = X ^ (1 + (142 : ℝ) / 100) := (Real.rpow_add hXpos _ _).symm
          _ = X ^ ((2 : ℝ) + (42 : ℝ) / 100) := by congr 1; norm_num
          _ = X ^ (2 : ℝ) * X ^ ((42 : ℝ) / 100) := Real.rpow_add hXpos _ _
          _ = X ^ 2 * X ^ ((42 : ℝ) / 100) := by norm_cast
      rw [hpow]
      have hcoef : 9600000000 * (k : ℝ) ≤ (10 : ℝ) ^ 10 * (k : ℝ) := by linarith
      have hmul : 9600000000 * (k : ℝ) * X ^ 2 ≤ X ^ ((42 : ℝ) / 100) * X ^ 2 :=
        mul_le_mul_of_nonneg_right (hcoef.trans hk_QX) (sq_nonneg X)
      linarith
    have hE'_range : E' ⊆ Finset.range (10 ^ k) :=
      fun a ha => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp (hE' ha)).1).2
    have hsim := card_simulApproxPairs_le ha₀ hk hN hK hF (by linarith) (by norm_num) (by norm_num)
      hdiv hQ1 hQX E' hE'_range hE'F
    dsimp only at hsim
    have hRHS4_lo : ((E'.card : ℝ) * S₀) ^ 2 * Q_max / (19200000 * (k : ℝ) ^ 2 * X ^ 2) ≤ RHS / 4 := by
      have hdenom : 4000 * (k : ℝ) ^ 2 * L * N ^ 2 * K ≤ 4800000 * (k : ℝ) ^ 2 * X ^ 2 / Q_max := by
        have hNK_eq : N * K = 100 * X / Q_max := by
          dsimp [Q_max]; field_simp [hN.ne', hK.ne', hXpos.ne']
        have h1 : (L * N) * (100 * X / Q_max) ≤ (12 * X) * (100 * X / Q_max) :=
          mul_le_mul_of_nonneg_right hLN (by positivity)
        have h2 : 4000 * (k : ℝ) ^ 2 * ((L * N) * (100 * X / Q_max)) ≤
            4000 * (k : ℝ) ^ 2 * ((12 * X) * (100 * X / Q_max)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        calc 4000 * (k : ℝ) ^ 2 * L * N ^ 2 * K
            = 4000 * (k : ℝ) ^ 2 * ((L * N) * (N * K)) := by ring
          _ = 4000 * (k : ℝ) ^ 2 * ((L * N) * (100 * X / Q_max)) := by rw [hNK_eq]
          _ ≤ 4000 * (k : ℝ) ^ 2 * ((12 * X) * (100 * X / Q_max)) := h2
          _ = 4800000 * (k : ℝ) ^ 2 * X ^ 2 / Q_max := by ring
      have hRHS_lo : ((E'.card : ℝ) * S₀) ^ 2 / (4800000 * (k : ℝ) ^ 2 * X ^ 2 / Q_max) ≤ RHS :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hdenom
      have hrew : ((E'.card : ℝ) * S₀) ^ 2 / (4800000 * (k : ℝ) ^ 2 * X ^ 2 / Q_max) / 4 =
          ((E'.card : ℝ) * S₀) ^ 2 * Q_max / (19200000 * (k : ℝ) ^ 2 * X ^ 2) := by
        field_simp [hQpos.ne', hk_pos.ne', hXpos.ne']; ring
      linarith [div_le_div_of_nonneg_right hRHS_lo (by norm_num : (0 : ℝ) ≤ 4)]
    have hT1 : 10 ^ 21 * (k : ℝ) ^ 9 * (C_div * Q_max ^ ((457603 : ℝ) / 474320 + 1 / 1000) / F ^ 2) < RHS / 4 := by
      have hES_lo : X / (320 * (k : ℝ) ^ (A + 2) * F) < (E'.card : ℝ) * S₀ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ (by positivity : 0 < 320 * (k : ℝ) ^ (A + 2))).mp hviol
        nlinarith only [h1]
      have hES_sq : (X / (320 * (k : ℝ) ^ (A + 2) * F)) ^ 2 < ((E'.card : ℝ) * S₀) ^ 2 :=
        pow_lt_pow_left₀ hES_lo (by positivity) (by norm_num)
      have hRHS4_F : Q_max / (2 * (10 : ℝ) ^ 12 * (k : ℝ) ^ (2 * A + 6) * F ^ 2) < RHS / 4 := by
        refine lt_of_lt_of_le ?_ hRHS4_lo
        have h1 : (X / (320 * (k : ℝ) ^ (A + 2) * F)) ^ 2 * Q_max / (19200000 * (k : ℝ) ^ 2 * X ^ 2) <
            ((E'.card : ℝ) * S₀) ^ 2 * Q_max / (19200000 * (k : ℝ) ^ 2 * X ^ 2) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hES_sq hQpos) (by positivity)
        refine lt_of_le_of_lt ?_ h1
        have hsimp : (X / (320 * (k : ℝ) ^ (A + 2) * F)) ^ 2 * Q_max / (19200000 * (k : ℝ) ^ 2 * X ^ 2) =
            Q_max / (1966080000000 * (k : ℝ) ^ (2 * A + 6) * F ^ 2) := by
          have hkpow : ((k : ℝ) ^ (A + 2)) ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) ^ (2 * A + 6) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          field_simp [hk_pos.ne', hXpos.ne', hF.ne']
          rw [← hkpow]; ring
        rw [hsimp]
        refine div_le_div_of_nonneg_left hQpos.le (by positivity) ?_
        have hnn : 0 ≤ (k : ℝ) ^ (2 * A + 6) * F ^ 2 := by positivity
        nlinarith only [hnn]
      refine lt_of_le_of_lt ?_ hRHS4_F
      have hQ_sav : Q_max ^ ((457603 : ℝ) / 474320 + 1 / 1000) * Q_max ^ ((1 : ℝ) / 30) ≤ Q_max := by
        rw [← Real.rpow_add hQpos]
        calc Q_max ^ ((457603 : ℝ) / 474320 + 1 / 1000 + 1 / 30) ≤ Q_max ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
          _ = Q_max := Real.rpow_one Q_max
      have hQ_rpow_ge : (k : ℝ) ^ (2 * A + 33) ≤ Q_max ^ ((1 : ℝ) / 30) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have h1 : (k : ℝ) ^ (30 * (2 * A + 33)) ≤ (Q_maj : ℝ) := by
          dsimp [Q_maj]; push_cast
          have hpow_le : (k : ℝ) ^ (30 * (2 * A + 33)) ≤ (k : ℝ) ^ (100 * A + 1000) :=
            pow_le_pow_right₀ hk1 (by omega)
          have hnn : 0 ≤ (k : ℝ) ^ (100 * A + 1000) := by positivity
          nlinarith only [hpow_le, hnn]
        have h2 : (k : ℝ) ^ (30 * (2 * A + 33)) ≤ Q_max := le_trans h1 hQ_le.le
        calc (k : ℝ) ^ (2 * A + 33)
            = ((k : ℝ) ^ (30 * (2 * A + 33))) ^ ((1 : ℝ) / 30) := by
              rw [← Real.rpow_natCast (k : ℝ) (30 * (2 * A + 33)), ← Real.rpow_mul hk_pos.le]
              have hexp : ((30 * (2 * A + 33) : ℕ) : ℝ) * ((1 : ℝ) / 30) = ((2 * A + 33 : ℕ) : ℝ) := by
                push_cast; ring
              rw [hexp, Real.rpow_natCast]
          _ ≤ Q_max ^ ((1 : ℝ) / 30) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
      have hcoef_le : 10 ^ 21 * (k : ℝ) ^ 9 * C_div * (2 * (10 : ℝ) ^ 12 * (k : ℝ) ^ (2 * A + 6)) ≤
          Q_max ^ ((1 : ℝ) / 30) := by
        have h1 : 10 ^ 21 * (k : ℝ) ^ 9 * C_div * (2 * (10 : ℝ) ^ 12 * (k : ℝ) ^ (2 * A + 6)) =
            (2 * (10 : ℝ) ^ 33 * C_div) * (k : ℝ) ^ (2 * A + 15) := by
          have hkpow : (k : ℝ) ^ 9 * (k : ℝ) ^ (2 * A + 6) = (k : ℝ) ^ (2 * A + 15) := by
            rw [← pow_add]; congr 1; omega
          calc 10 ^ 21 * (k : ℝ) ^ 9 * C_div * (2 * (10 : ℝ) ^ 12 * (k : ℝ) ^ (2 * A + 6))
              = (2 * (10 : ℝ) ^ 33 * C_div) * ((k : ℝ) ^ 9 * (k : ℝ) ^ (2 * A + 6)) := by ring
            _ = (2 * (10 : ℝ) ^ 33 * C_div) * (k : ℝ) ^ (2 * A + 15) := by rw [hkpow]
        rw [h1]
        have h2 : (2 * (10 : ℝ) ^ 33 * C_div) * (k : ℝ) ^ (2 * A + 15) ≤
            (k : ℝ) ^ 18 * (k : ℝ) ^ (2 * A + 15) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hkpow2 : (k : ℝ) ^ 18 * (k : ℝ) ^ (2 * A + 15) = (k : ℝ) ^ (2 * A + 33) := by
          rw [← pow_add]; congr 1; omega
        rw [hkpow2] at h2
        exact le_trans h2 hQ_rpow_ge
      have hmul := mul_le_mul_of_nonneg_left hcoef_le
        (Real.rpow_nonneg hQpos.le ((457603 : ℝ) / 474320 + 1 / 1000))
      have hle_Q : Q_max ^ ((457603 : ℝ) / 474320 + 1 / 1000) *
          (10 ^ 21 * (k : ℝ) ^ 9 * C_div * (2 * (10 : ℝ) ^ 12 * (k : ℝ) ^ (2 * A + 6))) ≤ Q_max :=
        hmul.trans hQ_sav
      have hdiv_F := div_le_div_of_nonneg_right hle_Q
        (by positivity : (0 : ℝ) ≤ 2 * (10 : ℝ) ^ 12 * (k : ℝ) ^ (2 * A + 6) * F ^ 2)
      refine le_trans ?_ hdiv_F
      have hEq : 10 ^ 21 * (k : ℝ) ^ 9 * (C_div * Q_max ^ ((457603 : ℝ) / 474320 + 1 / 1000) / F ^ 2) =
          Q_max ^ ((457603 : ℝ) / 474320 + 1 / 1000) *
            (10 ^ 21 * (k : ℝ) ^ 9 * C_div * (2 * (10 : ℝ) ^ 12 * (k : ℝ) ^ (2 * A + 6))) /
            (2 * (10 : ℝ) ^ 12 * (k : ℝ) ^ (2 * A + 6) * F ^ 2) := by
        field_simp [hk_pos.ne', hF.ne']
      linarith
    have hT2 : 10 ^ 21 * (k : ℝ) ^ 9 * ((E'.card : ℝ) * Q_max ^ 3 / (F * X ^ ((31 : ℝ) / 21))) < RHS / 4 := by
      refine lt_of_lt_of_le ?_ hRHS4_lo
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      have hQ2 : Q_max ^ 2 ≤ (4800000 * (k : ℝ) * X ^ 2 / S₀ ^ 2) ^ 2 :=
        pow_le_pow_left₀ hQpos.le hQ_ub 2
      have hX_over_S : X / S₀ ≤ X ^ ((23 : ℝ) / 80 + 1 / 100000) := by
        rw [div_le_iff₀ hS₀]
        have h1 : X = X ^ ((23 : ℝ) / 80 + 1 / 100000) * X ^ ((57 : ℝ) / 80 - 1 / 100000) := by
          rw [← Real.rpow_add hXpos]; norm_num
        conv_lhs => rw [h1]
        exact mul_le_mul_of_nonneg_left hS₀_ge (by positivity)
      have hXS5 : (X / S₀) ^ 5 ≤ X ^ ((31 : ℝ) / 21 - 1 / 30) := by
        calc (X / S₀) ^ 5 ≤ (X ^ ((23 : ℝ) / 80 + 1 / 100000)) ^ (5 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hX_over_S 5
          _ = X ^ (5 * ((23 : ℝ) / 80 + 1 / 100000)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; ring
          _ ≤ X ^ ((31 : ℝ) / 21 - 1 / 30) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hstep1 :
          10 ^ 21 * (k : ℝ) ^ 9 * ((E'.card : ℝ) * Q_max ^ 3) * (19200000 * (k : ℝ) ^ 2 * X ^ 2) ≤
          (10 ^ 21 * 19200000 * 4800000 ^ 2) * (k : ℝ) ^ 13 *
            ((X / S₀) ^ 5) * (X * (E'.card : ℝ) * S₀ * Q_max) := by
        have hrew : (10 ^ 21 * 19200000 * 4800000 ^ 2) * (k : ℝ) ^ 13 *
            ((X / S₀) ^ 5) * (X * (E'.card : ℝ) * S₀ * Q_max) =
            10 ^ 21 * (k : ℝ) ^ 9 * ((E'.card : ℝ) * ((4800000 * (k : ℝ) * X ^ 2 / S₀ ^ 2) ^ 2 * Q_max)) *
              (19200000 * (k : ℝ) ^ 2 * X ^ 2) := by
          field_simp [hS₀.ne']
        rw [hrew]
        have hQ3 : Q_max ^ 3 ≤ (4800000 * (k : ℝ) * X ^ 2 / S₀ ^ 2) ^ 2 * Q_max := by
          calc Q_max ^ 3 = Q_max ^ 2 * Q_max := by ring
            _ ≤ (4800000 * (k : ℝ) * X ^ 2 / S₀ ^ 2) ^ 2 * Q_max :=
                mul_le_mul_of_nonneg_right hQ2 hQpos.le
        have hnn : 0 ≤ 10 ^ 21 * (k : ℝ) ^ 9 * (E'.card : ℝ) * (19200000 * (k : ℝ) ^ 2 * X ^ 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hQ3 hnn
        linarith
      have hstep2 :
          (10 ^ 21 * 19200000 * 4800000 ^ 2) * (k : ℝ) ^ 13 *
            ((X / S₀) ^ 5) * (X * (E'.card : ℝ) * S₀ * Q_max) <
          (10 ^ 21 * 19200000 * 4800000 ^ 2 * 320) * (k : ℝ) ^ (A + 15) *
            X ^ ((31 : ℝ) / 21 - 1 / 30) * ((E'.card : ℝ) ^ 2 * S₀ ^ 2 * Q_max * F) := by
        have hX_lt : X < 320 * (k : ℝ) ^ (A + 2) * ((E'.card : ℝ) * F * S₀) := by
          have h1 := (div_lt_iff₀ (by positivity : 0 < 320 * (k : ℝ) ^ (A + 2))).mp hviol
          linarith
        have h1 : (10 ^ 21 * 19200000 * 4800000 ^ 2) * (k : ℝ) ^ 13 *
            ((X / S₀) ^ 5) * (X * (E'.card : ℝ) * S₀ * Q_max) ≤
            (10 ^ 21 * 19200000 * 4800000 ^ 2) * (k : ℝ) ^ 13 *
            X ^ ((31 : ℝ) / 21 - 1 / 30) * (X * (E'.card : ℝ) * S₀ * Q_max) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXS5 (by positivity)) (by positivity)
        refine lt_of_le_of_lt h1 ?_
        have h2 : X * ((E'.card : ℝ) * S₀ * Q_max) <
            (320 * (k : ℝ) ^ (A + 2) * ((E'.card : ℝ) * F * S₀)) * ((E'.card : ℝ) * S₀ * Q_max) :=
          mul_lt_mul_of_pos_right hX_lt (by positivity)
        have h3 := mul_lt_mul_of_pos_left h2
          (show 0 < (10 ^ 21 * 19200000 * 4800000 ^ 2) * (k : ℝ) ^ 13 * X ^ ((31 : ℝ) / 21 - 1 / 30) by positivity)
        have hkpow : (k : ℝ) ^ 13 * (k : ℝ) ^ (A + 2) = (k : ℝ) ^ (A + 15) := by
          rw [← pow_add]; congr 1; omega
        calc (10 ^ 21 * 19200000 * 4800000 ^ 2) * (k : ℝ) ^ 13 * X ^ ((31 : ℝ) / 21 - 1 / 30) *
              (X * (E'.card : ℝ) * S₀ * Q_max)
            = (10 ^ 21 * 19200000 * 4800000 ^ 2) * (k : ℝ) ^ 13 * X ^ ((31 : ℝ) / 21 - 1 / 30) *
              (X * ((E'.card : ℝ) * S₀ * Q_max)) := by ring
          _ < (10 ^ 21 * 19200000 * 4800000 ^ 2) * (k : ℝ) ^ 13 * X ^ ((31 : ℝ) / 21 - 1 / 30) *
              (320 * (k : ℝ) ^ (A + 2) * ((E'.card : ℝ) * F * S₀) * ((E'.card : ℝ) * S₀ * Q_max)) := h3
          _ = (10 ^ 21 * 19200000 * 4800000 ^ 2 * 320) * ((k : ℝ) ^ 13 * (k : ℝ) ^ (A + 2)) *
              X ^ ((31 : ℝ) / 21 - 1 / 30) * ((E'.card : ℝ) ^ 2 * S₀ ^ 2 * Q_max * F) := by ring
          _ = (10 ^ 21 * 19200000 * 4800000 ^ 2 * 320) * (k : ℝ) ^ (A + 15) *
              X ^ ((31 : ℝ) / 21 - 1 / 30) * ((E'.card : ℝ) ^ 2 * S₀ ^ 2 * Q_max * F) := by rw [hkpow]
      have hstep3 :
          (10 ^ 21 * 19200000 * 4800000 ^ 2 * 320) * (k : ℝ) ^ (A + 15) *
            X ^ ((31 : ℝ) / 21 - 1 / 30) * ((E'.card : ℝ) ^ 2 * S₀ ^ 2 * Q_max * F) <
          ((E'.card : ℝ) * S₀) ^ 2 * Q_max * (F * X ^ ((31 : ℝ) / 21)) := by
        have hcoef : (10 ^ 21 * 19200000 * 4800000 ^ 2 * 320 : ℝ) ≤ 2 * (10 : ℝ) ^ 45 := by norm_num
        have hpow_split : X ^ ((31 : ℝ) / 21 - 1 / 30) * X ^ ((1 : ℝ) / 30) = X ^ ((31 : ℝ) / 21) := by
          rw [← Real.rpow_add hXpos]; congr 1; norm_num
        have hlt1 : (10 ^ 21 * 19200000 * 4800000 ^ 2 * 320) * (k : ℝ) ^ (A + 15) < X ^ ((1 : ℝ) / 30) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcoef (by positivity)) hk_t2
        have hlt2 := mul_lt_mul_of_pos_right hlt1
          (show 0 < X ^ ((31 : ℝ) / 21 - 1 / 30) * ((E'.card : ℝ) ^ 2 * S₀ ^ 2 * Q_max * F) by positivity)
        calc (10 ^ 21 * 19200000 * 4800000 ^ 2 * 320) * (k : ℝ) ^ (A + 15) *
              X ^ ((31 : ℝ) / 21 - 1 / 30) * ((E'.card : ℝ) ^ 2 * S₀ ^ 2 * Q_max * F)
            = ((10 ^ 21 * 19200000 * 4800000 ^ 2 * 320) * (k : ℝ) ^ (A + 15)) *
              (X ^ ((31 : ℝ) / 21 - 1 / 30) * ((E'.card : ℝ) ^ 2 * S₀ ^ 2 * Q_max * F)) := by ring
          _ < X ^ ((1 : ℝ) / 30) * (X ^ ((31 : ℝ) / 21 - 1 / 30) * ((E'.card : ℝ) ^ 2 * S₀ ^ 2 * Q_max * F)) := hlt2
          _ = ((E'.card : ℝ) * S₀) ^ 2 * Q_max * (F * (X ^ ((31 : ℝ) / 21 - 1 / 30) * X ^ ((1 : ℝ) / 30))) := by ring
          _ = ((E'.card : ℝ) * S₀) ^ 2 * Q_max * (F * X ^ ((31 : ℝ) / 21)) := by rw [hpow_split]
      exact lt_trans (lt_of_le_of_lt hstep1 hstep2) hstep3
    have hsplit_sim :
        10 ^ 21 * (k : ℝ) ^ 9 *
          (C_div * Q_max ^ ((457603 : ℝ) / 474320 + 1 / 1000) / F ^ 2 +
            (E'.card : ℝ) * Q_max ^ 3 / (F * X ^ ((31 : ℝ) / 21))) =
        10 ^ 21 * (k : ℝ) ^ 9 * (C_div * Q_max ^ ((457603 : ℝ) / 474320 + 1 / 1000) / F ^ 2) +
        10 ^ 21 * (k : ℝ) ^ 9 * ((E'.card : ℝ) * Q_max ^ 3 / (F * X ^ ((31 : ℝ) / 21))) := by ring
    linarith [hsim, hsplit_sim, hT1, hT2]

end B1Bound

end Maynard2019PrimesMissingDecimalDigit
