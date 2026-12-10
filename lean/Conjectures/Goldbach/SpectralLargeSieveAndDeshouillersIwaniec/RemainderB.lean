import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.RemainderA

/-!
# The remainder R(s), part 3: Theorem C.1 (bilinear_norms.md)

Dyadic blocks of moduli `[2^k, 2^(k+1))`. With `u = 2^k`, `X = MN`, a block is bounded on
* the line `Re v = -eta` (E = delta + eta) when `u^2 <= X`: then
  `sqrt(4u^2 + M) sqrt(4u^2 + N) <= 5 u sqrt X`, block `<< u^(-2(delta+eta)) X^(1/2+delta+eta)`;
* the line `Re v = -1/2 - eta` (E = 1/2 + delta + eta) when `X < u^2` (so `M, N <= u^2`):
  then the product is `<= 5 u^2`, and the block is again `<< u^(-2(delta+eta)) X^(1/2+delta+eta)`.
The geometric sum over `k` costs `2/eta`, the L1 norm of `Ktilde` costs `C0/eta`.
The split point is `u = sqrt(MN)`, not `sqrt(max(M,N))`; any point in between works.
The L1 bound available has no decay in `t`, so the result has no factor `(1+|t|)^(-1/2)`.
-/

namespace DISoft.SR

open MeasureTheory Complex

/-! ## Elementary inequalities -/

theorem sqrt_prod_le_small {u M N : ℝ} (hu : 1 ≤ u) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (h : u ^ 2 ≤ M * N) :
    Real.sqrt ((2 * u) ^ 2 + M) * Real.sqrt ((2 * u) ^ 2 + N) ≤ 5 * u * Real.sqrt (M * N) := by
  rw [← Real.sqrt_mul (by positivity)]
  have e : 5 * u * Real.sqrt (M * N) = Real.sqrt ((5 * u) ^ 2 * (M * N)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [e]
  refine Real.sqrt_le_sqrt ?_
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have h1 : u ^ 2 * M ≤ u ^ 2 * (M * N) := by
    have : M ≤ M * N := by nlinarith
    nlinarith
  have h2 : u ^ 2 * N ≤ u ^ 2 * (M * N) := by
    have : N ≤ M * N := by nlinarith
    nlinarith
  have h3 : u ^ 2 * u ^ 2 ≤ u ^ 2 * (M * N) := by nlinarith
  have h4 : M * N ≤ u ^ 2 * (M * N) := by nlinarith
  nlinarith

theorem sqrt_prod_le_large {u M N : ℝ} (_hu : 0 ≤ u) (hM0 : 0 ≤ M) (hN0 : 0 ≤ N)
    (hM : M ≤ u ^ 2) (hN : N ≤ u ^ 2) :
    Real.sqrt ((2 * u) ^ 2 + M) * Real.sqrt ((2 * u) ^ 2 + N) ≤ 5 * u ^ 2 := by
  rw [← Real.sqrt_mul (by positivity)]
  have e : 5 * u ^ 2 = Real.sqrt ((5 * u ^ 2) ^ 2) := by
    rw [Real.sqrt_sq (by positivity)]
  rw [e]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (2 * u) ^ 2 + M ≤ 5 * u ^ 2 := by nlinarith
  have h2 : (2 * u) ^ 2 + N ≤ 5 * u ^ 2 := by nlinarith
  have h1' : 0 ≤ (2 * u) ^ 2 + M := by positivity
  have h2' : 0 ≤ (2 * u) ^ 2 + N := by positivity
  calc ((2 * u) ^ 2 + M) * ((2 * u) ^ 2 + N) ≤ (5 * u ^ 2) * (5 * u ^ 2) :=
        mul_le_mul h1 h2 h2' (by positivity)
    _ = (5 * u ^ 2) ^ 2 := by ring

theorem arith_small {u M N δ η A B : ℝ} (hu : 1 ≤ u) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (h : u ^ 2 ≤ M * N) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    u ^ (-1 - 2 * (δ + η)) * Real.sqrt ((2 * u) ^ 2 + M) * Real.sqrt ((2 * u) ^ 2 + N) *
        (M ^ (δ + η) * A) * (N ^ (δ + η) * B) ≤
      5 * u ^ (-(2 * (δ + η))) * (M * N) ^ (1 / 2 + δ + η) * A * B := by
  have hu0 : 0 < u := by linarith
  have hS := sqrt_prod_le_small hu hM hN h
  have e1 : u ^ (-1 - 2 * (δ + η)) * u = u ^ (-(2 * (δ + η))) := by
    rw [← Real.rpow_add_one hu0.ne']
    congr 1
    ring
  have e2 : Real.sqrt (M * N) * (M ^ (δ + η) * N ^ (δ + η)) = (M * N) ^ (1 / 2 + δ + η) := by
    rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (by linarith) (by linarith),
      ← Real.rpow_add (by nlinarith)]
    congr 1
    ring
  have hp : 0 ≤ u ^ (-1 - 2 * (δ + η)) := Real.rpow_nonneg hu0.le _
  have hMN : 0 ≤ M ^ (δ + η) * N ^ (δ + η) := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ M) (δ + η)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (δ + η)
    positivity
  calc u ^ (-1 - 2 * (δ + η)) * Real.sqrt ((2 * u) ^ 2 + M) * Real.sqrt ((2 * u) ^ 2 + N) *
        (M ^ (δ + η) * A) * (N ^ (δ + η) * B)
      = u ^ (-1 - 2 * (δ + η)) * (Real.sqrt ((2 * u) ^ 2 + M) * Real.sqrt ((2 * u) ^ 2 + N)) *
        (M ^ (δ + η) * N ^ (δ + η)) * (A * B) := by ring
    _ ≤ u ^ (-1 - 2 * (δ + η)) * (5 * u * Real.sqrt (M * N)) *
        (M ^ (δ + η) * N ^ (δ + η)) * (A * B) := by gcongr
    _ = 5 * (u ^ (-1 - 2 * (δ + η)) * u) *
        (Real.sqrt (M * N) * (M ^ (δ + η) * N ^ (δ + η))) * A * B := by ring
    _ = _ := by rw [e1, e2]

theorem arith_large {u M N δ η A B : ℝ} (hu : 1 ≤ u) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (h : M * N < u ^ 2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    u ^ (-1 - 2 * (1 / 2 + δ + η)) * Real.sqrt ((2 * u) ^ 2 + M) *
        Real.sqrt ((2 * u) ^ 2 + N) *
        (M ^ (1 / 2 + δ + η) * A) * (N ^ (1 / 2 + δ + η) * B) ≤
      5 * u ^ (-(2 * (δ + η))) * (M * N) ^ (1 / 2 + δ + η) * A * B := by
  have hu0 : 0 < u := by linarith
  have hS := sqrt_prod_le_large hu0.le (by linarith) (by linarith)
    (by nlinarith : M ≤ u ^ 2) (by nlinarith : N ≤ u ^ 2)
  have e1 : u ^ (-1 - 2 * (1 / 2 + δ + η)) * u ^ 2 = u ^ (-(2 * (δ + η))) := by
    rw [← Real.rpow_two, ← Real.rpow_add hu0]
    congr 1
    ring
  have e2 : M ^ (1 / 2 + δ + η) * N ^ (1 / 2 + δ + η) = (M * N) ^ (1 / 2 + δ + η) := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
  have hp : 0 ≤ u ^ (-1 - 2 * (1 / 2 + δ + η)) := Real.rpow_nonneg hu0.le _
  have hMN : 0 ≤ M ^ (1 / 2 + δ + η) * N ^ (1 / 2 + δ + η) := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ M) (1 / 2 + δ + η)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (1 / 2 + δ + η)
    positivity
  calc u ^ (-1 - 2 * (1 / 2 + δ + η)) * Real.sqrt ((2 * u) ^ 2 + M) *
        Real.sqrt ((2 * u) ^ 2 + N) *
        (M ^ (1 / 2 + δ + η) * A) * (N ^ (1 / 2 + δ + η) * B)
      = u ^ (-1 - 2 * (1 / 2 + δ + η)) *
        (Real.sqrt ((2 * u) ^ 2 + M) * Real.sqrt ((2 * u) ^ 2 + N)) *
        (M ^ (1 / 2 + δ + η) * N ^ (1 / 2 + δ + η)) * (A * B) := by ring
    _ ≤ u ^ (-1 - 2 * (1 / 2 + δ + η)) * (5 * u ^ 2) *
        (M ^ (1 / 2 + δ + η) * N ^ (1 / 2 + δ + η)) * (A * B) := by gcongr
    _ = 5 * (u ^ (-1 - 2 * (1 / 2 + δ + η)) * u ^ 2) *
        (M ^ (1 / 2 + δ + η) * N ^ (1 / 2 + δ + η)) * A * B := by ring
    _ = _ := by rw [e1, e2]

/-- The geometric sum over dyadic blocks. -/
theorem geom_bound {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(2 * (δ + η))) ≤ 2 / η := by
  set r : ℝ := (2 : ℝ) ^ (-(2 * (δ + η))) with hr
  have hr0 : 0 ≤ r := by positivity
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ (-(2 * (δ + η))) = r ^ k := by
    intro k
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hlog := Real.log_two_gt_d9
  have hrexp : r ≤ Real.exp (-η) := by
    rw [hr, Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp : Real.exp (-η) ≤ (1 + η)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp η])
  have hinv : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [← one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hr1 : r < 1 := by linarith
  have hgap : η / 2 ≤ 1 - r := by linarith
  simp_rw [hterm]
  calc ∑ k ∈ Finset.range K, r ^ k ≤ ∑' k : ℕ, r ^ k :=
        Summable.sum_le_tsum _ (fun i _ => pow_nonneg hr0 i) (summable_geometric_of_lt_one hr0 hr1)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
    _ ≤ (η / 2)⁻¹ := inv_anti₀ (by positivity) hgap
    _ = 2 / η := by rw [inv_div]

/-! ## One dyadic block on the better line -/

theorem block_dyadic (hLS : DISoft.LargeSieveStmt) (hK3 : DISoft.KernelMellinK3Statement)
    {C0 : ℝ} (hC0pos : 0 < C0)
    (hC0 : ∀ σ t η : ℝ, 1 / 2 < σ → σ ≤ 3 / 2 → 0 < η → η ≤ 1 / 4 → ∀ a : ℝ,
      (a = -η ∨ a = -1 / 2 - η) →
      Integrable (fun τ : ℝ => DISoft.Ktilde ((σ : ℂ) + t * Complex.I) ((a : ℂ) + τ * Complex.I)) ∧
      ∫ τ : ℝ, ‖DISoft.Ktilde ((σ : ℂ) + t * Complex.I) ((a : ℂ) + τ * Complex.I)‖ ≤ C0 / η)
    {δ η t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1 / 4)
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (a b : ℕ → ℂ) (k : ℕ) (J : Finset ℕ)
    (hJ : ∀ c ∈ J, (2 : ℝ) ^ k ≤ ((c + 1 : ℕ) : ℝ) ∧ c + 1 ≤ 2 ^ (k + 1)) :
    ‖∑ c ∈ J, Fc M N a b (((1 / 2 + δ : ℝ) : ℂ) + t * Complex.I) c‖ ≤
      1 / (2 * Real.pi) * (C0 / η) * (5 * ((2 : ℝ) ^ k) ^ (-(2 * (δ + η))) *
        ((M * N : ℕ) : ℝ) ^ (1 / 2 + δ + η) * l2n M a * l2n N b) := by
  set s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + t * Complex.I with hs
  have hsre : s.re = 1 / 2 + δ := by simp [hs]
  have hs1 : 1 / 2 < s.re := by rw [hsre]; linarith
  set u : ℝ := (2 : ℝ) ^ k with hu_def
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hCcast : (((2 ^ (k + 1) : ℕ) : ℝ)) = 2 * u := by
    rw [hu_def]
    push_cast
    ring
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hXcast : ((M * N : ℕ) : ℝ) = (M : ℝ) * N := by push_cast; ring
  have hla : 0 ≤ l2n M a := Real.sqrt_nonneg _
  have hlb : 0 ≤ l2n N b := Real.sqrt_nonneg _
  have hpre : 0 ≤ 1 / (2 * Real.pi) * (C0 / η) := by positivity
  by_cases hsmall : u ^ 2 ≤ (M : ℝ) * N
  · obtain ⟨_, hL⟩ := hC0 (1 / 2 + δ) t η (by linarith) (by linarith) hη hη1 (-η) (Or.inl rfl)
    have hB := block_bound hLS hK3 hs1 (α := -η) (by linarith) (by linarith) (E := δ + η)
      (by rw [hsre]; ring) (by linarith) hL hM hN a b J hu (C := 2 ^ (k + 1)) hJ
    refine hB.trans ?_
    rw [hCcast, hXcast]
    refine mul_le_mul_of_nonneg_left ?_ hpre
    have := arith_small (δ := δ) (η := η) hu hMr hNr hsmall hla hlb
    linarith
  · rw [not_le] at hsmall
    obtain ⟨_, hL⟩ := hC0 (1 / 2 + δ) t η (by linarith) (by linarith) hη hη1 (-1 / 2 - η)
      (Or.inr rfl)
    have hB := block_bound hLS hK3 hs1 (α := -1 / 2 - η) (by linarith) (by linarith)
      (E := 1 / 2 + δ + η) (by rw [hsre]; ring) (by linarith) hL hM hN a b J hu
      (C := 2 ^ (k + 1)) hJ
    refine hB.trans ?_
    rw [hCcast, hXcast]
    refine mul_le_mul_of_nonneg_left ?_ hpre
    have := arith_large (δ := δ) (η := η) hu hMr hNr hsmall hla hlb
    linarith

/-! ## Theorem C.1 -/

/-- Theorem C.1 (bilinear_norms.md), with the exponent of `(1+|t|)` equal to 0. -/
theorem norm_Rem_le (hLS : DISoft.LargeSieveStmt) (hK3 : DISoft.KernelMellinK3Statement) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ η t : ℝ) (M N : ℕ) (a b : ℕ → ℂ),
      0 < δ → δ ≤ 1 → 0 < η → η ≤ 1/4 → 1 ≤ M → 1 ≤ N →
      ‖Rem M N a b (1/2 + δ + t * Complex.I)‖ ≤
        C * η ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + δ + η) * l2n M a * l2n N b := by
  obtain ⟨C0, hC0pos, hC0⟩ := DISoft.Ktilde_L1_bound
  refine ⟨5 * C0 / Real.pi, by positivity, ?_⟩
  intro δ η t M N a b hδ hδ1 hη hη1 hM hN
  have hs : (1/2 + δ + t * Complex.I : ℂ) = ((1 / 2 + δ : ℝ) : ℂ) + t * Complex.I := by
    push_cast
    ring
  rw [hs]
  set s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + t * Complex.I with hs_def
  have hsre : s.re = 1 / 2 + δ := by simp [hs_def]
  have hs1 : 1 / 2 < s.re := by rw [hsre]; linarith
  rw [Rem_eq_tsum M N a b hs1]
  set Q : ℝ := ((M * N : ℕ) : ℝ) ^ (1 / 2 + δ + η) * l2n M a * l2n N b with hQ
  have hla : 0 ≤ l2n M a := Real.sqrt_nonneg _
  have hlb : 0 ≤ l2n N b := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := by positivity
  have hfinal : 5 * C0 / Real.pi * η ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + δ + η) *
      l2n M a * l2n N b = 1 / (2 * Real.pi) * (C0 / η) * 5 * Q * (2 / η) := by
    rw [hQ, Real.rpow_neg hη.le, Real.rpow_two]
    field_simp
  rw [hfinal]
  have hpartial : ∀ n : ℕ, ‖∑ c ∈ Finset.range n, Fc M N a b s c‖ ≤
      1 / (2 * Real.pi) * (C0 / η) * 5 * Q * (2 / η) := by
    intro n
    have hmaps : ∀ c ∈ Finset.range n, Nat.log 2 (c + 1) ∈ Finset.range (Nat.log 2 n + 1) := by
      intro c hc
      rw [Finset.mem_range] at hc ⊢
      have := Nat.log_mono_right (b := 2) (show c + 1 ≤ n by omega)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans ?_
    have hblock : ∀ k ∈ Finset.range (Nat.log 2 n + 1),
        ‖∑ c ∈ Finset.range n with Nat.log 2 (c + 1) = k, Fc M N a b s c‖ ≤
          1 / (2 * Real.pi) * (C0 / η) * 5 * Q * ((2 : ℝ) ^ k) ^ (-(2 * (δ + η))) := by
      intro k _
      have h := block_dyadic hLS hK3 hC0pos hC0 (t := t) hδ hδ1 hη hη1 hM hN a b k
        ((Finset.range n).filter (fun c => Nat.log 2 (c + 1) = k)) (by
          intro c hc
          rw [Finset.mem_filter] at hc
          have h1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero c)
          have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (c + 1)
          rw [hc.2] at h1 h2
          refine ⟨by exact_mod_cast h1, by omega⟩)
      refine h.trans (le_of_eq ?_)
      rw [hQ]
      ring
    refine (Finset.sum_le_sum hblock).trans ?_
    rw [← Finset.mul_sum]
    have hpre : 0 ≤ 1 / (2 * Real.pi) * (C0 / η) * 5 * Q := by positivity
    exact mul_le_mul_of_nonneg_left (geom_bound hδ hη (by linarith) _) hpre
  exact le_of_tendsto' ((summable_Fc M N a b hs1).hasSum.tendsto_sum_nat.norm) hpartial

/-- The same with the large sieve in the form of target conjunct 1 (`LS1` of SoftDefs). -/
theorem norm_Rem_le_LS1 (hLS : LS1) (hK3 : DISoft.KernelMellinK3Statement) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ η t : ℝ) (M N : ℕ) (a b : ℕ → ℂ),
      0 < δ → δ ≤ 1 → 0 < η → η ≤ 1/4 → 1 ≤ M → 1 ≤ N →
      ‖Rem M N a b (1/2 + δ + t * Complex.I)‖ ≤
        C * η ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + δ + η) * l2n M a * l2n N b :=
  norm_Rem_le hLS hK3

end DISoft.SR
