import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeHarmonicBlock
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenSemiprimeMass

open Filter Finset Topology ChenP3

namespace ChenP3Mass

private theorem block_diff {X a b : ℝ} (hX : 1 ≤ X) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ q ∈ primeBlock X a b, f q =
      (∑ q ∈ strictPrimes (X^b),f q) - ∑ q ∈ strictPrimes (X^a),f q := by
  apply sum_sdiff_eq_sub
  intro p hp
  obtain ⟨pr,hp'⟩ := mem_strictPrimes.mp hp
  exact mem_strictPrimes.mpr ⟨pr,hp'.trans_le (Real.rpow_le_rpow_of_exponent_le hX hab)⟩

theorem partition_mass (M : ℕ) (t : ℕ → ℝ) (ht : Monotone t)
    {X : ℝ} (hX : 1 ≤ X) (f : ℕ → ℝ) :
    ∑ q ∈ primeBlock X (t 0) (t M), f q =
      ∑ j ∈ range M, ∑ q ∈ primeBlock X (t j) (t (j+1)), f q := by
  rw [block_diff hX (ht (Nat.zero_le M))]
  symm
  calc
    _ = ∑ j ∈ range M, ((∑ q ∈ strictPrimes (X^(t (j+1))),f q) -
          ∑ q ∈ strictPrimes (X^(t j)),f q) :=
      sum_congr rfl (fun j _ => block_diff hX (ht (Nat.le_succ j)) f)
    _ = _ := sum_range_sub (fun j => ∑ q ∈ strictPrimes (X^(t j)),f q) M

noncomputable def rawOuter (X : ℕ) (a b : ℝ) : ℝ :=
  ∑ q ∈ primeBlock X a b, ((strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))).card:ℝ)

theorem strict_mesh_eventually (M : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (h₀ : 0 < t 0)
    (h₁ : ∀ j < M, t j < 1/3) (h₂ : t M < 1)
    {ρ δ ε : ℝ} (hρ : 1<ρ) (hρ' : ρ≤2) (hδ : 0<δ) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, (Real.log X/X) * rawOuter X (t 0) (t M) ≤
      ((1+δ)^3 * ρ) * (∑ j ∈ range M,
        Real.log (2-3*t j)/(1-t (j+1))*Real.log (t (j+1)/t j)) + ε := by
  let K := (1+δ)^3 * ρ
  let c (j:ℕ) := K * (Real.log (2-3*t j)/(1-t (j+1)))
  let H (X j : ℕ) := ∑ q ∈ primeBlock X (t j) (t (j+1)), 1/(q:ℝ)
  have pos (j : ℕ) := h₀.trans_le (ht (Nat.zero_le j))
  have hlim (j : ℕ) : Tendsto (fun X => c j * H X j) atTop
      (𝓝 (c j * Real.log (t (j+1)/t j))) := by
    exact ((primeBlock_tendsto (pos j) (ht (Nat.le_succ j))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (c j)
  have hsum : Tendsto (fun X => ∑ j ∈ range M,c j * H X j) atTop
      (𝓝 (∑ j ∈ range M,c j * Real.log (t (j+1)/t j))) := by
    exact tendsto_finsetSum _ (fun j _ => hlim j)
  have hpt : ∀ᶠ X:ℕ in atTop, ∀ j ∈ range M, ∀ q ∈ primeBlock X (t j) (t (j+1)),
      (Real.log X/X) * ((strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))).card : ℝ) ≤ c j * (1/q) := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hj' := mem_range.mp hj
    have hb := (ht (Nat.succ_le_of_lt hj')).trans_lt h₂
    filter_upwards [strict_bin_eventually (pos j) (h₁ j hj') hb hρ hρ' hδ] with X hh q hq
    obtain ⟨pr,lo,hi⟩ := mem_primeBlock.mp hq
    refine (hh q pr.pos lo hi.le).trans_eq ?_
    dsimp only [c,K]; ring
  filter_upwards [hpt,eventually_ge_atTop 1,hsum.eventually_lt_const
    (lt_add_of_pos_right _ hε)] with X hp hX hs
  calc (Real.log X/X) * rawOuter X (t 0) (t M) =
      ∑ j ∈ range M, ∑ q ∈ primeBlock X (t j) (t (j+1)),
        (Real.log X/X)*((strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))).card : ℝ) := by
          rw [rawOuter,partition_mass M t ht (by exact_mod_cast hX),mul_sum]
          simp_rw [mul_sum]
    _ ≤ ∑ j ∈ range M,c j * H X j := by
      apply sum_le_sum
      intro j hj
      unfold H
      rw [mul_sum]
      exact sum_le_sum (hp j hj)
    _ ≤ (∑ j ∈ range M,c j*Real.log (t (j+1)/t j))+ε := hs.le
    _ = _ := by
      rw [mul_sum]; congr 1
      apply sum_congr rfl
      intro j _
      dsimp only [c,K];ring

end ChenP3Mass
