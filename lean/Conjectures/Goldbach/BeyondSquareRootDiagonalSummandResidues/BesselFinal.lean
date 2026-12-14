import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselGram
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.WeightedKernel
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselShift

/- The progression discrepancy of V controls every weighted cross term. In the
averaged bound only the scalar part of the kernel requires a short solution. -/
namespace GBDiag.Bessel
open Finset Function
open scoped BigOperators
noncomputable section

theorem rad_kernel {H N : ℕ} {a b : ℤ} {V f g : ℤ → ℝ} {E μ : ℝ}
    (hH : 0 < H) (hN : 0 < N) (hE : 0 ≤ E) (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : ∀ x, x ∉ rad (103 * H) → f x = 0)
    (hg : ∀ x, x ∉ rad (103 * H) → g x = 0)
    (h : ∀ (z : ℤ) (n : ℕ), |∑ j ∈ range n,
      (V (z + (j:ℤ) * ↑(Nat.lcm a.natAbs b.natAbs)) - μ)| ≤ E) :
    weighted V (P N (-a) f) (P N (-b) g) ≤ μ * pair (P N (-a) f) (P N (-b) g) +
      250 * (H : ℝ) * E / (N:ℝ)^2 * ((mass f + mass g) / 2) := by
  rw [add_comm, ← sub_le_iff_le_add]
  have hk := weighted_kernel hN ha hb hE h _ hf hg
  refine (le_abs_self _).trans (hk.trans ?_)
  have hn := add_nonneg (mass_nn f) (mass_nn g)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (rad_size hH) hE) (sq_nonneg _))
    (by positivity)

theorem single (H N : ℕ) (k : ℤ) (V F : ℤ → ℝ) (E μ : ℝ)
    (hH : 0 < H) (hN : 0 < N) (hE : 0 ≤ E) (hμ : 0 ≤ μ)
    (hf : ∀ x, x ∉ seg H → F x = 0) (hV : ∀ x, 0 < V x)
    (hk : k ≠ 0) (hs : k.natAbs * N ≤ 100 * H)
    (hK : ∀ (z : ℤ) (n : ℕ), |∑ r ∈ range n,
      (V (z + (r:ℤ) * ↑k.natAbs) - μ)| ≤ E) :
    row H N k F ≤ (μ + 250 * (H:ℝ) * E / (N:ℝ)^2) *
      (𝔼 x ∈ seg H, F x ^ 2 / V x) := by
  have h1 := finite_of_sub hf
  have h2 := finite_P N k h1
  have h3 := finite_P N (-k) h2
  have hc : ∀ x, x ∉ rad (103 * H) → P N k F x = 0 := by
    rw [show 103 * H = H + 102 * H by omega]
    exact P_sub_rad (seg_to_rad hf) (by omega)
  have ht : ∀ (z : ℤ) (n : ℕ), |∑ j ∈ range n,
      (V (z + (j:ℤ) * ↑(Nat.lcm k.natAbs k.natAbs)) - μ)| ≤ E := by
    simpa using hK
  rw [row_eq_mass H N k hf, expect_eq_sum_div_card, seg_size, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mass, ← pair_adjoint N k h1 h2]
  apply cs_bound _ hf hV h3 (by positivity)
  rw [pair_adjoint N k h1 h2, ← mass, add_mul]
  refine (rad_kernel hH hN hE hk hk hc hc ht).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (mass_P N (-k) h2) hμ
  · exact le_of_eq (by ring)

theorem residual_support {H N M L : ℕ} {a : ℤ} {F : ℤ → ℝ}
    (hf : ∀ x, x ∉ seg H → F x = 0)
    (hs : a.natAbs * N ≤ 100 * H) (hl : L * M ≤ H) :
    ∀ x, x ∉ rad (103 * H) → res M (-(L:ℤ)) (res M L (P N a F)) x = 0 := by
  rw [show 103 * H = H + 100 * H + H + H by omega]
  exact res_sub_rad (res_sub_rad (P_sub_rad (seg_to_rad hf) hs) (by simpa using hl))
    (by simpa using hl)

theorem dual_entry {ι : Type*} [DecidableEq ι] {H N M L : ℕ}
    {V F : ℤ → ℝ} {μ E β : ℝ} (i j : ι) (k : ι → ℤ)
    (hH : 0 < H) (hN : 0 < N) (hM : 0 < M)
    (hE : 0 ≤ E) (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hf : ∀ x, x ∉ seg H → F x = 0)
    (hi : k i ≠ 0) (hj : k j ≠ 0)
    (hsi : (k i).natAbs * N ≤ 100 * H) (hsj : (k j).natAbs * N ≤ 100 * H)
    (hl : L * M ≤ H)
    (hK : ∀ (z : ℤ) (n : ℕ),
      |∑ r ∈ range n, (V (z + (r:ℤ) * ↑(Nat.lcm (k i).natAbs (k j).natAbs)) - μ)| ≤ E)
    (hb : i ≠ j → ∀ m ∈ seg M,
      ∃ x y : ℤ, k i*x - k j*y = ↑L*m ∧ ((|x| + |y| : ℤ) : ℝ) ≤ β*N) :
    let g := fun r => res M L (P N (k r) F)
    weighted V (dual N M (k i) L (g i)) (dual N M (k j) L (g j)) ≤
      (if i = j then 4 * μ * mass (g i) else 0) +
        (4 * μ * β + 500 * (H:ℝ) * E / (N:ℝ)^2) * (mass (g i) + mass (g j)) := by
  intro g
  have hg (r : ι) : HasFiniteSupport (g r) :=
    finite_res _ _ (finite_P _ _ (finite_of_sub hf))
  have ho : pair (dual N M (k i) L (g i)) (dual N M (k j) L (g j)) ≤
      (if i = j then 4 * mass (g i) else 0) + 4 * β * (mass (g i) + mass (g j)) := by
    by_cases he : i = j
    · subst j
      simp only [↓reduceIte]
      rw [← mass]
      have hn := mass_nn (g i)
      exact (mass_dual N M (k i) L (hg i)).trans (le_add_of_nonneg_right (by positivity))
    · simp only [he, ↓reduceIte, zero_add]
      exact pair_offdiag hN hM hβ (hg i) (hg j) (hb he)
  have hr : ((mass (res M (-(L:ℤ)) (g i)) + mass (res M (-(L:ℤ)) (g j))) / 2) ≤
      2 * (mass (g i) + mass (g j)) := by
    linarith [mass_res M (-(L:ℤ)) (hg i), mass_res M (-(L:ℤ)) (hg j)]
  refine (rad_kernel hH hN hE hi hj (residual_support hf hsi hl)
    (residual_support hf hsj hl) hK).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left ho hμ)
    (mul_le_mul_of_nonneg_left hr (by positivity))).trans ?_
  split <;> exact le_of_eq (by ring)

theorem globalize {ι : Type*} (H N M L : ℕ) (I : Finset ι) (k : ι → ℤ)
    (V F : ℤ → ℝ) (E μ β : ℝ)
    (hH : 0 < H) (hN : 0 < N) (hM : 0 < M) (hI : I.Nonempty)
    (hE : 0 ≤ E) (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hf : ∀ x, x ∉ seg H → F x = 0) (hV : ∀ x, 0 < V x)
    (hk : ∀ i ∈ I, k i ≠ 0) (hs : ∀ i ∈ I, (k i).natAbs * N ≤ 100 * H)
    (hl : L * M ≤ H)
    (hK : ∀ i ∈ I, ∀ j ∈ I, ∀ (z : ℤ) (n : ℕ),
      |∑ r ∈ range n, (V (z + (r:ℤ) * ↑(Nat.lcm (k i).natAbs (k j).natAbs)) - μ)| ≤ E)
    (hb : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ m ∈ seg M,
      ∃ x y : ℤ, k i*x - k j*y = ↑L*m ∧ ((|x| + |y| : ℤ) : ℝ) ≤ β*N) :
    (𝔼 i ∈ I, row H N (k i) F) ≤ 2 * row H M L F +
      (μ * (8 / (I.card:ℝ) + 16 * β) + 2000 * (H:ℝ) * E / (N:ℝ)^2) *
       (𝔼 x ∈ seg H, F x ^ 2 / V x) := by
  classical
  let g := fun i => res M L (P N (k i) F)
  let D := fun i => dual N M (k i) L (g i)
  have h0 := finite_of_sub hf
  have hg (i : ι) : HasFiniteSupport (g i) := finite_res _ _ (finite_P _ _ h0)
  have hD (i : ι) : HasFiniteSupport (D i) := finite_dual _ _ _ _ (hg i)
  have hgB := gram_bound (seg H) I D (fun i => mass (g i))
    (4*μ) (4*μ*β + 500*(H:ℝ)*E/(N:ℝ)^2)
    hf hV hD (by positivity) (by positivity)
    (fun i _ => pair_dual N M (k i) L h0 (hg i))
    (fun i hi j hj => dual_entry i j k hH hN hM hE hμ hβ hf
      (hk i hi) (hk j hj) (hs i hi) (hs j hj) hl (hK i hi j hj) (hb i hi j hj))
  have hspl : (∑ i ∈ I, mass (P N (k i) F)) ≤
      (I.card:ℝ) * (2 * mass (P M L F)) + 2 * ∑ i ∈ I, mass (g i) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun i _ => mass_split N M (k i) L h0
  have hmain := hspl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgB
    (by norm_num : (0:ℝ) ≤ 2)))
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  have hI' : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  simp_rw [fun z => row_eq_mass H N z hf]
  rw [expect_eq_sum_div_card, ← sum_div, row_eq_mass H M _ hf,
    expect_eq_sum_div_card, seg_size]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hmain hh.le)
    hI'.le).trans ?_
  exact le_of_eq (by field_simp; ring)

end
end GBDiag.Bessel
