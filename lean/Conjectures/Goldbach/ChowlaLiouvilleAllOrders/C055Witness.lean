import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C054Extract

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Witness.Lift
/-! # Centered lifts of zero-extended words and their residue classes -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.LinearForms

namespace Chowla.Witness

variable {N L p a M : ℕ} {f : ℤ → ℂ}

/-- The sequence along one residue class, on all integers. -/
def strand (p a : ℕ) (f : ℤ → ℂ) (i : ℤ) : ℂ := f (a + p * i)

/-- Use the centered representative also at negative shifts. -/
def placed (L : ℕ) (f : ℤ → ℂ) (x : ZMod L) : ℂ := f x.valMinAbs

theorem support_derivative (hf : Supported N f) (h : ℤ) :
    Supported N (multiplicativeDerivative f h) := by
  intro x hx
  simp [multiplicativeDerivative, hf x hx]

theorem strand_lower (ha : a < p) {i : ℤ} (hi : 0 ≤ (a : ℤ) + p * i) : 0 ≤ i := by
  by_contra hn
  have h := mul_le_mul_of_nonneg_left (show i ≤ -1 by omega) (Int.natCast_nonneg p)
  rw [mul_neg_one] at h
  omega

theorem support_strand (hf : Supported N f) (ha : a < p) (hm : N ≤ a + p * M) :
    Supported M (strand p a f) := by
  intro i hi
  apply hf
  intro he
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp he
  apply hi
  apply Finset.mem_Ico.mpr
  refine ⟨strand_lower ha h₁, ?_⟩
  by_contra! hle
  have h := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg p)
  have he' : (N : ℤ) ≤ (a : ℤ) + p * (M : ℤ) := by exact_mod_cast hm
  exact not_le_of_gt h₂ (he'.trans (add_le_add le_rfl h))

theorem strand_supported (hf : Supported N f) (ha : a < p) :
    Supported N (strand p a f) :=
  support_strand hf ha ((Nat.le_mul_of_pos_left N (by omega : 0 < p)).trans (Nat.le_add_left _ _))

theorem strand_derivative (f : ℤ → ℂ) (p a : ℕ) (t : ℤ) :
    strand p a (multiplicativeDerivative f (p * t)) =
      multiplicativeDerivative (strand p a f) t := by
  funext x
  simp only [strand, multiplicativeDerivative, mul_add, add_assoc]

theorem window_fits (hL : 10 * N ≤ L) : Fits L (window N) := by
  refine fits_of_small ?_
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
  rw [abs_of_nonneg hx₁]
  omega

variable [NeZero L]

theorem placed_eq (hf : Supported N f) (hL : 10 * N ≤ L) :
    placed L f = imageExtension (Int.castAddHom (ZMod L)) (window N) f := by
  rw [← (window_fits hL).restrict_lift]
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have he : x ∈ (window N).image (Int.castAddHom (ZMod L)) :=
      Finset.mem_image.mpr ⟨x.valMinAbs, hx, x.coe_valMinAbs⟩
    rw [restrictTo, ite_eq_left he]
    rfl
  · simp [placed, restrictTo, hf _ hx]

theorem centered_gap {x y : ZMod L} (hL : 10 * N ≤ L)
    (hx : x.valMinAbs ∈ window N) (hy : y.valMinAbs ∈ window N) :
    (y - x).valMinAbs = y.valMinAbs - x.valMinAbs := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
  exact ⟨by omega, by omega⟩

theorem placed_derivative (hf : Supported N f) (hL : 10 * N ≤ L)
    {t : ZMod L} (ht : |t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L f) t =
      placed L (multiplicativeDerivative f t.valMinAbs) := by
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have he : (x + t).valMinAbs = x.valMinAbs + t.valMinAbs := by
      apply (ZMod.valMinAbs_spec _ _).mpr
      refine ⟨by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨ht₁, ht₂⟩ := abs_lt.mp ht
      exact ⟨by omega, by omega⟩
    simp only [multiplicativeDerivative, placed, he]
  · simp [multiplicativeDerivative, placed, hf _ hx]

theorem placed_diff_zero (hf : Supported N f) (hL : 10 * N ≤ L)
    {t : ZMod L} (ht : ¬ |t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L f) t = fun _ => 0 := by
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have ht' : (x + t).valMinAbs ∉ window N := by
      intro hy
      have he := centered_gap hL hx hy
      rw [add_sub_cancel_left] at he
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
      exact ht (abs_lt.mpr ⟨by omega, by omega⟩)
    simp [multiplicativeDerivative, placed, hf _ ht']
  · simp [multiplicativeDerivative, placed, hf _ hx]

theorem strand_diff_zero (hf : Supported N f) (hL : 10 * N ≤ L) (ha : a < p)
    {t : ZMod L} (ht : ¬ |(p : ℤ) * t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L (strand p a f)) t = fun _ => 0 := by
  funext x
  by_cases hx : (a : ℤ) + p * x.valMinAbs ∈ window N
  · have hy : (a : ℤ) + p * (x + t).valMinAbs ∉ window N := by
      intro hy
      have hm (u : ℤ) (hu : (a : ℤ) + p * u ∈ window N) : u ∈ window N := by
        obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hu
        have h := strand_lower ha h₀
        have hp := le_mul_of_one_le_left h (by omega : 1 ≤ (p : ℤ))
        exact Finset.mem_Ico.mpr ⟨h, by omega⟩
      have he := centered_gap hL (hm _ hx) (hm _ hy)
      rw [add_sub_cancel_left] at he
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
      apply ht
      rw [he, mul_sub]
      exact abs_lt.mpr ⟨by omega, by omega⟩
    simp [multiplicativeDerivative, placed, strand, hf _ hy]
  · simp [multiplicativeDerivative, placed, strand, hf _ hx]

end Chowla.Witness
end
end

-- Chowla.Witness.Split
/-! # Splitting a centered mean into residue classes -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

open Chowla.Extract Chowla.Reverse Chowla.LinearForms

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

/-- Sum the centered lift over the complete cyclic group. -/
theorem placed_sum (hf : Supported N f) (hL : 10 * N ≤ L) :
    (∑ x, (placed L f x).re) = ∑ i ∈ Finset.range N, (f i).re := by
  have hval (i : ℕ) (hi : i ∈ Finset.range N) : (i : ZMod L).valMinAbs = (i : ℤ) := by
    have hlt := Finset.mem_range.mp hi
    have hc : Centered L i := ⟨by omega, by omega⟩
    simpa only [Int.cast_natCast] using hc.val
  symm
  refine Finset.sum_of_injOn (fun i : ℕ => (i : ZMod L)) ?_
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro i hi j hj he
    have h := congrArg ZMod.valMinAbs he
    change (i : ZMod L).valMinAbs = (j : ZMod L).valMinAbs at h
    rw [hval i hi, hval j hj] at h
    exact Int.ofNat_inj.mp h
  · intro x _ hx
    have hnx : x.valMinAbs ∉ window N := by
      intro hm
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hm
      apply hx
      refine ⟨x.valMinAbs.toNat, Finset.mem_range.mpr (by omega), ?_⟩
      change (↑x.valMinAbs.toNat : ZMod L) = x
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h₀, ZMod.coe_valMinAbs]
    simp [placed, hf _ hnx]
  · intro i hi
    rw [placed, hval i hi]

omit [NeZero L] in
theorem sum_strands (hf : Supported N f) (hp : 0 < p) :
    (∑ i ∈ Finset.range N, (f i).re) =
      ∑ a ∈ Finset.range p, ∑ j ∈ Finset.range N, (strand p a f j).re := by
  rw [← Finset.sum_product' (Finset.range p) (Finset.range N)
    (fun a j => (strand p a f j).re)]
  let e : ℕ → ℕ × ℕ := fun i => (i % p, i / p)
  refine Finset.sum_of_injOn e ?_ ?_ ?_ ?_
  · intro x _ y _ he
    have h := congrArg (fun r => r.1 + p * r.2) he
    simpa only [e, Nat.mod_add_div] using h
  · intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),
      Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) (Finset.mem_range.mp hi))⟩
  · rintro ⟨a, j⟩ haj hne
    have ha := Finset.mem_range.mp (Finset.mem_product.mp haj).1
    change a < p at ha
    have hnj : a + p * j ∉ Finset.range N := by
      intro hlt
      apply hne
      refine ⟨a + p * j, hlt, ?_⟩
      simp only [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
        Nat.add_mul_div_left a j hp, Nat.div_eq_of_lt ha, zero_add]
    have hn : ((a : ℤ) + p * (j : ℤ)) ∉ window N := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      simp only [Finset.mem_range] at hnj
      simp only [window, Finset.mem_Ico]
      omega
    simp only [strand, hf _ hn, Complex.zero_re]
  · intro i _
    simp only [e, strand, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

/-- The zeroth Gowers moment of the lift is the sum of the moments
    of the lifted rows, with all means taken in the same ambient group. -/
theorem placed_zero_moment (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) :
    (gowersMoment 0 (placed L f)).re =
      ∑ a ∈ Finset.range p, (gowersMoment 0 (placed L (strand p a f))).re := by
  simp only [gowersMoment, expect_re]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [placed_sum hf hL, sum_strands hf hp, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  exact (placed_sum (strand_supported hf (Finset.mem_range.mp ha)) hL).symm

variable {a : ℕ}

/-- The steps capable of joining two points in a length-N window. -/
def short (L : ℕ) [NeZero L] (N : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun h => |h.valMinAbs| < (N : ℤ)

/-- The corresponding set of row increments. -/
def scaled (L : ℕ) [NeZero L] (N p : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun k => |(p : ℤ) * k.valMinAbs| < (N : ℤ)

omit [NeZero L] in
theorem short_of_scaled (hp : 0 < p) (k : ℤ) (hk : |(p : ℤ) * k| < (N : ℤ)) :
    |k| < (N : ℤ) := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)] at hk
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by omega : 1 ≤ (p : ℤ))) hk

theorem short_cast (hL : 10 * N ≤ L) (k : ℤ) (hk : |k| < (N : ℤ)) :
    (k : ZMod L).valMinAbs = k := by
  obtain ⟨h₀, h₁⟩ := abs_lt.mp hk
  exact Centered.val ⟨by omega, by omega⟩

theorem sum_short_multiples (hL : 10 * N ≤ L) (hp : 0 < p) (F : ℤ → ℝ) :
    (∑ h ∈ short L N with (p : ℤ) ∣ h.valMinAbs, F h.valMinAbs) =
      ∑ k ∈ scaled L N p, F ((p : ℤ) * k.valMinAbs) := by
  have hv (k : ZMod L) (hk : k ∈ scaled L N p) :
      (↑((p : ℤ) * k.valMinAbs) : ZMod L).valMinAbs = (p : ℤ) * k.valMinAbs :=
    short_cast hL _ (Finset.mem_filter.mp hk).2
  symm
  refine Finset.sum_bij (fun k _ => (↑((p : ℤ) * k.valMinAbs) : ZMod L)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [short, Finset.mem_filter, Finset.mem_univ, true_and, hv k hk]
    exact ⟨(Finset.mem_filter.mp hk).2, dvd_mul_right _ _⟩
  · intro k hk k' hk' he
    have hh := congrArg ZMod.valMinAbs he
    rw [hv k hk, hv k' hk'] at hh
    exact ZMod.injective_valMinAbs (mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) hh)
  · intro h hh
    obtain ⟨hh', k, hk⟩ := Finset.mem_filter.mp hh
    have hs : |h.valMinAbs| < (N : ℤ) := (Finset.mem_filter.mp hh').2
    rw [hk] at hs
    have hk' := short_cast hL k (short_of_scaled hp k hs)
    refine ⟨(k : ZMod L), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk']; exact hs⟩
    · rw [hk', ← hk, ZMod.coe_valMinAbs]
  · intro k hk
    rw [hv k hk]

omit [NeZero L] in
theorem derivative_zero {G : Type*} [AddCommGroup G] (h : G) :
    multiplicativeDerivative (fun _ : G => 0) h = fun _ => 0 := by
  funext x
  simp [multiplicativeDerivative]

omit [NeZero L] in
theorem gowersMoment_zero {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) :
    gowersMoment s (fun _ : G => 0) = 0 := by
  induction s with
  | zero => simp [gowersMoment]
  | succ s ih => simp [gowersMoment, derivative_zero, ih]

theorem strand_moment_succ (hf : Supported N f) (hL : 10 * N ≤ L) (ha : a < p) (s : ℕ) :
    (gowersMoment (s + 1) (placed L (strand p a f))).re =
      (∑ k ∈ scaled L N p, (gowersMoment s (placed L (strand p a
        (multiplicativeDerivative f (p * k.valMinAbs))))).re) / L := by
  rw [gowersMoment, expect_re, Fintype.expect_eq_sum_div_card, ZMod.card]
  congr 1
  have hzero (k : ZMod L) (_ : k ∈ Finset.univ) (hk : k ∉ scaled L N p) :
      (gowersMoment s (multiplicativeDerivative (placed L (strand p a f)) k)).re = 0 := by
    have hn : ¬ |(p : ℤ) * k.valMinAbs| < (N : ℤ) := by simpa [scaled] using hk
    rw [strand_diff_zero hf hL ha hn, gowersMoment_zero, Complex.zero_re]
  rw [← Finset.sum_subset (Finset.subset_univ (scaled L N p)) hzero]
  apply Finset.sum_congr rfl
  intro k hk
  have hks := short_of_scaled (N := N) (by omega : 0 < p) k.valMinAbs (Finset.mem_filter.mp hk).2
  rw [placed_derivative (strand_supported hf ha) hL hks, strand_derivative]

end Chowla.Witness
end
end

-- Chowla.Witness.Recursion
/-! # Two recursions for the local powers

The exact row expression and the box with sampled steps agree at order
zero. At higher orders their recursions differ only by the step weights
on the central window.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Join

namespace Chowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

def rowPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  (p : ℝ) ^ s * ∑ a ∈ Finset.range p, (gowersMoment s (placed L (strand p a f))).re

def gridPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  box (List.replicate s (grid L p)) (placed L f)

theorem power_zero (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) :
    gridPower 0 L p f = rowPower 0 L p f := by
  rw [gridPower, rowPower, List.replicate_zero, box_nil, pow_zero, one_mul,
    ← placed_zero_moment hf hL hp, gowersMoment, expect_re]

theorem rowPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) (s : ℕ) :
    rowPower (s + 1) L p f = ∑ h ∈ short L N, ideal L p h *
      rowPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  simp only [ideal, ite_mul, zero_mul]
  rw [← Finset.sum_filter, sum_short_multiples hL hp (fun t =>
    (p : ℝ) / L * rowPower s L p (multiplicativeDerivative f t))]
  unfold rowPower
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := scaled L N p)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [strand_moment_succ hf hL (Finset.mem_range.mp ha), ← Finset.mul_sum, ← Finset.mul_sum, pow_succ]
  ring

theorem box_zero {G : Type*} [AddCommGroup G] [Fintype G] (A : List (Dir G)) :
    box A (fun _ => 0) = 0 := by
  induction A with
  | nil => simp
  | cons Q A ih =>
    rw [box_cons]
    simp [derivative_zero, ih]

theorem gridPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (p s : ℕ) :
    gridPower (s + 1) L p f = ∑ h ∈ short L N, mu L p h *
      gridPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  let A := List.replicate s (grid L p)
  let F := fun h => box A (multiplicativeDerivative (placed L f) h)
  unfold gridPower
  rw [List.replicate_succ, box_cons, pairs, Finset.expect_product]
  change (𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, F (b - a)) = _
  rw [mu_expect]
  have hzero (h : ZMod L) (_ : h ∈ Finset.univ) (hh : h ∉ short L N) :
      mu L p h * F h = 0 := by
    have hn : ¬ |h.valMinAbs| < (N : ℤ) := by simpa [short] using hh
    unfold F
    rw [placed_diff_zero hf hL hn, box_zero, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (short L N)) hzero]
  apply Finset.sum_congr rfl
  intro h hh
  unfold F
  rw [placed_derivative hf hL (Finset.mem_filter.mp hh).2]

end Chowla.Witness
end
end

-- Chowla.Witness.Error
/-! # Boundary error when transferring row powers

The distribution of differences of two multiples differs from the
constant density on centered multiples by O((N/L)^2) in total variation
on the short window. Keeping the support factor at each step supplies
an extra N/L in the final estimate.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Join

namespace Chowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

theorem ideal_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |ideal L p h|) ≤ 3 * ((N : ℝ) / L) := by
  refine le_trans (le_of_eq ?_) (ideal_mass hp hpn hl)
  apply Finset.sum_congr rfl
  intro h _
  exact abs_of_nonneg (by unfold ideal; split <;> positivity)

theorem mu_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |mu L p h|) ≤ 103 * ((N : ℝ) / L) := by
  have hu : (N : ℝ) / L ≤ 1 := by
    rw [div_le_one (by exact_mod_cast NeZero.pos L)]
    exact_mod_cast (by omega : N ≤ L)
  calc
    _ ≤ ∑ h ∈ short L N, (|mu L p h - ideal L p h| + |ideal L p h|) := by
      apply Finset.sum_le_sum
      intro h _
      exact le_trans (le_of_eq (by rw [sub_add_cancel])) (abs_add_le _ _)
    _ ≤ 100 * ((N : ℝ) / L)^2 + 3 * ((N : ℝ) / L) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (mu_distance hp hpn hl) (ideal_abs_mass hp hpn hl)
    _ ≤ _ := by nlinarith [show 0 ≤ (N : ℝ) / L by positivity]

omit [NeZero L] in
theorem abs_sum_weights {X : Type*} (A : Finset X) (w v : X → ℝ) {a b : ℝ}
    (ha : (∑ i ∈ A, |w i|) ≤ a) (hb : 0 ≤ b) (hv : ∀ i ∈ A, |v i| ≤ b) :
    |∑ i ∈ A, w i * v i| ≤ a * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)

theorem grid_bound (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f| ≤ 103^s * ((N : ℝ) / L)^(s+1) := by
  induction s generalizing f with
  | zero =>
    rw [gridPower, List.replicate_zero, box_nil, Fintype.expect_eq_sum_div_card, ZMod.card,
      placed_sum hf hl, abs_div, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L), pow_zero, one_mul, pow_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm _).trans (hu i)
      _ = N := by simp
  | succ s ih =>
    rw [gridPower_succ hf hl]
    refine le_trans (abs_sum_weights _ _ _ (mu_abs_mass hp hpn hl)
      (b := 103^s * ((N : ℝ) / L)^(s+1)) (by positivity) (fun h _ =>
        ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))) ?_
    rw [pow_succ 103, pow_succ _ (s+1)]
    exact le_of_eq (by ring)

def leakage : ℕ → ℝ
  | 0 => 0
  | s + 1 => 100 * 103^s + 3 * leakage s

omit [NeZero L] in
theorem leakage_nonneg (s : ℕ) : 0 ≤ leakage s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => rw [leakage]; positivity

/-- Compare local row moments and the cyclic box at the same order. -/
theorem power_error (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f - rowPower s L p f| ≤ leakage s * ((N : ℝ) / L)^(s+2) := by
  induction s generalizing f with
  | zero => simp only [power_zero hf hl hp, sub_self, abs_zero, leakage, zero_mul, le_refl]
  | succ s ih =>
    let g : ZMod L → ℝ := fun h => gridPower s L p (multiplicativeDerivative f h.valMinAbs)
    let r : ZMod L → ℝ := fun h => rowPower s L p (multiplicativeDerivative f h.valMinAbs)
    have he : gridPower (s + 1) L p f - rowPower (s + 1) L p f =
        (∑ h ∈ short L N, (mu L p h - ideal L p h) * g h) +
        ∑ h ∈ short L N, ideal L p h * (g h - r h) := by
      rw [gridPower_succ hf hl, rowPower_succ hf hl hp, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      unfold g r
      ring
    rw [he]
    have hn := leakage_nonneg s
    have h₁ := abs_sum_weights (short L N) (fun h => mu L p h - ideal L p h) g
      (mu_distance hp hpn hl) (b := 103^s * ((N : ℝ) / L)^(s+1)) (by positivity)
      (fun h _ => grid_bound hp hpn hl (support_derivative hf _)
        (multiplicativeDerivative_norm_le_one f hu _) s)
    have h₂ := abs_sum_weights (short L N) (ideal L p) (fun h => g h - r h)
      (ideal_abs_mass hp hpn hl) (b := leakage s * ((N : ℝ) / L)^(s+2)) (by positivity)
      (fun h _ => ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [leakage]
    exact le_of_eq (by ring)

end Chowla.Witness
end
end

-- Chowla.Witness.Lower
/-! # Lower bounds from normalized row Gowers norms

The rows may have their exact lengths or any larger padding up to the
ambient word length. The cube-count bound is uniform in the choice of
padding.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {L N p a M s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Average of normalized row energies with possibly varying lengths. -/
def rowEnergy (s : ℕ) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) : ℝ :=
  𝔼 p ∈ S, 𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2^s)

theorem window_gowers_nonneg (hs : 0 < s) (M : ℕ) (f : ℤ → ℂ) :
    0 ≤ finiteSupportGowersNorm s (window M) f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * M ≤ 10 * M + 1 by omega)
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  exact restrictedGowersNorm_nonneg _ _ _

theorem rowEnergy_nonneg (hs : 0 < s) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) :
    0 ≤ rowEnergy s m S f :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    pow_nonneg (window_gowers_nonneg hs _ _) _

theorem rowEnergy_le_one (hs : 0 < s) (m : ℕ → ℕ → ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p) (hu : ∀ x, ‖f x‖ ≤ 1) :
    rowEnergy s m S f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply Finset.expect_le hS
  intro p hp'
  apply Finset.expect_le ⟨0, Finset.mem_range.mpr (hp p hp')⟩
  intro a _
  have h := window_fits (show 10 * m p a ≤ 10 * m p a + 1 by omega)
  exact Direct.finiteSupportGowersNorm_pow_le_one_of_embedding h.reflects j
    (strand p a f) (fun _ _ => hu _)

/-- The cost of normalizing a single progression by the number of its cubes. -/
def cubeLoss (s : ℕ) : ℝ := (2 * ((s : ℝ) + 1)) ^ (s + 1)

theorem cubeLoss_pos (s : ℕ) : 0 < cubeLoss s := by
  unfold cubeLoss
  positivity

theorem cover_count (s : ℕ) (ha : a < p) (hM : 0 < M) (hm : N ≤ a + p * M) :
    (N : ℝ) ^ (s + 1) ≤ cubeLoss s * (p : ℝ) ^ (s + 1) * Nat.card (Cube s M) := by
  have hpm : p ≤ p * M := Nat.le_mul_of_pos_right p hM
  have h : N ≤ 2 * p * M := by rw [mul_assoc]; omega
  have hu : N ^ (s + 1) ≤ (2 * (s + 1)) ^ (s + 1) * p ^ (s + 1) * Nat.card (Cube s M) := by
    calc
      _ ≤ (2 * p * M) ^ (s + 1) := Nat.pow_le_pow_left h _
      _ = (2 * p) ^ (s + 1) * M ^ (s + 1) := mul_pow _ _ _
      _ ≤ (2 * p) ^ (s + 1) * ((s + 1) ^ (s + 1) * Nat.card (Cube s M)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hM)
      _ = _ := by rw [mul_pow, mul_pow]; ring
  unfold cubeLoss
  exact_mod_cast hu

variable [NeZero L]

theorem strand_moment (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    (gowersMoment s (placed L (strand p a f))).re =
      (Nat.card (Cube s M) : ℝ) * rowNorm s M f p a ^ (2^s) / (L : ℝ) ^ (s + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hl' : 10 * M ≤ L := by omega
  have he : (window M).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have h := (window_fits hl').reflects
  rw [placed_eq (support_strand hf ha hm) hl', gowersMoment_imageExtension_re h, ZMod.card,
      ← finiteSupportGowersNorm_pow_mul_count h he]
  rfl

theorem individual_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    ((N : ℝ) / L) ^ (s + 1) * rowNorm s M f p a ^ (2^s) ≤
      cubeLoss s * (p : ℝ) ^ (s + 1) * (gowersMoment s (placed L (strand p a f))).re := by
  have hrow : 0 ≤ rowNorm s M f p a := window_gowers_nonneg hs _ (strand p a f)
  rw [strand_moment hs hl hf ha hM hMN hm, div_pow, div_mul_eq_mul_div, ← mul_div_assoc,
    ← mul_assoc _ (Nat.card (Cube s M) : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (cover_count s ha hM hm)
    (pow_nonneg hrow _)) (by positivity)

theorem row_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (hp : 0 < p) (hm : ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) *
      (𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2^s)) ≤ cubeLoss s * rowPower s L p f := by
  rw [Finset.mul_expect]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ 𝔼 a ∈ Finset.range p, cubeLoss s * (p : ℝ) ^ (s + 1) *
          (gowersMoment s (placed L (strand p a f))).re := by
      apply Finset.expect_le_expect
      intro a ha
      obtain ⟨h₀, h₁, h₂⟩ := hm a (Finset.mem_range.mp ha)
      exact individual_lower hs hl hf (Finset.mem_range.mp ha) h₀ h₁ h₂
    _ = _ := by
      rw [← Finset.mul_expect, Finset.expect_eq_sum_div_card, Finset.card_range, rowPower, pow_succ]
      field_simp

/-- Lower bound for the cyclic mean before choosing the period. -/
theorem mean_lower (hs : 0 < s) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p ∧ p ≤ N)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) * rowEnergy s m S f ≤
      cubeLoss s * ((𝔼 p ∈ S, gridPower s L p f) + leakage s * ((N : ℝ) / L) ^ (s + 2)) := by
  rw [rowEnergy, Finset.mul_expect,
    ← Finset.expect_const hS (leakage s * ((N : ℝ) / L) ^ (s + 2)),
    ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro p hp'
  obtain ⟨hp₀, hpN⟩ := hp p hp'
  refine (row_lower hs hl hf hp₀ (hm p hp')).trans ?_
  apply mul_le_mul_of_nonneg_left _ (cubeLoss_pos _).le
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (by
    rw [abs_sub_comm]; exact power_error hp₀ hpN hl hf hu s))

end Chowla.Witness
end
end

-- Chowla.Witness.Period
/-! # Choosing the period to absorb the boundary error -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

def padding (s : ℕ) : ℝ := 10 + 2 * cubeLoss s * leakage s

def transferLoss (s : ℕ) : ℝ := 2 * cubeLoss s * (padding s + 1) ^ (s + 1)

theorem padding_ge (s : ℕ) : 10 ≤ padding s := by
  have hc := cubeLoss_pos s
  have he := leakage_nonneg s
  unfold padding
  exact le_add_of_nonneg_right (by positivity)

theorem transferLoss_pos (s : ℕ) : 0 < transferLoss s := by
  have hc := cubeLoss_pos s
  have ha := padding_ge s
  unfold transferLoss
  positivity

/-- Choose the period at a fixed multiple of the word length divided by
    the observed row energy. -/
theorem choose_period (s : ℕ) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ L : ℕ, 10 * N ≤ L ∧
      2 * cubeLoss s * leakage s * ((N : ℝ) / L) ≤ δ ∧
      δ ≤ (padding s + 1) * ((N : ℝ) / L) := by
  let L := ⌈padding s * N / δ⌉₊
  have ha := padding_ge s
  have h₀ : padding s * N ≤ (L : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hl : 10 * N ≤ L := by
    have hh : 10 * (N : ℝ) ≤ L := calc
      _ ≤ padding s * N := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ ≤ (L : ℝ) * δ := h₀
      _ ≤ L := mul_le_of_le_one_right (Nat.cast_nonneg _) hδ'
    exact_mod_cast hh
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨L, hl, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hL, mul_comm δ]
    exact le_trans (mul_le_mul_of_nonneg_right (by unfold padding; linarith) (Nat.cast_nonneg _)) h₀
  · rw [← mul_div_assoc, le_div_iff₀ hL, mul_comm δ]
    have h₁ : (L : ℝ) < padding s * N / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : ((L : ℝ) - 1) * δ ≤ padding s * N :=
      (le_div_iff₀ hδ).mp (sub_le_iff_le_add.mpr h₁.le)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith

theorem absorb (s : ℕ) {δ u g : ℝ} (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (hb : 2 * cubeLoss s * leakage s * u ≤ δ) (hc : δ ≤ (padding s + 1) * u)
    (hm : u ^ (s + 1) * δ ≤ cubeLoss s * (g + leakage s * u ^ (s + 2))) :
    δ ^ (s + 2) ≤ transferLoss s * g := by
  have hb' := mul_le_mul_of_nonneg_right hb (pow_nonneg hu (s+1))
  have hm' : u ^ (s + 1) * δ ≤ 2 * cubeLoss s * g := by
    rw [pow_succ _ (s+1)] at hm
    linarith
  have ha := padding_ge s
  calc
    _ = δ ^ (s + 1) * δ := pow_succ _ _
    _ ≤ ((padding s + 1) * u) ^ (s + 1) * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hc _) hδ
    _ = (padding s + 1) ^ (s + 1) * (u ^ (s + 1) * δ) := by rw [mul_pow, mul_assoc]
    _ ≤ (padding s + 1) ^ (s + 1) * (2 * cubeLoss s * g) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by unfold transferLoss; ring

end Chowla.Witness
end
end

-- Chowla.Witness.Join
/-! # Concatenating coprime arithmetic progressions

A quantitative bound valid with exact individual progression lengths
and also when the rows have been padded by zeros to a common length.
The constants and exponents are independent of all scale parameters.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N P s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Gowers order after concatenating one repeated block of order s. -/
def joinOrder (s : ℕ) : ℕ := 2 ^ s - 1

def joinPower (s : ℕ) : ℕ := (s + 2) * 2 ^ depth s

def joinLoss (s : ℕ) : ℝ := transferLoss s ^ (2 ^ depth s)

theorem joinOrder_pos (hs : 0 < s) : 0 < joinOrder s :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hs.ne')

theorem joinPower_pos (s : ℕ) : 0 < joinPower s := by unfold joinPower; positivity

theorem joinLoss_pos (s : ℕ) : 0 < joinLoss s := pow_pos (transferLoss_pos s) _

/-- The cyclic box bound after transport back to the integer word. -/
theorem global_upper {L : ℕ} [NeZero L] (hs : 0 < s)
    (hP : 0 < P) (hN : 4 * P ≤ N) (hl : 10 * N ≤ L)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, gridPower s L p f) ^ (2 ^ depth s) ≤
      finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card) := by
  have hL : 4 * P ≤ L := by omega
  have hplaced : ∀ x, ‖placed L f x‖ ≤ 1 := fun _ => hu _
  refine (cyclic_join hP hL hS hband hc hs hplaced).trans (add_le_add ?_ ?_)
  · rw [placed_eq hf hl]
    refine pow_le_pow_left₀ ?_ ((window_fits hl).gowersNorm_le (joinOrder_pos hs) f) _
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (joinOrder_pos hs).ne'
    rw [hj]
    exact gowersNorm_nonneg _ _
  · apply mul_le_mul_of_nonneg_left _ (cost_nonneg _)
    refine add_le_add ?_ le_rfl
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < N))
      (by exact_mod_cast (by omega : N ≤ L))

/-- Quantitative concatenation, allowing an independent amount of zero
    padding for each progression. -/
theorem join (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    rowEnergy s m S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  have hδ := rowEnergy_nonneg hs m S f
  have hps (p : ℕ) (hp : p ∈ S) : 0 < p ∧ p ≤ N := by
    obtain ⟨h, h'⟩ := hband p hp
    omega
  rcases hδ.eq_or_lt with he | hpos
  · rw [← he, zero_pow (joinPower_pos s).ne']
    have h₀ := joinLoss_pos s
    have h₁ := window_gowers_nonneg (joinOrder_pos hs) N f
    have h₂ := cost_nonneg s
    positivity
  obtain ⟨L, hl, hb, hd⟩ := choose_period s (by omega : 0 < N) hpos
    (rowEnergy_le_one hs m hS (fun p hp => (hps p hp).1) hu)
  let : NeZero L := ⟨by omega⟩
  have hh := mean_lower hs hl hf hu hS hps hm
  have ha := absorb s hδ (by positivity) hb hd hh
  rw [joinPower, pow_mul, joinLoss]
  refine (pow_le_pow_left₀ (pow_nonneg hδ _) ha (2 ^ depth s)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (global_upper hs hP hN hl hS hband hc hf hu)
    (pow_nonneg (transferLoss_pos s).le _)

/-- Equal-length zero-padded progressions as used in both extraction cases. -/
theorem join_rows {M : ℕ} (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M) :
    rows s M S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  refine join (m := fun _ _ => M) hs hP hN hS hband hc hf hu ?_
  intro p hp a _
  exact ⟨hM, hMN, (hcover.trans (Nat.mul_le_mul_right _ (hband p hp).1)).trans
    (Nat.le_add_left _ _)⟩

end Chowla.Witness
end
end

-- Chowla.Witness.Exact
/-! # Concatenation on the exact progression intervals -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N P s p a i : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Exact number of terms in the progression a + p i < N. -/
def rowLength (N p a : ℕ) : ℕ := (N - a + p - 1) / p

theorem lt_rowLength (hp : 0 < p) : i < rowLength N p a ↔ a + p * i < N := by
  rw [rowLength, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp, Nat.succ_mul,
    Nat.mul_comm i p]
  omega

theorem rowLength_eq_card (hp : 0 < p) (N a : ℕ) :
    rowLength N p a = ((Finset.range N).filter fun i => a + p * i < N).card := by
  have he : (Finset.range N).filter (fun i => a + p * i < N) =
      Finset.range (rowLength N p a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_rowLength hp]
    have h := Nat.le_mul_of_pos_left i hp
    omega
  rw [he, Finset.card_range]

theorem rowLength_spec (hp : 0 < p) (hpn : p ≤ N) (ha : a < p) :
    0 < rowLength N p a ∧ rowLength N p a ≤ N ∧ N ≤ a + p * rowLength N p a := by
  constructor
  · exact (lt_rowLength hp).mpr (by simp; omega)
  constructor
  · exact le_of_not_gt fun h => by
      have := (lt_rowLength hp).mp h
      have := Nat.le_mul_of_pos_left N hp
      omega
  · exact le_of_not_gt fun h => (lt_irrefl _) ((lt_rowLength hp).mpr h)

theorem strand_mem (hp : 0 < p) {x : ℤ} (hx : x ∈ window (rowLength N p a)) :
    (a : ℤ) + p * x ∈ window N := by
  obtain ⟨h₀,h₁⟩ := Finset.mem_Ico.mp hx
  have h : x.toNat < rowLength N p a := by omega
  have h' : (a : ℤ) + p * (x.toNat : ℤ) < N := by exact_mod_cast (lt_rowLength hp).mp h
  rw [Int.toNat_of_nonneg h₀] at h'
  exact Finset.mem_Ico.mpr ⟨by positivity, h'⟩

/-- The exact-length progression inequality. Only the values on the
    integer interval are constrained. -/
theorem join_exact (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hu : ∀ x ∈ window N, ‖f x‖ ≤ 1) :
    rowEnergy s (rowLength N) S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  let g : ℤ → ℂ := fun x => if x ∈ window N then f x else 0
  have hg : ∀ x ∈ window N, f x = g x := fun x hx => (ite_eq_left hx).symm
  have hgu : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ window N
    · rw [← hg x hx]
      exact hu x hx
    · simp only [g, ite_eq_right hx, norm_zero, zero_le_one]
  have hgs : Supported N g := fun _ hx => ite_eq_right hx
  have hr : rowEnergy s (rowLength N) S f = rowEnergy s (rowLength N) S g := by
    apply Finset.expect_congr rfl
    intro p hp
    apply Finset.expect_congr rfl
    intro a _
    have he : rowNorm s (rowLength N p a) f p a = rowNorm s (rowLength N p a) g p a := by
      apply finiteSupportGowersNorm_congr_on
      intro x hx
      exact hg _ (strand_mem (hP.trans_le (hband p hp).1) hx)
    rw [he]
  rw [hr, finiteSupportGowersNorm_congr_on _ _ _ _ hg]
  refine join hs hP hN hS hband hc hgs hgu ?_
  intro p hp a ha
  obtain ⟨h₀,h₁⟩ := hband p hp
  exact rowLength_spec (hP.trans_le h₀) (by omega) ha

end Chowla.Witness
end
end

-- Chowla.Witness.Gain
/-! # From prime progression energies to full-interval Gowers norms -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

variable {N P s M : ℕ} {f : ℤ → ℂ} {ε : ℝ}

/-- The gain after averaging over the whole dyadic prime band. -/
def joinedGain (s : ℕ) (ε : ℝ) : ℝ := ε ^ joinPower s / (2 * joinLoss s)

/-- A sufficient error budget at a given prime scale, with no unknown
    prime-count constants. -/
def joinError (s N P : ℕ) : ℝ :=
  cost s * (32 * (P : ℝ)^2 / N + 8 * Real.log P / P)

theorem joinedGain_pos (s : ℕ) (hε : 0 < ε) : 0 < joinedGain s ε := by
  have h := joinLoss_pos s
  unfold joinedGain
  positivity

theorem joinedGain_mono (s : ℕ) {δ : ℝ} (hε : 0 ≤ ε) (h : ε ≤ δ) :
    joinedGain s ε ≤ joinedGain s δ :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hε h _)
    (mul_nonneg (by norm_num) (joinLoss_pos _).le)

theorem band_card (hP : 200^4 ≤ P) :
    (1 : ℝ) / (primes P).card ≤ 8 * Real.log P / P := by
  have h₀ : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h₁ : (0 : ℝ) < (primes P).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (band_nonempty hP))
  rw [div_le_div_iff₀ h₁ h₀, one_mul]
  exact Sieve.prime_count hP

theorem prime_coprime (P : ℕ) (p : ℕ) (hp : p ∈ primes P) (q : ℕ) (hq : q ∈ primes P)
    (hn : p ≠ q) : p.Coprime q :=
  (Nat.coprime_primes (mem_primes.mp hp).2 (mem_primes.mp hq).2).mpr hn

theorem window_gowers_le_one (hs : 0 < s) (N : ℕ) (hu : ∀ x, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm s (window N) f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * N ≤ 10 * N + 1 by omega)
  exact Direct.finiteSupportGowersNorm_le_one_of_embedding h.reflects j f (fun x _ => hu x)

theorem join_gain (s : ℕ) {u e : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : ε ^ joinPower s ≤ joinLoss s * (u ^ (2 ^ joinOrder s) + e))
    (he : e ≤ joinedGain s ε) :
    joinedGain s ε ≤ u := by
  have hl := joinLoss_pos s
  have hm : u ^ (2 ^ joinOrder s) ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu hu'
      (show 1 ≤ (2 : ℕ) ^ joinOrder s from Nat.succ_le_of_lt (by positivity))
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (add_le_add hm he) hl.le)
  unfold joinedGain at *
  rw [div_le_iff₀ (by positivity : 0 < 2 * joinLoss s)]
  have h₂ : joinLoss s * (ε ^ joinPower s / (2 * joinLoss s)) =
      ε ^ joinPower s / 2 := by field_simp
  rw [mul_add, h₂] at h₁
  linarith

/-- One full dyadic prime band with arbitrary common padding. -/
theorem high_rows (hs : 0 < s) (hP : 200^4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s M (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have h := join_rows hs (by omega : 0 < P) hN (band_nonempty hP)
    (fun _ h => (mem_primes.mp h).1) (prime_coprime P) hf hu hM hMN hcover
  refine join_gain s (window_gowers_nonneg (joinOrder_pos hs) N f)
    (window_gowers_le_one (joinOrder_pos hs) N hu) ((pow_le_pow_left₀ hε hrow _).trans h) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (band_card hP)) (cost_nonneg _)) he

/-- Specialization to the least common row length covering all classes. -/
theorem high_padded (hs : 0 < s) (hP : 200^4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s (padded N P) (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have hp : 0 < P := by omega
  have heq : padded N P = rowLength N P 0 := by simp [padded, rowLength]
  obtain ⟨hM, hMN, hcover⟩ := rowLength_spec hp (by omega : P ≤ N) (by omega : 0 < P)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  exact high_rows hs hP hN hf hu hM hMN hcover hε hrow he

end Chowla.Witness
end
end

-- Chowla.Witness.Budget
/-! # A dyadic budget for concatenation

A lower bound of 2^(-u) on the mean row energy yields a full-interval
norm at least 2^(-A (u+1)), as soon as the prime scale and the ratio
N/P² are sufficiently large. Here A depends only on the order.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

variable {N P s M b : ℕ} {f : ℤ → ℂ}

private theorem log_ratio (hP : 2 ^ (2*b) ≤ P) :
    8 * Real.log P / P ≤ 16 * (2⁻¹ : ℝ) ^ b := by
  let x := (2 : ℝ)^b
  have hx : 0 < x := by unfold x; positivity
  have h : x^2 ≤ (P : ℝ) := by
    rw [Nat.mul_comm, pow_mul] at hP
    unfold x
    exact_mod_cast hP
  have hp : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) h
  have hx' : x ≤ (P : ℝ) / x := (le_div_iff₀ hx).mpr (by rwa [← pow_two])
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne'] at hl
  have hl' : Real.log P ≤ 2 * ((P : ℝ) / x) := by
    linarith [Real.log_le_sub_one_of_pos hx]
  rw [inv_pow, ← div_eq_mul_inv]
  change 8 * Real.log P / P ≤ 16 / x
  rw [div_le_iff₀ hp]
  exact le_trans (mul_le_mul_of_nonneg_left hl' (by norm_num : (0:ℝ) ≤ 8))
    (le_of_eq (by ring))

private theorem square_ratio (hp : 0 < P) (hN : 2 ^ b * P^2 ≤ N) :
    32 * (P : ℝ)^2 / N ≤ 32 * (2⁻¹ : ℝ)^b := by
  have h : (2 : ℝ)^b * P^2 ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hn (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 32))

theorem error_dyadic (s : ℕ) (hP : 2 ^ (2*b) ≤ P) (hN : 2 ^ b * P^2 ≤ N) :
    joinError s N P ≤ (48 * cost s) * (2⁻¹ : ℝ)^b := by
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hP
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (square_ratio hp hN) (log_ratio hP)) (cost_nonneg s)) ?_
  exact le_of_eq (by ring)

theorem gain_dyadic (s : ℕ) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ u : ℕ,
      (1 + 48 * cost s) * (2⁻¹ : ℝ) ^ (A*(u+1)) ≤ joinedGain s ((2⁻¹ : ℝ)^u) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1 + 48 * cost s) * (2 * joinLoss s))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨k+joinPower s+34, by omega, ?_⟩
  intro u
  have h : k + u * joinPower s ≤ (k+joinPower s+34)*(u+1) := by nlinarith
  have hc := cost_nonneg s
  have hl := joinLoss_pos s
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) h) (by positivity : 0 ≤ 1 + 48 * cost s)).trans ?_
  rw [joinedGain, le_div_iff₀ (by positivity), pow_add, inv_pow 2 k, pow_mul]
  calc
    _ = ((1 + 48 * cost s) * (2 * joinLoss s) / (2:ℝ)^k) *
          (((2⁻¹ : ℝ)^u) ^ joinPower s) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hk.le)

/-- Error absorption and the full Gowers norm, uniformly over the signal
    precision and all admissible lengths. -/
theorem join_dyadic (hs : 0 < s) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ {u N P M : ℕ} {f : ℤ → ℂ},
      2^(2*(A*(u+1))) ≤ P → 2^(A*(u+1)) * P^2 ≤ N →
      Supported N f → (∀ x, ‖f x‖ ≤ 1) → 0 < M → M ≤ N → N ≤ P*M →
      (2⁻¹ : ℝ)^u ≤ rows s M (primes P) f →
      (2⁻¹ : ℝ)^(A*(u+1)) ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  obtain ⟨A,hA,h⟩ := gain_dyadic s
  refine ⟨A,hA,?_⟩
  intro u N P M f hp hn hf hu hM hMN hcover hrow
  have hb : 34 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200^4 ≤ P := (show 200^4 ≤ (2:ℕ)^34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 34 ≤ 2*(A*(u+1)))).trans hp)
  have hn' : 4 * P ≤ N := by
    have h₁ : 4 ≤ (2:ℕ)^(A*(u+1)) := (show 4 ≤ (2:ℕ)^2 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h₂ : P ≤ P^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.mul_le_mul h₁ h₂).trans hn
  have hc := cost_nonneg s
  have hgain := h u
  rw [add_mul, one_mul] at hgain
  refine (le_trans (le_add_of_nonneg_right (by positivity)) hgain).trans
    (high_rows hs hp' hn' hf hu hM hMN hcover (by positivity) hrow ?_)
  exact (error_dyadic s hp hn).trans ((le_add_of_nonneg_left (by positivity)).trans hgain)

end Chowla.Witness
end
end

-- Chowla.Witness.Short
/-! # Full-interval detection by transposing prime steps

For the first scale the original prime can exceed the local word length.
Use the short-grid estimate first and concatenate along its auxiliary primes.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Entropy.Row

variable {P H s : ℕ}

private theorem short_scale (A B d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ B ≤ C ∧ ∀ u : ℕ,
      let v := A*(B*(u+1)+1)
      v ≤ C*(u+1) ∧ 2^(2*v) * (4*shortLength d u) ≤ 2^(C*(u+1)) := by
  let C := 2*(A*(B+1))+B+d+4
  refine ⟨C, by unfold C; omega, by unfold C; omega, ?_⟩
  intro u v
  have h : 2*v + (2 + (u+d)) ≤ C*(u+1) := by
    unfold v C
    nlinarith
  refine ⟨by omega, ?_⟩
  rw [shortLength, show 4 = (2:ℕ)^2 by decide, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

private theorem short_cover {b J : ℕ} (hJ : J ≤ H)
    (hP : 2^b * H ≤ P) : 2^b * J^2 ≤ P*H := by
  rw [sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ hJ).trans hP) hJ

/-- Short rows. The auxiliary grid has a prescribed length depending only
    on the detection order and signal precision. -/
theorem high_short (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      let K := shortLength (orderOffset s) u
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2)*H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Extract.Direct W s K δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) ≤ finiteSupportGowersNorm (joinOrder (2^s))
        (window (P*H)) (padWord B) := by
  obtain ⟨A, _, hjoin⟩ := join_dyadic (show 0 < (2:ℕ)^s by positivity)
  obtain ⟨B, _, h⟩ := high_dyadic hs
  obtain ⟨C,hC,hBC,hsz⟩ := short_scale A B (orderOffset s)
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ S w f v K hH hP hS hD hw hcap hf hδ hτ hcost hd hv hc
  let J := auxStep H K
  let b := A * (B*(u+1)+1)
  obtain ⟨hb,hj⟩ := hsz u
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hP' : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hh : 2^(B*(u+1)) ≤ H :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans hH
  have hp : 2^(B*(u+1)^2) ≤ P :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans
      ((Nat.le_mul_of_pos_right _ hH').trans hP)
  have hrow := h hh hp hS hD hw hcap hf hδ hτ hcost hd hv hc
  have hK : 0 < K := by unfold K shortLength; positivity
  have hJ : 2^(2*b) ≤ J := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K)).mpr (hj.trans hH)
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have h₀ : b ≤ C*(u+1)^2 := hb.trans (Nat.mul_le_mul_left C
    (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))
  have hN : 2^b * J^2 ≤ P*H :=
    short_cover (Nat.div_le_self _ _) ((Nat.mul_le_mul_right H
      (Nat.pow_le_pow_right (by decide) h₀)).trans hP)
  have hn : J ≤ P*H :=
    (Nat.div_le_self H (4*K)).trans (Nat.le_mul_of_pos_left _ hP')
  have heq : padded (P*H) J = rowLength (P*H) J 0 := by simp [padded, rowLength]
  obtain ⟨hM,hMN,hcover⟩ := rowLength_spec hj' hn (by omega : 0 < J)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hb).trans ?_
  exact hjoin hJ hN (padWord_supported f) (padWord_bound hf) hM hMN hcover hrow.le

end Chowla.Witness
end
end

-- Chowla.Witness.Long
/-! # Full-interval detection from the long prime rows

The prime law may be any nonnegative weights on a subset of the dyadic
band. Only an upper bound on their density relative to the whole band
is required.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Entropy.Row

variable {P H s : ℕ}

theorem long_rows {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
    {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ}
    (hs : 0 < s) (hP : 200^4 ≤ P) (hH : 0 < H)
    (hS : S ⊆ primes P) (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, ((primes P).card:ℝ) * w p ≤ D) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Extract.Direct W s H δ τ)
    (hv : LocalRows W.toWaves S (P*H) 1 v)
    (hc : 4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖) :
    τ^(2^s) * δ ≤ rows s H (primes P) (padWord B) := by
  have hv' := dilute_localRows hD hw hcap hv
  have hp : 0 < P := by omega
  refine Chowla.Direct.rows_of_hasRows (hasRows_of_localRows hv') hs hp hH rfl
    (band_nonempty hP) (fun _ h => (mem_primes.mp h).1) (padWord_supported B)
    (padWord_bound hB) hδ hτ hd ?_
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [dilute_pair hD hS (band_nonempty hP), show D * (4 * δ) = 4 * D * δ by ring]
  exact hc

/-- Long rows, at order s before concatenation. All scale constants
    are chosen independently of the signal precision u. -/
theorem high_long (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      2^(C*(u+1)) ≤ P → 2^(C*(u+1))*P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Extract.Direct W s H δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) ≤ finiteSupportGowersNorm (joinOrder s)
        (window (P*H)) (padWord B) := by
  obtain ⟨A,hA,hjoin⟩ := join_dyadic hs
  refine ⟨2*A,by omega,?_⟩
  intro u P H W D δ τ S w B v hp hh hS hD hw hcap hB hδ hτ hcost hd hv hc
  have hb : 34 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200^4 ≤ P := (show 200^4 ≤ (2:ℕ)^34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; omega : 34 ≤ 2*A*(u+1))).trans hp)
  have hP : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hrow := long_rows hs hp' hH hS hD hw hcap hB hδ hτ hd hv hc
  have hu : A * (u+1) ≤ 2*A*(u+1) := by rw [Nat.mul_assoc]; omega
  have hn : (2:ℕ)^(A*(u+1))*P^2 ≤ P*H := by
    rw [show 2^(A*(u+1))*P^2 = P * (2^(A*(u+1))*P) by ring]
    exact Nat.mul_le_mul_left P ((Nat.mul_le_mul_right P
      (Nat.pow_le_pow_right (by decide) hu)).trans hh)
  rw [Nat.mul_assoc] at hp
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hu).trans ?_
  exact hjoin hp hn (padWord_supported B) (padWord_bound hB) hH
    (Nat.le_mul_of_pos_left H hP) le_rfl (hcost.trans hrow)

end Chowla.Witness
end
end
