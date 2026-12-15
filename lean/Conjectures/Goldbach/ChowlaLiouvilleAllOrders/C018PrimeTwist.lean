import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C004Lift
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C008PrimeTwist

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.PrimeTwist.StripFrequencies
/-!
# Separated frequencies for a thin strip

Distinct pairs of multipliers give separated slopes. If their integer
vectors coincide, a large scalar coefficient supplies separation. If
they differ, horizontal irrationality supplies it.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] {B : ℕ} {L : Finset ℕ}
  {h : ℕ → ℝ} {k : ℕ → α → ℤ} {W ℓ : α → ℝ} {a R H Y Z : ℝ}

/-- A nondegenerate normal to the strip. The last condition follows from
either the Euclidean or the supremum norm normalization. -/
structure StripNormal (a : ℝ) (ℓ : α → ℝ) : Prop where
  scalar : |a| ≤ 1
  coord : ∀ t, |ℓ t| ≤ 1
  large : 1 / 2 ≤ |a| ∨ ∃ t, 1 ≤ ((Fintype.card α : ℝ) + 1) * |ℓ t|

/-- A finite family of integer linear forms stays away from zero. -/
def HorizontalGap (W : α → ℝ) (R : ℝ) : Prop :=
  ∀ m : α → ℤ, m ≠ 0 → (∀ t, |(m t : ℝ)| ≤ 2 * R + 2) →
    2 * R + 1 ≤ |∑ t, (m t : ℝ) * W t|

def stripSlope (a : ℝ) (W : α → ℝ) (h : ℕ → ℝ) (k : ℕ → α → ℤ) (i : ℕ) : ℝ :=
  h i * a + ∑ t, (k i t : ℝ) * W t

def stripTime (Y a : ℝ) (W : α → ℝ) (h : ℕ → ℝ) (k : ℕ → α → ℤ) (i : ℕ) : ℝ :=
  -(2 * Real.pi * Y) * stripSlope a W h k i

theorem Approximations.slope_bound (A : Approximations L h k ℓ B R)
    (hB : 0 < B) (hn : StripNormal a ℓ) (hW : ∀ t, |W t| ≤ H)
    {i : ℕ} (hi : i ∈ L) :
    |stripSlope a W h k i| ≤ R + Fintype.card α * ((R + 1) * H) := by
  unfold stripSlope
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hn.scalar).trans (A.height _ hi)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun t _ => ?_
    rw [abs_mul]
    exact mul_le_mul (A.coord hB hn.coord hi t) (hW t) (abs_nonneg _)
      ((abs_nonneg _).trans (A.coord hB hn.coord hi t))

theorem Approximations.slope_sep (A : Approximations L h k ℓ B R)
    (hB : 3 * ((Fintype.card α : ℝ) + 1) ≤ B) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) {i j : ℕ} (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j) :
    1 / 2 ≤ |stripSlope a W h k i - stripSlope a W h k j| := by
  have hB₀ : 0 < B := by
    have hh : (0 : ℝ) < B := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
    exact_mod_cast hh
  by_cases he : k i = k j
  · have hlarge : 1 / 2 ≤ |a| := by
      rcases hn.large with ha | ⟨t, ht⟩
      · exact ha
      · linarith [mul_le_mul_of_nonneg_right hB (abs_nonneg (ℓ t)), A.same_coord hi hj hij he t]
    rw [stripSlope, stripSlope, he, add_sub_add_right_eq_sub, ← sub_mul, abs_mul]
    exact hlarge.trans (le_mul_of_one_le_left (abs_nonneg _) (A.sep _ hi _ hj hij))
  · have hm : (k i - k j) ≠ 0 := sub_ne_zero.mpr he
    have hmk : ∀ t, |((k i - k j) t : ℝ)| ≤ 2 * R + 2 := by
      intro t
      rw [Pi.sub_apply, Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith [A.coord hB₀ hn.coord hi t, A.coord hB₀ hn.coord hj t])
    have hdiff := hg _ hm hmk
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib] at hdiff
    have hs : |h i * a - h j * a| ≤ 2 * R := by
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hn.scalar).trans
        ((abs_sub _ _).trans (by linarith [A.height _ hi, A.height _ hj]))
    have hid :
        (∑ t, (k i t : ℝ) * W t) - ∑ t, (k j t : ℝ) * W t =
          stripSlope a W h k i - stripSlope a W h k j - (h i * a - h j * a) := by
      unfold stripSlope
      ring
    rw [hid] at hdiff
    linarith [hdiff.trans (abs_sub _ _)]

theorem central_grid_time (hY : 1 ≤ Y) {z : ℕ × ℕ} (hz : z ∈ grid ⌈Y⌉₊) :
    |time z| ≤ Y := by
  obtain ⟨hk, hl⟩ := mem_product.mp hz
  have hk' : (z.1 : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hk)
  have hl' : (z.2 : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hl)
  rw [time, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.1, Nat.cast_nonneg (α := ℝ) z.2]

theorem Approximations.control (A : Approximations L h k ℓ B R)
    (hB : 3 * ((Fintype.card α : ℝ) + 1) ≤ B) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H) (hY : 1 ≤ Y)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z) :
    FrequencyControl ⌈Y⌉₊ L (stripTime Y a W h k) Y Z := by
  have hB₀ : 0 < B := by
    have hh : (0 : ℝ) < B := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
    exact_mod_cast hh
  have hY₀ : 0 < Y := by linarith
  have ht : ∀ i ∈ L,
      |stripTime Y a W h k i| ≤ 8 * Y * (R + Fintype.card α * ((R + 1) * H)) := by
    intro i hi
    rw [stripTime, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi * Y)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hY₀.le)
      (A.slope_bound hB₀ hn hW hi) (abs_nonneg _) (by positivity)
  refine ⟨?_, ?_⟩
  · intro i hi j hj z hz
    unfold diffTime
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith [central_grid_time hY hz, ht i hi, ht j hj]
  · intro i hi j hj hij z hz
    have hsep : 2 * Y ≤ |stripTime Y a W h k i - stripTime Y a W h k j| := by
      rw [stripTime, stripTime, ← mul_sub, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * Real.pi * Y)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.slope_sep hB hn hg hi hj hij)
        (by positivity))
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hY₀.le]
    rw [show stripTime Y a W h k i - stripTime Y a W h k j =
      diffTime (stripTime Y a W h k) i j z - time z by unfold diffTime; ring] at hsep
    linarith [hsep.trans (abs_sub _ _), central_grid_time hY hz]

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripPhases
/-!
# Detecting a strip by its phases

The additive discrepancy consists of the scalar incidence error and
the approximation error against the bounded lift. Horizontal integer
multiples contribute exactly one.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α ι κ : Type*} [Fintype α] {B : ℕ} {L : Finset ℕ}
  {h : ℕ → ℝ} {k : ℕ → α → ℤ} {W ℓ : α → ℝ} {a R K Y Δ τ b : ℝ}

/-- A point in a thin strip of the displacement and the lifted torus point.
The coordinate bound holds for the lift used in the incidence. -/
def InStrip (a : ℝ) (ℓ W : α → ℝ) (K τ b Δ : ℝ) : Prop :=
  ∃ v : α → ℝ, (∀ t, |v t| ≤ K) ∧ (∀ t, ∃ m : ℤ, v t + W t * Δ = (m : ℝ)) ∧
    |b + a * Δ - ∑ t, ℓ t * v t| ≤ τ

theorem osc_integer (n : ℤ) : osc (2 * Real.pi) n = 1 := by
  rw [osc, ← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

theorem osc_near_integer {x : ℝ} {n : ℤ} (hx : |x - n| ≤ 1 / 16) :
    1 / 2 ≤ (osc (2 * Real.pi) x).re := by
  have he : osc (2 * Real.pi) x = osc (2 * Real.pi) (x - n) := by
    rw [osc_sub, osc_integer, map_one, mul_one]
  have hu : ‖osc (2 * Real.pi) (x - n) - 1‖ ≤ 1 / 2 := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (x - n) * (2 * Real.pi))).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans (by linarith [Real.pi_lt_four])
  have hr := (Complex.abs_re_le_norm _).trans hu
  rw [sub_re, one_re, abs_le] at hr
  rw [he]
  linarith [hr.1]

theorem Approximations.vector_error (A : Approximations L h k ℓ B R)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B)
    {i : ℕ} (hi : i ∈ L) {v : α → ℝ} (hv : ∀ t, |v t| ≤ K) :
    |∑ t, (h i * ℓ t - (k i t : ℝ)) * v t| ≤ 1 / 32 := by
  have hK₀ : 0 < K := by linarith
  have hB₀ : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  rw [← mul_le_mul_iff_of_pos_left hB₀]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hB₀.le).trans ?_
  rw [mul_sum]
  refine le_trans (b := ∑ _ : α, K) (sum_le_sum fun t _ => ?_) ?_
  · rw [abs_mul, ← mul_assoc]
    exact (mul_le_of_le_one_left (abs_nonneg _) (A.close i hi t)).trans (hv t)
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith

theorem Approximations.phase (A : Approximations L h k ℓ B R)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B)
    (hτ : R * τ ≤ 1 / 32) {i : ℕ} (hi : i ∈ L) (he : InStrip a ℓ W K τ b Δ) :
    1 / 2 ≤ (osc (2 * Real.pi) (h i * b + stripSlope a W h k i * Δ)).re := by
  obtain ⟨v, hv, hm, herr⟩ := he
  choose m hm using hm
  refine osc_near_integer (n := ∑ t, k i t * m t) ?_
  have hid :
      h i * b + stripSlope a W h k i * Δ - ((∑ t, k i t * m t : ℤ) : ℝ) =
      h i * (b + a * Δ - ∑ t, ℓ t * v t) + ∑ t, (h i * ℓ t - (k i t : ℝ)) * v t := by
    simp only [stripSlope, Int.cast_sum, Int.cast_mul, ← hm, mul_add, add_mul, sum_mul,
      mul_sub, sub_mul, mul_sum, sum_add_distrib, sum_sub_distrib, mul_assoc]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hur := mul_le_mul (A.height _ hi) herr (abs_nonneg _) ((abs_nonneg _).trans (A.height _ hi))
  linarith [hur.trans hτ, A.vector_error hK hB hi hv]

def stripMark (h : ℕ → ℝ) (b : ι → ℝ) (i : ℕ) (s : ι) : ℂ :=
  osc (2 * Real.pi) (h i * b s)

theorem stripMark_phase (Y a : ℝ) (W : α → ℝ) (h : ℕ → ℝ) (k : ℕ → α → ℤ)
    (x : ι → ℝ) (y : κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (i : ℕ)
    (e : (ι × ℕ) × (κ × ℕ)) :
    markPhase x y (stripTime Y a W h k) (stripMark h b) (stripMark h c) i e.1 e.2 =
      osc (2 * Real.pi)
        (h i * (b e.1.1 - c e.2.1) + stripSlope a W h k i * displacement Y x y e) := by
  have hu : ∀ z, osc (stripTime Y a W h k i) z =
      osc (2 * Real.pi) (-(Y * stripSlope a W h k i) * z) := by
    intro z
    unfold stripTime osc
    congr 1
    push_cast
    ring
  rw [markPhase, stripMark, stripMark, hu, hu, ← osc_add, ← osc_add, ← osc_sub]
  congr 1
  unfold displacement
  ring

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Strip
/-!
# Counting incidences with a thin strip

The estimate applies directly to a strip with arbitrary real vertex
marks. Simultaneous approximation gives as many translated frequencies
as needed at polynomial cost. The prime-sum error is independent of that
number.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α ι κ : Type*} [Fintype α] {B J : ℕ} {x b : ι → ℝ} {y c : κ → ℝ}
  {S : Finset ι} {T : Finset κ} {E : Finset ((ι × ℕ) × (κ × ℕ))}
  {W ℓ : α → ℝ} {a R K H Y Z Q M τ C : ℝ}

/-- The direct strip estimate. Only a polynomial-size frequency window
is needed, and the main term gains a factor of the requested cardinality. -/
theorem PrimeQuality.strip_count (hp : PrimeQuality Y Q Z)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B) (hJ : 0 < J)
    (hR : (B : ℝ) ^ Fintype.card α * J ≤ R)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z)
    (hsub : E ⊆ (S ×ˢ dyadicPrimes Q) ×ˢ (T ×ˢ dyadicPrimes Q))
    (hd : ∀ e ∈ E, |displacement Y x y e| ≤ 32)
    (he : ∀ e ∈ E, InStrip a ℓ W K τ (b e.1.1 - c e.2.1) (displacement Y x y e)) :
    (E.card : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (Y * (J : ℝ)) := by
  have hB₁ : 3 * ((Fintype.card α : ℝ) + 1) ≤ B :=
    (show 3 * ((Fintype.card α : ℝ) + 1) ≤ 32 * ((Fintype.card α : ℝ) + 1) by
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]).trans
      ((le_mul_of_one_le_right (by positivity) hK).trans hB)
  have hB₀ : 0 < B := by
    have hh : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB₁
    exact_mod_cast hh
  obtain ⟨L, h, k, hL, A₀⟩ := exists_approximations ℓ hB₀ hJ
  have A : Approximations L h k ℓ B R :=
    ⟨A₀.sep, fun i hi => (A₀.height i hi).trans hR, A₀.close⟩
  have hF := A.control hB₁ hn hg hW hp.one_le_Y hZ
  have hY := hp.Y_pos
  have hm : (⌈Y⌉₊ : ℝ) * 32 ≤ 64 * Y :=
    by linarith [Nat.ceil_lt_add_one hY.le, hp.one_le_Y]
  have hE : Detected E S T (dyadicPrimes Q) ⌈Y⌉₊ L (-(0 / Y)) x y
      (stripTime Y a W h k) (stripMark h b) (stripMark h c) := by
    refine ⟨hsub, fun e h => log_near_of_displacement hY hm (by simpa using hd e h), ?_⟩
    intro e hedge i hi
    rw [stripMark_phase]
    exact A.phase hK hB hτ hi (he e hedge)
  refine (hp.detect (Nat.le_ceil Y) hS hT (card_pos.mp (hJ.trans_le hL)) hF
    (by simp [stripMark]) (by simp [stripMark]) hE).trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_left (mul_nonneg detectionMain_pos.le (by positivity))
    (by positivity) (mul_le_mul (Nat.le_ceil Y) (Nat.cast_le.mpr hL)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem strip_frequency_window (r : ℕ) (hY : 64 ≤ Y) (hr : (r : ℝ) ≤ Y)
    (hR : 0 ≤ R) (hRY : R ≤ Y) (hC : 0 ≤ C) :
    Y + 16 * Y * (R + r * ((R + 1) * Y ^ C)) ≤ Y ^ (C + 4) := by
  have hY₁ : 1 ≤ Y := by linarith
  have hY₀ : 0 < Y := by linarith
  have hH : 1 ≤ Y ^ C := Real.one_le_rpow hY₁ hC
  have hA : R + r * ((R + 1) * Y ^ C) ≤ 3 * Y ^ 2 * Y ^ C := by
    calc
      _ ≤ Y + Y * ((Y + 1) * Y ^ C) := by gcongr
      _ ≤ Y * (Y * Y ^ C) + Y * ((2 * Y) * Y ^ C) := by
        exact add_le_add (le_mul_of_one_le_right hY₀.le (one_le_mul_of_one_le_of_one_le hY₁ hH))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hY₀.le)
      _ = _ := by ring
  rw [Real.rpow_add hY₀, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ Y ^ 3 * Y ^ C + 16 * Y * (3 * Y ^ 2 * Y ^ C) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hA (by positivity))
      exact (show Y ≤ Y ^ 3 by simpa using pow_le_pow_right₀ hY₁ (show 1 ≤ 3 by decide)).trans
        (le_mul_of_one_le_right (by positivity) hH)
    _ = 49 * (Y ^ 3 * Y ^ C) := by ring
    _ ≤ Y * (Y ^ 3 * Y ^ C) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripEdges
/-!
# Displacement and strip estimates for labelled graphs

The graph convention preserves each distinct ordered pair of prime labels,
including when many pairs occur between two fixed vertices.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {B J : ℕ} {X b c : ι → ℝ}
  {S T : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {W ℓ : α → ℝ} {a R K H Y Z Q ε d τ C : ℝ}

/-- Quadruples with a retained pair of labels. -/
def labelQuad (S T : Finset ι) (P : Finset ℕ) (E : Edges ι) :
    Finset ((ι × ℕ) × (ι × ℕ)) :=
  ((S ×ˢ P) ×ˢ (T ×ˢ P)).filter fun e => (e.1.2, e.2.2) ∈ E e.1.1 e.2.1

theorem labelQuad_card (hp : Positions E X P Y Q) (S T : Finset ι) :
    (labelQuad S T P E).card = ∑ i ∈ S, ∑ j ∈ T, (E i j).card := by
  have h : ∀ i j, E i j = (P ×ˢ P).filter (fun e => e ∈ E i j) := by
    intro i j
    ext ⟨p,q⟩
    exact ⟨fun he => mem_filter.mpr ⟨mem_product.mpr (hp.labels he), he⟩,
      fun he => (mem_filter.mp he).2⟩
  refine Eq.trans ?_ (sum_congr rfl (fun i _ => sum_congr rfl fun j _ =>
    congrArg Finset.card (h i j).symm))
  simp only [labelQuad, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem positions_config (hp : Positions E X P Y Q) (S : Finset ι) :
    Configuration S X Y 2 := by
  refine ⟨fun i _ => ?_, separation_localBound _ hp.sep⟩
  constructor <;> linarith [(hp.scale i).1, (hp.scale i).2, hp.hY]

/-- The signed displacement in the comparison of local charts. -/
def delta (Y : ℝ) (X : ι → ℝ) (i j : ι) (p q : ℕ) : ℝ :=
  Y * Real.log ((q * X j) / (p * X i))

theorem delta_eq (hp : Positions E X P Y Q) {i j : ι} {p q : ℕ} (he : (p,q) ∈ E i j) :
    delta Y X i j p q = displacement Y X X ((i,p),(j,q)) := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hp₀ : 0 < (p : ℝ) := hp.qpos.trans_le (hp.band p hp').1
  have hq₀ : 0 < (q : ℝ) := hp.qpos.trans_le (hp.band q hq').1
  have hi := hp.xpos i
  have hj := hp.xpos j
  simp only [delta, displacement, pairLog, Real.log_div (by positivity : (q : ℝ) * X j ≠ 0)
    (by positivity : (p : ℝ) * X i ≠ 0), Real.log_mul hq₀.ne' hj.ne', Real.log_mul hp₀.ne' hi.ne']
  ring

theorem delta_small (hp : Positions E X P Y Q) {i j : ι} {p q : ℕ} (he : (p,q) ∈ E i j) :
    |delta Y X i j p q| ≤ 1 / 10 := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hY := hp.ypos
  have hQ := hp.qpos
  have h₁ : Q * Y ≤ p * X i :=
    mul_le_mul (hp.band p hp').1 (hp.scale i).1 hY.le (hQ.trans_le (hp.band p hp').1).le
  have h₂ : Q * Y ≤ q * X j :=
    mul_le_mul (hp.band q hq').1 (hp.scale j).1 hY.le (hQ.trans_le (hp.band q hq').1).le
  have h0 : 0 < Q * Y := by positivity
  rw [delta, abs_mul, abs_of_pos hY, Real.log_div (h0.trans_le h₂).ne' (h0.trans_le h₁).ne',
    abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le h0 h₁ h₂).trans
    (div_le_div_of_nonneg_right (hp.loc he) h0.le)) hY.le).trans ?_
  exact le_of_eq (by field_simp)

theorem PrimeQuality.label_short (hp : PrimeQuality Y Q Z) (hZ : Y ^ 2 ≤ Z)
    (hpos : Positions E X (dyadicPrimes Q) Y Q) (hε₀ : Y⁻¹ ≤ ε) (hε₁ : ε ≤ 1)
    (hd : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j → |delta Y X i j p q - d| ≤ ε) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) * ε / Y := by
  rw [← labelQuad_card hpos]
  refine hp.short_interval (c := d) hZ (positions_config hpos S) (positions_config hpos T)
    hε₀ hε₁ (filter_subset _ _) ?_
  rintro ⟨⟨i,p⟩,j,q⟩ he
  obtain ⟨he', hpq⟩ := mem_filter.mp he
  obtain ⟨hi, hj⟩ := mem_product.mp he'
  rw [← delta_eq hpos hpq]
  exact hd _ (mem_product.mp hi).1 _ (mem_product.mp hj).1 hpq

theorem PrimeQuality.label_strip (hp : PrimeQuality Y Q Z)
    (hpos : Positions E X (dyadicPrimes Q) Y Q)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B) (hJ : 0 < J)
    (hR : (B : ℝ) ^ Fintype.card α * J ≤ R)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      InStrip a ℓ W K τ (b i - c j) (delta Y X i j p q)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (Y * (J : ℝ)) := by
  rw [← labelQuad_card hpos]
  refine hp.strip_count (b := b) (c := c) (positions_config hpos S) (positions_config hpos T)
    hK hB hJ hR hτ hn hg hW hZ (filter_subset _ _) ?_ ?_
  · rintro ⟨⟨i,p⟩,j,q⟩ h
    have hpq := (mem_filter.mp h).2
    rw [← delta_eq hpos hpq]
    exact (delta_small hpos hpq).trans (by norm_num)
  · rintro ⟨⟨i,p⟩,j,q⟩ h
    obtain ⟨he', hpq⟩ := mem_filter.mp h
    obtain ⟨hi, hj⟩ := mem_product.mp he'
    rw [← delta_eq hpos hpq]
    exact he _ (mem_product.mp hi).1 _ (mem_product.mp hj).1 hpq

/-- Cost per vertex of the two endpoint sets. -/
def stripCost (Q : ℝ) (J : ℕ) : ℝ :=
  detectionError * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) +
    detectionMain * 2 / (J : ℝ)

theorem stripCost_nonneg (Q : ℝ) (J : ℕ) : 0 ≤ stripCost Q J := by
  unfold stripCost
  have hx := detectionError_pos
  have hy := detectionMain_pos
  positivity

theorem PrimeQuality.strip_charge (hp : PrimeQuality Y Q Z)
    (hpos : Positions E X (dyadicPrimes Q) Y Q)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B) (hJ : 0 < J)
    (hR : (B : ℝ) ^ Fintype.card α * J ≤ R)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      InStrip a ℓ W K τ (b i - c j) (delta Y X i j p q)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      stripCost Q J * ((S.card : ℝ) + T.card) := by
  refine (PrimeQuality.label_strip hp hpos hK hB hJ hR hτ hn hg hW hZ he).trans ?_
  rw [stripCost, add_mul]
  have hx := detectionError_pos
  have hy := detectionMain_pos
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [show 0 ≤ (S.card : ℝ) * T.card by positivity]⟩
  · have hY := hp.Y_pos
    have ht := hpos.card_bound T
    calc
      _ ≤ detectionMain * (((S.card : ℝ) + T.card) * (2 * Y)) / (Y * (J : ℝ)) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _)) ht
            (Nat.cast_nonneg _) (by positivity)) hy.le) (by positivity)
      _ = _ := by field_simp

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripBudget
/-!
# A uniform budget for the strip tests

A single choice works simultaneously for all subgraphs and real
coefficients. Height and polynomial frequency conditions occur explicitly.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J : ℕ} {X b c : ι → ℝ}
  {S T : Finset ι} {E : Edges ι} {W ℓ : α → ℝ} {a R K Y Q τ C : ℝ}

def cellCount (r : ℕ) (K : ℝ) : ℕ := ⌈32 * ((r : ℝ) + 1) * K⌉₊

/-- A single budget is sufficient for every coefficient and every bin. -/
structure StripBudget (W : α → ℝ) (Y Q K R : ℝ) (J : ℕ) : Prop where
  unit : 1 ≤ K
  count : 0 < J
  height : (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R
  gap : HorizontalGap W R
  frequency : ∃ Z H : ℝ, PrimeQuality Y Q Z ∧ (∀ t, |W t| ≤ H) ∧
    Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z

theorem StripBudget.R_nonneg (h : StripBudget W Y Q K R J) : 0 ≤ R :=
  le_trans (by positivity) h.height

theorem StripBudget.charge (h : StripBudget W Y Q K R J)
    (hpos : Positions E X (dyadicPrimes Q) Y Q)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      InStrip a ℓ W K τ (b i - c j) (delta Y X i j p q)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      stripCost Q J * ((S.card : ℝ) + T.card) := by
  obtain ⟨Z, H, hz, hw, hw'⟩ := h.frequency
  exact PrimeQuality.strip_charge hz hpos h.unit (Nat.le_ceil _) h.count h.height hτ hn h.gap hw hw' he

theorem eventually_stripBudget (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α : Type*} [Fintype α] (W : α → ℝ) (J : ℕ), (Fintype.card α : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      HorizontalGap W R → (∀ t, |W t| ≤ Y ^ C) → StripBudget W Y Q K R J := by
  filter_upwards [eventually_ge_atTop 64,
    eventually_primeQuality hGRH (C + 4) (by linarith)] with Y hY hp
  intro Q K R hQ₁ hQ₂ hK hRY α _ W J hα hJ hR hg hW
  exact ⟨hK, hJ, hR, hg, Y ^ (C + 4), Y ^ C, hp Q hQ₁ hQ₂, hW,
    strip_frequency_window _ hY hα (le_trans (by positivity) hR) hRY hC⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripLayer
/-!
# A layer of consecutive coefficients

An arbitrarily large upper coefficient can be replaced by the center
of an additive bin. The normalized error depends only on that width and
the chosen normal. No bound on the lower coefficient is needed.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J : ℕ} {X U A : ι → ℝ}
  {S T : Finset ι} {E : Edges ι} {W L v : α → ℝ} {a R K Y Q D b Δ : ℝ}

/-- A valid lifted representative of the edge displacement. -/
def EdgeLift (W : α → ℝ) (K Δ : ℝ) (v : α → ℝ) : Prop :=
  (∀ t, |v t| ≤ K) ∧ (∀ t, ∃ m : ℤ, v t + W t * Δ = (m : ℝ))

/-- A test of two consecutive real coefficients. The upper coefficient
moves by at most D across an edge. The lower one then transforms by a
linear function of the displacement up to error D. -/
structure LayerTest (W L : α → ℝ) (K R D Δ b x y : ℝ) : Prop where
  move : |x - y| ≤ D
  large : 128 * (R + 1) * D ≤ |x| ∨ ∃ t, 128 * (R + 1) * D ≤ |L t|
  edge : ∃ v, EdgeLift W K Δ v ∧ |b + y * Δ - ∑ t, L t * v t| ≤ D

theorem exists_strip_normal (a : ℝ) (L : α → ℝ) {M : ℝ} (hM : 0 < M)
    (hl : M ≤ |a| ∨ ∃ t, M ≤ |L t|) :
    ∃ s : ℝ, M ≤ s ∧ StripNormal (a / s) (fun t => L t / s) := by
  let F := insert |a| (univ.image fun t => |L t|)
  have ha : |a| ∈ F := mem_insert_self _ _
  have hv : ∀ t, |L t| ∈ F := fun t =>
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ t))
  let s := F.max' ⟨_, ha⟩
  have hmax : ∀ x ∈ F, x ≤ s := fun x hx => le_max' _ _ hx
  have hs : M ≤ s := hl.elim (fun h => h.trans (hmax _ ha))
    (fun ⟨t, ht⟩ => ht.trans (hmax _ (hv t)))
  have hs₀ := hM.trans_le hs
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hs₀]
    exact (div_le_one hs₀).mpr (hmax _ ha)
  · intro t
    rw [abs_div, abs_of_pos hs₀]
    exact (div_le_one hs₀).mpr (hmax _ (hv t))
  · have sm : s ∈ F := max'_mem _ _
    rcases mem_insert.mp sm with h | h
    · left
      rw [abs_div, abs_of_pos hs₀, ← h, div_self hs₀.ne']
      norm_num
    · obtain ⟨t, _, ht⟩ := mem_image.mp h
      refine Or.inr ⟨t, ?_⟩
      rw [abs_div, abs_of_pos hs₀, ht, div_self hs₀.ne', mul_one]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]

theorem LayerTest.normal {x y : ℝ} (he : LayerTest W L K R D Δ b x y)
    (hD : 0 < D) (hR : 0 ≤ R) (ha : |x - a| ≤ D) :
    ∃ s : ℝ, 96 * (R + 1) * D ≤ s ∧ StripNormal (a / s) (fun t => L t / s) := by
  refine exists_strip_normal _ _ (by positivity) ?_
  have hh : 96 * (R + 1) * D + D ≤ 128 * (R + 1) * D := by nlinarith
  rcases he.large with hx | ⟨t, ht⟩
  · left
    have hm : |x| ≤ |x - a| + |a| := by simpa using abs_add_le (x - a) a
    linarith
  · exact Or.inr ⟨t, by linarith⟩

theorem LayerTest.strip {x y s u w : ℝ} (he : LayerTest W L K R D Δ (u - w) x y)
    (hs : 0 < s) (hΔ : |Δ| ≤ 1) (ha : |x - a| ≤ D) :
    InStrip (a / s) (fun t => L t / s) W K (3 * D / s) (u / s - w / s) Δ := by
  obtain ⟨v, ⟨hv, hm⟩, h⟩ := he.edge
  refine ⟨v, hv, hm, ?_⟩
  have hya : |a - y| ≤ 2 * D :=
    (show |a - y| ≤ |a - x| + |x - y| by
      simpa using abs_add_le (a - x) (x - y)).trans (by rw [abs_sub_comm a]; linarith [he.move])
  have hid :
      u / s - w / s + a / s * Δ - ∑ t, L t / s * v t =
        ((u - w + y * Δ - ∑ t, L t * v t) + (a - y) * Δ) / s := by
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    ring
  rw [hid, abs_div, abs_of_pos hs]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hs.le
  rw [abs_mul]
  linarith [(mul_le_of_le_one_right (abs_nonneg (a - y)) hΔ).trans hya]

theorem StripBudget.layer_bin (h : StripBudget W Y Q K R J)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hD : 0 < D)
    (ha : ∀ i ∈ S, |A i - a| ≤ D)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      LayerTest W L K R D (delta Y X i j p q) (U i - U j) (A i) (A j)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      stripCost Q J * ((S.card : ℝ) + T.card) := by
  by_cases hn : ∃ i ∈ S, ∃ j ∈ T, (E i j).Nonempty
  · obtain ⟨i, hi, j, hj, ⟨p, q⟩, hpq⟩ := hn
    obtain ⟨s, hs, hs'⟩ :=
      (he i hi j hj hpq).normal hD h.R_nonneg (ha i hi)
    have hR := h.R_nonneg
    have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
    have hτ : R * (3 * D / s) ≤ 1 / 32 := by
      rw [← mul_div_assoc, div_le_iff₀ hs₀]
      nlinarith
    refine h.charge (b := fun i => U i / s) (c := fun j => U j / s) hp hτ hs' ?_
    exact fun x hx y hy _ _ hxy =>
      (he x hx y hy hxy).strip hs₀ ((delta_small hp hxy).trans (by norm_num)) (ha x hx)
  · have hzero : ∑ i ∈ S, ∑ j ∈ T, (E i j).card = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => card_eq_zero.mpr ?_
      exact not_nonempty_iff_eq_empty.mp (fun hE => hn ⟨i, hi, j, hj, hE⟩)
    rw [hzero, Nat.cast_zero, zero_div]
    exact mul_nonneg (stripCost_nonneg _ _) (by positivity)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.StripBins
/-!
# Summing strip estimates over additive bins

Each edge starts in exactly one bin. Its endpoint lies in an enlarged
bin, with overlap at most five in the sum over all centers.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J : ℕ} {X U A : ι → ℝ}
  {V : Finset ι} {E : Edges ι} {W L : α → ℝ} {a b R K Y Q D : ℝ}

def binIndex (D a : ℝ) : ℤ := ⌊a / D⌋

theorem bin_center (hD : 0 < D) (a : ℝ) :
    |a - (binIndex D a : ℝ) * D| ≤ D := by
  have h₁ := (le_div_iff₀ hD).mp (Int.floor_le (a / D))
  have h₂ := (div_lt_iff₀ hD).mp (Int.lt_floor_add_one (a / D))
  rw [binIndex, abs_le]
  constructor <;> linarith

theorem bin_neighbors (hD : 0 < D) (hne : |a - b| ≤ D) :
    binIndex D a ∈ Icc (binIndex D b - 2) (binIndex D b + 2) := by
  have hab : |a / D - b / D| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hD]
    exact (div_le_one hD).mpr hne
  rw [abs_le] at hab
  have h₁ := Int.floor_le (a / D)
  have h₂ := Int.floor_le (b / D)
  have h₃ := Int.lt_floor_add_one (a / D)
  have h₄ := Int.lt_floor_add_one (b / D)
  unfold binIndex
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · exact_mod_cast (show (⌊b / D⌋ : ℝ) - 2 ≤ (⌊a / D⌋ : ℝ) by linarith)
  · exact_mod_cast (show (⌊a / D⌋ : ℝ) ≤ (⌊b / D⌋ : ℝ) + 2 by linarith)

/-- The enlarged bins have overlap at most five, uniformly in the
range of the function being binned. -/
theorem neighbor_sum (V : Finset ι) (f : ι → ℤ) (L : Finset ℤ) :
    ∑ n ∈ L, ((V.filter fun i => n ∈ Icc (f i - 2) (f i + 2)).card : ℝ) ≤
      5 * (V.card : ℝ) := by
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, Nat.cast_ite, Nat.cast_zero]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_one]
  have hs : (L.filter fun n => n ∈ Icc (f i - 2) (f i + 2)) ⊆
      Icc (f i - 2) (f i + 2) := fun _ hn => (mem_filter.mp hn).2
  have hcard : (Icc (f i - 2) (f i + 2)).card = 5 := by rw [Int.card_Icc]; omega
  exact_mod_cast (card_le_card hs).trans hcard.le

theorem StripBudget.layer_sum (h : StripBudget W Y Q K R J)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hD : 0 < D)
    (he : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
      LayerTest W L K R D (delta Y X i j p q) (U i - U j) (A i) (A j)) :
    ((∑ i ∈ V, ∑ j ∈ V, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      6 * stripCost Q J * (V.card : ℝ) := by
  let f := fun i => binIndex D (A i)
  let I := V.image f
  let S := fun n => V.filter fun i => f i = n
  let T := fun n => V.filter fun i => n ∈ Icc (f i - 2) (f i + 2)
  have hI : ∀ i ∈ V, f i ∈ I := fun i hi => mem_image_of_mem _ hi
  have hsum : ∑ i ∈ V, ∑ j ∈ V, (E i j).card =
      ∑ n ∈ I, ∑ i ∈ S n, ∑ j ∈ T n, (E i j).card := by
    rw [← sum_fiberwise_of_maps_to hI]
    refine sum_congr rfl fun n _ => sum_congr rfl fun i hi => ?_
    obtain ⟨hi', hni⟩ := mem_filter.mp hi
    symm
    refine sum_subset (filter_subset _ _) fun j hj hj' => card_eq_zero.mpr ?_
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨⟨p,q⟩, hpq⟩
    apply hj'
    refine mem_filter.mpr ⟨hj, ?_⟩
    rw [← hni]
    exact bin_neighbors hD (he i hi' j hj hpq).move
  have hS : ∑ n ∈ I, ((S n).card : ℝ) = V.card := by
    simp only [S, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_fiberwise_of_maps_to hI _
  have hT : ∑ n ∈ I, ((T n).card : ℝ) ≤ 5 * V.card := neighbor_sum V f I
  rw [hsum, Nat.cast_sum, sum_div]
  calc
    _ ≤ ∑ n ∈ I, stripCost Q J * (((S n).card : ℝ) + (T n).card) := by
      refine sum_le_sum fun n _ => h.layer_bin (a := (n : ℝ) * D) (U := U) (A := A)
        (L := L) hp hD ?_ ?_
      · intro i hi
        rw [← (mem_filter.mp hi).2]
        exact bin_center hD _
      · exact fun i hi j hj _ _ hpq => he i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hpq
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, hS]
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT) (stripCost_nonneg _ _)).trans
        (le_of_eq (by ring))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.TestHeight
/-!
# Explicit height at a target edge density

The number of tests is linear in the inverse density. The height
also includes the cells for the simultaneous approximations.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} {Y Q ρ K : ℝ} {A r J : ℕ}

/-- Number of auxiliary frequencies needed at a prescribed density. -/
def testCount (A : ℕ) (ρ : ℝ) := ⌈48 * ((A : ℝ) + 1) * detectionMain / ρ⌉₊ + 1

def testHeight (r A : ℕ) (K ρ : ℝ) :=
  (cellCount r K : ℝ) ^ r * testCount A ρ

def primeThreshold (A : ℕ) (Q : ℝ) :=
  48 * ((A : ℝ) + 1) * detectionError * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3)

theorem testCount_pos (A : ℕ) (ρ : ℝ) : 0 < testCount A ρ := Nat.succ_pos _

theorem testHeight_nonneg (r A : ℕ) (K ρ : ℝ) : 0 ≤ testHeight r A K ρ := by
  unfold testHeight; positivity

theorem strip_cost_lt (hρ : 0 < ρ) (hQ : primeThreshold A Q ≤ ρ) :
    ((A : ℝ) + 1) * 12 * stripCost Q (testCount A ρ) < ρ := by
  have hcount : 48 * ((A : ℝ) + 1) * detectionMain / ρ < (testCount A ρ : ℝ) := by
    rw [testCount, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hj : (0 : ℝ) < testCount A ρ := by exact_mod_cast testCount_pos A ρ
  rw [div_lt_iff₀ hρ] at hcount
  have hmain : ((A : ℝ) + 1) * 12 * (detectionMain * 2 / (testCount A ρ : ℝ)) < ρ / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hj]
    linarith
  rw [stripCost, mul_add]
  unfold primeThreshold at hQ
  linarith

theorem testHeight_le (r A : ℕ) (hρ : 0 < ρ) (hK : 1 ≤ K) :
    testHeight r A K ρ ≤
      (32 * ((r : ℝ) + 1) * K + 1) ^ r * (48 * ((A : ℝ) + 1) * detectionMain / ρ + 2) := by
  have hK₀ : 0 < K := by linarith
  have hc : (cellCount r K : ℝ) ≤ 32 * ((r : ℝ) + 1) * K + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hh := detectionMain_pos
  have ht : (testCount A ρ : ℝ) ≤ 48 * ((A : ℝ) + 1) * detectionMain / ρ + 2 := by
    rw [testCount, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one
      (show 0 ≤ 48 * ((A : ℝ) + 1) * detectionMain / ρ by positivity)]
  unfold testHeight
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) ht (Nat.cast_nonneg _) (by positivity)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PowerControl
/-!
# Uniform polynomial bounds for real-valued costs

For a common base T at least two, polynomial costs are stable under
addition, multiplication, maxima, powers and rounding up.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {β : Type*} {T f g : β → ℝ}

/-- A nonnegative quantity bounded by a fixed power of the scale. -/
def PowerControl (T f : β → ℝ) : Prop :=
  ∃ n : ℕ, ∀ x, 2 ≤ T x → 0 ≤ f x ∧ f x ≤ T x ^ n

namespace PowerControl

theorem const (T : β → ℝ) {a : ℝ} (ha : 0 ≤ a) : PowerControl T (fun _ => a) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
  exact ⟨n, fun x hx => ⟨ha, hn.le.trans (pow_le_pow_left₀ (by norm_num) hx _)⟩⟩

theorem input (T : β → ℝ) : PowerControl T T :=
  ⟨1, fun x hx => ⟨by linarith, (pow_one _).symm.le⟩⟩

theorem nonneg (hf : PowerControl T f) {x} (hx : 2 ≤ T x) : 0 ≤ f x := by
  obtain ⟨n,hn⟩ := hf
  exact (hn x hx).1

theorem down (hf : PowerControl T f) (hg : ∀ x, 2 ≤ T x → 0 ≤ g x ∧ g x ≤ f x) :
    PowerControl T g := by
  obtain ⟨n,hn⟩ := hf
  exact ⟨n, fun x hx => ⟨(hg x hx).1, (hg x hx).2.trans (hn x hx).2⟩⟩

theorem add (hf : PowerControl T f) (hg : PowerControl T g) :
    PowerControl T (fun x => f x + g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨max n m + 1, fun x hx => ?_⟩
  have ht : 1 ≤ T x := by linarith
  obtain ⟨h₁, h₂⟩ := hn x hx
  obtain ⟨h₃, h₄⟩ := hm x hx
  refine ⟨add_nonneg h₁ h₃, ?_⟩
  rw [pow_succ']
  calc
    _ ≤ T x ^ max n m + T x ^ max n m := add_le_add
      (h₂.trans (pow_le_pow_right₀ ht (le_max_left _ _)))
      (h₄.trans (pow_le_pow_right₀ ht (le_max_right _ _)))
    _ ≤ _ := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right hx (pow_nonneg (zero_le_one.trans ht) _)

theorem mul (hf : PowerControl T f) (hg : PowerControl T g) :
    PowerControl T (fun x => f x * g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m, fun x hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := hn x hx
  obtain ⟨h₃, h₄⟩ := hm x hx
  rw [pow_add]
  exact ⟨mul_nonneg h₁ h₃, mul_le_mul h₂ h₄ h₃ (h₁.trans h₂)⟩

theorem pow (hf : PowerControl T f) (k : ℕ) :
    PowerControl T (fun x => f x ^ k) := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨n*k, fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := hn x hx
  rw [pow_mul]
  exact ⟨pow_nonneg h₁ _, pow_le_pow_left₀ h₁ h₂ _⟩

theorem sup (hf : PowerControl T f) (hg : PowerControl T g) :
    PowerControl T (fun x => max (f x) (g x)) := by
  refine (hf.add hg).down fun x hx => ?_
  have hf' := hf.nonneg hx
  have hg' := hg.nonneg hx
  exact ⟨hf'.trans (le_max_left _ _),
    max_le (le_add_of_nonneg_right hg') (le_add_of_nonneg_left hf')⟩

theorem ceil (hf : PowerControl T f) : PowerControl T (fun x => (⌈f x⌉₊ : ℝ)) :=
  (hf.add (const T zero_le_one)).down fun _ hx =>
    ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (hf.nonneg hx)).le⟩

theorem cell (hf : PowerControl T f) (r : ℕ) :
    PowerControl T (fun x => (cellCount r (f x) : ℝ)) :=
  ((const T (by positivity : 0 ≤ 32 * ((r:ℝ)+1))).mul hf).ceil

theorem tests (hf : PowerControl T f) (hg : PowerControl T (fun x => (g x)⁻¹)) (r A : ℕ) :
    PowerControl T (fun x => testHeight r A (f x) (g x)) := by
  have hd := detectionMain_pos
  have h := const T (by positivity : 0 ≤ 48 * ((A:ℝ)+1) * detectionMain)
  simpa only [testHeight, testCount, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
    ((hf.cell r).pow r).mul (((h.mul hg).ceil).add (const T zero_le_one))

end PowerControl

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartInterpolation
/-!
# Top two coefficients of translated charts

Values at consecutive integers suffice to recover the error in both
leading coefficients. The corresponding constants depend only on degree.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {d : ℕ} {p q : ℝ[X]} {F Δ s b : ℝ}

/-- Sum of absolute values of one row of the fixed interpolation matrix. -/
def rowWeight (d k : ℕ) : ℝ :=
  ∑ i ∈ range (d + 1), |(Lagrange.basis (range (d + 1))
    (fun i : ℕ => (i : ℝ)) i).coeff k|

theorem rowWeight_nonneg (d k : ℕ) : 0 ≤ rowWeight d k := by
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem interpolate_coeff (hp : p.natDegree ≤ d)
    (h : ∀ i ∈ range (d+1), |p.eval (i : ℝ)| ≤ F) (k : ℕ) :
    |p.coeff k| ≤ rowWeight d k * F := by
  have hin : Set.InjOn (fun i : ℕ => (i : ℝ)) (range (d+1) : Set ℕ) :=
    fun i _ j _ he => Nat.cast_injective (R := ℝ) he
  have hd : p.degree < ((range (d+1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  rw [Lagrange.eq_interpolate hin hd, Lagrange.interpolate_apply, finsetSum_coeff,
    rowWeight, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [coeff_C_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem shift_top (hp : p.natDegree ≤ d) (x : ℝ) :
    (taylor x p).coeff d = p.coeff d := by
  have hd : (hasseDeriv d p).natDegree < 1 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
  rw [taylor_coeff, eval_eq_sum_range' hd]
  simp [hasseDeriv_coeff]

theorem shift_next (hd : 1 ≤ d) (hp : p.natDegree ≤ d) (x : ℝ) :
    (taylor x p).coeff (d-1) = p.coeff (d-1) + d * p.coeff d * x := by
  have hn : (hasseDeriv (d-1) p).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
  have he : d.choose (d-1) = d := by
    have h := Nat.choose_succ_self_right (d-1)
    rw [Nat.sub_add_cancel hd] at h
    exact h
  rw [taylor_coeff, eval_eq_sum_range' hn]
  simp [sum_range_succ, hasseDeriv_coeff, show 1 + (d-1) = d by omega, he]

/-- Error polynomial after removing the prescribed affine drift. -/
def chartError (p q : ℝ[X]) (Δ s b : ℝ) : ℝ[X] :=
  p - taylor (-Δ) q - C b - C s * X

theorem chartError_eval (p q : ℝ[X]) (Δ s b x : ℝ) :
    (chartError p q Δ s b).eval x = p.eval x - q.eval (x - Δ) - b - s * x := by
  simp only [chartError, eval_sub, taylor_eval, eval_C, eval_mul, eval_X, ← sub_eq_add_neg]

theorem chartError_degree (hd : 2 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (chartError p q Δ s b).natDegree ≤ d := by
  have hlin : (C s * X : ℝ[X]).natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X]
    omega
  have hc : (C b).natDegree ≤ d := by simp
  have ht : (taylor (-Δ) q).natDegree ≤ d := by rwa [natDegree_taylor]
  rw [chartError, natDegree_sub_le_iff_left hlin, natDegree_sub_le_iff_left hc,
    natDegree_sub_le_iff_left ht]
  exact hp

theorem chartError_top (hd : 2 ≤ d) (hq : q.natDegree ≤ d) :
    (chartError p q Δ s b).coeff d = p.coeff d - q.coeff d := by
  simp [chartError, coeff_sub, shift_top hq, coeff_C, coeff_C_mul, coeff_X,
    show d ≠ 0 by omega, show 1 ≠ d by omega]

theorem chartError_next (hd : 2 ≤ d) (hq : q.natDegree ≤ d) :
    (chartError p q Δ s b).coeff (d-1) =
      p.coeff (d-1) - q.coeff (d-1) + d * q.coeff d * Δ - (if d = 2 then s else 0) := by
  rw [chartError, coeff_sub, coeff_sub, coeff_sub, shift_next (by omega) hq,
    coeff_C_mul, coeff_X, coeff_C]
  by_cases h : d = 2
  · subst d
    norm_num
    ring
  · simp only [ite_eq_right h, ite_eq_right (show d - 1 ≠ 0 by omega),
      ite_eq_right (show 1 ≠ d - 1 by omega)]
    ring

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.WindowExtension
/-!
# Extending real polynomial bounds from a short window

Lagrange interpolation controls both bounded enlargements and the
physical coefficients. The latter bound keeps the dependence on the
center explicit.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N : ℕ} {p : ℝ[X]} {K c r t Z : ℝ}

def windowCost (N : ℕ) : ℝ := 1 + ∑ i ∈ range (N+1), rowWeight N i

theorem windowCost_pos (N : ℕ) : 0 < windowCost N := by
  have h : 0 ≤ ∑ i ∈ range (N+1), rowWeight N i := sum_nonneg fun i _ => rowWeight_nonneg N i
  unfold windowCost
  linarith

theorem rowWeight_le {i : ℕ} (hi : i ≤ N) : rowWeight N i ≤ windowCost N := by
  have hh := single_le_sum (f := rowWeight N) (fun i _ => rowWeight_nonneg N i)
    (mem_range.mpr (Nat.lt_succ_of_le hi))
  unfold windowCost
  linarith

theorem eval_integer_extension (hp : p.natDegree ≤ N) (hK : 0 ≤ K)
    (hv : ∀ i ∈ range (N+1), |p.eval (i : ℝ)| ≤ K) (ht : |t| ≤ Z) (hZ : 1 ≤ Z) :
    |p.eval t| ≤ windowCost N * K * Z ^ N := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (N+1), rowWeight N i * K * Z ^ N := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul (interpolate_coeff hp hv i)
        ((pow_le_pow_left₀ (abs_nonneg _) ht i).trans
          (pow_le_pow_right₀ hZ (Nat.le_of_lt_succ (mem_range.mp hi)))) (by positivity)
        (mul_nonneg (rowWeight_nonneg _ _) hK)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK)
        (pow_nonneg (zero_le_one.trans hZ) _)
      unfold windowCost
      linarith

/-- A polynomial bounded on a short window stays polynomially bounded
on an enlarged window. The center and radius are arbitrary. -/
theorem window_extension (hp : p.natDegree ≤ N) (hK : 0 ≤ K) (hr : 0 < r)
    (hv : ∀ s : ℝ, |s - c| ≤ r → |p.eval s| ≤ K)
    (ht : |t - c| ≤ Z * r) (hZ : 1 ≤ Z) :
    |p.eval t| ≤ windowCost N * K * (((N : ℝ) + 1) * Z) ^ N := by
  let a := (N : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have ha' : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) N]
  let q := p.comp (C c + C (r / a) * X)
  have hq : q.natDegree ≤ N := by
    have h₁ : (C c + C (r / a) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    refine natDegree_comp_le.trans ((Nat.mul_le_mul hp h₁).trans ?_)
    simp
  have hu : ∀ i ∈ range (N+1), |q.eval (i : ℝ)| ≤ K := by
    intro i hi
    unfold q
    rw [eval_comp]
    refine hv _ ?_
    simp only [eval_add, eval_C, eval_mul, eval_X, add_sub_cancel_left]
    have hi' : (i : ℝ) ≤ a := by unfold a; exact_mod_cast (mem_range.mp hi).le
    rw [abs_of_nonneg (by positivity : 0 ≤ r / a * i), div_mul_eq_mul_div, div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hi' hr.le
  let u := a * ((t - c) / r)
  have ht' : |u| ≤ a * Z := by
    rw [show |u| = _ from abs_mul a ((t-c)/r), abs_of_pos ha, abs_div, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr ht) ha.le
  have ht'' : q.eval u = p.eval t := by
    simp only [q, eval_comp, eval_add, eval_C, eval_mul, eval_X]
    congr 1
    unfold u
    field_simp
    ring
  rw [← ht'']
  exact eval_integer_extension hq hK hu ht' (one_le_mul_of_one_le_of_one_le ha' hZ)

def remoteCost (N : ℕ) (Z K : ℝ) :=
  windowCost N * (windowCost N * K * (((N : ℝ) + 1) * Z) ^ N)

/-- Every coefficient in physical coordinates is controlled by the
polynomial bound on a window of radius at least one. -/
theorem window_coeff (hp : p.natDegree ≤ N) (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hv : ∀ s : ℝ, |s - c| ≤ r → |p.eval s| ≤ K)
    (hc : (N : ℝ) + |c| ≤ Z) (hZ : 1 ≤ Z) {i : ℕ} (hi : i ≤ N) :
    |p.coeff i| ≤ remoteCost N Z K := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  have hw := windowCost_pos N
  refine (interpolate_coeff hp (F := windowCost N * K * (((N : ℝ) + 1) * Z) ^ N) ?_ i).trans ?_
  · intro j hj
    refine window_extension hp hK (zero_lt_one.trans_le hr) hv ?_ hZ
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    exact (abs_sub _ _).trans <| (add_le_add
      (by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] using hj' : |(j : ℝ)| ≤ N) le_rfl).trans <|
      hc.trans (le_mul_of_one_le_right hz hr)
  · exact mul_le_mul_of_nonneg_right (rowWeight_le hi) (by positivity)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartEdge
/-!
# From a chart edge to a coefficient layer

For degree two the prescribed slope enters the next coefficient.
At larger degrees the affine drift drops out of both tested coefficients.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {α : Type*} [Fintype α] {d : ℕ} {p q : ℝ[X]}
  {W L : α → ℝ} {K F Δ R : ℝ}

/-- Translated local charts agree up to an affine correction, with
the slope fixed by a lift of the displacement. -/
def ChartEdge (d : ℕ) (W L : α → ℝ) (K F Δ : ℝ) (p q : ℝ[X]) : Prop :=
  ∃ (v : α → ℝ) (b : ℝ), EdgeLift W K Δ v ∧ ∀ i ∈ range (d + 1),
    |p.eval (i : ℝ) - q.eval ((i : ℝ) - Δ) - b - (∑ t, L t * v t) * i| ≤ F

def coefficientLoss (d : ℕ) : ℝ :=
  1 + (d : ℝ) * rowWeight d d + rowWeight d (d - 1)

theorem coefficientLoss_pos (d : ℕ) : 0 < coefficientLoss d := by
  have ht := rowWeight_nonneg d d
  have hn := rowWeight_nonneg d (d-1)
  unfold coefficientLoss
  positivity

def upperCoeff (d : ℕ) (p : ℝ[X]) : ℝ := d * p.coeff d

def lowerCoeff (d : ℕ) (p : ℝ[X]) : ℝ := p.coeff (d-1)

def rowAt (d : ℕ) (L : α → ℝ) : α → ℝ := if d = 2 then L else 0

theorem ChartEdge.upper (h : ChartEdge d W L K F Δ p q)
    (hd : 2 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hF : 0 < F) :
    |upperCoeff d p - upperCoeff d q| ≤ coefficientLoss d * F := by
  obtain ⟨v, b, _, hh⟩ := h
  let e := chartError p q Δ (∑ t, L t * v t) b
  have he : ∀ i ∈ range (d+1), |e.eval (i : ℝ)| ≤ F := by
    simpa only [e, chartError_eval] using hh
  have ht := interpolate_coeff (chartError_degree hd hp hq) he d
  rw [chartError_top hd hq] at ht
  rw [upperCoeff, upperCoeff, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold coefficientLoss; linarith [rowWeight_nonneg d (d-1)])
    hF.le

theorem ChartEdge.layer (h : ChartEdge d W L K F Δ p q)
    (hd : 2 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hF : 0 < F)
    (hl : 128 * (R + 1) * (coefficientLoss d * F) ≤ |upperCoeff d p| ∨
      ∃ t, 128 * (R + 1) * (coefficientLoss d * F) ≤ |rowAt d L t|) :
    LayerTest W (rowAt d L) K R (coefficientLoss d * F) Δ
      (lowerCoeff d p - lowerCoeff d q) (upperCoeff d p) (upperCoeff d q) := by
  refine ⟨h.upper hd hp hq hF, hl, ?_⟩
  obtain ⟨v, b, hv, hh⟩ := h
  refine ⟨v, hv, ?_⟩
  let e := chartError p q Δ (∑ t, L t * v t) b
  have he : ∀ i ∈ range (d+1), |e.eval (i : ℝ)| ≤ F := by
    simpa only [e, chartError_eval] using hh
  have ht := interpolate_coeff (chartError_degree hd hp hq) he (d-1)
  rw [chartError_next hd hq] at ht
  have hid : ∑ t, rowAt d L t * v t = if d = 2 then ∑ t, L t * v t else 0 := by
    by_cases h : d = 2 <;> simp [rowAt, h]
  rw [hid]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ hF.le)
  exact le_add_of_nonneg_left (by have := rowWeight_nonneg d d; positivity)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartDrop
/-!
# Lowering the degree of a translated chart

Once both top coefficients are small, removing them changes the
sampled edge error by a controlled amount. The sampling range decreases
by one, so all translated evaluation points remain in the previous range.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {α : Type*} [Fintype α] {d : ℕ} {p q : ℝ[X]}
  {W L : α → ℝ} {K F Δ R A x : ℝ}

def withoutTop (d : ℕ) (p : ℝ[X]) := p - C (p.coeff d) * X ^ d

theorem degree_withoutTop (hp : p.natDegree ≤ d) : (withoutTop d p).natDegree ≤ d-1 := by
  have hd : (C (p.coeff d) * X ^ d).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans (by simp)
  refine natDegree_le_pred ((natDegree_sub_le_iff_left hd).mpr hp) ?_
  simp [withoutTop, coeff_sub, coeff_C_mul]

theorem eval_withoutTop (d : ℕ) (p : ℝ[X]) (x : ℝ) :
    (withoutTop d p).eval x = p.eval x - p.coeff d * x ^ d := by
  simp [withoutTop]

theorem eval_top_le (hd : 1 ≤ d) (ha : |upperCoeff d p| ≤ A) (hx : |x| ≤ d) :
    |p.coeff d * x ^ d| ≤ A * (d : ℝ) ^ d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [upperCoeff, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at ha
  have hp := (le_mul_of_one_le_left (abs_nonneg _) hd').trans ha
  rw [abs_mul, abs_pow]
  exact mul_le_mul hp (pow_le_pow_left₀ (abs_nonneg _) hx d)
    (by positivity) ((abs_nonneg _).trans hp)

def chartCutoff (d : ℕ) (R F : ℝ) : ℝ := 130 * (R + 1) * (coefficientLoss d * F)

def nextError (d : ℕ) (R F : ℝ) : ℝ :=
  F + 2 * chartCutoff d R F * (d : ℝ) ^ d

theorem chartCutoff_pos (hR : 0 ≤ R) (hF : 0 < F) (d : ℕ) :
    0 < chartCutoff d R F := by
  have := coefficientLoss_pos d
  unfold chartCutoff
  positivity

theorem nextError_pos (hR : 0 ≤ R) (hF : 0 < F) (d : ℕ) :
    0 < nextError d R F := by
  have := chartCutoff_pos hR hF d
  unfold nextError
  positivity

theorem ChartEdge.lower (h : ChartEdge d W L K F Δ p q)
    (hd : 1 ≤ d) (hΔ : |Δ| ≤ 1)
    (hp : |upperCoeff d p| ≤ chartCutoff d R F)
    (hq : |upperCoeff d q| ≤ chartCutoff d R F) :
    ChartEdge (d-1) W L K (nextError d R F) Δ (withoutTop d p) (withoutTop d q) := by
  obtain ⟨v, b, hv, he⟩ := h
  refine ⟨v, b, hv, ?_⟩
  intro i hi
  have hi' : (i : ℝ) + 1 ≤ d := by
    have := mem_range.mp hi
    exact_mod_cast (show i+1 ≤ d by omega)
  have hi₁ : |(i : ℝ)| ≤ d := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have hi₂ : |(i : ℝ) - Δ| ≤ d := (abs_sub _ _).trans
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
  have hx := eval_top_le hd hp hi₁
  have hy := eval_top_le hd hq hi₂
  have hei := he i (mem_range.mpr (by have := mem_range.mp hi; omega))
  rw [eval_withoutTop, eval_withoutTop, nextError, abs_le]
  rw [abs_le] at hx hy hei
  constructor <;> linarith

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartGraph
/-!
# Splitting labelled graphs by their high coefficients

An edge touching any high coefficient can be counted in one layer.
The remaining induced graph admits charts of lower degree.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J d : ℕ} {V : Finset ι} {E : Edges ι}
  {X : ι → ℝ} {P : ι → Polynomial ℝ} {W L : α → ℝ} {K F R Y Q : ℝ}

/-- Edges with at least one endpoint failing a vertex predicate. -/
def touching (E : Edges ι) (f : ι → Prop) (i j : ι) : Finset (ℕ × ℕ) :=
  if f i ∧ f j then ∅ else E i j

theorem mem_touching {f : ι → Prop} {i j : ι} {p q : ℕ} :
    (p,q) ∈ touching E f i j ↔ (p,q) ∈ E i j ∧ ¬ (f i ∧ f j) := by
  unfold touching
  split <;> simp_all

theorem touching_positions (hp : Positions E X (dyadicPrimes Q) Y Q) (f : ι → Prop) :
    Positions (touching E f) X (dyadicPrimes Q) Y Q :=
  { hp with
    labels := fun {_ _ _ _} he => hp.labels (mem_touching.mp he).1
    loc := fun {_ _ _ _} he => hp.loc (mem_touching.mp he).1 }

/-- Number of labelled edges including all prime multiplicities. -/
def edgeMass (Q : ℝ) (E : Edges ι) (V : Finset ι) : ℝ :=
  ((∑ i ∈ V, ∑ j ∈ V, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2

theorem edgeMass_split (Q : ℝ) (E : Edges ι) (V : Finset ι) (f : ι → Prop) :
    edgeMass Q E V = edgeMass Q (touching E f) V + edgeMass Q E (V.filter f) := by
  have h : ∑ i ∈ V, ∑ j ∈ V, (E i j).card =
      (∑ i ∈ V, ∑ j ∈ V, (touching E f i j).card) +
        ∑ i ∈ V.filter f, ∑ j ∈ V.filter f, (E i j).card := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : f i
    · rw [ite_eq_left hi, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : f j <;> simp [touching, hi, hj]
    · simp [touching, hi]
  rw [edgeMass, edgeMass, edgeMass, h, Nat.cast_add, add_div]

structure ChartGraph (d : ℕ) (W L : α → ℝ) (K F Y : ℝ) (X : ι → ℝ)
    (P : ι → Polynomial ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  degree : ∀ i ∈ V, (P i).natDegree ≤ d
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
    ChartEdge d W L K F (delta Y X i j p q) (P i) (P j)

def lowVertex (d : ℕ) (R F : ℝ) (P : ι → Polynomial ℝ) (i : ι) : Prop :=
  |upperCoeff d (P i)| ≤ chartCutoff d R F

theorem ChartGraph.lower (h : ChartGraph d W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hd : 1 ≤ d) (R : ℝ) :
    ChartGraph (d-1) W L K (nextError d R F) Y X (fun i => withoutTop d (P i))
      E (V.filter (lowVertex d R F P)) := by
  refine ⟨fun i hi => degree_withoutTop (h.degree i (mem_filter.mp hi).1), ?_⟩
  intro i hi j hj p q he
  obtain ⟨hi', hxi⟩ := mem_filter.mp hi
  obtain ⟨hj', hxj⟩ := mem_filter.mp hj
  exact (h.edge i hi' j hj' he).lower hd ((delta_small hp he).trans (by norm_num)) hxi hxj

theorem ChartGraph.high (h : ChartGraph d W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hd : 2 ≤ d) (hF : 0 < F) :
    edgeMass Q (touching E (lowVertex d R F P)) V ≤ 6 * stripCost Q J * (V.card : ℝ) := by
  have hR := hs.R_nonneg
  have hD := mul_pos (coefficientLoss_pos d) hF
  refine hs.layer_sum (U := fun i => lowerCoeff d (P i)) (A := fun i => upperCoeff d (P i))
    (L := rowAt d L) (touching_positions hp _) hD ?_
  intro i hi j hj p q he
  obtain ⟨hpq, hhigh⟩ := mem_touching.mp he
  have he' := h.edge _ hi _ hj hpq
  have hi' := h.degree i hi
  have hj' := h.degree j hj
  refine he'.layer hd hi' hj' hF (Or.inl ?_)
  have ht := he'.upper hd hi' hj' hF
  by_contra! hh
  apply hhigh
  have hc : 128 * (R + 1) * (coefficientLoss d * F) + coefficientLoss d * F ≤ chartCutoff d R F := by
    unfold chartCutoff
    nlinarith [mul_nonneg hR hD.le]
  have hm : |upperCoeff d (P j)| ≤
      |upperCoeff d (P i)| + |upperCoeff d (P i) - upperCoeff d (P j)| := by
    simpa using abs_sub (upperCoeff d (P i)) (upperCoeff d (P i) - upperCoeff d (P j))
  exact ⟨by unfold lowVertex; linarith, by unfold lowVertex; linarith⟩

theorem ChartGraph.base (h : ChartGraph 2 W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hF : 0 < F) (hl : ∃ t, chartCutoff 2 R F ≤ |L t|) :
    edgeMass Q E V ≤ 6 * stripCost Q J * (V.card : ℝ) := by
  have hD := mul_pos (coefficientLoss_pos 2) hF
  refine hs.layer_sum (U := fun i => lowerCoeff 2 (P i)) (A := fun i => upperCoeff 2 (P i))
    (L := rowAt 2 L) hp hD ?_
  intro i hi j hj p q he
  obtain ⟨t, ht⟩ := hl
  refine (h.edge i hi j hj he).layer le_rfl (h.degree i hi) (h.degree j hj) hF
    (Or.inr ⟨t, ?_⟩)
  simp only [rowAt, ite_true]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (128 : ℝ) ≤ 130)
      (by linarith [hs.R_nonneg])) hD.le).trans ht

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartBound
/-!
# A polynomial bound on the central drift

The proof descends in the degree. Each step discards only edges
touching large coefficients. The explicit loss in the drift threshold
is polynomial in the strip height and linear in the original error.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J n : ℕ} {V : Finset ι} {E : Edges ι}
  {X : ι → ℝ} {P : ι → Polynomial ℝ} {W L : α → ℝ} {K F R Y Q : ℝ}

/-- Constants depending only on the excess degree over two. -/
def chartConstant : ℕ → ℝ
  | 0 => 130 * coefficientLoss 2
  | n + 1 => chartConstant n *
      (1 + 260 * coefficientLoss (n+3) * ((n+3 : ℕ) : ℝ) ^ (n+3))

theorem chartConstant_pos (n : ℕ) : 0 < chartConstant n := by
  induction n with
  | zero => exact mul_pos (by norm_num) (coefficientLoss_pos _)
  | succ n ih =>
    rw [chartConstant]
    have := coefficientLoss_pos (n+3)
    positivity

def chartMargin (n : ℕ) (R F : ℝ) : ℝ :=
  chartConstant n * (R + 1) ^ (n+1) * F

theorem margin_step (n : ℕ) (hR : 0 ≤ R) (hF : 0 < F) :
    chartMargin n R (nextError (n+3) R F) ≤ chartMargin (n+1) R F := by
  have hc := chartConstant_pos n
  have hh : nextError (n+3) R F ≤
      (1 + 260 * coefficientLoss (n+3) * ((n+3 : ℕ) : ℝ) ^ (n+3)) * (R+1) * F := by
    unfold nextError chartCutoff
    linear_combination mul_nonneg hR hF.le
  rw [chartMargin, chartMargin, chartConstant]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq ?_)
  ring

theorem ChartGraph.bound (h : ChartGraph (n+2) W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hF : 0 < F) (hl : ∃ t, chartMargin n R F ≤ |L t|) :
    edgeMass Q E V ≤ ((n : ℝ) + 1) * (6 * stripCost Q J) * (V.card : ℝ) := by
  induction n generalizing F V P with
  | zero =>
    obtain ⟨t, ht⟩ := hl
    have hh : chartMargin 0 R F = chartCutoff 2 R F := by
      rw [chartMargin, chartConstant, chartCutoff]; ring
    rw [hh] at ht
    simpa only [Nat.cast_zero, zero_add, one_mul] using h.base hp hs hF ⟨t, ht⟩
  | succ n ih =>
    let f := lowVertex (n+3) R F P
    obtain ⟨t, ht⟩ := hl
    have hhi := h.high hp hs (by omega) hF
    have hlow := ih (h.lower hp (by omega) R) (nextError_pos hs.R_nonneg hF (n+3))
      ⟨t, (margin_step n hs.R_nonneg hF).trans ht⟩
    rw [edgeMass_split Q E V f]
    refine (add_le_add hhi hlow).trans ?_
    have hV : ((V.filter f).card : ℝ) ≤ V.card := Nat.cast_le.mpr (card_filter_le _ _)
    have hc := stripCost_nonneg Q J
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV (by positivity))).trans
      (le_of_eq ?_)
    push_cast
    ring

/-- A large drift on a graph with a polynomial correction forces a
small horizontal integer linear form as soon as the edge count exceeds
the strip bound. -/
theorem ChartGraph.small_drift (h : ChartGraph (n+2) W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hF : 0 < F)
    (hd : ((n : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    ∀ t, |L t| < chartMargin n R F := by
  intro t
  by_contra! hlarge
  have hh := h.bound hp hs hF ⟨t, hlarge⟩
  have hc := stripCost_nonneg Q J
  apply hd.not_ge
  exact (hh.trans (mul_le_mul_of_nonneg_left (hp.card_bound V) (by positivity))).trans
    (le_of_eq (by ring))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartObstruction
/-!
# A finite horizontal obstruction from polynomial charts

The other is explicit. Either one of the tested horizontal
integer forms is already small, or the upper bound for the central
drift makes a nonzero column of that drift small.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J n : ℕ} {V : Finset ι} {E : Edges ι}
  {X : ι → ℝ} {P : ι → Polynomial ℝ} {W L : α → ℝ} {D K F R Y Q : ℝ}

/-- One nonzero integer column suffices. -/
def HasColumn (W L : α → ℝ) (D : ℝ) : Prop :=
  ∃ (t : α) (m : α → ℤ), m ≠ 0 ∧ (∀ i, |(m i : ℝ)| ≤ D) ∧
    L t = ∑ i, (m i : ℝ) * W i

def HorizontalObstruction (W : α → ℝ) (D A : ℝ) : Prop :=
  ∃ m : α → ℤ, m ≠ 0 ∧ (∀ i, |(m i : ℝ)| ≤ D) ∧ |∑ i, (m i : ℝ) * W i| < A

theorem ChartGraph.obstruction (h : ChartGraph (n+2) W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hF : 0 < F) (hc : HasColumn W L D)
    (hd : ((n : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max D (2 * R + 2)) (max (chartMargin n R F) (2 * R + 1)) := by
  by_cases hg : HorizontalGap W R
  · obtain ⟨t, m, hm, hb, he⟩ := hc
    refine ⟨m, hm, fun i => (hb i).trans (le_max_left _ _), ?_⟩
    rw [← he]
    exact (h.small_drift hp (hs hg) hF hd t).trans_le (le_max_left _ _)
  · unfold HorizontalGap at hg
    push Not at hg
    obtain ⟨m, hm, hb, he⟩ := hg
    exact ⟨m, hm, fun i => (hb i).trans (le_max_right _ _), he.trans_le (le_max_right _ _)⟩

/-- Polynomial-chart form of the horizontal obstruction, uniformly over
all choices of the graph, lifts, charts and integer row. -/
theorem eventually_chart_obstruction (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α ι : Type*} [Fintype α] (W L : α → ℝ) (J n : ℕ) (D F : ℝ)
      (E : Edges ι) (V : Finset ι) (X : ι → ℝ) (P : ι → Polynomial ℝ),
      (Fintype.card α : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      (∀ t, |W t| ≤ Y ^ C) → 0 < F → HasColumn W L D →
      Positions E X (dyadicPrimes Q) Y Q → ChartGraph (n+2) W L K F Y X P E V →
      ((n : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V →
      HorizontalObstruction W (max D (2 * R + 2)) (max (chartMargin n R F) (2 * R + 1)) := by
  filter_upwards [eventually_stripBudget hGRH C hC] with Y hs
  intro Q K R hQ₁ hQ₂ hK hRY α ι _ W L J n D F E V X P hα hJ hR hW hF hc hp h hd
  exact h.obstruction hp (fun hg => hs Q K R hQ₁ hQ₂ hK hRY W J hα hJ hR hg hW) hF hc hd

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Bracket
/-!
# Integral alternating central forms

For a nonzero form the induced horizontal row contains a nonzero
integer column. Its size and the bilinear errors are explicit.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] {D K : ℝ}

/-- Integral alternating matrix of a scalar central coordinate. -/
structure Bracket (α : Type*) where
  M : α → α → ℤ
  skew : ∀ i j, M i j = - M j i
  nonzero : ∃ i j, M i j ≠ 0

namespace Bracket

def apply (B : Bracket α) (x y : α → ℝ) : ℝ :=
  ∑ j, (∑ i, (B.M i j : ℝ) * x i) * y j

def row (B : Bracket α) (x : α → ℝ) (j : α) : ℝ :=
  2 * ∑ i, (B.M i j : ℝ) * x i

def Bounded (B : Bracket α) (D : ℝ) : Prop :=
  ∀ i j, |(B.M i j : ℝ)| ≤ D

variable (B : Bracket α)

theorem add_left (x y z : α → ℝ) :
    B.apply (x + y) z = B.apply x z + B.apply y z := by
  simp only [apply, Pi.add_apply, mul_add, sum_add_distrib, add_mul]

theorem add_right (x y z : α → ℝ) :
    B.apply x (y + z) = B.apply x y + B.apply x z := by
  simp only [apply, Pi.add_apply, mul_add, sum_add_distrib]

theorem smul_left (a : ℝ) (x y : α → ℝ) : B.apply (a • x) y = a * B.apply x y := by
  simp only [apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

theorem smul_right (a : ℝ) (x y : α → ℝ) : B.apply x (a • y) = a * B.apply x y := by
  simp only [apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem flip (x y : α → ℝ) : B.apply x y = - B.apply y x := by
  simp only [apply, sum_mul, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [B.skew i j, Int.cast_neg]
  ring

@[simp] theorem self (x : α → ℝ) : B.apply x x = 0 := by linarith [B.flip x x]

theorem row_eval (x y : α → ℝ) : ∑ j, B.row x j * y j = 2 * B.apply x y := by
  rw [apply, mul_sum]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _

variable {B}

omit [Fintype α] in
theorem Bounded.nonneg (h : B.Bounded D) : 0 ≤ D := by
  obtain ⟨i, j, _⟩ := B.nonzero
  exact (abs_nonneg _).trans (h i j)

theorem Bounded.column (h : B.Bounded D) (W : α → ℝ) : HasColumn W (B.row W) (2 * D) := by
  obtain ⟨i,j,hn⟩ := B.nonzero
  refine ⟨j, fun t => 2 * B.M t j, ?_, ?_, ?_⟩
  · intro hm
    have hh : 2 * B.M i j = 0 := congrFun hm i
    exact hn (by omega)
  · intro t
    rw [Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact mul_le_mul_of_nonneg_left (h t j) (by norm_num)
  · rw [row, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    push_cast
    ring

theorem Bounded.eval (h : B.Bounded D) (hK : 0 ≤ K)
    {x y : α → ℝ} (hx : ∀ i, |x i| ≤ K) (hy : ∀ i, |y i| ≤ K) :
    |B.apply x y| ≤ (Fintype.card α : ℝ) ^ 2 * D * K ^ 2 := by
  have hD := h.nonneg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : α, (∑ _i : α, D * K) * K := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans ?_) (hy j) (abs_nonneg _) (by positivity)
      exact sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (h i j) (hx i) (abs_nonneg _) hD
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end Bracket

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Correction
/-!
# The central equation in corrected coordinates

The alternating group law is expanded exactly. All remaining
nonconstant errors consist of three bilinear terms in bounded vectors
and the central coordinate of the left error.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {B : Bracket α} {W x y c e : α → ℝ} {K D u Δ z w g b : ℝ}

/-- Horizontal residual in a chart. -/
def chartResidual (W : α → ℝ) (u : ℝ) (x : α → ℝ) := x - u • W

/-- Central coordinate after left translation by the negative residual. -/
def corrected (B : Bracket α) (W : α → ℝ) (u : ℝ) (x : α → ℝ) (z : ℝ) :=
  z + u * B.apply W x

omit [Fintype α] in
theorem chartResidual_add (W : α → ℝ) (u : ℝ) (x : α → ℝ) :
    chartResidual W u x + u • W = x := sub_add_cancel _ _

theorem corrected_eq (B : Bracket α) (W : α → ℝ) (u : ℝ) (x : α → ℝ) (z : ℝ) :
    corrected B W u x z = z - B.apply (chartResidual W u x) (u • W) := by
  have hh : B.apply (chartResidual W u x) W = B.apply x W := by
    have hl := B.add_left (chartResidual W u x) (u • W) W
    rw [chartResidual_add, B.smul_left, B.self, mul_zero, add_zero] at hl
    exact hl.symm
  rw [corrected, B.smul_right, hh, B.flip x W]
  ring

theorem corrected_relation (hxy : x = e + y + c)
    (hz : z - w = b + g + B.apply e y + B.apply (e + y) c)
    (W : α → ℝ) (u Δ : ℝ) :
    let v := chartResidual W Δ c
    let r := chartResidual W (u-Δ) y
    corrected B W u x z - corrected B W (u-Δ) y w -
      (b - Δ * B.apply W v) - (∑ t, B.row W t * v t) * u =
        g + B.apply e r + B.apply e v + B.apply r v := by
  let v := chartResidual W Δ c
  let r := chartResidual W (u-Δ) y
  have hy : y = r + (u - Δ) • W := (chartResidual_add W (u-Δ) y).symm
  have hc : c = v + Δ • W := (chartResidual_add W Δ c).symm
  change corrected B W u x z - corrected B W (u-Δ) y w -
      (b - Δ * B.apply W v) - (∑ t, B.row W t * v t) * u =
        g + B.apply e r + B.apply e v + B.apply r v
  rw [corrected, corrected, B.row_eval, hxy, hy, hc]
  rw [hy, hc] at hz
  simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, B.self] at hz ⊢
  rw [B.flip e W, B.flip r W] at hz
  linear_combination hz

def driftError (r : ℕ) (D K : ℝ) := K + 3 * ((r : ℝ) ^ 2 * D * K ^ 2)

theorem corrected_bound (hB : B.Bounded D) (hK : 0 ≤ K)
    (hxy : x = e + y + c) (hz : z - w = b + g + B.apply e y + B.apply (e + y) c)
    (he : ∀ t, |e t| ≤ K) (hg : |g| ≤ K)
    (hy : ∀ t, |chartResidual W (u - Δ) y t| ≤ K)
    (hc : ∀ t, |chartResidual W Δ c t| ≤ K) :
    |corrected B W u x z - corrected B W (u-Δ) y w -
      (b - Δ * B.apply W (chartResidual W Δ c)) -
      (∑ t, B.row W t * chartResidual W Δ c t) * u| ≤ driftError (Fintype.card α) D K := by
  rw [corrected_relation hxy hz W u Δ]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (hB.eval hK hy hc)).trans ?_
  refine (add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add hg (hB.eval hK he hy)))
    (hB.eval hK he hc)) le_rfl).trans ?_
  unfold driftError
  exact le_of_eq (by ring)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LoopBudget
/-!
# Precision for recovering prescribed central coefficients

The unequal-product loop estimate yields bounded denominators.
The same precision recovers the exact integer on each prescribed edge.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {d N M l : ℕ} {H U : ℝ}

/-- Size bound for the denominators supplied by the unequal-product loop. -/
def loopBound (l : ℕ) (U : ℝ) : ℝ := (U ^ l) ^ 2

/-- Size of a residual coefficient in physical coordinates. -/
def residueBound (l : ℕ) (U H : ℝ) : ℝ := 2 * l * loopBound l U * H

/-- The precision needed to separate two rational representatives.
The last summand also makes the prescribed integer unique. -/
def clearance (l : ℕ) (U H : ℝ) : ℝ :=
  loopBound l U ^ 2 * (H + 2 * U * residueBound l U H) + 2 * H

structure LoopBudget (E : Edges ι) (P : Finset ℕ) (V : Finset ι)
    (N M l : ℕ) (U H : ℝ) : Prop where
  labels : Labelling E P
  degree : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card
  size : V.card < P.card ^ l
  first : 1 ≤ U
  power : ∀ p ∈ P, (p : ℝ) ^ N ≤ U
  scale : 0 ≤ H
  precision : clearance l U H < M

theorem LoopBudget.label_power (h : LoopBudget E P V N M l U H)
    (hd : d ≤ N) : ∀ p ∈ P, (p : ℝ) ^ d ≤ U := by
  intro p hp
  have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast (h.labels.primes p hp).one_le
  exact (pow_le_pow_right₀ h₁ hd).trans (h.power p hp)

theorem LoopBudget.small (h : LoopBudget E P V N M l U H) (hd : 0 < d) :
    0 < (M : ℝ) ^ d ∧ 2 * (H / (M : ℝ) ^ d) < 1 ∧
    loopBound l U ^ 2 * (H / (M : ℝ) ^ d +
      2 * U * (2 * l * loopBound l U * (H / (M : ℝ) ^ d))) < 1 := by
  have hu : 0 < U := zero_lt_one.trans_le h.first
  have hh := h.scale
  have he : 0 ≤ loopBound l U ^ 2 * (H + 2 * U * residueBound l U H) := by
    unfold residueBound loopBound; positivity
  have hM : (0 : ℝ) < M := by
    exact lt_of_le_of_lt (by unfold clearance; linarith) h.precision
  have hm : (1 : ℝ) ≤ M := by
    have : 0 < M := by exact_mod_cast hM
    exact_mod_cast this
  have hprec : clearance l U H < (M : ℝ) ^ d :=
    h.precision.trans_le (by simpa using pow_le_pow_right₀ hm hd)
  have hp : 0 < (M : ℝ) ^ d := by positivity
  refine ⟨hp, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_one hp]
    unfold clearance at hprec
    linarith
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc, div_lt_one hp]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hprec

/-- Closeness to one specified integer and to a second integer implies
they agree, as soon as the two error bars have total length below one. -/
theorem prescribed_integer {a b ε : ℝ} {m : ℤ} (ha : |a - m| ≤ ε) (hb : Near b 0)
    (hab : |a - b| ≤ ε) (hε : 2 * ε < 1) : b = m := by
  obtain ⟨n, rfl⟩ := Near.exact_iff.mp hb
  have h : n - m = 0 := by
    apply Near.int_eq_of_abs_lt
    rw [Int.cast_sub]
    rw [abs_le] at ha hab
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact congrArg (fun r : ℤ => (r : ℝ)) (sub_eq_zero.mp h)

end Chowla.PrimeTwist.Spectrum
end
