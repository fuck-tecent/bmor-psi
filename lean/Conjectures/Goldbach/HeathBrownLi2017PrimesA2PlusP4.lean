import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiEstimates
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiSmallAndLattice
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiHigh

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

open scoped BigOperators Classical
open Filter
noncomputable section

private lemma floor_product_bound {t : ℝ} {A B D : ℕ} (ht : 0 ≤ t)
    (ha : ⌊t⌋₊ ≤ A) (h : A < B * (2 * D)) : t < (B : ℝ) * (2 * D) := by
  have hh := (Nat.floor_lt ht).mp (ha.trans_lt h)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hh
  exact hh

private lemma lower_dyadic {X A D B k : ℕ}
    (ht : 1 ≤ Real.log X) (hk : 2030 ≤ k) (ha : ⌊(Real.log X) ^ k⌋₊ ≤ A)
    (hb : B ≤ ⌊(Real.log X) ^ 30⌋₊) (h : A < B * (2 * D)) :
    (Real.log X) ^ 2000 ≤ 2 * (D : ℝ) := by
  have ht0 : 0 < Real.log X := by linarith
  have hh := floor_product_bound (pow_nonneg ht0.le k) ha h
  have hB : (B : ℝ) ≤ (Real.log X) ^ 30 :=
    (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  apply le_of_mul_le_mul_left _ (pow_pos ht0 30)
  calc
    _ = (Real.log X) ^ 2030 := by rw [← pow_add]
    _ ≤ (Real.log X) ^ k := pow_le_pow_right₀ ht hk
    _ ≤ (B : ℝ) * (2 * D) := hh.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)

private lemma dyadic_count {U X : ℕ} (hx : 1 ≤ X)
    (hlog : 2 / Real.log 2 + 1 ≤ Real.log X) (hu : (U : ℝ) ≤ (X : ℝ) ^ 2) :
    ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ (Real.log X) ^ 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 1 ≤ Real.log X := by linarith [show 0 < 2 / Real.log 2 by positivity]
  have ht0 : 0 < Real.log X := by linarith
  have hx0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh : (2 : ℝ) ^ Nat.log 2 U ≤ (X : ℝ) ^ 2 := by
    rcases eq_or_ne U 0 with rfl | h
    · simpa using one_le_pow₀ (show 1 ≤ (X : ℝ) by exact_mod_cast hx) (n := 2)
    · exact (show (2 : ℝ) ^ Nat.log 2 U ≤ U by exact_mod_cast Nat.pow_log_le_self 2 h).trans hu
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl ⊢
  have he : (Nat.log 2 U : ℝ) ≤ 2 / Real.log 2 * Real.log X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    exact hl
  calc
    _ ≤ (2 / Real.log 2 + 1) * Real.log X := by linarith only [he, ht]
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hlog ht0.le

private lemma side_length_bounds {X M L U : ℕ} {δ : ℝ}
    (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hM : M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊)
    (hL : L = Nat.sqrt (2 * M)) (hl : 1 ≤ (L : ℝ))
    (hU : (U : ℝ) ≤ (L : ℝ) ^ ((101 : ℝ) / 100)) :
    (U : ℝ) ≤ (X : ℝ) ^ 2 ∧ (L : ℝ) ^ 4 ≤ 4 * (M : ℝ) ^ 2 := by
  have hx2 : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hmx : (M : ℝ) ≤ X := by
    calc
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := (Nat.cast_le.mpr hM).trans (Nat.floor_le (by positivity))
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_one _
  have hs : (L : ℝ) ^ 2 ≤ 2 * M := by
    rw [hL, sq]
    exact_mod_cast Nat.sqrt_le (2 * M)
  constructor
  · calc
      _ ≤ (L : ℝ) ^ ((101 : ℝ) / 100) := hU
      _ ≤ (L : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      _ = (L : ℝ) ^ 2 := by norm_num
      _ ≤ 2 * M := hs
      _ ≤ _ := by nlinarith
  · calc
      _ = ((L : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (M : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring

private lemma middle_budget_arithmetic {X B U L M : ℕ}
    (ht : 1 ≤ Real.log X) (hc : 16 * (z8EvenOdd.card : ℝ) ≤ Real.log X)
    (hB : B ≤ ⌊(Real.log X) ^ 30⌋₊)
    (hu : ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ (Real.log X) ^ 2)
    (hl : (L : ℝ) ^ 4 ≤ 4 * (M : ℝ) ^ 2) :
    (B : ℝ) * (Nat.log 2 U + 1 : ℕ) *
      (z8EvenOdd.card * ((L : ℝ) ^ 4 / (Real.log X) ^ 300) / (boxP1 X : ℝ) ^ 2) ≤
      ((M : ℝ) ^ 2 / (Real.log X) ^ 16 / 4) / (boxP1 X : ℝ) ^ 2 := by
  let t := Real.log X
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hb : (B : ℝ) ≤ t ^ 30 := (Nat.cast_le.mpr hB).trans (Nat.floor_le (by positivity))
  have hcard : (z8EvenOdd.card : ℝ) ≤ t / 16 := by unfold t; linarith
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ t ^ 30 * t ^ 2 * (t / 16 * (4 * (M : ℝ) ^ 2 / t ^ 300)) := by gcongr
    _ = (M : ℝ) ^ 2 / t ^ 267 / 4 := by field_simp; ring
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ ht (by decide : 16 ≤ 267))) (by norm_num)

set_option maxHeartbeats 2000000 in
/-- The complete middle range. On the left we use the direct or PV estimate
and on the right the lattice estimate. The same budget covers both ranges. -/
theorem eventually_middle_quarter_of_exponent {k : ℕ} (hk : 2030 ≤ k) :
    ∀ᶠ X : ℕ in atTop, ∀ {z₀ H M g A U B : ℕ} {α : ℕ → ℝ} {δ : ℝ},
      0 ≤ δ → ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
      M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ → TypeIIAlphaSpec X M α →
      ⌊(Real.log X) ^ k⌋₊ ≤ A →
      (U : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) ^ ((101 : ℝ) / 100) →
      B ≤ ⌊(Real.log X) ^ 30⌋₊ → ∀ z : ℝ × ℝ,
      |selectedSum X z₀ H M g α z (middle A U B)| ≤
        ((M : ℝ) ^ 2 / (Real.log X) ^ 16 / 4) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨L₀, hlat⟩ := eventually_atTop.1 eventually_selected_lattice
  obtain ⟨X₀, hX₀, hpow⟩ := eventually_mul_log_add_one_pow_le_rpow 1 300
    (by norm_num : 0 < (1 : ℝ) / 10 * (1 / 2000))
  have hloglim : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarget : ∀ᶠ X : ℕ in atTop, (L₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop X₀, eventually_side_lower, hlarget,
    eventually_selected_middle (by norm_num : (0 : ℝ) < 1 / 1000) le_rfl,
    hloglim.eventually (eventually_ge_atTop 1),
    hloglim.eventually (eventually_ge_atTop (2 / Real.log 2 + 1)),
    hloglim.eventually (eventually_ge_atTop (16 * (z8EvenOdd.card : ℝ)))]
    with X hx hside hlow hmid ht ht' hc
  intro z₀ H M g A U B α δ hδ hM hM' hα hA hU hB z
  let L := Nat.sqrt (2 * M)
  have hX := hX₀.trans hx
  have hside' : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ L := hside hδ hM le_rfl
  have hL : L₀ ≤ L := by exact_mod_cast hlow.trans hside'
  have hl1 : 1 ≤ (L : ℝ) := (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega))
    (by norm_num : (0 : ℝ) ≤ 1 / 10)).trans hside'
  have hlog : 0 < Real.log X := by linarith
  obtain ⟨hu, hl⟩ := side_length_bounds (show 2 ≤ X by omega) hδ hM' rfl hl1 hU
  have hn := dyadic_count (show 1 ≤ X by omega) ht' hu
  refine le_trans ?_ (middle_budget_arithmetic ht hc hB hn hl)
  apply middle_bound (by positivity)
  intro b D hb hb' _ hdb hdu S hS hdy
  have hlo := lower_dyadic ht hk hA hB hdb
  by_cases hd : (D : ℝ) ≤ (L : ℝ) ^ ((99 : ℝ) / 100)
  · have hhi := hd.trans (Real.rpow_le_rpow_of_exponent_le hl1
      (by norm_num : (99 : ℝ) / 100 ≤ 1 - 6 * (1 / 1000)))
    exact hmid hδ hM hα (le_refl L) hlo hhi z hb hS hdy
  have hhi : (D : ℝ) ≤ (L : ℝ) ^ ((101 : ℝ) / 100) := (Nat.cast_le.mpr hdu).trans hU
  have hpl : (Real.log X) ^ 300 ≤ (L : ℝ) ^ ((1 : ℝ) / 2000) := by
    calc
      _ ≤ 1 * (Real.log X + 1) ^ 300 := by rw [one_mul]; gcongr; linarith
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10 * (1 / 2000)) := hpow X hx
      _ = ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / 2000) := Real.rpow_mul (by positivity) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hside' (by norm_num)
  refine (hlat L hL (le_of_not_ge hd) hhi hX hα (le_refl L) z hb hS hdy).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hpl) (by positivity))
    (sq_nonneg _)

theorem eventually_middle_quarter :
    ∀ᶠ X : ℕ in atTop, ∀ {z₀ H M g A U B : ℕ} {α : ℕ → ℝ} {δ : ℝ},
      0 ≤ δ → ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
      M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ → TypeIIAlphaSpec X M α →
      ⌊(Real.log X) ^ 2100⌋₊ ≤ A →
      (U : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) ^ ((101 : ℝ) / 100) →
      B ≤ ⌊(Real.log X) ^ 30⌋₊ → ∀ z : ℝ × ℝ,
      |selectedSum X z₀ H M g α z (middle A U B)| ≤
        ((M : ℝ) ^ 2 / (Real.log X) ^ 16 / 4) / (boxP1 X : ℝ) ^ 2 :=
  eventually_middle_quarter_of_exponent (by decide : 2030 ≤ 2100)

end
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Filter
noncomputable section
namespace WeightedJacobi

def lowPart (A : ℕ) (x y : GaussianInt) :=
  (admissible x y).filter fun d => d ≤ A

def highPart (U : ℕ) (x y : GaussianInt) :=
  (admissible x y).filter fun d => U < d

def excess (A U B : ℕ) (x y : GaussianInt) :=
  (slice A U x y).filter fun d => B < part x d

private lemma split_selection (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ)
    (s : GaussianInt → GaussianInt → Finset ℕ) (f : GaussianInt → ℕ → ℕ) (N : ℕ) :
    selectedSum X z₀ H M g α z s =
      selectedSum X z₀ H M g α z (fun x y => (s x y).filter fun d => f x d ≤ N) +
      selectedSum X z₀ H M g α z (fun x y => (s x y).filter fun d => N < f x d) := by
  unfold selectedSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_add]
  congr 1
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not (s x y) (fun d => f x d ≤ N)
      (fun d => (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ))).symm

lemma sum_four_parts (X z₀ H M g A U B : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) (hau : A ≤ U) :
    weightedFixedZJacobiSumG X z₀ H M g α z =
      selectedSum X z₀ H M g α z (lowPart A) +
        ((selectedSum X z₀ H M g α z (middle A U B) +
          selectedSum X z₀ H M g α z (excess A U B)) +
          selectedSum X z₀ H M g α z (highPart U)) := by
  have hh : (fun x y => (highPart A x y).filter fun d => U < d) = highPart U := by
    funext x y
    ext d
    simp only [highPart, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hau.trans_lt h.2⟩, h.2⟩⟩
  have hm : (fun x y => (highPart A x y).filter fun d => d ≤ U) = slice A U := by
    funext x y
    simp only [highPart, slice, Finset.filter_filter]
  have h := split_selection X z₀ H M g α z (highPart A) (fun _ d => d) U
  rw [hm, hh] at h
  rw [selected_all]
  refine (split_selection X z₀ H M g α z admissible (fun _ d => d) A).trans ?_
  rw [show (fun x y => (admissible x y).filter fun d => A < d) = highPart A from rfl,
    h, split_selection X z₀ H M g α z (slice A U) part B]
  rfl

private lemma mean_budget {X M B : ℕ}
    (ht : 100 ≤ Real.log X) (hx : 2 ≤ X) (hm : 1 ≤ M) (hmx : M ≤ X)
    (hB : B = ⌊(Real.log X) ^ 30⌋₊) :
    4 * (2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B : ℝ)) ≤
      (M : ℝ) ^ 2 / (Real.log X) ^ 16 / 4 := by
  let t := Real.log X
  have ht1 : 1 ≤ t := by unfold t; linarith
  have ht0 : 0 < t := by linarith
  have hm1 : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hmx' : (M : ℝ) ≤ X := by exact_mod_cast hmx
  have hx' : 2 ≤ (X : ℝ) := by exact_mod_cast hx
  have hm0 : 0 < (M : ℝ) := by linarith
  have hlog : Real.log (2 * (M : ℝ)) + 1 ≤ 3 * t := by
    have h := Real.log_le_log (by positivity : 0 < 2 * (M : ℝ))
      (by nlinarith : 2 * (M : ℝ) ≤ (X : ℝ) ^ 2)
    rw [Real.log_pow] at h
    push_cast at h
    unfold t
    linarith
  have hlog0 : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hB' : t ^ 30 / 2 ≤ (B : ℝ) := by
    have hf : t ^ 30 < (B : ℝ) + 1 := by rw [hB]; exact Nat.lt_floor_add_one _
    have h2 : 2 ≤ t := by unfold t; linarith
    linarith only [hf, h2.trans (le_self_pow₀ ht1 (by decide : 30 ≠ 0))]
  have hbig : (5971968 : ℝ) ≤ t ^ 10 := by
    calc
      _ ≤ (100 : ℝ) ^ 4 := by norm_num
      _ ≤ t ^ 4 := by exact pow_le_pow_left₀ (by norm_num) ht 4
      _ ≤ _ := pow_le_pow_right₀ ht1 (by decide)
  calc
    _ ≤ 4 * (2304 * (M : ℝ) ^ 2 * (3 * t) ^ 4 / (t ^ 30 / 2)) := by gcongr
    _ ≤ _ := by
      change _ ≤ (M : ℝ) ^ 2 / t ^ 16 / 4
      field_simp
      linarith only [hbig]

theorem excess_quarter {X z₀ H M g A U : ℕ} {α : ℕ → ℝ} {δ : ℝ}
    (hX : 100000 ≤ X) (ht : 100 ≤ Real.log X) (hδ : 0 ≤ δ)
    (hM : ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M)
    (hM' : M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊) (hα : TypeIIAlphaSpec X M α)
    (z : ℝ × ℝ) :
    |selectedSum X z₀ H M g α z (excess A U ⌊(Real.log X) ^ 30⌋₊)| ≤
      ((M : ℝ) ^ 2 / (Real.log X) ^ 16 / 4) / (boxP1 X : ℝ) ^ 2 := by
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hm : 1 ≤ M := by
    refine le_trans (Nat.le_floor ?_) hM
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx (by positivity)
  have hmx : M ≤ X := by
    have h : (M : ℝ) ≤ X := by
      refine ((Nat.cast_le.mpr hM').trans (Nat.floor_le (by positivity))).trans ?_
      exact (Real.rpow_le_rpow_of_exponent_le hx
        (by linarith : (1 : ℝ) / 2 - δ ≤ 1)).trans_eq (Real.rpow_one _)
    exact_mod_cast h
  have hb : 1 ≤ ⌊(Real.log X) ^ 30⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  refine (mean_part_bound hX hm hα hb z _
    (fun _ _ _ hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1)
    (fun _ _ _ hd => (Finset.mem_filter.mp hd).2)).trans ?_
  exact div_le_div_of_nonneg_right (mean_budget ht (by omega) hm hmx rfl) (sq_nonneg _)

def EndpointBound (s : ℕ → ℕ → GaussianInt → GaussianInt → Finset ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := ⌊(Real.log X) ^ 30⌋₊
      let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
      let G₀ := ⌊(Real.log X) ^ 28⌋₊
      ∀ (M : ℕ) (α : ℕ → ℝ),
        ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
        M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        TypeIIAlphaSpec X M α → ∀ g ∈ oddSqfUpTo G₀,
        ∀ z : ℝ × ℝ, 0 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) →
          |selectedSum X z₀ H M g α z (s X M)| ≤
            ((M : ℝ) ^ 2 / (Real.log X) ^ 16 / 4) / (boxP1 X : ℝ) ^ 2

def lowerSelection (k X : ℕ) (_M : ℕ) := lowPart ⌊(Real.log X) ^ k⌋₊

def upperSelection (r : ℝ) (_X M : ℕ) := highPart ⌊(Nat.sqrt (2 * M) : ℝ) ^ r⌋₊

private lemma four_quarters {a b c d m p t : ℝ}
    (ha : |a| ≤ (m / t / 4) / p) (hb : |b| ≤ (m / t / 4) / p)
    (hc : |c| ≤ (m / t / 4) / p) (hd : |d| ≤ (m / t / 4) / p) :
    |a + ((b + c) + d)| ≤ m / (p * t) := by
  refine (abs_add_le _ _).trans ((add_le_add ha
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb hc)) hd))).trans ?_)
  rw [mul_comm p t, ← div_div]
  ring_nf
  exact le_rfl

set_option maxHeartbeats 1200000 in
theorem of_two_endpoints {k : ℕ} {r : ℝ} (hk : 2030 ≤ k)
    (hr : 1 ≤ r) (hr' : r ≤ (101 : ℝ) / 100)
    (hlo : EndpointBound (lowerSelection k)) (hhi : EndpointBound (upperSelection r)) :
    WeightedFixedZJacobiProp := by
  intro δ hδ hδ'
  obtain ⟨X₁, hx₁, hlow⟩ := hlo δ hδ hδ'
  obtain ⟨X₂, _, hhigh⟩ := hhi δ hδ hδ'
  obtain ⟨X₃, _, hpow⟩ := eventually_mul_log_add_one_pow_le_rpow 1 k
    (by norm_num : (0 : ℝ) < 1 / 10)
  have hloglim : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hall⟩ := eventually_atTop.1
    ((((((eventually_ge_atTop X₁).and (eventually_ge_atTop X₂)).and
      (eventually_ge_atTop X₃)).and (hloglim.eventually (eventually_ge_atTop 100))).and
      eventually_side_lower).and (eventually_middle_quarter_of_exponent hk))
  refine ⟨X₀, hx₁.trans (hall X₀ le_rfl).1.1.1.1.1, ?_⟩
  intro X hx
  obtain ⟨⟨⟨⟨⟨hx1,hx2⟩,hx3⟩,ht⟩,hside⟩,hmid⟩ := hall X hx
  have hX := hx₁.trans hx1
  dsimp only
  intro M α hM hM' hα g hg z hz hz'
  let L := Nat.sqrt (2 * M)
  let A := ⌊(Real.log X) ^ k⌋₊
  let U := ⌊(L : ℝ) ^ r⌋₊
  let B := ⌊(Real.log X) ^ 30⌋₊
  let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
  have hl : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ L := hside hδ.le hM le_rfl
  have hl1 : 1 ≤ (L : ℝ) := (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega))
    (by norm_num : (0 : ℝ) ≤ 1 / 10)).trans hl
  have ht0 : 0 < Real.log X := by linarith
  have hau : A ≤ U := by
    apply Nat.floor_mono
    calc
      _ ≤ 1 * (Real.log X + 1) ^ k := by rw [one_mul]; gcongr; linarith
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := hpow X hx3
      _ ≤ (L : ℝ) := hl
      _ = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 hr
  have hu : (U : ℝ) ≤ (L : ℝ) ^ ((101 : ℝ) / 100) :=
    (Nat.floor_le (by positivity : 0 ≤ (L : ℝ) ^ r)).trans
      (Real.rpow_le_rpow_of_exponent_le hl1 hr')
  rw [sum_four_parts X B H M g A U B α z hau]
  exact four_quarters (hlow X hx1 M α hM hM' hα g hg z hz hz')
    (hmid hδ.le hM hM' hα (le_refl A) hu (le_refl B) z)
    (excess_quarter hX ht hδ.le hM hM' hα z)
    (hhigh X hx2 M α hM hM' hα g hg z hz hz')

end WeightedJacobi

open WeightedJacobi in
theorem weightedFixedZJacobiProp_of_endpoints
    (hlo : EndpointBound (lowerSelection 2100))
    (hhi : EndpointBound (upperSelection ((101 : ℝ) / 100))) :
    WeightedFixedZJacobiProp :=
  of_two_endpoints (by decide) (by norm_num) le_rfl hlo hhi

end
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open WeightedJacobi

theorem jacobi_lower_endpoint (k : ℕ) : EndpointBound (lowerSelection k) := by
  intro δ hδ hδ'
  obtain ⟨X₀, hX₀, ht⟩ := SmallJacobi.low_bound (k : ℝ) δ hδ hδ'
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX
  dsimp only
  intro M α hlo hhi hα g hg z hz hz'
  have ht' := ht X hX M α hlo hhi hα g hg z hz hz' ⌊(Real.log X) ^ k⌋₊
    (by rw [Real.rpow_natCast])
  refine ht'.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  have hn : 0 ≤ (M : ℝ) ^ 2 / (Real.log X) ^ 16 := by positivity
  linarith only [hn]

theorem jacobi_of_upper_endpoint
    (h : EndpointBound (upperSelection ((101 : ℝ) / 100))) :
    WeightedFixedZJacobiProp :=
  weightedFixedZJacobiProp_of_endpoints (jacobi_lower_endpoint 2100) h

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

open Pod4 Filter
open scoped Classical
noncomputable section

abbrev Choice := GaussianInt → GaussianInt → Finset ℕ

def cutDiv (s : Choice) (P : GaussianInt → GaussianInt → ℕ → Prop) : Choice :=
  fun x y => (s x y).filter (P x y)

def under (R U : ℕ) := cutDiv (Upper R) fun _ _ d => d ≤ U
def shortExtra (R U A : ℕ) := cutDiv (under R U) fun _ _ d => d ≤ A
def underMid (R U A : ℕ) := cutDiv (under R U) fun _ _ d => A < d
def underBig (R U A B : ℕ) := cutDiv (underMid R U A) fun x _ d => B < part x d
def underSmall (R U A B : ℕ) := cutDiv (underMid R U A) fun x _ d => part x d ≤ B
def rectPart (A U B : ℕ) (P : GaussianInt → GaussianInt → ℕ → Prop) :=
  cutDiv (middle A U B) P
def extraPart (R A U B : ℕ) (P : GaussianInt → GaussianInt → ℕ → Prop) :=
  cutDiv (rectPart A U B P) fun x y d => ¬ oddPart x y < d * R

variable {X z₀ H M g R U A B : ℕ} {α : ℕ → ℝ} {z : ℝ × ℝ}

lemma selected_congr {s t : Choice}
    (h : ∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M, s x y = t x y) :
    selectedSum X z₀ H M g α z s = selectedSum X z₀ H M g α z t := by
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [h x hx y (Finset.mem_filter.mp hy).1]

lemma split_choice (s : Choice) (P : GaussianInt → GaussianInt → ℕ → Prop) :
    selectedSum X z₀ H M g α z s =
      selectedSum X z₀ H M g α z (cutDiv s P) +
      selectedSum X z₀ H M g α z (cutDiv s fun x y d => ¬ P x y d) := by
  unfold selectedSum cutDiv
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_add]
  congr 1
  exact (Finset.sum_filter_add_sum_filter_not (s x y) (P x y)
    (fun d => (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ))).symm

set_option maxHeartbeats 900000 in
lemma endpoint_identity (P : GaussianInt → GaussianInt → ℕ → Prop)
    (hhi : ∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M,
      ∀ d ∈ highPart U x y, d ∈ Upper R x y)
    (hcover : ∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M,
      ∀ d ∈ underSmall R U A B x y, P x y d) :
    let F := selectedSum X z₀ H M g α z
    F (highPart U) = F (Upper R) - F (shortExtra R U A) - F (underBig R U A B) -
      F (rectPart A U B P) + F (extraPart R A U B P) := by
  let F := selectedSum X z₀ H M g α z
  change F _ = F _ - F _ - F _ - F _ + F _
  have hu : F (Upper R) = F (under R U) + F (highPart U) := by
    rw [show F (Upper R) = _ from split_choice _ (fun _ _ d => d ≤ U)]
    congr 1
    apply selected_congr
    intro x hx y hy
    ext d
    simp only [cutDiv, Finset.mem_filter, not_le]
    constructor
    · rintro ⟨hm, hd⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, hd⟩
    · intro hd
      exact ⟨hhi x hx y hy d hd, (Finset.mem_filter.mp hd).2⟩
  have hv : F (under R U) = F (shortExtra R U A) + F (underMid R U A) := by
    simpa only [not_le, shortExtra, underMid, F] using
      (split_choice (X := X) (z₀ := z₀) (H := H) (M := M) (g := g) (α := α) (z := z)
        (under R U) (fun _ _ d => d ≤ A))
  have hw : F (underMid R U A) = F (underSmall R U A B) + F (underBig R U A B) := by
    simpa only [not_le, underSmall, underBig, F] using
      (split_choice (X := X) (z₀ := z₀) (H := H) (M := M) (g := g) (α := α) (z := z)
        (underMid R U A) (fun x _ d => part x d ≤ B))
  have hp : F (rectPart A U B P) = F (underSmall R U A B) + F (extraPart R A U B P) := by
    rw [show F (rectPart A U B P) = _ from split_choice _ (fun x y d => oddPart x y < d * R)]
    congr 1
    apply selected_congr
    intro x hx y hy
    ext d
    constructor
    · simp only [rectPart, cutDiv, middle, slice, underSmall, underMid, under, Upper, Finset.mem_filter]
      tauto
    · intro hd
      have h := hcover x hx y hy d hd
      simp only [rectPart, cutDiv, middle, slice, underSmall, underMid, under, Upper, Finset.mem_filter] at *
      tauto
  rw [hu, hv, hw, hp]
  ring

lemma overlap_mean {X M B : ℕ}
    (ht : 100 ≤ Real.log X) (hx : 2 ≤ X) (hm : 1 ≤ M) (hmx : M ≤ X)
    (hB : B = ⌊(Real.log X) ^ 30⌋₊) :
    4 * (2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B : ℝ)) ≤
      (M : ℝ) ^ 2 / (Real.log X) ^ 16 / 32 := by
  let t := Real.log X
  have ht1 : 1 ≤ t := by unfold t; linarith
  have ht0 : 0 < t := by linarith
  have hm1 : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hmx' : (M : ℝ) ≤ X := by exact_mod_cast hmx
  have hx' : 2 ≤ (X : ℝ) := by exact_mod_cast hx
  have hm0 : 0 < (M : ℝ) := by linarith
  have hlog : Real.log (2 * (M : ℝ)) + 1 ≤ 3 * t := by
    have h := Real.log_le_log (by positivity : 0 < 2 * (M : ℝ))
      (by nlinarith : 2 * (M : ℝ) ≤ (X : ℝ) ^ 2)
    rw [Real.log_pow] at h
    push_cast at h
    unfold t
    linarith
  have hlog0 : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hB' : t ^ 30 / 2 ≤ (B : ℝ) := by
    have hf : t ^ 30 < (B : ℝ) + 1 := by rw [hB]; exact Nat.lt_floor_add_one _
    have h2 : 2 ≤ t := by unfold t; linarith
    linarith only [hf, h2.trans (le_self_pow₀ ht1 (by decide : 30 ≠ 0))]
  have hbig : (47775744 : ℝ) ≤ t ^ 10 := by
    calc
      _ ≤ (100 : ℝ) ^ 4 := by norm_num
      _ ≤ t ^ 4 := by exact pow_le_pow_left₀ (by norm_num) ht 4
      _ ≤ _ := pow_le_pow_right₀ ht1 (by decide)
  calc
    _ ≤ 4 * (2304 * (M : ℝ) ^ 2 * (3 * t) ^ 4 / (t ^ 30 / 2)) := by gcongr
    _ ≤ _ := by
      change _ ≤ (M : ℝ) ^ 2 / t ^ 16 / 32
      field_simp
      linarith only [hbig]

end
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

open scoped BigOperators Classical
open Filter
noncomputable section

def boxSelection (A U B : ℕ) (S T : Finset GaussianInt) (J : Finset ℕ) (x y : GaussianInt) :=
  (middle A U B x y).filter (fun d => x ∈ S ∧ y ∈ T ∧ d ∈ J)

private def subBlock (S T : Finset GaussianInt) (b : ℕ) (R : Finset ℕ) (x y : GaussianInt) :=
  if x ∈ S ∧ y ∈ T then block b R x y else ∅

private lemma kernel_symm (g : ℕ) (A : Finset ℕ) (x y : ℤ × ℤ) :
    detKernel g A x y = detKernel g A y x := by
  have h : z2Det x y = -z2Det y x := by unfold z2Det; ring
  simp only [detKernel, lineKernel, h, dvd_neg, neg_ne_zero, mul_comm x.1 y.1]

private lemma c8_symm (x y : GaussianInt) : dispC8 x y = dispC8 y x := by
  unfold dispC8
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> first | rfl | ring

private lemma polar_sum {ι : Type} (R : Finset ι) (K : ι → ι → ℝ)
    (hs : ∀ x y, K x y = K y x) (a b : ι → ℝ) :
    (∑ x ∈ R, ∑ y ∈ R, K x y * (a x * b y)) =
      (∑ x ∈ R, ∑ y ∈ R, K x y * ((a x + b x) / 2 * ((a y + b y) / 2))) -
      (∑ x ∈ R, ∑ y ∈ R, K x y * ((a x - b x) / 2 * ((a y - b y) / 2))) := by
  have he : (∑ x ∈ R, ∑ y ∈ R, K x y * (a x * b y)) =
      ∑ x ∈ R, ∑ y ∈ R, K x y * (b x * a y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
      by rw [hs x y, mul_comm (a x)]
  calc
    _ = ((∑ x ∈ R, ∑ y ∈ R, K x y * (a x * b y)) +
        (∑ x ∈ R, ∑ y ∈ R, K x y * (b x * a y))) / 2 := by rw [← he]; ring
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

set_option maxHeartbeats 1000000 in
private lemma subBlock_bound {X z₀ H M g b : ℕ} {α : ℕ → ℝ} {A : Finset ℕ}
    {W : ℝ} (z : ℝ × ℝ) (hb : 1 ≤ b)
    (hA : ∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n)
    (h : ∀ β : GaussianInt → ℝ, (∀ x, |β x| ≤ 1) → |weightedBlock X z₀ H M g α z β A| ≤ W)
    (S T : Finset GaussianInt) :
    |selectedSum X z₀ H M g α z (subBlock S T b A)| ≤ 2 * W := by
  let a (x) := if x ∈ S then twist b x else 0
  let c (x) := if x ∈ T then twist b x else 0
  let K (x y) := factor X z₀ H α z x * factor X z₀ H α z y * dispC8 x y *
    detKernel g A (point x) (point y)
  have hs (x y) : K x y = K y x := by
    unfold K
    rw [c8_symm x y, kernel_symm g A (point x) (point y), mul_comm (factor _ _ _ _ _ x)]
  let R := primaryPrimitiveSet M
  have hx : selectedSum X z₀ H M g α z (subBlock S T b A) =
      ∑ x ∈ R, ∑ y ∈ R, K x y * (a x * c y) := by
    unfold selectedSum
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [K, detKernel, point_det, neg_ne_zero, dvd_neg]
    by_cases hd : detIm x y ≠ 0 ∧ (g : ℤ) ∣ detIm x y
    · by_cases h1 : x ∈ S
      · by_cases h2 : y ∈ T
        · rw [ite_eq_left hd, ite_eq_left hd]
          simp only [subBlock, h1, h2, and_self, ↓reduceIte, block, a, c,
            block_pair hx hy hd.1 hb hA]
          ring
        · simp [hd, subBlock, h2, c]
      · simp [hd, subBlock, h1, a]
    · simp [hd]
  have ha (x) : |a x| ≤ 1 := by unfold a; split; exact twist_le b x; norm_num
  have hc (x) : |c x| ≤ 1 := by unfold c; split; exact twist_le b x; norm_num
  have hq (f : GaussianInt → ℝ) (hf : ∀ x, |f x| ≤ 1) :
      |∑ x ∈ R, ∑ y ∈ R, K x y * (f x * f y)| ≤ W := by
    refine (le_of_eq ?_).trans (h f hf)
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by unfold K; ring
  rw [hx, polar_sum R K hs]
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  refine add_le_add (hq _ ?_) (hq _ ?_)
  · intro x
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_add_le (a x) (c x), ha x, hc x]
  · intro x
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_sub (a x) (c x), ha x, hc x]

private lemma scale_bounds {L D : ℕ} {B : ℝ}
    (hB : 1000000 ≤ B) (hL : B ^ 42 ≤ (L : ℝ)) (hD : B ^ 16 ≤ (D : ℝ)) :
    1 ≤ L ∧ 1 ≤ D ∧ 1 ≤ ⌈B ^ 6⌉₊ ∧ ⌈B ^ 6⌉₊ ≤ 2 * D ∧
    (⌈B ^ 6⌉₊ : ℝ) ≤ B ^ 7 ∧ (⌈B ^ 6⌉₊ : ℝ) ^ 6 ≤ (L : ℝ) := by
  have hb : 1 ≤ B := by linarith
  have hl : 1 ≤ (L : ℝ) := (one_le_pow₀ hb).trans hL
  have hd : 1 ≤ (D : ℝ) := (one_le_pow₀ hb).trans hD
  have h6 : 1 ≤ B ^ 6 := one_le_pow₀ hb
  have hlower := h6.trans (Nat.le_ceil (B ^ 6))
  have hu : (⌈B ^ 6⌉₊ : ℝ) ≤ B ^ 7 := by
    calc
      _ ≤ B ^ 6 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ B ^ 6 * 2 := by linarith
      _ ≤ B ^ 6 * B := by gcongr; linarith
      _ = _ := by ring
  have hupper : (⌈B ^ 6⌉₊ : ℝ) ≤ 2 * (D : ℝ) :=
    hu.trans ((pow_le_pow_right₀ hb (by decide : 7 ≤ 16)).trans (hD.trans (by linarith)))
  refine ⟨by exact_mod_cast hl, by exact_mod_cast hd, by exact_mod_cast hlower,
    by exact_mod_cast hupper, hu, ?_⟩
  calc
    _ ≤ (B ^ 7) ^ 6 := by gcongr
    _ = B ^ 42 := by ring
    _ ≤ _ := hL

private lemma card_dyadic_le {A : Finset ℕ} {D T : ℕ} (h : A ⊆ oddSqfDyadicDiv D T) :
    (A.card : ℝ) ≤ 2 * D := by
  have hs : A ⊆ Finset.Icc 1 (2 * D) := by
    intro n hn
    obtain ⟨hn1, hn2, _⟩ := mem_oddSqf_iff.mp (Finset.mem_filter.mp (h hn)).1
    exact Finset.mem_Icc.mpr ⟨hn1, hn2.trans (Nat.sub_le _ _)⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc] at hc
  exact_mod_cast (show A.card ≤ 2 * D by omega)

private lemma cost_with_diagonal {A : Finset ℕ} {L D T : ℕ} {B P : ℝ}
    (hB : 1000000 ≤ B) (hL : 1 ≤ L) (hDB : (D : ℝ) * B ^ 6 ≤ (L : ℝ))
    (hA : A ⊆ oddSqfDyadicDiv D T) (hP : P ≤ (L : ℝ) ^ 2 / B ^ 4) :
    P * (boxPrimOdd L).card + 2 * ((boxPrimOdd L).card : ℝ) * A.card ≤ (L : ℝ) ^ 4 / B ^ 3 := by
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hl0 : 0 < (L : ℝ) := by linarith
  have ha : (A.card : ℝ) ≤ 2 * (L : ℝ) ^ 2 / B ^ 4 := by
    refine (card_dyadic_le hA).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 2 * ((D : ℝ) * B ^ 4) := by ring
      _ ≤ 2 * ((D : ℝ) * B ^ 6) := by gcongr; norm_num
      _ ≤ 2 * (L : ℝ) := by gcongr
      _ ≤ _ := by nlinarith
  have hc := card_boxPrimOdd_le hL
  calc
    _ ≤ (L : ℝ) ^ 2 / B ^ 4 * (9 * (L : ℝ) ^ 2) +
        2 * (9 * (L : ℝ) ^ 2) * (2 * (L : ℝ) ^ 2 / B ^ 4) :=
      (add_le_add (mul_le_mul hP hc (by positivity) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) ha (by positivity) (by positivity)))
    _ ≤ _ := by field_simp; linarith only [hB]

private lemma power_at_top {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ r :=
  ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

private lemma dyadic_cover {D N b T : ℕ} {A : Finset ℕ}
    (hD : 1 ≤ D) (hDN : D ≤ N)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * N → n.divisors.card ≤ T)
    (hA : ∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n)
    (hdy : ∀ n ∈ A, D ≤ n ∧ n < 2 * D) : A ⊆ oddSqfDyadicDiv D T := by
  intro n hn
  obtain ⟨ho, hs, _⟩ := hA n hn
  obtain ⟨hlo, hhi⟩ := hdy n hn
  exact Finset.mem_filter.mpr ⟨mem_oddSqf_iff.mpr ⟨hD.trans hlo, by omega,
    (Nat.odd_mul.mp ho).2, (Nat.squarefree_mul_iff.mp hs).2.2⟩, hlo,
      hdiv n (hD.trans hlo) (by omega)⟩

private lemma sub_energy_bound {X z₀ H M g L D T b : ℕ} {A : Finset ℕ}
    {α : ℕ → ℝ} {B P : ℝ} (hX : 100000 ≤ X) (hα : TypeIIAlphaSpec X M α)
    (hL : Nat.sqrt (2 * M) ≤ L) (z : ℝ × ℝ) (hb : 1 ≤ b)
    (hA : ∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n)
    (hm : A ⊆ oddSqfDyadicDiv D T)
    (hB : 1000000 ≤ B) (hl : 1 ≤ L) (hDB : (D : ℝ) * B ^ 6 ≤ (L : ℝ))
    (hP : P ≤ (L : ℝ) ^ 2 / B ^ 4)
    (he : ∀ β : ℤ × ℤ → ℂ, (∀ x, ‖β x‖ ≤ 1) →
      jacobiLineEnergy (oddSqfDyadicDiv D T) (boxPrimOdd L) β ≤ P * (boxPrimOdd L).card) :
    ∀ S T : Finset GaussianInt, |selectedSum X z₀ H M g α z (subBlock S T b A)| ≤
      2 * (z8EvenOdd.card * ((L : ℝ) ^ 4 / B ^ 3) / (boxP1 X : ℝ) ^ 2) := by
  intro S T'
  refine subBlock_bound z hb hA ?_ S T'
  intro β hβ
  have hh : ∀ β : ℤ × ℤ → ℂ, (∀ x, ‖β x‖ ≤ 1) →
      jacobiLineEnergy A (boxPrimOdd L) β ≤ P * (boxPrimOdd L).card := by
    intro β hβ
    refine le_trans ?_ (he β hβ)
    exact Finset.sum_le_sum_of_subset_of_nonneg hm fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (weighted_bound hX hα hL (det_bound (fun _ h =>
    (mem_oddSqf_iff.mp (Finset.mem_filter.mp (hm h)).1).1) hh g) z β hβ).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cost_with_diagonal hB hl hDB hm hP) (by positivity)) (sq_nonneg _)

private lemma rpow_pow_eq {X : ℝ} (hX : 0 ≤ X) (r : ℝ) (k : ℕ) :
    (X ^ r) ^ k = X ^ (r * (k : ℝ)) := by
  rw [Real.rpow_mul hX, Real.rpow_natCast]

/-- No exceptional moduli are removed from the block, including at the lower end. -/
private theorem eventually_sub_pv :
    ∀ᶠ D : ℕ in atTop, ∀ {X z₀ H M g L b : ℕ} {A : Finset ℕ} {α : ℕ → ℝ},
    (D : ℝ) ^ 4 ≤ L → 100000 ≤ X → TypeIIAlphaSpec X M α → Nat.sqrt (2 * M) ≤ L →
    ∀ z : ℝ × ℝ, 1 ≤ b → (∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
    (∀ n ∈ A, D ≤ n ∧ n < 2 * D) →
    ∀ S T : Finset GaussianInt, |selectedSum X z₀ H M g α z (subBlock S T b A)| ≤
      2 * (z8EvenOdd.card * ((L : ℝ) ^ 4 / (D : ℝ) ^ ((3 : ℝ) / 16)) / (boxP1 X : ℝ) ^ 2) := by
  filter_upwards [eventually_ge_atTop 1,
    power_at_top (by norm_num : (0 : ℝ) < 1 / 16) 1000000,
    eventually_divisor_cover (by norm_num : (0 : ℝ) < 1 / 16)] with D hd hB hdiv
  intro X z₀ H M g L b A α hDL hX hα hL z hb hA hdy
  let B := (D : ℝ) ^ ((1 : ℝ) / 16)
  have hb1 : 1 ≤ B := by change 1000000 ≤ B at hB; linarith
  have hd1 : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have h16 : B ^ 16 = (D : ℝ) := by
    unfold B
    rw [rpow_pow_eq (by positivity)]
    norm_num
  have h3 : B ^ 3 = (D : ℝ) ^ ((3 : ℝ) / 16) := by
    unfold B
    rw [rpow_pow_eq (by positivity)]
    norm_num
  have h42 : B ^ 42 ≤ (L : ℝ) := by
    refine (pow_le_pow_right₀ hb1 (by decide : 42 ≤ 64)).trans ?_
    rw [show B ^ 64 = (B ^ 16) ^ 4 by ring, h16]
    exact hDL
  obtain ⟨hl, _, hd₀, hd₀', _, _⟩ := scale_bounds hB h42 h16.le
  have hdb : (D : ℝ) * B ^ 6 ≤ (L : ℝ) := by
    have h6d := (pow_le_pow_right₀ hb1 (by decide : 6 ≤ 16)).trans h16.le
    calc
      _ ≤ (D : ℝ) * D := by gcongr
      _ = (D : ℝ) ^ 2 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hd1 (by decide : 2 ≤ 4)).trans hDL
  rw [← h3]
  exact sub_energy_bound hX hα hL z hb hA (dyadic_cover hd le_rfl hdiv hA hdy)
    hB hl hdb (pvPrice_le hB hDL h16.le (Nat.floor_le (by positivity)))
      (pv_energy hd hd₀ hd₀')

private lemma subBlock_method {L X z₀ H M g : ℕ} (v : Block L)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hu : JacobiSeamData.Uniform C ε)
    {α : ℕ → ℝ} (hX : 100000 ≤ X) (hα : TypeIIAlphaSpec X M α)
    (hl : Nat.sqrt (2 * M) ≤ L) (z : ℝ × ℝ) (S T : Finset GaussianInt) :
    |selectedSum X z₀ H M g α z (subBlock S T v.b v.A)| ≤
      2 * (z8EvenOdd.card * v.cost C ε / (boxP1 X : ℝ) ^ 2) := by
  have h := v.method.energy hC hε hu v.hmod
  refine subBlock_bound z v.hb v.hA ?_ S T
  exact weighted_bound hX hα hl (det_bound (fun _ hd =>
    (mem_oddSqf_iff.mp (Finset.mem_filter.mp (v.hmod hd)).1).1) h g) z

private lemma eventually_sub_power :
    ∀ᶠ L : ℕ in atTop, ∀ {X z₀ H M g D b : ℕ} {A : Finset ℕ} {α : ℕ → ℝ},
    (L : ℝ) ≤ (D : ℝ) ^ 4 → (D : ℝ) ≤ (L : ℝ) ^ ((101 : ℝ) / 100) →
    100000 ≤ X → TypeIIAlphaSpec X M α → Nat.sqrt (2 * M) ≤ L →
    ∀ z : ℝ × ℝ, 1 ≤ b → (∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
    (∀ n ∈ A, D ≤ n ∧ n < 2 * D) → ∀ S T : Finset GaussianInt,
    |selectedSum X z₀ H M g α z (subBlock S T b A)| ≤
      2 * (z8EvenOdd.card * ((L : ℝ) ^ 4 / (L : ℝ) ^ ((1 : ℝ) / 2000)) /
        (boxP1 X : ℝ) ^ 2) := by
  have hε : (0 : ℝ) < 1 / 1000000 := by norm_num
  obtain ⟨C,hC,hu⟩ := heath_brown_quad_large_sieve_uniform_box hε
  filter_upwards [eventually_ge_atTop 1, eventually_lattice_block hC hε le_rfl,
    eventually_direct_block (by norm_num : (0 : ℝ) < 1 / 1000) le_rfl hC hε (by norm_num)]
    with L hl hlat hdir
  intro X z₀ H M g D b A α hlo hhi hX hα hL z hb hA hdy S T
  have hl1 : 1 ≤ (L : ℝ) := by exact_mod_cast hl
  have hv : ∃ v : Block L, v.b = b ∧ v.A = A ∧ v.D = D ∧
      v.cost C (1 / 1000000) ≤ (L : ℝ) ^ 4 / (L : ℝ) ^ ((1 : ℝ) / 2000) := by
    by_cases h : (L : ℝ) ^ ((99 : ℝ) / 100) ≤ D
    · exact hlat h hhi hb hA hdy
    have hld : (L : ℝ) ^ (16 * ((1 : ℝ) / 1000)) ≤ D := by
      calc
        _ ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
        _ ≤ ((D : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hlo (by norm_num)
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (D : ℝ))]
          norm_num
    obtain ⟨v,hv,ha,hd,hc⟩ := hdir hld ((le_of_not_ge h).trans
      (Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num))) hb hA hdy
    exact ⟨v,hv,ha,hd,hc.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)))⟩
  obtain ⟨v,hv,ha,_,hc⟩ := hv
  rw [← hv, ← ha]
  refine (subBlock_method v hC hε hu hX hα hL z S T).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _)) (by norm_num)

private def restrictModuli (A U b D : ℕ) (J : Finset ℕ) :=
  (moduli A U b D).filter fun n => b * n ∈ J

private lemma restrict_mem {A U B b j d : ℕ} (hb : b ≤ B) {x y : GaussianInt}
    (S T : Finset GaussianInt) (J : Finset ℕ) :
    d ∈ subBlock S T b (restrictModuli A U b (2 ^ j) J) x y ↔
      d ∈ boxSelection A U B S T J x y ∧ (part x d, Nat.log 2 (d / part x d)) = (b,j) := by
  by_cases h : x ∈ S ∧ y ∈ T
  · rw [subBlock, ite_eq_left h, boxSelection, Finset.mem_filter]
    have hm := mem_fiber_iff (A := A) (U := U) (j := j) (d := d) (x := x) (y := y) hb
    have hc : d ∈ block b (restrictModuli A U b (2 ^ j) J) x y ↔
        d ∈ block b (moduli A U b (2 ^ j)) x y ∧ d ∈ J := by
      simp only [block, blockDivisors, restrictModuli, Finset.mem_filter]
      by_cases he : part x d = b
      · have hv : b ∣ d := by rw [← he]; exact Nat.gcd_dvd_left _ _
        rw [Nat.mul_div_cancel' hv]
        tauto
      · tauto
    rw [hc, hm]
    tauto
  · simp only [subBlock, ite_eq_right h, Finset.notMem_empty, boxSelection, Finset.mem_filter]
    tauto

private lemma box_sum (X z₀ H M g A U B : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ)
    (S T : Finset GaussianInt) (J : Finset ℕ) :
    selectedSum X z₀ H M g α z (boxSelection A U B S T J) =
    ∑ i ∈ indices U B,
      selectedSum X z₀ H M g α z (subBlock S T i.1 (restrictModuli A U i.1 (2 ^ i.2) J)) := by
  unfold selectedSum
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  let f (d : ℕ) := (part x d, Nat.log 2 (d / part x d))
  have hf : ∀ d ∈ boxSelection A U B S T J x y, f d ∈ indices U B := by
    intro d hd
    obtain ⟨hs, hb⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
    obtain ⟨_, ha, hu⟩ := Finset.mem_filter.mp hs
    have hp : 0 < part x d := Nat.gcd_pos_of_pos_left _ (by omega)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp, hb⟩, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) ((Nat.div_le_self d (part x d)).trans hu)))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  rw [Finset.mem_filter]
  exact (restrict_mem (Finset.mem_Icc.mp (Finset.mem_product.mp hi).1).2 S T J).symm

private lemma box_bound {X z₀ H M g A U B : ℕ} {α : ℕ → ℝ} {z : ℝ × ℝ} {R : ℝ}
    (S T : Finset GaussianInt) (J : Finset ℕ) (hR : 0 ≤ R)
    (h : ∀ b D : ℕ, 1 ≤ b → b ≤ B → 1 ≤ D → A < B * (2 * D) → D ≤ U →
      ∀ A₁ : Finset ℕ, (∀ n ∈ A₁, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
        (∀ n ∈ A₁, D ≤ n ∧ n < 2 * D) →
        |selectedSum X z₀ H M g α z (subBlock S T b A₁)| ≤ R) :
    |selectedSum X z₀ H M g α z (boxSelection A U B S T J)| ≤ (B : ℝ) * (Nat.log 2 U + 1 : ℕ) * R := by
  rw [box_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht : ((indices U B).card : ℝ) = (B : ℝ) * (Nat.log 2 U + 1 : ℕ) := by
    simp [indices, Nat.card_Icc]
  rw [← ht, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ⟨b, j⟩ hi => ?_
  obtain ⟨hb, hb'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hi).1
  dsimp only
  by_cases hh : (restrictModuli A U b (2 ^ j) J).Nonempty
  · obtain ⟨n, hn⟩ := hh
    obtain ⟨hmem, ha, hu, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    have hdn := Finset.mem_Ico.mp hmem
    exact h b (2 ^ j) hb hb' (Nat.one_le_pow _ _ (by decide))
      (ha.trans_le (Nat.mul_le_mul hb' hdn.2.le))
      (hdn.1.trans ((Nat.le_mul_of_pos_left n hb).trans hu)) _
      (fun _ hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2.2)
      (fun _ hm => Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh]
    simpa [selectedSum, subBlock, block, blockDivisors] using hR


private lemma mesh_floor_product_bound {t : ℝ} {A B D : ℕ} (ht : 0 ≤ t)
    (ha : ⌊t⌋₊ ≤ A) (h : A < B * (2 * D)) : t < (B : ℝ) * (2 * D) := by
  have hh := (Nat.floor_lt ht).mp (ha.trans_lt h)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hh
  exact hh

private lemma mesh_lower_dyadic {X A D B k : ℕ}
    (ht : 1 ≤ Real.log X) (hk : 19030 ≤ k) (ha : ⌊(Real.log X) ^ k⌋₊ ≤ A)
    (hb : B ≤ ⌊(Real.log X) ^ 30⌋₊) (h : A < B * (2 * D)) :
    (Real.log X) ^ 19000 ≤ 2 * (D : ℝ) := by
  have ht0 : 0 < Real.log X := by linarith
  have hh := mesh_floor_product_bound (pow_nonneg ht0.le k) ha h
  have hB : (B : ℝ) ≤ (Real.log X) ^ 30 :=
    (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  apply le_of_mul_le_mul_left _ (pow_pos ht0 30)
  calc
    _ = (Real.log X) ^ 19030 := by rw [← pow_add]
    _ ≤ (Real.log X) ^ k := pow_le_pow_right₀ ht hk
    _ ≤ (B : ℝ) * (2 * D) := hh.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)

private lemma mesh_dyadic_count {U X : ℕ} (hx : 1 ≤ X)
    (hlog : 2 / Real.log 2 + 1 ≤ Real.log X) (hu : (U : ℝ) ≤ (X : ℝ) ^ 2) :
    ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ (Real.log X) ^ 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 1 ≤ Real.log X := by linarith [show 0 < 2 / Real.log 2 by positivity]
  have ht0 : 0 < Real.log X := by linarith
  have hx0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh : (2 : ℝ) ^ Nat.log 2 U ≤ (X : ℝ) ^ 2 := by
    rcases eq_or_ne U 0 with rfl | h
    · simpa using one_le_pow₀ (show 1 ≤ (X : ℝ) by exact_mod_cast hx) (n := 2)
    · exact (show (2 : ℝ) ^ Nat.log 2 U ≤ U by exact_mod_cast Nat.pow_log_le_self 2 h).trans hu
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl ⊢
  have he : (Nat.log 2 U : ℝ) ≤ 2 / Real.log 2 * Real.log X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    exact hl
  calc
    _ ≤ (2 / Real.log 2 + 1) * Real.log X := by linarith only [he, ht]
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hlog ht0.le

private lemma mesh_side_length_bounds {X M L U : ℕ} {δ : ℝ}
    (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hM : M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊)
    (hL : L = Nat.sqrt (2 * M)) (hl : 1 ≤ (L : ℝ))
    (hU : (U : ℝ) ≤ (L : ℝ) ^ ((101 : ℝ) / 100)) :
    (U : ℝ) ≤ (X : ℝ) ^ 2 ∧ (L : ℝ) ^ 4 ≤ 4 * (M : ℝ) ^ 2 := by
  have hx2 : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hmx : (M : ℝ) ≤ X := by
    calc
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := (Nat.cast_le.mpr hM).trans (Nat.floor_le (by positivity))
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_one _
  have hs : (L : ℝ) ^ 2 ≤ 2 * M := by
    rw [hL, sq]
    exact_mod_cast Nat.sqrt_le (2 * M)
  constructor
  · calc
      _ ≤ (L : ℝ) ^ ((101 : ℝ) / 100) := hU
      _ ≤ (L : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      _ = (L : ℝ) ^ 2 := by norm_num
      _ ≤ 2 * M := hs
      _ ≤ _ := by nlinarith
  · calc
      _ = ((L : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (M : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring

private lemma log_middle {X D : ℕ} (hlog : 2 ≤ Real.log X)
    (hD : (Real.log X) ^ 19000 ≤ 2 * (D : ℝ)) :
    Real.log X ≤ (D : ℝ) ∧ (Real.log X) ^ 3300 ≤ (D : ℝ) ^ ((3 : ℝ) / 16) := by
  have h1 : 1 ≤ Real.log X := by linarith
  have hu : (Real.log X) ^ 17600 ≤ (D : ℝ) := by
    have hh : 2 * (Real.log X) ^ 17600 ≤ 2 * (D : ℝ) := by
      calc
        _ ≤ (Real.log X) ^ 1400 * (Real.log X) ^ 17600 := by
          exact mul_le_mul_of_nonneg_right (hlog.trans (le_self_pow₀ h1 (by decide)))
            (by positivity)
        _ = (Real.log X) ^ 19000 := by rw [← pow_add]
        _ ≤ _ := hD
    linarith
  refine ⟨(le_self_pow₀ h1 (by decide)).trans hu, ?_⟩
  calc
    _ = ((Real.log X) ^ 17600) ^ ((3 : ℝ) / 16) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast_mul (by positivity : 0 ≤ Real.log X)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hu (by norm_num)

private lemma box_arithmetic {X B U L M : ℕ}
    (ht : 1 ≤ Real.log X) (hc : 8 * (z8EvenOdd.card : ℝ) ≤ Real.log X)
    (hB : B ≤ ⌊(Real.log X) ^ 30⌋₊)
    (hu : ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ (Real.log X) ^ 2)
    (hl : (L : ℝ) ^ 4 ≤ 4 * (M : ℝ) ^ 2) :
    (B : ℝ) * (Nat.log 2 U + 1 : ℕ) *
      (2 * (z8EvenOdd.card * ((L : ℝ) ^ 4 / (Real.log X) ^ 3300) / (boxP1 X : ℝ) ^ 2)) ≤
      ((M : ℝ) ^ 2 / (Real.log X) ^ 3000) / (boxP1 X : ℝ) ^ 2 := by
  let t := Real.log X
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hb : (B : ℝ) ≤ t ^ 30 := (Nat.cast_le.mpr hB).trans (Nat.floor_le (by positivity))
  have hcard : (z8EvenOdd.card : ℝ) ≤ t / 8 := by unfold t; linarith
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ t ^ 30 * t ^ 2 * (2 * (t / 8 * (4 * (M : ℝ) ^ 2 / t ^ 3300))) := by gcongr
    _ = (M : ℝ) ^ 2 / t ^ 3267 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ ht (by decide : 3000 ≤ 3267))

set_option maxHeartbeats 2000000 in
/-- Uniform in the two sets of Gaussian points and the selected divisors. -/
theorem eventually_overlap_box {k : ℕ} (hk : 20000 ≤ k) :
    ∀ᶠ X : ℕ in atTop, ∀ {z₀ H M g A U B : ℕ} {α : ℕ → ℝ} {δ : ℝ},
      0 ≤ δ → ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
      M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ → TypeIIAlphaSpec X M α →
      ⌊(Real.log X) ^ k⌋₊ ≤ A →
      (U : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) ^ ((101 : ℝ) / 100) →
      B ≤ ⌊(Real.log X) ^ 30⌋₊ → ∀ (z : ℝ × ℝ) (S T : Finset GaussianInt) (J : Finset ℕ),
      |selectedSum X z₀ H M g α z (boxSelection A U B S T J)| ≤
        ((M : ℝ) ^ 2 / (Real.log X) ^ 3000) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨L₀, hpower⟩ := eventually_atTop.1 eventually_sub_power
  obtain ⟨D₀, hpv⟩ := eventually_atTop.1 eventually_sub_pv
  obtain ⟨X₀, hX₀, hpow⟩ := eventually_mul_log_add_one_pow_le_rpow 1 3300
    (by norm_num : 0 < (1 : ℝ) / 10 * (1 / 2000))
  have hloglim : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop X₀, eventually_side_lower,
    power_at_top (by norm_num : (0 : ℝ) < 1 / 10) (L₀ : ℝ),
    hloglim.eventually (eventually_ge_atTop (max 2 (D₀ : ℝ))),
    hloglim.eventually (eventually_ge_atTop (2 / Real.log 2 + 1)),
    hloglim.eventually (eventually_ge_atTop (8 * (z8EvenOdd.card : ℝ)))]
    with X hx hside hlow htmax ht' hc
  intro z₀ H M g A U B α δ hδ hM hM' hα hA hU hB z S T J
  let L := Nat.sqrt (2 * M)
  have hX := hX₀.trans hx
  have hside' : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ L := hside hδ hM le_rfl
  have hL : L₀ ≤ L := by exact_mod_cast hlow.trans hside'
  have hl1 : 1 ≤ (L : ℝ) := (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega))
    (by norm_num : (0 : ℝ) ≤ 1 / 10)).trans hside'
  have ht2 : 2 ≤ Real.log X := (le_max_left _ _).trans htmax
  have ht : 1 ≤ Real.log X := by linarith
  have hlog : 0 < Real.log X := by linarith
  obtain ⟨hu, hl⟩ := mesh_side_length_bounds (show 2 ≤ X by omega) hδ hM' rfl hl1 hU
  have hn := mesh_dyadic_count (show 1 ≤ X by omega) ht' hu
  refine le_trans ?_ (box_arithmetic ht hc hB hn hl)
  apply box_bound S T J (by positivity)
  intro b D hb _ _ hdb hdu R hR hdy
  have hlo := mesh_lower_dyadic ht (le_trans (by decide : 19030 ≤ 20000) hk) hA hB hdb
  obtain ⟨hd, hpd⟩ := log_middle ht2 hlo
  have hd₀ : D₀ ≤ D := by exact_mod_cast ((le_max_right _ _).trans htmax).trans hd
  by_cases hs : (D : ℝ) ^ 4 ≤ L
  · refine (hpv D hd₀ hs hX hα (le_refl L) z hb hR hdy S T).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hpd) (by positivity))
      (sq_nonneg _)) (by norm_num)
  have hhi : (D : ℝ) ≤ (L : ℝ) ^ ((101 : ℝ) / 100) := (Nat.cast_le.mpr hdu).trans hU
  have hpl : (Real.log X) ^ 3300 ≤ (L : ℝ) ^ ((1 : ℝ) / 2000) := by
    calc
      _ ≤ 1 * (Real.log X + 1) ^ 3300 := by rw [one_mul]; gcongr; linarith
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10 * (1 / 2000)) := hpow X hx
      _ = ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / 2000) := Real.rpow_mul (by positivity) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hside' (by norm_num)
  refine (hpower L hL (le_of_not_ge hs) hhi hX hα (le_refl L) z hb hR hdy S T).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hpl) (by positivity))
    (sq_nonneg _)) (by norm_num)

end
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

open scoped BigOperators Classical
open Filter

def bandBoundary (M T E R : ℕ) (x y : GaussianInt) (d : ℕ) : Prop :=
  2 ^ E ∣ (detIm x y).natAbs ∨ ∃ e : ℕ, e < E ∧
    |((detIm x y).natAbs : ℝ) - ((2 ^ e * d * R : ℕ) : ℝ)| ≤ 100 * (M : ℝ) / T

private noncomputable def bandRadius (M T d : ℕ) :=
  ⌊100 * (M : ℝ) / T / d⌋₊

private def bandFiber (M : ℕ) (x : GaussianInt) (m : ℕ) :=
  (primaryPrimitiveSet M).filter (fun y => (detIm x y).natAbs = m)

private noncomputable def bandRow (M T R e d : ℕ) (x : GaussianInt) :=
  let r := bandRadius M T d
  let c := 2 ^ e * R
  ((Finset.Icc (c - r) (c + r)).biUnion (fun n => bandFiber M x (d * n))) ∪
    ((Finset.Icc 0 r).biUnion (fun n => bandFiber M x (2 ^ e * (d * n))))

private noncomputable def bandAll (M T E R d : ℕ) (x : GaussianInt) :=
  (Finset.range E).biUnion fun e => bandRow M T R e d x

private lemma bandRowCard {M : ℕ} (hM : 1 ≤ M) {x : GaussianInt}
    (hx : x ∈ primaryPrimitiveSet M) (T R e d : ℕ) :
    (bandRow M T R e d x).card ≤ 54 * bandRadius M T d + 36 := by
  let r := bandRadius M T d
  let c := 2 ^ e * R
  have h (S : Finset ℕ) (f : ℕ → ℕ) :
      (S.biUnion fun n => bandFiber M x (f n)).card ≤ S.card * 18 := by
    refine Finset.card_biUnion_le.trans ?_
    exact (Finset.sum_le_sum (g := fun _ => 18)
      (fun n _ => card_w2_of_detIm_eq_le (m := f n) hM hx)).trans_eq (by simp)
  refine (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (h (Finset.Icc (c-r) (c+r)) (fun n => d * n))
      (h (Finset.Icc 0 r) (fun n => 2 ^ e * (d * n)))).trans ?_)
  rw [Nat.card_Icc, Nat.card_Icc]
  change _ ≤ 54 * r + 36
  omega

private lemma bandAllCard {M : ℕ} (hM : 1 ≤ M) {x : GaussianInt}
    (hx : x ∈ primaryPrimitiveSet M) (T E R d : ℕ) :
    ((bandAll M T E R d x).card : ℝ) ≤
      E * (54 * (100 * (M : ℝ) / T) * (d : ℝ)⁻¹ + 36) := by
  have h : (bandAll M T E R d x).card ≤ E * (54 * bandRadius M T d + 36) := by
    refine Finset.card_biUnion_le.trans ?_
    exact (Finset.sum_le_sum (fun e _ => bandRowCard hM hx T R e d)).trans_eq (by simp)
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast
  have hr : (bandRadius M T d : ℝ) ≤ 100 * (M : ℝ) / T / d := Nat.floor_le (by positivity)
  rw [mul_assoc (54 : ℝ), ← div_eq_mul_inv]
  gcongr

private lemma bandInterval {M T d n c : ℕ} (hd : 0 < d)
    (h : |((d * n : ℕ) : ℝ) - ((d * c : ℕ) : ℝ)| ≤ 100 * (M : ℝ) / T) :
    n ∈ Finset.Icc (c - bandRadius M T d) (c + bandRadius M T d) := by
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast at h
  rw [← mul_sub, abs_mul, abs_of_pos hpos, mul_comm, ← le_div_iff₀ hpos] at h
  rw [Finset.mem_Icc]
  rcases le_total n c with hn | hn
  · have hv : c - n ≤ bandRadius M T d := by
      apply Nat.le_floor
      rw [Nat.cast_sub hn]
      rw [← neg_sub]
      exact (neg_le_abs _).trans h
    omega
  · have hv : n - c ≤ bandRadius M T d := by
      apply Nat.le_floor
      rw [Nat.cast_sub hn]
      exact (le_abs_self _).trans h
    omega

private lemma bandAllMem {M T E R A d : ℕ} {x y : GaussianInt}
    (hy : y ∈ primaryPrimitiveSet M) (hT : 1 ≤ T)
    (har : A * R * T ≤ M) (hd : d ∈ admissible x y)
    (hb : bandBoundary M T E R x y d ∨ (d ≤ A ∧ oddPart x y < d * R))
    (hlo : ¬ 2 ^ E ∣ (detIm x y).natAbs) :
    y ∈ bandAll M T E R d x := by
  have hdv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hd' := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hodd : oddPart x y ∣ (detIm x y).natAbs := Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ 2)
  apply Finset.mem_biUnion.mpr
  rcases hb with (hh | ⟨e,he,h⟩) | ⟨hda,ho⟩
  · exact (hlo hh).elim
  · obtain ⟨n, hn⟩ := hdv.trans hodd
    rw [hn, show 2 ^ e * d * R = d * (2 ^ e * R) by ring] at h
    exact ⟨e, Finset.mem_range.mpr he, Finset.mem_union.mpr (Or.inl
      (Finset.mem_biUnion.mpr ⟨n, bandInterval hd' h, Finset.mem_filter.mpr ⟨hy, hn⟩⟩))⟩
  · let e := (detIm x y).natAbs.factorization 2
    have he : e < E := lt_of_not_ge (fun h => hlo ((pow_dvd_pow 2 h).trans (Nat.ordProj_dvd _ 2)))
    obtain ⟨n, hn⟩ := hdv
    have hno : d * n * T ≤ M := by
      rw [← hn]
      exact (Nat.mul_le_mul_right T (ho.le.trans (Nat.mul_le_mul_right R hda))).trans har
    have hnr : n ≤ bandRadius M T d := by
      apply Nat.le_floor
      rw [le_div_iff₀ (Nat.cast_pos.mpr hd'), le_div_iff₀ (Nat.cast_pos.mpr hT), mul_comm (n : ℝ)]
      exact_mod_cast hno.trans (by omega : M ≤ 100 * M)
    have heq : (detIm x y).natAbs = 2 ^ e * (d * n) := by
      rw [← hn]
      exact (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
    exact ⟨e, Finset.mem_range.mpr he, Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hnr⟩, Finset.mem_filter.mpr ⟨hy, heq⟩⟩))⟩


private lemma bandRowTotal {M : ℕ} (hM : 1 ≤ M) {x : GaussianInt}
    (hx : x ∈ primaryPrimitiveSet M) (T E R U : ℕ) :
    (∑ y ∈ primaryPrimitiveSet M, ∑ d ∈ Finset.Icc 1 U,
      if y ∈ bandAll M T E R d x then (1 : ℝ) else 0) ≤
      E * (54 * (100 * (M : ℝ) / T) * (1 + Real.log U) + 36 * U) := by
  have hh : (∑ d ∈ Finset.Icc 1 U, (d : ℝ)⁻¹) ≤ 1 + Real.log U := by
    have h := harmonic_le_one_add_log U
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 U,
        E * (54 * (100 * (M : ℝ) / T) * (d : ℝ)⁻¹ + 36) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine le_trans ?_ (bandAllCard hM hx T E R d)
      exact Nat.cast_le.mpr (Finset.card_le_card fun y hy => (Finset.mem_filter.mp hy).2)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm (U : ℝ)]
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hh (by positivity)) _) (by positivity)

private lemma bandSelectPoint {M T E R U A : ℕ} {x y : GaussianInt}
    (hy : y ∈ primaryPrimitiveSet M) (hdet : detIm x y ≠ 0)
    (hT : 1 ≤ T) (hTE : T ≤ 2 ^ E) (har : A * R * T ≤ M)
    (s : Finset ℕ) (hs : ∀ d ∈ s, d ∈ admissible x y ∧ d ≤ U ∧
      (bandBoundary M T E R x y d ∨ (d ≤ A ∧ oddPart x y < d * R))) :
    (s.card : ℝ) ≤
      (if detIm x y ≠ 0 ∧ T / 2 < 2 ^ ((detIm x y).natAbs.factorization 2) then
        ((oddPart x y).divisors.card : ℝ) else 0) +
      ∑ d ∈ Finset.Icc 1 U, if y ∈ bandAll M T E R d x then (1 : ℝ) else 0
    := by
  by_cases h : T / 2 < 2 ^ ((detIm x y).natAbs.factorization 2)
  · rw [ite_eq_left ⟨hdet, h⟩]
    exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (Finset.card_le_card fun d hd =>
      (Finset.mem_filter.mp (hs d hd).1).1)) (Finset.sum_nonneg fun d _ => by split <;> norm_num)
  · rw [ite_eq_right (fun hv => h hv.2), zero_add, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro d hd
    obtain ⟨had,hu,hb⟩ := hs d hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors
      (Finset.mem_filter.mp had).1, hu⟩, bandAllMem hy hT har had hb ?_⟩
    intro hv
    have he := (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hdet)).mp hv
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) he
    omega


private noncomputable def bandCost (M T E U : ℕ) : ℝ :=
  1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / ((T / 2 : ℕ) : ℝ) +
    16 * M * (E * (54 * (100 * (M : ℝ) / T) * (1 + Real.log U) + 36 * U))

set_option maxHeartbeats 1000000 in
private theorem bandSum {X z₀ H M g A U T E R : ℕ} {α : ℕ → ℝ}
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α)
    (hT : 2 ≤ T) (hTE : T ≤ 2 ^ E) (har : A * R * T ≤ M)
    (z : ℝ × ℝ) (s : GaussianInt → GaussianInt → Finset ℕ)
    (hs : ∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M, ∀ d ∈ s x y,
      d ∈ admissible x y ∧ d ≤ U ∧
      (bandBoundary M T E R x y d ∨ (d ≤ A ∧ oddPart x y < d * R))) :
    |selectedSum X z₀ H M g α z s| * (boxP1 X : ℝ) ^ 2 ≤ 4 * bandCost M T E U := by
  have hp : (0 : ℝ) < boxP1 X := by
    exact_mod_cast (show 0 < boxP1 X by have := (box_params_ge hX).1; omega)
  let f (x y : GaussianInt) : ℝ := if detIm x y ≠ 0 ∧
      T / 2 < 2 ^ ((detIm x y).natAbs.factorization 2) then
      ((oddPart x y).divisors.card : ℝ) else 0
  let q (x y : GaussianInt) : ℝ := ∑ d ∈ Finset.Icc 1 U,
    if y ∈ bandAll M T E R d x then (1 : ℝ) else 0
  have hf : (∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M, f x y) ≤
      1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / ((T / 2 : ℕ) : ℝ) := by
    simpa only [Finset.sum_filter, f, oddPart] using
      sum_pairs_two_pow_detIm_tau_le hM (by omega : 1 ≤ T / 2)
  have hq : (∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M, q x y) ≤
      16 * M * (E * (54 * (100 * (M : ℝ) / T) * (1 + Real.log U) + 36 * U)) := by
    refine (Finset.sum_le_sum (fun x hx => bandRowTotal hM hx T E R U)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hu : 0 ≤ Real.log U := by
      rcases U.eq_zero_or_pos with h|h
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast h)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM)
      (by positivity)
  have htot : (∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M, (f x y + q x y)) ≤
      bandCost M T E U := by
    simp only [Finset.sum_add_distrib]
    exact add_le_add hf hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htot (by norm_num : (0:ℝ) ≤ 4))
  unfold selectedSum
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.sum_filter]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  split
  · rename_i h
    have hsum : |∑ d ∈ s x y, (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ)| ≤
        f x y + q x y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d ∈ s x y, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
          rcases jacobiSym.trichotomy (canonicalLam2 x y : ℤ) d with e | e | e <;> rw [e] <;> norm_num
        _ = ((s x y).card : ℝ) := by simp
        _ ≤ _ := bandSelectPoint hy h.1 (by omega : 1 ≤ T) hTE har (s x y) (hs x hx y hy)
    have hc := dispC8_le_four (mem_primaryPrimitiveSet_iff.mp hx).2.2.1
      (mem_primaryPrimitiveSet_iff.mp hy).2.2.1
    have hxy := mul_le_mul (factor_le (z₀ := z₀) (H := H) hX hα z x)
      (factor_le (z₀ := z₀) (H := H) hX hα z y) (abs_nonneg _) zero_le_one
    have hh := mul_le_mul hxy (mul_le_mul hc hsum (abs_nonneg _) (by norm_num))
      (mul_nonneg (dispC8_nonneg _ _) (abs_nonneg _)) (by norm_num)
    simp only [abs_mul, abs_of_pos hp, one_mul] at hh
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (dispC8_nonneg _ _)]
    exact le_trans (le_of_eq (by ring)) hh
  · have hf' : 0 ≤ f x y := by unfold f; split <;> positivity
    have hq' : 0 ≤ q x y := Finset.sum_nonneg fun d _ => by split <;> norm_num
    rw [abs_zero, zero_mul]
    positivity


private lemma bandEventually :
    ∀ᶠ X : ℕ in atTop, 100000 ≤ X ∧ 10 ^ 20 ≤ Real.log X ∧
      (Real.log X) ^ 400 ≤ (⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ) := by
  have hp : (0 : ℝ) < 1 / 4 := by norm_num
  have hh := isLittleO_log_rpow_rpow_atTop (400 : ℝ) hp
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 100000,
    (Real.tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop (10 ^ 20)),
    ((tendsto_rpow_atTop hp).comp hcast).eventually (eventually_ge_atTop 2),
    hcast.eventually (hh.bound (show (0 : ℝ) < 1 / 2 by norm_num))] with X hX hl hx h
  change 10 ^ 20 ≤ Real.log X at hl
  change (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) at hx
  refine ⟨hX, hl, ?_⟩
  have hl' : 0 < Real.log X := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl'.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    show (400 : ℝ) = (↑(400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  linarith only [h,hx,Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 4))]

private lemma bandUScale {L : ℝ} {M U : ℕ} (hL : 10 ^ 20 ≤ L) (hM : L ^ 400 ≤ M)
    (hU : (U : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) ^ (101 / 100 : ℝ)) :
    (U : ℝ) * L ^ 60 ≤ M := by
  have hl : 1 ≤ L := by linarith
  have hm : (1 : ℝ) ≤ M := (one_le_pow₀ hl).trans hM
  have hm' : 1 ≤ M := by exact_mod_cast hm
  let q := Nat.sqrt (2 * M)
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt (2 * M))
  have hq2 : (q : ℝ) ^ 2 ≤ 2 * (M : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (2 * M)
  have hu : (U : ℝ) ^ 4 ≤ (2 * (M : ℝ)) ^ 3 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg U)
      (hU.trans (Real.rpow_le_rpow_of_exponent_le hq (by norm_num : (101 : ℝ)/100 ≤ 3/2))) 4).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (3 : ℝ) / 2 * (↑(4 : ℕ) : ℝ) = ↑(6 : ℕ) by norm_num,
      Real.rpow_natCast, show 6 = 2 * 3 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hq2 3
  have h8 : 8 * L ^ 240 ≤ M := by
    have h8' : 8 ≤ L ^ 160 := (by linarith : 8 ≤ L).trans (le_self_pow₀ hl (by decide))
    refine (mul_le_mul_of_nonneg_right h8' (by positivity : 0 ≤ L ^ 240)).trans ?_
    rw [← pow_add]
    exact hM
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity : 0 ≤ (M : ℝ))
  rw [mul_pow, ← pow_mul, show 60 * 4 = 240 by decide]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ L ^ 240)).trans ?_
  calc
    _ = (M : ℝ) ^ 3 * (8 * L ^ 240) := by ring
    _ ≤ (M : ℝ) ^ 3 * M := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = _ := by ring

set_option maxRecDepth 4096 in
private lemma bandTScale {L : ℝ} {T E : ℕ} (hL : 10 ^ 20 ≤ L)
    (hT : T = ⌊L ^ 60⌋₊) (he : 2 ^ E ≤ 2 * T) :
    2 ≤ T ∧ L ^ 59 ≤ ((T / 2 : ℕ) : ℝ) ∧ (E : ℝ) ≤ L ^ 2 := by
  have hl : 1 ≤ L := by linarith
  have ht : (T : ℝ) ≤ L ^ 60 := by rw [hT]; exact Nat.floor_le (by positivity)
  have hp : L ^ 60 < (T : ℝ) + 1 := by rw [hT]; exact Nat.lt_floor_add_one _
  have hq : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show T ≤ 2 * (T / 2) + 1 by omega)
  have ht' : 2 ≤ T := by
    have hh : (2 : ℝ) ≤ T := by linarith [le_self_pow₀ hl (by decide : (60 : ℕ) ≠ 0)]
    exact_mod_cast hh
  refine ⟨ht', ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left (by linarith : 5 ≤ L) (show 0 ≤ L ^ 59 by positivity)
    rw [← pow_succ, show 59 + 1 = 60 by decide] at hh
    linarith only [hh, hp, hq, one_le_pow₀ hl (n := 59)]
  · have hp' : (2 : ℝ) ^ E ≤ 2 * L ^ 60 :=
      (by exact_mod_cast he : (2 : ℝ) ^ E ≤ 2 * (T : ℝ)).trans
        (mul_le_mul_of_nonneg_left ht (by norm_num))
    have he' := Real.log_le_log (by positivity) hp'
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at he'
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) E)
    norm_num at he'
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L), Real.log_two_lt_d9]


set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
private lemma bandNumeric {X M T E U : ℕ} (hX : 100000 ≤ X)
    (hl : 10 ^ 20 ≤ Real.log X) (hm : (Real.log X) ^ 400 ≤ M) (hm' : (M : ℝ) ≤ X)
    (hu : (U : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) ^ (101 / 100 : ℝ))
    (ht : T = ⌊Real.log X ^ 60⌋₊) (he : 2 ^ E ≤ 2 * T) :
    1000 * (4 * bandCost M T E U) ≤ 1 / 128 * ((M : ℝ) ^ 2 / Real.log X ^ 16) := by
  let L := Real.log X
  have hL : 10 ^ 20 ≤ L := hl
  have hl1 : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  have hM : (1 : ℝ) ≤ M := (one_le_pow₀ hl1).trans hm
  have hMp : 0 < (M : ℝ) := by linarith
  have hx : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  obtain ⟨ht2, ht59, he'⟩ := bandTScale hL ht he
  have ht59' : L ^ 59 ≤ T := ht59.trans (Nat.cast_le.mpr (Nat.div_le_self _ _))
  have hu' := bandUScale hL hm hu
  have hu59 : (U : ℝ) ≤ M / L ^ 59 :=
    (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide : 59 ≤ 60))
        (Nat.cast_nonneg U)).trans hu')
  have hux : (U : ℝ) ≤ X :=
    ((le_mul_of_one_le_right (Nat.cast_nonneg U) (one_le_pow₀ hl1)).trans hu').trans hm'
  have hlog : 1 + Real.log U ≤ 2 * L := by
    rcases U.eq_zero_or_pos with h|h
    · rw [h, Nat.cast_zero, Real.log_zero]; linarith
    · have h' : Real.log U ≤ L := Real.log_le_log (Nat.cast_pos.mpr h) hux
      linarith
  have hlog' : 0 ≤ 1 + Real.log U := by
    rcases U.eq_zero_or_pos with h|h
    · simp [h]
    · exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast h))
  have h2M : Real.log (2 * (M : ℝ)) + 1 ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hMp.ne']
    have hlm : Real.log M ≤ L := Real.log_le_log hMp hm'
    linarith [Real.log_two_lt_d9]
  have h2M' : 0 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    exact add_nonneg (Real.log_nonneg (by linarith)) zero_le_one
  have hsq : (Real.log (2 * (M : ℝ)) + 1) ^ 2 ≤ (2 * L) ^ 2 :=
    pow_le_pow_left₀ h2M' h2M _
  have hhead : 1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / ((T / 2 : ℕ) : ℝ) ≤
      1152 * (M : ℝ) ^ 2 * (2 * L) ^ 2 / L ^ 59 := by
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity))
      (by positivity) ht59
  have htail : 54 * (100 * (M : ℝ) / T) * (1 + Real.log U) + 36 * U ≤
      11000 * M * L / L ^ 59 := by
    calc
      _ ≤ 54 * (100 * (M : ℝ) / L ^ 59) * (2 * L) + 36 * (M / L ^ 59) := by gcongr
      _ ≤ _ := by
        field_simp
        linarith
  have hmain : bandCost M T E U ≤ 200000 * (M : ℝ) ^ 2 / L ^ 56 := by
    unfold bandCost
    refine (add_le_add hhead (mul_le_mul_of_nonneg_left (mul_le_mul he' htail
      (by positivity) (by positivity)) (by positivity))).trans ?_
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ) ≤ 4))
    (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
  change _ ≤ 1 / 128 * ((M : ℝ) ^ 2 / L ^ 16)
  field_simp
  linarith only [hL.trans (le_self_pow₀ hl1 (by decide : (40 : ℕ) ≠ 0))]

theorem bandBound :
    ∀ᶠ X : ℕ in atTop, ∀ {z₀ H M g A U R T E : ℕ} {α : ℕ → ℝ},
      ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M → (M : ℝ) ≤ X → TypeIIAlphaSpec X M α →
      (U : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) ^ (101 / 100 : ℝ) →
      T = ⌊Real.log X ^ 60⌋₊ → T ≤ 2 ^ E → 2 ^ E ≤ 2 * T → A * R * T ≤ M →
      ∀ (z : ℝ × ℝ) (s : GaussianInt → GaussianInt → Finset ℕ),
        (∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M, ∀ d ∈ s x y,
          d ∈ admissible x y ∧ d ≤ U ∧
          (bandBoundary M T E R x y d ∨ (d ≤ A ∧ oddPart x y < d * R))) →
        1000 * |selectedSum X z₀ H M g α z s| ≤
          (1 / 128) * ((M : ℝ) ^ 2 / Real.log X ^ 16) / (boxP1 X : ℝ) ^ 2 := by
  filter_upwards [bandEventually] with X hp
  obtain ⟨hX, hl, hm⟩ := hp
  intro z₀ H M g A U R T E α hM hmx ha hu ht hte het har z s hs
  have hmp := hm.trans (Nat.cast_le.mpr hM)
  have hm1 : 1 ≤ M := by
    exact_mod_cast (one_le_pow₀ (by linarith : 1 ≤ Real.log X)).trans hmp
  have hb : (0 : ℝ) < boxP1 X := by
    exact_mod_cast (show 0 < boxP1 X by have := (box_params_ge hX).1; omega)
  rw [le_div_iff₀ (pow_pos hb 2), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (bandSum hX hm1 ha (bandTScale hl ht het).1 hte har z s hs)
    (by norm_num : (0:ℝ) ≤ 1000)).trans (bandNumeric hX hl hmp hmx hu ht het)

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

open Pod4 Filter DetMesh
open scoped Classical
noncomputable section

variable {X z₀ H M g R U A B T E : ℕ} {α : ℕ → ℝ} {z : ℝ × ℝ}

def pay (X M : ℕ) : ℝ := ((M : ℝ) ^ 2 / (Real.log X) ^ 16) / (boxP1 X : ℝ) ^ 2

set_option maxHeartbeats 1200000 in
theorem rectangles_bound (hm : 1 ≤ M) (ht : 1 ≤ T)
    (he : 2 ^ E ≤ 2 * T) (hl : 100 ≤ Real.log X) (ht' : (T : ℝ) ≤ (Real.log X) ^ 60)
    (h : ∀ S V : Finset GaussianInt, ∀ J : Finset ℕ,
      |selectedSum X z₀ H M g α z (boxSelection A U B S V J)| ≤
        ((M : ℝ) ^ 2 / (Real.log X) ^ 3000) / (boxP1 X : ℝ) ^ 2) :
    |selectedSum X z₀ H M g α z (rectPart A U B (keep M T E R U))| ≤ pay X M / 32 := by
  let f (i : Index) := selectedSum X z₀ H M g α z (boxSelection A U B (left M T E i) (right M T E i) (mods M T E R U i))
  have eq : selectedSum X z₀ H M g α z (rectPart A U B (keep M T E R U)) =
      ∑ i ∈ cells T E, f i := by
    unfold f selectedSum
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Eq.trans ?_ (DetMesh.sum_eq hm ht hx (Finset.mem_filter.mp hy).1 E R U (middle A U B x y)
      (fun d => (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ))).symm
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [rectPart, cutDiv, Finset.mem_filter]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ((M : ℝ) ^ 2 / (Real.log X) ^ 3000) /
    (boxP1 X : ℝ) ^ 2) (fun i _ => h _ _ _)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_log_le hl ht he ht') (by positivity)).trans ?_
  have h1 : 1 ≤ Real.log X := by linarith
  have hh : 32 ≤ (Real.log X) ^ 1984 :=
    (show 32 ≤ Real.log X by linarith).trans (le_self_pow₀ h1 (by decide))
  unfold pay
  rw [← mul_div_assoc, div_right_comm (_ / _ : ℝ) ((boxP1 X : ℝ) ^ 2) 32]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  field_simp
  linarith only [hh]

def smallSigma : ℝ := 1 / 4000000

theorem scale_condition (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {M : ℕ}, (X : ℝ) ^ (1 / 10 : ℝ) ≤ Side M →
      5 ≤ (Side M : ℝ) ^ smallSigma ∧
      ⌊(Real.log X) ^ k⌋₊ * Cutoff (Side M) smallSigma * ⌊(Real.log X) ^ 60⌋₊ ≤ M := by
  obtain ⟨N,hN,hp⟩ := eventually_mul_log_add_one_pow_le_rpow 2 (k + 60)
    (by norm_num : (0 : ℝ) < 1 / 10)
  have hs : 0 < smallSigma := by unfold smallSigma; norm_num
  filter_upwards [eventually_ge_atTop N, ((tendsto_rpow_atTop (by positivity :
    (0 : ℝ) < 1 / 10 * smallSigma)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 5)] with X hX h5
  intro M hL
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have h0 : 0 ≤ Real.log X := Real.log_nonneg hx1
  have h1 := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 10)).trans hL
  constructor
  · refine h5.trans ?_
    change (X : ℝ) ^ ((1 : ℝ) / 10 * smallSigma) ≤ _
    rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hL hs.le
  have hR : Cutoff (Side M) smallSigma ≤ Side M := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le h1
      (show 1 - 6 * smallSigma ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have ha : 2 * ⌊(Real.log X) ^ k⌋₊ * ⌊(Real.log X) ^ 60⌋₊ ≤ Side M := by
    have h' := (hp X hX).trans hL
    have ht : (2 : ℝ) * (⌊(Real.log X) ^ k⌋₊ : ℝ) * (⌊(Real.log X) ^ 60⌋₊ : ℝ) ≤ Side M := by
      refine le_trans ?_ h'
      rw [mul_assoc, pow_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul ((Nat.floor_le (by positivity)).trans
          (pow_le_pow_left₀ h0 (by linarith) _))
        ((Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ h0 (by linarith) _))
        (by positivity) (by positivity)
    exact_mod_cast ht
  have hh := Nat.mul_le_mul ha hR
  have hs' : Side M * Side M ≤ 2 * M := Nat.sqrt_le _
  have hh' := hh.trans hs'
  rw [mul_assoc 2, mul_assoc 2, mul_right_comm _ _ (Cutoff _ _)] at hh'
  exact Nat.le_of_mul_le_mul_left hh' (by decide)

end
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

open Filter Pod4 DetMesh
open scoped Classical
noncomputable section

lemma combine_upper {u a b c d f p : ℝ} (he : u = a - b - c - d + f)
    (ha : |a| ≤ p / 8) (hb : 1000 * |b| ≤ p / 128)
    (hc : |c| ≤ p / 32) (hd : |d| ≤ p / 32) (hf : 1000 * |f| ≤ p / 128) :
    |u| ≤ p / 4 := by
  have ht : |u| ≤ |a| + |b| + |c| + |d| + |f| := by
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    exact abs_sub _ _
  linarith only [ht, ha, hb, hc, hd, hf, abs_nonneg a]

lemma mesh_dyadic_cover {T : ℕ} (ht : 1 ≤ T) : ∃ E : ℕ, T ≤ 2 ^ E ∧ 2 ^ E ≤ 2 * T := by
  refine ⟨Nat.log 2 T + 1, (Nat.lt_pow_succ_log_self (by decide) T).le, ?_⟩
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

lemma mesh_identity {X z₀ H M g R U A B T E : ℕ} {α : ℕ → ℝ} {z : ℝ × ℝ}
    (hhi : ∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M,
      ∀ d ∈ highPart U x y, d ∈ Upper R x y) :
    let F := selectedSum X z₀ H M g α z
    F (highPart U) = F (Upper R) - F (shortExtra R U A) - F (underBig R U A B) -
      F (rectPart A U B (keep M T E R U)) + F (extraPart R A U B (keep M T E R U)) := by
  apply endpoint_identity _ hhi
  intro x hx y hy d hd
  simp only [underSmall, underMid, under, cutDiv, Upper, Finset.mem_filter] at hd
  obtain ⟨⟨⟨⟨_, h⟩, hu⟩, ha⟩, _⟩ := hd
  exact keep_of_lt T E hx hy (Finset.mem_Icc.mpr ⟨by omega, hu⟩) h

set_option maxHeartbeats 1600000 in
lemma mesh_budget {X z₀ H M g R U A B T E : ℕ} {α : ℕ → ℝ} {z : ℝ × ℝ}
    (hX : 100000 ≤ X) (hL : 100 ≤ Real.log X) (hm : 1 ≤ M) (hmx : M ≤ X)
    (hα : TypeIIAlphaSpec X M α) (hB : B = ⌊(Real.log X) ^ 30⌋₊) (ht : 1 ≤ T)
    (hhi : ∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M,
      ∀ d ∈ highPart U x y, d ∈ Upper R x y)
    (hu : |selectedSum X z₀ H M g α z (Upper R)| ≤
      (1 / 8 * ((M : ℝ) ^ 2 / (Real.log X) ^ 16)) / (boxP1 X : ℝ) ^ 2)
    (hr : |selectedSum X z₀ H M g α z (rectPart A U B (keep M T E R U))| ≤ pay X M / 32)
    (hb : ∀ s : Choice, (∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M,
      ∀ d ∈ s x y, d ∈ admissible x y ∧ d ≤ U ∧
          (bandBoundary M T E R x y d ∨ (d ≤ A ∧ oddPart x y < d * R))) →
        1000 * |selectedSum X z₀ H M g α z s| ≤
          (1 / 128) * ((M : ℝ) ^ 2 / Real.log X ^ 16) / (boxP1 X : ℝ) ^ 2) :
    |selectedSum X z₀ H M g α z (highPart U)| ≤
        ((M : ℝ) ^ 2 / (Real.log X) ^ 16 / 4) / (boxP1 X : ℝ) ^ 2 := by
  rw [div_right_comm (_ / _ : ℝ) 4 ((boxP1 X : ℝ) ^ 2)]
  refine combine_upper (p := pay X M) (mesh_identity (T := T) (E := E) (A := A) (B := B) hhi)
    (hu.trans_eq (by unfold pay; ring)) ?_ ?_ hr ?_
  · refine (hb _ ?_).trans_eq (by unfold pay; ring)
    intro x _ y _ d hd
    simp only [shortExtra, under, Upper, cutDiv, Finset.mem_filter] at hd
    exact ⟨hd.1.1.1, hd.1.2, Or.inr ⟨hd.2, hd.1.1.2⟩⟩
  · have hb' : 1 ≤ B := by rw [hB]; exact Nat.le_floor (one_le_pow₀ (by linarith))
    refine (mean_part_bound hX hm hα hb' z _ ?_ ?_).trans ?_
    · intro x y d hd
      simp only [underBig, underMid, under, Upper, cutDiv, Finset.mem_filter] at hd
      exact hd.1.1.1.1
    · intro x y d hd
      simp only [underBig, cutDiv, Finset.mem_filter] at hd
      exact hd.2
    · refine (div_le_div_of_nonneg_right (overlap_mean hL (by omega) hm hmx hB)
        (sq_nonneg _)).trans_eq ?_
      unfold pay
      ring
  · refine (hb _ ?_).trans_eq (by unfold pay; ring)
    intro x hx y hy d hd
    simp only [extraPart, rectPart, cutDiv, middle, slice, Finset.mem_filter] at hd
    exact ⟨hd.1.1.1.1, hd.1.1.1.2.2, Or.inl
      (DetMesh.boundary hm ht hx hy hd.1.2 hd.2)⟩

set_option maxHeartbeats 1200000 in
theorem upper_endpoint : EndpointBound (upperSelection ((101 : ℝ) / 100)) := by
  intro δ hδ hδ'
  have hp : 0 < smallSigma := by unfold smallSigma; norm_num
  have hq : smallSigma ≤ 1 / 4000000 := le_rfl
  have hloglim : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hall⟩ := eventually_atTop.1
    (((((((eventually_ge_atTop (100000 : ℕ)).and
      (hloglim.eventually (eventually_ge_atTop 100))).and
      eventually_side_lower).and (scale_condition 20000)).and
      (EventuallyUpperLog hp hq 16)).and (eventually_overlap_box (k := 20000) le_rfl)).and bandBound)
  refine ⟨N, (hall N le_rfl).1.1.1.1.1.1, ?_⟩
  intro X hx
  obtain ⟨⟨⟨⟨⟨⟨hx₀,hlog⟩,hside⟩,hscale⟩,hupper⟩,hbox⟩,hband⟩ := hall X hx
  dsimp only
  intro M α hM hM' hα g hg z hz _
  let L := Side M
  let A := ⌊(Real.log X) ^ 20000⌋₊
  let U := ⌊(L : ℝ) ^ ((101 : ℝ) / 100)⌋₊
  let B := ⌊(Real.log X) ^ 30⌋₊
  let T := ⌊(Real.log X) ^ 60⌋₊
  let R := Cutoff L smallSigma
  let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
  have ht : 1 ≤ T := Nat.le_floor (one_le_pow₀ (by linarith : 1 ≤ Real.log X))
  obtain ⟨E,he,he'⟩ := mesh_dyadic_cover ht
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlow : ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M :=
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (le_add_of_nonneg_right hδ.le))).trans hM
  have hhigh : M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊ :=
    hM'.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (sub_le_self _ hδ.le)))
  have hmx : (M : ℝ) ≤ X := by
    refine ((Nat.cast_le.mpr hhigh).trans (Nat.floor_le (by positivity))).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans_eq (Real.rpow_one _)
  have hm : 1 ≤ M := (Nat.le_floor (Real.one_le_rpow hx1 (by norm_num :
    (0 : ℝ) ≤ 1 / 4))).trans hlow
  have hl : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ L := hside hδ.le hM le_rfl
  have hl1 : 1 ≤ L := by
    have ht' := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 10)).trans hl
    exact_mod_cast ht'
  obtain ⟨hpow, hscale'⟩ := hscale (M := M) hl
  have hu : (U : ℝ) ≤ (L : ℝ) ^ ((101 : ℝ) / 100) := Nat.floor_le (by positivity)
  refine mesh_budget (A := A) (R := R) (U := U) (B := B) (T := T) (E := E) hx₀ hlog hm
    (by exact_mod_cast hmx) hα rfl ht ?_
    (hupper hlow hhigh hδ' (le_refl H) hα hg hz) ?_
    (hband hlow hmx hα hu rfl he he' hscale' z)
  · intro x hxx y hy d hd
    obtain ⟨hd, hd'⟩ := Finset.mem_filter.mp hd
    refine HighContains (ρ := 1 / 100) hp hq (by unfold smallSigma; norm_num) hl1 hpow hxx hy hd ?_
    rw [show (1 : ℝ) + 1 / 100 = 101 / 100 by norm_num]
    exact (Nat.lt_of_floor_lt hd').le
  · exact rectangles_bound hm ht he' hlog (Nat.floor_le (by positivity))
      (hbox hδ.le hM hM' hα le_rfl hu le_rfl z)

theorem all_jacobi : WeightedFixedZJacobiProp :=
  jacobi_of_upper_endpoint upper_endpoint

end
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

open Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

theorem Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4 : (letI := Classical.propDecidable;
∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
  ((((Finset.Icc 2 X).filter (fun r : ℕ => Nat.Prime r ∧
    ∃ a p : ℕ, a ≥ 1 ∧ Nat.Prime p ∧ a ^ 2 + p ^ 4 = r)).card : ℝ)
    ≥ c * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) := by
  exact heath_brown_li_of_fixed_jacobi WeightedJacobi.all_jacobi
