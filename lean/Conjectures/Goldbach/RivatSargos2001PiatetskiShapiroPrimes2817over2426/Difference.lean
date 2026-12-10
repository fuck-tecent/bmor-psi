import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The interval-overlap inequality from Rivat and Sargos, Lemma 5.
Sorting the endpoints lets us integrate the step functions by a finite weighted sum. -/

namespace RivatSargos2001

noncomputable section

private def quadrature : ℝ → List ℝ → (ℝ → ℝ) →ₗ[ℝ] ℝ
  | _, [] => 0
  | a, b :: l => (b - a) • LinearMap.proj b + quadrature b l

private theorem quad_congr (a : ℝ) (l : List ℝ) (f g : ℝ → ℝ)
    (h : ∀ t ∈ l, f t = g t) : quadrature a l f = quadrature a l g := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    change (b - a) * f b + quadrature b l f = (b - a) * g b + quadrature b l g
    rw [h b (by simp), ih b (fun t ht => h t (by simp [ht]))]

private theorem quad_nonneg (a : ℝ) (l : List ℝ) (hl : l.Pairwise (· < ·))
    (ha : ∀ t ∈ l, a ≤ t) (f : ℝ → ℝ) (hf : ∀ t ∈ l, 0 ≤ f t) :
    0 ≤ quadrature a l f := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.pairwise_cons.mp hl
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (ha b (by simp))) (hf b (by simp)))
      (ih b hl' (fun t ht => (hb t ht).le) (fun t ht => hf t (by simp [ht])))

private def cut (c t : ℝ) : ℝ := if t ≤ c then 1 else 0

private theorem quad_cut (a c : ℝ) (l : List ℝ) (hl : l.Pairwise (· < ·))
    (hc : c ∈ l) : quadrature a l (cut c) = c - a := by
  induction l generalizing a with
  | nil => simp at hc
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.pairwise_cons.mp hl
    change (b - a) * cut c b + quadrature b l (cut c) = c - a
    rcases List.mem_cons.mp hc with h | hc'
    · subst c
      have h0 := quad_congr b l (cut b) 0 (fun t ht => by simp [cut, (hb t ht).not_ge])
      rw [h0, map_zero]
      simp [cut]
    · rw [ih b hl' hc']
      simp only [cut, (hb c hc').le, ↓reduceIte, mul_one]
      ring

private def pulse (u v t : ℝ) : ℝ := if u < t ∧ t ≤ v then 1 else 0

private theorem quad_pulse (a u v : ℝ) (l : List ℝ) (hl : l.Pairwise (· < ·))
    (hu : u ∈ l) (hv : v ∈ l) : quadrature a l (pulse u v) = max 0 (v - u) := by
  by_cases h : u ≤ v
  · have hf : pulse u v = cut v - cut u := by
      funext t
      simp only [pulse, cut, Pi.sub_apply]
      split_ifs <;> grind
    rw [hf, map_sub, quad_cut a v l hl hv, quad_cut a u l hl hu,
      max_eq_right (sub_nonneg.mpr h)]
    ring
  · have hf : pulse u v = 0 := by
      funext t
      simp only [pulse, Pi.zero_apply, ite_eq_right_iff]
      grind
    rw [hf, map_zero, max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]

private theorem quad_sum {ι : Type*} (Q : (ℝ → ℝ) →ₗ[ℝ] ℝ) (S : Finset ι)
    (c : ι → ℝ) (f : ι → ℝ → ℝ) :
    Q (fun t => ∑ i ∈ S, c i * f i t) = ∑ i ∈ S, c i * Q (f i) := by
  have hf : (fun t => ∑ i ∈ S, c i * f i t) = ∑ i ∈ S, c i • f i := by
    funext t
    simp [Finset.sum_apply]
  rw [hf, map_sum]
  simp

private theorem pulse_product (u v δ : ℝ) :
    (fun t => pulse u (u + δ) t * pulse v (v + δ) t) =
      pulse (max u v) (min (u + δ) (v + δ)) := by
  funext t
  simp only [pulse, max_lt_iff, le_min_iff]
  split_ifs <;> grind

private theorem overlap_tent (u v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    max 0 (min (u + δ) (v + δ) - max u v) =
      δ * max 0 (1 - |u - v| / δ) := by
  rw [mul_max_of_nonneg _ _ hδ.le, mul_zero]
  congr 1
  rcases le_total u v with h | h
  · rw [min_eq_left (by linarith), max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    field_simp
    ring
  · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    field_simp
    ring

private theorem quad_energy {ι : Type*} (Q : (ℝ → ℝ) →ₗ[ℝ] ℝ) (S : Finset ι)
    (c : ι → ℝ) (g : ι → ℝ → ℝ) :
    Q (fun t => (∑ i ∈ S, c i * g i t) ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, c i * c j * Q (fun t => g i t * g j t) := by
  have hf : (fun t => (∑ i ∈ S, c i * g i t) ^ 2) =
      (fun t => ∑ i ∈ S, c i * ∑ j ∈ S, c j * (g i t * g j t)) := by
    funext t
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf, quad_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [quad_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem tent_kernel_real {ι : Type*} (S : Finset ι) (x c : ι → ℝ)
    {a b δ : ℝ} (hδ : 0 < δ) (hab : b - a + δ ≤ 1)
    (hx : ∀ i ∈ S, a ≤ x i ∧ x i ≤ b) :
    δ * (∑ i ∈ S, c i) ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, max 0 (1 - |x i - x j| / δ) * (c i * c j) := by
  classical
  let E := insert (a + 1) (S.image x ∪ S.image (fun i => x i + δ))
  let l := E.sort
  let Q := quadrature a l
  let g := fun i => pulse (x i) (x i + δ)
  let F := fun t => ∑ i ∈ S, c i * g i t
  let Z := ∑ i ∈ S, c i
  have hl : l.Pairwise (· < ·) := E.sortedLT_sort.pairwise
  have hends (t : ℝ) (ht : t ∈ l) : a ≤ t ∧ t ≤ a + 1 := by
    have ht' : t ∈ E := (E.mem_sort (· ≤ ·)).mp ht
    rcases Finset.mem_insert.mp ht' with h | h
    · subst t; constructor <;> linarith
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        have hh := hx i hi
        constructor <;> linarith
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        have hh := hx i hi
        constructor <;> linarith
  have he₀ (i : ι) (hi : i ∈ S) : x i ∈ l := by
    apply (E.mem_sort (· ≤ ·)).mpr
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem x hi))
  have he₁ (i : ι) (hi : i ∈ S) : x i + δ ∈ l := by
    apply (E.mem_sort (· ≤ ·)).mpr
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  have qOne : Q (fun _ => (1 : ℝ)) = 1 := by
    have hm : a + 1 ∈ l := (E.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self ..)
    change quadrature a l _ = _
    rw [quad_congr a l _ (cut (a + 1)) (fun t ht => by simp [cut, (hends t ht).2]),
      quad_cut a (a + 1) l hl hm]
    ring
  have hg (i : ι) (hi : i ∈ S) : Q (g i) = δ := by
    change quadrature a l (pulse (x i) (x i + δ)) = _
    rw [quad_pulse a _ _ l hl (he₀ i hi) (he₁ i hi)]
    simp [hδ.le]
  have hK (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      Q (fun t => g i t * g j t) = δ * max 0 (1 - |x i - x j| / δ) := by
    have hu : max (x i) (x j) ∈ l := by
      rcases max_choice (x i) (x j) with h | h
      · rw [h]; exact he₀ i hi
      · rw [h]; exact he₀ j hj
    have hv : min (x i + δ) (x j + δ) ∈ l := by
      rcases min_choice (x i + δ) (x j + δ) with h | h
      · rw [h]; exact he₁ i hi
      · rw [h]; exact he₁ j hj
    change quadrature a l (fun t => pulse _ _ t * pulse _ _ t) = _
    rw [pulse_product, quad_pulse a _ _ l hl hu hv, overlap_tent _ _ hδ]
  have hmean : Q F = δ * Z := by
    change Q (fun t => ∑ i ∈ S, c i * g i t) = δ * ∑ i ∈ S, c i
    rw [quad_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [hg i hi, mul_comm])
  have henergy : Q (fun t => (F t) ^ 2) =
      δ * ∑ i ∈ S, ∑ j ∈ S, max 0 (1 - |x i - x j| / δ) * (c i * c j) := by
    rw [show (fun t => (F t)^2) = (fun t => (∑ i ∈ S, c i * g i t)^2) by rfl,
      quad_energy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hK i hi j hj]
    ring
  let V : ℝ → ℝ := (fun t => (F t)^2) - (2 * (δ * Z)) • F + ((δ * Z)^2) • (fun _ => 1)
  have hV : 0 ≤ Q V := by
    exact quad_nonneg a l hl (fun t ht => (hends t ht).1) V (fun t _ => by
      change 0 ≤ (F t)^2 - 2 * (δ * Z) * F t + (δ * Z)^2 * 1
      nlinarith only [sq_nonneg (F t - δ * Z)])
  simp only [V, map_add, map_sub, map_smul, smul_eq_mul, qOne, hmean, mul_one,
    henergy] at hV
  apply le_of_mul_le_mul_left _ hδ
  change δ * (δ * Z ^ 2) ≤ _
  nlinarith only [hV]

/-- Lemma 5 of Rivat–Sargos in the unit-length situation. The triangular
    weights are normalized overlaps of the intervals (x i, x i + δ]. -/
theorem tent_kernel {ι : Type*} (S : Finset ι) (x : ι → ℝ) (z : ι → ℂ)
    {a b δ : ℝ} (hδ : 0 < δ) (hab : b - a + δ ≤ 1)
    (hx : ∀ i ∈ S, a ≤ x i ∧ x i ≤ b) :
    δ * ‖∑ i ∈ S, z i‖ ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ S,
      max 0 (1 - |x i - x j| / δ) * ((z i) * star (z j)).re := by
  have hr := tent_kernel_real S x (fun i => (z i).re) hδ hab hx
  have hi := tent_kernel_real S x (fun i => (z i).im) hδ hab hx
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  have hs : (∑ i ∈ S, ∑ j ∈ S, max 0 (1 - |x i - x j| / δ) * ((z i) * star (z j)).re) =
      (∑ i ∈ S, ∑ j ∈ S, max 0 (1 - |x i - x j| / δ) * ((z i).re * (z j).re)) +
      ∑ i ∈ S, ∑ j ∈ S, max 0 (1 - |x i - x j| / δ) * ((z i).im * (z j).im) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.mul_re, mul_add]
  rw [hs]
  nlinarith only [hr, hi]

end
end RivatSargos2001

/-! The differencing of (2) on pp. 422–423 of Rivat–Sargos. The physical width
is W = δ H N^γ, so that the width in the unit interval of Lemma 5 is δ/8. -/

namespace RivatSargos2001

noncomputable section

open Finset
open scoped ComplexConjugate

/-- The additive phase e(t) = exp(2πit). -/
def typeIPhase (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem phase_pair (u v : ℝ) :
    typeIPhase u * star (typeIPhase v) = typeIPhase (u - v) := by
  change Complex.exp _ * conj (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- Frequency before division by the length 8 H N^γ. -/
def typeIFrequency (γ : ℝ) (h n : ℕ) : ℝ := (h : ℝ) * (n : ℝ) ^ γ

private def entry (γ ξ : ℝ) (e : ℕ → ℂ) (m : ℕ) (i : ℕ × ℕ) : ℂ :=
  e i.1 * typeIPhase ((i.1 : ℝ) * ((m : ℝ) * i.2) ^ γ + (i.2 : ℝ) * ξ)

private def freqGap (γ : ℝ) (i j : ℕ × ℕ) : ℝ :=
  typeIFrequency γ i.1 i.2 - typeIFrequency γ j.1 j.2

private def gapPhase (γ ξ : ℝ) (i j : ℕ × ℕ) (m : ℕ) : ℂ :=
  typeIPhase (freqGap γ i j * (m : ℝ) ^ γ + ((i.2 : ℝ) - j.2) * ξ)

private def tent (W u : ℝ) : ℝ := max 0 (1 - |u| / W)

private theorem entry_pair (γ ξ : ℝ) (e : ℕ → ℂ) (m : ℕ) (i j : ℕ × ℕ) :
    entry γ ξ e m i * star (entry γ ξ e m j) =
      (e i.1 * star (e j.1)) * gapPhase γ ξ i j m := by
  unfold entry
  rw [star_mul]
  calc
    _ = (e i.1 * star (e j.1)) * (typeIPhase _ * star (typeIPhase _)) := by ring
    _ = _ := by
      rw [phase_pair]
      congr 2
      simp only [freqGap, typeIFrequency, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg _)]
      ring

private theorem shift_scale (u v W δ : ℝ) (hW : 0 < W) (hδ : 0 < δ) :
    max 0 (1 - |u / (8 * W) - v / (8 * W)| / (δ / 8)) = tent (δ * W) (u-v) := by
  unfold tent
  apply congrArg (fun t : ℝ => max 0 (1 - t))
  rw [← sub_div, abs_div, abs_of_pos (show 0 < 8 * W by positivity)]
  field_simp

private theorem frequency_bounds (γ H N : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hH : 0 < H) (hN : 0 < N) (i : ℕ × ℕ)
    (hh : (i.1 : ℝ) ≤ 2 * H) (hn : (i.2 : ℝ) ≤ 2 * N) :
    0 ≤ typeIFrequency γ i.1 i.2 / (8 * (H * N ^ γ)) ∧
    typeIFrequency γ i.1 i.2 / (8 * (H * N ^ γ)) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ^ γ ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hγ1
  have hn' : (i.2 : ℝ) ^ γ ≤ 2 * N ^ γ := calc
    _ ≤ (2 * N) ^ γ := Real.rpow_le_rpow (Nat.cast_nonneg _) hn hγ0
    _ = (2:ℝ)^γ * N^γ := Real.mul_rpow (by norm_num) hN.le
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN.le γ)
  unfold typeIFrequency
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul hh hn' (Real.rpow_nonneg (Nat.cast_nonneg _) γ) (by positivity)
    linarith only [h]

private theorem move_m_inside {α β : Type*} (K : Finset α) (S : Finset β)
    (f : α → β → β → ℝ) :
    (∑ m ∈ K, ∑ i ∈ S, ∑ j ∈ S, f m i j) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ m ∈ K, f m i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

/-- The n-pair block entering the transformation in m. It contains the entire
    complex m-sum and both n-sums before an absolute value is applied. -/
def typeIDifferenceBlock (K B : Finset ℕ) (γ ξ W : ℝ) (h k : ℕ) : ℂ :=
  ∑ n ∈ B, ∑ r ∈ B.filter (fun r => |typeIFrequency γ h n - typeIFrequency γ k r| < W),
    ((max 0 (1 - |typeIFrequency γ h n - typeIFrequency γ k r| / W) : ℝ) : ℂ) *
      ∑ m ∈ K, typeIPhase ((typeIFrequency γ h n - typeIFrequency γ k r) * (m : ℝ)^γ +
        ((n : ℝ) - r) * ξ)

private theorem expand_block (K B : Finset ℕ) (γ ξ W : ℝ) (hW : 0 < W) (h k : ℕ) :
    typeIDifferenceBlock K B γ ξ W h k =
      ∑ n ∈ B, ∑ r ∈ B, ((tent W (freqGap γ (h,n) (k,r)) : ℝ) : ℂ) *
        ∑ m ∈ K, gapPhase γ ξ (h,n) (k,r) m := by
  classical
  unfold typeIDifferenceBlock
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hh : |typeIFrequency γ h n - typeIFrequency γ k r| < W
  · simp only [hh, ↓reduceIte]
    rfl
  · have hz : tent W (freqGap γ (h,n) (k,r)) = 0 := by
      apply max_eq_left
      exact sub_nonpos.mpr ((one_le_div hW).mpr (le_of_not_gt hh))
    simp only [hh, ↓reduceIte, hz, Complex.ofReal_zero, zero_mul]

private theorem real_mul_block (c z : ℂ) (w : ℝ) :
    w * (c * z).re = (c * ((w : ℂ) * z)).re := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem group_triples (K A B : Finset ℕ) (γ ξ W : ℝ) (hW : 0 < W)
    (e : ℕ → ℂ) :
    (∑ m ∈ K, ∑ i ∈ A ×ˢ B, ∑ j ∈ A ×ˢ B,
      tent W (freqGap γ i j) * (entry γ ξ e m i * star (entry γ ξ e m j)).re) =
    ∑ h ∈ A, ∑ k ∈ A, ((e h * star (e k)) * typeIDifferenceBlock K B γ ξ W h k).re := by
  classical
  rw [move_m_inside]
  simp_rw [entry_pair]
  have hsum (i j : ℕ × ℕ) :
      (∑ m ∈ K, tent W (freqGap γ i j) * ((e i.1 * star (e j.1)) * gapPhase γ ξ i j m).re) =
      ((e i.1 * star (e j.1)) * ((tent W (freqGap γ i j) : ℂ) *
        ∑ m ∈ K, gapPhase γ ξ i j m)).re := by
    rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl (fun m _ => real_mul_block _ _ _)
  simp_rw [hsum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [expand_block K B γ ξ W hW]
  simp only [Finset.mul_sum, Complex.re_sum]

/-- The signed estimate retains the h coefficients, the full m sum and both n
    sums. The normalization is literal: physical width δ H N^γ uses δ/8 in the
    unit interval of Lemma 5. Only the usual upper dyadic endpoints are needed. -/
theorem typeI_difference_signed (K A B : Finset ℕ) (γ ξ δ H N : ℝ) (e : ℕ → ℂ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (hH : 0 < H) (hN : 0 < N) (hA : ∀ h ∈ A, (h : ℝ) ≤ 2 * H)
    (hB : ∀ n ∈ B, (n : ℝ) ≤ 2 * N) :
    (δ/8) * (∑ m ∈ K, ‖∑ h ∈ A, ∑ n ∈ B,
      e h * typeIPhase ((h : ℝ) * ((m : ℝ) * n)^γ + (n : ℝ)*ξ)‖)^2 ≤
      (K.card : ℝ) * ∑ h ∈ A, ∑ k ∈ A, ((e h * star (e k)) *
        typeIDifferenceBlock K B γ ξ (δ * (H * N^γ)) h k).re := by
  classical
  let S := A ×ˢ B
  let T := H * N ^ γ
  have hT : 0 < T := mul_pos hH (Real.rpow_pos_of_pos hN _)
  have hrow (m : ℕ) :
      (δ/8) * ‖∑ i ∈ S, entry γ ξ e m i‖^2 ≤ ∑ i ∈ S, ∑ j ∈ S,
      tent (δ*T) (freqGap γ i j) * (entry γ ξ e m i * star (entry γ ξ e m j)).re := by
    have hh := tent_kernel S (fun i => typeIFrequency γ i.1 i.2 / (8*T)) (entry γ ξ e m)
      (a := 0) (b := 1/2) (δ := δ/8) (by positivity) (by linarith)
      (fun i hi => frequency_bounds γ H N hγ0 hγ1 hH hN i
        (hA _ (Finset.mem_product.mp hi).1) (hB _ (Finset.mem_product.mp hi).2))
    simpa only [shift_scale _ _ T δ hT hδ, freqGap] using hh
  have hcs : (∑ m ∈ K, ‖∑ i ∈ S, entry γ ξ e m i‖)^2 ≤
      (K.card : ℝ) * ∑ m ∈ K, ‖∑ i ∈ S, entry γ ξ e m i‖^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ))
      (fun m => ‖∑ i ∈ S, entry γ ξ e m i‖)
  have hsum := Finset.sum_le_sum (fun m (_ : m ∈ K) => hrow m)
  rw [← Finset.mul_sum] at hsum
  have hcombine := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg K.card : 0 ≤ (K.card:ℝ))
  rw [← group_triples K A B γ ξ _ (mul_pos hδ hT) e]
  simp only [Finset.sum_product, entry] at hcs hcombine ⊢
  dsimp only [S, T] at hcs hcombine
  simp only [Finset.sum_product] at hcs hcombine
  linarith only [hcombine, mul_le_mul_of_nonneg_left hcs (show 0 ≤ δ/8 by positivity)]

/-- The block-norm form used at the start of §7. No absolute value is taken
    inside either the n-pair block or its m sum. -/
theorem typeI_difference (K A B : Finset ℕ) (γ ξ δ H N : ℝ) (e : ℕ → ℂ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (hH : 0 < H) (hN : 0 < N) (hA : ∀ h ∈ A, (h : ℝ) ≤ 2 * H)
    (hB : ∀ n ∈ B, (n : ℝ) ≤ 2 * N) (he : ∀ h ∈ A, ‖e h‖ ≤ 1) :
    (∑ m ∈ K, ‖∑ h ∈ A, ∑ n ∈ B,
      e h * typeIPhase ((h : ℝ) * ((m : ℝ) * n)^γ + (n : ℝ)*ξ)‖)^2 ≤
      (8 * (K.card:ℝ) / δ) * ∑ h ∈ A, ∑ k ∈ A,
        ‖typeIDifferenceBlock K B γ ξ (δ * (H * N^γ)) h k‖ := by
  have hs := typeI_difference_signed K A B γ ξ δ H N e hγ0 hγ1 hδ hδ' hH hN hA hB
  have hh (c d z : ℂ) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      ((c * star d) * z).re ≤ ‖z‖ := by
    calc
      _ ≤ ‖(c * star d) * z‖ := Complex.re_le_norm _
      _ = (‖c‖ * ‖d‖) * ‖z‖ := by simp
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul hc hd (norm_nonneg d) zero_le_one) (norm_nonneg z)
      _ = _ := one_mul _
  have ht := Finset.sum_le_sum (s := A) (fun h h0 => Finset.sum_le_sum (s := A)
    (fun k k0 => hh (e h) (e k) (typeIDifferenceBlock K B γ ξ (δ * (H * N^γ)) h k)
      (he h h0) (he k k0)))
  have hh' := hs.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < δ/8 by positivity)
  convert hh' using 1
  field_simp
