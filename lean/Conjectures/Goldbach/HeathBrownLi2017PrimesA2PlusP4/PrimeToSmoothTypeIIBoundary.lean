import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BasicSetup
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LatticeMultiplicity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughPairsEquidistribution
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxPiecewiseRough
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeToSmoothTypeIICore

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section SubBoxDecomposition

/-- A sub-box `(j1, j2)` is interior for `(w1, w2)` if `inKBox` holds on all of `subRoughs j1 x subRoughs j2`. -/
def isInteriorBox (X z₀ H : ℕ) (w₁ w₂ : GaussianInt) (j₁ j₂ : ℕ) : Prop :=
  ∀ b₁ ∈ subRoughs X z₀ H j₁, ∀ b₂ ∈ subRoughs X z₀ H j₂, inKBox X w₁ w₂ b₁ b₂

/-- A sub-box `(j1, j2)` is exterior for `(w1, w2)` if `inKBox` fails on all of `subRoughs j1 x subRoughs j2`. -/
def isExteriorBox (X z₀ H : ℕ) (w₁ w₂ : GaussianInt) (j₁ j₂ : ℕ) : Prop :=
  ∀ b₁ ∈ subRoughs X z₀ H j₁, ∀ b₂ ∈ subRoughs X z₀ H j₂, ¬ inKBox X w₁ w₂ b₁ b₂

/-- A sub-box `(j1, j2)` is a boundary box for `(w1, w2)` if it is neither interior nor exterior. -/
def isBoundaryBox (X z₀ H : ℕ) (w₁ w₂ : GaussianInt) (j₁ j₂ : ℕ) : Prop :=
  ¬ isInteriorBox X z₀ H w₁ w₂ j₁ j₂ ∧ ¬ isExteriorBox X z₀ H w₁ w₂ j₁ j₂

/-- Pure congruence signed sum on sub-box `(j1, j2)` (independent of `(w1, w2)` given `(q, lam2)`). -/
noncomputable def subBoxCongSum (X z₀ H q lam₂ j₁ j₂ : ℕ) : ℝ :=
  ∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
    if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) then
      bWeight X z₀ H b₁ * bWeight X z₀ H b₂
    else 0

/-- Positive congruence pair count on sub-box `(j1, j2)`. -/
noncomputable def subBoxPosCongCount (X z₀ H q lam₂ j₁ j₂ : ℕ) : ℕ := by
  letI := Classical.propDecidable
  exact ((subRoughs X z₀ H j₁ ×ˢ subRoughs X z₀ H j₂).filter
    (fun bb => ((2 * q : ℕ) : ℤ) ∣ ((bb.2 : ℤ) ^ 2 - (lam₂ : ℤ) * (bb.1 : ℤ) ^ 2))).card

lemma subBoxPosCongCount_eq_sum (X z₀ H q lam₂ j₁ j₂ : ℕ) :
    (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) =
      ∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
        if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) then (1 : ℝ) else 0 := by
  classical
  unfold subBoxPosCongCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  apply Finset.sum_congr rfl; intro b₁ _
  apply Finset.sum_congr rfl; intro b₂ _
  split_ifs <;> simp

/-- Decompose the off-diagonal `z`-sum into pure sub-box congruence sums plus boundary box positive counts. -/
theorem abs_offdiag_inner_sum_le_interior_add_boundary
    {X z₀ H M q lam₂ : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hz_le : z₀ ≤ boxP1 X) (hH : 1 ≤ H)
    (hM : 1 ≤ M) (hq : 1 ≤ q)
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hcong : gaussPairCong2 q lam₂ w₁ w₂) :
    letI := Classical.propDecidable
    |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z| ≤
      (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, |subBoxCongSum X z₀ H q lam₂ j₁ j₂|) +
      (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
          (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ)
        else 0) := by
  classical
  rw [offdiag_inner_sum_eq_pair_sum hX hz₀ hM hq hw₁ hw₂ hcong]
  have hbiU := biUnion_subRoughs_eq (z₀ := z₀) hX hH
  have hdisj := subRoughs_pairwiseDisjoint X z₀ H
  have hsplit : (∑ b₁ ∈ boxRoughs X z₀, ∑ b₂ ∈ boxRoughs X z₀,
      if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
          inKBox X w₁ w₂ b₁ b₂ then
        bWeight X z₀ H b₁ * bWeight X z₀ H b₂
      else 0) =
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        ∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then
            bWeight X z₀ H b₁ * bWeight X z₀ H b₂
          else 0 := by
    rw [← hbiU, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl; intro j₁ _
    have hinner : ∀ b₁ ∈ subRoughs X z₀ H j₁,
        (∑ b₂ ∈ (Finset.range H).biUnion (subRoughs X z₀ H),
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then
            bWeight X z₀ H b₁ * bWeight X z₀ H b₂
          else 0) =
        ∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂,
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then
            bWeight X z₀ H b₁ * bWeight X z₀ H b₂
          else 0 := fun b₁ _ => Finset.sum_biUnion hdisj
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [hsplit]
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ hj₁ => ?_)
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ hj₂ => ?_)
  by_cases hint : isInteriorBox X z₀ H w₁ w₂ j₁ j₂
  · have hnb : ¬ isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ := fun hb => hb.1 hint
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnb), add_zero]
    have heq : (∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
        if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
            inKBox X w₁ w₂ b₁ b₂ then
          bWeight X z₀ H b₁ * bWeight X z₀ H b₂
        else 0) = subBoxCongSum X z₀ H q lam₂ j₁ j₂ := by
      unfold subBoxCongSum
      apply Finset.sum_congr rfl; intro b₁ hb₁
      apply Finset.sum_congr rfl; intro b₂ hb₂
      have hin := hint b₁ hb₁ b₂ hb₂
      by_cases hd : ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hd, hin⟩ h), ite_eq_left_iff.mpr (fun h => absurd hd h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hd), ite_eq_right_iff.mpr (fun h => absurd h hd)]
    rw [heq]
  · by_cases hext : isExteriorBox X z₀ H w₁ w₂ j₁ j₂
    · have h0 : (∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then
            bWeight X z₀ H b₁ * bWeight X z₀ H b₂
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b₁ hb₁
        apply Finset.sum_eq_zero; intro b₂ hb₂
        exact ite_eq_right_iff.mpr (fun h => absurd h.2 (hext b₁ hb₁ b₂ hb₂))
      rw [h0, abs_zero]
      have h1 : 0 ≤ |subBoxCongSum X z₀ H q lam₂ j₁ j₂| := abs_nonneg _
      have h2 : 0 ≤ if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
          (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) else 0 := by
        split_ifs <;> positivity
      linarith
    · have hbd : isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ := ⟨hint, hext⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hbd h)]
      have hle_pos : |∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then
            bWeight X z₀ H b₁ * bWeight X z₀ H b₂
          else 0| ≤ (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) := by
        rw [subBoxPosCongCount_eq_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₁ hb₁ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₂ hb₂ => ?_)
        have hb₁' : b₁ ∈ boxRoughs X z₀ := by
          rw [← hbiU]; exact Finset.mem_biUnion.mpr ⟨j₁, hj₁, hb₁⟩
        have hb₂' : b₂ ∈ boxRoughs X z₀ := by
          rw [← hbiU]; exact Finset.mem_biUnion.mpr ⟨j₂, hj₂, hb₂⟩
        by_cases hd : ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hd h)]
          split_ifs
          · rw [abs_mul]
            have h1 := abs_bWeight_le_one (H := H) hX hz_le hH hb₁'
            have h2 := abs_bWeight_le_one (H := H) hX hz_le hH hb₂'
            nlinarith [abs_nonneg (bWeight X z₀ H b₁), abs_nonneg (bWeight X z₀ H b₂)]
          · simp
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hd), ite_eq_right_iff.mpr (fun h => absurd h hd), abs_zero]
      linarith [abs_nonneg (subBoxCongSum X z₀ H q lam₂ j₁ j₂)]

end SubBoxDecomposition

section LinearBoundaryCounting

/-- Sub-box `(j1, j2)` crosses the linear inequality `A * b1^2 + B * b2^2 <= C` if on the full
    integer sub-intervals `Icc (subLeft j1 + 1) (subRight j1) x Icc (subLeft j2 + 1) (subRight j2)`
    there is both a point satisfying `<= C` and a point satisfying `> C`. -/
def crossesLinIneq (X H : ℕ) (A B C : ℤ) (j₁ j₂ : ℕ) : Prop :=
  (∃ b₁ ∈ Finset.Icc (subLeft X H j₁ + 1) (subRight X H j₁),
    ∃ b₂ ∈ Finset.Icc (subLeft X H j₂ + 1) (subRight X H j₂),
      A * (b₁ : ℤ) ^ 2 + B * (b₂ : ℤ) ^ 2 ≤ C) ∧
  (∃ b₁ ∈ Finset.Icc (subLeft X H j₁ + 1) (subRight X H j₁),
    ∃ b₂ ∈ Finset.Icc (subLeft X H j₂ + 1) (subRight X H j₂),
      C < A * (b₁ : ℤ) ^ 2 + B * (b₂ : ℤ) ^ 2)

private lemma boxP2_le_three_boxP1 {X : ℕ} (hX : 100000 ≤ X) :
    boxP2 X ≤ 3 * boxP1 X := by
  have hP1 := (box_params_ge hX).1
  unfold boxP1 at hP1
  unfold boxP1 boxP2
  set N := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))
  omega

private lemma subLeft_sub_subRight_ge {X H j j' : ℕ} (hH : 1 ≤ H) (hjj : j + 1 ≤ j') :
    (j' - (j + 1)) * ((boxP2 X - (boxP1 X - 1)) / H) ≤ subLeft X H j' - subRight X H j := by
  unfold subLeft subRight
  set L := boxP2 X - (boxP1 X - 1)
  have h1 : (j + 1) * L + (j' - (j + 1)) * L = j' * L := by
    have : j + 1 + (j' - (j + 1)) = j' := by omega
    calc (j + 1) * L + (j' - (j + 1)) * L = (j + 1 + (j' - (j + 1))) * L := by ring
      _ = j' * L := by rw [this]
  have h2 : (j + 1) * L / H + (j' - (j + 1)) * (L / H) ≤ j' * L / H := by
    have hmul : ((j + 1) * L / H + (j' - (j + 1)) * (L / H)) * H ≤ j' * L := by
      have ha : (j + 1) * L / H * H ≤ (j + 1) * L := Nat.div_mul_le_self _ _
      have hb : (L / H) * H ≤ L := Nat.div_mul_le_self _ _
      have hc : (j' - (j + 1)) * (L / H) * H ≤ (j' - (j + 1)) * L := by
        calc (j' - (j + 1)) * (L / H) * H = (j' - (j + 1)) * ((L / H) * H) := by ring
          _ ≤ (j' - (j + 1)) * L := Nat.mul_le_mul_left _ hb
      calc ((j + 1) * L / H + (j' - (j + 1)) * (L / H)) * H
          = (j + 1) * L / H * H + (j' - (j + 1)) * (L / H) * H := by ring
        _ ≤ (j + 1) * L + (j' - (j + 1)) * L := Nat.add_le_add ha hc
        _ = j' * L := h1
    exact (Nat.le_div_iff_mul_le (by omega : 0 < H)).mpr hmul
  omega

private lemma subBox_sq_span_lt_gap {X H j₁ j j' : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H)
    (hLH : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hj₁ : j₁ < H) (hj : j < H) (hj' : j' < H) (hgap : j + 8 ≤ j') :
    (subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2 <
      ((subLeft X H j' + 1 : ℕ) : ℤ) ^ 2 - (subRight X H j : ℤ) ^ 2 := by
  set L := boxP2 X - (boxP1 X - 1)
  set d := L / H
  have hd : 4 ≤ d := (Nat.le_div_iff_mul_le (by omega : 0 < H)).mpr (by omega)
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hP23 : boxP2 X ≤ 3 * boxP1 X := boxP2_le_three_boxP1 hX
  have hR₁_le : subRight X H j₁ ≤ boxP2 X := subRight_le_boxP2 hX hH hj₁
  have hL₁_le : subLeft X H j₁ ≤ subRight X H j₁ := subLeft_le_subRight X H j₁
  have hspan_nat : subRight X H j₁ - subLeft X H j₁ ≤ 2 * d := by
    have h1 := subRight_sub_subLeft_le (X := X) (H := H) (j := j₁) hH
    change subRight X H j₁ - subLeft X H j₁ ≤ d + 1 at h1
    omega
  have hgap_nat : 7 * d ≤ subLeft X H j' - subRight X H j := by
    have h1 := subLeft_sub_subRight_ge (X := X) (H := H) (j := j) (j' := j') hH (by omega)
    have h2 : 7 * d ≤ (j' - (j + 1)) * d := Nat.mul_le_mul_right d (by omega)
    exact h2.trans h1
  have hR_le_L' : subRight X H j ≤ subLeft X H j' := by
    rw [subRight_eq_subLeft_succ]; exact subLeft_mono (by omega)
  have hL'_ge : boxP1 X ≤ subLeft X H j' + 1 := boxP1_le_subLeft_add_one hX
  have hR_ge : boxP1 X ≤ subRight X H j := by
    have h0 := boxP1_le_subLeft_add_one (H := H) (j := j) hX
    have hstep : d ≤ subRight X H j - subLeft X H j := by
      unfold subLeft subRight
      have hmul : (j * L / H + d) * H ≤ (j + 1) * L := by
        have ha : j * L / H * H ≤ j * L := Nat.div_mul_le_self _ _
        have hb : d * H ≤ L := Nat.div_mul_le_self _ _
        calc (j * L / H + d) * H = j * L / H * H + d * H := by ring
          _ ≤ j * L + L := Nat.add_le_add ha hb
          _ = (j + 1) * L := by ring
      have hdiv : j * L / H + d ≤ (j + 1) * L / H :=
        (Nat.le_div_iff_mul_le (by omega : 0 < H)).mpr hmul
      change d ≤ (boxP1 X - 1 + (j + 1) * L / H) - (boxP1 X - 1 + j * L / H)
      omega
    omega
  -- Cast to ℤ and finish with explicit linear bounds
  have hspan_z : (subRight X H j₁ : ℤ) - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ≤ 2 * (d : ℤ) := by
    push_cast; omega
  have hsum1_z : (subRight X H j₁ : ℤ) + ((subLeft X H j₁ + 1 : ℕ) : ℤ) ≤ 2 * (boxP2 X : ℤ) + 1 := by
    push_cast; omega
  have hgap_z : 7 * (d : ℤ) + 1 ≤ ((subLeft X H j' + 1 : ℕ) : ℤ) - (subRight X H j : ℤ) := by
    push_cast; omega
  have hsum2_z : 2 * (boxP1 X : ℤ) ≤ ((subLeft X H j' + 1 : ℕ) : ℤ) + (subRight X H j : ℤ) := by
    push_cast; omega
  have hlhs_le : (subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2 ≤
      (2 * (d : ℤ)) * (2 * (boxP2 X : ℤ) + 1) := by
    have hfac : (subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2 =
        ((subRight X H j₁ : ℤ) - ((subLeft X H j₁ + 1 : ℕ) : ℤ)) *
        ((subRight X H j₁ : ℤ) + ((subLeft X H j₁ + 1 : ℕ) : ℤ)) := by ring
    rw [hfac]
    have hnn2 : (0 : ℤ) ≤ (subRight X H j₁ : ℤ) + ((subLeft X H j₁ + 1 : ℕ) : ℤ) := by positivity
    have hnn1 : (0 : ℤ) ≤ 2 * (d : ℤ) := by positivity
    calc ((subRight X H j₁ : ℤ) - ((subLeft X H j₁ + 1 : ℕ) : ℤ)) *
          ((subRight X H j₁ : ℤ) + ((subLeft X H j₁ + 1 : ℕ) : ℤ))
        ≤ (2 * (d : ℤ)) * ((subRight X H j₁ : ℤ) + ((subLeft X H j₁ + 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right hspan_z hnn2
      _ ≤ (2 * (d : ℤ)) * (2 * (boxP2 X : ℤ) + 1) :=
          mul_le_mul_of_nonneg_left hsum1_z hnn1
  have hrhs_ge : (7 * (d : ℤ) + 1) * (2 * (boxP1 X : ℤ)) ≤
      ((subLeft X H j' + 1 : ℕ) : ℤ) ^ 2 - (subRight X H j : ℤ) ^ 2 := by
    have hfac : ((subLeft X H j' + 1 : ℕ) : ℤ) ^ 2 - (subRight X H j : ℤ) ^ 2 =
        (((subLeft X H j' + 1 : ℕ) : ℤ) - (subRight X H j : ℤ)) *
        (((subLeft X H j' + 1 : ℕ) : ℤ) + (subRight X H j : ℤ)) := by ring
    rw [hfac]
    have hnn1 : (0 : ℤ) ≤ 7 * (d : ℤ) + 1 := by positivity
    have hnn2 : (0 : ℤ) ≤ ((subLeft X H j' + 1 : ℕ) : ℤ) - (subRight X H j : ℤ) := by linarith
    calc (7 * (d : ℤ) + 1) * (2 * (boxP1 X : ℤ))
        ≤ (7 * (d : ℤ) + 1) * (((subLeft X H j' + 1 : ℕ) : ℤ) + (subRight X H j : ℤ)) :=
          mul_le_mul_of_nonneg_left hsum2_z hnn1
      _ ≤ (((subLeft X H j' + 1 : ℕ) : ℤ) - (subRight X H j : ℤ)) *
          (((subLeft X H j' + 1 : ℕ) : ℤ) + (subRight X H j : ℤ)) :=
          mul_le_mul_of_nonneg_right hgap_z (by linarith)
  have hmid : (2 * (d : ℤ)) * (2 * (boxP2 X : ℤ) + 1) < (7 * (d : ℤ) + 1) * (2 * (boxP1 X : ℤ)) := by
    have hP1z : (4 : ℤ) ≤ (boxP1 X : ℤ) := by exact_mod_cast hP1
    have hP23z : (boxP2 X : ℤ) ≤ 3 * (boxP1 X : ℤ) := by exact_mod_cast hP23
    have hdz : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    nlinarith
  linarith

private lemma card_crossesLinIneq_fixed_j1_le {X H : ℕ} {A B C : ℤ} {j₁ : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hLH : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hj₁ : j₁ < H) (hAB : |A| ≤ |B|) :
    letI := Classical.propDecidable
    ((Finset.range H).filter (fun j₂ => crossesLinIneq X H A B C j₁ j₂)).card ≤ 8 := by
  classical
  set S := (Finset.range H).filter (fun j₂ => crossesLinIneq X H A B C j₁ j₂)
  by_cases hS : S.Nonempty
  · by_cases hB0 : B = 0
    · exfalso
      have hA0 : A = 0 := by
        rw [hB0, abs_zero] at hAB
        exact abs_nonpos_iff.mp hAB
      rcases hS with ⟨j₂, hj₂⟩
      have hc := (Finset.mem_filter.mp hj₂).2
      rcases hc.1 with ⟨b₁, _, b₂, _, hle⟩
      rcases hc.2 with ⟨b₁', _, b₂', _, hgt⟩
      rw [hA0, hB0] at hle hgt
      linarith
    · set jmin := S.min' hS
      have hjmin_mem : jmin ∈ S := Finset.min'_mem S hS
      have hjmin_lt : jmin < H := Finset.mem_range.mp (Finset.mem_filter.mp hjmin_mem).1
      have hc_min : crossesLinIneq X H A B C j₁ jmin := (Finset.mem_filter.mp hjmin_mem).2
      have hsub : S ⊆ Finset.Ico jmin (jmin + 8) := by
        intro j₂ hj₂
        have hj₂_lt : j₂ < H := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
        have hge : jmin ≤ j₂ := Finset.min'_le S j₂ hj₂
        refine Finset.mem_Ico.mpr ⟨hge, ?_⟩
        by_contra hnotlt
        have hgap : jmin + 8 ≤ j₂ := by omega
        have hc₂ : crossesLinIneq X H A B C j₁ j₂ := (Finset.mem_filter.mp hj₂).2
        have hsq := subBox_sq_span_lt_gap hX hH hLH hj₁ hjmin_lt hj₂_lt hgap
        have hBpos_or_neg : 0 < B ∨ B < 0 := (lt_or_gt_of_ne hB0).symm
        rcases hBpos_or_neg with hBp | hBn
        · rcases hc_min.2 with ⟨b₁, hb₁, b₂, hb₂, hgt⟩
          rcases hc₂.1 with ⟨b₁', hb₁', b₂', hb₂', hle⟩
          simp only [Finset.mem_Icc] at hb₁ hb₂ hb₁' hb₂'
          have hb1_diff : |(b₁ : ℤ) ^ 2 - (b₁' : ℤ) ^ 2| ≤
              (subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2 := by
            have h1lo : ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2 ≤ (b₁ : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₁.1) 2
            have h1hi : (b₁ : ℤ) ^ 2 ≤ (subRight X H j₁ : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₁.2) 2
            have h2lo : ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2 ≤ (b₁' : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₁'.1) 2
            have h2hi : (b₁' : ℤ) ^ 2 ≤ (subRight X H j₁ : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₁'.2) 2
            rw [abs_le]; constructor <;> linarith
          have hb2_diff : ((subLeft X H j₂ + 1 : ℕ) : ℤ) ^ 2 - (subRight X H jmin : ℤ) ^ 2 ≤
              (b₂' : ℤ) ^ 2 - (b₂ : ℤ) ^ 2 := by
            have h2lo : ((subLeft X H j₂ + 1 : ℕ) : ℤ) ^ 2 ≤ (b₂' : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₂'.1) 2
            have h2hi : (b₂ : ℤ) ^ 2 ≤ (subRight X H jmin : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₂.2) 2
            linarith
          have hBabs : |B| = B := abs_of_pos hBp
          have hlt : B * ((b₂' : ℤ) ^ 2 - (b₂ : ℤ) ^ 2) < A * ((b₁ : ℤ) ^ 2 - (b₁' : ℤ) ^ 2) := by
            linarith
          have hA_le : A * ((b₁ : ℤ) ^ 2 - (b₁' : ℤ) ^ 2) ≤
              B * ((subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2) := by
            have h1 : A * ((b₁ : ℤ) ^ 2 - (b₁' : ℤ) ^ 2) ≤ |A| * |(b₁ : ℤ) ^ 2 - (b₁' : ℤ) ^ 2| := by
              rw [← abs_mul]; exact le_abs_self _
            have h2 : |A| * |(b₁ : ℤ) ^ 2 - (b₁' : ℤ) ^ 2| ≤
                B * |(b₁ : ℤ) ^ 2 - (b₁' : ℤ) ^ 2| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            have h3 : B * |(b₁ : ℤ) ^ 2 - (b₁' : ℤ) ^ 2| ≤
                B * ((subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2) :=
              mul_le_mul_of_nonneg_left hb1_diff hBp.le
            linarith
          have hB_ge : B * (((subLeft X H j₂ + 1 : ℕ) : ℤ) ^ 2 - (subRight X H jmin : ℤ) ^ 2) ≤
              B * ((b₂' : ℤ) ^ 2 - (b₂ : ℤ) ^ 2) :=
            mul_le_mul_of_nonneg_left hb2_diff hBp.le
          have hB_strict : B * ((subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2) <
              B * (((subLeft X H j₂ + 1 : ℕ) : ℤ) ^ 2 - (subRight X H jmin : ℤ) ^ 2) :=
            mul_lt_mul_of_pos_left hsq hBp
          linarith
        · rcases hc_min.1 with ⟨b₁, hb₁, b₂, hb₂, hle⟩
          rcases hc₂.2 with ⟨b₁', hb₁', b₂', hb₂', hgt⟩
          simp only [Finset.mem_Icc] at hb₁ hb₂ hb₁' hb₂'
          have hb1_diff : |(b₁' : ℤ) ^ 2 - (b₁ : ℤ) ^ 2| ≤
              (subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2 := by
            have h1lo : ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2 ≤ (b₁ : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₁.1) 2
            have h1hi : (b₁ : ℤ) ^ 2 ≤ (subRight X H j₁ : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₁.2) 2
            have h2lo : ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2 ≤ (b₁' : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₁'.1) 2
            have h2hi : (b₁' : ℤ) ^ 2 ≤ (subRight X H j₁ : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₁'.2) 2
            rw [abs_le]; constructor <;> linarith
          have hb2_diff : ((subLeft X H j₂ + 1 : ℕ) : ℤ) ^ 2 - (subRight X H jmin : ℤ) ^ 2 ≤
              (b₂' : ℤ) ^ 2 - (b₂ : ℤ) ^ 2 := by
            have h2lo : ((subLeft X H j₂ + 1 : ℕ) : ℤ) ^ 2 ≤ (b₂' : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₂'.1) 2
            have h2hi : (b₂ : ℤ) ^ 2 ≤ (subRight X H jmin : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb₂.2) 2
            linarith
          have hBabs : |B| = -B := abs_of_neg hBn
          have hnegBp : 0 < -B := by linarith
          have hlt : (-B) * ((b₂' : ℤ) ^ 2 - (b₂ : ℤ) ^ 2) < A * ((b₁' : ℤ) ^ 2 - (b₁ : ℤ) ^ 2) := by
            linarith
          have hA_le : A * ((b₁' : ℤ) ^ 2 - (b₁ : ℤ) ^ 2) ≤
              (-B) * ((subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2) := by
            have h1 : A * ((b₁' : ℤ) ^ 2 - (b₁ : ℤ) ^ 2) ≤ |A| * |(b₁' : ℤ) ^ 2 - (b₁ : ℤ) ^ 2| := by
              rw [← abs_mul]; exact le_abs_self _
            have h2 : |A| * |(b₁' : ℤ) ^ 2 - (b₁ : ℤ) ^ 2| ≤
                (-B) * |(b₁' : ℤ) ^ 2 - (b₁ : ℤ) ^ 2| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            have h3 : (-B) * |(b₁' : ℤ) ^ 2 - (b₁ : ℤ) ^ 2| ≤
                (-B) * ((subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2) :=
              mul_le_mul_of_nonneg_left hb1_diff hnegBp.le
            linarith
          have hB_ge : (-B) * (((subLeft X H j₂ + 1 : ℕ) : ℤ) ^ 2 - (subRight X H jmin : ℤ) ^ 2) ≤
              (-B) * ((b₂' : ℤ) ^ 2 - (b₂ : ℤ) ^ 2) :=
            mul_le_mul_of_nonneg_left hb2_diff hnegBp.le
          have hB_strict : (-B) * ((subRight X H j₁ : ℤ) ^ 2 - ((subLeft X H j₁ + 1 : ℕ) : ℤ) ^ 2) <
              (-B) * (((subLeft X H j₂ + 1 : ℕ) : ℤ) ^ 2 - (subRight X H jmin : ℤ) ^ 2) :=
            mul_lt_mul_of_pos_left hsq hnegBp
          linarith
      calc S.card ≤ (Finset.Ico jmin (jmin + 8)).card := Finset.card_le_card hsub
        _ = 8 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Universal linear boundary count: at most `8 * H` sub-boxes `(j1, j2)` in `H x H` can cross
    any single linear inequality `A * b1^2 + B * b2^2 <= C`. -/
lemma card_crossesLinIneq_le {X H : ℕ} (A B C : ℤ)
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hLH : 4 * H ≤ boxP2 X - (boxP1 X - 1)) :
    letI := Classical.propDecidable
    ((Finset.range H ×ˢ Finset.range H).filter
      (fun jj => crossesLinIneq X H A B C jj.1 jj.2)).card ≤ 8 * H := by
  classical
  by_cases hAB : |A| ≤ |B|
  · rw [Finset.card_filter, Finset.sum_product]
    calc (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          if crossesLinIneq X H A B C j₁ j₂ then 1 else 0)
        = ∑ j₁ ∈ Finset.range H,
          ((Finset.range H).filter (fun j₂ => crossesLinIneq X H A B C j₁ j₂)).card := by
          apply Finset.sum_congr rfl; intro j₁ _
          rw [Finset.card_filter]
      _ ≤ ∑ _j₁ ∈ Finset.range H, 8 :=
          Finset.sum_le_sum fun j₁ hj₁ =>
            card_crossesLinIneq_fixed_j1_le hX hH hLH (Finset.mem_range.mp hj₁) hAB
      _ = 8 * H := by simp [mul_comm]
  · have hBA : |B| ≤ |A| := by linarith
    have hsym : ∀ j₁ j₂ : ℕ, crossesLinIneq X H A B C j₁ j₂ ↔ crossesLinIneq X H B A C j₂ j₁ := by
      intro j₁ j₂; unfold crossesLinIneq
      constructor
      · rintro ⟨⟨b₁, hb₁, b₂, hb₂, hle⟩, ⟨b₁', hb₁', b₂', hb₂', hgt⟩⟩
        exact ⟨⟨b₂, hb₂, b₁, hb₁, by linarith⟩, ⟨b₂', hb₂', b₁', hb₁', by linarith⟩⟩
      · rintro ⟨⟨b₂, hb₂, b₁, hb₁, hle⟩, ⟨b₂', hb₂', b₁', hb₁', hgt⟩⟩
        exact ⟨⟨b₁, hb₁, b₂, hb₂, by linarith⟩, ⟨b₁', hb₁', b₂', hb₂', by linarith⟩⟩
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    calc (∑ j₂ ∈ Finset.range H, ∑ j₁ ∈ Finset.range H,
          if crossesLinIneq X H A B C j₁ j₂ then 1 else 0)
        = ∑ j₂ ∈ Finset.range H,
          ((Finset.range H).filter (fun j₁ => crossesLinIneq X H B A C j₂ j₁)).card := by
          apply Finset.sum_congr rfl; intro j₂ _
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl; intro j₁ _
          simp only [hsym j₁ j₂]
      _ ≤ ∑ _j₂ ∈ Finset.range H, 8 :=
          Finset.sum_le_sum fun j₂ hj₂ =>
            card_crossesLinIneq_fixed_j1_le hX hH hLH (Finset.mem_range.mp hj₂) hBA
      _ = 8 * H := by simp [mul_comm]

/-- For any `(w1, w2)`, at most `32 * H` sub-boxes `(j1, j2)` in `H x H` are boundary boxes for `inKBox`. -/
theorem card_boundaryBoxes_le {X z₀ H : ℕ} (w₁ w₂ : GaussianInt)
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hLH : 4 * H ≤ boxP2 X - (boxP1 X - 1)) :
    letI := Classical.propDecidable
    ((Finset.range H ×ˢ Finset.range H).filter
      (fun jj => isBoundaryBox X z₀ H w₁ w₂ jj.1 jj.2)).card ≤ 32 * H := by
  classical
  set Δ := detIm w₁ w₂
  set D := dotRe w₁ w₂
  set N₁ := w₁.norm
  set N₂ := w₂.norm
  set L : ℤ := if 0 < Δ then 2 * Δ else 2 * (boxK X : ℤ) * Δ
  set U : ℤ := if 0 < Δ then 2 * (boxK X : ℤ) * Δ else 2 * Δ
  -- inKBox is the conjunction of 4 linear inequalities A * b1^2 + B * b2^2 <= C
  have hiff : ∀ b₁ b₂ : ℕ, inKBox X w₁ w₂ b₁ b₂ ↔
      ((-D) * (b₁ : ℤ) ^ 2 + N₁ * (b₂ : ℤ) ^ 2 ≤ -L) ∧
      (D * (b₁ : ℤ) ^ 2 + (-N₁) * (b₂ : ℤ) ^ 2 ≤ U) ∧
      ((-N₂) * (b₁ : ℤ) ^ 2 + D * (b₂ : ℤ) ^ 2 ≤ -L) ∧
      (N₂ * (b₁ : ℤ) ^ 2 + (-D) * (b₂ : ℤ) ^ 2 ≤ U) := by
    intro b₁ b₂
    unfold inKBox inScaledRange
    change (if 0 < Δ then 2 * Δ ≤ D * (b₁ : ℤ) ^ 2 - N₁ * (b₂ : ℤ) ^ 2 ∧
            D * (b₁ : ℤ) ^ 2 - N₁ * (b₂ : ℤ) ^ 2 ≤ 2 * (boxK X : ℤ) * Δ
          else 2 * (boxK X : ℤ) * Δ ≤ D * (b₁ : ℤ) ^ 2 - N₁ * (b₂ : ℤ) ^ 2 ∧
            D * (b₁ : ℤ) ^ 2 - N₁ * (b₂ : ℤ) ^ 2 ≤ 2 * Δ) ∧
         (if 0 < Δ then 2 * Δ ≤ N₂ * (b₁ : ℤ) ^ 2 - D * (b₂ : ℤ) ^ 2 ∧
            N₂ * (b₁ : ℤ) ^ 2 - D * (b₂ : ℤ) ^ 2 ≤ 2 * (boxK X : ℤ) * Δ
          else 2 * (boxK X : ℤ) * Δ ≤ N₂ * (b₁ : ℤ) ^ 2 - D * (b₂ : ℤ) ^ 2 ∧
            N₂ * (b₁ : ℤ) ^ 2 - D * (b₂ : ℤ) ^ 2 ≤ 2 * Δ) ↔ _
    by_cases hΔ : 0 < Δ
    · have hL : L = 2 * Δ := ite_eq_left_iff.mpr (fun h => absurd hΔ h)
      have hU : U = 2 * (boxK X : ℤ) * Δ := ite_eq_left_iff.mpr (fun h => absurd hΔ h)
      rw [ite_eq_left_iff.mpr (fun h => absurd hΔ h), ite_eq_left_iff.mpr (fun h => absurd hΔ h), hL, hU]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · have hL : L = 2 * (boxK X : ℤ) * Δ := ite_eq_right_iff.mpr (fun h => absurd h hΔ)
      have hU : U = 2 * Δ := ite_eq_right_iff.mpr (fun h => absurd h hΔ)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hΔ), ite_eq_right_iff.mpr (fun h => absurd h hΔ), hL, hU]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set G := Finset.range H ×ˢ Finset.range H
  set S₁ := G.filter (fun jj => crossesLinIneq X H (-D) N₁ (-L) jj.1 jj.2)
  set S₂ := G.filter (fun jj => crossesLinIneq X H D (-N₁) U jj.1 jj.2)
  set S₃ := G.filter (fun jj => crossesLinIneq X H (-N₂) D (-L) jj.1 jj.2)
  set S₄ := G.filter (fun jj => crossesLinIneq X H N₂ (-D) U jj.1 jj.2)
  have hsub : G.filter (fun jj => isBoundaryBox X z₀ H w₁ w₂ jj.1 jj.2) ⊆
      S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro jj hjj
    have hmem := Finset.mem_filter.mp hjj
    rcases hmem.2 with ⟨hnint, hnext⟩
    unfold isInteriorBox at hnint; push_neg at hnint
    unfold isExteriorBox at hnext; push_neg at hnext
    rcases hnint with ⟨b₁', hb₁', b₂', hb₂', hfail⟩
    rcases hnext with ⟨b₁, hb₁, b₂, hb₂, hpass⟩
    have hb1I : b₁ ∈ Finset.Icc (subLeft X H jj.1 + 1) (subRight X H jj.1) := by
      rw [subRoughs, mem_roughInterval_iff] at hb₁; exact Finset.mem_Icc.mpr ⟨hb₁.1, hb₁.2.1⟩
    have hb2I : b₂ ∈ Finset.Icc (subLeft X H jj.2 + 1) (subRight X H jj.2) := by
      rw [subRoughs, mem_roughInterval_iff] at hb₂; exact Finset.mem_Icc.mpr ⟨hb₂.1, hb₂.2.1⟩
    have hb1I' : b₁' ∈ Finset.Icc (subLeft X H jj.1 + 1) (subRight X H jj.1) := by
      rw [subRoughs, mem_roughInterval_iff] at hb₁'; exact Finset.mem_Icc.mpr ⟨hb₁'.1, hb₁'.2.1⟩
    have hb2I' : b₂' ∈ Finset.Icc (subLeft X H jj.2 + 1) (subRight X H jj.2) := by
      rw [subRoughs, mem_roughInterval_iff] at hb₂'; exact Finset.mem_Icc.mpr ⟨hb₂'.1, hb₂'.2.1⟩
    rw [hiff] at hpass hfail
    rcases hpass with ⟨hp1, hp2, hp3, hp4⟩
    by_cases hf1 : (-D) * (b₁' : ℤ) ^ 2 + N₁ * (b₂' : ℤ) ^ 2 ≤ -L
    · by_cases hf2 : D * (b₁' : ℤ) ^ 2 + (-N₁) * (b₂' : ℤ) ^ 2 ≤ U
      · by_cases hf3 : (-N₂) * (b₁' : ℤ) ^ 2 + D * (b₂' : ℤ) ^ 2 ≤ -L
        · have hf4 : U < N₂ * (b₁' : ℤ) ^ 2 + (-D) * (b₂' : ℤ) ^ 2 := by
            by_contra h4; push_neg at h4; exact hfail ⟨hf1, hf2, hf3, h4⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hmem.1, ⟨⟨b₁, hb1I, b₂, hb2I, hp4⟩, ⟨b₁', hb1I', b₂', hb2I', hf4⟩⟩⟩)
        · push_neg at hf3
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hmem.1, ⟨⟨b₁, hb1I, b₂, hb2I, hp3⟩, ⟨b₁', hb1I', b₂', hb2I', hf3⟩⟩⟩))
      · push_neg at hf2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr
            ⟨hmem.1, ⟨⟨b₁, hb1I, b₂, hb2I, hp2⟩, ⟨b₁', hb1I', b₂', hb2I', hf2⟩⟩⟩)))
    · push_neg at hf1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr
          ⟨hmem.1, ⟨⟨b₁, hb1I, b₂, hb2I, hp1⟩, ⟨b₁', hb1I', b₂', hb2I', hf1⟩⟩⟩)))
  calc (G.filter (fun jj => isBoundaryBox X z₀ H w₁ w₂ jj.1 jj.2)).card
      ≤ (S₁ ∪ S₂ ∪ S₃ ∪ S₄).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card + S₃.card + S₄.card := by
        have h1 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
        have h2 := Finset.card_union_le (S₁ ∪ S₂) S₃
        have h3 := Finset.card_union_le S₁ S₂
        omega
    _ ≤ 8 * H + 8 * H + 8 * H + 8 * H := by
        have c1 : S₁.card ≤ 8 * H := by convert card_crossesLinIneq_le (-D) N₁ (-L) hX hH hLH
        have c2 : S₂.card ≤ 8 * H := by convert card_crossesLinIneq_le D (-N₁) U hX hH hLH
        have c3 : S₃.card ≤ 8 * H := by convert card_crossesLinIneq_le (-N₂) D (-L) hX hH hLH
        have c4 : S₄.card ≤ 8 * H := by convert card_crossesLinIneq_le N₂ (-D) U hX hH hLH
        omega
    _ = 32 * H := by ring

end LinearBoundaryCounting

section CoprimeCongruenceSplit

/-- For a primitive `w2` satisfying `gaussPairCong2 q lam2 w1 w2`, `lam2` is coprime to `q`. -/
lemma coprime_lam2_of_gaussPairCong2 {q lam₂ : ℕ} {w₁ w₂ : GaussianInt}
    (hprim2 : IsPrimitive w₂) (hq : 1 ≤ q) (hcong : gaussPairCong2 q lam₂ w₁ w₂) :
    Nat.Coprime lam₂ q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set g := Nat.gcd lam₂ q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right lam₂ (by omega)
  have hg_ne1 : g ≠ 1 := hne
  have hg_gt1 : 1 < g := by omega
  have hg_dvd_lam : (g : ℤ) ∣ (lam₂ : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left lam₂ q)
  have hg_dvd_q : (g : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right lam₂ q)
  have hre_q : (q : ℤ) ∣ (w₂.re - (lam₂ : ℤ) * w₁.re) :=
    dvd_trans (by exact_mod_cast (dvd_mul_left q 2)) hcong.2.1
  have hg_re : (g : ℤ) ∣ w₂.re := by
    have h1 : (g : ℤ) ∣ (w₂.re - (lam₂ : ℤ) * w₁.re) := dvd_trans hg_dvd_q hre_q
    have h2 : (g : ℤ) ∣ (lam₂ : ℤ) * w₁.re := dvd_mul_of_dvd_left hg_dvd_lam w₁.re
    have := dvd_add h1 h2
    simpa using this
  have hg_im : (g : ℤ) ∣ w₂.im := by
    have h1 : (g : ℤ) ∣ (w₂.im - (lam₂ : ℤ) * w₁.im) := dvd_trans hg_dvd_q hcong.2.2
    have h2 : (g : ℤ) ∣ (lam₂ : ℤ) * w₁.im := dvd_mul_of_dvd_left hg_dvd_lam w₁.im
    have := dvd_add h1 h2
    simpa using this
  have hg_re_n : g ∣ w₂.re.natAbs := Int.ofNat_dvd_left.mp hg_re
  have hg_im_n : g ∣ w₂.im.natAbs := Int.ofNat_dvd_left.mp hg_im
  have hg_gcd : g ∣ Nat.gcd w₂.re.natAbs w₂.im.natAbs := Nat.dvd_gcd hg_re_n hg_im_n
  have hprim' : Nat.gcd w₂.re.natAbs w₂.im.natAbs = 1 := hprim2
  rw [hprim'] at hg_gcd
  have := Nat.le_of_dvd (by norm_num) hg_gcd
  omega

/-- For odd `b1, b2` and `Nat.Coprime lam2 q`, if `(2*q) | (b2^2 - lam2 * b1^2)` then
    `Nat.Coprime b1 (2*q) <-> Nat.Coprime b2 (2*q)`. -/
lemma coprime_iff_of_cong2 {q lam₂ b₁ b₂ : ℕ}
    (hb₁ : Odd b₁) (hb₂ : Odd b₂) (hlam : Nat.Coprime lam₂ q)
    (hdvd : ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)) :
    Nat.Coprime b₁ (2 * q) ↔ Nat.Coprime b₂ (2 * q) := by
  have hcop2_1 : Nat.Coprime b₁ 2 := Nat.Coprime.symm (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
    (fun h => by rcases hb₁ with ⟨k, rfl⟩; omega))
  have hcop2_2 : Nat.Coprime b₂ 2 := Nat.Coprime.symm (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
    (fun h => by rcases hb₂ with ⟨k, rfl⟩; omega))
  have hqdvd : (q : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) :=
    dvd_trans (by exact_mod_cast (dvd_mul_left q 2)) hdvd
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨_, hq1⟩ => ⟨hcop2_2, ?_⟩, fun ⟨_, hq2⟩ => ⟨hcop2_1, ?_⟩⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpb₂ : p ∣ b₂ := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpq : p ∣ q := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpb₂_z : (p : ℤ) ∣ (b₂ : ℤ) ^ 2 := dvd_pow (Int.ofNat_dvd.mpr hpb₂) (by norm_num)
    have hp_sub : (p : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) :=
      dvd_trans (Int.ofNat_dvd.mpr hpq) hqdvd
    have hp_prod : (p : ℤ) ∣ (lam₂ : ℤ) * (b₁ : ℤ) ^ 2 := by
      have := dvd_sub hpb₂_z hp_sub; simpa using this
    have hp_prod_n : p ∣ lam₂ * b₁ ^ 2 := by exact_mod_cast hp_prod
    rcases hp.dvd_mul.mp hp_prod_n with hplam | hpb1sq
    · have : p ∣ Nat.gcd lam₂ q := Nat.dvd_gcd hplam hpq
      rw [hlam.gcd_eq_one] at this; exact hp.not_dvd_one this
    · have hpb1 : p ∣ b₁ := hp.dvd_of_dvd_pow hpb1sq
      have : p ∣ Nat.gcd b₁ q := Nat.dvd_gcd hpb1 hpq
      rw [hq1.gcd_eq_one] at this; exact hp.not_dvd_one this
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpb₁ : p ∣ b₁ := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpq : p ∣ q := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpb₁_z : (p : ℤ) ∣ (lam₂ : ℤ) * (b₁ : ℤ) ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hpb₁) (by norm_num)) _
    have hp_sub : (p : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) :=
      dvd_trans (Int.ofNat_dvd.mpr hpq) hqdvd
    have hp_b2sq : (p : ℤ) ∣ (b₂ : ℤ) ^ 2 := by
      have := dvd_add hp_sub hpb₁_z; simpa using this
    have hp_b2sq_n : p ∣ b₂ ^ 2 := by exact_mod_cast hp_b2sq
    have hpb2 : p ∣ b₂ := hp.dvd_of_dvd_pow hp_b2sq_n
    have : p ∣ Nat.gcd b₂ q := Nat.dvd_gcd hpb2 hpq
    rw [hq2.gcd_eq_one] at this; exact hp.not_dvd_one this

/-- Rewrite the coprime congruence count between two finite sets `A1, A2` as a sum of `setPairCount`
    over the square roots `u` of `lam2` modulo `m`. -/
lemma coprime_cong_count_eq_sum_setPairCount (A₁ A₂ : Finset ℕ) {m lam : ℕ} (hm : 1 ≤ m) :
    ((A₁ ×ˢ A₂).filter (fun bb =>
      Nat.Coprime bb.1 m ∧ Nat.Coprime bb.2 m ∧
      (m : ℤ) ∣ ((bb.2 : ℤ) ^ 2 - (lam : ℤ) * (bb.1 : ℤ) ^ 2))).card =
    ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m ∧ u ^ 2 % m = lam % m),
      setPairCount A₁ A₂ m u := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  rw [Finset.card_filter, Finset.sum_product]
  have hrhs : (∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m ∧ u ^ 2 % m = lam % m),
      setPairCount A₁ A₂ m u) =
      ∑ b₁ ∈ A₁, ∑ b₂ ∈ A₂,
        ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m ∧ u ^ 2 % m = lam % m),
          if Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m ∧ (b₂ : ZMod m) = (u : ZMod m) * (b₁ : ZMod m)
          then 1 else 0 := by
    have hsp : ∀ u : ℕ, setPairCount A₁ A₂ m u =
        ∑ b₁ ∈ A₁, ∑ b₂ ∈ A₂,
          if Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m ∧ (b₂ : ZMod m) = (u : ZMod m) * (b₁ : ZMod m)
          then 1 else 0 := by
      intro u
      unfold setPairCount
      dsimp only
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b₁ _
      by_cases h1 : Nat.Coprime b₁ m
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b₂ _
        by_cases h2 : Nat.Coprime b₂ m
        · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
          by_cases h3 : (b₂ : ZMod m) = (u : ZMod m) * (b₁ : ZMod m)
          · rw [ite_eq_left_iff.mpr (fun h => absurd h3 h),
                ite_eq_left_iff.mpr (fun h => absurd ⟨h1, h2, h3⟩ h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h3),
                ite_eq_right_iff.mpr (fun h => absurd h.2.2 h3)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h2),
              ite_eq_right_iff.mpr (fun h => absurd h.2.1 h2)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
        symm; apply Finset.sum_eq_zero; intro b₂ _
        exact ite_eq_right_iff.mpr (fun h => absurd h.1 h1)
    simp_rw [hsp]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b₁ _
    rw [Finset.sum_comm]
  rw [hrhs]
  apply Finset.sum_congr rfl; intro b₁ _
  apply Finset.sum_congr rfl; intro b₂ _
  by_cases hcop : Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m
  · have hu1 : IsUnit (b₁ : ZMod m) := (ZMod.isUnit_iff_coprime b₁ m).mpr hcop.1
    have hu2 : IsUnit (b₂ : ZMod m) := (ZMod.isUnit_iff_coprime b₂ m).mpr hcop.2
    rcases hu1 with ⟨u1, hu1⟩
    set r : ZMod m := (b₂ : ZMod m) * (u1⁻¹ : (ZMod m)ˣ)
    set u0 : ℕ := r.val
    have hu0_lt : u0 < m := ZMod.val_lt r
    have hu0_cast : (u0 : ZMod m) = r := ZMod.natCast_zmod_val r
    have hu0_cop : Nat.Coprime u0 m := by
      rw [← ZMod.isUnit_iff_coprime, hu0_cast]
      exact hu2.mul (Units.isUnit _)
    have hmul_u0 : (b₂ : ZMod m) = (u0 : ZMod m) * (b₁ : ZMod m) := by
      rw [hu0_cast, ← hu1]; simp [r, mul_assoc]
    have huniq_u : ∀ u ∈ Finset.range m,
        (b₂ : ZMod m) = (u : ZMod m) * (b₁ : ZMod m) ↔ u = u0 := by
      intro u hu
      have hu_lt : u < m := Finset.mem_range.mp hu
      constructor
      · intro heq
        have h1 : (u : ZMod m) = r := by
          have : (u : ZMod m) * (u1 : ZMod m) = (b₂ : ZMod m) := by rw [hu1]; exact heq.symm
          calc (u : ZMod m) = (u : ZMod m) * (u1 : ZMod m) * (u1⁻¹ : (ZMod m)ˣ) := by
                simp [mul_assoc]
            _ = (b₂ : ZMod m) * (u1⁻¹ : (ZMod m)ˣ) := by rw [this]
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt hu_lt] at hv
        exact hv
      · rintro rfl; exact hmul_u0
    have hsq_iff : (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam : ℤ) * (b₁ : ℤ) ^ 2) ↔ u0 ^ 2 % m = lam % m := by
      have h1 : (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam : ℤ) * (b₁ : ℤ) ^ 2) ↔
          (((b₂ : ℤ) ^ 2 - (lam : ℤ) * (b₁ : ℤ) ^ 2 : ℤ) : ZMod m) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).symm
      rw [h1]; push_cast
      rw [sub_eq_zero, hmul_u0, mul_pow]
      have hcancel : (u0 : ZMod m) ^ 2 * (b₁ : ZMod m) ^ 2 = (lam : ZMod m) * (b₁ : ZMod m) ^ 2 ↔
          (u0 : ZMod m) ^ 2 = (lam : ZMod m) := by
        constructor
        · intro heq
          have hu1sq : IsUnit ((b₁ : ZMod m) ^ 2) := by
            rw [← hu1]; exact (Units.isUnit u1).pow 2
          rcases hu1sq with ⟨v, hv⟩
          calc (u0 : ZMod m) ^ 2 = (u0 : ZMod m) ^ 2 * (v : ZMod m) * (v⁻¹ : (ZMod m)ˣ) := by
                simp [mul_assoc]
            _ = (lam : ZMod m) * (v : ZMod m) * (v⁻¹ : (ZMod m)ˣ) := by rw [hv, heq]
            _ = (lam : ZMod m) := by simp [mul_assoc]
        · intro heq; rw [heq]
      rw [hcancel]
      have hcast : ((u0 ^ 2 : ℕ) : ZMod m) = (u0 : ZMod m) ^ 2 := by push_cast; rfl
      rw [← hcast, ZMod.natCast_eq_natCast_iff']
    by_cases hsq : u0 ^ 2 % m = lam % m
    · have hdvd : (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam : ℤ) * (b₁ : ℤ) ^ 2) := hsq_iff.mpr hsq
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hcop.1, hcop.2, hdvd⟩ h)]
      have hu0_mem : u0 ∈ (Finset.range m).filter (fun u => Nat.Coprime u m ∧ u ^ 2 % m = lam % m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu0_lt, hu0_cop, hsq⟩
      rw [Finset.sum_eq_single u0]
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hcop.1, hcop.2, hmul_u0⟩ h)]
      · intro u hu hne
        have hu_r : u ∈ Finset.range m := (Finset.mem_filter.mp hu).1
        rw [ite_eq_right_iff.mpr (fun h => absurd ((huniq_u u hu_r).mp h.2.2) hne)]
      · intro hnot; exact absurd hu0_mem hnot
    · have hndvd : ¬ (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam : ℤ) * (b₁ : ℤ) ^ 2) := mt hsq_iff.mp hsq
      rw [ite_eq_right_iff.mpr (fun h => absurd h.2.2 hndvd)]
      symm; apply Finset.sum_eq_zero; intro u hu
      have hu_m := Finset.mem_filter.mp hu
      rw [ite_eq_right_iff.mpr (fun h => by
        have heq := (huniq_u u hu_m.1).mp h.2.2
        subst heq; exact absurd hu_m.2.2 hsq)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1⟩ hcop)]
    symm; apply Finset.sum_eq_zero; intro u _
    rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1⟩ hcop)]

/-- Elementary upper bound on the number of primes in `subPrimes X H j` not coprime to `m`. -/
lemma card_subPrimes_noncoprime_le {X H j m : ℕ} (hm : 1 ≤ m) :
    ((subPrimes X H j).card : ℝ) - (coprimeCard (subPrimes X H j) m : ℝ) ≤ (Nat.log 2 m : ℝ) := by
  classical
  have hsub : (subPrimes X H j).filter (fun p => Nat.Coprime p m) ⊆ subPrimes X H j :=
    Finset.filter_subset _ _
  have hcompl : (subPrimes X H j).card - coprimeCard (subPrimes X H j) m =
      ((subPrimes X H j).filter (fun p => ¬ Nat.Coprime p m)).card := by
    unfold coprimeCard
    have hadd := Finset.card_filter_add_card_filter_not (s := subPrimes X H j) (p := fun p => Nat.Coprime p m)
    omega
  have hle_nat : ((subPrimes X H j).filter (fun p => ¬ Nat.Coprime p m)).card ≤ Nat.log 2 m := by
    have hinc : (subPrimes X H j).filter (fun p => ¬ Nat.Coprime p m) ⊆ m.primeFactors := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpp : Nat.Prime p := by
        have hp1 := hp'.1
        unfold subPrimes at hp1
        simp only [Finset.mem_filter] at hp1
        exact hp1.2
      have hpdvd : p ∣ m := by
        by_contra hnd
        exact hp'.2 (hpp.coprime_iff_not_dvd.mpr hnd)
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, by omega⟩
    calc ((subPrimes X H j).filter (fun p => ¬ Nat.Coprime p m)).card
        ≤ m.primeFactors.card := Finset.card_le_card hinc
      _ ≤ Nat.log 2 m := by
        have hpow : 2 ^ m.primeFactors.card ≤ m := by
          calc 2 ^ m.primeFactors.card
              = ∏ _p ∈ m.primeFactors, 2 := by simp
            _ ≤ ∏ p ∈ m.primeFactors, p :=
                Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
            _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
        exact Nat.le_log_of_pow_le (by norm_num) hpow
  have hle_sub : coprimeCard (subPrimes X H j) m ≤ (subPrimes X H j).card := by
    unfold coprimeCard; exact Finset.card_le_card hsub
  have hcast : ((subPrimes X H j).card : ℝ) - (coprimeCard (subPrimes X H j) m : ℝ) =
      (((subPrimes X H j).card - coprimeCard (subPrimes X H j) m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle_sub]
  rw [hcast, hcompl]
  exact_mod_cast hle_nat

/-- Elementary upper bound on the number of `z0`-rough integers in `subRoughs X z0 H j` not coprime
    to `2 * q` (each must be divisible by some prime factor `p >= z0` of `q`). -/
lemma card_subRoughs_noncoprime_le {X z₀ H j q : ℕ}
    (hz₀ : 3 ≤ z₀) (hH : 1 ≤ H) (hq : 1 ≤ q) :
    ((subRoughs X z₀ H j).card : ℝ) - (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ) ≤
      (Nat.log 2 q : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H + 1 : ℕ) / (z₀ : ℝ) + 1) := by
  classical
  have hsub : (subRoughs X z₀ H j).filter (fun b => Nat.Coprime b (2 * q)) ⊆ subRoughs X z₀ H j :=
    Finset.filter_subset _ _
  have hle_sub : coprimeCard (subRoughs X z₀ H j) (2 * q) ≤ (subRoughs X z₀ H j).card := by
    unfold coprimeCard; exact Finset.card_le_card hsub
  have hcompl : (subRoughs X z₀ H j).card - coprimeCard (subRoughs X z₀ H j) (2 * q) =
      ((subRoughs X z₀ H j).filter (fun b => ¬ Nat.Coprime b (2 * q))).card := by
    unfold coprimeCard
    have hadd := Finset.card_filter_add_card_filter_not (s := subRoughs X z₀ H j) (p := fun b => Nat.Coprime b (2 * q))
    omega
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set P := q.primeFactors.filter (fun p => z₀ ≤ p)
  have hcover : (subRoughs X z₀ H j).filter (fun b => ¬ Nat.Coprime b (2 * q)) ⊆
      P.biUnion (fun p => (Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter (fun b => p ∣ b)) := by
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hr := mem_roughInterval_iff.mp hb'.1
    have hnot2 : ¬ 2 ∣ b := hr.2.2 2 Nat.prime_two (by omega)
    have hcop2 : Nat.Coprime b 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    have hnotq : ¬ Nat.Coprime b q := fun hq' => hb'.2 (Nat.coprime_mul_iff_right.mpr ⟨hcop2, hq'⟩)
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by rwa [Nat.coprime_iff_gcd_eq_one] at hnotq)
    have hpb : p ∣ b := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpq : p ∣ q := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpz : z₀ ≤ p := by
      by_contra hlt; exact hr.2.2 p hp (by omega) hpb
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩, hpz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.1, hr.2.1⟩, hpb⟩⟩
  have hcard_p : ∀ p ∈ P,
      (((Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter (fun b => p ∣ b)).card : ℝ) ≤
        (W : ℝ) / (z₀ : ℝ) + 1 := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp'.1).pos
    have hmul_card : ((Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter (fun b => p ∣ b)).card ≤
        (subRight X H j - subLeft X H j) / p + 1 := by
      -- Map b = p * k to k in Icc (subLeft / p + 1) (subRight / p)
      have hinj : ((Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter (fun b => p ∣ b)).card ≤
          (Finset.Icc (subLeft X H j / p + 1) (subRight X H j / p)).card := by
        apply Finset.card_le_card_of_injOn (fun b => b / p)
        · intro b hb
          have hb' := Finset.mem_filter.mp hb
          have hI := Finset.mem_Icc.mp hb'.1
          rcases hb'.2 with ⟨k, rfl⟩
          dsimp only
          rw [Nat.mul_div_cancel_left k hp_pos, Finset.mem_coe, Finset.mem_Icc]
          constructor
          · have h1 : subLeft X H j / p * p ≤ subLeft X H j := Nat.div_mul_le_self _ _
            have h2 : subLeft X H j / p < k := by nlinarith
            omega
          · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)
        · intro b₁ hb₁ b₂ hb₂ heq
          rcases (Finset.mem_filter.mp hb₁).2 with ⟨k₁, rfl⟩
          rcases (Finset.mem_filter.mp hb₂).2 with ⟨k₂, rfl⟩
          dsimp only at heq
          rw [Nat.mul_div_cancel_left k₁ hp_pos, Nat.mul_div_cancel_left k₂ hp_pos] at heq
          rw [heq]
      refine hinj.trans ?_
      have hcard_Icc : (Finset.Icc (subLeft X H j / p + 1) (subRight X H j / p)).card =
          subRight X H j / p + 1 - (subLeft X H j / p + 1) := Nat.card_Icc _ _
      rw [hcard_Icc]
      have hdiv_le : subRight X H j / p ≤ subLeft X H j / p + (subRight X H j - subLeft X H j) / p + 1 := by
        have hLR := subLeft_le_subRight X H j
        have h1 := Nat.div_add_mod (subLeft X H j) p
        have h2 := Nat.div_add_mod (subRight X H j - subLeft X H j) p
        have hm1 := Nat.mod_lt (subLeft X H j) hp_pos
        have hm2 := Nat.mod_lt (subRight X H j - subLeft X H j) hp_pos
        have hlt : subRight X H j < (subLeft X H j / p + (subRight X H j - subLeft X H j) / p + 2) * p := by
          have : (subLeft X H j / p + (subRight X H j - subLeft X H j) / p + 2) * p =
              p * (subLeft X H j / p) + p * ((subRight X H j - subLeft X H j) / p) + 2 * p := by ring
          omega
        have := (Nat.div_lt_iff_lt_mul hp_pos).mpr hlt
        omega
      set a1 := subLeft X H j / p
      set a2 := subRight X H j / p
      set a3 := (subRight X H j - subLeft X H j) / p
      change a2 ≤ a1 + a3 + 1 at hdiv_le
      change a2 + 1 - (a1 + 1) ≤ a3 + 1
      exact Nat.sub_le_of_le_add (by linarith [hdiv_le])
    have hW_ge : subRight X H j - subLeft X H j ≤ W := subRight_sub_subLeft_le hH
    have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
    have hp_r : (z₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.2
    have hdiv_r : (((subRight X H j - subLeft X H j) / p : ℕ) : ℝ) ≤ (W : ℝ) / (z₀ : ℝ) := by
      have h1 : (((subRight X H j - subLeft X H j) / p : ℕ) : ℝ) ≤
          ((subRight X H j - subLeft X H j : ℕ) : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hp_pos)]
        exact_mod_cast Nat.div_mul_le_self _ _
      have h2 : ((subRight X H j - subLeft X H j : ℕ) : ℝ) / (p : ℝ) ≤ (W : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hW_ge) (by positivity)
      have h3 : (W : ℝ) / (p : ℝ) ≤ (W : ℝ) / (z₀ : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hz_pos hp_r
      linarith
    have hcast : (((Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter (fun b => p ∣ b)).card : ℝ) ≤
        (((subRight X H j - subLeft X H j) / p + 1 : ℕ) : ℝ) := by exact_mod_cast hmul_card
    push_cast at hcast
    linarith
  have hP_card : P.card ≤ Nat.log 2 q := by
    have h1 : P.card ≤ q.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : 2 ^ q.primeFactors.card ≤ q := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    exact h1.trans (Nat.le_log_of_pow_le (by norm_num) h2)
  have hcast : ((subRoughs X z₀ H j).card : ℝ) - (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ) =
      (((subRoughs X z₀ H j).card - coprimeCard (subRoughs X z₀ H j) (2 * q) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle_sub]
  rw [hcast, hcompl]
  calc (((subRoughs X z₀ H j).filter (fun b => ¬ Nat.Coprime b (2 * q))).card : ℝ)
      ≤ ((P.biUnion (fun p => (Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter (fun b => p ∣ b))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ p ∈ P, (((Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter (fun b => p ∣ b)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, ((W : ℝ) / (z₀ : ℝ) + 1) := Finset.sum_le_sum hcard_p
    _ = (P.card : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hP_card) (by positivity)

/-- Cancellation of the main term in the coprime part of `subBoxCongSum`: the difference
    `coprimeCard (subPrimes j) (2*q) - piecewiseWeight j * coprimeCard (subRoughs j) (2*q)`
    is bounded by the tiny non-coprime defect. -/
lemma abs_coprime_main_defect_le {X z₀ H j q : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hz_le : z₀ ≤ boxP1 X) (hH : 1 ≤ H) (hq : 1 ≤ q) :
    |(coprimeCard (subPrimes X H j) (2 * q) : ℝ) -
      piecewiseWeight X z₀ H j * (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ)| ≤
      (Nat.log 2 (2 * q) : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H + 1 : ℕ) / (z₀ : ℝ) + 2) := by
  have hpw_nn : 0 ≤ piecewiseWeight X z₀ H j := piecewiseWeight_nonneg X z₀ H j
  have hpw_le : piecewiseWeight X z₀ H j ≤ 1 := piecewiseWeight_le_one hX hz_le
  have hzero : ((subPrimes X H j).card : ℝ) -
      piecewiseWeight X z₀ H j * ((subRoughs X z₀ H j).card : ℝ) = 0 := by
    unfold piecewiseWeight
    split_ifs with h0
    · have hsub := subPrimes_subset_subRoughs (H := H) (j := j) hX hz_le
      have hp0 : (subPrimes X H j).card = 0 := Nat.eq_zero_of_le_zero (by rw [← h0]; exact Finset.card_le_card hsub)
      simp [hp0, h0]
    · have hne : ((subRoughs X z₀ H j).card : ℝ) ≠ 0 := by exact_mod_cast h0
      field_simp; ring
  have hrew : (coprimeCard (subPrimes X H j) (2 * q) : ℝ) -
      piecewiseWeight X z₀ H j * (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ) =
      piecewiseWeight X z₀ H j * (((subRoughs X z₀ H j).card : ℝ) - (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ)) -
      (((subPrimes X H j).card : ℝ) - (coprimeCard (subPrimes X H j) (2 * q) : ℝ)) := by
    linarith
  rw [hrew]
  have hp_nn : 0 ≤ ((subPrimes X H j).card : ℝ) - (coprimeCard (subPrimes X H j) (2 * q) : ℝ) := by
    have : coprimeCard (subPrimes X H j) (2 * q) ≤ (subPrimes X H j).card := by
      unfold coprimeCard; exact Finset.card_le_card (Finset.filter_subset _ _)
    have : (coprimeCard (subPrimes X H j) (2 * q) : ℝ) ≤ ((subPrimes X H j).card : ℝ) := by exact_mod_cast this
    linarith
  have hr_nn : 0 ≤ ((subRoughs X z₀ H j).card : ℝ) - (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ) := by
    have : coprimeCard (subRoughs X z₀ H j) (2 * q) ≤ (subRoughs X z₀ H j).card := by
      unfold coprimeCard; exact Finset.card_le_card (Finset.filter_subset _ _)
    have : (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ) ≤ ((subRoughs X z₀ H j).card : ℝ) := by exact_mod_cast this
    linarith
  have hp_le := card_subPrimes_noncoprime_le (X := X) (H := H) (j := j) (m := 2 * q) (by omega)
  have hr_le := card_subRoughs_noncoprime_le (X := X) (z₀ := z₀) (H := H) (j := j) (q := q) hz₀ hH hq
  have hlog_le : (Nat.log 2 q : ℝ) ≤ (Nat.log 2 (2 * q) : ℝ) := by
    exact_mod_cast Nat.log_mono_right (by omega : q ≤ 2 * q)
  have h1 : |piecewiseWeight X z₀ H j *
      (((subRoughs X z₀ H j).card : ℝ) - (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ)) -
      (((subPrimes X H j).card : ℝ) - (coprimeCard (subPrimes X H j) (2 * q) : ℝ))| ≤
      piecewiseWeight X z₀ H j *
        (((subRoughs X z₀ H j).card : ℝ) - (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ)) +
      (((subPrimes X H j).card : ℝ) - (coprimeCard (subPrimes X H j) (2 * q) : ℝ)) := by
    rw [abs_le]
    have hprod_nn : 0 ≤ piecewiseWeight X z₀ H j *
        (((subRoughs X z₀ H j).card : ℝ) - (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ)) :=
      mul_nonneg hpw_nn hr_nn
    constructor <;> linarith
  have h2 : piecewiseWeight X z₀ H j *
      (((subRoughs X z₀ H j).card : ℝ) - (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ)) ≤
      ((subRoughs X z₀ H j).card : ℝ) - (coprimeCard (subRoughs X z₀ H j) (2 * q) : ℝ) := by
    nlinarith
  have h3 : (Nat.log 2 q : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H + 1 : ℕ) / (z₀ : ℝ) + 1) ≤
      (Nat.log 2 (2 * q) : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H + 1 : ℕ) / (z₀ : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hlog_le (by positivity)
  linarith

end CoprimeCongruenceSplit

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
