import Mathlib


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/BdgWooley2016VinogradovMeanValueMainConjecture/Orthogonality.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
open scoped BigOperators ComplexConjugate

namespace GoldbachVMVT

noncomputable def solutionCount (k s X : ℕ) : ℕ :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset ((Fin s → Fin X) × (Fin s → Fin X))).filter
    (fun xy : (Fin s → Fin X) × (Fin s → Fin X) =>
      ∀ j ∈ Finset.Icc 1 k,
        (∑ i : Fin s, (((xy.1 i).val + 1) ^ j)) =
        (∑ i : Fin s, (((xy.2 i).val + 1) ^ j)))).card

private def dot {k Q : ℕ} (a : Fin k → ZMod Q) : (Fin k → ZMod Q) →+ ZMod Q where
  toFun v := ∑ j, a j * v j
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

noncomputable def character {k Q : ℕ} [NeZero Q] (a : Fin k → ZMod Q) :
    AddChar (Fin k → ZMod Q) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (dot a)

private theorem character_swap {k Q : ℕ} [NeZero Q] (a v : Fin k → ZMod Q) :
    character a v = character v a := by
  simp [character, dot, mul_comm]

theorem norm_character {k Q : ℕ} [NeZero Q] (a v : Fin k → ZMod Q) :
    ‖character a v‖ = 1 := by
  simpa only [character, AddChar.compAddMonoidHom_apply, ZMod.stdAddChar_apply]
    using Circle.norm_coe (ZMod.toCircle (dot a v))

private theorem conj_character {k Q : ℕ} [NeZero Q] (a v : Fin k → ZMod Q) :
    conj (character a v) = character a (-v) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (norm_character a v)).symm

private theorem sum_character {k Q : ℕ} [NeZero Q] (v : Fin k → ZMod Q) :
    (∑ a, character a v) = if v = 0 then (Q : ℂ) ^ k else 0 := by
  classical
  simp_rw [character_swap _ v]
  by_cases hv : v = 0
  · simp [hv, character, dot]
  · simp only [hv, ite_false, AddChar.sum_eq_zero_iff_ne_zero]
    intro h
    apply hv
    ext j
    have hj := congrArg (fun χ : AddChar (Fin k → ZMod Q) ℂ => χ (Pi.single j 1)) h
    have hs : dot v (Pi.single j 1) = v j := by
      change ∑ i, v i * (Pi.single j 1 : Fin k → ZMod Q) i = _
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    rw [character, AddChar.compAddMonoidHom_apply, hs, AddChar.zero_apply] at hj
    exact ZMod.injective_stdAddChar (hj.trans (ZMod.stdAddChar.map_zero_eq_one).symm)

def curve (k X Q : ℕ) (x : Fin X) (j : Fin k) : ZMod Q :=
  (x.val + 1 : ℕ) ^ (j.val + 1)

noncomputable def weightedSpectrum {k Q : ℕ} [NeZero Q] {α : Type*} [Fintype α]
    (v : α → Fin k → ZMod Q) (w : α → ℂ) (a : Fin k → ZMod Q) : ℂ :=
  ∑ x, w x * character a (v x)

noncomputable def spectrum (k X Q : ℕ) [NeZero Q] (a : Fin k → ZMod Q) : ℂ :=
  weightedSpectrum (curve k X Q) (fun _ => 1) a

theorem norm_spectrum_le (k X Q : ℕ) [NeZero Q] (a : Fin k → ZMod Q) :
    ‖spectrum k X Q a‖ ≤ (X : ℝ) := by
  simp only [spectrum, weightedSpectrum, one_mul]
  calc
    ‖∑ x : Fin X, character a (curve k X Q x)‖ ≤
        ∑ x : Fin X, ‖character a (curve k X Q x)‖ := norm_sum_le _ _
    _ = (X : ℝ) := by simp

noncomputable def moment (k s X Q : ℕ) [NeZero Q] : ℝ :=
  (∑ a, ‖spectrum k X Q a‖ ^ (2 * s)) / (Q : ℝ) ^ k

private theorem character_sum {k Q : ℕ} [NeZero Q] {α : Type*} [Fintype α]
    (a : Fin k → ZMod Q) (f : α → Fin k → ZMod Q) :
    character a (∑ i, f i) = ∏ i, character a (f i) := by
  classical
  change (character a).toMonoidHom (Multiplicative.ofAdd (∑ i, f i)) = _
  rw [ofAdd_sum, map_prod]
  rfl

theorem weighted_moment_eq {k Q : ℕ} [NeZero Q] {α : Type*} [Fintype α]
    (v : α → Fin k → ZMod Q) (w : α → ℂ) (s : ℕ) :
    (∑ a, ((‖weightedSpectrum v w a‖ ^ (2 * s) : ℝ) : ℂ)) =
      (Q : ℂ) ^ k *
        ∑ xy : (Fin s → α) × (Fin s → α),
          if (∑ i, v (xy.1 i)) = ∑ i, v (xy.2 i) then
            (∏ i, w (xy.1 i)) * conj (∏ i, w (xy.2 i))
          else 0 := by
  classical
  have hsingle (a : Fin k → ZMod Q) :
      ((‖weightedSpectrum v w a‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ xy : (Fin s → α) × (Fin s → α),
          ((∏ i, w (xy.1 i)) * conj (∏ i, w (xy.2 i))) *
            character a ((∑ i, v (xy.1 i)) - ∑ i, v (xy.2 i)) := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj',
      mul_pow, ← map_pow]
    simp only [weightedSpectrum, Fintype.sum_pow, Finset.prod_mul_distrib, ← character_sum,
      map_sum, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_mul, conj_character, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [hsingle]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro xy _
  rw [← Finset.mul_sum, sum_character]
  simp only [sub_eq_zero]
  split_ifs <;> ring

private theorem power_sum_le {s X : ℕ} (x : Fin s → Fin X) {j k : ℕ} (hj : j ≤ k) :
    (∑ i, ((x i).val + 1) ^ j) ≤ s * X ^ k := by
  calc
    (∑ i, ((x i).val + 1) ^ j) ≤ ∑ _ : Fin s, X ^ k := by
      apply Finset.sum_le_sum
      intro i _
      have hX : 1 ≤ X := Nat.one_le_of_lt (Nat.zero_lt_of_lt (x i).isLt)
      exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt (x i).isLt) j).trans
        (Nat.pow_le_pow_right hX hj)
    _ = _ := by simp

private theorem congruences_iff {k s X Q : ℕ} (hQ : s * X ^ k < Q)
    (xy : (Fin s → Fin X) × (Fin s → Fin X)) :
    ((∑ i, curve k X Q (xy.1 i)) = ∑ i, curve k X Q (xy.2 i)) ↔
      ∀ j ∈ Finset.Icc 1 k,
        (∑ i : Fin s, ((xy.1 i).val + 1) ^ j) =
        (∑ i : Fin s, ((xy.2 i).val + 1) ^ j) := by
  have heval (x : Fin s → Fin X) (j : Fin k) :
      (∑ i, curve k X Q (x i)) j = ((∑ i, ((x i).val + 1) ^ (j.val + 1) : ℕ) : ZMod Q) := by
    simp [Finset.sum_apply, curve]
  constructor
  · intro h j hj
    rw [Finset.mem_Icc] at hj
    let l : Fin k := ⟨j - 1, by omega⟩
    have hl : l.val + 1 = j := by dsimp [l]; omega
    have h' := congrFun h l
    rw [heval, heval, hl] at h'
    simpa only [ZMod.val_natCast_of_lt ((power_sum_le xy.1 hj.2).trans_lt hQ),
      ZMod.val_natCast_of_lt ((power_sum_le xy.2 hj.2).trans_lt hQ)] using congrArg ZMod.val h'
  · intro h
    funext j
    rw [heval, heval, h _ (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)]

private theorem sum_indicator {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℂ) else 0) = ((Finset.univ.filter p).card : ℂ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem solutionCount_eq_moment (k s X Q : ℕ) [NeZero Q] (hQ : s * X ^ k < Q) :
    (solutionCount k s X : ℝ) = moment k s X Q := by
  classical
  have hcount :
      (∑ xy : (Fin s → Fin X) × (Fin s → Fin X),
        if (∑ i, curve k X Q (xy.1 i)) = ∑ i, curve k X Q (xy.2 i)
        then (1 : ℂ) else 0) = (solutionCount k s X : ℂ) := by
    refine (sum_indicator _).trans ?_
    unfold solutionCount
    apply congrArg (fun F : Finset ((Fin s → Fin X) × (Fin s → Fin X)) => (F.card : ℂ))
    apply Finset.ext
    intro xy
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using congruences_iff hQ xy
  have h := weighted_moment_eq (curve k X Q) (fun _ => 1) s
  change (∑ a, ((‖spectrum k X Q a‖ ^ (2 * s) : ℝ) : ℂ)) = _ at h
  simp only [Finset.prod_const_one, map_one, mul_one] at h
  rw [hcount] at h
  unfold moment
  apply (eq_div_iff (pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne Q)))).2
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.ofReal_pow, mul_comm] using h.symm

/-- Equality of all positive power sums through degree `k`. -/
def PowerSumEq {ι R : Type*} [Fintype ι] [CommSemiring R] (k : ℕ) (x y : ι → R) :
    Prop :=
  ∀ j ∈ Finset.Icc 1 k, (∑ i, x i ^ j) = ∑ i, y i ^ j

-- The binomial calculation follows lixiang90's VinogradovAffine.
private theorem sum_affine_power {ι R : Type*} [Fintype ι] [CommSemiring R]
    (x : ι → R) (a b : R) (j : ℕ) :
    (∑ i, (a * x i + b) ^ j) =
      ∑ l ∈ Finset.range (j + 1),
        (a ^ l * b ^ (j - l) * (j.choose l : R)) * (∑ i, x i ^ l) := by
  simp_rw [add_pow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow]
  ring

theorem PowerSumEq.affine {ι R : Type*} [Fintype ι] [CommSemiring R]
    {k : ℕ} {x y : ι → R} (h : PowerSumEq k x y) (a b : R) :
    PowerSumEq k (fun i => a * x i + b) (fun i => a * y i + b) := by
  intro j hj
  rw [sum_affine_power, sum_affine_power]
  apply Finset.sum_congr rfl
  intro l hl
  obtain rfl | hlpos := Nat.eq_zero_or_pos l
  · simp
  · apply congrArg (fun t => (a ^ l * b ^ (j - l) * (j.choose l : R)) * t)
    exact h l (Finset.mem_Icc.mpr ⟨hlpos, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans
      (Finset.mem_Icc.mp hj).2⟩)

theorem powerSumEq_affine_iff {ι R : Type*} [Fintype ι] [CommRing R]
    {k : ℕ} (x y : ι → R) {a : R} (ha : Function.Injective (fun t : R => a * t)) (b : R) :
    PowerSumEq k (fun i => a * x i + b) (fun i => a * y i + b) ↔ PowerSumEq k x y := by
  refine ⟨fun h => ?_, fun h => h.affine a b⟩
  have hcancel (j : ℕ) : Function.Injective (fun t : R => a ^ j * t) := by
    induction j with
    | zero =>
      intro u v huv
      simpa only [pow_zero, one_mul] using huv
    | succ j ih =>
      simpa only [Function.comp_def, pow_succ', mul_assoc] using ha.comp ih
  have h' := h.affine 1 (-b)
  intro j hj
  apply hcancel j
  simpa only [one_mul, add_neg_cancel_right, mul_pow, ← Finset.mul_sum] using h' j hj

end GoldbachVMVT
