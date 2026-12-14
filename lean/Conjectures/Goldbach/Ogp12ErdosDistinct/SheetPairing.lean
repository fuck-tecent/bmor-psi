import Conjectures.Goldbach.Ogp12ErdosDistinct.FrequencyGroups

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset ComplexConjugate
open scoped Classical
noncomputable section

def bracket (x y : ℂ) := (x * conj y).re

lemma bracket_self (x : ℂ) : bracket x x = ‖x‖ ^ 2 := by
  rw [bracket, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma bracket_cost (x y : ℂ) : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 + 2 * bracket y x := by
  rw [← bracket_self, ← bracket_self, bracket, bracket, bracket]
  simp only [map_sub, sub_mul, mul_sub, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg y.re, sq_nonneg y.im]

lemma bracket_sum {ι : Type*} (x : ℂ) (S : Finset ι) (A : ι → ℂ) :
    bracket x (∑ j ∈ S, A j) = ∑ j ∈ S, bracket x (A j) := by
  simp only [bracket, map_sum, mul_sum, Complex.re_sum]

lemma bracket_real (x y : ℂ) (r : ℝ) : bracket x (r * y) = r * bracket x y := by
  rw [bracket, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul, bracket]

lemma sheet_bracket {q : ℕ} (hq : 0 < q) (A B : ℕ × ℕ → ℂ) :
    ∑ i ∈ grid q, bracket (sheetDFT q A i) (sheetDFT q B i) = (q : ℝ) ^ 2 * ∑ j ∈ grid q, bracket (A j) (B j) := by
  unfold bracket sheetDFT
  rw [← Complex.re_sum, grid_pairing (grid_separated hq).neg, ← Complex.re_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

lemma sheet_sub (q : ℕ) (A B : ℕ × ℕ → ℂ) (i : ℕ × ℕ) :
    sheetDFT q (A - B) i = sheetDFT q A i - sheetDFT q B i := by
  simp only [sheetDFT, gridDFT, Pi.sub_apply, sub_mul, sum_sub_distrib]

def crossCost (q a : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ)
    (g : ℝ × ℝ → ℂ) (t : ℝ × ℝ) :=
  ∑ w ∈ W, response q w p t * bracket (g t) (sample (mask q a w f) t)

variable {X R Y T D U E F Z V ρ : ℝ} {t : ℝ × ℝ} {Q : Finset ℕ} {c : ℕ → ℕ}
  {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {keep : ℝ × ℝ → Prop}

lemma crossCost_sheet (hq : 0 < q) (a : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ)
    (hf : (Function.support f).Finite) (g : ℝ × ℝ → ℂ) (t : ℝ × ℝ) :
    (q : ℝ) ^ 2 * ∑ j ∈ grid q, crossCost q a W p f g (t + point q j) =
    ∑ i ∈ grid q, sheetWeight q a W p t i *
      bracket (sheetDFT q (fun j => g (t + point q j)) i) (sheetDFT q (sheet q t f) i) := by
  unfold crossCost sheetWeight
  simp only [response_sheet hq, sum_mul]
  rw [sum_comm, mul_sum, sum_comm (s := grid q)]
  refine sum_congr rfl fun w _ => ?_
  let B := fun j => g (t + point q j)
  change (q : ℝ) ^ 2 * (∑ j ∈ grid q, response q w p t * bracket (B j) (sheet q t (mask q a w f) j)) = _
  rw [← mul_sum, mul_left_comm, ← sheet_bracket hq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sheet_mask hq a w t hf]; split <;> simp [bracket, B]

def removed (keep : ℝ × ℝ → Prop) (f : ℤ × ℤ → ℂ) (t : ℝ × ℝ) := if keep t then 0 else sample f t

def selections (q : ℕ) (keep : ℝ × ℝ → Prop) (t : ℝ × ℝ) := (grid q).filter fun j => keep (t + point q j)

def Captured (Y D U E Z V ρ : ℝ) (Q : Finset ℕ) (W : Finset (ℤ × ℤ)) (keep : ℝ × ℝ → Prop) :=
  ∀ q ∈ Q, ∀ t, Grouping Y U E Z V ρ q t (wings q W D t) (selections q keep t)

lemma sheet_cut (p : Packet X R Y T D Q c W f) (hz : 0 < Z) (hq : q ∈ Q)
    (hg : Captured Y D U E Z V ρ Q W keep) (t : ℝ × ℝ) :
    ∑ j ∈ grid q, maskCost q (c q) W (bandKernel X D) f (t + point q j) ≤
    (∑ j ∈ grid q, freqWeight X R Y T U E Z V ρ W q (t + point q j) * ‖sample f (t + point q j)‖ ^ 2) +
      2 * ∑ j ∈ grid q, crossCost q (c q) W (bandKernel X D) f (removed keep f) (t + point q j) := by
  have hq' := p.pos q hq
  have hf := (disc X).finite_toSet.subset p.support
  let A := sheet q t f
  let B := fun j => removed keep f (t + point q j)
  let L := sheetWeight q (c q) W (bandKernel X D) t
  have ha (j : ℕ × ℕ) (hj : j ∈ grid q) (hn : j ∉ selections q keep t) : (A - B) j = 0 := by
    have hh : ¬ keep (t + point q j) := fun h => hn (mem_filter.mpr ⟨hj, h⟩)
    simp [A, B, sheet, removed, hh]
  have he := sheet_charge p hz hq (filter_subset _ _) (hg q hq t) _ ha
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (q : ℝ) ^ 2)).mp
  rw [maskCost_sheet hq' _ _ _ hf, mul_add, mul_left_comm _ 2, crossCost_sheet hq' _ _ _ hf]
  calc
    _ ≤ ∑ i ∈ grid q, L i * (‖sheetDFT q (A - B) i‖ ^ 2 +
        2 * bracket (sheetDFT q B i) (sheetDFT q A i)) := by
      refine sum_le_sum fun i _ => ?_
      have hl : 0 ≤ L i := by
        unfold L sheetWeight
        exact sum_nonneg fun w _ => by split <;> simp [response]
      rw [sheet_sub]; exact mul_le_mul_of_nonneg_left (bracket_cost _ _) hl
    _ ≤ _ := by
      simp only [mul_add, mul_left_comm (L _) 2, sum_add_distrib, ← mul_sum]
      refine add_le_add (he.trans ?_) le_rfl
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg p hz)
      simp only [A, B, Pi.sub_apply, sheet, removed]; split <;> simp

def packetAggregate (X D : ℝ) (Q : Finset ℕ) (c : ℕ → ℕ) (f : ℤ × ℤ → ℂ) :=
  aggregate Q c (fun _ _ => bandKernel X D) (fun _ => f)

def sheetResidual (X D : ℝ) (Q : Finset ℕ) (c : ℕ → ℕ) (W : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℂ)
    (keep : ℝ × ℝ → Prop) (t : ℝ × ℝ) :=
  ∑ w ∈ W, bracket (removed keep f t) (sample (packetAggregate X D Q c f w) t)

lemma residual_eq (p : Packet X R Y T D Q c W f) (keep : ℝ × ℝ → Prop) (t : ℝ × ℝ) :
    ∑ q ∈ Q, crossCost q (c q) W (bandKernel X D) f (removed keep f) t = sheetResidual X D Q c W f keep t := by
  unfold crossCost sheetResidual packetAggregate
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [sample_aggregate c (fun q hq => p.normal q hq w hw) ((disc X).finite_toSet.subset p.support), bracket_sum]
  exact sum_congr rfl fun _ _ => (bracket_real _ _ _).symm

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
