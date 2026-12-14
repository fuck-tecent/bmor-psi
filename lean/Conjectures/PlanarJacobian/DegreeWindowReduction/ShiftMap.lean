import Conjectures.PlanarJacobian.LaurentWindowSubstitution
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k]

def Line (N : ℤ) (F : L k) (w : ℤ) (p : k[X]) : Prop :=
  ∀ j : ℕ, F.coeff (N*(j:ℤ)-w,j) = p.coeff j

def Shift (N : ℤ) (α : k) (F G : L k) : Prop :=
  ∀ w : ℤ, ∃ p : k[X], Line N F w p ∧ Line N G w (p.comp (X + C α))

variable {N : ℤ}

theorem Line.unique {F : L k} {w : ℤ} {p q : k[X]}
    (hp : Line N F w p) (hq : Line N F w q) : p = q := by
  ext j
  exact (hp j).symm.trans (hq j)

theorem Shift.row {F G : L k} {α : k} (h : Shift N α F G) {w : ℤ}
    {p : k[X]} (hp : Line N F w p) : Line N G w (p.comp (X + C α)) := by
  obtain ⟨q, hq, hshift⟩ := h w
  rw [hp.unique hq]
  exact hshift

theorem Shift.source {F G : L k} {α : k} (h : Shift N α F G)
    {i : ℤ} {j : ℕ} (he : (i,j) ∈ G.coeff.support) :
    ∃ n : ℕ, j ≤ n ∧ (i + N*((n:ℤ)-j),n) ∈ F.coeff.support := by
  obtain ⟨p, hp, hq⟩ := h (N*(j:ℤ)-i)
  have hc := Finsupp.mem_support_iff.mp he
  have eq := hq j
  rw [show N*(j:ℤ)-(N*j-i) = i by ring] at eq
  rw [eq] at hc
  have hn : p ≠ 0 := by
    rintro rfl
    simp at hc
  have le := le_natDegree_of_ne_zero hc
  rw [natDegree_comp, natDegree_X_add_C, mul_one] at le
  refine ⟨p.natDegree, le, Finsupp.mem_support_iff.mpr ?_⟩
  rw [show i + N*((p.natDegree:ℤ)-j) = N*(p.natDegree:ℤ)-(N*j-i) by ring, hp]
  exact leadingCoeff_ne_zero.mpr hn

theorem Shift.high {F G : L k} {α : k} (h : Shift N α F G)
    {w : ℤ} {j : ℕ} (hj : F.coeff (N*(j:ℤ)-w,j) ≠ 0)
    (hmax : ∀ n : ℕ, (N*(n:ℤ)-w,n) ∈ F.coeff.support → n ≤ j) :
    G.coeff (N*(j:ℤ)-w,j) = F.coeff (N*(j:ℤ)-w,j) := by
  obtain ⟨p, hp, hq⟩ := h w
  rw [hp] at hj
  have hn : p ≠ 0 := by rintro rfl; simp at hj
  have hd : j = p.natDegree := by
    refine le_antisymm (le_natDegree_of_ne_zero hj) (hmax _ (Finsupp.mem_support_iff.mpr ?_))
    rw [hp]
    exact leadingCoeff_ne_zero.mpr hn
  rw [hq, hp, hd]
  have hs : (p.comp (X + C α)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  calc
    _ = (p.comp (X + C α)).leadingCoeff := congrArg (p.comp (X + C α)).coeff hs.symm
    _ = p.leadingCoeff := by
      rw [leadingCoeff_comp (q := X + C α) (by simp), leadingCoeff_X_add_C, one_pow, mul_one]
    _ = _ := rfl

/-- The row of weight w is x^(-w) p(x^N y). -/
def lineBlock (N w : ℤ) (p : k[X]) : L k :=
  p.sum fun j a => single (N * (j : ℤ) - w, j) a

theorem lineBlock_add (w : ℤ) (p q : k[X]) :
    lineBlock N w (p + q) = lineBlock N w p + lineBlock N w q := by
  unfold lineBlock
  apply Polynomial.sum_add_index
  · intro j
    simp
  · intro j a b
    exact single_add _ _ _

theorem lineBlock_monomial (w : ℤ) (j : ℕ) (a : k) :
    lineBlock N w (monomial j a) = single (N * (j : ℤ) - w, j) a := by
  simp [lineBlock]

theorem lineBlock_coeff (w u : ℤ) (p : k[X]) (j : ℕ) :
    (lineBlock N w p).coeff (N * (j : ℤ) - u, j) = if w = u then p.coeff j else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ih ik =>
    rw [lineBlock_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, ik,
      Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [lineBlock_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      coeff_monomial]
    by_cases hn : n = j
    · subst n
      simp
    · simp [hn]

private theorem line_blocks (N : ℤ) {P : L k → Prop} (F : L k)
    (add : ∀ A B, P A → P B → P (A + B))
    (block : ∀ w p, P (lineBlock N w p)) : P F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simpa [lineBlock] using block 0 0
  | add A B hA hB => exact add A B hA hB
  | single e a =>
    obtain ⟨i, j⟩ := e
    simpa only [lineBlock_monomial, show N * (j : ℤ) - (N * j - i) = i by ring] using
      block (N * (j : ℤ) - i) (monomial j a)

private theorem line_jac_left_sum (A B D : L k) : jac (A + B) D = jac A D + jac B D := by
  simp only [jac, dx_add, dy_add, add_mul]
  abel

private theorem line_jac_right_sum (A B D : L k) : jac D (A + B) = jac D A + jac D B := by
  simp only [jac, dx_add, dy_add, mul_add]
  abel

/-- In the row coordinate the terms containing both y-degrees cancel. -/
def lineBracket (w v : ℤ) (p q : k[X]) : k[X] :=
  C (v : k) * (p.derivative * q) - C (w : k) * (p * q.derivative)

theorem lineBracket_monomials (w v : ℤ) (i j : ℕ) (a b : k) :
    lineBracket w v (monomial i a) (monomial j b) =
      monomial (i + j - 1) (((v : k) * i - (w : k) * j) * a * b) := by
  have h₁ : (monomial i a).derivative * monomial j b =
      monomial (i + j - 1) ((a * i) * b) := by
    rw [derivative_monomial, monomial_mul_monomial]
    by_cases h : i = 0
    · simp [h]
    · rw [show i - 1 + j = i + j - 1 by omega]
  have h₂ : monomial i a * (monomial j b).derivative =
      monomial (i + j - 1) (a * (b * j)) := by
    rw [derivative_monomial, monomial_mul_monomial]
    by_cases h : j = 0
    · simp [h]
    · rw [show i + (j - 1) = i + j - 1 by omega]
  rw [lineBracket, h₁, h₂, C_mul_monomial, C_mul_monomial, ← map_sub]
  congr 1
  ring

private theorem jac_line_monomials (w v : ℤ) (i j : ℕ) (a b : k) :
    jac (lineBlock N w (monomial i a)) (lineBlock N v (monomial j b)) =
      lineBlock N (w + v - (N - 1)) (lineBracket w v (monomial i a) (monomial j b)) := by
  rw [lineBlock_monomial, lineBlock_monomial, jac_two_terms, lineBracket_monomials,
    lineBlock_monomial]
  by_cases hz : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp
  · congr 1
    · congr 1
      rw [Nat.cast_sub (show 1 ≤ i + j by omega)]
      push_cast
      ring
    · push_cast
      ring

theorem jac_lineBlock (w v : ℤ) (p q : k[X]) :
    jac (lineBlock N w p) (lineBlock N v q) = lineBlock N (w + v - (N - 1)) (lineBracket w v p q) := by
  induction p using Polynomial.induction_on' with
  | add p r h₁ h₂ =>
    rw [lineBlock_add, line_jac_left_sum, h₁, h₂, ← lineBlock_add]
    congr 1
    simp only [lineBracket, map_add]
    ring
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add q r h₁ h₂ =>
      rw [lineBlock_add, line_jac_right_sum, h₁, h₂, ← lineBlock_add]
      congr 1
      simp only [lineBracket, map_add]
      ring
    | monomial j b => exact jac_line_monomials w v i j a b

theorem Shift.add {α : k} {A B A' B' : L k} (ha : Shift N α A A')
    (hb : Shift N α B B') : Shift N α (A + B) (A' + B') := by
  intro w
  obtain ⟨p, hp, hp'⟩ := ha w
  obtain ⟨q, hq, hq'⟩ := hb w
  refine ⟨p + q, ?_, ?_⟩
  · intro j
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
  · intro j
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp', hq', add_comp, Polynomial.coeff_add]

theorem Shift.unique {α : k} {F G H : L k} (hg : Shift N α F G)
    (hh : Shift N α F H) : G = H := by
  apply AddMonoidAlgebra.coeff_injective
  ext ⟨i, j⟩
  obtain ⟨p, hp, hp'⟩ := hg (N * (j : ℤ) - i)
  have eq := (hp' j).trans ((hh.row hp) j).symm
  rwa [show N * (j : ℤ) - (N * j - i) = i by ring] at eq

theorem shift_lineBlock (α : k) (w : ℤ) (p : k[X]) :
    Shift N α (lineBlock N w p) (lineBlock N w (p.comp (X + C α))) := by
  intro u
  by_cases hu : w = u
  · subst u
    exact ⟨p, fun j => by rw [lineBlock_coeff, ite_eq_left rfl],
      fun j => by rw [lineBlock_coeff, ite_eq_left rfl]⟩
  · refine ⟨0, ?_, ?_⟩ <;> intro j <;> simp [lineBlock_coeff, hu]

theorem shift_exists (N : ℤ) (α : k) (F : L k) : ∃ H, Shift N α F H := by
  induction F using line_blocks N with
  | add A B hA hB =>
    obtain ⟨A', ha⟩ := hA
    obtain ⟨B', hb⟩ := hB
    exact ⟨A' + B', ha.add hb⟩
  | block w p => exact ⟨_, shift_lineBlock α w p⟩

def shiftMap (N : ℤ) (α : k) (F : L k) : L k := (shift_exists N α F).choose

theorem shiftMap_spec (α : k) (F : L k) : Shift N α F (shiftMap N α F) :=
  (shift_exists N α F).choose_spec

theorem shiftMap_add (α : k) (F G : L k) :
    shiftMap N α (F + G) = shiftMap N α F + shiftMap N α G :=
  (shiftMap_spec (N := N) α _).unique ((shiftMap_spec (N := N) α F).add (shiftMap_spec (N := N) α G))

theorem shiftMap_row (α : k) (w : ℤ) (p : k[X]) :
    shiftMap N α (lineBlock N w p) = lineBlock N w (p.comp (X + C α)) :=
  (shiftMap_spec (N := N) α _).unique (shift_lineBlock α w p)

theorem shiftMap_jac (α : k) (F G : L k) :
    jac (shiftMap N α F) (shiftMap N α G) = shiftMap N α (jac F G) := by
  induction F using line_blocks N with
  | add A B hA hB =>
    rw [shiftMap_add, line_jac_left_sum, line_jac_left_sum, shiftMap_add, hA, hB]
  | block w p =>
    induction G using line_blocks N with
    | add A B hA hB =>
      rw [shiftMap_add, line_jac_right_sum, line_jac_right_sum, shiftMap_add, hA, hB]
    | block v q =>
      rw [shiftMap_row, shiftMap_row, jac_lineBlock, jac_lineBlock, shiftMap_row]
      simp only [lineBracket, derivative_comp, map_add, derivative_X, derivative_C, add_zero,
        one_mul, sub_comp, mul_comp, C_comp]

theorem shiftMap_constant (α c : k) : shiftMap N α (single (0, 0) c) = single (0, 0) c := by
  have eq : lineBlock N 0 (C c) = single (0, 0) c := by simp [lineBlock]
  rw [← eq, shiftMap_row, C_comp]

theorem shift_jac (N : ℤ) {F G : L k} {c : k} (α : k)
    (hj : jac F G = single (0, 0) c) :
    ∃ F' G', Shift N α F F' ∧ Shift N α G G' ∧ jac F' G' = single (0, 0) c :=
  ⟨_, _, shiftMap_spec (N := N) α F, shiftMap_spec (N := N) α G, by rw [shiftMap_jac, hj, shiftMap_constant]⟩

end DegreeWindow
