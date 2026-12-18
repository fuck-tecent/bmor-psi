import Mathlib

section
open MeasureTheory Finset
open scoped Classical
namespace PRODUCT
noncomputable section

variable {m : ℕ}
def core (D : Fin 4 → ℂ) (σ : Fin 4 → Option (Fin m)) : ℂ :=
  ∏ i, if σ i = none then D i else 1

def picks (Y : Fin 4 → Fin m → ℝ → ℂ) (H : Fin m → ℝ → ℂ)
    (σ : Fin 4 → Option (Fin m)) (j : Fin m) (u : ℝ) :=
  H j u * ∏ i, if σ i = some j then Y i j u else 1

lemma expand (D : Fin 4 → ℂ) (Y : Fin 4 → Fin m → ℝ → ℂ) (H : Fin m → ℝ → ℂ)
    (x : Fin m → ℝ) :
    (∏ i, (D i + ∑ j, Y i j (x j))) * ∏ j, H j (x j) =
    ∑ σ : Fin 4 → Option (Fin m), core D σ * ∏ j, picks Y H σ j (x j) := by
  let f : Fin 4 → Option (Fin m) → ℂ := fun i o => Option.elim o (D i) (fun j => Y i j (x j))
  have h (i : Fin 4) : D i + (∑ j, Y i j (x j)) = ∑ o, f i o := by
    rw [Fintype.sum_option]
    rfl
  simp_rw [h]
  rw [Fintype.prod_sum,sum_mul]
  apply sum_congr rfl
  intro σ _
  have ht (i : Fin 4) : f i (σ i) =
      (if σ i = none then D i else 1) * ∏ j, if σ i = some j then Y i j (x j) else 1 := by
    cases σ i with
    | none => simp [f]
    | some k => simp [f]
  simp_rw [ht]
  unfold picks core
  rw [prod_mul_distrib, prod_mul_distrib, prod_comm (s:=univ) (t:=univ)]
  ring

lemma split_int (F : Fin m → ℝ → ℂ) :
    (∫ x in Set.Icc (0 : Fin m → ℝ) 1, ∏ j, F j (x j)) =
      ∏ j, ∫ u in Set.Icc (0:ℝ) 1, F j u := by
  rw [volume_pi,← Set.pi_univ_Icc,Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod F

lemma separate (D : Fin 4 → ℂ) (Y : Fin 4 → Fin m → ℝ → ℂ) (H : Fin m → ℝ → ℂ)
    (hy : ∀ i j, Continuous (Y i j)) (hh : ∀ j, Continuous (H j)) :
    (∫ x in Set.Icc (0 : Fin m → ℝ) 1, (∏ i, (D i + ∑ j, Y i j (x j))) * ∏ j, H j (x j)) =
    ∑ σ : Fin 4 → Option (Fin m), core D σ * ∏ j, ∫ u in Set.Icc (0:ℝ) 1, picks Y H σ j u := by
  have hc (σ : Fin 4 → Option (Fin m)) (j : Fin m) : Continuous (picks Y H σ j) := by
    apply (hh j).mul
    apply continuous_finsetProd
    intro i _
    by_cases h : σ i = some j
    · simp only [h, ↓reduceIte]
      exact hy i j
    simp only [h, ↓reduceIte]
    exact continuous_const
  have hi (σ : Fin 4 → Option (Fin m)) (_ : σ ∈ univ) :
      IntegrableOn (fun x : Fin m → ℝ => core D σ * ∏ j, picks Y H σ j (x j)) (Set.Icc 0 1) :=
    (continuous_const.mul (continuous_finsetProd _ (fun j _ =>
      (hc σ j).comp (continuous_apply j)))).integrableOn_Icc
  simp_rw [expand]
  rw [integral_finsetSum _ hi]
  apply sum_congr rfl
  intro σ _
  rw [integral_const_mul, split_int]

end
end PRODUCT
end

theorem Conjectures.TriangleLogSaving.Am08 : (open MeasureTheory in
open scoped Classical in
let E := fun r : ℝ => Complex.exp (Complex.I * r)

∀ (m : ℕ) (c : Fin m → ℂ) (D : Fin 4 → ℂ) (A B : Fin 4 → Fin m → ℂ),
let Z := fun x : ℝ => E (2*Real.pi*x)
let Y := fun i j x => A i j * Z x + B i j * star (Z x)
let H := fun j x => E (Z x * c j).re
let I := Set.Icc (0:ℝ) 1
(∫ x in Set.Icc (0 : Fin m → ℝ) 1,
  (∏ i, (D i + ∑ j, Y i j (x j))) * ∏ j, H j (x j)) =
∑ σ : Fin 4 → Option (Fin m),
  (∏ i, if σ i = none then D i else 1) *
  ∏ j : Fin m, ∫ u in I, H j u * ∏ i, if σ i = some j then Y i j u else 1) := by
  intro E m c D A B Z Y H I
  refine PRODUCT.separate D Y H ?_ ?_
  · intro i j
    unfold Y Z E
    fun_prop
  intro j
  unfold H Z E
  fun_prop
