import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.BoxGrowthGeneral
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterMultipliers
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LatticeCoreImports

namespace SelectionLeinster

open BigOperators LeinsterLattice LeinsterSplice Polynomial

abbrev CoefficientArray (J : ℕ) := Fin 2 → Fin (J+1) → ℤ

def scaleWeight (d k : ℕ) (η : Fin 2) : ℚ :=
  (termMultiplier (d+(η:ℕ)) : ℚ)^(k+1)

noncomputable def deltaPolynomial (d k J : ℕ) (a : CoefficientArray J) :
    Polynomial ℚ :=
  ∑ η : Fin 2, C (scaleWeight d k η) *
    ∑ j : Fin (J+1), C (a η j : ℚ) * affinePolynomial j

theorem eval_deltaPolynomial (d k J : ℕ) (a : CoefficientArray J) (t : ℚ) :
    (deltaPolynomial d k J a).eval t =
      ∑ η : Fin 2, scaleWeight d k η *
        ∑ j : Fin (J+1), (a η j : ℚ) * (affinePolynomial j).eval t := by
  simp [deltaPolynomial,eval_finsetSum]

private theorem fst_smul_realization (a : ℚ) (v : ℚ × ℚ) : (a • v).1 = a*v.1 := by
  change a • v.1 = a*v.1
  exact smul_eq_mul a v.1

private theorem snd_smul_realization (a : ℚ) (v : ℚ × ℚ) : (a • v).2 = a*v.2 := by
  change a • v.2 = a*v.2
  exact smul_eq_mul a v.2

theorem deltaPolynomial_lattice_pair (d k J : ℕ) (hd : 2 ≤ d) (hJ : 60 ≤ J)
    (x y : ℤ) (U : ℕ)
    (hu : (2*oddMultiplier (d+1))^(k+1) ≤ 2^U)
    (hu' : (oddMultiplier d)^(k+1)+1 ≤ 2^U)
    (hx : |x| ≤ 2^(J^2/4+1-U)) (hy : |y| ≤ 2^(J^2/4+1-U))
    (hU : U ≤ J^2/4+1) :
    ∃ a : CoefficientArray J, (∀ η j, |a η j| ≤ 2^(2000*J)) ∧
      (deltaPolynomial d k J a).eval (1/2) = 2^((d+1)*(k+1))*(x:ℚ) ∧
      (deltaPolynomial d k J a).eval 1 = 2^((d+1)*(k+1))*(y:ℚ) := by
  obtain ⟨b₀,b₁,hb,hb₀,hb₁⟩ := two_multiplier_coefficients d k hd
  have hB₀ : |b₀| ≤ (2:ℤ)^U := hb₀.trans (by exact_mod_cast hu)
  have hB₁ : |b₁| ≤ (2:ℤ)^U := hb₁.trans (by exact_mod_cast hu')
  have hm (b z : ℤ) (hb' : |b| ≤ 2^U) (hz : |z| ≤ 2^(J^2/4+1-U)) :
        |((b*z : ℤ):ℚ)| ≤ 2^(J^2/4+1) := by
    have hh : |b*z| ≤ (2:ℤ)^(J^2/4+1) := by
      rw [abs_mul]
      calc
        _ ≤ (2:ℤ)^U * (2:ℤ)^(J^2/4+1-U) :=
          mul_le_mul hb' hz (abs_nonneg _) (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hU]
    exact_mod_cast hh
  obtain ⟨a₀,ha₀,ha₀b⟩ := lattice_lemma_5_1 J hJ (b₀*x) (b₀*y) (hm _ _ hB₀ hx) (hm _ _ hB₀ hy)
  obtain ⟨a₁,ha₁,ha₁b⟩ := lattice_lemma_5_1 J hJ (b₁*x) (b₁*y) (hm _ _ hB₁ hx) (hm _ _ hB₁ hy)
  let a : CoefficientArray J := fun η => ![a₀,a₁] η
  refine ⟨a,?_,?_,?_⟩
  · intro η j
    fin_cases η
    · exact_mod_cast ha₀b j
    · exact_mod_cast ha₁b j
  · have h0 := congrArg Prod.fst ha₀
    have h1 := congrArg Prod.fst ha₁
    simp only [Prod.fst_sum, fst_smul_realization, Int.cast_mul] at h0 h1
    rw [eval_deltaPolynomial, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, affine_eval_half]
    change _ * (∑ j, (a₀ j : ℚ)*(evalVector j).1) +
      _ * (∑ j, (a₁ j : ℚ)*(evalVector j).1) = _
    rw [← h0, ← h1]
    have hbQ : (termMultiplier d : ℚ)^(k+1)*b₀ + (termMultiplier (d+1) : ℚ)^(k+1)*b₁ =
      (2:ℚ)^((d+1)*(k+1)) := by exact_mod_cast hb
    simp only [scaleWeight, Fin.val_zero, Fin.val_one, add_zero]
    linear_combination (x:ℚ)*hbQ
  · have h0 := congrArg Prod.snd ha₀
    have h1 := congrArg Prod.snd ha₁
    simp only [Prod.snd_sum, snd_smul_realization, Int.cast_mul] at h0 h1
    rw [eval_deltaPolynomial, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, affine_eval_one]
    change _ * (∑ j, (a₀ j : ℚ)*(evalVector j).2) +
      _ * (∑ j, (a₁ j : ℚ)*(evalVector j).2) = _
    rw [← h0, ← h1]
    have hbQ : (termMultiplier d : ℚ)^(k+1)*b₀ + (termMultiplier (d+1) : ℚ)^(k+1)*b₁ =
      (2:ℚ)^((d+1)*(k+1)) := by exact_mod_cast hb
    simp only [scaleWeight, Fin.val_zero, Fin.val_one, add_zero]
    linear_combination (y:ℚ)*hbQ

def HasPolynomialSums (M m : ℕ) (P : Polynomial ℚ) : Prop :=
  ∃ (G : Type) (g : Group G) (f : Fintype G),
    letI := g
    letI := f
    Nat.card G = M ∧
    (NormalOrderSum G : ℚ) = 2^m*P.eval (1/2) ∧
    (WeightedSquareCenter G : ℚ) = 2^m*P.eval 1

theorem box_from_delta_realization {M m d k J U : ℕ} {D E : ℤ}
    (P : Polynomial ℚ) (hd : 2 ≤ d) (hJ : 60 ≤ J)
    (hu : (2*oddMultiplier (d+1))^(k+1) ≤ 2^U)
    (hu' : (oddMultiplier d)^(k+1)+1 ≤ 2^U) (hU : U ≤ J^2/4+1)
    (hD : (D:ℚ) = 2^m*P.eval (1/2)) (hE : (E:ℚ) = 2^m*P.eval 1)
    (hreal : ∀ a : CoefficientArray J, (∀ η j, |a η j| ≤ 2^(2000*J)) →
      HasPolynomialSums M m (P+deltaPolynomial d k J a)) :
    ∀ x y : ℤ, |x| ≤ 2^(J^2/4+1-U) → |y| ≤ 2^(J^2/4+1-U) →
      Nonempty (RealizedSums M (D+2^(m+(d+1)*(k+1))*x) (E+2^(m+(d+1)*(k+1))*y)) := by
  intro x y hx hy
  obtain ⟨a,ha,haD,haE⟩ := deltaPolynomial_lattice_pair d k J hd hJ x y U hu hu' hx hy hU
  obtain ⟨G,g,f,hM,h₁,h₂⟩ := hreal a ha
  letI := g
  letI := f
  refine ⟨⟨G,g,f,hM,?_,?_⟩⟩
  · rw [Polynomial.eval_add,haD,mul_add,← hD,← mul_assoc,← pow_add] at h₁
    exact_mod_cast h₁
  · rw [Polynomial.eval_add,haE,mul_add,← hE,← mul_assoc,← pow_add] at h₂
    exact_mod_cast h₂

end SelectionLeinster
