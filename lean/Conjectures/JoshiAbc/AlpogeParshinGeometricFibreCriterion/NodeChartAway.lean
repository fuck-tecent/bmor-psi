import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.ParshinJacobian
import Mathlib

/-!
# Charts survive localisation away from an element (PG3 helper)

If `S` has a presentation with `n+1` variables and `n` relations whose Jacobian
quotient is formally unramified, then so does every `T = S[1/g]`, now with
`n+2` variables and `n+1` relations (one extra variable `s` and relation `s g - 1`).
-/

open MvPolynomial

namespace ParshinFibre.NodeChartAway

variable {R : Type*} [CommRing R]

/-- Laplace expansion along the column of the new variable. -/
theorem determinant_cons_rename {n : ℕ} (h : MvPolynomial (Fin (n + 2)) R)
    (f : Fin n → MvPolynomial (Fin (n + 1)) R) (q : MvPolynomial (Fin (n + 1)) R) :
    ParshinJacobian.determinant (Fin.cons h (fun i => rename Fin.succ (f i)))
        (rename Fin.succ q) =
      -(pderiv 0 h * rename Fin.succ (ParshinJacobian.determinant f q)) := by
  classical
  have hz : ∀ p : MvPolynomial (Fin (n + 1)) R, pderiv (0 : Fin (n + 2)) (rename Fin.succ p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p a hp => simp [hp, pderiv_X_of_ne (Fin.succ_ne_zero a)]
  rw [ParshinJacobian.determinant, Matrix.det_succ_column_zero, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Finset.sum_eq_zero]
  · have hsub : (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) (rename Fin.succ q)
          (Fin.cons (α := fun _ => _) h (fun i => rename Fin.succ (f i))) i)).submatrix
          (Fin.succAbove (1 : Fin (n + 2))) Fin.succ =
        ((rename Fin.succ : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 2)) R) :
          MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin (n + 2)) R).mapMatrix
          (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q f i)) := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [pderiv_rename (Fin.succ_injective _)]
      · have : (Fin.succAbove (1 : Fin (n + 2)) i.succ) = i.succ.succ := by
          rw [Fin.succAbove_of_le_castSucc]
          simp [Fin.le_def]
        simp [this, pderiv_rename (Fin.succ_injective _)]
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, hz, mul_zero, zero_mul,
      zero_add]
    rw [show (Fin.succ (0 : Fin (n + 1))) = (1 : Fin (n + 2)) from rfl, hsub,
      ← RingHom.map_det, ParshinJacobian.determinant]
    simp
  · intro i _
    simp [hz]

/-- `Fin (n+2) ≃ Unit ⊕ Fin (n+1)`, with `0` the new variable. -/
def consEquiv (m : ℕ) : Fin (m + 1) ≃ Unit ⊕ Fin m where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  right_inv x := by
    rcases x with ⟨⟩ | i <;> simp

@[simp] theorem consEquiv_zero (m : ℕ) : consEquiv m 0 = Sum.inl () := rfl
@[simp] theorem consEquiv_succ (m : ℕ) (i : Fin m) : consEquiv m i.succ = Sum.inr i := rfl
@[simp] theorem consEquiv_symm_inl (m : ℕ) (u : Unit) : (consEquiv m).symm (Sum.inl u) = 0 := rfl
@[simp] theorem consEquiv_symm_inr (m : ℕ) (i : Fin m) :
    (consEquiv m).symm (Sum.inr i) = i.succ := rfl

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
  [IsScalarTower R S T]

/-- The presentation `R[s, x]/(s g - 1, f)` of `S[1/g]`. -/
noncomputable def awayPresentation {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n))
    (g : S) [IsLocalization.Away g T] :
    Algebra.Presentation R T (Fin (n + 2)) (Fin (n + 1)) :=
  ((Algebra.Presentation.localizationAway T g).comp P).reindex (consEquiv (n + 1))
    (consEquiv n)

theorem awayPresentation_relation {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n))
    (g : S) [IsLocalization.Away g T] :
    (awayPresentation (T := T) P g).relation =
      Fin.cons ((awayPresentation (T := T) P g).relation 0)
        (fun i => rename Fin.succ (P.relation i)) := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  simp only [Fin.cons_succ, awayPresentation, Algebra.Presentation.reindex, Function.comp_apply,
    consEquiv_succ, Algebra.Presentation.comp_relation_inr, rename_rename]
  rfl

theorem aeval_awayPresentation_rename {n : ℕ}
    (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n)) (g : S) [IsLocalization.Away g T]
    (q : MvPolynomial (Fin (n + 1)) R) :
    aeval (awayPresentation (T := T) P g).val (rename Fin.succ q) =
      algebraMap S T (aeval P.val q) := by
  rw [aeval_rename]
  have : ((awayPresentation (T := T) P g).val ∘ Fin.succ) = algebraMap S T ∘ P.val := by
    funext i
    simp [awayPresentation, Algebra.Generators.reindex_val]
    rfl
  rw [this, ← MvPolynomial.aeval_algebraMap_apply]

/-- The evaluation of the composite presentation factors through `S[s]`. -/
theorem aeval_comp_eq {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n)) (g : S)
    [IsLocalization.Away g T] (y : MvPolynomial (Unit ⊕ Fin (n + 1)) R) :
    aeval ((Algebra.Presentation.localizationAway T g).comp P).val y =
      aeval (Algebra.Presentation.localizationAway T g).val
        (aeval (Sum.elim X (C ∘ P.val)) y) := by
  induction y using MvPolynomial.induction_on with
  | C a =>
    simp only [algHom_C]
    rw [IsScalarTower.algebraMap_apply R S T]
    simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with ⟨⟩ | i
    · simp only [map_mul, aeval_X, hp, Sum.elim_inl]
      rfl
    · simp only [map_mul, aeval_X, hp, Sum.elim_inr, Function.comp_apply, algHom_C]
      rfl

theorem pderiv_zero_relation_unit {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n))
    (g : S) [IsLocalization.Away g T] :
    aeval (awayPresentation (T := T) P g).val
        (pderiv 0 ((awayPresentation (T := T) P g).relation 0)) = algebraMap S T g := by
  have h0 : (awayPresentation (T := T) P g).relation 0 =
      rename (consEquiv (n + 1)).symm
        (((Algebra.Presentation.localizationAway T g).comp P).relation (Sum.inl ())) := rfl
  rw [h0, show (0 : Fin (n + 2)) = (consEquiv (n + 1)).symm (Sum.inl ()) from rfl,
    pderiv_rename (consEquiv (n + 1)).symm.injective, aeval_rename]
  have hv : (awayPresentation (T := T) P g).val ∘ (consEquiv (n + 1)).symm =
      ((Algebra.Presentation.localizationAway T g).comp P).val := by
    funext x
    simp [awayPresentation, Algebra.Generators.reindex_val]
  rw [hv, aeval_comp_eq, aeval_sumElim_pderiv_inl,
    Algebra.Presentation.comp_aeval_relation_inl]
  simp


theorem descended_away {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n)) (g : S)
    [IsLocalization.Away g T] (q : MvPolynomial (Fin (n + 1)) R) :
    ParshinJacobian.descended (awayPresentation (T := T) P g) (algebraMap S T (aeval P.val q)) =
      -(algebraMap S T g * algebraMap S T (ParshinJacobian.descended P (aeval P.val q))) := by
  rw [← aeval_awayPresentation_rename (T := T) P g, ParshinJacobian.descended_aeval,
    awayPresentation_relation (T := T) P g, determinant_cons_rename, map_neg, map_mul,
    pderiv_zero_relation_unit (T := T) P g, aeval_awayPresentation_rename (T := T) P g,
    ParshinJacobian.descended_aeval]

theorem map_le_away {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n)) (g : S)
    [IsLocalization.Away g T] :
    (Ideal.span (Set.range (ParshinJacobian.descended P))).map (algebraMap S T) ≤
      Ideal.span (Set.range (ParshinJacobian.descended (awayPresentation (T := T) P g))) := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective s
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (R := S) (S := T) g
  have h := descended_away (T := T) P g q
  have : algebraMap S T (ParshinJacobian.descended P (aeval P.val q)) =
      -(↑u⁻¹ * ParshinJacobian.descended (awayPresentation (T := T) P g)
        (algebraMap S T (aeval P.val q))) := by
    rw [h, ← hu, mul_neg, neg_neg, ← mul_assoc, Units.inv_mul, one_mul]
  rw [SetLike.mem_coe, this]
  exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩))

/-- The chart condition survives passing to `S[1/g]`. -/
theorem away_unramified {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n)) (g : S)
    [IsLocalization.Away g T]
    [Algebra.FormallyUnramified R (S ⧸ Ideal.span (Set.range (ParshinJacobian.descended P)))] :
    Algebra.FormallyUnramified R
      (T ⧸ Ideal.span (Set.range (ParshinJacobian.descended (awayPresentation (T := T) P g)))) := by
  set J := Ideal.span (Set.range (ParshinJacobian.descended P))
  set J' := Ideal.span (Set.range (ParshinJacobian.descended (awayPresentation (T := T) P g)))
  have hle : J ≤ J'.comap (algebraMap S T) := Ideal.map_le_iff_le_comap.mp (map_le_away P g)
  let _ : Algebra (S ⧸ J) (T ⧸ J') := (Ideal.quotientMap J' (algebraMap S T) hle).toAlgebra
  have : IsScalarTower S (S ⧸ J) (T ⧸ J') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R (S ⧸ J) (T ⧸ J') := IsScalarTower.of_algebraMap_eq (fun x => by
    change Ideal.Quotient.mk J' (algebraMap R T x) =
      Ideal.Quotient.mk J' (algebraMap S T (algebraMap R S x))
    rw [IsScalarTower.algebraMap_apply R S T])
  have : Algebra.FormallyUnramified S T :=
    Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers g)
  have : Algebra.FormallyUnramified (S ⧸ J) (T ⧸ J') :=
    Algebra.FormallyUnramified.of_restrictScalars S _ _
  exact Algebra.FormallyUnramified.comp R (S ⧸ J) (T ⧸ J')

/-- Main output: an algebraic chart on `S` gives one on `S[1/g]`. -/
theorem away_chart {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n)) (g : S)
    [IsLocalization.Away g T]
    (hP : Algebra.FormallyUnramified R
      (S ⧸ Ideal.span (Set.range (ParshinJacobian.descended P)))) :
    ∃ P' : Algebra.Presentation R T (Fin (n + 1 + 1)) (Fin (n + 1)),
      Algebra.FormallyUnramified R
        (T ⧸ Ideal.span (Set.range (ParshinJacobian.descended P'))) :=
  ⟨awayPresentation P g, away_unramified P g⟩


end ParshinFibre.NodeChartAway
