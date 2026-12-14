import Conjectures.PlanarJacobian.DegreeWindowReduction.Standard

noncomputable section
namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k]
variable {F G H J : Fin 2 → MvPolynomial (Fin 2) k} {P Q : MvPolynomial (Fin 2) k}

def Mutual (G F : Fin 2 → MvPolynomial (Fin 2) k) : Prop :=
  (fun i => bind₁ G (F i)) = X ∧ (fun i => bind₁ F (G i)) = X

theorem Mutual.symm (h : Mutual G F) : Mutual F G := ⟨h.2, h.1⟩

theorem Mutual.restore (h : Mutual G F) (p : MvPolynomial (Fin 2) k) :
    bind₁ G (bind₁ F p) = p := by
  simp only [bind₁_bind₁, h.1, bind₁_X_left, AlgHom.id_apply]

theorem Mutual.identity : Mutual (X : Fin 2 → MvPolynomial (Fin 2) k) X := by
  constructor <;> funext i <;> exact bind₁_X_right X i

theorem Mutual.comp (h : Mutual G F) (g : Mutual H J) :
    Mutual (fun i => bind₁ G (H i)) (fun i => bind₁ J (F i)) := by
  constructor
  · funext i
    change bind₁ (fun i => bind₁ G (H i)) (bind₁ J (F i)) = X i
    rw [← bind₁_bind₁, g.restore]
    exact congrFun h.1 i
  · funext i
    change bind₁ (fun i => bind₁ J (F i)) (bind₁ G (H i)) = X i
    rw [← bind₁_bind₁, h.symm.restore]
    exact congrFun g.2 i

theorem Mutual.inverse_positive (h : Mutual G F) (i : Fin 2) :
    0 < (F i).totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hz
  have eq : bind₁ G (F i) = X i := congrFun h.1 i
  rw [totalDegree_eq_zero_iff_eq_C.mp hz, bind₁_C_right] at eq
  have bad := congrArg totalDegree eq
  rw [totalDegree_C, totalDegree_X] at bad
  contradiction

theorem Mutual.bad (h : Mutual G F) (hp : ¬ invertiblePair P Q) :
    ¬ invertiblePair (bind₁ G P) (bind₁ G Q) := by
  rintro ⟨J, hj⟩
  have inv : Mutual ![bind₁ G P, bind₁ G Q] J := hj
  have both := h.symm.comp inv
  have eq : (fun i => bind₁ F (![bind₁ G P, bind₁ G Q] i)) = ![P,Q] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.symm.restore P
    · have hz : j = 0 := Subsingleton.elim _ _
      subst j
      exact h.symm.restore Q
  rw [eq] at both
  exact hp ⟨_, both⟩

/-- Minimize an arbitrary natural-valued measure over the whole coordinate orbit. -/
theorem orbit_minimum (height : (Fin 2 → MvPolynomial (Fin 2) k) → ℕ) :
    ∃ G F, Mutual G F ∧ ∀ H J, Mutual H J → height G ≤ height H := by
  classical
  have existsHeight : ∃ n : ℕ, ∃ G F, Mutual G F ∧ height G = n :=
    ⟨height X, X, X, Mutual.identity, rfl⟩
  obtain ⟨G,F,h,e⟩ := Nat.find_spec existsHeight
  refine ⟨G,F,h,?_⟩
  intro H J m
  rw [e]
  exact Nat.find_min' existsHeight ⟨H,J,m,rfl⟩

theorem minimum_totalDegree (P : MvPolynomial (Fin 2) k) :
    ∃ G F, Mutual G F ∧ ∀ H J, Mutual H J →
      (bind₁ G P).totalDegree ≤ (bind₁ H P).totalDegree :=
  orbit_minimum (fun G => (bind₁ G P).totalDegree)

/-- The minimizing pair cannot be shortened by any further invertible change. -/
theorem minimum_pair_degree (P Q : MvPolynomial (Fin 2) k) :
    ∃ G F, Mutual G F ∧ ∀ H J, Mutual H J →
      (bind₁ G P).totalDegree + (bind₁ G Q).totalDegree ≤
      (bind₁ H (bind₁ G P)).totalDegree + (bind₁ H (bind₁ G Q)).totalDegree := by
  obtain ⟨G,F,h,minimal⟩ := orbit_minimum
    (fun G => (bind₁ G P).totalDegree + (bind₁ G Q).totalDegree)
  refine ⟨G,F,h,?_⟩
  intro H J m
  rw [bind₁_bind₁, bind₁_bind₁]
  exact minimal _ _ (m.comp h)

end DegreeWindow
