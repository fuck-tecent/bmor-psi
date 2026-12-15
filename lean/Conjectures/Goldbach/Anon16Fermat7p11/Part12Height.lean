import Conjectures.Goldbach.Anon16Fermat7p11.Part5YBound
import Conjectures.Goldbach.Anon16Fermat7p11.Part9DGlobal

/-!
A common algebraic criterion for finite generation of the three groups.

Given projective coordinates x for P and y for g + 2P, it suffices to
express the tuple of powers of the x coordinates of degree m + 2, up
to a scalar, as a matrix of degree m in x times y. The matrices may
vary over finitely many charts for each g. This allows the use of a
projective model without computing a canonical height, comparison
constants, or the height of translation separately.
-/
noncomputable section
namespace F711.HeightData
open Height Polynomial

section
variable {G : Type} [AddCommGroup G]

/-- Each tuple on the left can be rescaled independently. -/
def Charts {n : ℕ} (k : G → Fin n → K) (g : G) : Prop :=
  ∃ (m r : ℕ) (q : Fin r → Fin n × Fin n → MvPolynomial (Fin n) K),
    (∀ t a, (q t a).IsHomogeneous m) ∧
    ∀ P, ∃ t c, c ≠ (0 : K) ∧ ∀ i,
      ∑ j, MvPolynomial.eval (k P) (q t (i,j)) * (c * k (g + 2 • P) j) =
        k P i ^ (m + 2)

def ratios {n : ℕ} (x : Fin n → K) (a : Fin n × Fin n) : K := x a.1 / x a.2

theorem ratios_le {n : ℕ} (x : Fin n → K) (a : Fin n × Fin n) :
    logHeight₁ (ratios x a) ≤ logHeight x := by
  rw [ratios, logHeight₁_div_eq_logHeight]
  have eq : ![x a.1, x a.2] = x ∘ ![a.1, a.2] := by
    ext i
    fin_cases i <;> rfl
  rw [eq]
  exact logHeight_comp_le _ _

omit [AddCommGroup G] in
theorem finite_height {n : ℕ} (k : G → Fin n → K)
    (hf : ∀ u, {P | ratios (k P) = u}.Finite) :
    Northcott (fun P => logHeight (k P)) := by
  constructor
  intro b
  let S := {x : K | logHeight₁ x ≤ b}
  let : Finite S := NumberField.finite_setOfPred_logHeight₁_le K b
  let f (P : G) := ratios (k P)
  apply Set.Finite.of_finite_fibers f
  · let t (u : Fin n × Fin n → S) := fun a => (u a).val
    refine (Set.finite_range t).subset ?_
    rintro _ ⟨P,hP,rfl⟩
    exact ⟨fun a => ⟨ratios (k P) a, (ratios_le _ _).trans hP⟩, rfl⟩
  · exact fun u _ => (hf u).inter_of_right _

theorem charts_bound {n : ℕ} {k : G → Fin n → K} {g : G} (h : Charts k g) :
    ∃ B : ℝ, ∀ P, 2 * logHeight (k P) ≤ logHeight (k (g + 2 • P)) + B := by
  obtain ⟨m,r,q,hq,H⟩ := h
  choose C hC using fun t => logHeight_eval_ge' (N := 2) (hq t)
  refine ⟨-(⨅ t, C t), fun P => ?_⟩
  obtain ⟨t,c,hc,he⟩ := H P
  let y := k (g + 2 • P)
  let p : Fin n → MvPolynomial (Fin n) K := fun j => MvPolynomial.C (c * y j)
  have h₀ := hC t p (x := k P) (by
    simp only [p, MvPolynomial.eval_C]
    exact he)
  have eq : (fun j => MvPolynomial.eval (k P) (p j)) = c • k (g + 2 • P) := by
    ext j
    simp only [p, y, MvPolynomial.eval_C, Pi.smul_apply, smul_eq_mul]
  rw [eq, logHeight_smul_eq_logHeight _ hc, Nat.cast_ofNat] at h₀
  linarith [Finite.ciInf_le C t]

/-- A finite quotient modulo doubles lets us use a finite family of
error terms. No upper bound on the height of addition is required. -/
theorem fg_of_translated {h : G → ℝ} [Northcott h]
    (hw : (nsmulAddMonoidHom (α := G) 2).range.FiniteIndex)
    (hb : ∀ g, ∃ B : ℝ, ∀ P, 2 * h P ≤ h (g + 2 • P) + B) :
    Module.Finite ℤ G := by
  classical
  let U := (nsmulAddMonoidHom (α := G) 2).range
  let : Finite (G ⧸ U) := AddSubgroup.finite_quotient_of_finiteIndex
  choose s hs using fun x : G ⧸ U => QuotientAddGroup.mk_surjective x
  choose B hB using hb
  let b := ⨆ x, B (s x)
  let S := Set.range s ∪ {x | h x ≤ b}
  have hS : S.Finite := (Set.finite_range s).union (Northcott.finite_le b)
  apply Module.Finite.iff_addGroup_fg.mpr
  refine AddGroup.fg_iff.mpr ⟨S, ?_, hS⟩
  let V := AddSubgroup.closure S
  by_contra hne
  have nh : (V : Set G) ≠ Set.univ := by
    exact fun e => hne (SetLike.coe_injective e)
  obtain ⟨x,hx,hmin⟩ := Northcott.exists_min_image h (V : Set G)ᶜ (Set.nonempty_compl.mpr nh)
  let a : G ⧸ U := QuotientAddGroup.mk x
  have hh : -s a + x ∈ U := QuotientAddGroup.eq.mp (hs a)
  obtain ⟨P,hP⟩ := hh
  change 2 • P = -s a + x at hP
  have ex : s a + 2 • P = x := by rw [hP,add_neg_cancel_left]
  have hsV : s a ∈ V := AddSubgroup.subset_closure (Or.inl ⟨a,rfl⟩)
  have hp : P ∉ V := by
    intro h
    exact hx (ex ▸ V.add_mem hsV (V.nsmul_mem h 2))
  have hx' : b < h x := lt_of_not_ge fun h => hx (AddSubgroup.subset_closure (Or.inr h))
  have ht := hB (s a) P
  rw [ex] at ht
  have hc : B (s a) ≤ b := Finite.le_ciSup (fun u => B (s u)) a
  linarith [hmin P hp]

end

structure Model (p : K[X]) where
  n : ℕ
  k : Jac p → Fin n → K
  finite : ∀ u, {P | ratios (k P) = u}.Finite
  charts : ∀ g, Charts k g

theorem fg {p : K[X]} (m : Model p)
    (hw : (nsmulAddMonoidHom (α := Jac p) 2).range.FiniteIndex) :
    Module.Finite ℤ (Jac p) := by
  let := finite_height m.k m.finite
  exact fg_of_translated (h := fun P => logHeight (m.k P)) hw
    (fun g => charts_bound (m.charts g))

theorem fgC (m : Model c3) : Module.Finite ℤ (Jac c3) :=
  fg m Descent.finite_mod_two

theorem fgD0 (m : Model d0) : Module.Finite ℤ (Jac d0) := by
  let := D0.weak_mordell_weil.1
  exact fg m AddSubgroup.finiteIndex_of_finite_quotient

theorem fgD4 (m : Model d4) : Module.Finite ℤ (Jac d4) := by
  let := D4.weak_mordell_weil.1
  exact fg m AddSubgroup.finiteIndex_of_finite_quotient

end F711.HeightData
end
