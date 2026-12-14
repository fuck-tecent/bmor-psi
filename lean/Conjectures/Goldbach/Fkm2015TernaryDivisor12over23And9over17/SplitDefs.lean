import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveDefs

/-!
Division data for the positive-coordinate presentation. The descending order
is total degree first, with the exponent of the pivot coordinate breaking ties.
Initial projections, division maps and remainders all act on the ambient space.
-/

noncomputable section
namespace Dwork.FKM

variable {p : ℕ} [Fact p.Prime] {τ : Type*}

/-- A finite sum of lower terms, with control of every weighted coefficient. -/
inductive Lower (S : Idx → Prop) (j : Fin 6) (v : Idx) : W p → Prop where
  | zero : Lower S j v 0
  | atom (w : Idx) (c : ℂ_[p]) (hw : S w)
      (hdeg : (∑ i, w i) < (∑ i, v i) ∨
        ((∑ i, w i) = (∑ i, v i) ∧ w j < v j))
      (hc : ‖c‖ * (dworkWeight p 6 (1/6) w).1 ≤ (dworkWeight p 6 (1/6) v).1) :
      Lower S j v (c • mk w)
  | add {f g : W p} : Lower S j v f → Lower S j v g → Lower S j v (f + g)
  | sub {f g : W p} : Lower S j v f → Lower S j v g → Lower S j v (f - g)

/-- A triangular relation with a unit leading coefficient independent of the parameter. -/
def UniformPivot (S : Idx → Prop) (j : Fin 6) (d : ℕ) (L : τ → EndW p) : Prop :=
  ∀ v : Idx, S v → ∃ c : ℂ_[p], ‖c‖ = 1 ∧ ∀ t,
    Lower S j (v + Pi.single j d) (L t (mk v) - c • mk (v + Pi.single j d))

/-- A contractive projection whose image has exactly the indicated coordinate support. -/
structure Proj (S : Idx → Prop) (P : EndW p) : Prop where
  on (v : Idx) (hv : S v) : P (mk v) = mk v
  support (f : W p) (v : Idx) (hv : ¬ S v) : (P f).coeff v = 0
  bound : ‖P‖ ≤ 1

/-- A finite polynomial combination of monomials over the parameter. -/
inductive PolyFam (T : τ → ℂ_[p]) : (τ → W p) → Prop where
  | zero : PolyFam T (fun _ => 0)
  | mk (v : Idx) : PolyFam T (fun _ => FKM.mk v)
  | add {f g : τ → W p} : PolyFam T f → PolyFam T g → PolyFam T (fun t => f t + g t)
  | sub {f g : τ → W p} : PolyFam T f → PolyFam T g → PolyFam T (fun t => f t - g t)
  | smul (a : Polynomial ℂ_[p]) {f : τ → W p} :
      PolyFam T f → PolyFam T (fun t => a.eval (T t) • f t)

def PolyOp (T : τ → ℂ_[p]) (L : τ → EndW p) : Prop :=
  ∀ v, PolyFam T (fun t => L t (mk v))

/-- The domain of L uses the normal coordinates of P₁. Its target uses those of P₀.
The new remainder map P and the division map Q act directly on the initial input. -/
structure SplitStep (P₀ P₁ L P Q : EndW p) : Prop where
  div_in : Q.comp P₀ = Q
  div_out : P₁.comp Q = Q
  left_inv : Q.comp (L.comp P₁) = P₁
  remainder : P = P₀ - L.comp Q

end Dwork.FKM
