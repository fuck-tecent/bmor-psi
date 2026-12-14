import Conjectures.Erdos.Ms19HeightLower
import Conjectures.Erdos.Ms19CanonicalLimit
import Conjectures.Erdos.Ms19DeterminantDefect
import Conjectures.Erdos.Ms19ReductionTest
import Conjectures.Goldbach.Anon13Eventual.ApPrimNat

/-!
# Morton–Silverman, Lemma 2, both parts of (7)
The two local and global inputs below are the actual desk statements. The conditional proof
uses the accepted Sylvester matrix lemmas over the field of definition. The final theorem discharges both inputs.
-/
namespace Ms19BadReduction
open CobaltHeight

def Defect : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (I : Type) [Fintype I] (z : I → K) (n : ℕ), 1 ≤ n →
    ∀ M : Matrix (Fin n) (Fin n) K, M.det ≠ 0 →
    (∀ i j, M i j = 0 ∨ ∃ k, M i j = z k) →
    ∃ S : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ S ↔ ∃ k, w M.det < (w (z k)) ^ n) ∧
      (∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) ≤
        n * Height.logHeight z + (Module.finrank ℚ K : ℝ) * Real.log (n.factorial : ℝ)
)

def Reduction : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ d : ℕ, 2 ≤ d →
    ∀ F : Fin 2 × Fin (d+1) → K, F ≠ 0 →
    let poly := fun i : Fin 2 => ∑ j : Fin (d+1), Polynomial.C (F (i,j)) * Polynomial.X ^ j.val
    let R := (Polynomial.sylvester (poly 0) (poly 1) d d).det
    ∀ w : NumberField.FinitePlace K,
    ((∃ i, w R < (w (F i)) ^ (d+d)) ↔ (
    let V := (w.maximalIdeal.valuation K).valuationSubring
    let k := IsLocalRing.ResidueField V
    ∃ (a : K) (G : Fin 2 × Fin (d+1) → V), a ≠ 0 ∧
      (∀ i, (G i : K) = a * F i) ∧ (∃ i, IsUnit (G i)) ∧
      ∃ x y : AlgebraicClosure k, (x ≠ 0 ∨ y ≠ 0) ∧
        ∀ i : Fin 2, (∑ j : Fin (d+1),
          algebraMap k (AlgebraicClosure k) (IsLocalRing.residue V (G (i,j))) *
          x ^ j.val * y ^ (d-j.val)) = 0))
)

theorem bad_primes (hd : Defect) (hr : Reduction) (K : Type) [Field K] [NumberField K]
    (d : ℕ) (h : 2 ≤ d) (F : Fin 2 × Fin (d+1) → K) (hg : good F) :
    ∃ S : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ S ↔
        let V := (w.maximalIdeal.valuation K).valuationSubring
        let k := IsLocalRing.ResidueField V
        ∃ (a : K) (G : Fin 2 × Fin (d+1) → V), a ≠ 0 ∧
          (∀ i, (G i : K) = a * F i) ∧ (∃ i, IsUnit (G i)) ∧
          ∃ x y : AlgebraicClosure k, (x ≠ 0 ∨ y ≠ 0) ∧
            ∀ i : Fin 2, (∑ j : Fin (d+1),
              algebraMap k (AlgebraicClosure k) (IsLocalRing.residue V (G (i,j))) *
              x ^ j.val * y ^ (d-j.val)) = 0) ∧
      (∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / (Module.finrank ℚ K : ℝ) ≤
        (2 * (d : ℝ)) * (Height.logHeight F / (Module.finrank ℚ K : ℝ)) +
          Real.log ((2*d).factorial : ℝ) := by
  have hf : F ≠ 0 := by
    intro h0
    obtain ⟨i,hi⟩ := hg 1 0 (.inl one_ne_zero)
    simp [h0] at hi
  obtain ⟨S,hs,hb⟩ := hd K _ F (d+d) (by omega) (mat F) (detGood F hg) (matval F)
  refine ⟨S, ?_, ?_⟩
  · intro w
    rw [hs]
    unfold mat
    rw [Matrix.det_transpose]
    exact hr K d h F hf w
  · have hn : 0 < (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast Module.finrank_pos
    rw [show d+d = 2*d by omega] at hb
    push_cast at hb
    apply (div_le_iff₀ hn).mpr
    convert hb using 1
    field_simp


#print axioms bad_primes

def bound (d : ℕ) := 2*d + (2*d).factorial

theorem bound_computable : Computable bound := by
  have h : Primrec (fun d : ℕ => 2*d) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  exact (Primrec.nat_add.comp h (AP.Q.pr_fact.comp h)).to_comp

theorem lemma_two (d : ℕ) (hd : 2 ≤ d) (K : Type) [Field K] [NumberField K] :
    (by
      classical
      exact
        let C := Fin 2 × Fin (d+1) → K
        let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
        let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
        let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
          ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
        let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
          ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
            x ^ j.val * y ^ (d-j.val)) ≠ 0
        let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
        let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
        let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
        ∀ F : C, good F →
        let f := act F
        let H := 1 + ht F
        let R := 2*(d : ℝ) + Real.log (Nat.factorial (2*d) : ℝ)
        R ≤ (bound d : ℝ) ∧ R / ((d : ℝ)-1) ≤ (bound d : ℝ) ∧
        (∃ u : Option K → ℝ, ∀ x : Option K,
          Filter.Tendsto (fun n : ℕ => h (f^[n] x) / (d : ℝ)^n) Filter.atTop (nhds (u x)) ∧
          u (f x) = d * u x ∧ |h x - u x| ≤ (R / ((d : ℝ)-1)) * H) ∧
        ∃ S : Finset (NumberField.FinitePlace K),
          (∀ w, w ∈ S ↔
            let V := (w.maximalIdeal.valuation K).valuationSubring
            let k := IsLocalRing.ResidueField V
            ∃ (a : K) (G : Fin 2 × Fin (d+1) → V), a ≠ 0 ∧
              (∀ i, (G i : K) = a * F i) ∧ (∃ i, IsUnit (G i)) ∧
              ∃ x y : AlgebraicClosure k, (x ≠ 0 ∨ y ≠ 0) ∧
                ∀ i : Fin 2, (∑ j : Fin (d+1),
                  algebraMap k (AlgebraicClosure k) (IsLocalRing.residue V (G (i,j))) *
                  x ^ j.val * y ^ (d-j.val)) = 0) ∧
          (∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / (Module.finrank ℚ K : ℝ) ≤
            R * H) := by
  classical
  intro C lift proj eval goodF act h ht F hg f H R
  have hR : R ≤ (bound d : ℝ) := by
    unfold R bound
    push_cast
    have hp : (0 : ℝ) < (2*d).factorial := by positivity
    linarith [Real.log_le_sub_one_of_pos hp]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 ≤ Real.log (Nat.factorial (2*d) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (2*d))
  refine ⟨hR, ?_, Conjectures.Erdos.Ms19CanonicalLimit d hd K F hg, ?_⟩
  · exact (div_le_self (by unfold R; positivity) (by linarith)).trans hR
  obtain ⟨S,hs,hb⟩ := bad_primes Conjectures.Erdos.Ms19DeterminantDefect
    Conjectures.Erdos.Ms19ReductionTest K d hd F hg
  refine ⟨S,hs,hb.trans ?_⟩
  have hf : 0 ≤ ht F := div_nonneg (Height.logHeight_nonneg F) (by positivity)
  change 2 * (d : ℝ) * ht F + Real.log (Nat.factorial (2*d) : ℝ) ≤ R * H
  unfold R H
  nlinarith [mul_nonneg hn hf]

#print axioms bound_computable
#print axioms lemma_two
end Ms19BadReduction
