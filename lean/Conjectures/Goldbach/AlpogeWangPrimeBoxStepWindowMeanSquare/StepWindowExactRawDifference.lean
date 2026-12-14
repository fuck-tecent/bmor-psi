import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowRawPrimeAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowRawContinuumAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowAggregateBand

open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace StepWindowExactRawDifference

open StepWindowRawPrimeAssembly StepWindowRawContinuumAssembly StepWindowDyadicAssembly
open StepWindowAggregateBand StepWindowPrimeCellEnergy StepWindowPrimeAdditiveEnergy
open StepWindowIntegerCellEnergy
open scoped Classical

set_option maxHeartbeats 2000000 in
private theorem exact_atom_interval {k : ℕ} (a b : Fin k → ℝ)
    (n : ℕ) (hn : 2 ≤ n) (i : Fin (num a b)) :
    node a b i ∈ Set.Ioc (Real.log ((n : ℝ)-1)) (Real.log (n : ℝ)) ↔
      (∏ j, atom a b i j) = n := by
  unfold node
  have hp := atoms_positive a b i
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : ((((n-1 : ℕ) : ℝ))) = (n : ℝ)-1 := by
    exact Nat.cast_sub (by omega : 1≤n)
  let P : ℕ := ∏ j, atom a b i j
  have hpc : (P : ℝ) = ∏ j, (atom a b i j : ℝ) := prod_cast_fin _
  have hP : (0 : ℝ) < P := hpc ▸ hp
  change (Real.log ((n : ℝ)-1) < Real.log (∏ j, (atom a b i j : ℝ)) ∧
    Real.log (∏ j, (atom a b i j : ℝ)) ≤ Real.log (n : ℝ)) ↔ P = n
  rw [← hpc, Real.log_lt_log_iff (by linarith : 0 < (n : ℝ)-1) hP,
    Real.log_le_log_iff hP (by linarith : 0 < (n : ℝ)), ← hm, Nat.cast_lt,Nat.cast_le]
  omega

set_option maxHeartbeats 2000000 in
private theorem atom_interval_sum {k : ℕ} (d : ℕ) (χ : DirichletCharacter ℂ d) (a b : Fin k → ℝ)
    (n : ℕ) (hn : 2 ≤ n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (num a b) =>
      node a b i ∈ Set.Ioc (Real.log ((n : ℝ)-1)) (Real.log (n : ℝ))), coeff d χ a b i) =
      χ (n : ZMod d)*((atProduct (atoms a b) n).card : ℂ) := by
  classical
  simp_rw [Finset.sum_filter, exact_atom_interval a b n hn]
  unfold coeff
  rw [sum_enum a b (fun p => if (∏ j, p j) = n then χ ((∏ j,p j : ℕ):ZMod d) else 0),
    ← Finset.sum_filter]
  change (∑ p ∈ atProduct (atoms a b) n, χ ((∏ j,p j : ℕ):ZMod d)) = _
  have he : (∑ p ∈ atProduct (atoms a b) n, χ ((∏ j,p j : ℕ):ZMod d)) =
      ∑ _p ∈ atProduct (atoms a b) n, χ (n : ZMod d) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  ring

set_option maxHeartbeats 2000000 in
private theorem cell_delta (k d : ℕ) (χ : DirichletCharacter ℂ d)
    (a b : Fin (k+1) → ℝ) (M : ℝ) (hM : 2 ≤ M) (ha : ∀ i, 2 ≤ a i ∧ b i ≤ M)
    (n : ℕ) (hn : 2 ≤ n) :
    evaluate k d χ a b (n : ℝ) - evaluate k d χ a b ((n : ℝ)-1) =
      χ (n : ZMod d)*((atProduct (atoms a b) n).card : ℂ) -
        ∫ s in Set.Ioc (Real.log ((n : ℝ)-1)) (Real.log (n : ℝ)), rho k d χ a b s := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let x := Real.log ((n : ℝ)-1)
  let y := Real.log (n : ℝ)
  have hh : x ≤ y := Real.log_le_log (by linarith) (by linarith)
  have he := cumulative_shift (num a b) (node a b) (coeff d χ a b) (rho k d χ a b)
    (rho_int k d χ a b M hM ha) x (y-x) (sub_nonneg.mpr hh)
  rw [show x+(y-x)=y by ring] at he
  change cumulative (num a b) (node a b) (coeff d χ a b) (rho k d χ a b) y -
    cumulative (num a b) (node a b) (coeff d χ a b) (rho k d χ a b) x = _
  rw [he]
  unfold localwin
  rw [show x+(y-x)=y by ring]
  exact congrArg (fun z => z - ∫ s in Set.Ioc x y, rho k d χ a b s)
    (atom_interval_sum d χ a b n hn)

set_option maxHeartbeats 2000000 in
def A {k : ℕ} (Z : ℝ) (l u : Fin k → ℝ) (x : ℝ) : ℂ :=
  ∫ p in rawBox Z l u x, productMeasureIntegrand p

set_option maxHeartbeats 2000000 in
theorem extended_delta (k d : ℕ) (χ : DirichletCharacter ℂ d) (Z X n : ℕ)
    (l u : Fin (k+1) → ℝ) (hZ : 2 ≤ Z) (hn : 2 ≤ n) (hnX : n ≤ X) :
    extendedCDF k d χ Z X l u (n : ℝ) -
      extendedCDF k d χ Z X l u ((n : ℝ)-1) =
      χ (n : ZMod d)*((atProduct (rawNat Z X l u) n).card : ℂ) -
        (if χ = 1 then A (Z : ℝ) l u (n : ℝ) - A (Z : ℝ) l u ((n : ℝ)-1) else 0) := by
  classical
  let C := cells (Z : ℝ) (X : ℝ) l u
  let a (c : Fin (k+1) → ℕ) := cellLower (Z : ℝ) l c
  let b (c : Fin (k+1) → ℕ) := cellUpper (Z : ℝ) u c
  have hZ' : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hX : (2 : ℝ) ≤ X := by exact_mod_cast hn.trans hnX
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha (c) (hc : c ∈ C) (i : Fin (k+1)) : 2 ≤ a c i ∧ b c i ≤ 2*(X : ℝ) := by
    obtain ⟨h1,h2,h3,_,h5⟩ := (cell_params (Z : ℝ) (X : ℝ) l u c (by linarith) hc).1 i
    exact ⟨hZ'.trans (h1.trans h3),h5.trans (by linarith)⟩
  have hs :
      (∑ c ∈ C, (evaluate k d χ (a c) (b c) (n : ℝ)-evaluate k d χ (a c) (b c) ((n : ℝ)-1))) =
      ∑ c ∈ C, (χ (n : ZMod d)*((atProduct (atoms (a c) (b c)) n).card : ℂ) -
          ∫ s in Set.Ioc (Real.log ((n : ℝ)-1)) (Real.log (n : ℝ)), rho k d χ (a c) (b c) s) :=
    Finset.sum_congr rfl fun c hc => cell_delta k d χ (a c) (b c) _ (by linarith) (ha c hc) n hn
  change (∑ c ∈ C, evaluate k d χ (a c) (b c) (n : ℝ)) -
      (∑ c ∈ C, evaluate k d χ (a c) (b c) ((n : ℝ)-1)) = _
  rw [← Finset.sum_sub_distrib, hs, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdis := atProduct_card Z X n l u (by omega) hnX
  have hc' : ((atProduct (rawNat Z X l u) n).card : ℂ) =
      ∑ c ∈ C, ((atProduct (atoms (a c) (b c)) n).card : ℂ) := by
    exact_mod_cast hdis
  rw [← hc']
  congr 1
  by_cases hχ : χ = 1
  · simp only [ite_eq_left hχ, rho]
    symm
    change (∫ p in rawBox (Z : ℝ) l u (n : ℝ), productMeasureIntegrand p) -
      (∫ p in rawBox (Z : ℝ) l u ((n : ℝ)-1),productMeasureIntegrand p) = _
    exact raw_interval_sum k (Z : ℝ) (X : ℝ) l u ((n : ℝ)-1) (n : ℝ) hZ'
      (by linarith) (by linarith) (by exact_mod_cast hnX)
  · simp [rho,hχ]

end StepWindowExactRawDifference
end
