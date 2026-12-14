import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowExactRawDifference
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPhysicalSlice
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowWeightedCDF

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace StepWindowRawData

open StepWindowDyadicAssembly StepWindowRawPrimeAssembly StepWindowRawContinuumAssembly
  StepWindowPhysicalSlice StepWindowExactRawDifference StepWindowAggregateBand
open scoped Classical

set_option maxHeartbeats 2000000 in
def count {k : ℕ} (Z X : ℕ) (l u : Fin k → ℝ) (n : ℤ) : ℝ :=
  if 0 < n then ((atProduct (rawNat Z X l u) n.natAbs).card : ℝ) else 0

set_option maxHeartbeats 2000000 in
def mass {k : ℕ} (Z : ℕ) (l u : Fin k → ℝ) (n : ℤ) : ℝ :=
  originalCDF (Z : ℝ) l u (n : ℝ)-originalCDF (Z : ℝ) l u ((n : ℝ)-1)

set_option maxHeartbeats 2000000 in
def normalizer (k X : ℕ) : ℝ := Real.log (X : ℝ)/(k.factorial : ℝ)

set_option maxHeartbeats 2000000 in
def intSupport (X : ℕ) : Finset ℤ := Finset.Icc 1 (X : ℤ)

set_option maxHeartbeats 2000000 in
theorem intSupport_covers (X : ℕ) (hX : 2 ≤ X) (w : ℝ → ℝ)
    (hw : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X) (n : ℤ) (hn : w n ≠ 0) :
    n ∈ intSupport X := by
  have hp := hw hn
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hpos : (0 : ℝ) < n := by linarith [hp.1]
  exact Finset.mem_Icc.mpr ⟨(by exact_mod_cast hpos : (0 : ℤ)<n),by exact_mod_cast hp.2⟩

set_option maxHeartbeats 2000000 in
def weightedReal (k X : ℕ) (hX : 2 ≤ X) (w : ℝ → ℝ)
    (hw : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X) (f : ℤ → ℝ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (intSupport X) (fun n => normalizer k X*w n*f n)
    (fun n hn => intSupport_covers X hX w hw n (fun hz => hn (by simp [hz])))

set_option maxHeartbeats 2000000 in
theorem weightedReal_apply (k X : ℕ) (hX : 2 ≤ X) (w : ℝ → ℝ) (hw) (f : ℤ → ℝ) (n : ℤ) :
    weightedReal k X hX w hw f n = normalizer k X*w n*f n := rfl

set_option maxHeartbeats 2000000 in
def castComplex (f : ℤ →₀ ℝ) : ℤ →₀ ℂ := f.mapRange Complex.ofReal (by simp)

set_option maxHeartbeats 2000000 in
theorem castComplex_apply (f : ℤ →₀ ℝ) (n : ℤ) : castComplex f n = (f n : ℂ) := rfl

set_option maxHeartbeats 2000000 in
theorem complexA {k : ℕ} (Z : ℝ) (l u : Fin k → ℝ) (x : ℝ) :
    A Z l u x = (originalCDF Z l u x : ℂ) := by
  unfold A originalCDF productMeasureIntegrand
  simp_rw [← Complex.ofReal_inv, ← Complex.ofReal_prod, integral_complex_ofReal]

set_option maxHeartbeats 2000000 in
def charCoeff (k d : ℕ) (χ : DirichletCharacter ℂ d)
    (Z X : ℕ) (l u : Fin (k+1) → ℝ) (n : ℤ) : ℂ :=
  χ (n : ZMod d)*(count Z X l u n : ℂ) -
    (if χ = 1 then (mass Z l u n : ℂ) else 0)

set_option maxHeartbeats 2000000 in
theorem charCoeff_delta (k d : ℕ) (χ : DirichletCharacter ℂ d)
    (Z X : ℕ) (l u : Fin (k+1) → ℝ) (hZ : 2 ≤ Z) (n : ℤ)
    (hn : 2 ≤ n) (hnX : n ≤ X) :
    charCoeff k d χ Z X l u n =
      StepWindowWeightedCDF.delta (fun m : ℤ => extendedCDF k d χ Z X l u m) n := by
  have hnA : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
  have hnA2 : 2 ≤ n.natAbs := by exact_mod_cast (show (2 : ℤ)≤(n.natAbs : ℤ) by simpa only [hnA])
  have hnAX : n.natAbs ≤ X := by exact_mod_cast (show (n.natAbs : ℤ)≤(X : ℤ) by simpa only [hnA])
  have hh := extended_delta k d χ Z X n.natAbs l u hZ hnA2 hnAX
  have hr : (n.natAbs : ℝ) = (n : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun j : ℤ => (j : ℝ)) hnA
  have hz : (n.natAbs : ZMod d) = (n : ZMod d) := by
    simpa only [Int.cast_natCast] using congrArg (fun j : ℤ => (j : ZMod d)) hnA
  rw [hr,hz] at hh
  rw [complexA,complexA] at hh
  unfold charCoeff StepWindowWeightedCDF.delta count mass
  simp only [ite_eq_left (by omega : 0<n),Int.cast_sub,Int.cast_one,Complex.ofReal_sub]
  exact hh.symm

set_option maxHeartbeats 2000000 in
theorem count_bound {k : ℕ} (Z X : ℕ) (l u : Fin k → ℝ) (n : ℤ) :
    0 ≤ count Z X l u n ∧ count Z X l u n ≤ (k.factorial : ℝ) := by
  unfold count
  split_ifs with hn
  · refine ⟨Nat.cast_nonneg _,?_⟩
    exact_mod_cast StepWindowExactEndpoints.count_prime_factorizations k n.natAbs
      (atProduct (rawNat Z X l u) n.natAbs) (fun p hp => by
        obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hp
        exact ⟨fun i => (rawNat_mem.mp hb i).1,hp⟩)
  · exact ⟨le_rfl,Nat.cast_nonneg _⟩

end StepWindowRawData
end
