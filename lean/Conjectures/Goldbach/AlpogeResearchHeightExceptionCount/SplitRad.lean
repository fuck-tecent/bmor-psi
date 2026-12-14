import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part181Bounds
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part097Int
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Goldbach.Splits

open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open NumberField

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

lemma rad_pos {n : ℕ} (hn : 0 < n) : 0 < rad n :=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn

lemma dvd_rad {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) : p ∣ rad n :=
  Finset.dvd_prod_of_mem (fun m : ℕ => m) (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)

lemma fin_le (v : FinPlace ℚ) (n : ℕ) : v.abv (n : ℚ) ≤ 1 := by
  simpa using v.abv_le_one (n : 𝓞 ℚ)

lemma fin_one (v : FinPlace ℚ) {n : ℕ} (h : ¬v.resPrime.val ∣ n) : v.abv (n : ℚ) = 1 := by
  have h' := (v.abv_eq_one_iff (n : 𝓞 ℚ)).mpr (mt (v.natCast_mem n).mp h)
  simpa using h'

lemma fin_log (v : FinPlace ℚ) {n : ℕ} (hn : 0 < n) (h : v.resPrime.val ∣ n) :
    step v.place ≤ -log (v.abv (n : ℚ)) := by
  have hp := v.resPrime.property
  have hle : v.abv (n : ℚ) ≤ (v.resPrime.val : ℝ)⁻¹ := by
    obtain ⟨m, rfl⟩ := h
    rw [Nat.cast_mul, map_mul, v.abv_resPrime]
    exact mul_le_of_le_one_right (by positivity) (fin_le v m)
  rw [step_fin]
  refine le_trans (div_le_self (log_nonneg (by exact_mod_cast hp.one_le))
    (by exact_mod_cast v.e_pos)) ?_
  have hh := log_le_log (v.abv.pos (by exact_mod_cast hn.ne')) hle
  rw [log_inv] at hh
  linarith

lemma height_nat {ι : Type} [Finite ι] {f : ι → ℕ} {N : ℕ}
    (hf : ∀ i, f i ≤ N) (i j : ι) (hi : f i = N) (hj : f j = 1) :
    projectiveHeight (fun k => (f k : ℚ)) = log (N : ℝ) := by
  let : Nonempty ι := ⟨i⟩
  have h := projectiveHeight_intCast_of_one ℚ (x := fun k => (f k : ℤ))
    (Set.finite_range _) j (by simp [hj])
  simp only [Int.cast_natCast, Int.norm_natCast] at h
  rw [h]
  congr 1
  exact le_antisymm (ciSup_le fun k => by exact_mod_cast hf k)
    (hi ▸ le_ciSup (Set.finite_range (fun k => (f k : ℝ))).bddAbove i)

lemma rad_cover {ι : Type} [Finite ι] {f : ι → ℕ} {m : ℕ} (hm : 0 < m)
    (hf : ∀ i, 0 < f i)
    (hc : ∀ p : ℕ, p.Prime → ∀ i, p ∣ f i → p ∣ m) :
    radical (fun i => (f i : ℚ)) ≤ log (m : ℝ) := by
  let a : ι → ℚ := fun i => (f i : ℚ)
  have ha : ∀ i, a i ≠ 0 := fun i => by unfold a; exact_mod_cast (hf i).ne'
  have hlight : Gauge.Light (localRad a) :=
    Gauge.light_iff_eventually.mpr (eventually_cofinite.mpr (localRad_fin ha))
  rw [radical_eq_mean]
  have g := (Gauge.hasMean_arch (P := Place ℚ) (log (m : ℝ))).sub
    (Gauge.hasMean_log (P := Place ℚ) (m : ℚ))
  rw [sub_zero] at g
  apply hlight.hasMean.le g
  intro v
  rw [Gauge.abv_place]
  cases v with
  | inf v =>
    rw [localRad_inf, Gauge.arch_eq (Place.isInf_inf v)]
    change 0 ≤ log (m : ℝ) - log (v (m : ℚ))
    rw [InfinitePlace.map_natCast, sub_self]
  | fin v =>
    rw [Gauge.arch_eq_zero (Place.not_isInf_fin v)]
    change localRad a v.place ≤ 0 - log (v.abv (m : ℚ))
    rw [zero_sub]
    by_cases hd : v.resPrime.val ∣ m
    · exact (localRad_le a _).trans (fin_log v hm hd)
    · have hu (i : ι) : v.place.abv (a i) = 1 :=
        fin_one v (mt (hc _ v.resPrime.property i) hd)
      rw [localRad_eq_zero (fun i j => (hu i).trans (hu j).symm), fin_one v hd, log_one, neg_zero]

end Goldbach.Splits
