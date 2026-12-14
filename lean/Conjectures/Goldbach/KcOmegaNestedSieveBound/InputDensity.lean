import Conjectures.Goldbach.KcOmegaNestedSieveBound.LocalDensity
import Conjectures.Goldbach.KcOmegaNestedSieveBound.Definitions
import Conjectures.Goldbach.PandingEndpointBound
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallSieveDirectAux

namespace KcNestedSieve

open Filter Finset CaiBuchstabSwitching CaiSieveDirect
open scoped BigOperators Classical Topology

noncomputable section

def inputPrimes (z : ℝ) : Finset ℕ := ((range ⌈z⌉₊).filter Nat.Prime)

lemma mem_inputPrimes {z : ℝ} {p : ℕ} :
    p ∈ inputPrimes z ↔ p.Prime ∧ (p : ℝ) < z := by
  simp only [inputPrimes, mem_filter, mem_range, Nat.lt_ceil, and_comm]

lemma inputDensity_bounds {B d p : ℕ} (hp : p.Prime) :
    0 ≤ inputDensity B d p ∧ inputDensity B d p ≤ 1 / ((p : ℝ) - 1) := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold inputDensity
  split_ifs <;> constructor
  · rfl
  · exact one_div_nonneg.mpr (by linarith only [hp₂])
  · exact one_div_nonneg.mpr (Nat.cast_nonneg _)
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_nonneg.mpr (by linarith only [hp₂])
  · rfl

lemma inputDensity_unit {B d p : ℕ} (hp : p.Prime) :
    0 ≤ inputDensity B d p ∧ inputDensity B d p ≤ 1 := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨h₁, h₂⟩ := inputDensity_bounds (B := B) (d := d) hp
  exact ⟨h₁, h₂.trans ((div_le_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))⟩

lemma inputDensity_strict {B d p : ℕ} (hp : p.Prime) (hp₃ : 2 < p) :
    0 ≤ inputDensity B d p ∧ inputDensity B d p < 1 := by
  have hp₂ : (3 : ℝ) ≤ p := by exact_mod_cast hp₃
  obtain ⟨h₁, h₂⟩ := inputDensity_bounds (B := B) (d := d) hp
  exact ⟨h₁, h₂.trans_lt ((div_lt_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))⟩

lemma inputEuler_nonneg (B d : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ eulerProd (inputDensity B d) P := by
  exact prod_nonneg fun p hp => sub_nonneg.mpr (inputDensity_unit (hP p hp)).2

lemma input_mertens :
    ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 2 < u ∧ ∀ (B d : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ u ≤ (p : ℝ)) →
      AllLevelsMertensCond (inputDensity B d) P (1 + ε) := by
  intro ε hε
  obtain ⟨J, hJ, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  let u := Real.exp (J / ε + 1) + 3
  have hu : 2 < u := by unfold u; linarith [Real.exp_pos (J / ε + 1)]
  refine ⟨u, hu, fun B d P hP => ?_⟩
  rw [allLevelsMertensCond_iff_from_one]
  refine allLevelsMertensCondFrom_of_prod_bound (u₀ := u) (by linarith) (by linarith)
    (fun p hp => inputDensity_strict (hP p hp).1 (by exact_mod_cast hu.trans_le (hP p hp).2))
    (fun p hp => (hP p hp).2) ?_
  intro w z hw hwz
  have huw := (le_max_left u 1).trans hw
  have hw₂ : 2 ≤ w := hu.le.trans huw
  have hlogw := Real.log_pos (show 1 < w by linarith)
  have hlogz := Real.log_pos (show 1 < z by linarith)
  have hJw : J / Real.log w ≤ ε := by
    have hx : Real.exp (J / ε + 1) ≤ w := by unfold u at huw; linarith
    have hx' := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at hx'
    apply (div_le_iff₀ hlogw).mpr
    have hJε : J < (J / ε + 1) * ε := by rw [add_mul, div_mul_cancel₀ _ hε.ne']; linarith
    nlinarith
  let S := P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2 < p := by
    have hpp := hP p (mem_filter.mp hp).1
    exact ⟨hpp.1, by exact_mod_cast hu.trans_le hpp.2⟩
  calc
    _ ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      refine prod_le_prod₀ (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (inputDensity_unit (hS p hp).1).2)) ?_
      intro p hp
      have hp₃ : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
      have hb : 0 < 1 - 1 / ((p : ℝ) - 1) := by
        have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      exact inv_anti₀ hb (sub_le_sub_left (inputDensity_bounds (hS p hp).1).2 _)
    _ ≤ Real.log z / Real.log w * (1 + J / Real.log w) :=
      hbound S hS w z hw₂ hwz.le (fun p hp => (mem_filter.mp hp).2)
    _ ≤ (1 + ε) * (Real.log z / Real.log w) := by
      rw [mul_comm (1 + ε)]
      exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hlogz.le hlogw.le)

lemma inputDensity_prod_eq {B d : ℕ} {P : Finset ℕ} (hd : 0 < d)
    (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ B) :
    (∏ p ∈ P, inputDensity B d p) * ((d.totient : ℝ)⁻¹) =
      (((d * ∏ p ∈ P, p).totient : ℝ)⁻¹) := by
  induction P using Finset.induction_on generalizing d with
  | empty => simp
  | insert p P hp ih =>
    obtain ⟨hpp, hpB⟩ := hP p (mem_insert_self p P)
    have hP' (q : ℕ) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have heq : ∀ q ∈ P, inputDensity B d q = inputDensity B (d * p) q := by
      intro q hq
      have hn : ¬ q ∣ p := fun h => hp ((Nat.prime_dvd_prime_iff_eq (hP' q hq).1 hpp).mp h ▸ hq)
      have ht : q ∣ d * p ↔ q ∣ d := ⟨fun h => ((hP' q hq).1.dvd_mul.mp h).resolve_right hn,
        fun h => dvd_mul_of_dvd_left h _⟩
      simp only [inputDensity, ht]
    have hφ : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
    have hrec := ih (Nat.mul_pos hd hpp.pos) hP'
    rw [prod_insert hp, prod_insert hp, ← Nat.mul_assoc,
      inputDensity_eq_totient hd hpp hpB, prod_congr rfl heq, ← hrec]
    field_simp

lemma inputEuler_normalize {B d : ℕ} {z : ℝ} (hd : 0 < d)
    (hcop : d.Coprime B) (hpar : 2 ∣ B * d) (hdz : (d : ℝ) < z) :
    eulerProd (inputDensity B d) (inputPrimes z) / (d.totient : ℝ) =
      pan_V B ⌈z⌉₊ * rho d / (d : ℝ) := by
  have hs : d.primeFactors ⊆ inputPrimes z := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    exact mem_inputPrimes.mpr ⟨hp'.1, (by exact_mod_cast Nat.le_of_dvd hd hp'.2.1 : (p : ℝ) ≤ d).trans_lt hdz⟩
  unfold eulerProd
  rw [euler_normalize hd hcop hpar (fun p hp => (mem_inputPrimes.mp hp).1) hs]
  have hprod :
      (∏ p ∈ inputPrimes z, (1 - outputDensity B p)) = pan_V B ⌈z⌉₊ := by
    have heq : pan_oddPrimes B ⌈z⌉₊ =
        (inputPrimes z).filter (fun p => 2 < p ∧ ¬ p ∣ B) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpr, h₃, hz, hB⟩ := pan_mem_oddPrimes hp
        exact mem_filter.mpr ⟨mem_inputPrimes.mpr ⟨hpr, Nat.lt_ceil.mp hz⟩, by omega, hB⟩
      · intro hp
        obtain ⟨hP, h₂, hB⟩ := mem_filter.mp hp
        obtain ⟨hpr, hzp⟩ := mem_inputPrimes.mp hP
        have hz' := Nat.lt_ceil.mpr hzp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hpr, hB⟩
    unfold pan_V
    rw [heq, prod_filter]
    exact prod_congr rfl fun p _ => by unfold outputDensity; split_ifs <;> ring
  rw [hprod]
  rfl

end
end KcNestedSieve
