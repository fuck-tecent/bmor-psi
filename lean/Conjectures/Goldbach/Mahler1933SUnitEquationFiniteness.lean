import Mathlib
import Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness.HeightBound

theorem Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness : (letI := Classical.propDecidable;
∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
  Set.Finite {t : ℕ × ℕ × ℕ |
    0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
    Nat.Coprime t.1 t.2.1 ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ t.1 * t.2.1 * t.2.2 → p ∈ S)}) := by
  classical
  intro S _hS
  obtain ⟨C, _, hheight⟩ := Mahler1933RadicalAux.height_bound
  let log₂ (x : ℝ) := Real.log (max 3 (Real.log x))
  let log₃ (x : ℝ) := Real.log (max 3 (log₂ x))
  let height (U V : Finset ℕ) : ℝ :=
    let r : ℝ := (U.prod id : ℕ)
    let s : ℝ := (V.prod id : ℕ)
    Real.exp (C * Real.log (s + 2) * (log₃ (s + 2) / log₂ (s + 2))) *
      (Real.log (r + 2)) ^ 3
  let bound (v : Finset ℕ × Finset ℕ) : ℕ := ⌈Real.exp (height v.1 v.2)⌉₊
  let N := (S.powerset ×ˢ S.powerset).sup bound
  apply ((Set.finite_Iic N).prod ((Set.finite_Iic N).prod (Set.finite_Iic N))).subset
  rintro ⟨a, b, c⟩ ⟨ha, hb, habc, hcop, hs⟩
  change 0 < a at ha
  change 0 < b at hb
  change a + b = c at habc
  let U := (a * b * c).primeFactors
  let V := U.filter (fun p => 2 ≤ (a * b * c).factorization p)
  have hU : U ⊆ S := by
    intro p hp
    exact hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hV : V ⊆ S := (Finset.filter_subset _ _).trans hU
  have hm : (U,V) ∈ S.powerset ×ˢ S.powerset :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hU, Finset.mem_powerset.mpr hV⟩
  have hlog : Real.log (c : ℝ) ≤ height U V := hheight a b c ha hb hcop habc
  have hpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have he : (c : ℝ) ≤ Real.exp (height U V) := by
    simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hlog
  have hnat : c ≤ bound (U,V) := by
    exact_mod_cast he.trans (Nat.le_ceil (Real.exp (height U V)))
  have hc : c ≤ N := hnat.trans (Finset.le_sup (f := bound) hm)
  exact ⟨show a ≤ N by omega, show b ≤ N by omega, hc⟩
